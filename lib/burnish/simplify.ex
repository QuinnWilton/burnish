defmodule Burnish.Simplify do
  @moduledoc """
  Simplifies a core expression: saturates an e-graph with the checker's
  rules, extracts the smallest equivalent expression, and explains it.

  `Burnish.Check` replays what comes back, so it evaluates as the
  original does. When the engine finds nothing smaller, or the checker
  refuses its explanation, the original comes back unchanged.
  """

  alias Burnish.{Check, Core, EGraph}

  @typedoc "Options: rounds of rule application, the node budget, and the rules to use."
  @type option() ::
          {:iterations, pos_integer()} | {:nodes, pos_integer()} | {:rules, [Check.rule()]}

  @rules [
    :add_zero,
    :mul_zero,
    :add_comm,
    :if_same,
    :fold_add,
    :mul_one,
    :sub_zero,
    :sub_same,
    :eq_same,
    :if_not,
    :if_lit,
    :if_negate,
    :and_lit,
    :or_lit,
    :and_same,
    :or_same,
    :not_not,
    :eq_true,
    :eq_false,
    :if_bool,
    :and_true,
    :or_false,
    :if_or,
    :if_and,
    :not_eq,
    :not_ne,
    :not_lt,
    :not_gt,
    :not_le,
    :not_ge,
    :ne_same,
    :ne_true,
    :ne_false,
    :if_true,
    :if_false,
    :if_not_and,
    :if_not_or,
    :nested_and,
    :nested_or,
    :and_assoc,
    :or_assoc,
    :match_var,
    :case_subject,
    :match_self,
    :match_same
  ]

  @doc "The rules `simplify/2` uses unless given others."
  @spec rules() :: [Check.rule()]
  def rules, do: @rules

  @typedoc "What a simplification gives, and how the checker got there."
  @type result() :: %{term: Core.t(), steps: [Check.step()], checked?: boolean()}

  @doc "The smallest equivalent of `term` the engine finds and the checker accepts."
  @spec simplify(Core.t(), [option()]) :: result()
  def simplify(term, opts \\ []) do
    {g, root} = EGraph.add(EGraph.new(), term)
    written = g.next
    rules = Keyword.get(opts, :rules, @rules)
    budget = Keyword.get(opts, :nodes, 2_000)
    g = saturate(g, Keyword.get(opts, :iterations, 6), budget, rules)
    best = extract(g, EGraph.find(g, root), written)

    if cost(best) < cost(term) do
      {g, best_id} = EGraph.add(g, best)
      g = EGraph.rebuild(g)

      with {:ok, steps} <- EGraph.explain(g, root, best_id),
           {:ok, ^best} <- Check.check(term, steps) do
        %{term: best, steps: steps, checked?: true}
      else
        _refused -> %{term: term, steps: [], checked?: false}
      end
    else
      %{term: term, steps: [], checked?: true}
    end
  end

  # The operators the core leaves as calls that give a boolean.
  @comparisons [:not, :in, :===, :!==, :=~]

  @doc """
  The size of `term` as code, which simplification minimises: its nodes,
  one for each of an `if`'s keys (an `else` of `nil` is left out, so it
  costs nothing), and one for parentheses around a `&&` that is the right
  operand of a `&&`, a `||` of a `||`, and what `!` negates unless it is
  a variable, a literal, a call that is not an operator, or a negation.

  So `if c, do: nil, else: e` becomes `if !c, do: e` only when `!c`
  reads plainly or folds away (`!(a == b)` is `a != b`).
  """
  @spec cost(Core.t()) :: non_neg_integer()
  def cost({:if, c, t, {:lit, nil}}), do: 2 + cost(c) + cost(t)
  def cost({:if, c, t, e}), do: 3 + cost(c) + cost(t) + cost(e)
  def cost({tag, a, {tag, _, _} = b}) when tag in [:and, :or], do: 2 + cost(a) + cost(b)
  def cost({:not, a}), do: own({:not, a}) + cost(a)
  def cost(term), do: term |> EGraph.children() |> Enum.map(&cost/1) |> Enum.sum() |> Kernel.+(1)

  # Elixir's printer parenthesizes an operator under `!`, and a `!` over
  # an `if` would read as a negated block.
  defp parenthesized?({:call, {op, _meta, args}}) when is_atom(op) and is_list(args),
    do: Macro.operator?(op, length(args))

  defp parenthesized?({tag, _a, _b}) when tag in [:and, :or], do: true
  defp parenthesized?({:op, _op, _a, _b}), do: true
  defp parenthesized?({:if, _c, _t, _e}), do: true
  defp parenthesized?(_term), do: false

  defp saturate(g, 0, _budget, _rules), do: g

  defp saturate(g, rounds, budget, rules) do
    if map_size(g.nodes) > budget do
      g
    else
      witnesses = EGraph.witnesses(g)
      members = members(g)

      # Instances are made lazily and adding stops at the budget: a class
      # of many `if`s (every branch the same value) pairs into millions of
      # instances, of which the budget would keep few.
      {next, changed?} =
        g.nodes
        |> Stream.flat_map(fn {_id, node} -> matches(g, node, witnesses, members) end)
        |> Stream.filter(fn {rule, _lhs, _rhs} -> rule in rules end)
        |> Stream.uniq()
        |> Enum.reduce_while({g, false}, fn {rule, lhs, rhs}, {g, changed?} ->
          {g, l} = EGraph.add(g, lhs)
          {g, r} = EGraph.add(g, rhs)
          joined? = EGraph.find(g, l) != EGraph.find(g, r)
          g = EGraph.union(g, l, r, {:rule, rule})
          step = if map_size(g.nodes) > budget, do: :halt, else: :cont
          {step, {g, changed? or joined?}}
        end)

      next = EGraph.rebuild(next)
      if changed?, do: saturate(next, rounds - 1, budget, rules), else: next
    end
  end

  defp members(g) do
    for {id, node} <- g.nodes, reduce: %{} do
      acc -> Map.update(acc, EGraph.find(g, id), [node], &[node | &1])
    end
  end

  defp lits(g, members, id) do
    for {:lit, value} <- Map.get(members, EGraph.find(g, id), []), do: value
  end

  defp nots(g, members, id) do
    for {:not, a} <- Map.get(members, EGraph.find(g, id), []), do: a
  end

  defp ifs(g, members, id) do
    for {:if, c, t, e} <- Map.get(members, EGraph.find(g, id), []), do: {c, t, e}
  end

  defp compares(g, members, id, op) do
    for {:op, ^op, a, b} <- Map.get(members, EGraph.find(g, id), []), do: {a, b}
  end

  defp witness(g, w, id), do: Map.get(w, EGraph.find(g, id), %{})

  # Pattern variables are bound to the witnesses that show the side
  # condition, so the checker decides it on the term the rule rewrites.
  defp matches(g, {:op, :add, a, b}, w, m) do
    wa = witness(g, w, a)
    wb = witness(g, w, b)
    la = lits(g, m, a)
    lb = lits(g, m, b)

    add_zero =
      if 0 in lb and wa[:int],
        do: [{:add_zero, {:op, :add, wa[:int], {:lit, 0}}, wa[:int]}],
        else: []

    add_comm =
      if wa[:int_total] && wb[:int_total],
        do: [
          {:add_comm, {:op, :add, wa[:int_total], wb[:int_total]},
           {:op, :add, wb[:int_total], wa[:int_total]}}
        ],
        else: []

    fold_add =
      for m <- la,
          n <- lb,
          is_integer(m),
          is_integer(n),
          do: {:fold_add, {:op, :add, {:lit, m}, {:lit, n}}, {:lit, m + n}}

    add_zero ++ add_comm ++ fold_add
  end

  defp matches(g, {:op, :mul, a, b}, w, m) do
    wa = witness(g, w, a)
    lb = lits(g, m, b)

    mul_zero =
      if 0 in lb and wa[:int_total],
        do: [{:mul_zero, {:op, :mul, wa[:int_total], {:lit, 0}}, {:lit, 0}}],
        else: []

    mul_one =
      if 1 in lb and wa[:int],
        do: [{:mul_one, {:op, :mul, wa[:int], {:lit, 1}}, wa[:int]}],
        else: []

    mul_zero ++ mul_one
  end

  defp matches(g, {:op, :sub, a, b}, w, m) do
    wa = witness(g, w, a)

    sub_zero =
      if 0 in lits(g, m, b) and wa[:int],
        do: [{:sub_zero, {:op, :sub, wa[:int], {:lit, 0}}, wa[:int]}],
        else: []

    sub_same =
      if EGraph.find(g, a) == EGraph.find(g, b) and wa[:int_total],
        do: [{:sub_same, {:op, :sub, wa[:int_total], wa[:int_total]}, {:lit, 0}}],
        else: []

    sub_zero ++ sub_same
  end

  defp matches(g, {:op, :eq, a, b}, w, m) do
    wa = witness(g, w, a)
    lb = lits(g, m, b)

    eq_same =
      if EGraph.find(g, a) == EGraph.find(g, b) and wa[:total],
        do: [{:eq_same, {:op, :eq, wa[:total], wa[:total]}, {:lit, true}}],
        else: []

    eq_true =
      if true in lb and wa[:bool],
        do: [{:eq_true, {:op, :eq, wa[:bool], {:lit, true}}, wa[:bool]}],
        else: []

    eq_false =
      if false in lb and wa[:bool],
        do: [{:eq_false, {:op, :eq, wa[:bool], {:lit, false}}, {:not, wa[:bool]}}],
        else: []

    eq_same ++ eq_true ++ eq_false
  end

  defp matches(g, {:op, :ne, a, b}, w, m) do
    wa = witness(g, w, a)
    lb = lits(g, m, b)

    ne_same =
      if EGraph.find(g, a) == EGraph.find(g, b) and wa[:total],
        do: [{:ne_same, {:op, :ne, wa[:total], wa[:total]}, {:lit, false}}],
        else: []

    ne_true =
      if true in lb and wa[:bool],
        do: [{:ne_true, {:op, :ne, wa[:bool], {:lit, true}}, {:not, wa[:bool]}}],
        else: []

    ne_false =
      if false in lb and wa[:bool],
        do: [{:ne_false, {:op, :ne, wa[:bool], {:lit, false}}, wa[:bool]}],
        else: []

    ne_same ++ ne_true ++ ne_false
  end

  defp matches(g, {:not, a}, w, m) do
    not_not =
      for x <- nots(g, m, a),
          wx = witness(g, w, x)[:bool],
          do: {:not_not, {:not, {:not, wx}}, wx}

    negated =
      for {op, rule, flipped} <- [
            {:eq, :not_eq, :ne},
            {:ne, :not_ne, :eq},
            {:lt, :not_lt, :ge},
            {:gt, :not_gt, :le},
            {:le, :not_le, :gt},
            {:ge, :not_ge, :lt}
          ],
          {x, y} <- compares(g, m, a, op) do
        wx = witness(g, w, x)[:any]
        wy = witness(g, w, y)[:any]
        {rule, {:not, {:op, op, wx, wy}}, {:op, flipped, wx, wy}}
      end

    not_not ++ negated
  end

  defp matches(g, {:if, c, t, e}, w, m) do
    wc = witness(g, w, c)
    t_any = witness(g, w, t)[:any]
    e_any = witness(g, w, e)[:any]

    if_same =
      if EGraph.find(g, t) == EGraph.find(g, e) and wc[:total],
        do: [{:if_same, {:if, wc[:total], t_any, t_any}, t_any}],
        else: []

    if_not =
      for inner <- nots(g, m, c),
          c_any = witness(g, w, inner)[:any],
          do: {:if_not, {:if, {:not, c_any}, t_any, e_any}, {:if, c_any, e_any, t_any}}

    if_lit =
      for v <- lits(g, m, c),
          do: {:if_lit, {:if, {:lit, v}, t_any, e_any}, if(v, do: t_any, else: e_any)}

    if_negate =
      if false in lits(g, m, t) and true in lits(g, m, e),
        do: [{:if_negate, {:if, wc[:any], {:lit, false}, {:lit, true}}, {:not, wc[:any]}}],
        else: []

    if_bool =
      if true in lits(g, m, t) and false in lits(g, m, e) and wc[:bool],
        do: [{:if_bool, {:if, wc[:bool], {:lit, true}, {:lit, false}}, wc[:bool]}],
        else: []

    if_same ++
      if_not ++
      if_lit ++
      if_negate ++
      if_bool ++
      repeats(g, {c, t, e}, w, m) ++
      else_only(g, {c, t, e}, w, m) ++
      one_literal(g, {c, t, e}, w, m) ++ nested(g, {c, t, e}, w, m)
  end

  defp matches(g, {tag, a, b}, w, m) when tag in [:and, :or] do
    b_any = witness(g, w, b)[:any]

    lit =
      for v <- lits(g, m, a),
          do: {:"#{tag}_lit", {tag, {:lit, v}, b_any}, decided(tag, v, b_any)}

    b_total = witness(g, w, b)[:total]

    same =
      if EGraph.find(g, a) == EGraph.find(g, b) and b_total,
        do: [{:"#{tag}_same", {tag, b_total, b_total}, b_total}],
        else: []

    neutral = tag == :and
    wa = witness(g, w, a)[:bool]

    unit =
      if neutral in lits(g, m, b) and wa,
        do: [{if(neutral, do: :and_true, else: :or_false), {tag, wa, {:lit, neutral}}, wa}],
        else: []

    assoc =
      for {^tag, b1, b2} <- Map.get(m, EGraph.find(g, b), []),
          a_any = witness(g, w, a)[:any],
          {b1_any, b2_any} = {witness(g, w, b1)[:any], witness(g, w, b2)[:any]},
          do:
            {:"#{tag}_assoc", {tag, a_any, {tag, b1_any, b2_any}},
             {tag, {tag, a_any, b1_any}, b2_any}}

    lit ++ same ++ unit ++ assoc
  end

  # A clause that gives back its variable, or builds its pattern again,
  # gives back the subject.
  defp matches(g, {:match, p, t, e}, w, m) do
    e_any = witness(g, w, e)[:any]

    var =
      case p do
        {:pvar, v} ->
          if {:var, v} in Map.get(m, EGraph.find(g, t), []),
            do: [{:match_var, {:match, p, {:var, v}, e_any}, {:subject}}],
            else: []

        _other ->
          []
      end

    t_any = witness(g, w, t)[:any]
    names = Core.names(p, [])
    bare? = not Core.member?(0, names)

    self =
      if Check.rebuilds?(p, t_any) and Core.distinct?(names) and bare?,
        do: [{:match_self, {:match, p, t_any, e_any}, {:match, p, {:subject}, e_any}}],
        else: []

    subject_class = Map.get(m, EGraph.find(g, t), [])
    else_class = Map.get(m, EGraph.find(g, e), [])

    same =
      if bare? and {:subject} in subject_class and {:subject} in else_class,
        do: [{:match_same, {:match, p, {:subject}, {:subject}}, {:subject}}],
        else: []

    var ++ self ++ same
  end

  defp matches(g, {:case, s, c}, w, m) do
    if {:subject} in Map.get(m, EGraph.find(g, c), []) do
      s_any = witness(g, w, s)[:any]
      [{:case_subject, {:case, s_any, {:subject}}, s_any}]
    else
      []
    end
  end

  defp matches(_g, _node, _w, _m), do: []

  defp nested(g, {c, t, e}, w, m) do
    any = fn id -> witness(g, w, id)[:any] end
    {a, t_any, e_any} = {any.(c), any.(t), any.(e)}

    ands =
      for {b, x, e1} <- ifs(g, m, t),
          EGraph.find(g, e1) == EGraph.find(g, e),
          do:
            {:nested_and, {:if, a, {:if, any.(b), any.(x), e_any}, e_any},
             {:if, {:and, a, any.(b)}, any.(x), e_any}}

    ors =
      for {b, x, e1} <- ifs(g, m, e),
          EGraph.find(g, x) == EGraph.find(g, t),
          do:
            {:nested_or, {:if, a, t_any, {:if, any.(b), t_any, any.(e1)}},
             {:if, {:or, a, any.(b)}, t_any, any.(e1)}}

    ands ++ ors
  end

  # Over `c` only if it is a boolean, as `&&` and `||` give `c` itself;
  # over `!c` always.
  defp one_literal(g, {c, t, e}, w, m) do
    wc = witness(g, w, c)
    t_any = witness(g, w, t)[:any]
    e_any = witness(g, w, e)[:any]
    lt = lits(g, m, t)
    le = lits(g, m, e)

    for {applies?, instance} <- [
          {true in lt and wc[:bool],
           fn -> {:if_true, {:if, wc[:bool], {:lit, true}, e_any}, {:or, wc[:bool], e_any}} end},
          {false in le and wc[:bool],
           fn -> {:if_false, {:if, wc[:bool], t_any, {:lit, false}}, {:and, wc[:bool], t_any}} end},
          {false in lt and plain?(g, m, c) and bare?(g, m, e, :and),
           fn ->
             {:if_not_and, {:if, wc[:any], {:lit, false}, e_any}, {:and, {:not, wc[:any]}, e_any}}
           end},
          {true in le and plain?(g, m, c) and bare?(g, m, t, :or),
           fn ->
             {:if_not_or, {:if, wc[:any], t_any, {:lit, true}}, {:or, {:not, wc[:any]}, t_any}}
           end}
        ],
        applies?,
        do: instance.()
  end

  # Negating a compound condition is sound but reads worse than the `if`
  # it replaces.
  defp plain?(g, m, id) do
    Enum.any?(Map.get(m, EGraph.find(g, id), []), fn
      {:var, _name} ->
        true

      {:call, {op, _meta, args}} when is_atom(op) and is_list(args) ->
        not Macro.operator?(op, length(args))

      {:call, _code} ->
        true

      _other ->
        false
    end)
  end

  # `!c || :x`, `!c && {:error, e}`, `!c && if ...` and `!c || expr(...)`
  # are sound but obscure.
  defp bare?(g, m, id, tag) do
    Enum.all?(Map.get(m, EGraph.find(g, id), []), fn
      {:lit, value} -> is_boolean(value)
      {:var, _name} -> true
      {:op, op, _a, _b} -> op in [:eq, :ne, :lt, :gt, :le, :ge]
      {:not, _a} -> true
      {junction, _a, _b} when junction in [:and, :or] -> junction == tag
      {:call, code} -> predicate?(code)
      _other -> false
    end)
  end

  # Judged by name: `ok?`, a field `valid?`, `is_nil`, or a comparison.
  defp predicate?({{:., _meta, [_target, name]}, _call_meta, args})
       when is_atom(name) and is_list(args),
       do: boolean_name?(name)

  defp predicate?({name, _meta, args}) when is_atom(name) and is_list(args),
    do: name in @comparisons or boolean_name?(name)

  defp predicate?(_code), do: false

  defp boolean_name?(name) do
    text = Atom.to_string(name)
    String.ends_with?(text, "?") or String.starts_with?(text, "is_")
  end

  # `if c, do: nil, else: e` is `if !c, do: e` by `if_not` backwards,
  # which prints smaller as an `else` of `nil` is left out.
  defp else_only(g, {c, t, e}, w, m) do
    if nil in lits(g, m, t) and nil not in lits(g, m, e) do
      c_any = witness(g, w, c)[:any]
      e_any = witness(g, w, e)[:any]
      [{:if_not, {:if, {:not, c_any}, e_any, {:lit, nil}}, {:if, c_any, {:lit, nil}, e_any}}]
    else
      []
    end
  end

  # Not for an `if` without an `else`: `a || nil` says no more than it.
  defp repeats(g, {c, t, e}, w, m) do
    a = witness(g, w, c)[:total]
    t_any = witness(g, w, t)[:any]
    e_any = witness(g, w, e)[:any]

    if_or =
      if EGraph.find(g, c) == EGraph.find(g, t) and nil not in lits(g, m, e) and a,
        do: [{:if_or, {:if, a, a, e_any}, {:or, a, e_any}}],
        else: []

    if_and =
      if EGraph.find(g, c) == EGraph.find(g, e) and a,
        do: [{:if_and, {:if, a, t_any, a}, {:and, a, t_any}}],
        else: []

    if_or ++ if_and
  end

  defp decided(:and, v, b), do: if(v, do: b, else: {:lit, v})
  defp decided(:or, v, b), do: if(v, do: {:lit, v}, else: b)

  # What a node adds to its children's cost in `cost/1`. An `if` with an
  # `else` of `nil` takes back the one the `nil` literal costs.
  defp own({:if, _c, _t, {:lit, nil}}), do: 1
  defp own({:if, _c, _t, _e}), do: 3
  defp own({tag, _a, {tag, _, _}}) when tag in [:and, :or], do: 2
  defp own({:not, a}), do: if(parenthesized?(a), do: 2, else: 1)
  defp own(_term), do: 1

  # Among terms of one size, extraction prefers first the fewest `if`s
  # whose branches the author wrote in the other order, then the fewest
  # nodes the rules made (ids from `written` on). Otherwise
  # `unless a == b do x else y end` could become `if a == b do y else x
  # end` where `if a != b do x else y end` weighs the same, and `add_comm`
  # could hand back `b + a` where the author wrote `a + b`, for nothing.
  defp extract(g, root, written) do
    {term, _cost} = Map.fetch!(best(g, %{}, written, swapped(g, written)), root)
    term
  end

  # The branches of each `if` the author wrote, else first.
  defp swapped(g, written) do
    for {id, {:if, _c, t, e}} <- g.nodes,
        id < written,
        into: MapSet.new(),
        do: {EGraph.find(g, e), EGraph.find(g, t)}
  end

  defp best(g, known, written, swapped) do
    next =
      Enum.reduce(g.nodes, known, fn {id, node}, acc ->
        kids = Enum.map(EGraph.children(node), &EGraph.find(g, &1))

        if Enum.all?(kids, &Map.has_key?(acc, &1)) do
          picked = Enum.map(kids, &Map.fetch!(acc, &1))
          term = rebuild_term(node, Enum.map(picked, &elem(&1, 0)))
          made = if id >= written, do: 1, else: 0
          reordered = if reordered?(node, kids, swapped), do: 1, else: 0

          cost =
            Enum.reduce(picked, {own(term), reordered, made}, fn {_, {size, flips, novel}},
                                                                 {s, f, n} ->
              {s + size, f + flips, n + novel}
            end)

          Map.update(acc, EGraph.find(g, id), {term, cost}, fn {_, old} = kept ->
            if cost < old, do: {term, cost}, else: kept
          end)
        else
          acc
        end
      end)

    if next == known, do: known, else: best(g, next, written, swapped)
  end

  defp reordered?({:if, _c, _t, _e}, [_c_id, t, e], swapped), do: {t, e} in swapped
  defp reordered?(_node, _kids, _swapped), do: false

  defp rebuild_term({:lit, _} = node, []), do: node
  defp rebuild_term({:var, _} = node, []), do: node
  defp rebuild_term({:call, _} = node, []), do: node
  defp rebuild_term({:op, op, _, _}, [a, b]), do: {:op, op, a, b}
  defp rebuild_term({:not, _}, [a]), do: {:not, a}
  defp rebuild_term({tag, _, _}, [a, b]), do: {tag, a, b}
  defp rebuild_term({:if, _, _, _}, [c, t, e]), do: {:if, c, t, e}
  defp rebuild_term({:subject} = node, []), do: node
  defp rebuild_term({:fail} = node, []), do: node
  defp rebuild_term({:match, p, _, _}, [t, e]), do: {:match, p, t, e}
  defp rebuild_term({:tuple, _}, [l]), do: {:tuple, l}
end
