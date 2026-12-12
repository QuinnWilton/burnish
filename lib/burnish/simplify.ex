defmodule Burnish.Simplify do
  @moduledoc """
  Simplifies a core expression: saturates an e-graph with the checker's
  rules, extracts the smallest equivalent expression, and explains it.

  What comes back has been replayed by `Burnish.Check`, so it evaluates
  as the original does. When the engine finds nothing smaller, or the
  checker refuses its explanation, the original comes back unchanged.
  """

  alias Burnish.{Check, Core, EGraph}

  @typedoc "Options: rounds of rule application, the node budget, and the rules to use."
  @type option() ::
          {:iterations, pos_integer()} | {:nodes, pos_integer()} | {:rules, [Check.rule()]}

  @rules [:add_zero, :mul_zero, :add_comm, :if_same, :fold_add]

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

    if EGraph.size(best) < EGraph.size(term) do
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

  defp saturate(g, 0, _budget, _rules), do: g

  defp saturate(g, rounds, budget, rules) do
    if map_size(g.nodes) > budget do
      g
    else
      witnesses = EGraph.witnesses(g)
      lits = lits(g)

      {next, changed?} =
        g.nodes
        |> Enum.flat_map(fn {_id, node} -> matches(g, node, witnesses, lits) end)
        |> Enum.filter(fn {rule, _lhs, _rhs} -> rule in rules end)
        |> Enum.uniq()
        |> Enum.reduce({g, false}, fn {rule, lhs, rhs}, {g, changed?} ->
          {g, l} = EGraph.add(g, lhs)
          {g, r} = EGraph.add(g, rhs)
          joined? = EGraph.find(g, l) != EGraph.find(g, r)
          {EGraph.union(g, l, r, {:rule, rule}), changed? or joined?}
        end)

      next = EGraph.rebuild(next)
      if changed?, do: saturate(next, rounds - 1, budget, rules), else: next
    end
  end

  # The literals in each class, by root.
  defp lits(g) do
    for {id, {:lit, value}} <- g.nodes, reduce: %{} do
      acc -> Map.update(acc, EGraph.find(g, id), [value], &[value | &1])
    end
  end

  # Each rule's instance at `node`, its pattern variables bound to the
  # witnesses that show its side condition, so the checker decides the
  # condition on the very term the rule rewrites.
  defp matches(g, {:op, :add, a, b}, w, lits) do
    wa = Map.get(w, EGraph.find(g, a), %{})
    wb = Map.get(w, EGraph.find(g, b), %{})
    la = Map.get(lits, EGraph.find(g, a), [])
    lb = Map.get(lits, EGraph.find(g, b), [])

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

  defp matches(g, {:op, :mul, a, b}, w, lits) do
    wa = Map.get(w, EGraph.find(g, a), %{})

    if 0 in Map.get(lits, EGraph.find(g, b), []) and wa[:int_total],
      do: [{:mul_zero, {:op, :mul, wa[:int_total], {:lit, 0}}, {:lit, 0}}],
      else: []
  end

  defp matches(g, {:if, c, t, e}, w, _lits) do
    wc = Map.get(w, EGraph.find(g, c), %{})
    wt = Map.get(w, EGraph.find(g, t), %{})

    if EGraph.find(g, t) == EGraph.find(g, e) and wc[:total],
      do: [{:if_same, {:if, wc[:total], wt[:any], wt[:any]}, wt[:any]}],
      else: []
  end

  defp matches(_g, _node, _w, _lits), do: []

  # The smallest term in the class of `root`.
  # The smallest term in each class. Among terms of one size it prefers
  # the one with fewest nodes the rules made, those with ids from
  # `written` on: without that, `add_comm` could hand back `b + a` where
  # the author wrote `a + b`, for nothing.
  defp extract(g, root, written) do
    {term, _cost} = Map.fetch!(best(g, %{}, written), root)
    term
  end

  defp best(g, known, written) do
    next =
      Enum.reduce(g.nodes, known, fn {id, node}, acc ->
        kids = Enum.map(EGraph.children(node), &EGraph.find(g, &1))

        if Enum.all?(kids, &Map.has_key?(acc, &1)) do
          picked = Enum.map(kids, &Map.fetch!(acc, &1))
          term = rebuild_term(node, Enum.map(picked, &elem(&1, 0)))
          made = if id >= written, do: 1, else: 0

          cost =
            Enum.reduce(picked, {1, made}, fn {_, {size, novel}}, {s, n} ->
              {s + size, n + novel}
            end)

          Map.update(acc, EGraph.find(g, id), {term, cost}, fn {_, old} = kept ->
            if cost < old, do: {term, cost}, else: kept
          end)
        else
          acc
        end
      end)

    if next == known, do: known, else: best(g, next, written)
  end

  defp rebuild_term({:lit, _} = node, []), do: node
  defp rebuild_term({:var, _} = node, []), do: node
  defp rebuild_term({:op, op, _, _}, [a, b]), do: {:op, op, a, b}
  defp rebuild_term({:not, _}, [a]), do: {:not, a}
  defp rebuild_term({tag, _, _}, [a, b]), do: {tag, a, b}
  defp rebuild_term({:if, _, _, _}, [c, t, e]), do: {:if, c, t, e}
end
