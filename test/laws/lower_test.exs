defmodule Burnish.LowerLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.{Core, Lower}

  @moduletag timeout: :infinity

  # A core term the formatter can print: integer, atom, binary and `[]`
  # literals, and variables a program may read (not `_` or `_name`).
  @doc false
  def printable?({:lit, value}),
    do: is_integer(value) or is_atom(value) or is_binary(value) or value === []

  def printable?({:var, name}), do: is_atom(name) and Lower.readable?(name)

  def printable?({:op, op, a, b}),
    do: op in [:add, :sub, :mul, :eq, :ne, :lt, :gt, :le, :ge] and printable?(a) and printable?(b)

  def printable?({:not, a}), do: printable?(a)
  def printable?({:and, a, b}), do: printable?(a) and printable?(b)
  def printable?({:or, a, b}), do: printable?(a) and printable?(b)
  def printable?({:if, c, t, e}), do: printable?(c) and printable?(t) and printable?(e)
  def printable?(_expr), do: false

  # Whether `k` is the keyword key `name`, as written or as the
  # formatter wraps it.
  @doc false
  def key?(k, name), do: k === name or match?({:__block__, _meta, [^name]}, k)

  # What each form lowers to, given what its parts lower to: the core
  # terms `test/laws/meaning_test.exs` starts from. Parts that do not
  # lower are not this law's concern.
  @doc false
  def if_then_lowers?(c, t, meta, kd) do
    case {Lower.lower(c), Lower.lower(t)} do
      {{:ok, c1}, {:ok, t1}} ->
        Lower.lower({:if, meta, [c, [{kd, t}]]}) === {:ok, {:if, c1, t1, {:lit, nil}}}

      _parts ->
        true
    end
  end

  @doc false
  def if_else_lowers?(c, t, e, meta, kd, ke) do
    case {Lower.lower(c), Lower.lower(t), Lower.lower(e)} do
      {{:ok, c1}, {:ok, t1}, {:ok, e1}} ->
        Lower.lower({:if, meta, [c, [{kd, t}, {ke, e}]]}) === {:ok, {:if, c1, t1, e1}}

      _parts ->
        true
    end
  end

  @doc false
  def unless_then_lowers?(c, t, meta, kd) do
    case {Lower.lower(c), Lower.lower(t)} do
      {{:ok, c1}, {:ok, t1}} ->
        Lower.lower({:unless, meta, [c, [{kd, t}]]}) ===
          {:ok, {:if, {:not, c1}, t1, {:lit, nil}}}

      _parts ->
        true
    end
  end

  @doc false
  def unless_else_lowers?(c, t, e, meta, kd, ke) do
    case {Lower.lower(c), Lower.lower(t), Lower.lower(e)} do
      {{:ok, c1}, {:ok, t1}, {:ok, e1}} ->
        Lower.lower({:unless, meta, [c, [{kd, t}, {ke, e}]]}) ===
          {:ok, {:if, {:not, c1}, t1, e1}}

      _parts ->
        true
    end
  end

  @doc false
  def cond_lowers?(c, t, e, meta, m1, m2, kd, last) do
    case {Lower.lower(c), Lower.lower(t), Lower.lower(e)} do
      {{:ok, c1}, {:ok, t1}, {:ok, e1}} ->
        clauses = [{:->, m1, [[c], t]}, {:->, m2, [[last], e]}]
        Lower.lower({:cond, meta, [[{kd, clauses}]]}) === {:ok, {:if, c1, t1, e1}}

      _parts ->
        true
    end
  end

  # A `case` with a `true` and a `false` clause, in either order, on a
  # subject that lowers to a boolean, lowers to the `if` that runs the
  # `true` clause's body when the subject is `true`.
  @doc false
  # A law's variables are its function's parameters, one per part of the form.
  # credo:disable-for-next-line Credo.Check.Refactor.FunctionArity
  def case_lowers?(s, t, e, meta, m1, m2, kd, pt, pf) do
    case {Lower.lower(s), Lower.lower(t), Lower.lower(e)} do
      {{:ok, s1}, {:ok, t1}, {:ok, e1}} ->
        true_first = [{:->, m1, [[pt], t]}, {:->, m2, [[pf], e]}]
        false_first = [{:->, m1, [[pf], e]}, {:->, m2, [[pt], t]}]

        not Core.boolean?(s1) or
          (Lower.lower({:case, meta, [s, [{kd, true_first}]]}) === {:ok, {:if, s1, t1, e1}} and
             Lower.lower({:case, meta, [s, [{kd, false_first}]]}) === {:ok, {:if, s1, t1, e1}})

      _parts ->
        true
    end
  end

  # A `case` with a `true` or a `false` clause and then a wildcard, on a
  # subject that lowers to a boolean, lowers to the `if`.
  @doc false
  # credo:disable-for-next-line Credo.Check.Refactor.FunctionArity
  def case_wild_lowers?(s, t, e, meta, m1, m2, kd, pt, pf, w) do
    case {Lower.lower(s), Lower.lower(t), Lower.lower(e)} do
      {{:ok, s1}, {:ok, t1}, {:ok, e1}} ->
        true_first = [{:->, m1, [[pt], t]}, {:->, m2, [[w], e]}]
        false_first = [{:->, m1, [[pf], e]}, {:->, m2, [[w], t]}]

        not Core.boolean?(s1) or
          (Lower.lower({:case, meta, [s, [{kd, true_first}]]}) === {:ok, {:if, s1, t1, e1}} and
             Lower.lower({:case, meta, [s, [{kd, false_first}]]}) === {:ok, {:if, s1, t1, e1}})

      _parts ->
        true
    end
  end

  # A `case` with a clause for an atom and then a wildcard lowers to the
  # `if` on `==` with that atom, but for `true` or `false` on a boolean.
  @doc false
  # credo:disable-for-next-line Credo.Check.Refactor.FunctionArity
  def case_atom_lowers?(s, t, e, meta, m1, m2, kd, pa, a, w) do
    case {Lower.lower(s), Lower.lower(t), Lower.lower(e)} do
      {{:ok, s1}, {:ok, t1}, {:ok, e1}} ->
        clauses = [{:->, m1, [[pa], t]}, {:->, m2, [[w], e]}]

        (Core.boolean?(s1) and is_boolean(a)) or
          Lower.lower({:case, meta, [s, [{kd, clauses}]]}) ===
            {:ok, {:if, {:op, :eq, s1, {:lit, a}}, t1, e1}}

      _parts ->
        true
    end
  end

  # A `case` of two clauses whose patterns `Lower.pattern/1` models
  # lowers to the match chain its meaning law starts from
  # (`case_chain_lowers`), whatever the patterns, unless the first is an
  # atom, a string or `[]`, which may lower to an `if` (`case_atom_shape`
  # and the boolean laws), or a pattern binds a name twice, which the
  # core's matching cannot compare.
  @doc false
  # credo:disable-for-next-line Credo.Check.Refactor.FunctionArity
  def case_chain_lowers?(s, p1, t, p2, e, meta, m1, m2, kd) do
    case {Lower.lower(s), Lower.lower(t), Lower.lower(e), Lower.pattern(p1), Lower.pattern(p2)} do
      {{:ok, s1}, {:ok, t1}, {:ok, e1}, {:ok, q1}, {:ok, q2}} ->
        clauses = [{:->, m1, [[p1], t]}, {:->, m2, [[p2], e]}]

        atomic?(p1) or not distinct?(q1) or not distinct?(q2) or
          Lower.lower({:case, meta, [s, [{kd, clauses}]]}) ===
            {:ok, {:case, s1, {:match, q1, t1, {:match, q2, e1, {:fail}}}}}

      _parts ->
        true
    end
  end

  # `with p <- s do b end` lowers to the match its meaning law starts
  # from (`with_chain_lowers`), whatever the pattern.
  @doc false
  def with_lowers?(s, p, b, meta, m, kd) do
    case {Lower.lower(s), Lower.lower(b), Lower.pattern(p)} do
      {{:ok, s1}, {:ok, b1}, {:ok, q}} ->
        not distinct?(q) or
          Lower.lower({:with, meta, [{:<-, m, [p, s]}, [{kd, b}]]}) ===
            {:ok, {:case, s1, {:match, q, b1, {:subject}}}}

      _parts ->
        true
    end
  end

  # `with p1 <- s1, p2 <- s2 do b end`: the second clause is the first's
  # body, so it runs with the first's names bound, and either clause
  # gives back what it does not match.
  @doc false
  # credo:disable-for-next-line Credo.Check.Refactor.FunctionArity
  def with_two_lowers?(s1, p1, s2, p2, b, meta, m1, m2, kd) do
    case {Lower.lower(s1), Lower.lower(s2), Lower.lower(b), Lower.pattern(p1), Lower.pattern(p2)} do
      {{:ok, l1}, {:ok, l2}, {:ok, lb}, {:ok, q1}, {:ok, q2}} ->
        clauses = [{:<-, m1, [p1, s1]}, {:<-, m2, [p2, s2]}, [{kd, b}]]

        not distinct?(q1) or not distinct?(q2) or
          Lower.lower({:with, meta, clauses}) ===
            {:ok,
             {:case, l1, {:match, q1, {:case, l2, {:match, q2, lb, {:subject}}}, {:subject}}}}

      _parts ->
        true
    end
  end

  # Whether a clause's pattern is an atom, a string or `[]`, as written
  # or as the formatter wraps it.
  @doc false
  def atomic?({:__block__, _meta, [v]}), do: is_atom(v) or is_binary(v) or v === []
  def atomic?(v), do: is_atom(v) or is_binary(v) or v === []

  # Whether a core pattern binds each name once.
  @doc false
  def distinct?(q), do: Core.distinct?(Core.names(q, []))

  # `and`, `or` and `not`, on a left operand that lowers to a boolean,
  # lower to `&&`, `||` and `!`.
  @doc false
  def strict_lowers?(a, b, meta) do
    case {Lower.lower(a), Lower.lower(b)} do
      {{:ok, a1}, {:ok, b1}} ->
        not Core.boolean?(a1) or
          (Lower.lower({:and, meta, [a, b]}) === {:ok, {:and, a1, b1}} and
             Lower.lower({:or, meta, [a, b]}) === {:ok, {:or, a1, b1}} and
             Lower.lower({:not, meta, [a]}) === {:ok, {:not, a1}})

      _parts ->
        true
    end
  end

  # `is_nil(a)` lowers as `a == nil`.
  @doc false
  def nil_check_lowers?(a, meta) do
    case Lower.lower(a) do
      {:ok, a1} -> Lower.lower({:is_nil, meta, [a]}) === {:ok, {:op, :eq, a1, {:lit, nil}}}
      _part -> true
    end
  end

  # A literal lowers to itself, plain or as the formatter wraps it.
  @doc false
  def literal_lowers?(v, meta) do
    Lower.lower(v) === {:ok, {:lit, v}} and
      Lower.lower({:__block__, meta, [v]}) === {:ok, {:lit, v}}
  end

  # A variable lowers to its name if it is written in source, without a
  # context, and readable; a macro's variable is another one, refused.
  @doc false
  def variable_lowers?(name, meta, context) do
    case {context, Lower.readable?(name)} do
      {nil, true} -> Lower.lower({name, meta, context}) === {:ok, {:var, name}}
      _other -> Lower.lower({name, meta, context}) === :error
    end
  end

  # Whether a match, `left = right`, occurs in `code` outside node
  # metadata and outside the scopes Elixir confines a match's bindings
  # to: an `if`'s or `unless`'s clauses, a clause's body (in a `case`,
  # `cond`, `fn` or any other form of clauses), and the right operand of
  # `&&`, `||`, `and` and `or`, which run in a `case` clause of their
  # own. A binding there is not seen after the scope, so the core may
  # take the scope for one opaque call. A `cond`'s condition, which
  # `lower/1` lowers, is still looked in. A `with` is a scope as a whole,
  # and the body of the clause list `lower/1` reads one from is too.
  @doc false
  def matches?({:=, _meta, [_left, _right]}), do: true
  def matches?({:with, _meta, _args}), do: false
  def matches?({:if, _meta, [c, _clauses]}), do: matches?(c)
  def matches?({:unless, _meta, [c, _clauses]}), do: matches?(c)
  def matches?({:->, _meta, [head, _body]}), do: matches?(head)
  def matches?({:&&, _meta, [a, _b]}), do: matches?(a)
  def matches?({:||, _meta, [a, _b]}), do: matches?(a)
  def matches?({:and, _meta, [a, _b]}), do: matches?(a)
  def matches?({:or, _meta, [a, _b]}), do: matches?(a)
  def matches?({form, _meta, args}), do: matches?(form) or matches?(args)
  def matches?({a, b}), do: matches?(a) or matches?(b)
  def matches?([{:<-, _meta, _args} = clause, [{_key, _body}]]), do: matches?(clause)
  def matches?([head | tail]), do: matches?(head) or matches?(tail)
  def matches?(_leaf), do: false

  # Code that lowers binds nothing a later part of it reads, so every
  # variable the core reads has the one value the environment gives it.
  @doc false
  def binds_nothing?(code) do
    case Lower.lower(code) do
      {:ok, _term} -> not matches?(code)
      _error -> true
    end
  end

  # `lower/1`'s clauses take Lean more than its default budget to
  # translate (its equations), so the groups that reach it get more.
  laws "lowering and raising", options: [maxHeartbeats: 2_000_000] do
    postlude ["terms", "lowering", "lower"]

    # Lean cannot generate the unfolding equation of `lower/1` by
    # structural recursion: its variable clause's guard falls through to
    # the operator clauses its pattern overlaps.
    termination_suffix &Lower.lower/1, ~LEAN"termination_by sizeOf _0"

    # What the formatter prints, built around any original AST, lowers
    # back to exactly the term the checker accepted.
    law raise_lowers(expr, original),
      requires: printable?(expr),
      ensures: Lower.lower(Lower.raise_like(expr, original)) === {:ok, expr},
      proof: ~LEAN"exact LowerLaws.raise_lowers _ _ requires"

    # Each form lowers to the core term its meaning law starts from, its
    # keys written plainly or wrapped.
    law if_then_shape(c, t, meta, kd),
      requires: key?(kd, :do),
      ensures: if_then_lowers?(c, t, meta, kd),
      proof: ~LEAN"exact LowerLaws.if_then_shape _ _ _ _ requires"

    law if_else_shape(c, t, e, meta, kd, ke),
      requires: key?(kd, :do) and key?(ke, :else),
      ensures: if_else_lowers?(c, t, e, meta, kd, ke),
      proof: ~LEAN"exact LowerLaws.if_else_shape _ _ _ _ _ _ requires"

    law unless_then_shape(c, t, meta, kd),
      requires: key?(kd, :do),
      ensures: unless_then_lowers?(c, t, meta, kd),
      proof: ~LEAN"exact LowerLaws.unless_then_shape _ _ _ _ requires"

    law unless_else_shape(c, t, e, meta, kd, ke),
      requires: key?(kd, :do) and key?(ke, :else),
      ensures: unless_else_lowers?(c, t, e, meta, kd, ke),
      proof: ~LEAN"exact LowerLaws.unless_else_shape _ _ _ _ _ _ requires"

    law cond_shape(c, t, e, meta, m1, m2, kd, last),
      requires: key?(kd, :do) and key?(last, true),
      ensures: cond_lowers?(c, t, e, meta, m1, m2, kd, last),
      proof: ~LEAN"exact LowerLaws.cond_shape _ _ _ _ _ _ _ _ requires"

    law case_shape(s, t, e, meta, m1, m2, kd, pt, pf),
      requires: key?(kd, :do) and key?(pt, true) and key?(pf, false),
      ensures: case_lowers?(s, t, e, meta, m1, m2, kd, pt, pf),
      proof: ~LEAN"exact LowerLaws.case_shape _ _ _ _ _ _ _ _ _ requires"

    law case_wild_shape(s, t, e, meta, m1, m2, kd, pt, pf, w),
      requires: key?(kd, :do) and key?(pt, true) and key?(pf, false) and Lower.wildcard?(w),
      ensures: case_wild_lowers?(s, t, e, meta, m1, m2, kd, pt, pf, w),
      proof: ~LEAN"exact LowerLaws.case_wild_shape _ _ _ _ _ _ _ _ _ _ requires"

    law case_atom_shape(s, t, e, meta, m1, m2, kd, pa, a, w),
      requires:
        key?(kd, :do) and (is_atom(a) or is_binary(a) or a === []) and key?(pa, a) and
          Lower.wildcard?(w),
      ensures: case_atom_lowers?(s, t, e, meta, m1, m2, kd, pa, a, w),
      proof: ~LEAN"exact LowerLaws.case_atom_shape _ _ _ _ _ _ _ _ _ _ requires"

    law case_chain_shape(s, p1, t, p2, e, meta, m1, m2, kd),
      requires: key?(kd, :do),
      ensures: case_chain_lowers?(s, p1, t, p2, e, meta, m1, m2, kd),
      proof: ~LEAN"exact LowerLaws.case_chain_shape _ _ _ _ _ _ _ _ _ requires"

    law with_shape(s, p, b, meta, m, kd),
      requires: key?(kd, :do),
      ensures: with_lowers?(s, p, b, meta, m, kd),
      proof: ~LEAN"exact LowerLaws.with_shape _ _ _ _ _ _ requires"

    law with_two_shape(s1, p1, s2, p2, b, meta, m1, m2, kd),
      requires: key?(kd, :do),
      ensures: with_two_lowers?(s1, p1, s2, p2, b, meta, m1, m2, kd),
      proof: ~LEAN"exact LowerLaws.with_two_shape _ _ _ _ _ _ _ _ _ requires"

    law strict_shape(a, b, meta),
      ensures: strict_lowers?(a, b, meta),
      proof: ~LEAN"exact LowerLaws.strict_shape _ _ _"

    law nil_check_shape(a, meta),
      ensures: nil_check_lowers?(a, meta),
      proof: ~LEAN"exact LowerLaws.nil_check_shape _ _"

    law literal_shape(v, meta),
      requires: is_integer(v) or is_atom(v) or is_binary(v) or v === [],
      ensures: literal_lowers?(v, meta),
      proof: ~LEAN"exact LowerLaws.literal_shape _ _ requires"

    law variable_shape(name, meta, context),
      requires: is_atom(name) and is_atom(context),
      ensures: variable_lowers?(name, meta, context),
      proof: ~LEAN"exact LowerLaws.variable_shape _ _ _ requires"

    law binds_nothing(code),
      ensures: binds_nothing?(code),
      proof: ~LEAN"exact LowerLaws.binds_nothing _"
  end
end
