defmodule Burnish.Test.CoreGen do
  @moduledoc false

  import StreamData

  # Core expressions over a few variables and small literals, with
  # zeroes, ones and repeated subterms common enough for the rules to
  # fire, `if`s on `==` with an atom or a string, the form a `case` on
  # one lowers to, and, where Elixir keeps a binding to its scope (an
  # `if`'s clauses, the right operand of `&&` and `||`), code that binds
  # a variable, which lowers there as a call.
  @spec expr() :: StreamData.t(Burnish.Core.t())
  def expr do
    leaf =
      one_of([
        map(integer(0..3), &{:lit, &1}),
        constant({:lit, 0}),
        map(member_of([true, false, nil, :a, "a"]), &{:lit, &1}),
        map(member_of([:x, :y]), &{:var, &1}),
        map(member_of([:f, :g]), &{:call, {&1, [], []}}),
        constant({:call, {:is_atom, [], [:x]}}),
        constant({:call, starts_with()})
      ])

    tree(leaf, fn child ->
      scoped = frequency([{4, child}, {1, constant({:call, binds()})}])

      one_of([
        map({member_of([:add, :sub, :mul, :eq, :ne, :lt, :gt, :le, :ge]), child, child}, fn {op,
                                                                                             a, b} ->
          {:op, op, a, b}
        end),
        map(child, &{:not, &1}),
        map({member_of([:and, :or]), child, scoped}, fn {tag, a, b} -> {tag, a, b} end),
        map({child, scoped, scoped}, fn {c, t, e} -> {:if, c, t, e} end),
        map({child, scoped}, fn {c, t} -> {:if, c, t, t} end),
        map({child, member_of([true, false, nil, :a, "a"]), scoped, scoped}, fn {s, a, t, e} ->
          {:if, {:op, :eq, s, {:lit, a}}, t, e}
        end),
        map({member_of([:sub, :eq, :ne, :lt, :ge]), child}, fn {op, a} -> {:op, op, a, a} end),
        map({member_of([:and, :or]), child}, fn {tag, a} -> {tag, a, a} end)
      ])
    end)
  end

  # Code that binds a variable: `z = f()` and then `z`.
  defp binds,
    do: {:__block__, [], [{:=, [], [{:z, [], nil}, {:f, [], []}]}, {:z, [], nil}]}

  # A String predicate with a literal pattern, which returns a boolean.
  defp starts_with,
    do: {{:., [], [{:__aliases__, [], [:String]}, :starts_with?]}, [], [:x, "a"]}

  # A world that answers the calls `expr/0` makes (`f()`, `g()`,
  # `is_atom(:x)` and `String.starts_with?(:x, "a")`, which return a
  # boolean, and the code that binds) after any history of up to three calls, with small integers
  # and booleans, or a raise, and leaves some unanswered.
  @spec state() :: StreamData.t(Burnish.Core.state())
  def state do
    codes = [{:f, [], []}, {:g, [], []}, {:is_atom, [], [:x]}, starts_with(), binds()]

    keys =
      for history <- Enum.flat_map(0..3, &histories(codes, &1)),
          code <- codes,
          do: {code, history}

    answer =
      frequency([
        {6, map(one_of([integer(-2..2), boolean()]), &{:ok, &1})},
        {1, constant({:raise, :error, :boom})},
        {1, constant(:unanswered)}
      ])

    map(list_of(answer, length: length(keys)), fn answers ->
      world =
        for {key, answer} <- Enum.zip(keys, answers),
            answer != :unanswered,
            into: %{},
            do: {key, answer}

      {world, []}
    end)
  end

  defp histories(_codes, 0), do: [[]]

  defp histories(codes, n),
    do: for(history <- histories(codes, n - 1), code <- codes, do: [code | history])

  @spec env() :: StreamData.t(map())
  def env do
    fixed_map(%{
      x: one_of([integer(-3..3), constant(1.5), constant(:a), constant(nil), constant("a")]),
      y: one_of([integer(-3..3), constant(true), constant(false)])
    })
  end
end
