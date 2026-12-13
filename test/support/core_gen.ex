defmodule Burnish.Test.CoreGen do
  @moduledoc false

  import StreamData

  # Core expressions over a few variables and small literals, with
  # zeroes, ones and repeated subterms common enough for the rules to
  # fire, `if`s on `==` with an atom or a string, the form a `case` on
  # one lowers to, `case`s and `with`s whose clauses bind `x` or `v`
  # (some giving back what they bound, some rebuilding what they
  # matched), tuples, and, where Elixir keeps a binding to its scope (an
  # `if`'s clauses, the right operand of `&&` and `||`), code that binds
  # a variable, which lowers there as a call.
  @spec expr() :: StreamData.t(Burnish.Core.t())
  def expr do
    literal = member_of([true, false, nil, :a, "a"])

    leaf =
      one_of([
        map(integer(0..3), &{:lit, &1}),
        constant({:lit, 0}),
        map(literal, &{:lit, &1}),
        map(member_of([:x, :y]), &{:var, &1}),
        constant({:var, :v}),
        map(member_of([:f, :g]), &{:call, {&1, [], []}}),
        constant({:call, {:is_atom, [], [:x]}}),
        constant({:call, starts_with()})
      ])

    tree(leaf, fn child ->
      scoped = frequency([{4, child}, {1, constant({:call, binds()})}])

      one_of([
        map(
          tuple({member_of([:add, :sub, :mul, :eq, :ne, :lt, :gt, :le, :ge]), child, child}),
          fn {op, a, b} ->
            {:op, op, a, b}
          end
        ),
        map(child, &{:not, &1}),
        map(tuple({member_of([:and, :or]), child, scoped}), fn {tag, a, b} -> {tag, a, b} end),
        map(tuple({child, scoped, scoped}), fn {c, t, e} -> {:if, c, t, e} end),
        map(tuple({child, scoped}), fn {c, t} -> {:if, c, t, t} end),
        map(tuple({child, literal, scoped, scoped}), fn {s, a, t, e} ->
          {:if, {:op, :eq, s, {:lit, a}}, t, e}
        end),
        map(tuple({member_of([:sub, :eq, :ne, :lt, :ge]), child}), fn {op, a} ->
          {:op, op, a, a}
        end),
        map(tuple({member_of([:and, :or]), child}), fn {tag, a} -> {tag, a, a} end),
        map(tuple({child, child}), fn {a, b} -> pair(a, b) end),
        map(tuple({child, pattern(), scoped, pattern(), scoped}), fn {s, p1, t1, p2, t2} ->
          {:case, s, {:match, p1, t1, {:match, p2, t2, {:fail}}}}
        end),
        map(tuple({child, pattern(), scoped}), fn {s, p, t} ->
          {:case, s, {:match, p, t, {:subject}}}
        end),
        map(tuple({child, pattern(), scoped, member_of([:x, :v])}), fn {s, p, t, n} ->
          {:case, s, {:match, p, t, {:match, {:pvar, n}, {:var, n}, {:fail}}}}
        end),
        map(tuple({child, literal, member_of([:x, :v]), rest(scoped)}), fn {s, l, n, rest} ->
          p = {:ptuple, {:pcons, {:plit, l}, {:pcons, {:pvar, n}, {:plit, []}}}}
          {:case, s, {:match, p, pair({:lit, l}, {:var, n}), rest}}
        end)
      ])
    end)
  end

  # A pattern: a variable, `_`, a literal, or a pair of a literal and a
  # variable, which only a pair the expressions build matches.
  defp pattern do
    literal = one_of([integer(0..2), member_of([true, false, nil, :a, "a"])])

    one_of([
      map(member_of([:x, :v]), &{:pvar, &1}),
      constant({:pwild}),
      map(literal, &{:plit, &1}),
      map(tuple({literal, member_of([:x, :v])}), fn {l, n} ->
        {:ptuple, {:pcons, {:plit, l}, {:pcons, {:pvar, n}, {:plit, []}}}}
      end)
    ])
  end

  # What follows a clause: the subject given back, as in a `with`, or a
  # last clause.
  defp rest(scoped) do
    one_of([
      constant({:subject}),
      map(tuple({pattern(), scoped}), fn {p, t} -> {:match, p, t, {:fail}} end)
    ])
  end

  defp pair(a, b), do: {:tuple, {:cons, a, {:cons, b, {:lit, []}}}}

  # Code that binds a variable: `z = f()` and then `z`.
  defp binds,
    do: {:__block__, [], [{:=, [], [{:z, [], nil}, {:f, [], []}]}, {:z, [], nil}]}

  # A String predicate with a literal pattern, which returns a boolean.
  defp starts_with,
    do: {{:., [], [{:__aliases__, [], [:String]}, :starts_with?]}, [], [:x, "a"]}

  # A world that answers the calls `expr/0` makes (`f()`, `g()`,
  # `is_atom(:x)` and `String.starts_with?(:x, "a")`, which return a
  # boolean, and the code that binds) in `env` after any history of up
  # to three calls, with small integers and booleans, or a raise, and
  # leaves some unanswered.
  @spec state(Burnish.Core.env()) :: StreamData.t(Burnish.Core.state())
  def state(env) do
    codes = [{:f, [], []}, {:g, [], []}, {:is_atom, [], [:x]}, starts_with(), binds()]

    keys =
      for history <- Enum.flat_map(0..3, &histories(codes, &1)),
          code <- codes,
          do: {code, Burnish.Core.visible(code, env), history}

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
