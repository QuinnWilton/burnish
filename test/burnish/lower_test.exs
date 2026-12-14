defmodule Burnish.LowerTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  import Burnish.Test.Runs, only: [runs: 1]

  import ExUnit.CaptureIO, only: [with_io: 2]

  alias Burnish.Lower
  alias Burnish.Test.CoreGen

  # Source as the formatter reads it: `quote` gives its variables the
  # test module as their context, which makes them other variables.
  defp ast(source), do: Code.string_to_quoted!(source)

  test "lowers the forms the core models" do
    assert Lower.lower(ast("if(x, do: 1 + y, else: !z)")) ==
             {:ok, {:if, {:var, :x}, {:op, :add, {:lit, 1}, {:var, :y}}, {:not, {:var, :z}}}}

    assert Lower.lower(ast("x != 1")) == {:ok, {:op, :ne, {:var, :x}, {:lit, 1}}}
  end

  test "refuses a variable a macro built, whose context makes it another variable" do
    assert Lower.lower(quote(do: x)) == :error
    assert Lower.lower(ast("x")) == {:ok, {:var, :x}}
  end

  # `{a | b}` parses as a tuple of one `|`, which Elixir refuses in a
  # pattern; as a list pattern it would match any non-empty tuple.
  test "refuses a tuple pattern whose elements are not a proper list" do
    assert Lower.pattern(ast("{a | b}")) == :error
    assert Lower.pattern(ast("{a, b, c}")) |> elem(0) == :ok
    assert {:ok, {:call, _code}} = Lower.lower(ast("case v do\n  {a | b} -> b\n  _ -> 0\nend"))
  end

  # The deprecated form is the subject here.
  # credo:disable-for-lines:12 Credo.Check.Refactor.UnlessWithElse
  test "lowers unless as an if over a negation, as Kernel defines it" do
    assert Lower.lower(ast("unless(x, do: 1, else: 2)")) ==
             {:ok, {:if, {:not, {:var, :x}}, {:lit, 1}, {:lit, 2}}}

    # Elixir rejects `else` before `do`, so there is no meaning to keep.
    assert Lower.lower(ast("unless(x, else: 2, do: 1)")) == :error
    assert Lower.lower(ast("if(x, else: 2, do: 1)")) == :error

    assert Lower.lower(ast("unless(x, do: 1)")) ==
             {:ok, {:if, {:not, {:var, :x}}, {:lit, 1}, {:lit, nil}}}
  end

  test "lowers other code as a call, and refuses code that binds" do
    call = quote(do: f(x))

    assert Lower.lower(quote(do: unquote(call) + 0)) ==
             {:ok, {:op, :add, {:call, call}, {:lit, 0}}}

    assert Lower.lower(quote(do: not x)) == {:ok, {:call, quote(do: not x)}}

    # Credo flags this cond as code; here it is data, so it is a string.
    one_condition =
      Code.string_to_quoted!("""
      cond do
        x -> 1
        true -> 2
      end
      """)

    assert Lower.lower(one_condition) == {:ok, {:if, {:var, :x}, {:lit, 1}, {:lit, 2}}}

    more_conditions =
      Code.string_to_quoted!("""
      cond do
        x -> 1
        y -> 2
        true -> 3
      end
      """)

    assert Lower.lower(more_conditions) ==
             {:ok, {:if, {:var, :x}, {:lit, 1}, {:if, {:var, :y}, {:lit, 2}, {:lit, 3}}}}

    # Without a final `true` it raises when no condition holds: a call.
    no_default = Code.string_to_quoted!("cond do\n  x -> 1\n  y -> 2\n  z -> 3\nend")
    assert Lower.lower(no_default) == {:ok, {:call, no_default}}

    # A condition's binding reaches its body, so a match there is refused.
    binding = Code.string_to_quoted!("cond do\n  x -> 1\n  (z = y) -> z\n  true -> 3\nend")
    assert Lower.lower(binding) == :error

    # `y` would be bound for the code after the match.
    assert Lower.lower(quote(do: f(y = 1) + y)) == :error
  end

  # Whether Elixir compiles `code`, which reads `y` after it, with `y`
  # still bound.
  defp sees_binding?(code) do
    ExUnit.CaptureIO.capture_io(:stderr, fn ->
      send(self(), {:compiled, match?({_, _}, Code.eval_string("c = true\n#{code}\ny"))})
    end)

    receive do
      {:compiled, compiled?} -> compiled?
    end
  rescue
    CompileError -> false
  end

  test "takes as a scope only what Elixir keeps a binding to" do
    # Each scope `Lower` lowers code that binds in as a call: a binding
    # there is not seen after it.
    for code <- [
          "if c, do: (y = 1), else: (y = 2)",
          "unless c, do: (y = 1), else: (y = 2)",
          "case c do\n  true -> y = 1\n  _ -> y = 2\nend",
          "cond do\n  c -> y = 1\n  true -> y = 2\nend",
          "c && (y = 1)",
          "c || (y = 1)",
          "c and (y = 1)",
          "c or (y = 1)"
        ] do
      refute sees_binding?(code), code
      assert {:ok, _term} = Lower.lower(ast(code)), code
    end

    # A case's subject is no such scope, and `Lower` refuses a match there.
    assert sees_binding?("case (y = c) do\n  _ -> :ok\nend")
    assert Lower.lower(ast("case (y = c) do\n  true -> 1\n  false -> 2\nend")) == :error

    # A cond's condition binds for its clause's body, so `Lower` refuses
    # a match there too, though it is not seen after the cond.
    assert Lower.lower(ast("cond do\n  (y = c) -> y\n  true -> 2\nend")) == :error
  end

  # A pattern burnish models, as Elixir's AST, and a value to match it
  # against, from the same few leaves so that they often match.
  defp pattern_ast do
    leaf =
      one_of([
        member_of([:x, :y, :_, :_z]) |> map(&{&1, [], nil}),
        member_of([0, 1, :a, nil, "a", []])
      ])

    tree(leaf, fn child ->
      one_of([
        map(tuple({child, child}), & &1),
        map(list_of(child, max_length: 3), &{:{}, [], &1}),
        list_of(child, max_length: 3),
        map(tuple({child, child}), fn {h, t} -> [{:|, [], [h, t]}] end)
      ])
    end)
  end

  defp value do
    leaf = member_of([0, 1, 1.0, :a, nil, "a", [], :b])

    tree(leaf, fn child ->
      one_of([
        map(list_of(child, max_length: 3), &List.to_tuple/1),
        list_of(child, max_length: 3),
        map(tuple({child, child}), fn {h, t} -> [h | t] end)
      ])
    end)
  end

  # A value of the pattern's shape, its variables filled in at random, so
  # that a match turns on the variables and literals alone.
  defp instance({name, _meta, nil}) when is_atom(name), do: value()
  defp instance({:{}, _meta, elements}), do: map(instance(elements), &List.to_tuple/1)
  defp instance({a, b}), do: map(tuple({instance(a), instance(b)}), & &1)

  defp instance([{:|, _meta, [h, t]}]),
    do: map(tuple({instance(h), instance(t)}), fn {h, t} -> [h | t] end)

  defp instance([h | t]), do: map(tuple({instance(h), instance(t)}), fn {h, t} -> [h | t] end)
  defp instance(literal), do: constant(literal)

  property "a pattern matches in the core as it does in Elixir" do
    check all(
            ast <- pattern_ast(),
            value <- one_of([value(), instance(ast)]),
            max_runs: runs(500)
          ) do
      case Lower.pattern(ast) do
        {:ok, pattern} ->
          names = Burnish.Core.names(pattern, [])

          if Burnish.Core.distinct?(names) do
            clauses = [
              {:->, [], [[ast], {:ok, {:binding, [], []}}]},
              {:->, [], [[{:_, [], nil}], :error]}
            ]

            # Elixir warns of a repeated `_z`, which is what the case checks.
            {elixir, _binding} =
              with_io(:stderr, fn ->
                Code.eval_quoted({:case, [], [Macro.escape(value), [do: clauses]]})
              end)
              |> elem(0)

            core =
              with {:ok, env} <- Burnish.Core.match(pattern, value, %{}),
                   do: {:ok, Map.new(names, &{&1, Map.fetch!(env, &1)})}

            elixir =
              with {:ok, binding} <- elixir,
                   do: {:ok, Map.new(names, &{&1, Keyword.fetch!(binding, &1)})}

            assert core == elixir
          end

        :error ->
          :ok
      end
    end
  end

  property "lowering what raise_ast/2 builds gives back the expression" do
    check all(expr <- CoreGen.expr(), not as_if?(expr), max_runs: runs(300)) do
      assert Lower.lower(Lower.raise_ast(expr, [])) == {:ok, expr}
    end
  end

  # A `case` whose first clause is an atom, a string or `[]` may lower
  # as the `if` it means.
  defp as_if?({:case, _s, {:match, {:plit, a}, _t, _rest}})
       when is_atom(a) or is_binary(a) or a == [],
       do: true

  defp as_if?(expr) when is_tuple(expr),
    do: expr |> Tuple.to_list() |> Enum.any?(&as_if?/1)

  defp as_if?(_leaf), do: false
end
