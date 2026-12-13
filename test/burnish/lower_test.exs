defmodule Burnish.LowerTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  import Burnish.Test.Runs, only: [runs: 1]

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

  property "lowering what raise_ast/2 builds gives back the expression" do
    check all(expr <- CoreGen.expr(), max_runs: runs(300)) do
      assert Lower.lower(Lower.raise_ast(expr, [])) == {:ok, expr}
    end
  end
end
