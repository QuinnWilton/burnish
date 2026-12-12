defmodule Burnish.LowerTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Burnish.Lower
  alias Burnish.Test.CoreGen

  test "lowers the forms the core models" do
    assert Lower.lower(quote(do: if(x, do: 1 + y, else: !z))) ==
             {:ok, {:if, {:var, :x}, {:op, :add, {:lit, 1}, {:var, :y}}, {:not, {:var, :z}}}}
  end

  test "lowers other code as a call, and refuses code that binds" do
    call = quote(do: f(x))

    assert Lower.lower(quote(do: unquote(call) + 0)) ==
             {:ok, {:op, :add, {:call, call}, {:lit, 0}}}

    assert Lower.lower(quote(do: not x)) == {:ok, {:call, quote(do: not x)}}
    # `y` would be bound for the code after the match.
    assert Lower.lower(quote(do: f(y = 1) + y)) == :error
  end

  property "lowering what raise_ast/2 builds gives back the expression" do
    check all(expr <- CoreGen.expr(), max_runs: 300) do
      assert Lower.lower(Lower.raise_ast(expr, [])) == {:ok, expr}
    end
  end
end
