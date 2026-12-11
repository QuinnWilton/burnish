defmodule Burnish.LowerTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Burnish.Lower
  alias Burnish.Test.CoreGen

  test "lowers the forms the core models" do
    assert Lower.lower(quote(do: if(x, do: 1 + y, else: !z))) ==
             {:ok, {:if, {:var, :x}, {:op, :add, {:lit, 1}, {:var, :y}}, {:not, {:var, :z}}}}
  end

  test "refuses a subtree holding a call, which may raise" do
    assert Lower.lower(quote(do: f(x) + 0)) == :error
    assert Lower.lower(quote(do: not x)) == :error
  end

  property "lowering what raise_ast/2 builds gives back the expression" do
    check all(expr <- CoreGen.expr(), max_runs: 300) do
      assert Lower.lower(Lower.raise_ast(expr, [])) == {:ok, expr}
    end
  end
end
