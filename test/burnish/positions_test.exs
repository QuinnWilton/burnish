defmodule Burnish.PositionsTest do
  use ExUnit.Case, async: true

  alias Burnish.Positions

  defp tried(source) do
    ast = Code.string_to_quoted!(source)

    for position <- Positions.positions(ast, Positions.aliased(ast)) do
      {:ok, expr} = Positions.at(ast, position)
      Macro.to_string(expr)
    end
  end

  test "a function's body is tried, not its head" do
    assert tried("def f(x + 0), do: x + 0") == ["x + 0"]
  end

  test "a match's right is tried, not its pattern" do
    assert tried("{a, b} = Map.get(m, 1 + 0)") == ["Map.get(m, 1 + 0)", "1 + 0"]
  end

  test "a call that may be a macro, and quoted code, have no arguments tried" do
    assert tried("assert x == 1 + 0") == ["assert x == 1 + 0"]
    assert tried("f(1 + 0)") == ["f(1 + 0)"]
    assert tried("quote do: 1 + 0") == []
  end

  test "a pipe's right call is not tried as an expression, only its arguments" do
    assert tried("(x + 0) |> Map.get(1 + 0)") == [
             "(x + 0) |> Map.get(1 + 0)",
             "x + 0",
             "1 + 0"
           ]
  end

  test "a name is a function only at a function's arity" do
    # `put_in/2` is a macro reading a path; `put_in/3` is a function.
    assert tried("put_in(m[1 + 0], v)") == ["put_in(m[1 + 0], v)"]
    assert tried("put_in(m, [:a], 1 + 0)") == ["put_in(m, [:a], 1 + 0)", "1 + 0"]
    # `elem/2` is Kernel's, but an imported `elem/1` may be a macro.
    assert tried("elem(1 + 0)") == ["elem(1 + 0)"]
  end

  test "a standard module's name aliased to another module may name macros" do
    assert tried("Map.get(m, 1 + 0)") == ["Map.get(m, 1 + 0)", "1 + 0"]

    for alias <- ["alias My.Map", "alias My.{Map}", "alias X, as: Map", "require X, as: Map"] do
      assert "Map.get(m, 1 + 0)" in tried("#{alias}\nMap.get(m, 1 + 0)")
      refute "1 + 0" in tried("#{alias}\nMap.get(m, 1 + 0)")
    end

    nested = "defmodule A do\n  defmodule Map do\n  end\n\n  def f(m), do: Map.get(m, 1 + 0)\nend"
    refute "1 + 0" in tried(nested)
  end

  test "put/3 replaces the code at a position" do
    ast = Code.string_to_quoted!("Map.get(1 + 0, y)")
    [_root, position | _rest] = Positions.positions(ast, [])
    assert {:ok, new} = Positions.put(ast, position, 1)
    assert Macro.to_string(new) == "Map.get(1, y)"
  end
end
