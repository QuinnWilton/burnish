defmodule Burnish.PositionsTest do
  use ExUnit.Case, async: true

  alias Burnish.Positions

  defp tried(source) do
    ast = Code.string_to_quoted!(source)

    for position <- Positions.positions(ast) do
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

  test "put/3 replaces the code at a position" do
    ast = Code.string_to_quoted!("Map.get(1 + 0, y)")
    [_root, position | _rest] = Positions.positions(ast)
    assert {:ok, new} = Positions.put(ast, position, 1)
    assert Macro.to_string(new) == "Map.get(1, y)"
  end
end
