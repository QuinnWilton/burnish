defmodule Burnish.RewriteTest do
  use ExUnit.Case, async: true

  alias Burnish.Rewrite

  defp ast(source), do: Code.string_to_quoted!(source)

  test "prints what the steps give, laid out like the original" do
    original = ast("if !valid?(x), do: a, else: b")

    assert {:ok, printed} = Rewrite.rewrite(original, [{:if_not, []}])
    assert Macro.to_string(printed) == "if valid?(x) do\n  b\nelse\n  a\nend"
  end

  test "refuses steps the checker does not replay" do
    assert Rewrite.rewrite(ast("if c, do: a, else: b"), [{:if_not, []}]) == :error
    assert Rewrite.rewrite(ast("x = 1"), []) == :error
  end

  test "accepts a printed AST only if it lowers to what the steps give" do
    original = ast("if !c, do: a, else: b")
    steps = [{:if_not, []}]

    assert Rewrite.valid?(original, steps, ast("if c, do: b, else: a"))
    refute Rewrite.valid?(original, steps, ast("if c, do: a, else: b"))
    refute Rewrite.valid?(original, [], ast("if c, do: b, else: a"))
  end
end
