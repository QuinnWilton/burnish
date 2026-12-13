defmodule Burnish.PositionsTest do
  use ExUnit.Case, async: true

  alias Burnish.Positions

  defp tried(source) do
    ast = Code.string_to_quoted!(source)

    for position <- Positions.positions(ast, Positions.aliased(ast) ++ Positions.locals(ast)) do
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

  test "a pipe into a call that may be a macro has neither side tried" do
    # The macro receives the left as code: `dbg` prints it, and `assert`
    # quotes it in its failure message.
    assert tried("(x + 0) |> dbg()") == ["(x + 0) |> dbg()"]
    assert tried("!(a == b) |> assert()") == ["!(a == b) |> assert()"]
    assert tried("(x + 0) |> foo") == ["(x + 0) |> foo"]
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

  test "a local call to a function the file's one module defines has its arguments tried" do
    one = "defmodule A do\n  def f(m), do: g(1 + 0)\n  defp g(x, y \\\\ 2), do: x + y\nend"
    assert "1 + 0" in tried(one)

    # A macro of the module, a name it defines at another arity, a
    # second module in the file, and a `def` a `quote` writes for
    # another module leave the call untrusted.
    for source <- [
          "defmodule A do\n  def f(m), do: g(1 + 0)\n  defmacro g(x), do: x\nend",
          "defmodule A do\n  def f(m), do: g(1 + 0)\n  defp g(x, y), do: x + y\nend",
          "defmodule A do\n  def f(m), do: g(1 + 0)\n  defp g(x), do: x\nend\ndefmodule B do\nend",
          "defmodule A do\n  def f(m), do: g(1 + 0)\n  defmacro m, do: quote(do: def(g(x), do: x))\nend",
          # A script's code outside the module may import a macro `g`.
          "defmodule A do\n  def g(x), do: x\nend\nimport B\ng(1 + 0)"
        ] do
      refute "1 + 0" in tried(source)
    end
  end

  test "locals/1 gives an arity for each default a head leaves out" do
    ast =
      Code.string_to_quoted!("""
      defmodule A do
        def f(a, b \\\\ 1, c \\\\ 2) when is_atom(a), do: a
        def g, do: 1
        defp h(x)
        defp h(x), do: x
        def import(x), do: x
      end
      """)

    # A call `import(x)` is the special form, whatever the module defines.
    assert Enum.sort(Positions.locals(ast)) == [f: 1, f: 2, f: 3, g: 0, h: 1]
  end

  test "put/3 replaces the code at a position" do
    ast = Code.string_to_quoted!("Map.get(1 + 0, y)")
    [_root, position | _rest] = Positions.positions(ast, [])
    assert {:ok, new} = Positions.put(ast, position, 1)
    assert Macro.to_string(new) == "Map.get(1, y)"
  end
end
