defmodule Burnish.FormatterTest do
  use ExUnit.Case, async: true

  alias Burnish.Formatter

  defp format(source), do: Formatter.format(source, [])

  test "simplifies an evaluated expression, keeping comments and layout" do
    source = """
    def f(x) do
      # Either way, one.
      if x, do: 1 + 0, else: 1
    end
    """

    assert format(source) == """
           def f(x) do
             # Either way, one.
             1
           end
           """
  end

  test "keeps the layout of what a rewrite leaves alone" do
    assert format("def f(x, y), do: if(x, do: y, else: 2 * 0 + 2)\n") ==
             "def f(x, y), do: if(x, do: y, else: 2)\n"
  end

  test "leaves macro arguments alone, as a macro sees them as code" do
    source = """
    test "sums" do
      assert x == 4 + 0
      expr(1 + 0)
    end
    """

    assert format(source) == source
  end

  test "leaves patterns, guards and quoted code alone" do
    source = """
    def f(x) when x + 0 > 1 do
      quote do
        unquote(x) + 0
      end
    end
    """

    assert format(source) == source
  end

  test "keeps constants as written: folding would hide where they came from" do
    assert format("def f, do: 60 + 60 + 345\n") == "def f, do: 60 + 60 + 345\n"
  end

  test "leaves a file that redefines Kernel's operators alone" do
    source = """
    defmodule M do
      import Kernel, except: [+: 2]
      def f, do: 1 + 0
    end
    """

    assert format(source) == source
  end

  test "prints a file with nothing to simplify as Elixir's formatter does" do
    for file <- Path.wildcard("lib/**/*.ex") do
      source = File.read!(file)
      assert format(source) == IO.iodata_to_binary([Code.format_string!(source), ?\n]), file
    end
  end

  test "is idempotent" do
    once = format("def f(x), do: if(x, do: 1 + 0 + 0, else: 1)\n")
    assert format(once) == once
  end
end
