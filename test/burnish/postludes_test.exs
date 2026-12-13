defmodule Burnish.PostludesTest do
  use ExUnit.Case, async: true

  # Lynx audits only the axioms a law's proof uses. A postlude theorem no
  # law uses, such as the equations `Burnish.Defaults` and `Burnish.Fusion`
  # rest on, is only elaborated, where `sorry` is just a warning.
  test "no postlude proves a theorem by sorry, admit or an axiom of its own" do
    paths = Path.wildcard(Path.expand("../laws/**/*.lean", __DIR__))

    assert paths != []

    for path <- paths do
      code =
        path
        |> File.read!()
        |> String.replace(~r{/-.*?-/}s, "")
        |> String.replace(~r{--.*$}m, "")

      refute code =~ ~r/\b(sorry|admit|axiom|native_decide)\b/,
             "#{Path.relative_to_cwd(path)} proves by something other than a proof"
    end
  end
end
