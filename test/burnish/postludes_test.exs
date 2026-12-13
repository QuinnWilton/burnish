defmodule Burnish.PostludesTest do
  use ExUnit.Case, async: true

  # Lynx audits the axioms each law's proof depends on, but a postlude's
  # theorem that no law uses, as the equations `Burnish.Defaults` and
  # `Burnish.Fusion` rest on, is only elaborated, and there `sorry` is a
  # warning. So no postlude may use it, nor anything else that proves
  # without a proof.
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
