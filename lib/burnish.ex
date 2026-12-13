defmodule Burnish do
  @moduledoc """
  A `mix format` plugin that simplifies Elixir as it formats it, where
  every rewrite it prints is checked by code proved correct in Lean.

  To use it, name `Burnish.Formatter` as a plugin in `.formatter.exs`.
  Its options are documented there.

  The rest of the modules are how it works, in the order a rewrite
  passes through them:

    * `Burnish.Positions` finds the expressions Elixir is known to
      evaluate, the only places burnish rewrites.
    * `Burnish.Lower` translates each one into `Burnish.Core`, a small
      language with a semantics every rule is proved against. Library
      calls go through `Burnish.Fusion` and `Burnish.Defaults` on the
      way.
    * `Burnish.Simplify` searches for a smaller equivalent with an
      e-graph (`Burnish.EGraph`, `Burnish.UnionFind`) and asks it to
      explain the result as a list of steps.
    * `Burnish.Check` replays those steps, deciding each rule's side
      conditions itself.
    * `Burnish.Rewrite` prints the checked term back to Elixir and
      accepts the result only if it lowers to exactly that term.

  The guide "How burnish works" walks through all of this with
  examples.
  """
end
