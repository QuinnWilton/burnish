defmodule Burnish.ClosuresLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Burnish.Test.Outcome

  @moduletag timeout: :infinity

  # Whether a closure's body could join the core as a binder, as far as
  # the proofs go (`docs/research.md`): the meaning a core form
  # `{:map, xs, {:fn, x, body}}` would have, run against Elixir's own
  # enumeration of a list with a closure, for any body at all. The
  # engine has no such form; this group states only that its meaning law
  # would hold.

  # The body's outcome for each element of the list in turn, with `x`
  # bound to it and the state threaded through, the first raise ending
  # the map: what `Core.eval/3` would do for the form.
  @doc false
  def core_map([], _x, _body, _env, s), do: {{:ok, []}, s}

  def core_map([v | vs], x, body, env, s) do
    case outcome(body, Map.put(env, x, v), s) do
      {{:ok, r}, s1} ->
        case core_map(vs, x, body, env, s1) do
          {{:ok, rs}, s2} -> {{:ok, [r | rs]}, s2}
          other -> other
        end

      other ->
        other
    end
  end

  # Elixir's enumeration of the list, the closure computing the body's
  # outcome for each element: `Enum.map_reduce/3` threads the state, as
  # the world threads it through the calls a real body makes, and a raise
  # leaves the enumeration as an exception leaves `Enum.map/2`.
  @doc false
  def elixir_map(xs, x, body, env, s) do
    {rs, s} =
      Enum.map_reduce(xs, s, fn v, s ->
        case outcome(body, Map.put(env, x, v), s) do
          {{:ok, r}, s1} -> {r, s1}
          other -> throw({:stopped, other})
        end
      end)

    {{:ok, rs}, s}
  catch
    {:stopped, other} -> other
  end

  @doc false
  def proper_list?([]), do: true
  def proper_list?([_ | tail]), do: proper_list?(tail)
  def proper_list?(_xs), do: false

  laws "a closure in the core" do
    postlude ["semantics", "closures"]

    cutoff_impls Enumerable, except: [List]

    law map_means(xs, x, body, env, s),
      requires: proper_list?(xs) and is_map(env),
      ensures: elixir_map(xs, x, body, env, s) === core_map(xs, x, body, env, s),
      proof:
        ~LEAN"exact ⟨0, fun _ _ => by simp only [Lynx.apply_eq]; exact ClosuresLaws.map_means _ _ _ _ _ _ requires⟩"
  end
end
