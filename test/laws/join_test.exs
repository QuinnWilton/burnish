defmodule Burnish.JoinLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # Under the `:raises` relation, `Burnish.Fusion.fuse/2` writes
  # `Enum.join(Enum.map(xs, f), joiner)` as `Enum.map_join(xs, joiner,
  # f)`. The claim relates two functions, stated in Lean
  # (`test/laws/join`): one law reaches them, and the postlude proves
  # that whenever either returns a value the other returns it too, on a
  # list and on a map. A range, a struct and any other enumerable reach
  # code the postlude does not cover.

  @postlude Path.expand("join/JoinLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  for theorem <- ~w(joined_list joined_map) do
    unless File.read!(@postlude) =~ ~r/^theorem #{theorem}\b/m do
      raise "#{@postlude} proves no #{theorem}, a relation Burnish.Fusion rests on"
    end
  end

  # Every function the relation is between, called, so that the group translates it.
  @doc false
  def reached(xs, joiner, f, list) do
    {Enum.map_join(xs, joiner, f), Enum.map_join(xs, f), Enum.map(xs, f), Enum.join(list, joiner),
     Enum.join(list)}
  end

  laws "join" do
    postlude "join"

    # A list and a map are what the relation is proved on.
    cutoff_impls Enumerable, except: [List, Map]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError

    law reaches(xs, joiner, f, list),
      ensures: is_function(fn -> reached(xs, joiner, f, list) end, 0),
      proof: ~LEAN"simp [«reaches:ensures/4», Erlang.erlang.«is_function/2»]"
  end
end
