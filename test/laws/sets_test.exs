defmodule Burnish.SetsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # `Burnish.Fusion.fuse/1` writes `Enum.map(xs, f) |> MapSet.new()` as
  # `MapSet.new(xs, f)`. Apart from the fusion group, as `Enum.into/2`
  # calls `MapSet.new/1`, which calls back into `Enum`, a cycle Lynx
  # refuses.

  @postlude Path.expand("sets/SetsLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  unless File.read!(@postlude) =~ ~r/^theorem set_fused\b/m do
    raise "#{@postlude} proves no set_fused, the equation Burnish.Fusion rests on"
  end

  @doc false
  def reached(xs, f, list), do: {MapSet.new(xs, f), MapSet.new(list)}

  laws "sets" do
    postlude ["lists", "sets"]

    cutoff_impls Enumerable, except: [List, Map]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError
    cutoff &Range.to_list/1

    law reaches(xs, f, list),
      ensures: is_function(fn -> reached(xs, f, list) end, 0),
      proof: ~LEAN"simp [«reaches:ensures/3», Erlang.erlang.«is_function/2»]"
  end
end
