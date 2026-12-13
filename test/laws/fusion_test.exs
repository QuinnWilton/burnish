defmodule Burnish.FusionLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # `Burnish.Fusion.fuse/1` writes `Enum.map(xs, f) |> Map.new()` and
  # `Enum.into(Enum.map(xs, f), %{})` as `Map.new(xs, f)`. Like the
  # defaults, the claim is an equation between functions, stated in Lean
  # (`test/laws/fusion`): one law reaches the functions, and the
  # postlude proves the equations about them.

  @postlude Path.expand("fusion/FusionLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  # The equations `Burnish.Fusion` rests on: `Map.new/2` against
  # `Enum.map/2` and `Map.new/1` on each kind of subject, and
  # `Enum.into(_, %{})` against `Map.new/1` on what `Enum.map/2` returns.
  for theorem <- ~w(fused_not_map fused_struct fused_plain new_eq_into) do
    unless File.read!(@postlude) =~ ~r/^theorem #{theorem}\b/m do
      raise "#{@postlude} proves no #{theorem}, an equation Burnish.Fusion rests on"
    end
  end

  # Every function the equations relate, called, so that the group translates it.
  @doc false
  def reached(xs, f, list) do
    {Map.new(xs, f), Map.new(list), Enum.map(xs, f), Enum.into(list, %{})}
  end

  laws "fusion" do
    postlude "fusion"

    # Enumerating a list or a map is what the equations are about; any
    # other enumerable reaches the same `Enum.map/2` call on both sides.
    cutoff_impls Enumerable, except: [List, Map]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError

    # What `Map.new/1` and `Enum.into/2` do with anything but a list or
    # an empty map, which the equations never give them.
    cutoff &MapSet.new/1
    cutoff &MapSet.union/2
    cutoff_impls(Collectable)
    cutoff &Range.to_list/1

    law reaches(xs, f, list),
      ensures: is_function(fn -> reached(xs, f, list) end, 0),
      proof: ~LEAN"simp [«reaches:ensures/3», Erlang.erlang.«is_function/2»]"
  end
end
