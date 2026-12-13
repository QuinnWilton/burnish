defmodule Burnish.GroupedLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # Under the `:raises` relation, `Burnish.Fusion.fuse/2` writes a list
  # `Enum.reduce/3` that appends each element's value to its key's list
  # with `Map.update/4` as `Enum.group_by/3`. The postlude
  # (`test/laws/grouped`) proves that on a proper list whenever either
  # returns a map the other returns one with the same keys and values,
  # and so equal by `===`: the two bind their keys in different orders.

  @postlude Path.expand("grouped/GroupedLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  for theorem <- ~w(grouped_list) do
    unless File.read!(@postlude) =~ ~r/^theorem #{theorem}\b/m do
      raise "#{@postlude} proves no #{theorem}, a relation Burnish.Fusion rests on"
    end
  end

  # The two sides of the relation, so that the group translates them.
  @doc false
  def appended(xs),
    do: Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [v], &(&1 ++ [v])) end)

  @doc false
  def grouped(xs), do: Enum.group_by(xs, fn {k, _} -> k end, fn {_, v} -> v end)

  laws "grouped" do
    postlude ["lists", "grouped"]

    cutoff_impls Enumerable, except: [List]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    # `Enum.group_by/3`'s deprecated clause for a dictionary calls `Dict`,
    # which this Elixir no longer has.
    cutoff &:Dict.update/4
    cutoff Protocol.UndefinedError

    law reaches(xs),
      ensures: is_function(fn -> {appended(xs), grouped(xs)} end, 0),
      proof: ~LEAN"simp [«reaches:ensures/1», Erlang.erlang.«is_function/2»]"
  end
end
