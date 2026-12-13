defmodule Burnish.CountedLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # `Burnish.Fusion.fuse/2` writes a list `Enum.reduce/3` counts into
  # `%{}` with `Map.update(acc, key, 1, &(&1 + 1))` as
  # `Enum.frequencies_by/2`, or `Enum.frequencies/1` where the key is the
  # element, and a count of what `Enum.map/2` returns as a count by the
  # function. The postlude (`test/laws/counted`) proves each pair equal
  # on a proper list, with closures standing for the key and the function.

  @postlude Path.expand("counted/CountedLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  for theorem <- ~w(counted_by counted_fn counted_self counted_mapped) do
    unless File.read!(@postlude) =~ ~r/^theorem #{theorem}\b/m do
      raise "#{@postlude} proves no #{theorem}, an equation Burnish.Fusion rests on"
    end
  end

  # The two sides of each equation, so that the group translates them.
  @doc false
  def counted(xs, k),
    do: Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, k.(x), 1, &(&1 + 1)) end)

  @doc false
  def counted_fn(xs, k),
    do: Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, k.(x), 1, fn n -> n + 1 end) end)

  @doc false
  def by(xs, k), do: Enum.frequencies_by(xs, fn x -> k.(x) end)

  @doc false
  def counted_self(xs),
    do: Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, 1, &(&1 + 1)) end)

  @doc false
  def frequencies(xs), do: Enum.frequencies(xs)

  @doc false
  def mapped(xs, f), do: Enum.frequencies(Enum.map(xs, fn x -> f.(x) end))

  laws "counted" do
    postlude ["lists", "counted"]

    cutoff_impls Enumerable, except: [List]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError

    law reaches(xs, k),
      ensures:
        is_function(
          fn ->
            {counted(xs, k), counted_fn(xs, k), by(xs, k), counted_self(xs), frequencies(xs),
             mapped(xs, k)}
          end,
          0
        ),
      proof: ~LEAN"simp [«reaches:ensures/2», Erlang.erlang.«is_function/2»]"
  end
end
