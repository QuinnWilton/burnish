defmodule Burnish.ReversedLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # `Burnish.Fusion.fuse/2` writes a list that `Enum.reduce/3` conses up
  # from `[]` and `Enum.reverse/1` turns around as `Enum.map/2`, or as a
  # `for` with a filter where the step skips an element. The postlude
  # (`test/laws/reversed`) proves each pair equal on a proper list, with
  # closures standing for the step's parts.

  @postlude Path.expand("reversed/ReversedLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  for theorem <- ~w(reversed_map reversed_if reversed_keep reversed_drop) do
    unless File.read!(@postlude) =~ ~r/^theorem #{theorem}\b/m do
      raise "#{@postlude} proves no #{theorem}, an equation Burnish.Fusion rests on"
    end
  end

  # The two sides of each equation, so that the group translates them.
  @doc false
  def consed(xs, f), do: Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [f.(x) | acc] end))

  @doc false
  def mapped(xs, f), do: Enum.map(xs, fn x -> f.(x) end)

  @doc false
  def consed_if(xs, c, a, b) do
    xs
    |> Enum.reduce([], fn x, acc -> if c.(x), do: [a.(x) | acc], else: [b.(x) | acc] end)
    |> Enum.reverse()
  end

  @doc false
  def mapped_if(xs, c, a, b), do: Enum.map(xs, fn x -> if c.(x), do: a.(x), else: b.(x) end)

  @doc false
  def kept(xs, c, f) do
    xs
    |> Enum.reduce([], fn x, acc -> if c.(x), do: [f.(x) | acc], else: acc end)
    |> Enum.reverse()
  end

  @doc false
  def comprehended(xs, c, f), do: for(x <- xs, c.(x), do: f.(x))

  @doc false
  def dropped(xs, c, f) do
    xs
    |> Enum.reduce([], fn x, acc -> if c.(x), do: acc, else: [f.(x) | acc] end)
    |> Enum.reverse()
  end

  @doc false
  def comprehended_not(xs, c, f), do: for(x <- xs, !c.(x), do: f.(x))

  laws "reversed" do
    postlude ["lists", "reversed"]

    cutoff_impls Enumerable, except: [List]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError

    law reaches(xs, f, c, a, b),
      ensures:
        is_function(
          fn ->
            {consed(xs, f), mapped(xs, f), consed_if(xs, c, a, b), mapped_if(xs, c, a, b),
             kept(xs, c, f), comprehended(xs, c, f), dropped(xs, c, f),
             comprehended_not(xs, c, f)}
          end,
          0
        ),
      proof: ~LEAN"simp [«reaches:ensures/5», Erlang.erlang.«is_function/2»]"
  end
end
