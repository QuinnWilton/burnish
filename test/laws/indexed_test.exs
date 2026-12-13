defmodule Burnish.IndexedLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # `Burnish.Fusion.fuse/1` writes `Enum.with_index(xs) |> Enum.map(fn
  # {x, i} -> body end)` as `Enum.with_index(xs, fn x, i -> body end)`
  # where `xs` is a proper list by its syntax. The postlude
  # (`test/laws/indexed`) proves the two call the function alike on a
  # proper list, and the laws below that each call `Fusion.list_calls/0`
  # names returns one.

  @postlude Path.expand("indexed/IndexedLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  unless File.read!(@postlude) =~ ~r/^theorem indexed_list\b/m do
    raise "#{@postlude} proves no indexed_list, the equation Burnish.Fusion rests on"
  end

  Module.register_attribute(__MODULE__, :list_laws, accumulate: true)

  @list_laws {:String, :split, 2}
  @list_laws {:Tuple, :to_list, 1}

  if Enum.sort(@list_laws) != Enum.sort(Burnish.Fusion.list_calls()) do
    raise "the list laws do not cover Burnish.Fusion.list_calls/0 exactly"
  end

  @doc false
  def proper_list?([]), do: true
  def proper_list?([_ | tail]), do: proper_list?(tail)
  def proper_list?(_xs), do: false

  @doc false
  def split_list?({s, p}) do
    proper_list?(String.split(s, p))
  catch
    _kind, _reason -> true
  end

  @doc false
  def to_list_list?(t) do
    proper_list?(Tuple.to_list(t))
  catch
    _kind, _reason -> true
  end

  # The two sides of the equation, so that the group translates them.
  @doc false
  def indexed_map(xs, f), do: Enum.map(Enum.with_index(xs), fn {x, i} -> f.(x, i) end)

  @doc false
  def indexed(xs, f), do: Enum.with_index(xs, f)

  laws "indexed" do
    postlude "indexed"

    cutoff_impls Enumerable, except: [List]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError
    # `String.split/2` on a binary pattern other than `""` goes straight
    # to `:binary.split/3`; the law never reaches the regex, empty
    # pattern or parts-and-trim clauses.
    cutoff &Regex.split/3
    cutoff &String.split_each/4
    cutoff &:binary.compile_pattern/1
    cutoff &:unicode_util.gc/1

    law reaches(xs, f),
      ensures: is_function(fn -> {indexed_map(xs, f), indexed(xs, f)} end, 0),
      proof: ~LEAN"simp [«reaches:ensures/2», Erlang.erlang.«is_function/2»]"

    law split_list(s, p),
      requires: is_binary(p) and byte_size(p) > 0,
      ensures: split_list?({s, p}),
      proof:
        ~LEAN"exact ⟨0, fun _ _ => by simp only [Lynx.apply_eq]; exact IndexedLaws.split_list _ _ _ requires⟩"

    law to_list_list(t),
      ensures: to_list_list?(t),
      proof: ~LEAN"exact IndexedLaws.to_list_list _"
  end
end
