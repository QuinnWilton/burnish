defmodule Burnish.UnionFind do
  @moduledoc """
  The e-graph's equivalence classes: a union-find over class ids.

  A union-find maps a class id to its parent. `find/2` follows a parent
  only when it is a smaller non-negative integer, and `union/3` always
  points the larger root at the smaller, so every chain of parents
  descends and ends. The check in `find/2` is the termination argument
  written into the code: Lean proves `find/2` terminates by the id
  alone, and a corrupted map can only cut a chain short, never loop.
  """

  @typedoc "Class ids to their parents."
  @type t() :: %{optional(non_neg_integer()) => non_neg_integer()}

  @doc "An empty union-find: every id is its own class."
  @spec new() :: t()
  def new, do: %{}

  @doc "The root of `id`'s class."
  @spec find(t(), term()) :: term()
  def find(uf, id) do
    case uf do
      %{^id => parent} when is_integer(parent) and parent >= 0 and parent < id ->
        find(uf, parent)

      _ ->
        id
    end
  end

  @doc "`uf` with the classes of `a` and `b` merged."
  @spec union(t(), non_neg_integer(), non_neg_integer()) :: t()
  def union(uf, a, b) do
    ra = find(uf, a)
    rb = find(uf, b)

    cond do
      ra == rb -> uf
      ra < rb -> Map.put(uf, rb, ra)
      true -> Map.put(uf, ra, rb)
    end
  end
end
