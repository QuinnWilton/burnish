defmodule Burnish.UnionFindLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.UnionFind

  @moduletag timeout: :infinity

  # Whether `x` and `y` are in one class of `uf`.
  @doc false
  def same?(uf, x, y), do: UnionFind.find(uf, x) === UnionFind.find(uf, y)

  # Whether `x` is a class id.
  @doc false
  def id?(x), do: is_integer(x) and x >= 0

  laws "the union-find" do
    postlude "union_find"

    # find/2 descends by the id, but Lean cannot see its guard: its
    # termination is proved in the postlude instead.
    termination_suffix &UnionFind.find/2, ~LEAN"partial_fixpoint"

    law find_idempotent(uf, x),
      requires: is_map(uf),
      ensures: UnionFind.find(uf, UnionFind.find(uf, x)) === UnionFind.find(uf, x),
      proof: ~LEAN"exact UnionFindLaws.find_idempotent _ _ requires"

    # A union joins the classes of its two ids...
    law union_joins(uf, a, b),
      requires: is_map(uf) and id?(a) and id?(b),
      ensures: same?(UnionFind.union(uf, a, b), a, b),
      proof: ~LEAN"exact UnionFindLaws.union_joins _ _ _ requires"

    # ...keeps every class it had joined...
    law union_keeps(uf, a, b, x, y),
      requires: is_map(uf) and id?(a) and id?(b) and same?(uf, x, y),
      ensures: same?(UnionFind.union(uf, a, b), x, y),
      proof: ~LEAN"exact UnionFindLaws.union_keeps _ _ _ _ _ canonical_x canonical_y requires"

    # ...and joins nothing else: ids it puts in one class were already
    # in one, or one was in `a`'s class and the other in `b`'s.
    law union_only(uf, a, b, x, y),
      requires: is_map(uf) and id?(a) and id?(b) and same?(UnionFind.union(uf, a, b), x, y),
      ensures:
        same?(uf, x, y) or (same?(uf, x, a) and same?(uf, y, b)) or
          (same?(uf, x, b) and same?(uf, y, a)),
      proof: ~LEAN"exact UnionFindLaws.union_only _ _ _ _ _ canonical_x canonical_y requires"
  end
end
