defmodule Burnish.Test.CoreGen do
  @moduledoc false

  import StreamData

  # Core expressions over a few variables and small literals, with
  # zeroes, ones and repeated subterms common enough for the rules to
  # fire.
  @spec expr() :: StreamData.t(Burnish.Core.t())
  def expr do
    leaf =
      one_of([
        map(integer(0..3), &{:lit, &1}),
        constant({:lit, 0}),
        map(member_of([true, false, nil, :a]), &{:lit, &1}),
        map(member_of([:x, :y]), &{:var, &1})
      ])

    tree(leaf, fn child ->
      one_of([
        map({member_of([:add, :sub, :mul, :eq]), child, child}, fn {op, a, b} ->
          {:op, op, a, b}
        end),
        map(child, &{:not, &1}),
        map({member_of([:and, :or]), child, child}, fn {tag, a, b} -> {tag, a, b} end),
        map({child, child, child}, fn {c, t, e} -> {:if, c, t, e} end),
        map({child, child}, fn {c, t} -> {:if, c, t, t} end),
        map({member_of([:sub, :eq]), child}, fn {op, a} -> {:op, op, a, a} end),
        map({member_of([:and, :or]), child}, fn {tag, a} -> {tag, a, a} end)
      ])
    end)
  end

  @spec env() :: StreamData.t(map())
  def env do
    fixed_map(%{
      x: one_of([integer(-3..3), constant(1.5), constant(:a), constant(nil)]),
      y: one_of([integer(-3..3), constant(true), constant(false)])
    })
  end
end
