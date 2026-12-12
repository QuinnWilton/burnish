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
        map(member_of([:x, :y]), &{:var, &1}),
        map(member_of([:f, :g]), &{:call, {&1, [], []}})
      ])

    tree(leaf, fn child ->
      one_of([
        map({member_of([:add, :sub, :mul, :eq, :ne]), child, child}, fn {op, a, b} ->
          {:op, op, a, b}
        end),
        map(child, &{:not, &1}),
        map({member_of([:and, :or]), child, child}, fn {tag, a, b} -> {tag, a, b} end),
        map({child, child, child}, fn {c, t, e} -> {:if, c, t, e} end),
        map({child, child}, fn {c, t} -> {:if, c, t, t} end),
        map({member_of([:sub, :eq, :ne]), child}, fn {op, a} -> {:op, op, a, a} end),
        map({member_of([:and, :or]), child}, fn {tag, a} -> {tag, a, a} end)
      ])
    end)
  end

  # A world whose calls return small integers and booleans, or raise.
  @spec state() :: StreamData.t(Burnish.Core.state())
  def state do
    result =
      one_of([
        map(one_of([integer(-2..2), boolean()]), &{:ok, &1}),
        constant({:raise, :error, :boom})
      ])

    map(list_of(result, max_length: 4), &{&1, []})
  end

  @spec env() :: StreamData.t(map())
  def env do
    fixed_map(%{
      x: one_of([integer(-3..3), constant(1.5), constant(:a), constant(nil)]),
      y: one_of([integer(-3..3), constant(true), constant(false)])
    })
  end
end
