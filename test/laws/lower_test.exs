defmodule Burnish.LowerLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Lower

  @moduletag timeout: :infinity

  # A core term the formatter can print: integer and atom literals, and
  # variables a program may read (not `_` or `_name`).
  @doc false
  def printable?({:lit, value}), do: is_integer(value) or is_atom(value)
  def printable?({:var, name}), do: is_atom(name) and Lower.readable?(name)

  def printable?({:op, op, a, b}),
    do: op in [:add, :sub, :mul, :eq, :ne] and printable?(a) and printable?(b)

  def printable?({:not, a}), do: printable?(a)
  def printable?({:and, a, b}), do: printable?(a) and printable?(b)
  def printable?({:or, a, b}), do: printable?(a) and printable?(b)
  def printable?({:if, c, t, e}), do: printable?(c) and printable?(t) and printable?(e)
  def printable?(_expr), do: false

  laws "lowering and raising" do
    postlude ["lower"]

    # Lean cannot generate the unfolding equation of `lower/1` by
    # structural recursion: its variable clause's guard falls through to
    # the operator clauses its pattern overlaps.
    termination_suffix &Lower.lower/1, ~LEAN"termination_by sizeOf _0"

    # What the formatter prints, built around any original AST, lowers
    # back to exactly the term the checker accepted.
    law raise_lowers(expr, original),
      requires: printable?(expr),
      ensures: Lower.lower(Lower.raise_like(expr, original)) === {:ok, expr},
      proof: ~LEAN"exact LowerLaws.raise_lowers _ _ requires"
  end
end
