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

  # Whether `k` is the keyword key `name`, as written or as the
  # formatter wraps it.
  @doc false
  def key?(k, name), do: k === name or match?({:__block__, _meta, [^name]}, k)

  # What each form lowers to, given what its parts lower to: the core
  # terms `test/laws/meaning_test.exs` starts from. Parts that do not
  # lower are not this law's concern.
  @doc false
  def if_then_lowers?(c, t, meta, kd) do
    case {Lower.lower(c), Lower.lower(t)} do
      {{:ok, c1}, {:ok, t1}} ->
        Lower.lower({:if, meta, [c, [{kd, t}]]}) === {:ok, {:if, c1, t1, {:lit, nil}}}

      _parts ->
        true
    end
  end

  @doc false
  def if_else_lowers?(c, t, e, meta, kd, ke) do
    case {Lower.lower(c), Lower.lower(t), Lower.lower(e)} do
      {{:ok, c1}, {:ok, t1}, {:ok, e1}} ->
        Lower.lower({:if, meta, [c, [{kd, t}, {ke, e}]]}) === {:ok, {:if, c1, t1, e1}}

      _parts ->
        true
    end
  end

  @doc false
  def unless_then_lowers?(c, t, meta, kd) do
    case {Lower.lower(c), Lower.lower(t)} do
      {{:ok, c1}, {:ok, t1}} ->
        Lower.lower({:unless, meta, [c, [{kd, t}]]}) ===
          {:ok, {:if, {:not, c1}, t1, {:lit, nil}}}

      _parts ->
        true
    end
  end

  @doc false
  def unless_else_lowers?(c, t, e, meta, kd, ke) do
    case {Lower.lower(c), Lower.lower(t), Lower.lower(e)} do
      {{:ok, c1}, {:ok, t1}, {:ok, e1}} ->
        Lower.lower({:unless, meta, [c, [{kd, t}, {ke, e}]]}) ===
          {:ok, {:if, {:not, c1}, t1, e1}}

      _parts ->
        true
    end
  end

  @doc false
  def cond_lowers?(c, t, e, meta, m1, m2, kd, last) do
    case {Lower.lower(c), Lower.lower(t), Lower.lower(e)} do
      {{:ok, c1}, {:ok, t1}, {:ok, e1}} ->
        clauses = [{:->, m1, [[c], t]}, {:->, m2, [[last], e]}]
        Lower.lower({:cond, meta, [[{kd, clauses}]]}) === {:ok, {:if, c1, t1, e1}}

      _parts ->
        true
    end
  end

  @doc false
  def not_lowers?(a, meta) do
    case Lower.lower(a) do
      {:ok, a1} -> Lower.lower({:!, meta, [a]}) === {:ok, {:not, a1}}
      _part -> true
    end
  end

  # `&&`, `||` and the operators the core models.
  @doc false
  def binary_lowers?(form, a, b, meta) do
    case {Lower.lower(a), Lower.lower(b)} do
      {{:ok, a1}, {:ok, b1}} -> Lower.lower({form, meta, [a, b]}) === {:ok, binary(form, a1, b1)}
      _parts -> true
    end
  end

  @doc false
  def binary(:&&, a, b), do: {:and, a, b}
  def binary(:||, a, b), do: {:or, a, b}
  def binary(:+, a, b), do: {:op, :add, a, b}
  def binary(:-, a, b), do: {:op, :sub, a, b}
  def binary(:*, a, b), do: {:op, :mul, a, b}
  def binary(:==, a, b), do: {:op, :eq, a, b}
  def binary(:!=, a, b), do: {:op, :ne, a, b}

  # A literal lowers to itself, plain or as the formatter wraps it.
  @doc false
  def literal_lowers?(v, meta) do
    Lower.lower(v) === {:ok, {:lit, v}} and
      Lower.lower({:__block__, meta, [v]}) === {:ok, {:lit, v}}
  end

  # A variable lowers to its name if it is written in source, without a
  # context, and readable; a macro's variable is another one, refused.
  @doc false
  def variable_lowers?(name, meta, context) do
    case {context, Lower.readable?(name)} do
      {nil, true} -> Lower.lower({name, meta, context}) === {:ok, {:var, name}}
      _other -> Lower.lower({name, meta, context}) === :error
    end
  end

  # Whether a match, `left = right`, occurs anywhere in `code`, outside
  # node metadata.
  @doc false
  def matches?({:=, _meta, [_left, _right]}), do: true
  def matches?({form, _meta, args}), do: matches?(form) or matches?(args)
  def matches?({a, b}), do: matches?(a) or matches?(b)
  def matches?([head | tail]), do: matches?(head) or matches?(tail)
  def matches?(_leaf), do: false

  # Code that lowers binds nothing, so every variable it reads has the
  # one value the environment gives it.
  @doc false
  def binds_nothing?(code) do
    case Lower.lower(code) do
      {:ok, _term} -> not matches?(code)
      _error -> true
    end
  end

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

    # Each form lowers to the core term its meaning law starts from, its
    # keys written plainly or wrapped.
    law if_then_shape(c, t, meta, kd),
      requires: key?(kd, :do),
      ensures: if_then_lowers?(c, t, meta, kd),
      proof: ~LEAN"exact LowerLaws.if_then_shape _ _ _ _ requires"

    law if_else_shape(c, t, e, meta, kd, ke),
      requires: key?(kd, :do) and key?(ke, :else),
      ensures: if_else_lowers?(c, t, e, meta, kd, ke),
      proof: ~LEAN"exact LowerLaws.if_else_shape _ _ _ _ _ _ requires"

    law unless_then_shape(c, t, meta, kd),
      requires: key?(kd, :do),
      ensures: unless_then_lowers?(c, t, meta, kd),
      proof: ~LEAN"exact LowerLaws.unless_then_shape _ _ _ _ requires"

    law unless_else_shape(c, t, e, meta, kd, ke),
      requires: key?(kd, :do) and key?(ke, :else),
      ensures: unless_else_lowers?(c, t, e, meta, kd, ke),
      proof: ~LEAN"exact LowerLaws.unless_else_shape _ _ _ _ _ _ requires"

    law cond_shape(c, t, e, meta, m1, m2, kd, last),
      requires: key?(kd, :do) and key?(last, true),
      ensures: cond_lowers?(c, t, e, meta, m1, m2, kd, last),
      proof: ~LEAN"exact LowerLaws.cond_shape _ _ _ _ _ _ _ _ requires"

    law literal_shape(v, meta),
      requires: is_integer(v) or is_atom(v),
      ensures: literal_lowers?(v, meta),
      proof: ~LEAN"exact LowerLaws.literal_shape _ _ requires"

    law variable_shape(name, meta, context),
      requires: is_atom(name) and is_atom(context),
      ensures: variable_lowers?(name, meta, context),
      proof: ~LEAN"exact LowerLaws.variable_shape _ _ _ requires"

    law binds_nothing(code),
      ensures: binds_nothing?(code),
      proof: ~LEAN"exact LowerLaws.binds_nothing _"

    law not_shape(a, meta),
      ensures: not_lowers?(a, meta),
      proof: ~LEAN"exact LowerLaws.not_shape _ _"

    law binary_shape(form, a, b, meta),
      requires: form in [:&&, :||, :+, :-, :*, :==, :!=],
      ensures: binary_lowers?(form, a, b, meta),
      proof: ~LEAN"exact LowerLaws.binary_shape _ _ _ _ requires"
  end
end
