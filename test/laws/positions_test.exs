defmodule Burnish.PositionsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Positions

  @moduletag timeout: :infinity

  # Whether the code at `position` in `ast`, itself evaluated as code, is
  # evaluated as code too, where the file aliases the standard modules'
  # names in `aliased`. Each clause is a row of the table of which parts
  # of a form Elixir evaluates; anything not in it is not.
  @doc false
  def evaluated?(_ast, [], _aliased), do: true

  def evaluated?({form, _meta, args}, [2 | rest], aliased) when is_list(args),
    do: argument?(Positions.class(form), form, args, rest, aliased)

  # The elements of a list or a pair, wherever it is evaluated.
  def evaluated?([head | _tail], [0 | rest], aliased), do: evaluated?(head, rest, aliased)
  def evaluated?([_head | tail], [1 | rest], aliased), do: evaluated?(tail, rest, aliased)
  def evaluated?({a, _b}, [0 | rest], aliased), do: evaluated?(a, rest, aliased)
  def evaluated?({_a, b}, [1 | rest], aliased), do: evaluated?(b, rest, aliased)
  def evaluated?(_ast, _position, _aliased), do: false

  # Whether the code at `position` in a call's arguments is evaluated. A
  # function's body runs when called, and a clause's, a match's or a
  # generator's right when reached; their heads and lefts are patterns.
  # Quoted code is data. A pipe passes its left as the first argument of
  # the call on its right, so it runs its left and that call's arguments
  # only if the call is a function, or a form that runs them; the call
  # itself is not an expression of its own. Any other call runs its
  # arguments if it is a function, or a form that runs them.
  @doc false
  def argument?(:binder, _form, [_left, right], [1, 0 | rest], aliased),
    do: evaluated?(right, rest, aliased)

  def argument?(:pipe, _form, [left, {form, _meta, args}], [0 | rest], aliased)
      when is_list(args),
      do:
        Positions.evaluates_arguments?(form, [left | args], aliased) and
          evaluated?(left, rest, aliased)

  def argument?(:pipe, _form, [left, {form, _meta, args}], [1, 0, 2 | rest], aliased)
      when is_list(args),
      do:
        Positions.evaluates_arguments?(form, [left | args], aliased) and
          evaluated?(args, rest, aliased)

  def argument?(:call, form, args, position, aliased),
    do:
      Positions.evaluates_arguments?(form, args, aliased) and evaluated?(args, position, aliased)

  def argument?(_class, _form, _args, _position, _aliased), do: false

  @doc false
  def all_evaluated?(ast, [position | positions], aliased),
    do: evaluated?(ast, position, aliased) and all_evaluated?(ast, positions, aliased)

  def all_evaluated?(_ast, _positions, _aliased), do: true

  @doc false
  def put_finds?(ast, position, new) do
    case Positions.at(ast, position) do
      {:ok, _old} ->
        case Positions.put(ast, position, new) do
          {:ok, changed} -> Positions.at(changed, position) === {:ok, new}
          _error -> false
        end

      _error ->
        true
    end
  end

  # Neither position is within the other: they part at some step.
  @doc false
  def apart?([step | position], [other_step | other]),
    do: step !== other_step or apart?(position, other)

  def apart?(_position, _other), do: false

  # Putting `new` at `position` leaves what `at/2` finds at `other` as it was.
  @doc false
  def put_keeps?(ast, position, other, new) do
    case Positions.put(ast, position, new) do
      {:ok, changed} -> Positions.at(changed, other) === Positions.at(ast, other)
      _error -> true
    end
  end

  laws "where the formatter rewrites" do
    postlude ["terms", "positions"]
    termination_suffix &Positions.positions/2, ~LEAN"termination_by (sizeOf _0, 0)"
    termination_suffix &Positions.call/4, ~LEAN"termination_by (sizeOf _2, 1)"

    termination_suffix &Burnish.PositionsLawsTest.evaluated?/3,
                       ~LEAN"termination_by (sizeOf _0, 0)"

    termination_suffix &Burnish.PositionsLawsTest.argument?/5,
                       ~LEAN"termination_by (sizeOf _2, 1)"

    # Every position the formatter tries is evaluated as code, by the
    # table `evaluated?/3` states, whatever names the file aliases.
    law positions_evaluated(ast, aliased),
      ensures: all_evaluated?(ast, Positions.positions(ast, aliased), aliased),
      proof: ~LEAN"exact PositionsLaws.positions_evaluated ast aliased"

    law put_finds(ast, position, new),
      ensures: put_finds?(ast, position, new),
      proof: ~LEAN"exact PositionsLaws.put_finds ast position new"

    law put_keeps(ast, position, other, new),
      requires: apart?(position, other),
      ensures: put_keeps?(ast, position, other, new),
      proof: ~LEAN"exact PositionsLaws.put_keeps ast position other new requires"
  end
end
