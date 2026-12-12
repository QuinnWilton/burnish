defmodule Burnish.PositionsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Positions

  @moduletag timeout: :infinity

  # Whether the code at `position` in `ast`, itself evaluated as code, is
  # evaluated as code too. Each clause is a row of the table of which
  # parts of a form Elixir evaluates; anything not in it is not.
  @doc false
  def evaluated?(_ast, []), do: true

  def evaluated?({form, _meta, args}, [2 | rest]) when is_list(args),
    do: argument?(Positions.class(form), form, args, rest)

  # The elements of a list or a pair, wherever it is evaluated.
  def evaluated?([head | _tail], [0 | rest]), do: evaluated?(head, rest)
  def evaluated?([_head | tail], [1 | rest]), do: evaluated?(tail, rest)
  def evaluated?({a, _b}, [0 | rest]), do: evaluated?(a, rest)
  def evaluated?({_a, b}, [1 | rest]), do: evaluated?(b, rest)
  def evaluated?(_ast, _position), do: false

  # Whether the code at `position` in a call's arguments is evaluated. A
  # function's body runs when it is called, and a clause's, a match's or a
  # generator's right when it is reached; their heads and lefts are
  # patterns. Quoted code is data. A pipe runs its left, and the arguments
  # of the call on its right, but the call on its right is not an
  # expression of its own. Any other call runs its arguments if it is a
  # function, or a form that runs them.
  @doc false
  def argument?(:binder, _form, [_left, right], [1, 0 | rest]), do: evaluated?(right, rest)
  def argument?(:pipe, _form, [left, _right], [0 | rest]), do: evaluated?(left, rest)

  def argument?(:pipe, _form, [_left, {form, _meta, args}], [1, 0, 2 | rest]) when is_list(args),
    do: Positions.evaluates_arguments?(form) and evaluated?(args, rest)

  def argument?(:call, form, args, position),
    do: Positions.evaluates_arguments?(form) and evaluated?(args, position)

  def argument?(_class, _form, _args, _position), do: false

  @doc false
  def all_evaluated?(ast, [position | positions]),
    do: evaluated?(ast, position) and all_evaluated?(ast, positions)

  def all_evaluated?(_ast, _positions), do: true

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
    postlude ["positions"]
    termination_suffix &Positions.positions/1, ~LEAN"termination_by (sizeOf _0, 0)"
    termination_suffix &Positions.call/3, ~LEAN"termination_by (sizeOf _2, 1)"

    termination_suffix &Burnish.PositionsLawsTest.evaluated?/2,
                       ~LEAN"termination_by (sizeOf _0, 0)"

    termination_suffix &Burnish.PositionsLawsTest.argument?/4,
                       ~LEAN"termination_by (sizeOf _2, 1)"

    # Every position the formatter tries is evaluated as code, by the
    # table `evaluated?/2` states.
    law positions_evaluated(ast),
      ensures: all_evaluated?(ast, Positions.positions(ast)),
      proof: ~LEAN"exact PositionsLaws.positions_evaluated ast"

    # Putting `new` where `at/2` finds something, `at/2` then finds `new`.
    law put_finds(ast, position, new),
      ensures: put_finds?(ast, position, new),
      proof: ~LEAN"exact PositionsLaws.put_finds ast position new"

    # What `put/3` changes is what is at the position, and nothing apart
    # from it.
    law put_keeps(ast, position, other, new),
      requires: apart?(position, other),
      ensures: put_keeps?(ast, position, other, new),
      proof: ~LEAN"exact PositionsLaws.put_keeps ast position other new requires"
  end
end
