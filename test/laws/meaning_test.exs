defmodule Burnish.MeaningLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Burnish.Test.Outcome

  @moduletag timeout: :infinity

  # `Burnish.Lower` gives each Elixir form a core term, and the laws on
  # the core say nothing of that step. Where `Core.eval/3` is written
  # with the very form the term stands for (`if`, `!`, `+`, `-`, `*`,
  # `==`, `!=`), the step holds by construction. The forms below lower to
  # something else, so each law runs Elixir's own form over its
  # operands' outcomes, in Elixir's order (the condition, then the
  # branch it picks; or the first operand, then the second if it is
  # needed), and finds the outcome of the term `Lower` builds (as the
  # shape laws in `test/laws/lower_test.exs` prove it does). The operands
  # are any terms at all, so the laws also show that a form runs an
  # operand only when Elixir would.

  # `if c do t end`: no `else` gives `nil`.
  @doc false
  def if_then(c, t, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case if(x, do: :then) do
          :then -> outcome(t, env, s1)
          missing -> {{:ok, missing}, s1}
        end

      other ->
        other
    end
  end

  # `unless c do t end`.
  @doc false
  def unless_then(c, t, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case unless(x, do: :then) do
          :then -> outcome(t, env, s1)
          missing -> {{:ok, missing}, s1}
        end

      other ->
        other
    end
  end

  # `unless c do t else e end`, written as the code being lowered is.
  @doc false
  def unless_else(c, t, e, env, s) do
    case outcome(c, env, s) do
      # credo:disable-for-next-line Credo.Check.Refactor.UnlessWithElse
      {{:ok, x}, s1} -> unless(x, do: outcome(t, env, s1), else: outcome(e, env, s1))
      other -> other
    end
  end

  # `cond do c -> t; true -> e end`, the one `cond` that lowers.
  @doc false
  def cond_true(c, t, e, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        # credo:disable-for-next-line Credo.Check.Refactor.CondStatements
        cond do
          x -> outcome(t, env, s1)
          true -> outcome(e, env, s1)
        end

      other ->
        other
    end
  end

  # `cond do c1 -> t1; c2 -> t2; true -> e end`, a `cond` of more
  # conditions: Elixir tries each in turn and runs the body of the first
  # truthy one, which `Lower` gives as an `if` whose `else` is the `if`
  # for the rest. Outcomes are values, so the second condition's is
  # computed before the `cond`, which runs nothing early, and the `cond`
  # picks by it: its body if it returned a truthy value, the last body
  # if it returned another, and the outcome itself if it raised. A
  # `cond` of any more conditions peels off one at a time the same way.
  @doc false
  def cond_three(c1, t1, c2, t2, e, env, s) do
    case outcome(c1, env, s) do
      {{:ok, x}, s1} ->
        second = outcome(c2, env, s1)

        cond do
          x -> outcome(t1, env, s1)
          picks?(second) -> outcome(t2, env, elem(second, 1))
          returned?(second) -> outcome(e, env, elem(second, 1))
          true -> second
        end

      other ->
        other
    end
  end

  @doc false
  def picks?({{:ok, y}, _s}), do: if(y, do: true, else: false)
  def picks?(_outcome), do: false

  @doc false
  def returned?({{:ok, _y}, _s}), do: true
  def returned?(_outcome), do: false

  # `case c do true -> t; false -> e end`, the one `case` that lowers,
  # and the same with its clauses the other way round. `Lower` lowers it
  # only on a subject `Core.boolean?/1` holds of, every value of which is
  # a boolean (proved in `test/laws/check`), so the laws assume as much
  # of the subject's outcome: on any other value the `case` raises
  # `CaseClauseError` and the `if` does not.
  @doc false
  def case_true_false(c, t, e, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case x do
          true -> outcome(t, env, s1)
          false -> outcome(e, env, s1)
        end

      other ->
        other
    end
  end

  @doc false
  def case_false_true(c, t, e, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case x do
          false -> outcome(e, env, s1)
          true -> outcome(t, env, s1)
        end

      other ->
        other
    end
  end

  # `case c do true -> t; _ -> e end` and `case c do false -> e; _ -> t
  # end`, which `Lower` lowers to the `if` on a subject whose values are
  # booleans, as it does the `case` with a `true` and a `false` clause.
  @doc false
  def case_true_wild(c, t, e, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case x do
          true -> outcome(t, env, s1)
          _ -> outcome(e, env, s1)
        end

      other ->
        other
    end
  end

  @doc false
  def case_false_wild(c, t, e, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case x do
          false -> outcome(e, env, s1)
          _ -> outcome(t, env, s1)
        end

      other ->
        other
    end
  end

  # `case c do a -> t; _ -> e end`, for an atom, a string or `[]` `a`:
  # the clause for `a` matches only `a` itself, which is what `==` with
  # an atom, a binary or `[]` decides, and
  # the wildcard takes every other value, so it never raises
  # `CaseClauseError`, whatever the subject.
  @doc false
  def case_atom(c, a, t, e, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, s1} ->
        case x do
          ^a -> outcome(t, env, s1)
          _ -> outcome(e, env, s1)
        end

      other ->
        other
    end
  end

  # `a and b`, `a or b` and `not a`. `Lower` lowers them to `&&`, `||`
  # and `!` only on a left operand `Core.boolean?/1` holds of; on any
  # other value they raise `BadBooleanError` or `ArgumentError`.
  @doc false
  def strict_and(a, b, env, s) do
    case outcome(a, env, s) do
      {{:ok, x}, s1} ->
        case x and {:second} do
          false -> {{:ok, false}, s1}
          {:second} -> outcome(b, env, s1)
        end

      other ->
        other
    end
  end

  @doc false
  def strict_or(a, b, env, s) do
    case outcome(a, env, s) do
      {{:ok, x}, s1} ->
        case x or {:second} do
          true -> {{:ok, true}, s1}
          {:second} -> outcome(b, env, s1)
        end

      other ->
        other
    end
  end

  @doc false
  def strict_not(a, env, s) do
    case outcome(a, env, s) do
      {{:ok, x}, s1} -> {{:ok, not x}, s1}
      other -> other
    end
  end

  # Whether `c` gives a boolean, when it returns.
  @doc false
  def boolean_outcome?(c, env, s) do
    case outcome(c, env, s) do
      {{:ok, x}, _s1} -> is_boolean(x)
      _other -> true
    end
  end

  # `a && b`: `{:second}` stands for the second operand, so `&&` gives
  # it exactly when it would go on to `b`, and the falsy `a` otherwise.
  @doc false
  def and_also(a, b, env, s) do
    case outcome(a, env, s) do
      {{:ok, x}, s1} ->
        case x && {:second} do
          {:second} -> outcome(b, env, s1)
          falsy -> {{:ok, falsy}, s1}
        end

      other ->
        other
    end
  end

  # `a || b`: `||` gives the truthy `a` itself, even one that is
  # `{:second}`, and goes on to `b` otherwise.
  @doc false
  def or_else(a, b, env, s) do
    case outcome(a, env, s) do
      {{:ok, x}, s1} ->
        case x || {:second} do
          ^x -> {{:ok, x}, s1}
          {:second} -> outcome(b, env, s1)
        end

      other ->
        other
    end
  end

  laws "the core means Elixir" do
    postlude ["terms", "semantics", "meaning"]

    law if_then_lowers(c, t, env, s),
      ensures: if_then(c, t, env, s) === outcome({:if, c, t, {:lit, nil}}, env, s),
      proof: ~LEAN"exact MeaningLaws.if_then_lowers _ _ _ _"

    law unless_then_lowers(c, t, env, s),
      ensures: unless_then(c, t, env, s) === outcome({:if, {:not, c}, t, {:lit, nil}}, env, s),
      proof: ~LEAN"exact MeaningLaws.unless_then_lowers _ _ _ _"

    law unless_else_lowers(c, t, e, env, s),
      ensures: unless_else(c, t, e, env, s) === outcome({:if, {:not, c}, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.unless_else_lowers _ _ _ _ _"

    law cond_true_lowers(c, t, e, env, s),
      ensures: cond_true(c, t, e, env, s) === outcome({:if, c, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.cond_true_lowers _ _ _ _ _"

    law cond_three_lowers(c1, t1, c2, t2, e, env, s),
      ensures:
        cond_three(c1, t1, c2, t2, e, env, s) ===
          outcome({:if, c1, t1, {:if, c2, t2, e}}, env, s),
      proof: ~LEAN"exact MeaningLaws.cond_three_lowers _ _ _ _ _ _ _"

    law case_true_false_lowers(c, t, e, env, s),
      requires: boolean_outcome?(c, env, s),
      ensures: case_true_false(c, t, e, env, s) === outcome({:if, c, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.case_true_false_lowers _ _ _ _ _ requires"

    law case_false_true_lowers(c, t, e, env, s),
      requires: boolean_outcome?(c, env, s),
      ensures: case_false_true(c, t, e, env, s) === outcome({:if, c, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.case_false_true_lowers _ _ _ _ _ requires"

    law case_true_wild_lowers(c, t, e, env, s),
      requires: boolean_outcome?(c, env, s),
      ensures: case_true_wild(c, t, e, env, s) === outcome({:if, c, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.case_true_wild_lowers _ _ _ _ _ requires"

    law case_false_wild_lowers(c, t, e, env, s),
      requires: boolean_outcome?(c, env, s),
      ensures: case_false_wild(c, t, e, env, s) === outcome({:if, c, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.case_false_wild_lowers _ _ _ _ _ requires"

    law case_atom_lowers(c, a, t, e, env, s),
      requires: is_atom(a) or is_binary(a) or a === [],
      ensures:
        case_atom(c, a, t, e, env, s) ===
          outcome({:if, {:op, :eq, c, {:lit, a}}, t, e}, env, s),
      proof: ~LEAN"exact MeaningLaws.case_atom_lowers _ _ _ _ _ _ requires"

    law strict_and_lowers(a, b, env, s),
      requires: boolean_outcome?(a, env, s),
      ensures: strict_and(a, b, env, s) === outcome({:and, a, b}, env, s),
      proof: ~LEAN"exact MeaningLaws.strict_and_lowers _ _ _ _ requires"

    law strict_or_lowers(a, b, env, s),
      requires: boolean_outcome?(a, env, s),
      ensures: strict_or(a, b, env, s) === outcome({:or, a, b}, env, s),
      proof: ~LEAN"exact MeaningLaws.strict_or_lowers _ _ _ _ requires"

    law strict_not_lowers(a, env, s),
      requires: boolean_outcome?(a, env, s),
      ensures: strict_not(a, env, s) === outcome({:not, a}, env, s),
      proof: ~LEAN"exact MeaningLaws.strict_not_lowers _ _ _ requires"

    law and_also_lowers(a, b, env, s),
      ensures: and_also(a, b, env, s) === outcome({:and, a, b}, env, s),
      proof: ~LEAN"exact MeaningLaws.and_also_lowers _ _ _ _"

    law or_else_lowers(a, b, env, s),
      ensures: or_else(a, b, env, s) === outcome({:or, a, b}, env, s),
      proof: ~LEAN"exact MeaningLaws.or_else_lowers _ _ _ _"
  end
end
