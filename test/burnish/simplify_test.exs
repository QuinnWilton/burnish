defmodule Burnish.SimplifyTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Burnish.{Check, Core, EGraph, Simplify}
  alias Burnish.Test.CoreGen

  import Burnish.Test.Outcome

  describe "simplify/2" do
    test "folds literals and drops what the rules prove redundant" do
      assert %{term: {:lit, 3}, checked?: true} =
               Simplify.simplify({:op, :add, {:op, :add, {:lit, 1}, {:lit, 2}}, {:lit, 0}})

      assert %{term: {:lit, 2}, checked?: true} =
               Simplify.simplify({:if, {:var, :c}, {:op, :add, {:lit, 1}, {:lit, 1}}, {:lit, 2}})
    end

    test "leaves a rule unapplied where its side condition does not hold" do
      # A variable may be a float or an atom, so `x + 0` is not `x`.
      term = {:op, :add, {:var, :x}, {:lit, 0}}
      assert %{term: ^term, steps: []} = Simplify.simplify(term)
    end

    property "every explanation the engine gives, the checker accepts" do
      check all(term <- CoreGen.expr(), max_runs: 300) do
        result = Simplify.simplify(term)
        assert result.checked?, "refused: #{inspect(term)}"
        assert EGraph.size(result.term) <= EGraph.size(term)

        if result.steps != [] do
          assert Check.check(term, result.steps) == {:ok, result.term}
        end
      end
    end

    property "what comes back evaluates as the original does" do
      check all(term <- CoreGen.expr(), env <- CoreGen.env(), max_runs: 300) do
        assert outcome(Simplify.simplify(term).term, env) === outcome(term, env)
      end
    end
  end

  test "Core.eval/2 is what outcome/2 observes" do
    assert outcome({:op, :add, {:lit, :a}, {:lit, 0}}, %{}) == {:error, :badarith}
    assert outcome({:lit, 1}, %{}) == {:ok, Core.eval({:lit, 1}, %{})}
  end
end
