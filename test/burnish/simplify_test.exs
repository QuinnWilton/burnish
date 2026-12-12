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

    test "applies each rule where its side condition holds" do
      x = {:var, :x}
      n = {:op, :add, {:lit, 1}, {:var, :y}}
      int = {:op, :mul, {:lit, 2}, {:lit, 3}}

      for {term, simplified} <- [
            {{:op, :mul, int, {:lit, 1}}, int},
            {{:op, :sub, int, {:lit, 0}}, int},
            {{:op, :sub, {:op, :add, {:lit, 1}, {:lit, 2}}, {:op, :add, {:lit, 1}, {:lit, 2}}},
             {:lit, 0}},
            {{:op, :eq, x, x}, {:lit, true}},
            {{:if, {:not, x}, {:lit, 1}, n}, {:if, x, n, {:lit, 1}}},
            {{:if, {:lit, nil}, n, x}, x},
            {{:if, {:lit, :a}, n, x}, n},
            {{:if, n, {:lit, false}, {:lit, true}}, {:not, n}},
            {{:and, {:lit, true}, n}, n},
            {{:and, {:lit, nil}, n}, {:lit, nil}},
            {{:or, {:lit, false}, n}, n},
            {{:or, {:lit, 1}, n}, {:lit, 1}},
            {{:and, n, n}, n},
            {{:or, n, n}, n},
            {{:not, {:not, {:op, :eq, x, n}}}, {:op, :eq, x, n}},
            {{:op, :eq, {:op, :eq, x, n}, {:lit, true}}, {:op, :eq, x, n}},
            {{:op, :eq, {:not, x}, {:lit, false}}, {:not, {:not, x}}},
            {{:if, {:not, x}, {:lit, true}, {:lit, false}}, {:not, x}},
            {{:and, {:op, :eq, x, n}, {:lit, true}}, {:op, :eq, x, n}},
            {{:or, {:not, x}, {:lit, false}}, {:not, x}}
          ] do
        assert %{term: ^simplified, checked?: true} =
                 Simplify.simplify(term, rules: Simplify.rules() -- [:fold_add])
      end
    end

    test "leaves a rule unapplied where its side condition does not hold" do
      # A variable may be a float or an atom, so `x + 0` is not `x`.
      for term <- [
            {:op, :add, {:var, :x}, {:lit, 0}},
            {:op, :mul, {:var, :x}, {:lit, 1}},
            {:op, :sub, {:var, :x}, {:lit, 0}},
            # `x - x` raises for an atom.
            {:op, :sub, {:var, :x}, {:var, :x}},
            # `1 + y` may raise, which `true` would not.
            {:op, :eq, {:op, :add, {:lit, 1}, {:var, :y}}, {:op, :add, {:lit, 1}, {:var, :y}}}
          ] do
        assert %{term: ^term, steps: []} = Simplify.simplify(term)
      end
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
