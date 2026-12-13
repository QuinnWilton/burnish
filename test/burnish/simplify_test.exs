defmodule Burnish.SimplifyTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  import Burnish.Test.Runs, only: [runs: 1]

  alias Burnish.{Check, Core, Simplify}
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
      y = {:var, :y}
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
            {{:and, {:op, :eq, x, {:lit, 1}}, {:op, :eq, x, {:lit, 1}}},
             {:op, :eq, x, {:lit, 1}}},
            {{:or, {:op, :eq, x, {:lit, 1}}, {:op, :eq, x, {:lit, 1}}}, {:op, :eq, x, {:lit, 1}}},
            {{:not, {:not, {:op, :eq, x, n}}}, {:op, :eq, x, n}},
            {{:op, :eq, {:op, :eq, x, n}, {:lit, true}}, {:op, :eq, x, n}},
            {{:op, :eq, {:not, x}, {:lit, false}}, {:not, {:not, x}}},
            {{:if, {:not, x}, {:lit, true}, {:lit, false}}, {:not, x}},
            {{:and, {:op, :eq, x, n}, {:lit, true}}, {:op, :eq, x, n}},
            {{:or, {:not, x}, {:lit, false}}, {:not, x}},
            {{:if, x, x, n}, {:or, x, n}},
            {{:if, x, n, x}, {:and, x, n}},
            {{:if, x, {:lit, nil}, n}, {:if, {:not, x}, n, {:lit, nil}}},
            {{:if, {:op, :eq, x, n}, {:lit, true}, x}, {:or, {:op, :eq, x, n}, x}},
            {{:if, {:op, :eq, x, n}, x, {:lit, false}}, {:and, {:op, :eq, x, n}, x}},
            {{:if, x, {:lit, false}, y}, {:and, {:not, x}, y}},
            {{:if, x, y, {:lit, true}}, {:or, {:not, x}, y}},
            {{:if, x, {:if, y, n, {:lit, nil}}, {:lit, nil}},
             {:if, {:and, x, y}, n, {:lit, nil}}},
            {{:if, x, n, {:if, y, n, x}}, {:if, {:or, x, y}, n, x}},
            {{:and, x, {:and, y, n}}, {:and, {:and, x, y}, n}},
            {{:or, x, {:or, y, n}}, {:or, {:or, x, y}, n}},
            {{:not, {:op, :eq, x, n}}, {:op, :ne, x, n}},
            {{:not, {:op, :ne, x, n}}, {:op, :eq, x, n}},
            {{:not, {:op, :lt, x, n}}, {:op, :ge, x, n}},
            {{:not, {:op, :gt, x, n}}, {:op, :le, x, n}},
            {{:not, {:op, :le, x, n}}, {:op, :gt, x, n}},
            {{:not, {:op, :ge, x, n}}, {:op, :lt, x, n}},
            {{:op, :ne, x, x}, {:lit, false}},
            {{:op, :ne, {:op, :eq, x, n}, {:lit, true}}, {:op, :ne, x, n}},
            {{:op, :ne, {:op, :eq, x, n}, {:lit, false}}, {:op, :eq, x, n}}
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
            {:op, :eq, {:op, :add, {:lit, 1}, {:var, :y}}, {:op, :add, {:lit, 1}, {:var, :y}}},
            # `x` may be any term: `x || 1` gives `x`, where the `if` gives `true`.
            {:if, {:var, :x}, {:lit, true}, {:lit, 1}},
            # `x` may be any term, so `x != false` is not `x`.
            {:op, :ne, {:var, :x}, {:lit, false}},
            # The `if` calls `f()` twice; `f() || 1` would call it once.
            {:if, {:call, {:f, [], []}}, {:call, {:f, [], []}}, {:lit, 1}}
          ] do
        assert %{term: ^term, steps: []} = Simplify.simplify(term)
      end
    end

    property "every explanation the engine gives, the checker accepts" do
      check all(term <- CoreGen.expr(), max_runs: runs(300)) do
        result = Simplify.simplify(term)
        assert result.checked?, "refused: #{inspect(term)}"
        assert Simplify.cost(result.term) <= Simplify.cost(term)

        if result.steps != [] do
          assert Check.check(term, result.steps) == {:ok, result.term}
        end
      end
    end

    property "what comes back evaluates as the original does" do
      check all(
              term <- CoreGen.expr(),
              env <- CoreGen.env(),
              state <- CoreGen.state(env),
              max_runs: runs(300)
            ) do
        assert outcome(Simplify.simplify(term).term, env, state) === outcome(term, env, state)
      end
    end
  end

  describe "Core.eval/3" do
    test "gives what the code raises as its result" do
      assert Core.eval({:op, :add, {:lit, :a}, {:lit, 0}}, %{}, {%{}, []}) ==
               {{:raise, :error, :badarith}, {%{}, []}}
    end

    test "answers each call by its code, the variables it names and the calls before it, and logs it" do
      sum = {:op, :add, {:call, :f}, {:call, :g}}
      world = %{{:f, %{}, []} => {:ok, 1}, {:g, %{}, [:f]} => {:ok, 2}, {:g, %{}, []} => {:ok, 5}}

      assert Core.eval(sum, %{}, {world, []}) == {{:ok, 3}, {world, [:g, :f]}}

      # `g` called first is another call, answered otherwise.
      assert Core.eval({:call, :g}, %{}, {world, []}) == {{:ok, 5}, {world, [:g]}}

      # The first raise stops evaluation: `g` is never called.
      raising = %{{:f, %{}, []} => {:raise, :error, :boom}}
      assert Core.eval(sum, %{}, {raising, []}) == {{:raise, :error, :boom}, {raising, [:f]}}

      # A call the world does not answer raises.
      assert Core.eval({:call, :h}, %{}, {world, []}) ==
               {{:raise, :error, :no_result}, {world, [:h]}}

      # A call that names a variable is answered by its value; other
      # variables do not change the call.
      assert Core.eval({:call, :f}, %{x: 1}, {world, []}) == {{:ok, 1}, {world, [:f]}}
      x = {:x, [], nil}
      seen = %{{{:h, [], [x]}, %{x: 1}, []} => {:ok, 7}}

      assert Core.eval({:call, {:h, [], [x]}}, %{x: 1, y: 2}, {seen, []}) ==
               {{:ok, 7}, {seen, [{:h, [], [x]}]}}

      assert Core.eval({:call, {:h, [], [x]}}, %{x: 2}, {seen, []}) ==
               {{:raise, :error, :no_result}, {seen, [{:h, [], [x]}]}}

      # `binding/0` reads every variable.
      all = {:binding, [], []}

      assert {{:raise, :error, :no_result}, _} =
               Core.eval({:call, all}, %{x: 1}, {%{{all, %{}, []} => {:ok, 0}}, []})
    end

    test "answers a call that returns a boolean with a boolean or a raise" do
      call = quote(do: Map.has_key?(m, :k))
      typed = fn answer -> Core.eval({:call, call}, %{}, {%{{call, %{}, []} => answer}, []}) end

      assert {{:ok, true}, _state} = typed.({:ok, true})
      assert {{:raise, :error, :boom}, _state} = typed.({:raise, :error, :boom})
      assert {{:raise, :error, :no_result}, _state} = typed.({:ok, 1})
    end
  end

  describe "Core.returns_boolean?/1" do
    test "names Kernel's boolean functions by arity and standard modules' by name" do
      assert Core.returns_boolean?(quote(do: is_atom(x)))
      assert Core.returns_boolean?(quote(do: x === y))
      assert Core.returns_boolean?(quote(do: Map.has_key?(m, k)))
      assert Core.returns_boolean?(quote(do: Keyword.keyword?(kw)))

      refute Core.returns_boolean?(quote(do: is_atom(x, y)))
      refute Core.returns_boolean?(quote(do: is_struct(x, Foo)))
      refute Core.returns_boolean?(quote(do: Map.has_key?(m)))
      refute Core.returns_boolean?(quote(do: My.Map.has_key?(m, k)))
      refute Core.returns_boolean?(quote(do: has_key?(m, k)))
      refute Core.returns_boolean?(quote(do: m.valid?))
    end

    test "names a String predicate only with a literal string as its pattern" do
      wrapped = {:__block__, [delimiter: "\""], ["ab"]}

      assert Core.returns_boolean?(quote(do: String.starts_with?(s, "ab")))
      assert Core.returns_boolean?(quote(do: String.ends_with?(s, unquote(wrapped))))
      assert Core.returns_boolean?(quote(do: String.contains?(s, "")))

      refute Core.returns_boolean?(quote(do: String.contains?(s, p)))
      refute Core.returns_boolean?(quote(do: String.contains?(s, "a#{x}")))
      refute Core.returns_boolean?(quote(do: String.starts_with?(s, ["a", "b"])))

      refute Core.returns_boolean?(
               quote(do: String.starts_with?(s, :binary.compile_pattern("a")))
             )
    end

    test "names only modules the formatter distrusts when the file aliases them" do
      {_functions, remotes} = Core.boolean_calls()

      for {module, _name, _arity} <- remotes ++ Core.binary_pattern_calls() do
        alias_form = {:alias, [], [{:__aliases__, [], [:My, module]}]}
        assert Burnish.Positions.aliased(alias_form) == [module]
      end
    end
  end
end
