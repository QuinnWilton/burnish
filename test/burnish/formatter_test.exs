defmodule Burnish.FormatterTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  import Burnish.Test.Runs, only: [runs: 1]

  alias Burnish.{Formatter, Lower, Simplify}
  alias Burnish.Test.CoreGen

  import Burnish.Test.Outcome

  defp format(source), do: Formatter.format(source, [])

  test "simplifies an evaluated expression, keeping comments and layout" do
    source = """
    def f(x) do
      # Either way, one.
      if x, do: 1 + 0, else: 1
    end
    """

    assert format(source) == """
           def f(x) do
             # Either way, one.
             1
           end
           """
  end

  test "puts an if's condition the right way round" do
    assert format("def f(c), do: if(!c, do: :a, else: :b)\n") ==
             "def f(c), do: if(c, do: :b, else: :a)\n"

    assert format("def f(c), do: if(c == 1, do: false, else: true)\n") ==
             "def f(c), do: c != 1\n"
  end

  test "turns a negated comparison into its complement" do
    assert format("def f(a, b), do: !(a > b)\n") == "def f(a, b), do: a <= b\n"
    assert format("unless a < b, do: run()\n") == "if a >= b, do: run()\n"

    # Any two terms are ordered, so the complement holds whatever `x` is.
    assert format("x = !(x >= 1.0)\n") == "x = x < 1.0\n"
  end

  test "turns a deprecated unless into an if when that drops a negation" do
    source = """
    unless valid?(x) do
      accept(x)
    else
      reject(x)
    end
    """

    assert format(source) == """
           if valid?(x) do
             reject(x)
           else
             accept(x)
           end
           """

    assert format("unless !ok?(x), do: run(x)\n") == "if ok?(x), do: run(x)\n"

    # As an if, it would need a negation: no smaller.
    assert format("unless ok?(x), do: run(x)\n") == "unless ok?(x), do: run(x)\n"
  end

  test "leaves out an else of nil where the condition turns round without a negation" do
    assert format("if x == :a, do: nil, else: y\n") == "if x != :a, do: y\n"
    assert format("if offset > size, do: nil, else: y\n") == "if offset <= size, do: y\n"

    # A negation the author wrote may move from a `cond` to an `if`
    # (haruspex's `ADT.check_positive/2`).
    assert format("""
           cond do
             not mentions_any?(names, type) -> :ok
             true -> check(names, type)
           end
           """) == """
           if not mentions_any?(names, type) do
             :ok
           else
             check(names, type)
           end
           """

    for kept <- [
          # A `!` makes the condition read the other way round, and the
          # author put the case that does nothing first.
          """
          if valid?(x) do
            nil
          else
            reject(x)
          end
          """,
          "if Runtime.module?(mod), do: nil, else: InstrId.func_id(mod, name, arity)\n",
          # A negation in parentheses reads no better than the `nil` it drops.
          "if a or b, do: nil, else: y\n",
          "if x in xs, do: nil, else: y\n",
          "if x && y, do: nil, else: z\n"
        ] do
      assert format(kept) == kept
    end
  end

  test "turns an if that repeats its condition into || or &&" do
    assert format("def f(a, b), do: if(a, do: a, else: b)\n") == "def f(a, b), do: a || b\n"
    assert format("def f(a, b), do: if(a, do: b, else: a)\n") == "def f(a, b), do: a && b\n"

    # Without an `else`, `a || nil` would say no more.
    assert format("def f(a), do: if(a, do: a)\n") == "def f(a), do: if(a, do: a)\n"

    # `a || if b do ... end` would put a block in the middle of an
    # expression, which reads no simpler: the `if` stays.
    source = """
    def f(a, b) do
      if a do
        a
      else
        if b do
          g(b)
        end
      end
    end
    """

    assert format(source) == source

    # `if` calls `a.()` twice, and `||` would call it once.
    assert format("def f(a, b), do: if(a.(), do: a.(), else: b)\n") ==
             "def f(a, b), do: if(a.(), do: a.(), else: b)\n"
  end

  test "turns an if with one boolean literal branch into && or ||" do
    assert format("def f(a, b), do: if(a == 1, do: true, else: b)\n") ==
             "def f(a, b), do: a == 1 || b\n"

    assert format("def f(a, b), do: if(ok?(a), do: false, else: b)\n") ==
             "def f(a, b), do: !ok?(a) && b\n"

    # Negating a compound condition reads worse than the `if`, and so
    # does a branch that is not a boolean.
    for source <- [
          "def f(a, b), do: if(a == 1 && ok?(b), do: false, else: b)\n",
          "def f(a, b), do: if(ok?(a), do: b, else: true)\n"
          |> String.replace("b, else", ":b, else")
        ] do
      assert format(source) == source
    end

    # Statements stay statements, not an operand of `||`.
    source = """
    if a == 1 do
      true
    else
      log(a)
      false
    end
    """

    assert format(source) == source

    # `a` may be any term: `a || b` gives `a`, where the `if` gives `true`.
    assert format("def f(a, b), do: if(a, do: true, else: b)\n") ==
             "def f(a, b), do: if(a, do: true, else: b)\n"
  end

  test "merges an if nested in another with the same else" do
    source = """
    if ready?(a) do
      if valid?(a) do
        run(a)
      end
    end
    """

    assert format(source) == """
           if ready?(a) && valid?(a) do
             run(a)
           end
           """
  end

  test "regroups a nested && without parentheses" do
    source = """
    if ready?(a) do
      if valid?(a) && run?(a) do
        run(a)
      end
    end
    """

    assert format(source) == """
           if ready?(a) && valid?(a) && run?(a) do
             run(a)
           end
           """
  end

  test "prints a cond of one condition as an if" do
    source = """
    cond do
      ready?(a) -> run(a)
      true -> wait(a)
    end
    """

    assert format(source) == """
           if ready?(a) do
             run(a)
           else
             wait(a)
           end
           """

    # Two conditions stay a cond.
    source = """
    cond do
      ready?(a) -> run(a)
      done?(a) -> :ok
      true -> wait(a)
    end
    """

    assert format(source) == source
  end

  test "rewrites a cond of more conditions, keeping its clauses" do
    source = """
    def f(x, y) do
      cond do
        ready?(x) ->
          1

        !done?(y) ->
          2

        true ->
          3
      end
    end
    """

    assert format(source) == """
           def f(x, y) do
             cond do
               ready?(x) ->
                 1

               done?(y) ->
                 3

               true ->
                 2
             end
           end
           """

    # Two clauses with one body stay two, neither `y || z -> 2` nor an
    # `if` of one condition. `x == [] -> nil; true -> g(x)` turned around
    # is no simpler, though a rewrite builds a bare `[]` where the parser
    # wraps it.
    for source <- [
          """
          def f(x, y) do
            cond do
              ready?(y) -> 1
              x == [] -> nil
              true -> g(x)
            end
          end
          """,
          """
          def f(x, y, z) do
            cond do
              ready?(x) -> 1
              y -> 2
              z -> 2
              true -> 3
            end
          end
          """,
          """
          def f(x, y) do
            cond do
              x -> 1
              y -> 1
              true -> 2
            end
          end
          """
        ] do
      assert format(source) == source
    end

    # Turning a negated first condition around would nest the rest under
    # it. Leaving an `if` as an operand of `||` would put a block in an
    # expression.
    for source <- [
          """
          def f(x, y) do
            cond do
              !ready?(x) -> {:error, x}
              y -> 1
              true -> 2
            end
          end
          """,
          """
          def f(a, b) do
            cond do
              a > b -> true
              a < b -> false
              true -> g(a, b)
            end
          end
          """
        ] do
      assert format(source) == source
    end

    # Without a final `true`, a `cond` raises when no condition holds.
    source = """
    def f(x, y) do
      cond do
        x -> 1
        y -> 1
      end
    end
    """

    assert format(source) == source
  end

  test "keeps a conditional whose value is thrown away a conditional" do
    source = """
    def f(t, k, v, state) do
      case :ets.lookup(t, k) do
        [] -> fresh?(v)
        _ -> false
      end

      if ready?(state) do
        true
      else
        started?(state)
      end

      {:reply, :ok, state}
    end
    """

    assert format(source) == source

    # The same as the block's last expression, whose value is returned.
    assert format("""
           def f(t, k, v) do
             :ok = log(k)

             case :ets.lookup(t, k) do
               [] -> fresh?(v)
               _ -> false
             end
           end
           """) == """
           def f(t, k, v) do
             :ok = log(k)

             :ets.lookup(t, k) == [] && fresh?(v)
           end
           """

    # A statement that stays a conditional is still simplified.
    assert format("""
           def f(a, b) do
             if a do
               if b do
                 go()
               end
             end

             :ok
           end
           """) == """
           def f(a, b) do
             if a && b do
               go()
             end

             :ok
           end
           """
  end

  test "keeps the clauses of a cond nested in what it rewrites" do
    # argus's `Prebuilt.musl_target/0`: the `cond` is the body of a `with`,
    # and merging its clauses into `||` would undo them.
    source = """
    def f do
      with {:ok, triple} <- platform() do
        cond do
          not String.ends_with?(triple, "-linux-musl") -> :ok
          Toolchain.build_target() == triple -> :ok
          true -> {:error, {:needs_target, triple}}
        end
      end
    end
    """

    assert format(source) == source
  end

  test "leaves an if alone that turning around would nest" do
    # `if c` with the `if` that was the `else` as its `do` nests one
    # deeper, for the negation it saves.
    source = """
    def f(c, d) do
      if !ready?(c) do
        :wait
      else
        if d do
          run(c)
        else
          stop(c)
        end
      end
    end
    """

    assert format(source) == source
  end

  test "drops what a boolean already says" do
    assert format("def f(x, y), do: if(x == y, do: true, else: false)\n") ==
             "def f(x, y), do: x == y\n"

    assert format("def f(x, y), do: !!(x == y) and (x == 1) == false\n") ==
             "def f(x, y), do: x == y and x != 1\n"

    # `x` may be any term, so `x == true` is not `x`.
    assert format("def f(x), do: x == true\n") == "def f(x), do: x == true\n"
  end

  test "leaves an expression alone when a comment lies within it" do
    # Swapping the branches would leave each comment above the other's code.
    source = """
    def f(c, x) do
      if !c do
        # Not c.
        x + 1
      else
        # c.
        x - 1
      end
    end
    """

    assert format(source) == source
  end

  test "keeps a rewrite only when the code gets smaller" do
    # The core is smaller, `if c, do: nil, else: x`, but the code is not:
    # an `if` without `else` returns nil without saying so.
    source = """
    def f(c, x) do
      if !c do
        x
      end
    end
    """

    assert format(source) == source
  end

  test "takes its rules from the :burnish option" do
    source = "def f(a), do: a && a\n"
    assert format(source) == source
    assert Formatter.format(source, burnish: [rules: [:and_same]]) == "def f(a), do: a\n"
  end

  test "keeps the layout of what a rewrite leaves alone" do
    assert format("def f(x, y), do: if(x, do: y, else: 2 * 0 + 2)\n") ==
             "def f(x, y), do: if(x, do: y, else: 2)\n"
  end

  test "leaves macro arguments alone, as a macro sees them as code" do
    source = """
    test "sums" do
      assert x == 4 + 0
      expr(1 + 0)
    end
    """

    assert format(source) == source
  end

  test "leaves patterns, guards and quoted code alone" do
    source = """
    def f(x) when x + 0 > 1 do
      quote do
        unquote(x) + 0
      end
    end
    """

    assert format(source) == source
  end

  test "keeps constants as written: folding would hide where they came from" do
    assert format("def f, do: 60 + 60 + 345\n") == "def f, do: 60 + 60 + 345\n"
  end

  test "leaves a file that redefines Kernel's operators alone" do
    source = """
    defmodule M do
      import Kernel, except: [+: 2]
      def f, do: 1 + 0
    end
    """

    assert format(source) == source
  end

  test "leaves a file that calls an Elixir module written as an atom alone" do
    source = """
    defmodule M do
      def f(x), do: :"Elixir.Foo".bar(if !x, do: 1, else: 2)
    end
    """

    assert format(source) == source
  end

  test "leaves the arguments of a call through an aliased standard name alone" do
    source = """
    defmodule M do
      alias My.Enum
      def f(x), do: Enum.any?(if !x, do: 1, else: 2)
    end
    """

    assert format(source) == source
  end

  test "simplifies a comparison of a call that returns a boolean" do
    assert format("""
           def f(m, x, y) do
             a = Map.has_key?(m, :k) == true
             b = !!is_atom(x)
             c = if x < y, do: true, else: is_nil(y)
             {a, b, c}
           end
           """) == """
           def f(m, x, y) do
             a = Map.has_key?(m, :k)
             b = is_atom(x)
             c = x < y || is_nil(y)
             {a, b, c}
           end
           """
  end

  test "knows the standard predicates that return a boolean" do
    assert format("""
           def f(n, l, a, b) do
             x = Integer.is_even(n) == true
             y = !!List.keymember?(l, :k, 0)
             z = if Map.equal?(a, b), do: true, else: Integer.is_odd(n)
             {x, y, z}
           end
           """) == """
           def f(n, l, a, b) do
             x = Integer.is_even(n)
             y = List.keymember?(l, :k, 0)
             z = Map.equal?(a, b) || Integer.is_odd(n)
             {x, y, z}
           end
           """
  end

  test "leaves alone a call that may not return a boolean" do
    source = """
    defmodule M do
      alias My.Map
      def f(m, x), do: {Map.has_key?(m, :k) == true, has_key?(m, :k) == true, !!List.first(x)}
    end
    """

    assert format(source) == source
  end

  test "simplifies a case on a boolean, keeping it a case" do
    assert format("""
           def f(x, y, m) do
             a =
               case !(x > y) do
                 true -> :small
                 false -> :big
               end

             b =
               case Map.has_key?(m, :k) do
                 false -> false
                 true -> true
               end

             {a, b}
           end
           """) == """
           def f(x, y, m) do
             a =
               case x <= y do
                 true -> :small
                 false -> :big
               end

             b =
               Map.has_key?(m, :k)

             {a, b}
           end
           """
  end

  test "simplifies and, or and not on a boolean, keeping the operator" do
    assert format("""
           def f(a, b, c) do
             if not (a > b) and c do
               is_atom(a) or false
             else
               not not is_nil(b)
             end
           end
           """) == """
           def f(a, b, c) do
             if a <= b and c do
               is_atom(a)
             else
               is_nil(b)
             end
           end
           """
  end

  test "keeps a part of the original that a rewrite moves as it was written" do
    assert format("""
           def f(a, b, db) do
             if a != [] or b != [], do: extended?(db, a, b), else: false
           end
           """) == """
           def f(a, b, db) do
             (a != [] or b != []) && extended?(db, a, b)
           end
           """
  end

  test "makes no junction of a boolean and a value" do
    source = """
    def f(t, k, v) do
      case :ets.lookup(t, k) do
        [] -> :ets.insert(t, {k, v})
        _ -> false
      end
    end

    def g(proof) do
      case verify(proof) do
        true -> true
        _ -> {:error, :unverified}
      end
    end
    """

    assert format(source) == source

    # A value on the left is a default, and a variable may hold a boolean.
    assert format("""
           def f(salt, nonce, ok, flag) do
             {if(salt, do: salt, else: nonce), if(ok == 1, do: flag, else: false)}
           end
           """) == """
           def f(salt, nonce, ok, flag) do
             {salt || nonce, ok == 1 && flag}
           end
           """
  end

  test "makes no junction with an operand over several lines" do
    source = """
    def f(failing_step, prop_violations, results) do
      if failing_step == nil and prop_violations == [] do
        true
      else
        Enum.all?(results, fn result ->
          result.status == :ok and result.checked_properties == result.expected_properties and
            result.violations == []
        end)
      end
    end
    """

    assert format(source) == source
  end

  test "keeps the branches in the order the author wrote them" do
    assert format("""
           def f(tag, state) do
             unless tag == :upper_ident do
               {:error, tag}
             else
               state = advance(state)
               parse(state)
             end
           end
           """) == """
           def f(tag, state) do
             if tag != :upper_ident do
               {:error, tag}
             else
               state = advance(state)
               parse(state)
             end
           end
           """
  end

  test "reads is_nil/1 as == nil" do
    assert format("def f(x), do: if(is_nil(x), do: nil, else: g(x))\n") ==
             "def f(x), do: if(x != nil, do: g(x))\n"

    source = "def f(x), do: {if(is_nil(x), do: a(), else: b()), is_nil(x) or x == 0}\n"
    assert format(source) == source
  end

  test "prints a strict operator only where its left operand is a boolean" do
    assert format("""
           def f(a, b, c), do: if(is_atom(a) and b, do: if(c, do: 1, else: 2), else: 2)
           """) == """
           def f(a, b, c), do: if((is_atom(a) and b) && c, do: 1, else: 2)
           """
  end

  test "rewrites the arguments of a call to the module's own function" do
    assert format("""
           defmodule A do
             def f(opts, state, value) do
               emit(Map.get(opts, :same_site, nil), if(value == false, do: nil, else: :impl))
             end

             defp emit(a, b), do: {a, b}
           end
           """) == """
           defmodule A do
             def f(opts, state, value) do
               emit(Map.get(opts, :same_site), if(value != false, do: :impl))
             end

             defp emit(a, b), do: {a, b}
           end
           """
  end

  # `_name` binds `name`, and the clause's body may read it: only `_` is
  # a wildcard, so `_path ->` stays a `case`.
  test "keeps the binding of an underscored name in a case clause" do
    code = """
    def f(mode, _other) do
      case mode do
        :new -> nil
        _other -> handle(_other)
      end
    end

    def g(name) do
      case System.find_executable(name) do
        nil -> false
        _path -> true
      end
    end
    """

    assert format(code) == code
  end

  test "simplifies a case on an atom with a wildcard clause" do
    assert format("""
           def f(name) do
             case System.find_executable(name) do
               nil -> false
               _ -> true
             end
           end

           def g(a, b) do
             case Version.compare(a, b) do
               :lt -> true
               _ -> false
             end
           end
           """) == """
           def f(name) do
             System.find_executable(name) != nil
           end

           def g(a, b) do
             Version.compare(a, b) == :lt
           end
           """
  end

  test "simplifies a case on a string with a wildcard clause" do
    assert format("""
           def f(s) do
             case s do
               "a" -> true
               _ -> false
             end
           end

           def g(s, x) do
             case String.trim(s) do
               "" -> x
               _ -> x
             end
           end
           """) == """
           def f(s) do
             s == "a"
           end

           def g(s, x) do
             case String.trim(s) do
               "" -> x
               _ -> x
             end
           end
           """
  end

  test "simplifies a case on [] with a wildcard clause" do
    assert format("""
           def f(xs) do
             case xs do
               [] -> true
               _ -> false
             end
           end

           def g(rows) do
             case rows do
               [] -> nil
               _ -> Enum.max(rows)
             end
           end

           def h(xs) do
             case xs do
               [] -> 0
               _ -> 1
             end
           end
           """) == """
           def f(xs) do
             xs == []
           end

           def g(rows) do
             if rows != [] do
               Enum.max(rows)
             end
           end

           def h(xs) do
             case xs do
               [] -> 0
               _ -> 1
             end
           end
           """
  end

  test "keeps a case on a string a case where its branches do not simplify" do
    source = """
    def f(s) do
      case s do
        "a" -> :yes
        _ -> :no
      end
    end
    """

    assert format(source) == source
  end

  test "keeps a case on an atom a case where its branches do not simplify" do
    source = """
    def f(op, a) do
      case op do
        :merge -> [a]
        _ -> [a, a]
      end
    end
    """

    assert format(source) == source

    assert format("""
           def f(op, a) do
             case op do
               :merge -> if(a, do: 1, else: 1)
               _ -> 2
             end
           end
           """) == """
           def f(op, a) do
             case op do
               :merge -> 1
               _ -> 2
             end
           end
           """
  end

  test "keeps a case on a boolean with a wildcard clause a case" do
    source = """
    def f(x, a, b) do
      case is_atom(x) do
        true -> a
        _false -> b
      end
    end
    """

    assert format(source) == source

    assert format("""
           def f(x) do
             case is_atom(x) do
               false -> false
               _ -> true
             end
           end
           """) == """
           def f(x) do
             is_atom(x)
           end
           """
  end

  describe "code the core cannot see" do
    test "leaves alone code that may bind or read its caller's variables" do
      # `destructure/2` binds `z` for the inner `if`'s branches, which the
      # right of `&&` would not; `binding/0` and `__ENV__` read every
      # variable; a macro the file defines may do either with `var!/1`.
      for source <- [
            """
            def f(a, z) do
              if a do
                if destructure([z], [1]), do: z, else: :no
              else
                :no
              end
            end
            """,
            """
            def f(xs) do
              Enum.reduce(xs, [], fn x, acc -> [Kernel.binding() | acc] end) |> Enum.reverse()
            end
            """,
            """
            def f(xs) do
              Enum.reduce(xs, [], fn x, acc -> [__ENV__.versioned_vars | acc] end) |> Enum.reverse()
            end
            """,
            """
            defmodule M do
              defmacrop peek, do: quote(do: var!(acc))

              def f(xs, acc) do
                Enum.reduce(xs, [], fn x, acc -> [{x, peek()} | acc] end) |> Enum.reverse()
              end
            end
            """
          ] do
        assert format(source) == source
        assert Formatter.format(source, burnish: [relation: :raises]) == source
      end
    end

    test "takes no special form for a variable a pattern binds" do
      # `__MODULE__` in a pattern matches only the module's name: the
      # `case` raises on any other value, and a `for` would skip it.
      for source <- [
            """
            def f(m) do
              case Map.fetch(m, :k) do
                {:ok, __MODULE__} -> __MODULE__
                :error -> nil
              end
            end
            """,
            """
            def f(xs) do
              Enum.reduce(xs, [], fn __MODULE__, acc -> if ok?(), do: [1 | acc], else: acc end)
              |> Enum.reverse()
            end
            """
          ] do
        assert format(source) == source
      end
    end

    test "keeps a pipe into a macro as written" do
      for source <- [
            "def f(a, b), do: !(a == b) |> assert()\n",
            "def f(xs), do: xs |> Enum.map(fn x -> {x, x} end) |> Map.new() |> dbg()\n"
          ] do
        assert format(source) == source
      end
    end
  end

  describe "binders" do
    test "writes nested cases that pass on what they do not match as one with" do
      # Ash's `Ash.Type.Union.cast_input/3`.
      assert format("""
             def f(types, type, cast_fn, value) do
               case Keyword.fetch(types, type) do
                 {:ok, config} ->
                   case cast_fn.(config[:type], value, config[:constraints]) do
                     {:ok, casted_value} ->
                       {:ok, %Ash.Union{value: casted_value, type: type}}

                     other ->
                       other
                   end

                 other ->
                   other
               end
             end
             """) == """
             def f(types, type, cast_fn, value) do
               with {:ok, config} <- Keyword.fetch(types, type),
                    {:ok, casted_value} <- cast_fn.(config[:type], value, config[:constraints]) do
                 {:ok, %Ash.Union{value: casted_value, type: type}}
               end
             end
             """
    end

    test "writes a case that passes on what it does not match as a with" do
      assert format("""
             def f(x) do
               case Repo.insert(x) do
                 {:ok, user} -> {:ok, Map.put(user, :new, true)}
                 other -> other
               end
             end
             """) == """
             def f(x) do
               with {:ok, user} <- Repo.insert(x) do
                 {:ok, Map.put(user, :new, true)}
               end
             end
             """
    end

    test "writes a with for a success that carries more beside it" do
      # kafka_ex's `Client.update_metadata/2`.
      assert format("""
             def f(ctx, state) do
               case handle_request_with_retry(ctx, state) do
                 {{:ok, metadata}, updated} -> {{:ok, metadata}, %{updated | metadata: metadata}}
                 error_result -> error_result
               end
             end
             """) == """
             def f(ctx, state) do
               with {{:ok, metadata}, updated} <- handle_request_with_retry(ctx, state) do
                 {{:ok, metadata}, %{updated | metadata: metadata}}
               end
             end
             """
    end

    test "drops a with or a case that gives back what it matched" do
      # Pleroma's `SideEffects.handle_object_creation/3`.
      assert format("""
             def f(object, meta) do
               with {:ok, object, meta} <- Pipeline.common_pipeline(object, meta) do
                 {:ok, object, meta}
               end
             end
             """) == """
             def f(object, meta) do
               Pipeline.common_pipeline(object, meta)
             end
             """

      assert format("""
             def f(x) do
               case g(x) do
                 {:ok, y} -> {:ok, y}
                 other -> other
               end
             end
             """) == """
             def f(x) do
               g(x)
             end
             """
    end

    test "leaves alone what a with would change or make harder to read" do
      for source <- [
            # A `case` raises on what no clause matches, where a `with`
            # would give it back.
            """
            def f(x) do
              case g(x) do
                {:ok, y} -> h(y)
                :error -> :error
              end
            end
            """,
            # A pattern that names a variable twice compares the two.
            """
            def f(x) do
              case g(x) do
                {:ok, y, y} -> h(y)
                other -> other
              end
            end
            """,
            # A match in a pattern, which the core does not model.
            """
            def f(x) do
              case g(x) do
                {:ok, y} -> h(y)
                {:error, _} = e -> e
              end
            end
            """,
            # A `with` whose clauses bind nothing reads as a test.
            """
            def f(x) do
              case g(x) do
                nil -> h(x)
                found -> found
              end
            end
            """,
            # A guard.
            """
            def f(x) do
              case g(x) do
                {:ok, y} when y > 0 -> h(y)
                other -> other
              end
            end
            """,
            # A `with` that matches an error reads backwards (roux's
            # `Runtime.query!/3`).
            """
            def f(db, name, key) do
              case query(db, name, key) do
                {:error, reason} -> throw({:roux_query_error, reason})
                result -> result
              end
            end
            """,
            # So does one that matches a shape rather than a success.
            """
            def f(token) do
              case :erl_scan.location(token) do
                {line, _column} -> line
                line -> line
              end
            end
            """
          ] do
        assert format(source) == source
      end
    end
  end

  describe "loops" do
    test "writes a reversed reduce that skips elements as a for" do
      # Glific's `Partners.set_out_of_office_values/1`.
      assert format("""
             def f(out_of_office) do
               Enum.reduce(out_of_office.enabled_days, [], fn x, acc ->
                 if x.enabled, do: [x.id | acc], else: acc
               end)
               |> Enum.reverse()
             end
             """) == """
             def f(out_of_office) do
               for x <- out_of_office.enabled_days, x.enabled do
                 x.id
               end
             end
             """

      assert format("""
             def f(paths, output) do
               Enum.reduce(paths, [], fn path, acc ->
                 if File.dir?(path) do
                   acc
                 else
                   [Path.relative_to(path, output) | acc]
                 end
               end)
               |> Enum.reverse()
             end
             """) == """
             def f(paths, output) do
               for path <- paths, !File.dir?(path) do
                 Path.relative_to(path, output)
               end
             end
             """
    end

    test "leaves a reduce alone that a for would take a pipe into" do
      # ex_doc's `Formatter.copy_assets/2`: the pipe would print between
      # `<-` and the filter.
      source = """
      def f(dir_or_files, target_dir, output) do
        dir_or_files
        |> File.cp_r!(target_dir, dereference_symlinks: true)
        |> Enum.reduce([], fn path, acc ->
          if File.dir?(path) do
            acc
          else
            [Path.relative_to(path, output) | acc]
          end
        end)
        |> Enum.reverse()
      end
      """

      assert format(source) == source
    end
  end

  test "leaves alone a case on an integer or with a clause that binds" do
    # `case x do 1 -> ...` does not match `1.0`, which `x == 1` takes.
    for source <- [
          """
          def f(x) do
            case x do
              1 -> true
              _ -> false
            end
          end
          """,
          """
          def f(x) do
            case g(x) do
              :error -> false
              y -> y
            end
          end
          """
        ] do
      assert format(source) == source
    end
  end

  test "prints an if it builds where Elixir's printer would raise" do
    # Elixir's printer raises on the `if` a `cond` prints as, with keys as
    # `quote` writes them, as a map's value inside a one-line `do:`. The
    # formatter prints it with the keys as the parser writes them.
    assert format("""
           def f(arity, name),
             do: %{
               label: name,
               text:
                 cond do
                   arity == 0 -> "\#{name}()"
                   true -> "\#{name}(x)"
                 end
             }
           """) == """
           def f(arity, name),
             do: %{
               label: name,
               text:
                 if arity == 0 do
                   "\#{name}()"
                 else
                   "\#{name}(x)"
                 end
             }
           """
  end

  test "leaves alone and, or and not on what may not be a boolean" do
    # Each raises on an `x` that is not a boolean, where its simplified
    # form would not.
    source = """
    def f(x, y) do
      {x and true, x or false, not not x, not (x and y)}
    end
    """

    assert format(source) == source
  end

  test "leaves alone a case on what may not be a boolean" do
    source = """
    def f(x) do
      case g(x) do
        true -> 1 + 0
        false -> 2
      end
    end
    """

    assert format(source) == """
           def f(x) do
             case g(x) do
               true -> 1
               false -> 2
             end
           end
           """
  end

  test "leaves out a default argument passed explicitly" do
    assert format("""
           def f(m, xs, opts) do
             a = Map.get(m, :k, nil)
             b = xs |> Enum.map_join("", &to_string/1)
             c = Enum.find(xs, nil, &is_atom/1)
             d = if Keyword.get(opts, :on, nil), do: a, else: b
             {c, d, Enum.join(xs, "")}
           end
           """) == """
           def f(m, xs, opts) do
             a = Map.get(m, :k)
             b = xs |> Enum.map_join(&to_string/1)
             c = Enum.find(xs, &is_atom/1)
             d = if Keyword.get(opts, :on), do: a, else: b
             {c, d, Enum.join(xs)}
           end
           """
  end

  test "builds a map from what Enum.map/2 returns with one call of Map.new/2" do
    assert format("""
           def f(pairs, ids, opts) do
             a = pairs |> Enum.map(fn {k, v} -> {v, k} end) |> Map.new()
             b = Enum.into(Enum.map(ids, &{&1, nil}), %{})
             c = Map.new(Enum.map(Keyword.get(opts, :rows, nil), &Row.pair/1))
             {a, b, c}
           end
           """) == """
           def f(pairs, ids, opts) do
             a = pairs |> Map.new(fn {k, v} -> {v, k} end)
             b = Map.new(ids, &{&1, nil})
             c = Map.new(Keyword.get(opts, :rows), &Row.pair/1)
             {a, b, c}
           end
           """
  end

  test "builds a set from what Enum.map/2 returns with one call of MapSet.new/2" do
    assert format("""
           def f(rows, ids) do
             a = rows |> Enum.map(& &1.id) |> MapSet.new()
             b = Enum.into(Enum.map(ids, &to_string/1), MapSet.new())
             {a, b}
           end
           """) == """
           def f(rows, ids) do
             a = rows |> MapSet.new(& &1.id)
             b = MapSet.new(ids, &to_string/1)
             {a, b}
           end
           """
  end

  test "indexes and maps a split string with one call of Enum.with_index/2" do
    assert format("""
           def f(text) do
             text
             |> String.split("\\n")
             |> Enum.with_index()
             |> Enum.map(fn {line, n} -> {n + 1, line} end)
           end
           """) == """
           def f(text) do
             text
             |> String.split("\\n")
             |> Enum.with_index(fn line, n -> {n + 1, line} end)
           end
           """
  end

  test "indexes and maps any subject with Enum.with_index/2 only under the :raises relation" do
    source = """
    def f(xs), do: xs |> Enum.with_index() |> Enum.map(fn {x, i} -> {i, x} end)
    """

    assert format(source) == source

    assert Formatter.format(source, burnish: [relation: :raises]) == """
           def f(xs), do: xs |> Enum.with_index(fn x, i -> {i, x} end)
           """
  end

  test "keeps Enum.map/2 piped into MapSet.new/1 where MapSet is aliased" do
    source = """
    defmodule A do
      alias My.MapSet

      def f(xs), do: xs |> Enum.map(&swap/1) |> MapSet.new()
    end
    """

    assert format(source) == source
  end

  test "keeps Enum.map/2 piped into Map.new/1 where a module is aliased" do
    source = """
    defmodule A do
      alias My.Map

      def f(xs), do: xs |> Enum.map(&swap/1) |> Map.new()
    end
    """

    assert format(source) == source
  end

  test "joins with one call of Enum.map_join/3 only under the :raises relation" do
    source = """
    def f(xs, rows) do
      a = xs |> Enum.map(&to_string/1) |> Enum.join(", ")
      b = Enum.join(Enum.map(rows, fn {k, v} -> "\#{k}=\#{v}" end), "&")
      {a, b}
    end
    """

    assert format(source) == source
    assert Formatter.format(source, burnish: [relation: :same]) == source

    assert Formatter.format(source, burnish: [relation: :raises]) == """
           def f(xs, rows) do
             a = xs |> Enum.map_join(", ", &to_string/1)
             b = Enum.map_join(rows, "&", fn {k, v} -> "\#{k}=\#{v}" end)
             {a, b}
           end
           """
  end

  test "prints a pipeline over several lines joined with Enum.map_join/3 on one" do
    source = """
    def f(xs) do
      xs
      |> Enum.map(&format_term/1)
      |> Enum.join("\\n")
    end
    """

    assert Formatter.format(source, burnish: [relation: :raises]) == """
           def f(xs) do
             xs
             |> Enum.map_join("\\n", &format_term/1)
           end
           """
  end

  test "raises on a relation it does not know" do
    assert_raise ArgumentError,
                 ~r/:relation option of :burnish to be :same or :raises, got: :any/,
                 fn ->
                   Formatter.format("x\n", burnish: [relation: :any])
                 end
  end

  test "refuses an unknown rule or option" do
    for {burnish, message} <- [
          {[rules: [:not_nott]], ~r/unknown rules: \[:not_nott\]/},
          {[rules: :not_not], ~r/:rules option of :burnish to be a list of rules/},
          {[relaton: :raises], ~r/:burnish options to be among/},
          {:raises, ~r/:burnish option to be a keyword list/}
        ] do
      assert_raise ArgumentError, message, fn -> Formatter.format("x\n", burnish: burnish) end
    end
  end

  test "formats an excluded file as Elixir does, without rewriting it" do
    source = "def f(a, b), do: if(a == 1, do: true, else: b)\n"
    excluded = [burnish: [exclude: ["test/fixtures"]]]

    assert Formatter.format(source, [file: "test/fixtures/shape.ex"] ++ excluded) == source
    assert Formatter.format(source, [file: "test/fixtures_test.exs"] ++ excluded) =~ "a == 1 || b"
    assert Formatter.format(source, [file: "lib/shape.ex"] ++ excluded) =~ "a == 1 || b"
    assert Formatter.format(source, excluded) =~ "a == 1 || b"

    assert_raise ArgumentError, ~r/:exclude option of :burnish to be a list of paths/, fn ->
      Formatter.format(source, burnish: [exclude: "test/fixtures"])
    end
  end

  @tag :tmp_dir
  test "counts an excluded path from an umbrella app's .formatter.exs too", %{tmp_dir: tmp_dir} do
    # `mix format` at an umbrella's root gives the app's options and the
    # file's path from the root, not the app.
    app = Path.join(tmp_dir, "apps/a")
    File.mkdir_p!(Path.join(app, "test/fixtures"))
    File.write!(Path.join(app, ".formatter.exs"), "[]")
    source = "def f(a, b), do: if(a == 1, do: true, else: b)\n"
    file = Path.join(app, "test/fixtures/shape.ex")

    assert Formatter.format(source, file: file, burnish: [exclude: ["test/fixtures"]]) == source
  end

  test "prints the code it did not rewrite as Elixir does" do
    # Normalizing the whole file, as `Code.quoted_to_algebra/2` does,
    # printed the keyword below as `[uniq: true] do`.
    source = """
    def f(xs) do
      for x <- xs,
          # A comment.
          x > 1,
          uniq: true do
        x
      end
    end

    def g(x), do: if(x > 1, do: nil, else: x)
    """

    assert format(source) == """
           def f(xs) do
             for x <- xs,
                 # A comment.
                 x > 1,
                 uniq: true do
               x
             end
           end

           def g(x), do: if(x <= 1, do: x)
           """
  end

  test "takes a String predicate with a literal pattern for a boolean" do
    assert format("""
           def f(s, x) do
             if String.starts_with?(s, "a"), do: x, else: false
           end

           def g(s, p, x) do
             if String.starts_with?(s, p), do: x, else: false
           end
           """) == """
           def f(s, x) do
             String.starts_with?(s, "a") && x
           end

           def g(s, p, x) do
             if String.starts_with?(s, p), do: x, else: false
           end
           """
  end

  test "keeps a default passed to a module whose name the file aliases" do
    # `My.Exception` need not define `format/2`.
    source = """
    defmodule A do
      alias My.Exception

      def f(k, e), do: Exception.format(k, e, [])
      def g(argv), do: argv |> OptionParser.parse([]) |> elem(0)
      defmodule OptionParser, do: def(parse(argv, opts), do: {argv, opts})
    end
    """

    assert format(source) == source
  end

  test "leaves out a default that is an empty list, a number or an atom" do
    assert format("""
           def f(e, xs, s, x) do
             {Exception.format(:error, e, []), Enum.chunk_every(xs, 2, 1, []),
              Enum.sort_by(xs, & &1.n, :asc), Integer.parse(s, 10), Float.round(x, 0)}
           end
           """) == """
           def f(e, xs, s, x) do
             {Exception.format(:error, e), Enum.chunk_every(xs, 2, 1), Enum.sort_by(xs, & &1.n),
              Integer.parse(s), Float.round(x)}
           end
           """
  end

  test "keeps an argument that is not the default, or not written as it" do
    source = """
    defmodule M do
      def f(m, default), do: {Map.get(m, :k, :none), Map.get(m, :k, default), Enum.join(m, ",")}
    end
    """

    assert format(source) == source
  end

  test "leaves the arguments of a call through an aliased name alone" do
    source = """
    defmodule M do
      alias My.Map
      def f(m), do: Map.get(m, :k, nil)
    end
    """

    assert format(source) == source
  end

  test "prints a file with nothing to simplify as Elixir's formatter does" do
    # burnish's own modules keep a `case` where a `with` would do, as
    # Lynx translates them and the Lean proofs follow each translation.
    rules = Formatter.default_rules() -- [:match_var, :case_subject, :match_self, :match_same]

    for file <- Path.wildcard("lib/**/*.ex") do
      source = File.read!(file)

      assert Formatter.format(source, burnish: [rules: rules]) ==
               IO.iodata_to_binary([Code.format_string!(source), ?\n]),
             file
    end
  end

  test "is idempotent" do
    once = format("def f(x), do: if(x, do: 1 + 0 + 0, else: 1)\n")
    assert format(once) == once
  end

  test "rewrites around a clause that binds a variable" do
    # The clause's binding is the clause's alone, so it is one call.
    source = """
    def f(c, x) do
      if c == :a do
        nil
      else
        y = g(x)
        h(y)
      end
    end
    """

    assert format(source) == """
           def f(c, x) do
             if c != :a do
               y = g(x)
               h(y)
             end
           end
           """
  end

  test "rewrites an unless or a cond whose clause binds a variable" do
    source = """
    def f(c) do
      unless c do
        y = g()
        h(y)
      else
        :ok
      end
    end

    def k(x) do
      cond do
        x == 0 ->
          y = g()
          h(y)

        true ->
          x
      end
    end
    """

    assert format(source) == """
           def f(c) do
             if c do
               :ok
             else
               y = g()
               h(y)
             end
           end

           def k(x) do
             if x == 0 do
               y = g()
               h(y)
             else
               x
             end
           end
           """
  end

  test "rewrites a call whose function binds a variable in its body" do
    source = """
    def f(xs), do: Enum.map_join(xs, "", fn x -> y = g(x); h(y) end)
    """

    assert format(source) == """
           def f(xs),
             do:
               Enum.map_join(xs, fn x ->
                 y = g(x)
                 h(y)
               end)
           """
  end

  test "keeps a clause that binds a variable within its if" do
    # Both clauses are the same, but either alone would bind `y` for the
    # code after the `if`.
    source = """
    def f(c) do
      if c do
        y = g()
        h(y)
      else
        y = g()
        h(y)
      end
    end
    """

    assert format(source) == source
  end

  test "rewrites what a rewrite keeps within it in the same run" do
    # Dropping the outer default moves the function to another argument,
    # the inner call with it.
    source = """
    def f(xs), do: Enum.map_join(xs, "", fn ys -> Enum.join(ys, "") end)
    def g(xs, y), do: if(xs, do: xs, else: if(y, do: y, else: []))
    """

    assert format(source) == """
           def f(xs), do: Enum.map_join(xs, fn ys -> Enum.join(ys) end)
           def g(xs, y), do: xs || y || []
           """
  end

  test "keeps the original where Elixir's printer would change the code" do
    # Both branches are the same, so the outer `if` simplifies away, but
    # Elixir prints `(!if ... end) - 1` as `!if ... end - 1`, which parses
    # as `!((if ... end) - 1)`.
    source = """
    def f(c) do
      if c do
        !if c do
          0
        else
          1
        end
      else
        !if c do
          0
        else
          1
        end
      end - 1
    end
    """

    assert format(source) == source
  end

  # A call's code as generated, without metadata or the parser's wrappers
  # around literals. The log names a call and the world answers it by this
  # code, so a call printed on another line is the same call.
  defp unlined({:call, code}) do
    {:call,
     Macro.prewalk(code, fn
       {:__block__, _meta, [literal]} when is_atom(literal) or is_binary(literal) -> literal
       node -> Macro.update_meta(node, fn _ -> [] end)
     end)}
  end

  defp unlined({:op, op, a, b}), do: {:op, op, unlined(a), unlined(b)}
  defp unlined({:not, a}), do: {:not, unlined(a)}
  defp unlined({:if, c, t, e}), do: {:if, unlined(c), unlined(t), unlined(e)}
  defp unlined({tag, a, b}) when tag in [:and, :or], do: {tag, unlined(a), unlined(b)}
  defp unlined({tag, a, b}) when tag in [:case, :cons], do: {tag, unlined(a), unlined(b)}
  defp unlined({:match, p, t, e}), do: {:match, p, unlined(t), unlined(e)}
  defp unlined({:tuple, l}), do: {:tuple, unlined(l)}
  defp unlined(leaf), do: leaf

  # Where the expression sits: a template around it and the way back to
  # it from the `def`'s body. A do-block can go in the first only, as
  # Elixir's printer prints it otherwise in the others.
  defp context do
    StreamData.member_of([
      {&"def f(x, y) do\n#{&1}\nend\n", & &1},
      {&"def f(x, y), do: (#{&1})\n", & &1},
      {&"def f(x, y), do: %{k: #{&1}}\n", fn {:%{}, _, [{_k, v}]} -> v end},
      {&"def f(x, y), do: [#{&1}, 0]\n", fn {:__block__, _, [[v, _zero]]} -> v end}
    ])
  end

  # End to end, through lowering, the e-graph, the checker, raising,
  # Elixir's printer and its parser. test/laws/lower_test.exs proves the
  # raising step; this holds the steps Lynx cannot model.
  property "formatting keeps what the code evaluates to" do
    opts = [literal_encoder: &{:ok, {:__block__, &2, [&1]}}, token_metadata: true]

    check all(
            expr <- CoreGen.expr(),
            {template, back} <- context(),
            seed <- StreamData.integer(),
            env <- CoreGen.env(),
            state <- CoreGen.state(env),
            max_runs: runs(500)
          ) do
      :rand.seed(:exsss, seed)
      source = template.(Macro.to_string(respell(Lower.raise_ast(expr, []))))
      formatted = Formatter.format(source, burnish: [rules: Simplify.rules()])
      {:ok, given} = source |> body(opts) |> back.() |> Lower.lower()
      {:ok, printed} = formatted |> body(opts) |> back.() |> Lower.lower()

      # Elixir's printer can print a form that parses as another
      # (`!if ... end and 0` as `!((if ... end) and 0)`), possibly a call
      # whose parts the formatter rewrites in place, which the comparison
      # cannot follow.
      if generated_calls?(given) do
        assert outcome(unlined(printed), env, state) == outcome(unlined(given), env, state)
        assert Simplify.cost(printed) <= Simplify.cost(given)
      end
    end
  end

  # The rest of a `cond` whose `else` is `e`: a nested `if` with an
  # `else` becomes another clause.
  defp cond_rest({:if, _meta, [c, [do: t, else: e]]}), do: [{:->, [], [[c], t]} | cond_rest(e)]
  defp cond_rest(e), do: [{:->, [], [[true], e]}]

  # Writes each operator and `if`, at random, as another form Elixir has
  # for it that lowers to the same term: a strict operator or a `case` on
  # `true` and `false` where the operand is a boolean, `unless`, a `cond`,
  # and for an `if` on `==` with an atom, a `case` on the atom and a
  # wildcard. On an operand that may not be a boolean, a strict operator
  # or `case` would be a call whose parts the formatter rewrites in place
  # by Elixir's evaluation, which the comparison could not follow.
  defp respell(ast) do
    Macro.postwalk(ast, fn
      {op, meta, [a | _] = args} = node when op in [:&&, :||, :!] ->
        if boolean?(a) and :rand.uniform(2) == 1, do: {strict(op), meta, args}, else: node

      {:if, meta, [{:==, _m, [subject, a]}, [do: t, else: e]]} = node when is_atom(a) ->
        case :rand.uniform(2) do
          1 ->
            {:case, meta, [subject, [do: [{:->, [], [[a], t]}, {:->, [], [[{:_, [], nil}], e]}]]]}

          2 ->
            node
        end

      {:if, meta, [c, [do: t, else: e]]} = node ->
        case :rand.uniform(4) do
          1 ->
            if boolean?(c),
              do: {:case, meta, [c, [do: [{:->, [], [[true], t]}, {:->, [], [[false], e]}]]]},
              else: node

          2 ->
            {:cond, meta, [[do: [{:->, [], [[c], t]} | cond_rest(e)]]]}

          3 ->
            {:unless, meta, [{:!, [], [c]}, [do: t, else: e]]}

          4 ->
            node
        end

      node ->
        node
    end)
  end

  # Whether every call in `term` is a leaf `CoreGen` makes.
  defp generated_calls?(
         {:call, {{:., _dot, [{:__aliases__, _alias, [:String]}, :starts_with?]}, _meta, _args}}
       ),
       do: true

  defp generated_calls?({:call, {name, _meta, _args}}), do: name in [:f, :g, :is_atom]

  defp generated_calls?({:call, _code}), do: false
  defp generated_calls?({:op, _op, a, b}), do: generated_calls?(a) and generated_calls?(b)
  defp generated_calls?({:not, a}), do: generated_calls?(a)

  defp generated_calls?({tag, a, b}) when tag in [:and, :or],
    do: generated_calls?(a) and generated_calls?(b)

  defp generated_calls?({:if, c, t, e}),
    do: generated_calls?(c) and generated_calls?(t) and generated_calls?(e)

  defp generated_calls?({tag, a, b}) when tag in [:case, :cons],
    do: generated_calls?(a) and generated_calls?(b)

  defp generated_calls?({:match, _p, t, e}), do: generated_calls?(t) and generated_calls?(e)
  defp generated_calls?({:tuple, l}), do: generated_calls?(l)

  defp generated_calls?(_leaf), do: true

  defp boolean?(ast) do
    case Lower.lower(ast) do
      {:ok, term} -> Burnish.Core.boolean?(term)
      :error -> false
    end
  end

  defp strict(:&&), do: :and
  defp strict(:||), do: :or
  defp strict(:!), do: :not

  defp body(source, opts) do
    {:def, _, [_, [{_, body}]]} = Code.string_to_quoted!(source, opts)
    body
  end
end
