defmodule Burnish.DifferentialTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Burnish.{Core, Lower}
  alias Burnish.Test.World

  import Burnish.Test.Runs

  # The laws prove the checker against `Core.eval/3`, the core's model of
  # Elixir, and the meaning laws tie only some forms to Elixir's own. This
  # ties the model to the BEAM itself: Elixir code, generated without
  # burnish's printer, run by `Code.eval_quoted/2` and by `Lower.lower/1`
  # then `eval/3`, must give the same value or raise, after the same
  # calls. Calls go to `Burnish.Test.World`, which answers as the core's
  # world does and records its answers for the core to be given.

  @world {:__aliases__, [], [:Burnish, :Test, :World]}
  @names [:x, :y, :v, :_w]

  property "the core gives what Elixir gives, for the code it models" do
    Process.put(:compared, 0)
    Process.put(:skipped, 0)

    check all(
            ast <- expr(),
            values <- list_of(value(), length: length(@names)),
            seed <- integer(),
            max_runs: runs(1000)
          ) do
      ast = numbered(ast)
      binding = Enum.zip(@names, values)

      case Lower.lower(ast) do
        {:ok, term} -> compare(ast, term, binding, seed)
        :error -> skip()
      end
    end

    # Code the core does not model is skipped; most of it must not be,
    # or the property would hold by comparing nothing.
    compared = Process.get(:compared)
    assert compared >= Process.get(:skipped), "compared only #{compared} cases"
  end

  test "a case clause binding an underscored name reads it, not the outer one" do
    # `_w ->` binds `_w`; a call in its body reads the subject's value.
    ast =
      {:case, [],
       [{:x, [], nil}, [do: [{:->, [], [[:a], nil]}, {:->, [], [[var(:_w)], call([:_w])]}]]]}

    {:ok, term} = Lower.lower(numbered(ast))
    assert compare(numbered(ast), term, [x: 1, y: 0, v: 0, _w: :outer], 0) == :compared
  end

  defp compare(ast, term, binding, seed) do
    case world_calls?(term) do
      true ->
        World.start(calls(ast), seed)
        real = run(ast, binding)
        {log, answers} = World.finish()

        case real do
          {:raise, :error, %CompileError{}} ->
            skip()

          _ran ->
            {model, {_answers, model_log}} = Core.eval(term, Map.new(binding), {answers, []})

            assert {model, model_log} === {real, log}, """
            the core and Elixir disagree on
              #{Macro.to_string(ast)}
            with #{inspect(binding)}
            Elixir:   #{inspect(real)} after #{length(log)} calls
            the core: #{inspect(model)} after #{length(model_log)} calls
            lowered:  #{inspect(term)}
            """

            Process.put(:compared, Process.get(:compared, 0) + 1)
            :compared
        end

      false ->
        skip()
    end
  end

  defp skip do
    Process.put(:skipped, Process.get(:skipped, 0) + 1)
    :skipped
  end

  # What Elixir gives: the value, or the raise as `catch` sees it, which
  # is how the core writes a raise.
  defp run(ast, binding) do
    {result, _diagnostics} =
      Code.with_diagnostics(fn ->
        try do
          {value, _binding} = Code.eval_quoted(ast, binding)
          {:ok, value}
        catch
          kind, reason -> {:raise, kind, reason}
        end
      end)

    result
  end

  # Whether every call in the lowered term is one to the world: anything
  # else the core leaves opaque, which Elixir runs and the core cannot.
  defp world_calls?({:call, code}), do: world_call?(code)
  defp world_calls?(term) when is_tuple(term), do: world_calls?(Tuple.to_list(term))
  defp world_calls?(list) when is_list(list), do: Enum.all?(list, &world_calls?/1)
  defp world_calls?(_leaf), do: true

  defp world_call?({{:., _, [@world, :call]}, _, [id, _binding]}) when is_integer(id), do: true
  defp world_call?(_code), do: false

  # Each call a distinct id, so the world can name its code.
  defp numbered(ast) do
    {ast, _n} =
      Macro.prewalk(ast, 0, fn node, n ->
        case node do
          {{:., m1, [@world, :call]}, m2, [_id, binding]} ->
            {{{:., m1, [@world, :call]}, m2, [n, binding]}, n + 1}

          other ->
            {other, n}
        end
      end)

    ast
  end

  defp calls(ast) do
    {_ast, codes} =
      Macro.prewalk(ast, %{}, fn
        {{:., _, [@world, :call]}, _, [id, _binding]} = node, codes ->
          {node, Map.put(codes, id, node)}

        node, codes ->
          {node, codes}
      end)

    codes
  end

  defp expr do
    leaf =
      one_of([
        integer(0..3),
        member_of([:a, true, false, nil, "a"]),
        map(member_of([:x, :y, :v]), &var/1),
        map(uniq_list_of(member_of([:x, :v, :_w]), max_length: 2), &call/1)
      ])

    tree(leaf, fn child ->
      one_of([
        map(tuple({member_of([:+, :-, :*, :==, :!=, :<, :>, :<=, :>=]), child, child}), fn
          {op, a, b} -> {op, [], [a, b]}
        end),
        map(tuple({member_of([:!, :not, :is_nil]), child}), fn {op, a} -> {op, [], [a]} end),
        map(tuple({member_of([:&&, :||, :and, :or]), child, child}), fn {op, a, b} ->
          {op, [], [a, b]}
        end),
        map(tuple({child, child, child}), fn {c, t, e} -> {:if, [], [c, [do: t, else: e]]} end),
        map(tuple({child, child}), fn {c, t} -> {:if, [], [c, [do: t]]} end),
        map(tuple({child, child, child}), fn {c, t, e} ->
          {:unless, [], [c, [do: t, else: e]]}
        end),
        map(tuple({child, child, child}), fn {c, t, e} ->
          {:cond, [], [[do: [{:->, [], [[c], t]}, {:->, [], [[true], e]}]]]}
        end),
        map(tuple({child, pattern(), child, pattern(), child}), fn {s, p1, b1, p2, b2} ->
          {:case, [], [s, [do: [{:->, [], [[p1], b1]}, {:->, [], [[p2], b2]}]]]}
        end),
        # The common shape: a literal, then a name the body reads, which
        # may shadow a variable outside the `case`.
        map(
          tuple({child, member_of([:a, "a", [], nil]), child, member_of([:v, :x, :_w]), child}),
          fn {s, l, b1, n, b2} ->
            {:case, [], [s, [do: [{:->, [], [[l], b1]}, {:->, [], [[var(n)], {call([n]), b2}]}]]]}
          end
        ),
        map(tuple({pattern(), child, child}), fn {p, s, b} ->
          {:with, [], [{:<-, [], [p, s]}, [do: b]]}
        end),
        map(tuple({child, child}), fn {a, b} -> {a, b} end)
      ])
    end)
  end

  # A literal, `_`, a name (some underscored, some shadowing an outer
  # variable), or a pair of a literal and a name.
  defp pattern do
    one_of([
      member_of([0, 1, :a, true, false, nil, "a", []]),
      constant({:_, [], nil}),
      map(member_of([:v, :x, :_w]), &var/1),
      map(tuple({member_of([0, :a, true]), member_of([:v, :_w])}), fn {l, n} -> {l, var(n)} end)
    ])
  end

  defp value, do: one_of([integer(-1..2), member_of([true, false, nil, :a, "a"])])

  defp var(name), do: {name, [], nil}

  defp call(names) do
    binding = {:%{}, [], Enum.map(names, &{&1, var(&1)})}
    {{:., [], [@world, :call]}, [], [0, binding]}
  end
end
