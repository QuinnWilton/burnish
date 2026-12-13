defmodule Burnish.FusionTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  import Burnish.Test.Runs, only: [runs: 1]

  alias Burnish.Fusion

  # Parsed as the formatter parses, its literals wrapped.
  defp quoted(source),
    do: Code.string_to_quoted!(source, literal_encoder: &{:ok, {:__block__, &2, [&1]}})

  defp fuse(source), do: source |> quoted() |> Fusion.fuse() |> Macro.to_string()

  defp kept?(source), do: Fusion.fuse(quoted(source)) == quoted(source)

  test "writes a map built from Enum.map/2 as one call of Map.new/2" do
    assert fuse("Map.new(Enum.map(xs, fn x -> {x, 1} end))") == "Map.new(xs, fn x -> {x, 1} end)"
    assert fuse("Enum.into(Enum.map(xs, &swap/1), %{})") == "Map.new(xs, &swap/1)"
    assert fuse("Enum.map(xs, &Pair.swap/1) |> Map.new()") == "Map.new(xs, &Pair.swap/1)"
    assert fuse("Enum.map(xs, &:pair.swap/1) |> Enum.into(%{})") == "Map.new(xs, &:pair.swap/1)"
    assert fuse("Enum.map(xs, &{&1.id, &1}) |> Map.new()") == "Map.new(xs, &{&1.id, &1})"

    assert fuse("Enum.into(Enum.map(xs, &{elem(&1, 0), [&1]}), %{})") ==
             "Map.new(xs, &{elem(&1, 0), [&1]})"
  end

  test "keeps the pipe a pipeline starts with" do
    assert fuse("xs |> Enum.map(fn {k, v} -> {v, k} end) |> Map.new()") ==
             "xs |> Map.new(fn {k, v} -> {v, k} end)"

    assert fuse("xs |> Enum.map(&swap/1) |> Enum.into(%{})") == "xs |> Map.new(&swap/1)"
    assert fuse("Map.new(xs |> Enum.map(&swap/1))") == "xs |> Map.new(&swap/1)"
  end

  test "takes a function whose every clause takes one argument, guarded or not" do
    assert fuse("""
           xs
           |> Enum.map(fn
             {k, v} when is_atom(k) -> {k, v}
             other -> {other, true}
           end)
           |> Map.new()
           """) ==
             String.trim("""
             xs
             |> Map.new(fn
               {k, v} when is_atom(k) -> {k, v}
               other -> {other, true}
             end)
             """)
  end

  # `Map.new/2` raises on a function of any other arity even of an empty
  # list, where `Enum.map/2` calls nothing; a variable or a call may hold
  # any function, and `&((&1 + &2) / 1)` takes two arguments.
  test "keeps a function that is not of one argument by its syntax" do
    for source <- [
          "xs |> Enum.map(f) |> Map.new()",
          "xs |> Enum.map(make_f()) |> Map.new()",
          "xs |> Enum.map(fn a, b -> {a, b} end) |> Map.new()",
          "xs |> Enum.map(fn a, b when a > b -> {a, b} end) |> Map.new()",
          "xs |> Enum.map(fn -> :x end) |> Map.new()",
          "xs |> Enum.map(&swap/2) |> Map.new()",
          "xs |> Enum.map(&((&1 + &2) / 1)) |> Map.new()",
          "xs |> Enum.map(&{&1, &2}) |> Map.new()",
          "xs |> Enum.map(&{&2, &1}) |> Map.new()",
          "xs |> Enum.map(&{&1, Enum.map(&1, fn y -> &2 end)}) |> Map.new()"
        ] do
      assert kept?(source)
    end
  end

  test "writes a set built from Enum.map/2 as one call of MapSet.new/2" do
    assert fuse("MapSet.new(Enum.map(xs, & &1.id))") == "MapSet.new(xs, & &1.id)"
    assert fuse("Enum.into(Enum.map(xs, &key/1), MapSet.new())") == "MapSet.new(xs, &key/1)"

    assert fuse("xs |> Enum.map(fn {k, _v} -> k end) |> MapSet.new()") ==
             "xs |> MapSet.new(fn {k, _v} -> k end)"

    assert fuse("xs |> Enum.map(&key/1) |> Enum.into(MapSet.new())") ==
             "xs |> MapSet.new(&key/1)"
  end

  test "keeps other collectables and other pipelines" do
    for source <- [
          "Enum.into(Enum.map(xs, &swap/1), %{a: 1})",
          "Enum.into(Enum.map(xs, &swap/1), [])",
          "Enum.into(Enum.map(xs, &swap/1), acc)",
          "Map.new(Enum.filter(xs, &ok?/1))",
          "Map.new(Stream.map(xs, &swap/1))",
          "Map.new(xs)",
          "Map.new(Enum.map(xs, &swap/1), &swap/1)",
          "Enum.map(xs, &swap/1)",
          "xs |> Enum.map(&swap/1) |> Map.new(&swap/1)",
          "Enum.into(Enum.map(xs, &key/1), MapSet.new([1]))",
          "Enum.into(Enum.map(xs, &key/1), %MapSet{})",
          "MapSet.new(Enum.map(xs, &key/1), &key/1)",
          "xs |> Enum.map(f) |> MapSet.new()"
        ] do
      assert kept?(source)
    end
  end

  # On the subjects `Enum.map/2` takes and some it raises on, through
  # every shape `fuse/1` rewrites.
  property "fused code evaluates as the original does" do
    check all(
            subject <-
              one_of([
                list_of(tuple({integer(), integer()}), max_length: 6),
                map_of(integer(), integer(), max_length: 6),
                list_of(integer(), max_length: 4),
                one_of([constant(:atom), constant(1..3), constant(MapSet.new([{1, 2}]))])
              ]),
            mapper <-
              member_of([
                "fn {k, v} -> {v, k} end",
                "fn {k, v} when k > 0 -> {k, v}; other -> {other, nil} end",
                "fn x -> {x, x} end",
                "fn x -> raise inspect(x) end",
                "&Tuple.to_list/1",
                "&{&1, [&1]}"
              ]),
            shape <-
              member_of([
                "Map.new(Enum.map(xs, F))",
                "Enum.into(Enum.map(xs, F), %{})",
                "xs |> Enum.map(F) |> Map.new()",
                "xs |> Enum.map(F) |> Enum.into(%{})",
                "Enum.map(xs, F) |> Map.new()",
                "MapSet.new(Enum.map(xs, F))",
                "Enum.into(Enum.map(xs, F), MapSet.new())",
                "xs |> Enum.map(F) |> MapSet.new()",
                "xs |> Enum.map(F) |> Enum.into(MapSet.new())"
              ]),
            max_runs: runs(300)
          ) do
      original = Code.string_to_quoted!(String.replace(shape, "F", mapper))
      fused = Fusion.fuse(original)

      assert fused != original
      assert outcome(fused, subject) == outcome(original, subject)
    end
  end

  defp outcome(code, subject) do
    {value, _binding} = Code.eval_quoted(code, xs: subject)
    {:ok, value}
  rescue
    error -> {:raised, error}
  end

  defp join(source, relation \\ :raises),
    do: source |> quoted() |> Fusion.fuse(relation) |> Macro.to_string()

  test "under :raises, writes a string joined from Enum.map/2 as one call of Enum.map_join/3" do
    assert join("xs |> Enum.map(&to_string/1) |> Enum.join(\", \")") ==
             "xs |> Enum.map_join(\", \", &to_string/1)"

    assert join("xs |> Enum.map(&inspect/1) |> Enum.join()") == "xs |> Enum.map_join(&inspect/1)"
    assert join("Enum.join(Enum.map(xs, &{&1}), \"\")") == "Enum.map_join(xs, \"\", &{&1})"
    assert join("Enum.map(xs, &f/1) |> Enum.join(\"-\")") == "Enum.map_join(xs, \"-\", &f/1)"

    assert join("Enum.join(Enum.map(xs, fn {k, v} -> k end))") ==
             "Enum.map_join(xs, fn {k, v} -> k end)"
  end

  test "under :raises, still writes a map built from Enum.map/2 with Map.new/2" do
    assert join("xs |> Enum.map(&swap/1) |> Map.new()") == "xs |> Map.new(&swap/1)"
  end

  test "under :same, keeps a string joined from Enum.map/2" do
    source = "xs |> Enum.map(&to_string/1) |> Enum.join(\", \")"
    assert join(source, :same) == source
  end

  # The pipeline evaluates its joiner after calling `f`, and
  # `Enum.map_join/3` before, so a joiner that runs code is kept.
  test "keeps a joiner that is not a literal string, and a function not of one argument" do
    for source <- [
          "xs |> Enum.map(&to_string/1) |> Enum.join(sep)",
          "xs |> Enum.map(&to_string/1) |> Enum.join(\"\#{sep}\")",
          "xs |> Enum.map(&to_string/1) |> Enum.join(:sep)",
          "xs |> Enum.map(f) |> Enum.join(\",\")",
          "xs |> Enum.map(&{&1, &2}) |> Enum.join()",
          "xs |> Stream.map(&to_string/1) |> Enum.join()",
          "Enum.join(xs, \",\")"
        ] do
      assert Fusion.fuse(quoted(source), :raises) == quoted(source)
    end
  end

  # Why the rewrite needs `:raises`: the pipeline calls `f` on 2, which
  # raises, before it finds it cannot turn `{1}` into a string.
  test "Enum.map_join/3 raises a different exception than the pipeline" do
    f = fn
      1 -> {1}
      2 -> raise "two"
    end

    # credo:disable-for-next-line Credo.Check.Refactor.MapJoin
    assert_raise RuntimeError, "two", fn -> [1, 2] |> Enum.map(f) |> Enum.join() end
    assert_raise Protocol.UndefinedError, fn -> Enum.map_join([1, 2], f) end
  end

  property "joined code returns what the original returns, and raises where it raises" do
    check all(
            subject <-
              one_of([
                list_of(one_of([integer(), atom(:alphanumeric), string(:alphanumeric)]),
                  max_length: 5
                ),
                list_of(one_of([integer(), tuple({integer()})]), max_length: 4),
                map_of(integer(), integer(), max_length: 4),
                # A range reaches code the laws do not cover, so it is
                # checked here: any bounds and step, empty or not.
                map(tuple({integer(-3..3), integer(-3..3), member_of([1, 2, -1, -2])}), fn {a, b,
                                                                                            s} ->
                  a..b//s
                end),
                one_of([constant(:atom), constant(MapSet.new([1, 2]))])
              ]),
            mapper <-
              member_of([
                "&to_string/1",
                "fn x -> x end",
                "&inspect/1",
                "fn {k, v} -> k + v end",
                "fn x when is_integer(x) and x > 0 -> raise inspect(x); x -> x end",
                "&{&1}"
              ]),
            joiner <- member_of(["", ", ", nil]),
            shape <-
              member_of([
                "Enum.join(Enum.map(xs, F)J)",
                "xs |> Enum.map(F) |> Enum.join(J)",
                "Enum.map(xs, F) |> Enum.join(J)"
              ]),
            max_runs: runs(300)
          ) do
      j =
        cond do
          joiner == nil -> ""
          String.starts_with?(shape, "Enum.join") -> ", " <> inspect(joiner)
          true -> inspect(joiner)
        end

      original =
        Code.string_to_quoted!(shape |> String.replace("F", mapper) |> String.replace("J", j))

      joined = Fusion.fuse(original, :raises)

      assert joined != original

      case {outcome(original, subject), outcome(joined, subject)} do
        {{:ok, value}, other} -> assert other == {:ok, value}
        {{:raised, _}, other} -> assert match?({:raised, _}, other)
      end
    end
  end

  test "writes a list indexed then mapped as one call of Enum.with_index/2" do
    assert fuse("Enum.map(Enum.with_index([a, b]), fn {x, i} -> {i, x} end)") ==
             "Enum.with_index([a, b], fn x, i -> {i, x} end)"

    assert fuse(
             "s |> String.split(\"\\n\") |> Enum.with_index() |> Enum.map(fn {l, n} -> {n, l} end)"
           ) ==
             "s |> String.split(\"\\n\") |> Enum.with_index(fn l, n -> {n, l} end)"

    assert fuse("Enum.with_index(Tuple.to_list(t)) |> Enum.map(fn {x, _} -> x end)") ==
             "Enum.with_index(Tuple.to_list(t), fn x, _ -> x end)"
  end

  # The subject must be a proper list by its syntax, and the function
  # one clause taking a pair of distinct variables.
  test "keeps an indexed map it cannot show calls in the same order" do
    for source <- [
          "xs |> Enum.with_index() |> Enum.map(fn {x, i} -> {i, x} end)",
          "Enum.map(Enum.with_index([a | b]), fn {x, i} -> {i, x} end)",
          "String.split(s, \"\") |> Enum.with_index() |> Enum.map(fn {x, i} -> {i, x} end)",
          "String.split(s, p) |> Enum.with_index() |> Enum.map(fn {x, i} -> {i, x} end)",
          "Enum.map(Enum.with_index([a]), fn {x, x} -> x end)",
          "Enum.map(Enum.with_index([a]), fn {x, i} when i > 0 -> x end)",
          "Enum.map(Enum.with_index([a]), fn {x, i} -> x; _ -> nil end)",
          "Enum.map(Enum.with_index([a]), fn {x, {i}} -> x end)",
          "Enum.map(Enum.with_index([a]), &elem(&1, 0))",
          "Enum.map(Enum.with_index([a], 1), fn {x, i} -> {i, x} end)"
        ] do
      assert kept?(source)
    end
  end

  test "under :raises, writes any subject indexed then mapped with Enum.with_index/2" do
    assert join("xs |> Enum.with_index() |> Enum.map(fn {x, i} -> {i, x} end)") ==
             "xs |> Enum.with_index(fn x, i -> {i, x} end)"

    assert join("Enum.map(Enum.with_index(xs), fn {x, i} -> {i, x} end)") ==
             "Enum.with_index(xs, fn x, i -> {i, x} end)"
  end

  # Each call of the function sends its arguments, so the outcome holds
  # the calls in order.
  property "indexed code calls the function as the original does on a proper list" do
    check all(
            subject <-
              one_of([
                map(
                  list_of(integer(), max_length: 5),
                  &{"[" <> Enum.map_join(&1, ", ", fn x -> "#{x}" end) <> "]", nil}
                ),
                map(list_of(integer(), max_length: 5), &{"Tuple.to_list(xs)", List.to_tuple(&1)}),
                map(
                  list_of(member_of(["a", "b", ""]), max_length: 5),
                  &{"String.split(xs, \",\")", Enum.join(&1, ",")}
                ),
                constant({"Tuple.to_list(xs)", :not_a_tuple})
              ]),
            mapper <-
              member_of([
                "fn {x, i} -> send(self(), {x, i}); {i, x} end",
                "fn {x, _} -> send(self(), x); if x == 3, do: raise(\"three\"), else: x end",
                "fn {_, _} -> send(self(), :called) end"
              ]),
            shape <-
              member_of([
                "Enum.map(Enum.with_index(XS), F)",
                "XS |> Enum.with_index() |> Enum.map(F)",
                "Enum.with_index(XS) |> Enum.map(F)"
              ]),
            max_runs: runs(300)
          ) do
      {xs, value} = subject

      original =
        Code.string_to_quoted!(shape |> String.replace("XS", xs) |> String.replace("F", mapper))

      fused = Fusion.fuse(original)

      assert fused != original
      assert calls(fused, value) == calls(original, value)
    end
  end

  property "under :raises, indexed code returns what the original returns, and raises where it raises" do
    check all(
            subject <-
              one_of([
                list_of(integer(), max_length: 5),
                map_of(integer(), integer(), max_length: 4),
                map(tuple({integer(-3..3), integer(-3..3), member_of([1, -1, 2])}), fn {a, b, s} ->
                  a..b//s
                end),
                map(list_of(integer(), max_length: 4), &Stream.map(&1, fn x -> x * 2 end)),
                constant([1, 2 | 3]),
                constant(:atom)
              ]),
            mapper <-
              member_of([
                "fn {x, i} -> {i, x} end",
                "fn {x, _} -> if x == 3, do: raise(\"three\"), else: x end"
              ]),
            max_runs: runs(300)
          ) do
      original = Code.string_to_quoted!("xs |> Enum.with_index() |> Enum.map(#{mapper})")
      fused = Fusion.fuse(original, :raises)

      assert fused != original

      case {outcome(original, subject), outcome(fused, subject)} do
        {{:ok, value}, other} -> assert other == {:ok, value}
        {{:raised, _}, other} -> assert match?({:raised, _}, other)
      end
    end
  end

  defp calls(code, subject) do
    result = outcome(code, subject)
    {result, received([])}
  end

  defp received(messages) do
    receive do
      message -> received([message | messages])
    after
      0 -> Enum.reverse(messages)
    end
  end

  property "is idempotent" do
    check all(
            inner <- member_of([:map, :filter, :into]),
            outer <- member_of([{:Map, :new}, {:Enum, :into}]),
            f <- member_of([quote(do: &swap/1), quote(do: f), quote(do: fn x -> x end)]),
            piped <- boolean(),
            max_runs: runs(100)
          ) do
      {module, name} = outer
      mapped = quote(do: Enum.unquote(inner)(xs, unquote(f)))
      extra = if name == :into, do: [{:%{}, [], []}], else: []
      callee = {:., [], [{:__aliases__, [], [module]}, name]}

      code =
        if piped,
          do: {:|>, [], [mapped, {callee, [], extra}]},
          else: {callee, [], [mapped | extra]}

      fused = Fusion.fuse(code)

      assert Fusion.fuse(fused) == fused
    end
  end

  defp same(source), do: source |> quoted() |> Fusion.fuse(:same) |> Macro.to_string()
  defp same_kept?(source), do: Fusion.fuse(quoted(source), :same) == quoted(source)

  test "writes a case on Map.fetch/2 with a literal fallback as Map.get/3" do
    # Phoenix's `Phoenix.Presence`.
    assert same("""
           case Map.fetch(topics, topic) do
             {:ok, presences} -> presences
             :error -> %{}
           end
           """) == "Map.get(topics, topic, %{})"

    assert same("case Map.fetch(m, k) do :error -> 0; {:ok, v} -> v end") == "Map.get(m, k, 0)"

    assert same("case Map.fetch(m, k) do {:ok, v} -> v; :error -> nil end") ==
             "Map.get(m, k, nil)"
  end

  test "keeps a case on Map.fetch/2 that Map.get/3 would change" do
    for source <- [
          # `Map.get/3` evaluates its default whether the key is there or not.
          "case Map.fetch(m, k) do {:ok, v} -> v; :error -> g() end",
          "case Map.fetch(m, k) do {:ok, v} -> v; :error -> [x] end",
          "case Map.fetch(m, k) do {:ok, v} -> w; :error -> 0 end",
          "case Map.fetch(m, k) do {:ok, v} -> {:ok, v}; :error -> 0 end",
          "case Map.fetch(m, k) do {:ok, _} -> 1; :error -> 0 end",
          "case Map.fetch(m, k) do {:ok, v} when v > 0 -> v; :error -> 0 end",
          "case Map.fetch(m, k) do {:ok, v} -> v; _ -> 0 end",
          "case Keyword.fetch(m, k) do {:ok, v} -> v; :error -> 0 end"
        ] do
      assert same_kept?(source), source
    end
  end

  property "Map.get/3 returns what the case on Map.fetch/2 returns, and raises as it raises" do
    check all(
            m <-
              one_of([
                # Built from pairs, as `map_of/3` gives up on drawing distinct
                # keys from so few.
                map(
                  list_of(tuple({member_of([:a, :b, 1, 1.0]), integer()}), max_length: 3),
                  &Map.new/1
                ),
                integer()
              ]),
            k <- member_of([:a, :b, 1, 1.0]),
            default <- member_of(["0", "nil", "%{}", ":error", "\"x\""]),
            max_runs: runs(300)
          ) do
      original =
        Code.string_to_quoted!("case Map.fetch(m, k) do {:ok, v} -> v; :error -> #{default} end")

      got = Fusion.fuse(original, :same)
      assert got != original

      assert result(original, m, k) == result(got, m, k)
    end
  end

  defp result(code, m, k) do
    {value, _binding} = Code.eval_quoted(code, m: m, k: k)
    {:ok, value}
  rescue
    error -> {:raised, error}
  end

  test "writes a list consed up by Enum.reduce/3 and reversed as Enum.map/2" do
    # Lightning's `RunLive.Index`.
    assert same("""
           entries
           |> Enum.reduce([], fn entry, acc ->
             if entry.id == workorder.id do
               [workorder | acc]
             else
               [entry | acc]
             end
           end)
           |> Enum.reverse()
           """) ==
             """
             entries
             |> Enum.map(fn entry ->
               if entry.id == workorder.id,
                 do: workorder,
                 else: entry
             end)\
             """

    assert same("Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [f(x) | acc] end))") ==
             "Enum.map(xs, fn x -> f(x) end)"

    assert same("Enum.reduce(xs, [], fn x, acc -> [x.id | acc] end) |> Enum.reverse()") ==
             "Enum.map(xs, fn x -> x.id end)"
  end

  test "writes one that skips elements as a for with a filter" do
    # Glific's `Partners.set_out_of_office_values/1`.
    assert same("""
           Enum.reduce(days, [], fn x, acc -> if x.enabled, do: [x.id | acc], else: acc end)
           |> Enum.reverse()
           """) == "for x <- days, x.enabled do\n  x.id\nend"

    # ex_doc's `Formatter.copy_assets/2`.
    assert same("""
           paths
           |> Enum.reduce([], fn path, acc ->
             if File.dir?(path) do
               acc
             else
               [Path.relative_to(path, output) | acc]
             end
           end)
           |> Enum.reverse()
           """) == "for path <- paths, !File.dir?(path) do\n  Path.relative_to(path, output)\nend"
  end

  test "keeps a reduce whose step reads the accumulator or does more than cons" do
    for source <- [
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [x + length(acc) | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> if acc == [], do: [x | acc], else: acc end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [x | [x | acc]] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> if x, do: [x | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [binding() | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [var!(acc) | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn {k, v}, acc -> [v | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, x -> [x | x] end))",
          "Enum.reverse(Enum.reduce(xs, [0], fn x, acc -> [x | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [x | other] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc when x > 0 -> [x | acc] end))",
          "Enum.reverse(Enum.reduce(xs, [], fn x, acc -> [x | acc]; x, acc -> acc end))"
        ] do
      assert same_kept?(source), source
    end
  end

  property "the map or for returns, raises and calls as the reduce does" do
    check all(
            subject <-
              member_of([
                "[1, 2, 3]",
                "[]",
                "1..4",
                "%{a: 1, b: 2}",
                "MapSet.new([1, 2])",
                "Stream.map([1, 2, 3], fn x -> send(self(), {:s, x}); x end)",
                ":atom"
              ]),
            step <-
              member_of([
                "[(send(self(), {:f, x}); x) | acc]",
                "if rem(x, 2) == 0, do: [(send(self(), {:f, x}); x) | acc], else: [-x | acc]",
                "if (send(self(), {:c, x}); x > 1), do: [x * 2 | acc], else: acc",
                "if (send(self(), {:c, x}); x > 1), do: acc, else: [x * 2 | acc]",
                "if x > 1, do: (if x > 2, do: [:big | acc], else: [:mid | acc]), else: [x | acc]"
              ]),
            shape <-
              member_of([
                "Enum.reverse(Enum.reduce(XS, [], fn x, acc -> STEP end))",
                "Enum.reduce(XS, [], fn x, acc -> STEP end) |> Enum.reverse()",
                "XS |> Enum.reduce([], fn x, acc -> STEP end) |> Enum.reverse()"
              ]),
            max_runs: runs(300)
          ) do
      original =
        shape
        |> String.replace("XS", subject)
        |> String.replace("STEP", step)
        |> Code.string_to_quoted!()

      rewritten = Fusion.fuse(original, :same)
      assert rewritten != original

      assert run(original) == run(rewritten)
    end
  end

  test "writes a count with Map.update/4 as Enum.frequencies_by/2" do
    # Credo's `LineEndings.Collector`.
    assert same("""
           lines
           |> Enum.reduce(%{}, fn line, stats ->
             Map.update(stats, line_ending(line), 1, &(&1 + 1))
           end)
           """) == "lines |> Enum.frequencies_by(fn line -> line_ending(line) end)"

    assert same("Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, 1, fn n -> n + 1 end) end)") ==
             "Enum.frequencies(xs)"
  end

  test "writes a count of what Enum.map/2 returns as a count by the function" do
    # Glific's `Clients.Stir.compute_art_results/1`, after the count.
    assert same("""
           results
           |> Enum.map(fn {_k, v} -> String.downcase(v) end)
           |> Enum.reduce(%{}, fn x, acc -> Map.update(acc, x, 1, &(&1 + 1)) end)
           """) == "results |> Enum.frequencies_by(fn {_k, v} -> String.downcase(v) end)"

    assert same("Enum.frequencies(Enum.map(xs, &key/1))") == "Enum.frequencies_by(xs, &key/1)"
  end

  test "keeps a count that starts elsewhere, adds otherwise or reads the accumulator" do
    for source <- [
          "Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, 0, &(&1 + 1)) end)",
          "Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, 1, &(&1 + 2)) end)",
          "Enum.reduce(xs, %{a: 1}, fn x, acc -> Map.update(acc, x, 1, &(&1 + 1)) end)",
          "Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, map_size(acc), 1, &(&1 + 1)) end)",
          "Enum.reduce(xs, %{}, fn x, acc -> Map.update(other, x, 1, &(&1 + 1)) end)",
          "Enum.reduce(xs, %{}, fn {k, _}, acc -> Map.update(acc, k, 1, &(&1 + 1)) end)",
          "Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, 1, fn n -> m + 1 end) end)",
          "Enum.frequencies(Enum.map(xs, fn x, y -> x end))"
        ] do
      assert same_kept?(source), source
    end
  end

  property "the frequencies return, raise and call as the counting reduce does" do
    check all(
            subject <-
              member_of([
                "[1, 2, 2, 3]",
                "[]",
                "1..5",
                "%{a: 1, b: 2}",
                "MapSet.new([1, 2])",
                "Stream.map([1, 2, 1], fn x -> send(self(), {:s, x}); x end)",
                ":atom"
              ]),
            key <- member_of(["x", "rem(x, 2)", "(send(self(), {:k, x}); x)"]),
            shape <-
              member_of([
                "Enum.reduce(XS, %{}, fn x, acc -> Map.update(acc, KEY, 1, &(&1 + 1)) end)",
                "XS |> Enum.reduce(%{}, fn x, acc -> Map.update(acc, KEY, 1, fn n -> n + 1 end) end)",
                "XS |> Enum.map(fn x -> send(self(), {:f, x}); x end) |> Enum.reduce(%{}, fn x, acc -> Map.update(acc, KEY, 1, &(&1 + 1)) end)",
                "Enum.frequencies(Enum.map(XS, fn x -> send(self(), {:f, x}); KEY end))"
              ]),
            max_runs: runs(300)
          ) do
      original =
        shape
        |> String.replace("XS", subject)
        |> String.replace("KEY", key)
        |> Code.string_to_quoted!()

      rewritten = Fusion.fuse(original, :same)
      assert rewritten != original

      assert run(original) == run(rewritten)
    end
  end

  test "under :raises, writes values appended by key with Map.update/4 as Enum.group_by/3" do
    # kafka_ex's `PartitionAssignment.round_robin/2`.
    assert join("""
           members
           |> Enum.zip(partitions)
           |> Enum.reduce(%{}, fn {member, partition}, assignments ->
             Map.update(assignments, member, [partition], &(&1 ++ [partition]))
           end)
           """) ==
             """
             members
             |> Enum.zip(partitions)
             |> Enum.group_by(fn {member, _} -> member end, fn {_, partition} -> partition end)\
             """

    assert join(
             "Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, [x], fn l -> l ++ [x] end) end)"
           ) ==
             "Enum.group_by(xs, fn x -> x end)"

    assert join(
             "Enum.reduce(xs, %{}, fn [k, _ | v], acc -> Map.update(acc, k, [v], &(&1 ++ [v])) end)"
           ) == "Enum.group_by(xs, fn [k, _ | _] -> k end, fn [_, _ | v] -> v end)"
  end

  test "keeps values appended by key under :same, or other than by variables the pattern binds once" do
    grouped =
      "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [v], &(&1 ++ [v])) end)"

    assert same_kept?(grouped)

    for source <- [
          "Enum.reduce(xs, %{}, fn {a, a}, acc -> Map.update(acc, a, [a], &(&1 ++ [a])) end)",
          "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [v], &[v | &1]) end)",
          "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [v], &(&1 ++ [k])) end)",
          "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, f(k), [v], &(&1 ++ [v])) end)",
          "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [f(v)], &(&1 ++ [f(v)])) end)",
          "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [v], &(&1 ++ [v, v])) end)",
          "Enum.reduce(xs, %{}, fn {k, acc}, acc -> Map.update(acc, k, [k], &(&1 ++ [k])) end)",
          "Enum.reduce(xs, %{}, fn %{k: k}, acc -> Map.update(acc, k, [k], &(&1 ++ [k])) end)",
          "Enum.reduce(xs, %{}, fn {^k, v}, acc -> Map.update(acc, v, [v], &(&1 ++ [v])) end)",
          "Enum.reduce(xs, %{a: 1}, fn {k, v}, acc -> Map.update(acc, k, [v], &(&1 ++ [v])) end)",
          "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(m, k, [v], &(&1 ++ [v])) end)"
        ] do
      assert Fusion.fuse(quoted(source), :raises) == quoted(source), source
    end
  end

  property "under :raises, grouped code returns what the original returns, and raises where it raises" do
    check all(
            subject <-
              one_of([
                list_of(tuple({integer(0..2), integer()}), max_length: 6),
                list_of(one_of([tuple({integer(0..2), integer()}), integer()]), max_length: 4),
                map_of(integer(), integer(), max_length: 4),
                map(list_of(tuple({integer(0..2), integer()}), max_length: 4), fn xs ->
                  Stream.map(xs, fn x ->
                    send(self(), {:s, x})
                    x
                  end)
                end),
                constant(1..3),
                constant([{1, 2} | 3]),
                constant(:atom)
              ]),
            shape <-
              member_of([
                "Enum.reduce(xs, %{}, fn {k, v}, acc -> Map.update(acc, k, [v], &(&1 ++ [v])) end)",
                "xs |> Enum.reduce(%{}, fn {k, v}, acc -> Map.update(acc, v, [k], fn l -> l ++ [k] end) end)",
                "Enum.reduce(xs, %{}, fn x, acc -> Map.update(acc, x, [x], &(&1 ++ [x])) end)"
              ]),
            max_runs: runs(300)
          ) do
      original = Code.string_to_quoted!(shape)
      grouped = Fusion.fuse(original, :raises)

      assert grouped != original

      case {calls(original, subject), calls(grouped, subject)} do
        {{{:ok, value}, sent}, other} -> assert other == {{:ok, value}, sent}
        {{{:raised, _}, _}, other} -> assert match?({{:raised, _}, _}, other)
      end
    end
  end

  # What the code returns or raises, and the messages it sent, in order.
  defp run(code) do
    result =
      try do
        {value, _binding} = Code.eval_quoted(code)
        {:ok, value}
      rescue
        error -> {:raised, error}
      end

    {result, sent([])}
  end

  defp sent(acc) do
    receive do
      message -> sent([message | acc])
    after
      0 -> Enum.reverse(acc)
    end
  end
end
