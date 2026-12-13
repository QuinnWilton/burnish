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
          "MapSet.new(Enum.map(xs, &swap/1))"
        ] do
      assert kept?(source)
    end
  end

  # Fusing changes no outcome: the subjects `Enum.map/2` takes, and some
  # it raises on, through every shape `fuse/1` rewrites.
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
                "Enum.map(xs, F) |> Map.new()"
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
end
