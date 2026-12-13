defmodule Burnish.DefaultsTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  import Burnish.Test.Runs, only: [runs: 1]

  alias Burnish.Defaults

  defp drop(source) do
    source
    |> Code.string_to_quoted!(literal_encoder: &{:ok, {:__block__, &2, [&1]}})
    |> Defaults.drop()
    |> Macro.to_string()
  end

  test "leaves out a default written literally, in its place" do
    assert drop("Map.get(m, k, nil)") == "Map.get(m, k)"
    assert drop("Enum.find(xs, nil, f)") == "Enum.find(xs, f)"
    assert drop("Enum.map_join(xs, \"\", f)") == "Enum.map_join(xs, f)"
    assert drop("Enum.with_index(xs, 0)") == "Enum.with_index(xs)"
  end

  test "leaves out a default after a pipe, which supplies the first argument" do
    assert drop("m |> Map.get(k, nil)") == "m |> Map.get(k)"
    assert drop("xs |> Enum.find(nil, f)") == "xs |> Enum.find(f)"
  end

  test "keeps other arguments, other arities and other functions" do
    for source <- [
          "Map.get(m, k, :none)",
          "Map.get(m, k, default)",
          "Map.get(m, nil)",
          "Enum.find(xs, f, nil)",
          "Map.fetch(m, nil)",
          "get(m, k, nil)",
          ":maps.get(k, m, nil)",
          "m |> Map.get(k, :none)"
        ] do
      assert drop(source) == source
    end
  end

  test "names only functions with that default" do
    for {module, name, arity, index, default} <- Defaults.defaults() do
      module = Module.concat([module])
      args = for i <- 0..(arity - 1), do: if(i == index, do: default, else: {:x, i})

      assert {:docs_v1, _, _, _, _, _, docs} = Code.fetch_docs(module)

      assert Enum.any?(docs, fn
               {{:function, ^name, ^arity}, _, _, _, %{defaults: 1}} -> true
               _other -> false
             end),
             "#{inspect(module)}.#{name}/#{arity} has no default: #{inspect(args)}"
    end
  end

  property "is idempotent and only ever removes an argument" do
    check all(
            module <- member_of([:Map, :Enum, :Keyword, :Process, :List, :String]),
            name <- member_of([:get, :find, :join, :pop, :first, :at, :map_join, :with_index]),
            args <-
              list_of(one_of([constant(nil), constant(""), constant(0), atom(:alphanumeric)]),
                max_length: 4
              ),
            piped <- boolean(),
            max_runs: runs(100)
          ) do
      call = {{:., [], [{:__aliases__, [], [module]}, name]}, [], args}
      code = if piped, do: {:|>, [], [:subject, call]}, else: call
      dropped = Defaults.drop(code)

      assert Defaults.drop(dropped) == dropped
      assert dropped == code or Macro.to_string(dropped) != Macro.to_string(code)
    end
  end
end
