defmodule Burnish.MatchingLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Core

  @moduletag timeout: :infinity

  # `test/laws/patterns` proves that `Core.match/3` gives `elixirMatch`
  # for every pattern, by induction, and `elixirMatch` states how Lynx
  # translates an Elixir pattern, one constructor at a time. Each law
  # here holds a real Elixir pattern, which Lynx translates as it
  # translates any law's, with variables in its holes, and states that
  # it matches as `Core.match/3` does on the core pattern for it: so
  # each clause of `elixirMatch` is checked against the translation
  # rather than read. A binding goes into the environment as
  # `Core.match/3` puts it, in the pattern's order.

  @doc false
  def var_case(v, env) do
    case v do
      x -> {:ok, Map.put(env, :x, x)}
    end
  end

  @doc false
  def wild_case(v, env) do
    case v do
      _ -> {:ok, env}
    end
  end

  # A pinned value matches what a literal pattern for it matches: only
  # itself, exactly.
  @doc false
  def pinned_case(v, l, env) do
    case v do
      ^l -> {:ok, env}
      _ -> :error
    end
  end

  @doc false
  def literal_cases(v, env) do
    {
      case v do
        :a -> {:ok, env}
        _ -> :error
      end,
      case v do
        1 -> {:ok, env}
        _ -> :error
      end,
      case v do
        "a" -> {:ok, env}
        _ -> :error
      end,
      case v do
        [] -> {:ok, env}
        _ -> :error
      end
    }
  end

  @doc false
  def literal_matches(v, env) do
    {
      Core.match({:plit, :a}, v, env),
      Core.match({:plit, 1}, v, env),
      Core.match({:plit, "a"}, v, env),
      Core.match({:plit, []}, v, env)
    }
  end

  @doc false
  def cons_case(v, env) do
    case v do
      [h | t] -> {:ok, env |> Map.put(:h, h) |> Map.put(:t, t)}
      _ -> :error
    end
  end

  @doc false
  def tuple_cases(v, env) do
    {
      case v do
        {} -> {:ok, env}
        _ -> :error
      end,
      case v do
        {x} -> {:ok, Map.put(env, :x, x)}
        _ -> :error
      end,
      case v do
        {x, y} -> {:ok, env |> Map.put(:x, x) |> Map.put(:y, y)}
        _ -> :error
      end,
      case v do
        {x, y, z} -> {:ok, env |> Map.put(:x, x) |> Map.put(:y, y) |> Map.put(:z, z)}
        _ -> :error
      end
    }
  end

  @doc false
  def tuple_matches(v, env) do
    {
      Core.match({:ptuple, elems([])}, v, env),
      Core.match({:ptuple, elems([:x])}, v, env),
      Core.match({:ptuple, elems([:x, :y])}, v, env),
      Core.match({:ptuple, elems([:x, :y, :z])}, v, env)
    }
  end

  defp elems([name | rest]), do: {:pcons, {:pvar, name}, elems(rest)}
  defp elems([]), do: {:plit, []}

  # The constructors nested, as `Lower` gives `{:ok, [h | _]}`.
  @doc false
  def nested_case(v, env) do
    case v do
      {:ok, [h | _]} -> {:ok, Map.put(env, :h, h)}
      _ -> :error
    end
  end

  @doc false
  def nested_pattern do
    {:ptuple, {:pcons, {:plit, :ok}, {:pcons, {:pcons, {:pvar, :h}, {:pwild}}, {:plit, []}}}}
  end

  laws "a core pattern matches as Elixir's does" do
    postlude ["terms", "patterns", "matching"]

    law var_matches(v, env),
      requires: is_map(env),
      ensures: var_case(v, env) === Core.match({:pvar, :x}, v, env),
      proof: ~LEAN"exact MatchingLaws.var_matches _ _ canonical_v requires"

    law wild_matches(v, env),
      requires: is_map(env),
      ensures: wild_case(v, env) === Core.match({:pwild}, v, env),
      proof: ~LEAN"exact MatchingLaws.wild_matches _ _ canonical_v requires"

    law pinned_matches(v, l, env),
      requires: is_map(env),
      ensures: pinned_case(v, l, env) === Core.match({:plit, l}, v, env),
      proof: ~LEAN"exact MatchingLaws.pinned_matches _ _ _ canonical_v canonical_l requires"

    law literals_match(v, env),
      requires: is_map(env),
      ensures: literal_cases(v, env) === literal_matches(v, env),
      proof: ~LEAN"exact MatchingLaws.literals_match _ _ canonical_v requires"

    law cons_matches(v, env),
      requires: is_map(env),
      ensures: cons_case(v, env) === Core.match({:pcons, {:pvar, :h}, {:pvar, :t}}, v, env),
      proof: ~LEAN"exact MatchingLaws.cons_matches _ _ canonical_v requires"

    law tuples_match(v, env),
      requires: is_map(env),
      ensures: tuple_cases(v, env) === tuple_matches(v, env),
      proof: ~LEAN"exact MatchingLaws.tuples_match _ _ canonical_v requires"

    law nested_matches(v, env),
      requires: is_map(env),
      ensures: nested_case(v, env) === Core.match(nested_pattern(), v, env),
      proof: ~LEAN"exact MatchingLaws.nested_matches _ _ canonical_v requires"
  end
end
