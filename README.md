# burnish

[![CI](https://github.com/QuinnWilton/burnish/actions/workflows/ci.yml/badge.svg)](https://github.com/QuinnWilton/burnish/actions/workflows/ci.yml)
[![Hex.pm](https://img.shields.io/hexpm/v/burnish.svg)](https://hex.pm/packages/burnish)
[![Docs](https://img.shields.io/badge/docs-hexdocs-blue.svg)](https://hexdocs.pm/burnish)

burnish is a `mix format` plugin that simplifies Elixir as it formats it. Every rewrite it makes is backed by a proof in Lean.

Here's some code from Ash:

```elixir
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
```

Each `case` passes on what it doesn't match, which is what `with` does, so after `mix format`:

```elixir
with {:ok, config} <- Keyword.fetch(types, type),
     {:ok, casted_value} <- cast_fn.(config[:type], value, config[:constraints]) do
  {:ok, %Ash.Union{value: casted_value, type: type}}
end
```

Some rewrites are only right because of a fact about the code. `if(q === r, do: true, else: member?(q, rest))` can become `q === r || member?(q, rest)` because `===` always returns a boolean. When burnish can't establish the fact a rewrite needs, it leaves the code alone.

## Installation

```elixir
def deps do
  [
    {:burnish, "~> 0.1", only: [:dev, :test], runtime: false}
  ]
end
```

Then add it to `.formatter.exs`:

```elixir
[
  plugins: [Burnish.Formatter],
  inputs: ["{mix,.formatter}.exs", "{config,lib,test}/**/*.{ex,exs}"]
]
```

`mix format` skips files that haven't changed since its last run, so run `mix format --force` once to reach every file.

burnish needs Elixir 1.18 or later. It can't share a project with another plugin that formats `.ex` files, such as Styler.

## What it rewrites

These all come from running burnish on real projects.

Two nested `if`s become one, and the `nil` branch goes:

```diff
- if name in Normal.vars(left) or name in Normal.vars(right) do
-   if holds_as_improved?(op, left, right, directions),
-     do: nil,
-     else: {path, name, {:compared, op}}
- end
+ if (name in Normal.vars(left) or name in Normal.vars(right)) &&
+      !holds_as_improved?(op, left, right, directions) do
+   {path, name, {:compared, op}}
+ end
```

An `unless` becomes an `if`, and the negation folds into the comparison:

```diff
- unless :ets.info(table, :size) == 0 do
+ if :ets.info(table, :size) != 0 do
```

A `case` that only tests for one atom becomes an `if`:

```diff
- case mode do
-   :new -> nil
-   _replace_or_reload -> prior_state(db, query_key)
- end
+ if mode != :new do
+   prior_state(db, query_key)
+ end
```

A `with` or `case` that gives back what it matched is just the call:

```diff
- with {:ok, object, meta} <- Pipeline.common_pipeline(object, meta) do
-   {:ok, object, meta}
- end
+ Pipeline.common_pipeline(object, meta)
```

A `case` on `Map.fetch/2` with a fallback becomes `Map.get/3`:

```diff
- case Map.fetch(carrier, key) do
-   {:ok, value} -> value
-   :error -> :undefined
- end
+ Map.get(carrier, key, :undefined)
```

A reduce that builds a list backwards and reverses it becomes `Enum.map/2`, or a `for` when it skips elements:

```diff
- Enum.reduce(out_of_office.enabled_days, [], fn x, acc ->
-   if x.enabled, do: [x.id | acc], else: acc
- end)
- |> Enum.reverse()
+ for x <- out_of_office.enabled_days, x.enabled do
+   x.id
+ end
```

Counting with `Map.update/4` becomes `Enum.frequencies/1`, and the `Enum.map/2` before it folds in:

```diff
  results
- |> Enum.map(fn {_k, v} ->
+ |> Enum.frequencies_by(fn {_k, v} ->
    if is_binary(v["input"]), do: String.downcase(v["input"]), else: ""
  end)
- |> Enum.reduce(%{}, fn x, acc -> Map.update(acc, x, 1, &(&1 + 1)) end)
```

A map built from `Enum.map/2` becomes one call to `Map.new/2`:

```diff
  source_names
- |> Enum.map(fn name -> {name, source} end)
- |> Map.new()
+ |> Map.new(fn name -> {name, source} end)
```

With `relation: :raises`, lists appended per key become `Enum.group_by/3`:

```diff
  |> Enum.zip(partitions)
- |> Enum.reduce(%{}, fn {member, partition}, assignments ->
-   Map.update(assignments, member, [partition], &(&1 ++ [partition]))
- end)
+ |> Enum.group_by(fn {member, _} -> member end, fn {_, partition} -> partition end)
```

Also with `:raises`, an index added by `Enum.with_index/1` and then taken apart goes into `Enum.with_index/2`, and `Enum.map/2` followed by `Enum.join/2` becomes `Enum.map_join/3`:

```diff
  statements
- |> Enum.with_index()
- |> Enum.map(fn {statement, index} -> lower(statement, [index], ctx) end)
+ |> Enum.with_index(fn statement, index -> lower(statement, [index], ctx) end)
```

burnish never touches patterns, guards, quoted code or the arguments of anything that might be a macro, so an `assert` keeps the expression its failure message shows. It doesn't fold constants, and it only rewrites when the result is smaller and still reads well. It won't write a `with` that matches an error, or an `if !` where the author wrote `do: nil` first.

## Options

Options go under a `:burnish` key in `.formatter.exs`:

```elixir
[
  plugins: [Burnish.Formatter],
  burnish: [relation: :raises, exclude: ["test/fixtures"]]
]
```

- `:relation` is `:same` by default, which keeps every value, exception and call. `:raises` allows rewrites that can change which exception the code raises, such as the fusions above, or build an equal map with its keys in another order, as `Enum.group_by/3` does.
- `:exclude` lists paths that burnish formats without rewriting, like test fixtures written in a particular shape on purpose.
- `:rules` picks the checker rules the search may use. `Burnish.Check` lists them.

## What it costs

burnish adds a tenth to a third of a second to `mix format` on a small project, and about half a second on argus, which has over 1,600 Elixir files.

## How it stays correct

burnish finds a simpler program with an e-graph, then a small checker replays each step of the search. The checker, its rules and the translation to and from Elixir are proved in Lean with [Lynx](https://github.com/josevalim/lynx), and the rewrites of library calls are proved from the library's own source. [How burnish works](docs/how-it-works.md) walks through it, including what isn't proved.

To check the proofs yourself, install [elan](https://github.com/leanprover/elan) and run:

```bash
BURNISH_LAWS=1 mix deps.get
BURNISH_LAWS=1 mix test --only laws
```

## Status

burnish is a research project, and 0.1 is its first release. It has been run over more than a hundred open source projects, but it's young. Reports of anything it prints that looks wrong or reads badly are very welcome.

## License

MIT
