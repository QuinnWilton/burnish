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

After `mix format` it gets rewritten like this:

```elixir
with {:ok, config} <- Keyword.fetch(types, type),
     {:ok, casted_value} <- cast_fn.(config[:type], value, config[:constraints]) do
  {:ok, %Ash.Union{value: casted_value, type: type}}
end
```

When burnish can't prove a rewrite is safe, it leaves the code alone.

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

Run `mix format --force` once so it reaches every file.

burnish needs Elixir 1.18 or later. It can't share a project with another plugin that formats `.ex` files, such as Styler.

## What it rewrites

These all come from real projects.

Nested `if`s:

```elixir
if name in Normal.vars(left) or name in Normal.vars(right) do
  if holds_as_improved?(op, left, right, directions),
    do: nil,
    else: {path, name, {:compared, op}}
end

# becomes

if (name in Normal.vars(left) or name in Normal.vars(right)) &&
     !holds_as_improved?(op, left, right, directions) do
  {path, name, {:compared, op}}
end
```

`unless`:

```elixir
unless :ets.info(table, :size) == 0 do
  raise ArgumentError, "bulk restore requires an empty memo table"
end

# becomes

if :ets.info(table, :size) != 0 do
  raise ArgumentError, "bulk restore requires an empty memo table"
end
```

A `case` on one atom:

```elixir
case mode do
  :new -> nil
  _replace_or_reload -> prior_state(db, query_key)
end

# becomes

if mode != :new do
  prior_state(db, query_key)
end
```

A `with` that gives back what it matched:

```elixir
with {:ok, object, meta} <- Pipeline.common_pipeline(object, meta) do
  {:ok, object, meta}
end

# becomes

Pipeline.common_pipeline(object, meta)
```

`Map.fetch/2` with a fallback:

```elixir
case Map.fetch(carrier, key) do
  {:ok, value} -> value
  :error -> :undefined
end

# becomes

Map.get(carrier, key, :undefined)
```

A reduce that builds a list and reverses it:

```elixir
Enum.reduce(out_of_office.enabled_days, [], fn x, acc ->
  if x.enabled, do: [x.id | acc], else: acc
end)
|> Enum.reverse()

# becomes

for x <- out_of_office.enabled_days, x.enabled do
  x.id
end
```

Counting with `Map.update/4`:

```elixir
results
|> Enum.map(fn {_k, v} ->
  if is_binary(v["input"]), do: String.downcase(v["input"]), else: ""
end)
|> Enum.reduce(%{}, fn x, acc -> Map.update(acc, x, 1, &(&1 + 1)) end)

# becomes

results
|> Enum.frequencies_by(fn {_k, v} ->
  if is_binary(v["input"]), do: String.downcase(v["input"]), else: ""
end)
```

`Enum.map/2` into `Map.new/1`:

```elixir
source_names
|> Enum.map(fn name -> {name, source} end)
|> Map.new()

# becomes

source_names
|> Map.new(fn name -> {name, source} end)
```

Grouping with `Map.update/4`, under `relation: :raises`:

```elixir
members
|> Stream.cycle()
|> Enum.zip(partitions)
|> Enum.reduce(%{}, fn {member, partition}, assignments ->
  Map.update(assignments, member, [partition], &(&1 ++ [partition]))
end)

# becomes

members
|> Stream.cycle()
|> Enum.zip(partitions)
|> Enum.group_by(fn {member, _} -> member end, fn {_, partition} -> partition end)
```

`Enum.with_index/1` into `Enum.map/2`, also under `:raises`:

```elixir
statements
|> Enum.with_index()
|> Enum.map(fn {statement, index} -> lower(statement, [index], ctx) end)

# becomes

statements
|> Enum.with_index(fn statement, index -> lower(statement, [index], ctx) end)
```

burnish never touches patterns, guards, quoted code or the arguments of anything that might be a macro. It only rewrites when the result is smaller and still reads well.

## Options

Options go under a `:burnish` key in `.formatter.exs`:

```elixir
[
  plugins: [Burnish.Formatter],
  burnish: [relation: :raises, exclude: ["test/fixtures"]]
]
```

- `:relation` is `:same` by default, which keeps every value, exception and call. `:raises` also allows rewrites that can change which exception is raised, or the order of a map's keys. On a stream whose elements depend on what the mapped function does, an indexed map can see other elements.
- `:exclude` lists paths that burnish formats without rewriting.
- `:rules` picks the checker rules the search may use. `Burnish.Check` lists them.

## What it costs

burnish adds a tenth to a third of a second to `mix format` on a small project, and about half a second on a large one.

## How it stays correct

burnish finds a simpler program with an e-graph, then a small checker replays each step. The checker, its rules and the translation to and from Elixir are proved in Lean with [Lynx](https://github.com/josevalim/lynx). [How burnish works](docs/how-it-works.md) walks through it, including what isn't proved.

To check the proofs yourself, install [elan](https://github.com/leanprover/elan) and run:

```bash
BURNISH_LAWS=1 mix deps.get
BURNISH_LAWS=1 mix test --only laws
```

## Status

burnish is a research project, and 0.1 is its first release. Reports of anything it prints that looks wrong or reads badly are very welcome.

## License

MIT
