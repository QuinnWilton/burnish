# burnish

[![CI](https://github.com/QuinnWilton/burnish/actions/workflows/ci.yml/badge.svg)](https://github.com/QuinnWilton/burnish/actions/workflows/ci.yml)
[![Hex.pm](https://img.shields.io/hexpm/v/burnish.svg)](https://hex.pm/packages/burnish)
[![Docs](https://img.shields.io/badge/docs-hexdocs-blue.svg)](https://hexdocs.pm/burnish)

burnish is a `mix format` plugin that simplifies Elixir while it formats it. Every rewrite it prints has been checked by code proved correct in Lean. A small checker replays each step of the search that found the rewrite, and the few rewrites of standard library calls are proved from the library's own source.

Two functions from a test model, before and after `mix format`:

```elixir
defp distinct?([q | rest]), do: if(member?(q, rest), do: false, else: distinct?(rest))
defp member?(q, [r | rest]), do: if(q === r, do: true, else: member?(q, rest))
```

```elixir
defp distinct?([q | rest]), do: !member?(q, rest) && distinct?(rest)
defp member?(q, [r | rest]), do: q === r || member?(q, rest)
```

The two rewrites look alike and rest on different facts. The first is right for any `member?/2` at all, because `!` turns whatever it returns into a boolean. The second is right only because `===` always returns a boolean. If it could return `5`, the `if` would give `true` and the `||` would give `5`. burnish keeps track of facts like these, and when a rewrite needs one it can't establish, the rewrite doesn't happen.

## Installation

Add burnish to your dependencies:

```elixir
def deps do
  [
    {:burnish, "~> 0.1", only: [:dev, :test], runtime: false}
  ]
end
```

Then name it as a plugin in `.formatter.exs`:

```elixir
[
  plugins: [Burnish.Formatter],
  inputs: ["{mix,.formatter}.exs", "{config,lib,test}/**/*.{ex,exs}"]
]
```

From then on `mix format` simplifies as it formats, and `mix format --check-formatted` fails on code burnish would rewrite. A file with nothing to simplify comes out exactly as Elixir's own formatter prints it.

`mix format` skips files that haven't changed since its last run, so run `mix format --force` once after adding or upgrading burnish to reach every file.

burnish needs Elixir 1.18 or later. It formats `.ex` and `.exs` files, so it works alongside plugins for sigils and other file types, like Phoenix's HEEx formatter. It can't share a project with another plugin that formats `.ex` files, such as Styler, because `mix format` hands each file to the first plugin that claims its extension.

## What it rewrites

Each of these came out of running burnish on a real project:

```elixir
# roux: an unless becomes an if, and the negation folds into the comparison.
unless :ets.info(table, :size) == 0 do
if :ets.info(table, :size) != 0 do

# presubmit: an if whose branch is nil loses the branch.
old_path: if(status == :added, do: nil, else: old_path),
old_path: if(status != :added, do: old_path),

# roux: a case that only tests for one atom becomes an if.
case mode do
  :new -> nil
  _replace_or_reload -> prior_state(db, query_key)
end
if mode != :new do
  prior_state(db, query_key)
end

# pentiment: a map built from Enum.map/2 becomes one Map.new/2.
source_names |> Enum.map(fn name -> {name, source} end) |> Map.new()
source_names |> Map.new(fn name -> {name, source} end)

# argus: an index paired by Enum.with_index/1 and taken apart again.
|> Enum.with_index()
|> Enum.map(fn {statement, index} -> lower(statement, [index], ctx) end)
|> Enum.with_index(fn statement, index -> lower(statement, [index], ctx) end)

# heddle: a default argument written out by hand.
Enum.map_join(e.labels, "", fn {_codec, text} -> "\n  - #{text}" end)
Enum.map_join(e.labels, fn {_codec, text} -> "\n  - #{text}" end)
```

A good deal is left alone on purpose. burnish never touches patterns, guards, quoted code or the arguments of anything that might be a macro, so `assert x == 4 + 45` keeps the expression its failure message quotes. Constants aren't folded either, since `60 + 60 + 345` says where `465` came from. A rewrite also has to make the code smaller and still read well. `case :ets.lookup(t, k) do [] -> :ets.insert(t, row); _ -> false end` could be written as `:ets.lookup(t, k) == [] && :ets.insert(t, row)`, which is shorter and does the same thing, and burnish won't do it.

## Options

Options go under a `:burnish` key in `.formatter.exs`.

`:relation` sets how strictly a rewrite has to match the original. The default, `:same`, keeps every value, every exception and every call the code makes, in the same order. `:raises` keeps every value and whether the code raises, but lets the exception change. That is enough to fuse `Enum.map/2` into `Enum.join/2` as `Enum.map_join/3`, and to index any enumerable with `Enum.with_index/2`:

```elixir
[plugins: [Burnish.Formatter], burnish: [relation: :raises]]
```

The looser relation can change which error a program reports. If `f` raises on the second element and returns a tuple for the first, `xs |> Enum.map(f) |> Enum.join(", ")` raises `f`'s error, but `Enum.map_join(xs, ", ", f)` raises `Protocol.UndefinedError` from the tuple first. A `rescue` or an `assert_raise` can tell those apart, so the choice is yours. A `.formatter.exs` in `lib/` can choose `:raises` while the one in `test/` keeps `:same`.

`:exclude` lists paths, relative to the project root, that burnish formats without rewriting. Test fixtures are the usual reason, as an analyzer's fixture is often written in one shape on purpose.

```elixir
[plugins: [Burnish.Formatter], burnish: [exclude: ["test/fixtures"]]]
```

`:rules` picks which of the checker's rules the search may use. The default leaves out two kinds. Rules that decide on a literal, such as `if true` or `false && x`, are out because a literal condition is usually a switch someone left in on purpose. Rules that remove a likely mistake, such as `x - x` or `x == x`, are out because a formatter shouldn't hide what a linter would flag. `Burnish.Check` lists every rule.

## What it costs

On a small project burnish adds a tenth to a third of a second to a `mix format` run. On argus, which has over 1,600 Elixir files, it adds about half a second. The slowest single file timed so far is a 265 KB changeset module in Ash, which takes half a second against fifty milliseconds for Elixir's formatter alone.

## How it stays correct

burnish searches for a simpler program with an e-graph, then throws the search away and keeps only a list of steps. A checker replays those steps one rule at a time, and the printed code has to lower back to exactly what the checker produced. The checker, the rules, the side conditions they depend on and the translation between Elixir and burnish's little core language are proved in Lean, through [Lynx](https://github.com/josevalim/lynx), against the same Elixir code that runs in your formatter. The rewrites of library calls are proved from the standard library's own source.

[How burnish works](docs/how-it-works.md) walks through all of this with examples, including the parts that aren't proved and why.

Checking the proofs yourself takes [elan](https://github.com/leanprover/elan) for Lean:

```bash
BURNISH_LAWS=1 mix deps.get
BURNISH_LAWS=1 mix test --only laws
```

## Status

burnish is a research project, and 0.1 is its first release. It has been run over more than a hundred open source projects and is used on its author's own code, but it's young. Reports of anything it prints that looks wrong, or just reads badly, are very welcome. `docs/research.md` has the questions it set out to answer and the ones still open.

## License

MIT
