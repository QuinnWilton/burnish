# Changelog

## Unreleased

- burnish now rewrites `case` and `with`. Nested `case`s that each pass on what they don't match become one `with`, so Ash's union casting reads as two clauses instead of two levels of nesting. A `with` or `case` that gives back exactly what it matched becomes the call it matched on: `with {:ok, o, m} <- f(o, m) do {:ok, o, m} end` is `f(o, m)`. The patterns it models are variables, `_`, literals, tuples and lists; a pin, a map, a guard, a match inside a pattern or a variable named twice leaves the code alone.
- A `case` stays a `case` where a `with` would only test values (`nil <- find(x)`), or where it raises on a value no clause matches, which a `with` would give back instead.
- A `case` on `Map.fetch/2` that gives back the value found, or a literal where the key is missing, becomes `Map.get/3`, as in Phoenix's presence tracking. A default that calls anything stays a `case`, as `Map.get/3` would evaluate it even when the key is there.
- A list `Enum.reduce/3` conses up from `[]` and `Enum.reverse/1` turns around becomes `Enum.map/2` where every step conses, as in Lightning's run history, and a `for` with a filter where a step skips the element instead, as in Glific's out-of-office settings. The step may branch with `if`, but must not read the accumulator any other way.
- A list `Enum.reduce/3` that counts into `%{}` with `Map.update(acc, key, 1, &(&1 + 1))` becomes `Enum.frequencies_by/2`, or `Enum.frequencies/1` where the key is the element, as in Credo's line endings check, and a count of what `Enum.map/2` returns becomes a count by the function, as in Glific's survey results. The formatter's rewrites now run until none applies, so one can open the way to the next.
- Under `:raises`, a list built per key with `Map.update(acc, key, [value], &(&1 ++ [value]))` in a `Enum.reduce/3` from `%{}` becomes `Enum.group_by/3`, as in kafka_ex's round robin assignment, where the key and value are variables the element's pattern binds. An element the pattern doesn't match raises a different exception, after the whole enumeration.
- The formatter turns down three rewrites it used to take, each found reading what burnish did to real code. It writes a `with` only for clauses that match `{:ok, ...}`, so a `case` that matches an error (`{:error, reason} -> throw(...)`) or a shape (`{line, _column} -> line`) and passes the rest on stays a `case`. It no longer leaves out an `else: nil` by negating the condition with `!`: `if valid?(x), do: nil, else: reject(x)` stays, while `if x == :a, do: nil, else: y` still becomes `if x != :a, do: y`. And it leaves a reduce alone that would become a `for` over a pipe, which would print the pipe inside the generator.
- A `for` that burnish builds keeps its filter on the generator's line.
- A `cond` of several conditions keeps its clauses wherever it is in the code a rewrite takes, not only where it is the whole of it: one inside a `with` or a `case` clause is no longer merged into an `if` on `||`.
- A pipe into a call that may be a macro is left as written, its left side included: `!(a == b) |> assert()` and `xs |> Enum.map(f) |> Map.new() |> dbg()` were rewritten inside the macro's argument. The positions law states the corrected table.
- An expression that calls a macro the file defines, `destructure/2`, `binding/0` or `var!/1`, or reads `__ENV__`, is left alone: such code can read or bind variables the core can't see, and a rewrite could move it out of their scope.
- `__MODULE__`, `__DIR__`, `__ENV__`, `__CALLER__` and `__STACKTRACE__` in a pattern are no longer taken for variables by the loop and `Map.fetch/2` rewrites.
- Local calls are trusted as functions only in a file that holds its one module and nothing else, as a script's code may import a macro of the same name.
- `:exclude` paths also count from the nearest `.formatter.exs`, so an umbrella app's exclusions hold when `mix format` runs at the umbrella's root.
- The docs name what the syntax checks decide without a proof, and the one place `:raises` can change a value: indexing a stream whose elements depend on the mapped function's effects.
- A tuple pattern written `{a | b}`, which Elixir refuses to compile, is no longer lowered as a list pattern: the `case` around it is left alone.
- A `case` clause matching an underscored name (`_other -> handle(_other)`) is no longer read as a wildcard. Elixir binds the name, so a body that read it through a call was rewritten to read a variable of the same name outside the `case`, or one that didn't exist. Only `_` is a wildcard now.
- The formatter refuses a `:rules` option naming a rule burnish doesn't have, and an option it doesn't know, with an `ArgumentError` saying which: `rules: [:not_nott]` used to do nothing, and `rules: :not_not` to raise a `Protocol.UndefinedError` partway through formatting.

## 0.1.0

The first release.

- `Burnish.Formatter` is a `mix format` plugin that simplifies Elixir as it formats it. It searches for a smaller program with an e-graph, has a checker replay every step of the search, and prints the result only if it lowers back to exactly what the checker produced. A file with nothing to simplify comes out exactly as Elixir's formatter prints it.
- It simplifies conditionals and boolean logic. `unless c do a else b end` becomes an `if`, a negated comparison becomes its complement (`!(a > b)` to `a <= b`), an `if` with a `nil` branch drops it, and a `cond` of one condition becomes an `if`. An `if` that returns a boolean literal on one side becomes `&&` or `||` when that's sound, and nested `if`s that share an `else` merge. A `case` on one atom, string or `[]` with a fallback is simplified as an `if` on `==`.
- It knows which standard library calls return a boolean, each proved from its own code: Kernel's type checks, `Map.has_key?/2`, `Keyword.has_key?/2`, and `String.starts_with?/2` with a literal pattern, among others. `is_nil(x)` is read as `x == nil`.
- It drops a default argument written out by hand, like `Map.get(m, k, nil)` or `Enum.join(xs, "")`, for the functions in `Burnish.Defaults`. Each one is proved from the standard library's code.
- It fuses `Enum.map/2` into `Map.new/1` and `MapSet.new/1`, and into `Enum.into/2` with an empty map or set, for a function that takes one argument by its syntax. It fuses `Enum.with_index/1` piped into `Enum.map/2` for a subject known to be a list.
- The `:relation` option chooses how strict a rewrite has to be. `:same`, the default, keeps every value, exception and call. `:raises` keeps every value and whether the code raises, which also allows `Enum.map_join/3` and `Enum.with_index/2` on any enumerable.
- The `:exclude` option lists paths burnish formats without rewriting, such as test fixtures.
- The `:rules` option picks which proved rules the search may use. Rules that decide on a literal or remove a likely mistake are off by default.
- burnish only rewrites code Elixir is known to evaluate, never patterns, guards, quoted code or the arguments of a possible macro. It leaves an expression alone if it holds a comment, and leaves a file alone if it overrides `Kernel`'s imports.
- The checker, its rules and their side conditions, the lowering between Elixir and the core language, the library rewrites and the formatter's trusted path are proved in Lean with Lynx. `BURNISH_LAWS=1 mix test --only laws` checks the proofs.
- Requires Elixir 1.18 or later.
