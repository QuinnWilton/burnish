# Changelog

## Unreleased

- The formatter no longer joins a boolean and a value with `&&` or `||`
  (`:ets.lookup(t, k) == [] && :ets.insert(t, row)`,
  `verify(p) == true || {:error, :unverified}`), nor makes an operand of
  `&&` or `||` that runs over several lines: those stay an `if` or a
  `case`.
- Where two rewrites weigh the same, the one keeping the author's branch
  order wins: `unless tag == :ok do error else ... end` becomes
  `if tag != :ok do error else ... end`, not the `if` with its branches
  swapped.
- `is_nil(x)` is read as `x == nil`, so
  `if is_nil(x), do: nil, else: f(x)` becomes `if x != nil, do: f(x)`.
- The `:relation` option sets what a rewrite must keep. `:same`, the
  default, keeps every value, exception and call. `:raises` keeps every
  value and whether the code raises, but not which exception or the
  calls before the raise. Under `:raises`, `Enum.map/2` piped into
  `Enum.join/2` becomes `Enum.map_join/3`, for a literal string or no
  joiner and a function of one argument by its syntax; proved on lists
  and maps. Set it with `burnish: [relation: :raises]`. An unknown
  relation raises.
- `Enum.map/2` piped into `Map.new/1` or `Enum.into(_, %{})` becomes one
  call of `Map.new/2`: `ids |> Enum.map(&{&1, nil}) |> Map.new()`
  becomes `Map.new(ids, &{&1, nil})`. The function must take one
  argument by its syntax, as `Map.new/2` raises on any other, even on an
  empty list; a variable is left alone. Proved from `Map`'s and `Enum`'s code.
- `Enum.map/2` piped into `MapSet.new/1` or `Enum.into(_, MapSet.new())`
  becomes one call of `MapSet.new/2`, for a function of one argument by
  its syntax: `rows |> Enum.map(& &1.id) |> MapSet.new()` becomes
  `rows |> MapSet.new(& &1.id)`. Proved from `MapSet`'s and `Enum`'s code.
- `Enum.with_index/1` piped into `Enum.map/2` with `fn {x, i} -> ... end`
  becomes `Enum.with_index(xs, fn x, i -> ... end)` where `xs` is known
  to be a proper list (a list literal, `String.split/2` on a literal
  pattern, `Tuple.to_list/1`), and on any subject under
  `relation: :raises`, which now also allows a stream's calls to
  interleave with the function's. Proved on proper lists.
- A conditional whose value is thrown away (a block's expression other
  than its last) stays a conditional instead of becoming `&&` or `||`.
- A `case` lowers to an `if`, so the rules simplify it, when it has a
  `true` and a `false` clause (or one of them and then a wildcard) on a
  subject known to be a boolean, or a clause for an atom, a string or
  `[]` and then a wildcard (`_` or `_name`) on any subject. It prints
  back as a `case` unless a rule simplifies it:
  `case Version.compare(a, b) do :lt -> true; _ -> false end` becomes
  `Version.compare(a, b) == :lt`. A boolean `case` on any other subject
  can raise `CaseClauseError` and is left alone.
- A `[]` a rewrite builds weighs as much as the `[]` it replaces, so
  turning `x == [] -> nil; true -> g(x)` around no longer counts as a
  simplification.
- A `cond` ending in `true ->` lowers to a chain of `if`s, so the rules
  apply to it. A `cond` of one condition prints as an `if` (credo's
  `CondStatements`); one of more prints as a `cond` of as many clauses
  (`!c -> x; true -> y` at its end becomes `c -> y; true -> x`). Clauses
  with one body are not merged.
- The formatter no longer makes an `if` block an operand
  (`a || if b do ... end`), nor turns an `if` around when that nests the
  `if` that was its `else` under it. Neither reads simpler.
- Code the core does not model becomes an opaque call, which may raise
  and whose result is unknown, so rules apply around calls:
  `if !valid?(x) do a else b end` swaps its branches. Every rewrite
  makes the same calls in the same order; `a && a` and `a || a` apply
  only when `a` makes no calls. Code that binds a variable is left
  alone, unless Elixir keeps the binding to a scope of its own: a
  function's body, an `if`'s or `unless`'s clause, the body of a
  `cond`'s or `case`'s clause, or the right operand of `&&`, `||`,
  `and` or `or`.
- The formatter rewrites only where Elixir evaluates code
  (`Burnish.Positions`, proved against a stated table of Elixir's
  forms), now including a `defimpl` body and the operands of `<>`. It
  leaves alone the arguments of a call that may be a macro: a Kernel
  function's name at another arity (`put_in(data[:a], v)`), or a
  standard module's name the file aliases elsewhere (`alias My.Map`, a
  nested `defmodule Map`). A file that calls an Elixir module written as
  an atom is left alone. A pipe's right call is not tried as an
  expression of its own.
- The arguments of a local call to a function the file's one module
  defines with `def` or `defp` are rewritten, as an imported macro of
  the same name and arity would not compile. A function named after a
  special form, such as `import/1`, is excluded.
- The formatter rewrites code a rewrite keeps within it in the same
  run, not a second one: `Enum.map_join(xs, "", fn ys -> Enum.join(ys,
  "") end)` drops both defaults at once.
- Laws prove what a closure in the core would mean, before the engine
  has one (`Enum.map_reduce/3` with a closure computing the body), and
  that fusing two such maps into one pass is sound when either body is
  total (`test/laws/closures_test.exs`).
- A law shows why rewrites keep which exception an expression raises: a
  `catch` of one exception tells apart two expressions that both raise.
- Only the code a rewrite built is normalized, so the rest prints as
  `mix format` prints it. Before, a keyword argument beside a comment
  (`for x <- xs, # ..., [uniq: true] do`) was bracketed and a second
  format run changed it back.
- Saturation stops adding a round's rule instances once the e-graph
  outgrows its budget, not at the next round. Code with many `if`s whose
  branches were all the same value took seconds to format.
- A file whose rewritten code Elixir's printer raises on no longer
  crashes the formatter. It retries with an `if`'s keys as the parser
  writes them, and failing that formats the file as Elixir alone does.
- `and`, `or` and `not` on a left operand known to be a boolean
  simplify as `&&`, `||` and `!` do, and keep the operator they were
  written with: `not (a == b)` → `a != b`. On any other operand they
  raise where the simplified form would not, and are left alone. A kept
  strict operator is printed only where its rewritten left operand is a
  boolean.
- A part of the code that a rewrite moves into a form it builds is
  printed as written: `if a != [] or b != [], do: x, else: false`
  becomes `(a != [] or b != []) && x`.
- Calls known to return a boolean or raise count as booleans, each
  proved from its own code: Kernel's type checks, `Map.has_key?/2`,
  `Map.equal?/2`, `Keyword.has_key?/2`, `Keyword.keyword?/1`,
  `List.keymember?/3`, `Integer.is_even/1`, `Integer.is_odd/1`, and
  `String.starts_with?/2`, `String.ends_with?/2` and
  `String.contains?/2` with a literal string pattern (a pattern in a
  variable may be compiled). So `Map.has_key?(m, k) == true` becomes
  `Map.has_key?(m, k)`.
- A call that passes a standard function's default explicitly drops
  it, after a pipe too: `Map.get(m, k, nil)` → `Map.get(m, k)`. This
  covers `Map.get/3`, `Map.pop/3`, `Keyword.get/3`, `Keyword.pop/3`,
  `List.first/2`, `List.keysort/3`, `Process.get/2`, `Enum.at/3`,
  `Enum.find/3`, `Enum.join/2`, `Enum.map_join/3`,
  `Enum.with_index/2`, `Enum.sort_by/3`, `Enum.chunk_every/4`,
  `Stream.chunk_every/4`, `Exception.format/3`,
  `Exception.normalize/3`, `Exception.format_banner/3`,
  `OptionParser.parse/2`, `OptionParser.next/2`, `Integer.parse/2`,
  `Float.round/2`, `Float.floor/2`, `Float.ceil/2`, `Access.key/2`,
  `Application.get_env/3`, `Module.get_attribute/3`,
  `System.get_env/2` and `File.open/2`. A unit
  (`DateTime.diff(a, b, :second)`) or a timeout
  (`GenServer.call(s, m, 5000)`) stays, as it tells the reader what the
  default would hide. A call to a module whose name the file aliases
  elsewhere (`alias My.Exception`) keeps its default.
- `<`, `>`, `<=` and `>=` are operators in the core, so a negated
  comparison becomes its complement: `!(a > b)` → `a <= b`. Erlang's
  term order is total, so this holds for any two terms.
- `if c do nil else x end` becomes `if !c do x end` (or
  `if a != b do x end` when `c` is `a == b`), unless the negated
  condition needs parentheses (`if a or b`, `if x in xs`).
  Simplification weighs a term as the code it prints: an `if`'s `else`
  key counts and an `else` of `nil` does not.
- `lower/1` refuses a variable with a context (one a macro built), which
  Elixir treats as a different variable from the one written with its
  name.
- Laws prove `lower/1`: every form lowered to something other than
  itself (`unless`, an `if` or `unless` without `else`, a `cond` of one
  condition, `&&`, `||`) means its core term, literals and variables
  lower to themselves, and lowered code holds no match.
- The world answers a call by its code and the calls made before it,
  so the proofs hold in a world that reacts to what the program does.
- An `if` or `unless` with its `else` before its `do`, which Elixir
  rejects, is left alone.
- The formatter prints a rewrite only through `Burnish.Rewrite`, which
  replays the engine's steps itself and checks that what it prints
  lowers to exactly the checked term. Laws prove it prints only code
  that evaluates as the original does.
- Dropped laws the checker's per-rule theorems supersede, and the shape
  laws that restated `lower/1`'s table.
- An `if` nested in an `if`'s `do` with the same `else` merges into one
  over `a && b`; one nested in the `else` with the same `do`, over
  `a || b`. `a && (b && c)` regroups to `a && b && c`, and `||`
  likewise, where that saves the parentheses.
- `if c, do: true, else: x` becomes `c || x`, and
  `if c, do: x, else: false` becomes `c && x`, for a boolean `c`. The
  `!c` forms (`!c && x`, `!c || x`) apply when `c` is a variable or a
  call and `x` needs no parentheses and is no literal but a boolean. No
  rewrite makes a block of statements an operand.
- `!=` is modelled: `!(a == b)` becomes `a != b` and back, and
  `x != true` becomes `!x` and `x != false` becomes `x` for a boolean
  `x`. On by default. `x != x → false` is proved but off, as it hides a
  probable mistake.
- `if a, do: a, else: b` becomes `a || b`, and `if a, do: b, else: a`
  becomes `a && b`, where `a` makes no calls and cannot raise. On by
  default.
- `unless c do a else b end`, deprecated since Elixir 1.20, becomes
  `if c do b else a end`, and `unless !c` becomes `if c`. An `unless`
  without an `else` stays as written.
- Rules for a boolean `x` (`Burnish.Core.boolean?/1`): `!!x`,
  `x == true`, `x == false`, `if x, do: true, else: false`, `x && true`
  and `x || false`. On by default.
- More proved rules: `x * 1`, `x - 0`, `x - x`, `x == x`, `if !c` with
  an `else` (branches swapped), `if c, do: false, else: true`,
  `a && a`, `a || a`, and an `if`, `&&` or `||` decided by a literal.
  The first two kinds and `if !c` are on by default;
  `burnish: [rules: [...]]` in `.formatter.exs` picks others.
- `Burnish.Formatter`, a `mix format` plugin that simplifies expressions
  through an e-graph whose every rewrite is replayed by a checker proved
  in Lean. It rewrites only evaluated code, never patterns, guards,
  quoted code or macro arguments, and skips an expression with a comment
  inside. It keeps a rewrite only when the printed code is smaller and
  parses back to the code it meant, and prints a file with nothing to
  simplify exactly as Elixir's formatter does.
