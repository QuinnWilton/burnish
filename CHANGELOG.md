# Changelog

## Unreleased

- The `:relation` option chooses what a rewrite keeps: `:same`, the
  default, keeps every value, exception and call; `:raises` keeps every
  value and whether the code raises, but not which exception it raises
  nor what it calls before raising. Under `:raises`, `xs |>
  Enum.map(f) |> Enum.join(", ")` becomes `xs |> Enum.map_join(", ",
  f)`, for a literal string or no joiner and a function of one argument
  by its syntax: `[plugins: [Burnish.Formatter], burnish: [relation:
  :raises]]`. Laws prove the two return the same whenever either
  returns, on a list and on a map. An unknown relation raises.
- `Enum.map/2` piped into `Map.new/1` or `Enum.into(_, %{})` is written
  as the one call of `Map.new/2` it runs: `xs |> Enum.map(fn {k, v} ->
  {v, k} end) |> Map.new()` becomes `xs |> Map.new(fn {k, v} -> {v, k}
  end)`, and `Enum.into(Enum.map(ids, &{&1, nil}), %{})` becomes
  `Map.new(ids, &{&1, nil})`. The function must take one argument by
  its syntax, as `Map.new/2` raises on any other even of an empty list;
  a variable is left alone. Laws prove the equations from `Map`'s and
  `Enum`'s own code.
- A conditional whose value is thrown away (a block's expression other
  than its last) stays a conditional: `case lookup(k) do [] ->
  insert(k); _ -> false end` as a statement is no longer printed as
  `lookup(k) == [] && insert(k)`, a value nobody reads.
- `[]` is a literal of the core, and a `case` with a `[]` clause and
  then a wildcard lowers to an `if` on `== []`, as one on an atom or a
  string does: `case xs do [] -> nil; _ -> f(xs) end` becomes `if xs !=
  [] do f(xs) end`, and `case xs do [] -> true; _ -> false end`
  becomes `xs == []`.
- A `[]` a rewrite builds weighs as the `[]` it replaces, so turning
  `x == [] -> nil; true -> g(x)` around is no longer taken for a
  simplification.
- A `cond` of several conditions ending in `true` lowers to a chain of
  `if`s and is printed back as a `cond` of as many clauses: `!c -> x;
  true -> y` at its end becomes `c -> y; true -> x`. A law proves a
  three-clause `cond` means the chain. Clauses with one body are not
  merged.
- The formatter no longer makes an `if` block an operand (`a || if b do
  ... end`), nor turns an `if` around when that nests the `if` that was
  its `else` under it: either reads no simpler than what it replaces.
- A call whose arguments bind a variable only within a scope of their
  own, such as a function's body, is rewritten as any other call.
- Code that binds a variable in an `if`'s or `unless`'s clause, the body
  of a `cond`'s or `case`'s clause, or the right operand of `&&`, `||`,
  `and` or `or`, no longer keeps the formatter from rewriting
  around it: Elixir keeps the binding to that scope, so the clause is
  one call. `if c do nil else y = g(x); h(y) end` becomes `if !c do
  ... end`.
- The formatter rewrites code in a `defimpl` body and in the operands of
  `<>`.
- The formatter rewrites code a rewrite keeps within it in the same run,
  where a second run did before: `Enum.map_join(xs, "", fn ys ->
  Enum.join(ys, "") end)` drops both defaults at once.
- A law proves fusing two maps sound when the second body is total,
  for any first body, beside the one for a total first body.
- A law shows why rewrites keep the exception an expression raises, not
  only whether it raises: two expressions that both raise differ under
  a `catch` of one of their exceptions.
- A string literal is a value in the core, no longer an opaque call, and
  a `case` with a string's clause and then a wildcard lowers to an `if`
  on `==`, as one on an atom does: `case s do "a" -> true; _ -> false
  end` is `s == "a"`.
- A law proves what a closure in the core would mean, before the
  engine has one: `{:map, xs, {:fn, x, body}}`, evaluated as the body's
  outcome for each element of a proper list in turn, is what
  `Enum.map_reduce/3` gives with a closure computing that outcome, for
  any body at all (`test/laws/closures_test.exs`).
- A law proves fusing two such maps into one pass sound when the first
  body is `total?/1`, whatever the second does: its runs, moved among
  the second body's, make no calls, never raise, and give the same value
  in every state.
- `String.starts_with?/2`, `String.ends_with?/2` and
  `String.contains?/2` with a literal string as their pattern are known
  to return a boolean, so `if String.starts_with?(s, "a"), do: x, else:
  false` is `String.starts_with?(s, "a") && x`. Lynx proves each from
  the standard library's code, for any binary pattern; a pattern held
  in a variable may be compiled, which they hand to `:binary.match/2`.
- `Positions.locals/1` leaves out a function named after a special
  form: a module may define `import/1`, but a call `import(x)` is still
  the special form, whose arguments are not evaluated code.
- Code a rewrite leaves alone prints as `mix format` prints it. A file
  with a rewrite was printed through `Code.quoted_to_algebra/2`, whose
  normalizer brackets a keyword argument before a do-block when a
  comment sits among the arguments (`for x <- xs, # ..., [uniq: true]
  do`), so formatting the file again changed it back. Only the code a
  rewrite built is normalized now.
- Seven more standard functions have their literal default left out:
  `Access.key/2`, `Application.get_env/3`, `Module.get_attribute/3` and
  `System.get_env/2` (`nil`), `Exception.format_banner/3` and
  `File.open/2` (`[]`) and `List.keysort/3` (`:asc`).
- A call to a module whose name the file aliases to another module
  keeps the default it passes: with `alias My.Exception`,
  `Exception.format(k, e, [])` was written as `Exception.format(k, e)`,
  a call to `My.Exception.format/2`. `Positions.aliased/1` now also
  takes the modules `Burnish.Defaults` names.
- The arguments of a local call to a function the file's one module
  defines with `def` or `defp` are rewritten, as such a call is no
  macro: an imported macro of the same name and arity would not
  compile (`Positions.locals/1`).
- A `case` with a clause for an atom and then a wildcard (`_` or
  `_name`) lowers to an `if` on `==` with the atom, proved to mean it
  whatever the subject, and is printed back as the `case` unless a rule
  simplifies it: `case Version.compare(a, b) do :lt -> true; _ -> false
  end` becomes `Version.compare(a, b) == :lt`. On a boolean subject, a
  `true` or `false` clause and then a wildcard lowers to the `if` itself
  and stays a `case`, as one with a `true` and a `false` clause does.
- Saturation stops adding a round's rule instances once the e-graph
  outgrows its budget, rather than at the next round: code with many
  `if`s whose branches are all the same value made millions of
  instances in one round, and took seconds to format.
- A file whose rewritten code Elixir's printer raises on is no longer a
  crash: the printer is tried again with an `if`'s keys as the parser
  writes them, which it prints where a do-block cannot go (a map's
  value, a one-line `do:`), and failing that the file is formatted as
  Elixir alone formats it.
- A strict operator kept from the original is printed only where its
  rewritten left operand is a boolean: `if(is_atom(a) and b, do: if(c,
  do: 1, else: 2), else: 2)` becomes `if((is_atom(a) and b) && c, ...)`
  rather than an `and` over `is_atom(a) && b`, which lowers to a call.
- More defaults passed explicitly are left out: `Enum.sort_by(xs, f,
  :asc)` → `Enum.sort_by(xs, f)`, and so for `Enum.chunk_every/4` and
  `Stream.chunk_every/4` with `[]`, `Exception.format/3` and
  `Exception.normalize/3` with `[]`, `OptionParser.parse/2` and
  `OptionParser.next/2` with `[]`, `Integer.parse/2` with `10`, and
  `Float.round/2`, `Float.floor/2` and `Float.ceil/2` with `0`. A unit
  (`DateTime.diff(a, b, :second)`) or a timeout (`GenServer.call(s, m,
  5000)`) is left as written: it tells the reader what the default
  would hide.
- A part of the code that a rewrite moves into a form it builds is
  printed as it was written, wherever it sat: `if a != [] or b != [],
  do: x, else: false` becomes `(a != [] or b != []) && x`, keeping its
  `or`, its literals' spelling and its calls as they were.
- `and`, `or` and `not`, on a left operand known to be a boolean, are
  simplified as `&&`, `||` and `!` are, and printed with the operator
  they were written with: `not (a == b)` → `a != b`, `is_atom(a) and
  true` → `is_atom(a)`, `not not is_nil(b)` → `is_nil(b)`. On any other
  operand they raise where the simplified form would not, and are left
  alone. Each is proved to mean what `&&`, `||` and `!` do there.
- `Integer.is_even/1`, `Integer.is_odd/1`, `Map.equal?/2` and
  `List.keymember?/3` are known to return a boolean or raise, each
  proved from its own code, so the rules about booleans apply to them:
  `Integer.is_even(n) == true` → `Integer.is_even(n)`, and a `case` on
  one is simplified as an `if`.
- A `case` with a `true` and a `false` clause, on a subject known to be
  a boolean (a comparison, `!`, or a call such as `is_atom/1` or
  `Map.has_key?/2`), is simplified as the `if` it is, and printed as a
  `case` still: `case !(a > b) do true -> x; false -> y end` swaps its
  bodies, and `case Map.has_key?(m, k) do true -> true; false -> false
  end` becomes `Map.has_key?(m, k)`. On any other subject the two differ,
  as the `case` raises `CaseClauseError`, and it is left alone.
- A call that passes a standard function's default argument explicitly
  is written without it: `Map.get(m, k, nil)` → `Map.get(m, k)`, and so
  for `Map.pop/3`, `Keyword.get/3`, `Keyword.pop/3`, `List.first/2`,
  `Process.get/2`, `Enum.at/3`, `Enum.find/3`, `Enum.join/2`,
  `Enum.map_join/3` and `Enum.with_index/2`, after a pipe too. Each
  shorter function is proved, from the standard library's own code, to
  be the longer one applied to the default, so the two calls do the same
  whatever their arguments do.
- `<`, `>`, `<=` and `>=` are modelled as operators, as `==` and `!=`
  are, rather than as calls known to return a boolean. A negated
  comparison becomes its complement: `!(a > b)` → `a <= b`, and
  `if a > b, do: nil, else: x` → `if a <= b, do: x`. Erlang's term order
  is total, so this holds for any two terms, and each rule is proved.

- An `if` with a `nil` branch is no longer turned around when its
  negated condition needs parentheses: `if a or b, do: nil, else: x`
  and `if x in xs, do: nil, else: x` stay as written, as
  `if !(a or b), do: x` reads no better. A condition whose negation
  folds (`if x == :a, do: nil, else: y` → `if x != :a, do: y`) or
  needs no parentheses (`if !valid?(x)`) is still turned around.

- Calls known to return a boolean (Kernel's type checks,
  `Map.has_key?/2`, `Keyword.has_key?/2`,
  `Keyword.keyword?/1`) count as booleans, each proved from the
  function's own code, so `Map.has_key?(m, k) == true`,
  `!!is_atom(x)` and `if x < y, do: true, else: e` simplify.

- The formatter no longer rewrites the arguments of a call that may be a
  macro because its name is a Kernel function's at another arity
  (`put_in(data[:a], v)` is the macro `put_in/2`), or because the file
  aliases a standard module's name (`alias My.Map`, a nested
  `defmodule Map`) to another module. A file that calls an Elixir
  module written as an atom is left alone.

- The formatter rewrites only at the positions `Burnish.Positions`
  gives, and laws prove each one evaluated as code, by a stated table
  of which parts of each form Elixir evaluates, and that replacing the
  code at one leaves everything apart from it as it was. A pipe's right
  call is no longer tried as an expression of its own, as the pipe adds
  an argument to it.

- The formatter prints a rewrite only through `Burnish.Rewrite`, which
  replays the engine's steps itself, never taking the engine's term on
  trust, and validates that what it prints lowers to exactly the
  checked term. Laws prove that any AST it accepts evaluates as the
  original does, and that it prints nothing else.

- Dropped laws the checker's per-rule theorems supersede (the rules over
  plain Elixir, `x + 0` and `x * 0` over the core) and the shape laws for
  `!` and the binary operators, whose specs restated `lower/1`'s table.

- `lower/1` refuses a variable with a context, one a macro built, which
  Elixir treats as another variable than the one written with its name.
- Laws prove the leaves of lowering: a literal lowers to itself and a
  variable to its name, and code that lowers holds no match anywhere.

- The world a call runs in now answers it by its code and the calls
  made before it, not with the next result of a fixed list, so the
  proofs hold for a world that reacts to what the program does.

- An `if` or `unless` with its `else` before its `do`, which Elixir
  rejects, is left alone: there is no meaning to keep.

- Laws prove that each Elixir form lowered to something other than
  itself (`unless`, an `if` or `unless` without `else`, a `cond` of one
  condition, `&&`, `||`) means the core term it lowers to, and that
  `lower/1` gives every form the core term those laws name.

- A `cond` of one condition and a final `true ->` is printed as the
  `if` it is (credo's `CondStatements`), and the rules apply to it as
  to an `if`. Any other `cond` is left as it is.

- An `if` nested in the `do` of an `if` with the same `else` merges
  into one over `a && b`; one nested in the `else` with the same `do`,
  over `a || b`. `a && (b && c)` regroups to `a && b && c`, and `||`
  likewise, where that saves the parentheses. Simplification counts an
  `if`'s `do` key, so a merged `if` weighs less than two.

- `if c, do: true, else: x` becomes `c || x`, and `if c, do: x, else:
  false` becomes `c && x`, when `c` is a boolean. `if c, do: false,
  else: x` becomes `!c && x`, and `if c, do: x, else: true` becomes
  `!c || x`, when `c` is a variable or a call, not an operator, and `x`
  needs no parentheses and is not a literal other than a boolean. No
  rewrite makes a block of statements an operand.

- `if c do nil else x end` becomes `if !c do x end` (or `if a != b do
  x end` when `c` is `a == b`): the rule for `if !c` applied backwards,
  as the code leaves out an `else` of `nil`. Simplification now weighs
  a term as the code it prints: an `if`'s `else` key counts, and an
  `else` of `nil` does not.

- `!=` is modelled: `!(a == b)` becomes `a != b` and `!(a != b)` becomes
  `a == b`, always, and `x != true` becomes `!x` and `x != false`
  becomes `x` for a boolean `x`. On by default. `x != x → false` is
  proved but off, as it hides a probable mistake.

- `if a, do: a, else: b` becomes `a || b`, and `if a, do: b, else: a`
  becomes `a && b`, where `a` makes no calls and cannot raise, as the
  `if` evaluates it twice. On by default.

- `unless c do a else b end`, deprecated since Elixir 1.20, becomes
  `if c do b else a end`, and `unless !c` becomes `if c`, by the proved
  rule for `if !c`. An `unless` without an `else` stays as written.

- Rules apply around calls: code the core does not model becomes an
  opaque call, which may raise and whose result is unknown, so
  `if !valid?(x) do a else b end` now swaps its branches. Every rewrite
  is proved to make the same calls in the same order; `a && a` and
  `a || a` apply only when `a` makes no calls. Code that binds a
  variable is left alone.

- Rules for booleans, by a proved `Burnish.Core.boolean?/1`: `!!x`,
  `x == true`, `x == false`, `if x, do: true, else: false`, `x && true`
  and `x || false`, for `x` known to be a boolean. On by default.

- More proved rules: `x * 1`, `x - 0`, `x - x`, `x == x`, `if !c`
  with an `else` (branches swapped), `if c, do: false, else: true`,
  `a && a`, `a || a`, and an `if`, `&&` or `||` decided by a literal.
  The formatter applies the first two kinds and `if !c` by default; the
  `:burnish` option in `.formatter.exs` picks others
  (`burnish: [rules: [...]]`).
- The formatter leaves an expression alone when a comment lies within
  it, and keeps a rewrite only when the code it prints is smaller.

- `Burnish.Formatter`, a `mix format` plugin that simplifies expressions
  before formatting them, through an e-graph whose every rewrite is
  replayed by a checker proved in Lean. It simplifies only arguments
  known to be evaluated, never patterns, guards, quoted code or macro
  arguments, and prints a file with nothing to simplify exactly as
  Elixir's formatter does.
- The formatter parses back what it prints and keeps a file's original
  code if the result is not the code it meant: Elixir prints
  `(!if c do a else b end) + 1` as `!if c do a else b end + 1`, which
  means `!((if ...) + 1)`.
