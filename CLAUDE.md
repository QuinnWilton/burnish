# burnish

A mix format plugin that simplifies Elixir by equality saturation over its
own small e-graph engine, where every rewrite rule carries a Lean proof of
equivalence (through [Lynx](https://github.com/josevalim/lynx)) and the
engine is proved correct as far as Lynx allows. Research stage.

## Architecture

- `Burnish.Core` — the expressions burnish rewrites and `eval/3`, their
  meaning; every rule is proved against `eval/3`. A call is an opaque
  leaf: the world answers it by its code and the calls made before it,
  and it is logged, so equivalence keeps every call and its order, in
  any world that reacts to what the program does. A call
  `returns_boolean?/1` names (Kernel's type checks by name and arity, a
  few standard predicates, and `String.starts_with?/2`, `ends_with?/2`
  and `contains?/2` with a literal string as their pattern) is answered
  with a boolean or a raise, so
  `boolean?/1` holds of it. `<`, `>`, `<=` and `>=` are operators, not
  calls: the term order is total, so they never raise, and each is its
  complement negated. One clause per form, with
  literal patterns: Lynx translates those to match arms, and Lean's
  functional induction gives the proofs one case per clause.
- `Burnish.UnionFind` — the e-graph's classes. `find/2` follows only a
  smaller non-negative parent, so the id is its termination measure.
- `Burnish.EGraph` — the untrusted search: one id per node, a proof
  forest recording why each union happened, `witnesses/1` (per class, a
  member whose own syntax shows each side condition) and `explain/3`
  (the steps between two members, forwards and backwards).
- `Burnish.Simplify` — saturates with the checker's rules, instantiated
  with witnesses, extracts the smallest term and has `Burnish.Check`
  replay its explanation; a refused explanation keeps the original.
- `Burnish.Lower` — Elixir AST to the core and back. Code it does not
  model becomes a call, unless it binds a variable outside a scope of
  its own (an `if`'s or `unless`'s clause, a clause's body, the right
  operand of `&&`, `||`, `and` or `or`), and a call that
  passes a standard function's default explicitly becomes the call
  without it (`Burnish.Defaults`), and a map built from `Enum.map/2`
  the call of `Map.new/2` (`Burnish.Fusion`), printed so wherever it is
  reused; a
  `case` with a `true` and a `false` clause, or with one of them and
  then a wildcard (`wildcard?/1`), lowers to an `if`, one with any
  other atom's, a string's or `[]`'s clause and then a wildcard to an
  `if` on `==`, whatever its subject, and
  `and`, `or` and `not` to `&&`, `||` and `!`, when `Core.boolean?/1`
  holds of the subject or left operand. `raise_like/2` reuses the
  original AST wherever the rewrite left it alone, prints a `cond` of
  one condition as the `if` it lowers to, one of more (a chain of
  `if`s, lowered by `lower/1` on the clause list itself so the
  recursion stays structural) as a `cond` with the original's clauses
  where they lower as before (`chain/3`), such a `case` as a `case`
  (one on an atom while the condition still compares with the atom),
  and each strict operator as itself (`respell/2`, kept apart from
  `reuse/2`, whose equations Lean struggles to state, and `reuse/2`'s
  operator clauses, which match any operator and decide in their body).
  A term the rewrite moved or built is looked up in the original
  (`moved/2`): a part that lowers to it is printed as written.
- `Burnish.Rewrite` — the one trusted path from an AST and the engine's
  steps to the AST printed: lowers, has `Burnish.Check` replay the
  steps, raises, and returns only what `valid?/3` accepts (the printed
  AST lowers to exactly the checked term). Everything that finds or
  lays out a rewrite is untrusted; this validates its output.
- `Burnish.Defaults` — the standard functions whose default argument
  `drop/1` leaves out of a call that writes it literally:
  `Map.get(m, k, nil)` is `Map.get(m, k)`, as the shorter function is
  compiled as a call of the longer one with the default. Plain clauses,
  as Lynx translates it with `Burnish.Lower`.
- `Burnish.Fusion` — `Enum.map/2` piped into `Map.new/1` or
  `Enum.into(_, %{})`, which `fuse/1` writes as the one call of
  `Map.new/2` that `Map`'s own definition makes it, for a function of
  one argument by its syntax (an `fn` whose clauses take one, a capture
  of a name of arity one, or a capture whose only placeholder is `&1`).
  `Burnish.Lower` lowers every call through `Fusion.fuse/1` and then
  `Defaults.drop/1` (`called/1`). Its helpers pass on what they are
  given or return `:error`, by patterns, for the lowering proofs.
  `fuse/2` takes the relation a rewrite keeps (`t:Fusion.relation/0`):
  under `:raises` it also writes `Enum.map/2` piped into `Enum.join/2`
  as `Enum.map_join/3`, which can raise a different exception first.
  The formatter fuses each expression by the `:relation` option before
  lowering it; `Burnish.Lower` itself keeps `:same`.
- `Burnish.Positions` — where the formatter may rewrite: `positions/1`
  gives the paths to the expressions Elixir evaluates (never a pattern,
  a function head, quoted code or a macro's arguments), and `at/2` and
  `put/3` read and replace one. `class/1` names what kind of form a call
  is; which calls evaluate their arguments (`evaluates_arguments?/3`, by
  name and arity; without compiling any call may be a macro) is a claim
  about Elixir, reviewed rather than proved (`docs/research.md`), and a
  standard module's name the file aliases elsewhere (`aliased/1`) is
  distrusted; a local call to a function the file's one module defines
  (`locals/1`) is trusted. Plain clauses and recursion, so that Lynx translates it.
- `Burnish.Formatter` — the `mix format` plugin. Tries each position
  `Burnish.Positions` gives, outermost first, and replaces one only if
  it is still a position of the code as rewritten so far, and never one
  calling a module by a name the file aliases elsewhere. Takes a
  rewrite only if it weighs less (`weight/1`, an `if` nested in an
  `if`'s `do` one more) and does not make a block or an `if` an
  operand, nor a `cond` of several conditions anything but a `cond` of
  as many clauses (`keeps_clauses?/2`), nor a conditional whose value a
  block throws away anything but a conditional (`keeps_statement?/3`). Normalizes
  only the code a rewrite built before printing, so the rest prints as
  `mix format` prints it. Parses back
  what it prints, as Elixir's printer can change code, and retries with
  parser-style keyword keys where the printer raises on built ones.
  The `:relation` option (`:same` or `:raises`) is passed to
  `Fusion.fuse/2`; any other value raises.
- `Burnish.Check` — the trusted part: replays the steps the (untrusted)
  engine hands back, deciding each rule's side condition itself, and
  refuses whatever it cannot replay rather than raising. `rewrite/2`
  dispatches to one function per rule, and each rule's proof is its own
  theorem (`NAME_spec` in `test/laws/check`); adding a rule means a
  function, a dispatch clause, a theorem and a `Simplify` matcher.

## Laws

`BURNISH_LAWS=1 mix deps.get && BURNISH_LAWS=1 mix test --only laws`
proves the laws in `test/laws` in Lean with Lynx (needs elan:
`export PATH=$HOME/.elan/bin:$PATH`; built in `_build/laws`).

- `test/laws/calls_test.exs` proves that every call
  `Core.returns_boolean?/1` names returns a boolean or raises, whatever
  its arguments (`returns_boolean/2`; the file does not compile unless
  its laws name exactly `Core.boolean_calls/0`), and every String
  predicate it names with a literal string as its pattern does so for
  any binary pattern (`returns_boolean_on_binary/2`, against
  `Core.binary_pattern_calls/0`), and rules over plain
  Elixir (`rule/3`) about calls the corpus holds
  (`Map.has_key?/2 == true`, `!!`) from what the called function
  returns; and `length(xs) == 0 → xs == []` for proper lists only.
- `test/laws/defaults_test.exs` proves `Burnish.Defaults`' table from
  the standard library's own code: for each entry, an equation in Lean
  (`test/laws/defaults`) that the shorter function is the longer one
  applied to the default, so the two calls do the same whatever their
  arguments do (the file does not compile unless the equations name
  exactly `Defaults.defaults/0`, each proved by rewriting with the
  shorter function: `rfl` equates any default where Lynx cuts the
  longer function off, as a cutoff ignores its arguments). One law reaches every pair, as Lynx
  translates only what a law reaches; an equation between functions is
  not a law's shape, which compares two runs that must end.
- `test/laws/fusion_test.exs` proves the equations `Burnish.Fusion`
  rests on, from `Map` and `Enum`'s own code (`test/laws/fusion`):
  `Enum.map/2` returns a list cell or `[]`, of which `Map.new/1` and
  `Enum.into(_, %{})` are both `:maps.from_list/1`; and `Map.new/2` is
  `Enum.map/2` then `Map.new/1` on anything but a map and on a struct,
  for any dispatcher, and on a map that is no struct for an `f` whose
  calls stop depending on the call depth past some `k`, at any depth
  past `k` and the map's size: `Map.new/2` walks the map by recursion
  Lynx bounds by the depth, one level a pair, where `Enum.map/2` folds.
  The lowering postlude proves `fuse/1` returns and keeps terms
  canonical, as it does `drop/1`.
- `test/laws/join_test.exs` proves the relation the `:raises` fusion
  keeps, from `Enum`'s own code (`test/laws/join`): `Enum.map_join/3`
  returns a value exactly when `Enum.map/2` then `Enum.join/2` return
  it (`Same`), on anything `is_list/1` accepts and on a map that is no
  struct, for an `f` whose calls stop depending on the depth past some
  `k`, at a depth a little past `k`. A range, a struct and other
  enumerables reach code it does not cover (`Enum`'s depth-bounded
  range recursions, the `Enumerable` protocol); the property test in
  `test/burnish/fusion_test.exs` checks them instead.
- `test/burnish/postludes_test.exs` refuses `sorry`, `admit`, `axiom`
  and `native_decide` in any postlude: Lynx audits only the axioms a
  law's proof uses, and the theorems `Defaults`, `Fusion` and the join
  rest on are used by no law.
- `test/laws/core_test.exs` proves `Burnish.Core`: the `integer?/1` and
  `total?/1` analyses sound. (`boolean?/1` is
  proved with the checker, the only group that reaches it.)
- `test/laws/check_test.exs` proves `Burnish.Check.check/2` sound: for
  any steps at all, what it accepts evaluates as the original does. And
  the whole trusted path: any AST `Rewrite.valid?/3` accepts in place of
  the original lowers to a term that evaluates as the original's does
  (`valid_sound`), and `Rewrite.rewrite/2` returns only such ASTs
  (`rewrite_valid`).
- `test/laws/union_find_test.exs` proves `Burnish.UnionFind`: `find/2`
  returns from every id and is idempotent, and a union joins its two
  classes, keeps every class joined before and joins nothing else.
- `test/laws/meaning_test.exs` proves that each Elixir form `Lower`
  gives a core term other than itself (`unless`, an `if` or `unless`
  without `else`, a `cond` of one condition or (three clauses) more, `&&`, `||`, a `case` on
  an atom, a string or `[]` and a wildcard, and a `case` on a boolean (`true` and `false`,
  or one and a wildcard) and `and`, `or` and `not`, for a subject whose
  values are booleans) means that term: Elixir's own form, run over its operands' outcomes in Elixir's
  order, gives the term's outcome, for any operands at all. Forms whose
  `eval/3` clause is written with the form itself hold by construction.
- `test/laws/closures_test.exs` proves what a closure's body as a core
  binder would mean, which the engine does not have yet: the body's
  outcome for each element of a proper list in turn, the state threaded
  and the first raise ending it, is what Elixir's `Enum.map_reduce/3`
  gives with a closure computing it, for any body at all. Lynx
  translates the closure to a pure function the dispatcher calls, so
  the proof is an induction on the list.
  And fusing two such maps into one pass is sound when either body is
  `total?/1`, whatever the other: a total body's value is the same in
  every state (`total_const` in `test/laws/analyses`).
- `test/laws/relation_test.exs` shows why the relation burnish keeps is
  the strict one: "raises iff the original raises" relates two
  expressions that a `catch` tells apart.
- `test/laws/lower_test.exs` proves `Burnish.Lower`: `lower/1` never
  raises, each form lowers to the core term the meaning laws start from
  (its keys plain or wrapped), literals and source variables lower to
  themselves, code that lowers holds no match outside the scopes Elixir
  keeps a match's bindings to, and what `raise_like/2`
  builds, around any original AST, lowers back to the term it was given. Elixir's printer and parser are
  outside Lynx; `Burnish.Formatter` parses back what it prints instead,
  and a property test holds the whole pipeline end to end.
- `test/laws/positions_test.exs` proves where the formatter rewrites:
  every position `Positions.positions/1` gives is evaluated, by a table
  of which parts of each form Elixir evaluates that the law states
  (`evaluated?/3`), whatever names the file aliases, and `Positions.put/3` puts its code where `at/2`
  then finds it and leaves every position apart from it as it was.
- `test/laws/sides` is the postlude of the groups that state rules with
  `rule/3`: what `name?/1` computes, and `same_of_eq`.
- `test/laws/terms` is a postlude of facts about Lynx's terms alone, for
  the groups that need them: only the same bitstring is equal, or
  exactly equal, to a bitstring.
- `test/laws/semantics` is a postlude shared by the groups that reason
  about `Burnish.Core`: each form stated with `andThen` (go on from an
  operand that returned, pass a raise on), and evaluation never
  exhausts. `test/laws/lowering` holds what `lower/1` does on any term
  (it returns, and keeps canonical terms canonical), for the groups that
  lower. `test/laws/analyses` adds that the analyses are sound, for
  the groups that reach them: Lynx translates only what a group
  reaches, and a postlude may mention nothing else.

Lynx's limits as burnish meets them are in `docs/lynx-limitations.md`:
add to it whenever Lynx gets in the way of a proof. What the system
needs, and the questions answered and open, are in `docs/research.md`.

## Development commands

```bash
mix test                      # run all tests
BURNISH_RUNS=20000 mix test --only property  # check each property deeper
mix format                    # format code
mix format --check-formatted  # check formatting
mix credo --strict            # lint
mix dialyzer                  # static analysis
```

## Commit message style

```
[component] brief description
```

## Changelog

Every user-visible change has an entry in `CHANGELOG.md` under
`## Unreleased`.
