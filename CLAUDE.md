# burnish

A mix format plugin that simplifies Elixir by equality saturation over its
own small e-graph engine. Every rewrite rule carries a Lean proof of
equivalence (through [Lynx](https://github.com/josevalim/lynx)), and the
engine is proved correct as far as Lynx allows. Research stage.

## Architecture

Lynx translates `Burnish.Core`, `Burnish.Lower`, `Burnish.Defaults`,
`Burnish.Fusion` and `Burnish.Positions`: keep them to plain clauses with
literal patterns and structural recursion.

- `Burnish.Core`: the expressions burnish rewrites and `eval/3`, their
  meaning; every rule is proved against `eval/3`. A call is an opaque,
  logged leaf that the world answers by its code, the values of the
  variables it names (`visible/2`) and the calls made before it, so
  equivalence keeps every call and its order in any world that reacts to
  the program. `{:case, s, clauses}` binds `s` as the subject, under
  `0`, for a chain of `{:match, pattern, then, else}` ending in
  `{:fail}` (a `case`'s `case_clause`) or `{:subject}` (a `with` giving
  it back). `0` names no variable, so `visible/2` drops it: no call,
  not even `binding/0`, sees the subject. `match/3` binds a pattern's
  variables in the environment, always a map. A call `returns_boolean?/1` names is answered with a
  boolean or a raise, so `boolean?/1` holds of it. `<`, `>`, `<=` and
  `>=` are operators, not calls: the term order is total, so they never
  raise and each is its complement negated. One clause per form: Lean's
  functional induction gives the proofs one case per clause.
- `Burnish.UnionFind`: the e-graph's classes. `find/2` follows only a
  smaller non-negative parent, so the id is its termination measure.
- `Burnish.EGraph`: the untrusted search. A proof forest records why
  each union happened; `witnesses/1` gives per class a member whose
  syntax shows each side condition, and `explain/3` the steps between
  two members.
- `Burnish.Simplify`: saturates with the checker's rules, extracts the
  smallest term and has `Burnish.Check` replay its explanation. A
  matcher names a rule and the term it rewrites; the right side is
  `Check.rewrite/2`'s (`checked/2`); a
  refused explanation keeps the original. Among terms of one size it
  prefers the fewest `if`s with the author's branches swapped, then the
  fewest nodes the rules made.
- `Burnish.Lower`: Elixir AST to the core and back. Code it does not
  model becomes a call, unless it binds a variable outside a scope of
  its own (an `if`'s or `unless`'s clause, a clause's body, the right
  operand of `&&`, `||`, `and` or `or`). Every call goes through
  `Fusion.fuse/1` and then `Defaults.drop/1` (`called/1`). A `case` with
  a `true` and a `false` clause, or one of them and a wildcard
  (`wildcard?/1`: `_` alone, as `_name` binds a name its body may read
  through a call), lowers to an `if`; a `case` on another atom, a string
  or `[]` and a wildcard to an `if` on `==`; and `and`, `or` and `not`
  to `&&`, `||` and `!` when `Core.boolean?/1` holds of the subject or
  left operand. `is_nil(x)`, a macro, lowers as `x == nil`. Any other
  `case` of two clauses whose patterns `pattern/1` models (no pin, map,
  guard, match, name bound twice or `{a | b}`; `_name` is a variable)
  lowers to a match chain ending in `{:fail}`, and a `with` without
  `else` to nested `case`s ending in `{:subject}`; the printer writes
  such a chain as a `with` or a `case`. A `cond` lowers by `lower/1` on
  the clause list itself, so the recursion stays structural.
  `raise_like/2` prints back:
  the original AST where the rewrite left it alone, a moved or built
  term as the original part that lowers to it (`moved/2`), a `cond` as
  the original's clauses (`chain/3`), such a `case` as a `case` (on an
  atom, only while the condition still compares with it), and each
  strict operator as itself (`respell/2`). Keep `respell/2` apart from
  `reuse/2`, whose equations Lean struggles to state, and from
  `reuse/2`'s operator clauses, which match any operator and decide in
  their body.
- `Burnish.Rewrite`: the one trusted path from an AST and the engine's
  steps to the printed AST. It lowers, has `Burnish.Check` replay the
  steps, prints the result back with `Lower.raise_like/2`, and returns
  only what `valid?/3` accepts (the printed AST lowers to exactly the
  checked term). Everything that finds or lays out a rewrite is
  untrusted.
- `Burnish.Defaults`: the standard functions whose literal default
  argument `drop/1` leaves out, as the shorter function compiles as a
  call of the longer one with the default.
- `Burnish.Fusion`: `fuse/1` writes `Enum.map/2` piped into `Map.new/1`
  or `Enum.into(_, %{})` as one `Map.new/2` call, and into
  `MapSet.new/1` or `Enum.into(_, MapSet.new())` as one `MapSet.new/2`
  call, for a function of one argument by its syntax. Its helpers pass
  on what they are given or return `:error`, by patterns, for the
  lowering proofs. `fuse/2` takes
  the relation (`t:Fusion.relation/0`): under `:raises` it also writes
  `Enum.map/2` piped into `Enum.join/2` as `Enum.map_join/3`, which can
  raise a different exception first. `Enum.map/2` over
  `Enum.with_index/1` with `fn {x, i} -> ... end` becomes
  `Enum.with_index/2`: under `fuse/1` only on a subject known to be a
  proper list (`list_calls/0`, list literals), as elsewhere the calls
  interleave with the enumeration's; under `:raises` on any subject.
  `fuse/2` also rewrites what has a body, which `fuse/1` must not, as
  its lowering proofs keep it to calls: a `case` on `Map.fetch/2` with
  a literal fallback as `Map.get/3`, a list reduce that conses and is
  reversed as `Enum.map/2` or a filtered `for`, a reduce counting with
  `Map.update/4` as `Enum.frequencies_by/2` or `Enum.frequencies/1`,
  and, under `:raises`, lists appended per key as `Enum.group_by/3`.
  These run until none applies (`settled/1`), and decide by syntax
  that the step reads its accumulator nowhere else (`free?/2`) and that
  a pattern's names are variables (`variable?/2`, `plain/2`: never
  `__MODULE__` and its kin). The formatter fuses by the `:relation`
  option before lowering; `Burnish.Lower` keeps `:same`.
- `Burnish.Positions`: where the formatter may rewrite. `positions/2`
  gives the paths to the expressions Elixir evaluates (never a pattern,
  a function head, quoted code or a macro's arguments); `at/2` and
  `put/3` read and replace one. Which calls evaluate their arguments
  (`evaluates_arguments?/3`) is a claim about Elixir, reviewed rather
  than proved (`docs/research.md`): without compiling, any call may be a
  macro. A standard module's name the file aliases elsewhere
  (`aliased/1`) is distrusted; a local call to a function the file's one
  module defines (`locals/1`) is trusted, if the file holds nothing
  else. A pipe's left is the right call's first argument, so it is a
  position only where that call's arguments are.
- `Burnish.Formatter`: the `mix format` plugin. Tries each position
  outermost first, replacing one only if it is still a position of the
  rewritten code and does not call a module by a name the file aliases
  elsewhere. Leaves alone an expression that may read or bind its
  caller's variables where the core cannot see (`scoping?/2`): a call to
  a macro the file defines (`Positions.macros/1`), to `destructure/2`,
  `binding/0` or `var!/1`, or `__ENV__`. Takes a rewrite only if it
  weighs less (`weight/1`) and does not make a block or an `if` an
  operand, a `with` whose clauses
  bind nothing (`bare_withs/1`), a junction of a boolean and a value
  (`ok? && insert(x)`, `mixed_junctions/1`), a junction whose operand
  prints over several lines, a `cond` of several conditions anywhere in
  it anything but a `cond` of as many clauses (`cond_clauses/1`), a
  discarded conditional anything but a conditional
  (`keeps_statement?/3`), a `with`
  clause matching anything but `{:ok, ...}` (`unhappy_withs/1`), an `if`
  or `cond` clause on a `!` or `not` (`negated_conditions/1`), or a `for`
  whose generator is a pipe (`piped_generators/1`). Each such check
  counts its shape and refuses a rewrite that adds one, so an author's
  own is kept.
  Normalizes only the code a rewrite built, so the rest prints as `mix
  format` prints it. Parses back what it prints, as Elixir's printer can
  change code, and retries with parser-style keyword keys where the
  printer raises. A `:relation` other than `:same` or `:raises`, a rule
  `Check.rules/0` does not name, or an unknown option raises. The
  default rules are `Check.rules/0` but those `@off` names.
  Files under an `:exclude` path (the `:file` `mix format` passes,
  relative to the working directory or to the nearest `.formatter.exs`,
  an umbrella app's) are formatted without rewriting.
- `Burnish.Check`: the trusted part. Replays the untrusted engine's
  steps, deciding each side condition itself, and refuses rather than
  raises on whatever it cannot replay. `rewrite/2` dispatches to one
  function per rule, each proved by its own theorem (`NAME_spec` in
  `test/laws/check`). The rules are one list, `@rules` (`rules/0`), from
  which the dispatch clauses and `t:rule/0` are generated. Adding a rule
  means a function, an entry in that list, a theorem and a `Simplify`
  matcher that finds its left side. The binder rules' side conditions
  (`rebuilds?/2`: plain literals only, tuples of at most 255 elements)
  are what their theorems could prove.

## Laws

`BURNISH_LAWS=1 mix deps.get && BURNISH_LAWS=1 mix test --only laws`
proves the laws in `test/laws` in Lean with Lynx (needs elan:
`export PATH=$HOME/.elan/bin:$PATH`; built in `_build/laws`).

- `test/laws/calls_test.exs`: every call `Core.returns_boolean?/1` names
  returns a boolean or raises, whatever its arguments
  (`returns_boolean/2`), and each String predicate it names does so for
  any binary pattern (`returns_boolean_on_binary/2`). The file does not
  compile unless its laws name exactly `Core.boolean_calls/0`, and the
  String laws are checked against `Core.binary_pattern_calls/0`. Also
  rules over plain Elixir (`rule/3`) about calls in the corpus, and
  `length(xs) == 0 → xs == []` for proper lists only.
- `test/laws/defaults_test.exs`: `Burnish.Defaults`' table, from the
  standard library's code. Each entry is an equation in
  `test/laws/defaults` that the shorter function is the longer one
  applied to the default; the file does not compile unless the
  equations name exactly `Defaults.defaults/0`. Prove each by rewriting
  with the shorter function: `rfl` equates any default where Lynx cuts
  the longer function off, as a cutoff ignores its arguments. The file
  also checks each equation's arguments against the table's default and
  its index. One law reaches every pair, as Lynx translates only what a
  law reaches.
- `test/laws/fusion_test.exs`: the equations `Burnish.Fusion` rests on,
  from `Map`'s and `Enum`'s code (`test/laws/fusion`). `Map.new/1` and
  `Enum.into(_, %{})` agree on what `Enum.map/2` returns. `Map.new/2` is
  `Enum.map/2` then `Map.new/1` on anything but a map, on a struct, and
  on another map for an `f` whose calls stop depending on the call
  depth past some `k` (Lynx bounds `Map.new/2`'s recursion by depth).
  `Enum.into(_, MapSet.new())` calls `MapSet.new/1` (`set_into`, with
  `MapSet.new/1` cut off: it calls `Enum`, a cycle Lynx refuses). The
  lowering postlude proves `fuse/1` returns and keeps terms canonical,
  as for `drop/1`.
- `test/laws/sets_test.exs`: `MapSet.new/2` is `Enum.map/2` then
  `MapSet.new/1` on any subject (`set_fused`), in a group of its own
  that never reaches `Enum.into/2`.
- `test/laws/indexed_test.exs`: on a proper list, `Enum.map/2` over
  `Enum.with_index/1` with `fn {x, i} -> f.(x, i) end` is
  `Enum.with_index/2` with `f` (`indexed_list`, for an `f` whose calls
  stop depending on the depth past `k`), and each call
  `Fusion.list_calls/0` names returns a proper list or raises; the file
  does not compile unless its laws name exactly `list_calls/0`.
- `test/laws/reversed_test.exs`: on a proper list, a reduce that
  conses up from `[]` and `Enum.reverse/1` equal `Enum.map/2`, or the
  `for` with the step's filter, for any closures standing for the
  step's parts; a `for` compiles to the same reduce and
  `:lists.reverse/1`.
- `test/laws/counted_test.exs`: on a proper list, counting with
  `Map.update/4` is `Enum.frequencies_by/2` or `Enum.frequencies/1`, and
  a count of `Enum.map/2`'s result is a count by its function, from a
  map of integer counts (`Counts`) on which the update is `frequencies`'
  own step and never raises.
- `test/laws/grouped_test.exs`: the relation the `:raises` group_by
  rewrite keeps. On a proper list, whenever the reduce appending per
  key or `Enum.group_by/3` returns a map, the other returns one equal
  by `===` (not the same term: they bind keys in different orders).
  Needs the Lynx fork in `mix.exs`, which cuts off the `Dict` call in
  `group_by`'s deprecated clause (`cutoff &:Dict.update/4`).
- `test/laws/join_test.exs`: the relation the `:raises` fusion keeps
  (`test/laws/join`). `Enum.map_join/3` returns a value exactly when
  `Enum.map/2` then `Enum.join/2` return it, on lists and non-struct
  maps, for an `f` whose calls stop depending on the depth past some
  `k`, at a depth a little past `k`. Ranges, structs and other
  enumerables are checked by the property test in
  `test/burnish/fusion_test.exs` instead.
- `test/burnish/postludes_test.exs` refuses `sorry`, `admit`, `axiom`,
  `native_decide`, `+native`, `ofReduceBool` and `trustCompiler` in any
  postlude: Lynx audits only the axioms a law's proof uses, and no law
  uses the theorems `Defaults`, `Fusion` and the join rest on.
- `test/laws/core_test.exs`: the `integer?/1` and `total?/1` analyses
  are sound. That `boolean?/1` returns a boolean is proved in the
  lowering postlude (`boolean_bool`), and that it is sound in the
  check group (`boolean_spec`).
- `test/laws/check_test.exs`: for any steps, what `Check.check/2`
  accepts evaluates as the original does. Any AST `Rewrite.valid?/3`
  accepts lowers to a term that evaluates as the original's does
  (`valid_sound`), and `Rewrite.rewrite/2` returns only such ASTs
  (`rewrite_valid`).
- `test/laws/matching_test.exs`: `Core.match/3` matches as Elixir's
  `case` does. A law cannot range over patterns, so the patterns
  postlude proves `Core.match/3` gives `elixirMatch` for every pattern,
  and each law here holds a real Elixir pattern (a variable, `_`, a pin,
  literals, `[h | t]`, tuples of each small size, and one nested)
  against it, so each clause of `elixirMatch` is checked against
  Lynx's translation rather than read. The check postlude proves every
  pattern `Lower.pattern/1` gives is one `match_spec` covers
  (`pattern_pat`, `lowered_match`). A property test in
  `test/burnish/lower_test.exs` checks it against the BEAM too.
- `test/laws/union_find_test.exs`: `find/2` returns from every id and is
  idempotent; a union joins its two classes, keeps every earlier join
  and joins nothing else.
- `test/burnish/differential_test.exs` ties `eval/3` to the BEAM, where
  no law does: generated Elixir, run by `Code.eval_quoted/2` and by
  `lower/1` then `eval/3`, gives the same value or raise after the same
  calls (`Burnish.Test.World` answers the calls by the core's key). It
  fails if it skips more cases than it compares.
- `test/laws/meaning_test.exs`: each form `Lower` gives a core term
  other than itself means that term (`is_nil(a)` is `a == nil`).
  Elixir's own form, run over its operands' outcomes in Elixir's order,
  gives the term's outcome for any operands. Forms whose `eval/3` clause
  is written with the form itself hold by construction. A `case` of two
  clauses and a `with` clause mean their match chains for any core
  patterns, matched as `Core.match/3` matches (`case_chain_lowers`,
  `with_chain_lowers`: the first match wins, an unmatched `case` raises
  `case_clause` with the subject, an unmatched `with` gives it back),
  and Elixir's own `case` and `with` agree on the common shapes
  (`case_pairs_lowers`, `with_ok_lowers`), clause order and raise
  included.
- `test/laws/subject_test.exs`: no lowered code can tell the subject
  is bound under `0`: whatever `0` holds, or whether it is bound at
  all, what `lower/1` gives evaluates the same (`subject_unseen`). So a
  clause body sees only the variables Elixir gives it, and the meaning
  laws can state Elixir's side with `0` bound. The postlude proves code
  that reads `0` only inside a `case` of its own ignores it
  (`blind_eval`), and that `lower/1` gives only such code
  (`lower_blind`).
- `test/laws/closures_test.exs`: what a closure body as a core binder
  would mean, which the engine does not have yet, is what
  `Enum.map_reduce/3` gives with a closure computing it, for any body.
  Fusing two such maps into one pass is sound when either body is
  `total?/1` (`total_const` in `test/laws/analyses`).
- `test/laws/relation_test.exs` shows why burnish keeps the strict
  relation: a `catch` tells apart two expressions that both raise.
- `test/laws/lower_test.exs`: `lower/1` never raises, each form lowers
  to the core term the meaning laws start from (a two-clause `case` and
  a `with` of one or two clauses to their match chains, for any
  patterns `pattern/1` models, unless the `case`'s first is an atom, a
  string or `[]`, which may give an `if`), literals and source
  variables lower to themselves, lowered code holds no match outside
  the scopes Elixir keeps a match's bindings to, and what `raise_like/2`
  builds lowers back to the term it was given. Elixir's printer and
  parser are outside Lynx; `Burnish.Formatter` parses back what it
  prints instead, and a property test holds the pipeline end to end.
- `test/laws/positions_test.exs`: every position `Positions.positions/2`
  gives is evaluated, by a table the law states (`evaluated?/3`),
  whatever the file aliases. A pipe's left counts only where the call
  on its right evaluates its arguments. `Positions.put/3` puts its code
  where `at/2` finds it and leaves every other position as it was.
- Postludes: `test/laws/sides` (what `name?/1` computes, `same_of_eq`)
  for the groups that use `rule/3`; `test/laws/terms` (facts about
  Lynx's terms alone, and `IsBool` with its lemmas, which `Semantics`
  and `Lowering` re-export); `test/laws/semantics` (each form stated with
  `andThen`, and evaluation never exhausts) for the groups that reason
  about `Burnish.Core`; `test/laws/lowering` (`lower/1` returns and
  keeps canonical terms canonical) for the groups that lower;
  `test/laws/analyses` (the analyses are sound); `test/laws/patterns`
  (`elixirMatch`, Elixir's matching as Lynx translates a pattern, one
  constructor at a time, and `match_spec`: `Core.match/3` gives it for
  every pattern, by induction); `test/laws/subject` (`Blind`, code
  that reads the subject only inside a `case` of its own); and
  `test/laws/lists` (facts about lists and `:lists.reverse/2` that mention only Lynx) for
  the groups about `Enum` and `Map` over lists. Lynx translates only
  what a group reaches, and a postlude may mention nothing else.

Lynx's limits as burnish meets them are in `docs/lynx-limitations.md`:
add to it whenever Lynx gets in the way of a proof. What the system
needs, and the questions answered and open, are in `docs/research.md`.

## Toolchains

burnish requires Elixir ~> 1.18 and develops on 1.20.4 / OTP 29. CI
runs the unit tests on 1.18 / OTP 27 and 1.19 / OTP 28 too, naming
`test/burnish`, as 1.18 has no `test_load_filters` and would load the
laws. The laws run only on the development toolchain.

## Development commands

```bash
mix test                      # run all tests
BURNISH_RUNS=20000 mix test --only property  # check each property deeper
mix format                    # format code
mix format --check-formatted  # check formatting
mix credo --strict            # lint
mix dialyzer                  # static analysis
mix argus                     # BEAM analysis (also the :argus compiler, on every dev and test compile)
mix presubmit                 # commit policy (installed as a commit-msg hook)
```

## Commit message style

```
[component] brief description
```

## Changelog

Every user-visible change has an entry in `CHANGELOG.md` under
`## Unreleased`.
