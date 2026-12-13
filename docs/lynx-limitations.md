# Lynx limitations met while building burnish

What got in the way of proving burnish (and roux) with Lynx, still open
at Lynx `2c7da11`. Each entry gives what fails, where, the workaround
and what would help in Lynx. Entries run from most to least worth
reporting; the last are mostly Lean's own limits as Lynx meets them.

## A call through a protocol is a cycle between modules

`String.starts_with?/2` and `String.ends_with?/2` test a list of
prefixes with `Enum.any?/2`; `Enum.member?/2` and `Enum.empty?/1`
dispatch on `Enumerable`. Translating any of them fails before Lean:
`cyclic module call to Enum.reduce/3 (String -> Enum -> Enumerable ->
Enumerable.File.Stream -> Enum)`. Every implementation of the protocol
is reached, one of them calls back into `Enum`, and a Lean module cannot
import itself. So no law reaches these, the commonest predicates the
code writes, and `Burnish.Core.returns_boolean?/1` leaves them out.
They would let a dozen more files of the workspace lower their `and`,
`or` and `not` (`if not Enum.empty?(xs)` swaps its branches; `if
String.contains?(s, p), do: x, else: false` is `String.contains?(s,
p) && x`).

- Hit in: `test/laws/calls_test.exs`, the boolean laws.
- Instead, for the String predicates: `cutoff_impls Enumerable,
  except: [List]` and `cutoff IO` break both cycles, and the laws
  require a binary pattern, which reaches neither cut-off clause. A cut
  function returns `exhausted`, which the laws' "raises" excludes, so a
  law that did reach a cutoff would fail rather than hold vacuously.
  The `Enum` predicates take the enumerable itself, so no such
  requirement keeps the protocol out of their laws.
- Would help: translating a module cycle as one Lean module (or one
  `mutual` block), or a law that names the protocol implementations
  it may reach, the others left as unknown calls.

## `Enum` on an arbitrary enumerable does not translate

A law that reaches `Enum.reduce/3` (here through
`Burnish.EGraph.explain/3`) fails before Lean with the same cycle:
"cyclic module call to Enum.reduce/3 (… -> Enum -> Enumerable ->
Enumerable.File.Stream -> Enum)".

- Hit in: `test/laws/e_graph_test.exs`.
- Instead: code a law reaches recurses over lists itself or calls
  `:lists`. The e-graph's search is untrusted, so only the parts worth a
  law are written that way.
- Would help: dispatching on the argument's type where it is known (a
  list, a map), or translating protocol implementations only as a law
  reaches them.

## `map[key]` reaches the same cycle through exceptions

`@ops[op]`, a lookup in a module attribute's literal map, compiles to
`Access.get/2`, whose error path normalizes an exception and so calls
`inspect/1`: "cyclic module call to Enum.reduce/3 (… -> Access ->
Exception -> ErlangError -> Kernel -> Inspect.Opts -> Inspect ->
Inspect.Any -> Enum -> Enumerable -> Enumerable.File.Stream -> Enum)".
`Keyword.get/3` and `Enum.map/2` fail the same way.

- Hit in: `Burnish.Lower`; and `is_struct/2` and `is_exception/2`,
  whose expansions raise `ArgumentError` for a name that is not an
  atom, so no law proves they return a boolean and
  `Burnish.Core.returns_boolean?/1` leaves them out.
- Instead: one clause per operator, and `:lists.keyfind/3` or a
  recursive helper where a keyword list is searched.
- Would help: a model of `Access.get/2` on maps and keyword lists, or
  translating exception normalization only on the path that raises.

## Concurrent exploration outgrows memory with process-modelled tables

(roux) Two or three processes sharing an ETS table modelled as a process
explore past 30 GB, in the kernel or with `trust: :native`: each table
call is a send and a receive each way, four steps of a run.

- Instead: roux's dedup laws for exclusion and a failed claimant run
  only on request.
- Would help: ETS modelled beyond default-options tables (lynx#78):
  public and `duplicate_bag` tables, `insert_new/2`, `member/2` and
  `delete_object/2`; symmetry reduction for identical processes in
  plain `law`s, as `server_law` has; parallel exploration.

## Only functions a law reaches are translated

A theorem about `Burnish.Core.replace/3` cannot be written unless some
law's statement calls it, as otherwise `replace/3` is not in the
translation.

- Instead: an anchor law (`replace_root`) whose only purpose is to
  reach it.
- Would help: a way to ask for a function's translation in a laws
  group, as `dynamic` does for dynamic calls.

## A shared postlude can only name what every group translates

Lynx builds every file of every postlude a group names, so a postlude
shared by two groups cannot mention a function only one of them
reaches. `boolean_spec` in `test/laws/semantics` failed in the core
group, whose laws never call `boolean?/1`, with "unknown identifier".
The shared semantics of `Burnish.Core` held lemmas about `integer?/1`,
`total?/1` and `replace/3`; a group that reaches only `eval/3` failed to
build the postlude, as those functions had no translation in it.

- Instead: the postlude is split by what it needs (`test/laws/semantics`
  for evaluation, `test/laws/analyses` for the analyses), and lemmas
  about a function only one group reaches live in that group's proofs.
- Would help: a way to ask a group to translate a module whole (or the
  whole of each module a postlude imports), or building only the
  postlude files a group's proofs import.

## An equation between two functions is not a law

A law compares one run with another. A run that calls a function value
it was given may not end, and `Lynx.Exception.exhausted` cannot be
caught, so a law over an arbitrary closure, or over inputs that reach
code a group cuts off, cannot be proved. An equation between two
functions is a plain Lean equation, but Lynx translates only what a law
reaches, and a `dynamic &M.f/n` declaration alone translates nothing.

- Hit in: `test/laws/defaults_test.exs`, which states that
  `Map.get/2` is `Map.get/3` with `nil`, and so for each entry of
  `Burnish.Defaults.defaults/0`.
- Instead: one law that holds trivially (`is_function` of a closure
  calling every pair) makes the group translate them, and the
  equations are theorems in a postlude, each proved by `rw` with the
  shorter function's definition, which the test requires: `rfl` would
  equate any default where Lynx cuts the longer function off (see "A
  cutoff ignores its arguments" below). Reaching
  `Enum` from a law also needed cut-offs for three cycles in the
  standard library (`Enum` → `Kernel.inspect` → `Inspect` → `Enum`,
  `Enum` → `IO` → `Enum`, and `String.Chars` →
  `Protocol.UndefinedError` → `Kernel` → `String.Chars`) and for
  `Enum`'s private `take_every_list/3`, whose termination Lean cannot show.
- Would help: a declaration that translates a function without a law,
  and a way to state an equation between functions in the law
  language.

## Catching an exception obliges a proof that none is `exhausted`

`try`/`catch` translates to `Lynx.Except.tryWith`, which lets the
`exhausted` pseudo-exception through uncaught. So a law that compares
outcomes, like `outcome(lhs) === outcome(rhs)`, holds only once each
side is shown never to exhaust. For a structurally recursive function
such as `Burnish.Core.eval/3` that is true but needs an induction of its
own, through every operator and library call it makes.

- Hit in: `test/laws/sides/Sides.lean` (`same_of_eq`) and
  `test/laws/semantics/Semantics/Core.lean` (`eval_nx`).
- Would help: Lynx proving, for each translated function that is
  neither cut off nor given a termination suffix, that it never returns
  `.error .exhausted`, and exporting the lemma.

## `===` is not Lean's equality on what translated code computes

On the BEAM every term is canonical. In Lean a value a translated
function computes is not known to be, so `===` on it is not equality:
a rule whose side condition compares terms (`if_same`: `t === e`) gets
`«=:=/2» t e = .ok true`, which does not make `t` and `e` the same Lean
term, as two maps can hold their keys in different orders.
`Term.eq_of_canonical` bridges the two for canonical terms. A law's own
arguments come with `Canonical` hypotheses, but every term built while
the code runs must be shown canonical by hand: every subterm `at/2`
finds, every term `replace/3` builds and every rewrite's result, at
every step the checker takes.

- Hit in: `test/laws/check/CheckLaws/Proofs.lean`, and
  `test/laws/check_test.exs`. There the natural law, "what
  `Rewrite.rewrite/2` returns lowers to a term that evaluates as the
  original's", needs the AST `raise_like/2` builds to be canonical,
  which would take a canonicity proof through every clause of the
  raising code.
- Instead: `canonical_tuple_iff` (a tuple is canonical exactly when its
  elements are) as a simp lemma, and canonicity in each lemma's
  conclusion. In place of the natural law, two laws: `valid_sound`
  quantifies over the printed AST, so it is a canonical argument.
  `rewrite_valid` says `rewrite/2` returns only what the validator
  accepts, which needs no canonicity. `lower_canonical` proves
  canonicity for `lower/1` by hand.
- Would help: `canonical_tuple_iff`, `canonical_atom` and the like in
  Lynx as simp lemmas; better, Lynx proving, and exporting, that each
  translated function maps canonical arguments to a canonical result,
  or at least each that builds no map, which covers most code over
  tuples and lists.

## The fall-through encoding resists general lemmas

Lynx wraps clauses that fall through as
`(fun {v} body next => body next) (fun next => …) (fun _ => …)`. A lemma
stated over that shape ("if every branch returns, the whole returns")
does not unify with the generated term. Each use beta-reduces first
(`dsimp only`) and splits by hand; `split` on the remainder then gives
equations between tuples (`injections`, twice, then `subst_vars`) where
the input was already destructured.

- Would help: a named combinator (`Lynx.Except.fallthrough body next`)
  with `@[simp]` equations, so lemmas can be stated about it.

## Guard lists translate to nested fall-through lambdas

A clause like `def f({tag, a, b}) when tag in [:add, :sub]` becomes a
`Lynx.Except.guard` over `isMember` inside `lynxBody`/`lynxNext`
lambdas, which `split` cannot take apart. One clause per literal
(`def f({:add, a, b})`) becomes a plain match arm, and Lean's
functional induction then gives one case per clause.

- Hit in: `Burnish.Core`, rewritten to literal clauses for the proofs.
- Would help: translating membership guards over literal lists into
  match arms, or split lemmas for the guard shape.

## A closure argument lifts a function to the `apply` level

`Burnish.EGraph.term/2` maps over a node's children with
`map_children(node, &term(g, &1))`. The closure is always the same local
function, yet passing it makes `term/2` (and every law that reaches it)
take Lynx's dispatcher and a depth bound. Its law is stated as "for
some bound, at every depth past it", and proofs go through
`Lynx.apply`.

- Would help: specialising a higher-order local function to the closure
  it is always given, as the compiler might inline it.

## `with ... else` makes a function take the dispatcher

Elixir compiles a `with` that has an `else` into a local fun for the
`else` clauses. Lynx translates the fun as a function value, so the
function (here `Burnish.Lower.lower/1`) takes Lynx's dispatcher, though
nothing in the source is higher-order.

- Instead: `case` around a `with` that has no `else`.
- Would help: inlining the compiler's `with`/`else` fun, which is only
  ever applied in place.

## Recursion on a term the function builds has no induction principle

`lower/1` lowered a `cond` of several clauses by lowering the `cond` of
the rest, `lower({:cond, meta, [[{k, rest}]]})`. Under its
`termination_by sizeOf` that call terminates and Lean defines the
function, but it cannot derive `«lower/1».induct`: "Cannot derive
functional induction principle … Cannot reduce application of
`«lower/1»._proof_45`", the proof that the built argument is smaller.
Every proof by induction on `lower/1` then fails. Recursing on a
variable bound with `=` (`[first | [_, _ | _] = rest]`, then
`lower(rest)`) fails the same way, through the pattern's equation, and
so does `lower([second, third | more])`, which Lynx builds afresh rather
than reusing the matched tail.

- Instead: `lower/1` takes the clause list itself, which no expression
  is, and recurses on the tail exactly as matched,
  `lower([{:->, _, [[c], t]} | rest])` then `lower(rest)`, with a clause
  for one clause alone before it so the tail is never empty.
- Would help: a decreasing proof functional induction can unfold, or a
  translation of `x = pattern` and of a rebuilt matched tail as the
  matched subterm itself.

## A cutoff ignores its arguments, so `rfl` equates its calls

`cutoff &M.f/n` translates `M.f/n` as a constant that ignores its
arguments (`Lynx.Except.cutoff "M.f/n"`). A theorem relating two calls
of it is then true whatever the arguments: `Float.round/1 x =
Float.round/2 x 7` holds by `rfl`, though Elixir's default is `0`.
Proved by `rfl`, burnish's defaults equations said nothing about the
default where the longer function was cut off.

- Instead: the equations are proved by `rw` with the shorter function's
  definition, which leaves its translated call on the left and closes
  only by reducible `rfl`, which does not unfold the cutoff.
- Would help: a cutoff as an `opaque` constant, or one taking its
  arguments into an uninterpreted function, so such a statement is
  false where it is false.

## A guard's success arrives as `guardPassed`, with no lemma to take it apart

`Burnish.UnionFind.find/2` recurses only on a parent that is a smaller
non-negative integer, which the clause's guard checks.
`Lynx.Except.guard_wf` rewrites a guard to an `if` before Lean checks
termination, so a `decreasing_by` sees that the guard passed, but as
`guardPassed (andAlso …) = true`. Lynx's lemmas about guards, such as
`andAlso_eq_true`, are stated over `= .ok (.atom "true")`. Nothing links
the two, so the proof starts with a lemma of its own:

```lean
have bridge : ∀ c : Except Lynx.Exception Lynx.Term,
    Lynx.Except.guardPassed c = true → c = .ok (.atom "true") := by
  intro c h
  unfold Lynx.Except.guardPassed at h
  split at h
  · simp_all
  · contradiction
```

- Hit in: `test/laws/union_find_test.exs`, which proves `find/2`
  terminates by hand under `partial_fixpoint`. A `termination_by` on
  the id, `(0, n)` for an integer `n` and `(1, 0)` otherwise (a parent
  below an id that is no integer may be any integer), works with the
  lemma above at Lynx `2c7da11`.
- Would help: `guardPassed c = true ↔ c = .ok Term.true` in Lynx, so a
  guard's hypothesis takes apart as its operators do.

## Smaller frictions

- No Mathlib: `by_contra`, `tauto` and `Nat.strong_induction_on` are
  missing, so proofs spell out `by_cases`, reorder disjunctions by hand
  and use core's `Nat.strongRecOn`. A list of core's equivalents would
  help.
- `Term` has no `DecidableEq`, so a statement like "`find/2` gives `ra`
  where it gave `rb`" needs `open Classical` for its `if`.
- `requires` hypotheses say `= .ok Term.true`, but Lynx's simp lemmas,
  such as `andAlso_eq_true`, are stated over `.ok (.atom "true")`.
  `Term.true` is `@[simp]`, so plain `simp` unfolds it and the lemmas
  fire; `simp only [andAlso_eq_true]` and `rw` do not unfold it, so
  they need `Term.true` in their list. A docstring on `Term.true` could
  say so.
- Lynx states that only an atom is equal to itself, under both `==`
  and `===` (`compare_eq_atom`, `compareExact_eq_atom`, `@[simp]`). For
  bitstrings it states the pieces: only a bitstring is exactly equal to
  one (`bitstring_compareExact_eq`), and two binaries are equal, under
  either, when their bytes are (`binary_compareExact_eq`,
  `binary_compare_eq`). The atom's form for any bitstring, which a
  `case` clause on a string needs, is the atom's proof plus
  `Bitstring.eq_of_toBits_eq`; burnish states it in `test/laws/terms`.
- `is_binary/1` matches on a bitstring's last bits being `0`, a match
  `simp` cannot reduce after `cases` on a term. Each proof that cases
  on a value meets a bitstring goal stuck on that match and needs a
  `split`. A lemma `is_binary x = .ok true → ∃ b v, x = .bitstring b 0
  v` (burnish's `binary_of`) would let proofs case on that instead.
- An `orElse` of two guards (`is_atom(a) or is_binary(a)`) is a
  computation the clause-splitting tactics cannot split, under binders
  where `rw` cannot reach. Stating its value as a plain function
  (`atomOrBinary`) and rewriting with `simp only` lets the clause
  tactics go on.
- `rescue` translates through `Exception.normalize/3`, which reaches
  `Inspect` and the `Enumerable` cycle, so a law that only asks whether
  something raised writes `catch :error, _` instead.
- `function_exported/3` and `module_loaded/1` answer only for modules a
  law declares, and `:code.ensure_loaded/1` has no model, so no law can
  say that `function_exported?/3` or `Code.ensure_loaded?/1` returns a
  boolean whatever the module. A model that answered some boolean for
  any other module (an unknown, not a fixed one) would let a law say
  exactly that and no more.
- A function with an accumulator, like `Core.names/2`, gets a
  functional induction principle whose hypotheses fix the accumulator
  each recursive call receives, and come in the order the calls run
  (`names(ph, names(pt, acc))` gives the hypothesis for `pt` first).
  A lemma about any accumulator needs a statement quantified over it
  inside the motive, proved by induction on a fixed one
  (`names_acc_aux`).
- `list_to_tuple/1` raises, as the BEAM does, on a list too long for a
  tuple, so a proof that rebuilding a tuple pattern gives back the
  tuple matched needs a bound on its elements. The checker counts them
  (`elements/1`) and accepts at most 255. The model is right; the cost
  lands on whoever builds a tuple from a list.
- Inside `first | ... | ...`, a `rcases` or `have` whose term fails to
  elaborate logs the error, stands in `sorry` and succeeds, so `first`
  commits to it and the proof fails there. `refine (fun h => ?_)
  (lemma args)` fails as a tactic and lets `first` try the next
  alternative.
- `simp_all` does not discharge a conditional simp lemma's hypothesis
  from the context (`matches_cons_false`, which needs the clause not to
  match), so the proofs over `matches?/1`'s clause lists apply such
  lemmas in an explicit loop instead.
- A private helper that calls back into a recursive function makes the
  two mutually recursive. Each needs its own termination hint, and
  Lean's functional induction then wants a motive per function, which
  `induction ... using` cannot take, so every proof by induction on the
  first breaks. `Burnish.Lower` passes the recursive call's result to a
  helper instead (`scope(lower(t), t)`), so the helper does not recurse.

## Floats cannot be evaluated outside Lynx

`Lynx.Term.FiniteFloat.add`, `sub`, `mul` and `div` are `@[no_expose]`,
so the kernel cannot unfold them from another module: neither `rfl` nor
`cbv` evaluates `-0.0 + 0` to `0.0`, even on constants, and Lynx
exports no lemmas about adding or subtracting zero.

- Hit in: the plain-Elixir rules group (since removed), the
  counterexamples showing `x + 0 → x` and `x - x → 0` wrong on floats.
- Instead: the counterexamples are comments, checked on the BEAM.
- Would help: exposed float operations, or a `cbv` simproc that
  evaluates them on literals, plus lemmas such as `x + 0.0 = x` for
  `x ≠ -0.0` and `x - x = 0.0`.

## A model that exhausts on a case the real function handles

`MapSet.member?/2` calls `:sets.is_element/2`, which Lynx models for
version 2 sets (maps) only: on anything else it exhausts ("version 1
sets are not modeled"), where the real function answers or raises. A
law that `MapSet.member?/2` returns a boolean or raises, whatever its
arguments, quantifies over those too, so it cannot be proved, and
`Burnish.Core.returns_boolean?/1` leaves the function out.

- Hit in: `test/laws/calls_test.exs`, the boolean laws.
- Would help: a model of version 1 sets, or one that raises `badarg`
  on a term that is no set, as the real `is_element/2` does on a term
  of neither kind.

`String.contains?/2` meets the same: it translates, but on a pattern
`:binary.compile_pattern/1` made (`{:bm, ref}` or `{:ac, ref}`) the
model of `:binary.match/2` exhausts, where the real one answers. The
law that it returns a boolean holds only of patterns that are not
compiled, so the function stays out.

## Facts about what a function returns are proved by hand

To show the checker never raises, every side condition must be shown
to return a boolean, since `and` raises on anything else: `integer?/1`
and `total?/1` each need an induction of their own (`integer_bool`,
`total_bool`), though the type of both is plainly `boolean()`.

- Would help: Lynx proving a translated function's results lie in the
  shape its clauses return (here, `true` or `false`), or checking a
  `@spec` of literal returns.

## Laws cannot quantify inside their hypotheses

A law's `requires:` is an Elixir boolean over the law's arguments, so a
hypothesis that quantifies, such as "`a` and `b` evaluate alike in every
environment" for a congruence theorem, cannot be a law. It becomes a
standalone theorem in the postlude, which the law runner checks but does
not report as a law.

- Would help: laws with Lean-stated hypotheses, or reporting a
  postlude's theorems beside the laws.

## Threading a state shows its plumbing in every proof

`Burnish.Core.eval/3` threads a state: each compound form evaluates an
operand, matches `{{:ok, value}, state}` to go on and passes anything
else (a raise) back untouched. Lynx translates each such `case` to its
own `bind` and `match` on the whole tuple. The translation has no notion
that the forms share one shape, and a proof about any of them takes the
nested matches apart again.

- Instead: every form restated by hand through an `andThen`
  combinator (`eval_not`, `eval_and`, ... in
  `test/laws/semantics/Semantics/Core.lean`), with lemmas for it
  (`andThen_congr`, `andThen_self`, `andThen_assoc`, `andThen_ok_R`).
  Each `eval_*` lemma is proved once, and later proofs rewrite with
  those rather than unfolding `eval/3`, so the rule proofs read as the
  rules do.
- Would help: Lynx recognising a `case` that passes every other value
  through unchanged as a monadic bind, or a way to declare a result
  shape as a monad so the translation uses it.

## A modelled module has no functions to relate

Lynx models `GenServer` rather than translating it: a call to
`GenServer.start_link/2` must name a module known at compile time, and
translates to the model's own step, not to a Lean function
`«start_link/2»`. So the equation "`GenServer.start_link/2` is
`GenServer.start_link/3` with `[]`" cannot be stated, though the
standard library declares the default as any other.

- Hit in: `test/laws/defaults_test.exs`; `GenServer.start/3` and
  `GenServer.start_link/3` are left out of `Burnish.Defaults`.
- Would help: the model's entry points translated as functions too,
  each the call of the next with its default, as the source has them.

## A mutual pair that passes a computed value has no induction principle

`Burnish.Positions.positions/2` hands a call to `call/3` as
`call(class(form), form, args)`. The translation binds `class(form)`
with `let` and passes it on, and Lean fails to derive
`«positions/1».induct` ("Cannot derive functional induction principle
(please report this issue)": the motive still depends on the bound
value). The equations themselves are fine. The pair also needs
lexicographic termination hints, `(sizeOf _0, 0)` and `(sizeOf _2, 1)`,
as `call/3` passes its `args` on unchanged.

- Hit in: `test/laws/positions/PositionsLaws/Proofs.lean`.
- Instead: induction on a bound on `sizeOf` (`positions_every`), with
  each function unfolded by its `eq_def` and the helper's cases proved
  as a lemma given the bound.
- Upstream: the trigger is Lynx's applied lambda around a `match` whose
  branch recurses under `>>=` (leanprover/lean4#15749, reported by José;
  no mutual recursion needed). Fixed by leanprover/lean4#16589, merged
  after v4.37.0-rc2, so Lynx's v4.36.0 toolchain still hits it.

## Overlapping clauses outgrow the budget for stating equations

`reuse/2` in `Burnish.Lower` matches a core term against the AST it came
from, one clause per pair of forms. Two more clauses for an `if` whose
new `else` is `nil`, overlapping the two-branch `if` clause, made Lean
time out stating the function's equations (a `whnf` timeout at the
default heartbeats; raising `maxHeartbeats` on the theorem did not
help, as the equations are generated apart from it). The same decision
as a `case` in one clause's body goes through. Lean then splits that
clause into three equations, so the equation numbers (`eq_10` to
`eq_12`) drift from the functional-induction case numbers (`case10`),
and every later case is proved by an equation two higher.

The same happens for a clause that overlaps only the catch-all, with a
deep pattern (a `cond` of two clauses): the catch-all's equation
carries every earlier pattern, negated, as a premise. For the same
reason `and`, `or` and `not` have no clauses of their own beside those
for `&&`, `||` and `!`: the existing clauses match any operator and
decide in their body which one the original used.

- Instead: one clause, deciding in its body, with the proof splitting
  the case by `by_cases` on the patterns the equations split on; or,
  for a form of its own, a small function in front of `reuse/2` that
  hands everything else on to it.
- Would help: equation lemmas for overlapping patterns at a cost that
  grows with the clauses, not their interactions; or lemmas named by
  clause rather than by position.

`lower/1` met it again with the clauses for `case` and `with`: the
proofs that it returns and keeps terms canonical, and the lowering law,
now take 4,000,000 heartbeats where the other proofs set 800,000,
though no clause is harder than an `if`'s.

## One match over many two-argument clauses outgrows Lean's budget

`Burnish.Check.rewrite/2` had one clause per rule, each matching the
rule's name and its pattern. At twenty-two rules, `unfold; split` on
the translation ran out of heartbeats elaborating the match: the
patterns overlap in the second argument, and Lean compiles them into
one decision tree.

The positions law's spec, `evaluated?/2`, hit the same: some twenty
clauses over a term and a path, one per form's row of the table, timed
out stating its equations even with literal atoms.

- Instead: `rewrite/2` dispatches on the rule's name to one function
  per rule (`add_zero/1`, …), each a pattern and a catch-all, and each
  rule's proof is a theorem of its own (`add_zero_spec`). A new rule
  costs its own proof, not a longer elaboration of all of them.
  `evaluated?/2` is split into `evaluated?/2`, which matches the term's
  shape, and `argument?/4`, which matches the form's class from
  `Positions.class/1`; each match is small and the equations come at
  once.

## A guard that falls through stops Lean generating equations

`lower/1`'s variable clause is `{name, _, context} when is_atom(context)`,
whose pattern overlaps the operator clauses after it. Lynx encodes the
guard's failure as a call to the remaining clauses, and Lean then fails
to generate `«lower/1».eq_def` for the structural definition ("failed to
generate equational theorem … no progress at goal"), so the function
cannot be unfolded at all.

The same happened in `Burnish.Positions.positions/2`, whose clauses
`{def, _, [_, body]} when def in @defs` came before literal ones such as
`{:quote, _, _}`, and in `Lower.pattern/1`, whose variable clause
`{name, _, nil} when is_atom(name)` overlaps the literal clause after
it. `pattern/1` decides in the clause's body instead, and its `_` is a
clause of its own with a literal pattern.

- Instead: `termination_suffix &Lower.lower/1, ~LEAN"termination_by
  sizeOf _0"`. Lean proves well-founded definitions' equations from
  `WellFounded.fix_eq`, which always works, and the decreasing proofs
  went through unaided. In `positions/2`, mutually recursive with a
  helper, clauses with literal atoms were cheaper, written once with
  `for form <- @defs do def positions({unquote(form), ...})`.
- Would help: emitting `termination_by sizeOf` whenever a function has
  a guarded clause whose pattern overlaps a later one.

A spike (local branch `spike/lower-unguarded`) took the guard out of
`lower/1` instead: the variable, `with` and `{}` clauses decide in their
bodies, after every operator clause. Lean then states the equations
without the `termination_by`, one per clause, and the induction
principle has a case per clause rather than two. `lower_returns`
becomes one tactic per clause, its own equation (`lower_eq`), but the
spike stopped short of `lower_canonical`: on the clauses that lower a
part under `scope/2`, the cases' induction hypotheses are lost before
`scope_canonical` can use them. What it met:

- The principle and equations take about a minute and more than
  Lean's default heartbeats to generate. They are generated on first
  use, under that proof's `set_option maxHeartbeats`, so a proof that
  sets less than its group starves them, and the error is "Unknown
  constant `«lower/1».eq_36`".
- The catch-alls' equations carry the patterns they missed: 25 for the
  last three-element clause, 33 for the last clause.
- A nested `case` on the form inside the catch-all splits its equation
  in three while the induction keeps one case, so the case needs more
  than one equation; `with` and `{}` as clauses of their own keep the
  two one-to-one.
- A tactic macro that names `«lower/1».eq_N` resolves the name where
  the macro is defined, before Lean has generated it: the macro needs
  `set_option hygiene false`.

## Unfolding the whole definition leaves matches `dsimp` cannot reduce

After `rw [«reuse/2».eq_def]` on a call whose arguments match a known
clause, neither `dsimp` nor `simp only` reduces the generated `match`
(two discriminants with `@` aliases in the patterns).

- Instead: the per-clause equations `«reuse/2».eq_1` to `eq_9` rewrite
  directly. The catch-all clause's `eq_10` takes the "no earlier clause
  matched" facts as premises, which the functional induction principle
  already supplies.
- Would help: documenting `eq_N` as the way into a clause, and naming
  them after the clause's source line.

## A function's catch-all clause costs a case per other clause

Lean's functional induction gives a catch-all clause one hypothesis per
earlier clause, each saying the arguments do not match it. Re-splitting
the match and refuting each arm by hand (`exact (n3 _ _ rfl).elim` for
each) is quadratic in the clauses, and `simp_all` on the hypotheses
times out at the default heartbeats for `total?/1`'s eleven clauses.

- Hit in: every `case…` for a catch-all in burnish's proofs.
- Instead: the catch-all's own equation, `rw [«total?/1».eq_16 _ n1
  … n15]`, which takes those hypotheses as premises. They can come in
  another order than the case's (`match/3`'s `eq_6` takes `n5` before
  `n4`).
- Would help: naming the premises after the clauses they exclude.

## `and` in a `case` subject leaves a match Lean's `split` cannot reach

`case a === x and b === y do true -> ...; false -> ... end` translates
to a match on `Lynx.Except.andAlso`, whose own match on the `if` that
`=:=/2` gives is inside the subject. `split` takes the outer match on
the `Except` first, `split_ifs` needs Mathlib, and `simp` with a
hypothesis `compareExact … = .eq` stated by hand does not rewrite the
goal's `if`.

- Instead: the comparisons in a helper whose returning is already
  proved (`kept/3`), or one `===` per `case`.

## A cutoff cannot cover a call into a module that does not exist

Lynx loaded a callee's module before it looked at the cutoffs, so a
call into a module the system lacks failed with "unknown module" even
when the group cut the module off. Elixir 1.20 has no `Dict`, but
`Enum.group_by/3` keeps a deprecated clause that calls `Dict.update/4`,
so no law could reach `Enum.group_by/3` at all.

- Hit in: `test/laws/grouped_test.exs`.
- Fixed in the fork burnish depends on (quinnwilton/lynx,
  `fix/beam-box/cutoff-unloaded`): such a call is cut off when the
  module or the function is. `cutoff Dict` still refuses a module that
  doesn't exist, as it checks for typos, so the group writes
  `cutoff &:Dict.update/4`.

## `split` reduces one match on a value and leaves its twin

Both sides of the reversed laws branch on the same truthiness test,
`Term.isMember v [false, nil]`. `split` cases on the first match it
finds and reduces it, but leaves the same match on the other side of
the equation unreduced, and `rfl` then fails between a branch and a
match.

- Instead: generalize the shared subject and case on it once, closing
  each case on both sides together (the `picked` tactic in
  `test/laws/reversed`).
- Would help: a lemma per translated `if` that states it as a Lean
  `if` on `truthy v`, so both sides rewrite the same way.

## Two translations of one fold

Lynx inlines `Enum.reduce/3`'s list fold into each function that calls
it under a name of its own (`-frequencies/1-lists^foldl/2-/3`,
`-frequencies_by/2-...`, `-group_by/3-...`), so each needs its own
lemma that it is the model's fold, with the same proof.

- Instead: one model (`count`, `steps`) and a short lemma per
  translation.
- Would help: the fold translated once and called, or a lemma Lynx
  emits relating each copy to the one model.

