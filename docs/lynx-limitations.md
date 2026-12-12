# Lynx limitations met while building burnish

What got in the way of proving burnish (and roux) with Lynx, at Lynx
`fc77a1e`. Each entry says what we hit, where, what we did instead, and
what would help upstream.

## Floats cannot be evaluated outside Lynx

`Lynx.Term.FiniteFloat.add`, `sub`, `mul` and `div` are `@[no_expose]`,
so the kernel cannot unfold them from another module: neither `rfl` nor
`cbv` evaluates `-0.0 + 0` to `0.0`, even on constants, and Lynx
exports no lemmas about adding or subtracting zero.

- Hit in: the plain-Elixir rules group (since removed, its rules proved
  over the core by the checker's theorems), the counterexamples
  showing `x + 0 → x` and `x - x → 0` wrong on floats.
- Instead: the counterexamples are comments, checked on the BEAM.
- Would help: exposed float operations, or a `cbv` simproc that
  evaluates them on literals, plus lemmas such as `x + 0.0 = x` for
  `x ≠ -0.0` and `x - x = 0.0`.

## `Except Exception Term` has no decidable equality

`decide` cannot settle a goal like `lhs x ≠ .error .exhausted` or compare
two outcomes; only `rfl` (kernel evaluation) and `simp` can.

- Would help: a `DecidableEq` instance for `Lynx.Exception`.

## `#eval` in a postlude fails under the module system

`#eval «f/1» (.float ⟨true, 0, 0⟩)` in a postlude's `Proofs.lean` fails
with "Invalid `meta` definition `_eval`, `Term.float` is not accessible
here; consider adding `public meta import Lynx.Term.DataTypes`".
Evaluating a translated function is the quickest way to see why a proof
fails.

- Would help: postludes importing what `#eval` needs, or documenting
  the import.

## Guard lists translate to nested fall-through lambdas

A clause like `def f({tag, a, b}) when tag in [:add, :sub]` becomes a
`Lynx.Except.guard` over `isMember` inside `lynxBody`/`lynxNext`
lambdas, which `split` cannot take apart. One clause per literal
(`def f({:add, a, b})`) becomes a plain match arm, and Lean's
functional induction then gives one case per clause.

- Hit in: `Burnish.Core`, rewritten to literal clauses for the proofs.
- Would help: translating membership guards over literal lists into
  match arms, or split lemmas for the guard shape.

## Only functions a law reaches are translated

A theorem about `Burnish.Core.replace/3` that no law's statement calls
cannot be written, as `replace/3` is not in the translation. We add an
anchor law (`replace_root`) whose only purpose is to reach it.

- Would help: a way to ask for a function's translation in a laws
  group, as `dynamic` does for dynamic calls.

## Laws cannot quantify inside their hypotheses

A law's `requires:` is an Elixir boolean over the law's arguments, so a
hypothesis that quantifies, such as "`a` and `b` evaluate alike in every
environment" for a congruence theorem, cannot be a law. It becomes a
standalone theorem in the postlude, which the law runner checks but does
not report as a law.

- Would help: laws with Lean-stated hypotheses, or reporting a
  postlude's theorems beside the laws.

## Concurrent exploration outgrows memory with process-modelled tables

(roux) Two or three processes sharing an ETS table modelled as a process
explore past 30 GB, in the kernel or with `trust: :native`: each table
call is a send and a receive each way, four steps of a run. roux's
dedup laws for exclusion and a failed claimant run only on request.

- Would help: modelled ETS (in progress), `:atomics` and
  `:persistent_term`; symmetry reduction for identical processes in
  plain `law`s, as `server_law` has; a configuration budget that fails
  fast instead of exhausting memory; parallel exploration.

## Catching an exception obliges a proof that none is `exhausted`

`try`/`catch` translates to `Lynx.Except.tryWith`, which lets the
`exhausted` pseudo-exception through uncaught. So a law that compares
outcomes, like `outcome(lhs) === outcome(rhs)`, holds only once each
side is shown never to exhaust, which for a structurally recursive
function such as `Burnish.Core.eval/3` is true but needs an induction
of its own, through every operator and library call it makes.

- Hit in: `test/laws/sides/Sides.lean` (`same_of_eq`) and
  `test/laws/semantics/Semantics/Core.lean` (`eval_nx`).
- Would help: Lynx proving, for each translated function that neither
  is cut off nor has a termination suffix, that it never returns
  `.error .exhausted`, and exporting the lemma.

## A law cannot speak of what translated code computes through `===`

On the BEAM every term is canonical; in Lean a value a translated
function computes is not known to be, so `===` on it is not equality.
A law's own arguments come with canonicity hypotheses, but a value the
code under test builds does not.

- Hit in: `test/laws/check_test.exs`. The natural law, "what
  `Rewrite.rewrite/2` returns lowers to a term that evaluates as the
  original's", needs the AST `raise_like/2` built to be canonical, which
  would take a canonicity proof through every clause of the raising
  code.
- Instead: two laws. `valid_sound` quantifies over the printed AST, so
  it is a canonical argument, and `rewrite_valid` says `rewrite/2`
  returns only what the validator accepts, which needs no canonicity.
  `lower_canonical` proves it for `lower/1` by hand.
- Would help: Lynx proving, and exporting, that each translated function
  maps canonical arguments to a canonical result.

## `===` is not Lean's equality, so canonicity must be carried by hand

A rule whose side condition compares terms (`if_same`: `t === e`) gets
`«=:=/2» t e = .ok true`, which does not make `t` and `e` the same Lean
term: two maps can hold their keys in different orders. Lynx's
`Term.eq_of_canonical` bridges the two for canonical terms, and a law's
inputs come with `Canonical` hypotheses, but every term built while the
code runs must be shown canonical by hand: here, every subterm `at/2`
finds, every term `replace/3` builds, and every rewrite's result, at
every step the checker takes.

- Hit in: `test/laws/check/CheckLaws/Proofs.lean`.
- Instead: `canonical_tuple_iff` (a tuple is canonical exactly when its
  elements are) as a simp lemma, and canonicity in each lemma's
  conclusion.
- Would help: `canonical_tuple_iff`, `canonical_atom` and the like in
  Lynx as simp lemmas; better, Lynx proving that a translated function
  given canonical arguments returns a canonical term when it builds no
  map, which covers most code over tuples and lists.

## Facts about what a function returns are proved by hand

To show the checker never raises, every side condition must be shown
to return a boolean, since `and` raises on anything else: `integer?/1`
and `total?/1` each need an induction of their own (`integer_bool`,
`total_bool`), though the type of both is plainly `boolean()`.

- Would help: Lynx proving a translated function's results lie in the
  shape its clauses return (here, `true` or `false`), or checking a
  `@spec` of literal returns.

## A function's catch-all clause costs a case per other clause

Lean's functional induction gives a catch-all clause one hypothesis per
earlier clause, each saying the arguments do not match it. Closing that
case means re-splitting the match and refuting each arm by hand
(`exact (n3 _ _ rfl).elim` for each), as `simp_all` on the hypotheses
times out at the default heartbeats for `total?/1`'s eleven clauses.

- Hit in: every `case…` for a catch-all in burnish's proofs.
- Would help: an equation lemma Lynx emits for the catch-all, or a
  tactic that closes these arms.

## A guard that makes recursion terminate is invisible to Lean

`Burnish.UnionFind.find/2` recurses only on a parent that is a smaller
non-negative integer, checked in the clause's guard, so the id is a
decreasing measure. Lean still fails to show termination: the guard is
translated to `Lynx.Except.guard (...) (fun _ => «find/2» ...)`, so the
recursive call's context carries no hypothesis that the guard held, and
no `termination_by`/`decreasing_by` suffix can use it.

- Hit in: `test/laws/union_find_test.exs`.
- Instead: `partial_fixpoint`, and termination proved as a theorem by
  strong induction on the id, unfolding the fixpoint's equation.
- Would help: guards translated so their success is a hypothesis in the
  body (`if h : … then`, or `match h : …`), which would let a
  `termination_by` suffix name the measure the code already checks.

## Smaller frictions

- No Mathlib: `by_contra`, `tauto` and `Nat.strong_induction_on` are not
  there, so proofs spell out `by_cases`, reorder disjunctions by hand and
  use core's `Nat.strongRecOn`. A short list of what core offers instead
  would save the search.
- `Term` has no `DecidableEq`, so a statement like "`find/2` gives `ra`
  where it gave `rb`" needs `open Classical` for its `if`.
- `requires` hypotheses say `= .ok Term.true`, but Lynx's simp lemmas,
  such as `andAlso_eq_true`, are stated over `.ok (.atom "true")`.
  `Term.true` is itself `@[simp]`, so plain `simp` unfolds it and the
  lemmas fire; `simp only [andAlso_eq_true]` and `rw` do not unfold it,
  so they need `Term.true` in their list. Nothing on `Term.true` says
  so; a docstring would.
- `split` on a match over a function's own variables can leave the goal
  in those variables and introduce pattern variables that are copies
  with no equation to them; `rename_i` then names the copies, and the
  proof must use the originals.
- Lynx states that only an atom is equal to itself, under both `==`
  and `===` (`compare_eq_atom`, `compareExact_eq_atom`, `@[simp]`), but
  not the same for a bitstring, though every bitstring is canonical and
  the proof is the atom's plus `Bitstring.eq_of_toBits_eq`. Burnish
  proves both in `test/laws/terms`, for a `case` clause on a string.
- `is_binary/1` matches on a bitstring's last bits being `0`, a match
  `simp` cannot reduce after `cases` on a term: each proof that cases
  on a value meets a bitstring goal stuck on that match and needs a
  `split`. A lemma `is_binary x = .ok true → ∃ b v, x = .bitstring b 0
  v` (burnish's `binary_of`) would let proofs case on that instead.
- An `orElse` of two guards (`is_atom(a) or is_binary(a)`) is a
  computation the tactics that split a function's clauses cannot
  split, under binders where `rw` cannot reach. Stating its value as a
  plain function (`atomOrBinary`) and rewriting with `simp only` let
  the clause tactics go on.
- `rescue` translates through `Exception.normalize/3`, which reaches
  `Inspect` and the `Enumerable` cycle, so a law that only asks whether
  something raised writes `catch :error, _` instead.
- `function_exported/3` and `module_loaded/1` answer only for modules a
  law declares, and `:code.ensure_loaded/1` has no model, so no law can
  say that `function_exported?/3` or `Code.ensure_loaded?/1` returns a
  boolean whatever the module. A model that answered some boolean for
  any other module (an unknown, not a fixed one) would let a law say
  exactly that and no more.
- A private helper that calls back into a recursive function makes the
  two mutually recursive: each needs its own termination hint, and
  Lean's functional induction then wants a motive per function, which
  `induction ... using` cannot take, so every proof by induction on the
  first breaks. `Burnish.Lower` passes the recursive call's result to a
  helper instead (`scope(lower(t), t)`), so the helper does not recurse.
- Lynx reports a warning's column counting from 1, where Lean counts
  from 0, which matters to a script that edits by column.
- A law whose proof passes deletes its `tmp/` translation, so reading
  the Lean a function became means making a law fail first, as with a
  `sorry`. A flag to keep it would help.

## `Enum` on an arbitrary enumerable does not translate

A law that reaches `Enum.reduce/3` (here, through
`Burnish.EGraph.explain/3`) fails before Lean starts: "cyclic module call
to Enum.reduce/3 (… -> Enum -> Enumerable -> Enumerable.File.Stream ->
Enum)". Protocol dispatch brings in every `Enumerable` implementation,
and `File.Stream`'s calls back into `Enum`.

- Hit in: `test/laws/e_graph_test.exs`.
- Instead: code a law reaches recurses over lists itself, or calls
  `:lists`; the e-graph's search is untrusted, so only the parts worth a
  law are written that way.
- Would help: dispatching on the argument's type where it is known (a
  list, a map), or translating protocol implementations only as a law
  reaches them.

## A law's name is also a function name

`law add_term(term)` defines `add_term/1` in the test module, so a
helper of the same name, written for the law to call, is silently
shadowed: the compiler warns that the law's clause "cannot match", and
Lynx then translates the wrong function.

- Would help: law functions under a name no helper can take, or an
  error when a law's name is already defined.

## A closure argument lifts a function to the `apply` level

`Burnish.EGraph.term/2` maps over a node's children with
`map_children(node, &term(g, &1))`. The closure is always the same local
function, but passing it makes `term/2` (and every law that reaches it)
take Lynx's dispatcher and a depth bound, so its law is stated as "for
some bound, at every depth past it", and proofs go through
`Lynx.apply`.

- Would help: specialising a higher-order local function to the closure
  it is always given, as the compiler might inline it.

## `map[key]` reaches the same cycle through exceptions

`@ops[op]`, a lookup in a module attribute's literal map, compiles to
`Access.get/2`, whose error path normalizes an exception and so calls
`inspect/1`: "cyclic module call to Enum.reduce/3 (… -> Access ->
Exception -> ErlangError -> Kernel -> Inspect.Opts -> Inspect ->
Inspect.Any -> Enum -> Enumerable -> Enumerable.File.Stream -> Enum)".
`Keyword.get/3` and `Enum.map/2` fail the same way.

- Hit in: `Burnish.Lower`, the first time a law reached it; and
  `is_struct/2` and `is_exception/2`, whose expansions raise
  `ArgumentError` for a name that is not an atom, so no law proves they
  return a boolean and `Burnish.Core.returns_boolean?/1` leaves them
  out.
- Instead: one clause per operator, and `:lists.keyfind/3` or a
  recursive helper where a keyword list is searched.
- Would help: a model of `Access.get/2` on maps and keyword lists, or
  translating exception normalization only on the path that raises.

## `with ... else` makes a function take the dispatcher

Elixir compiles a `with` that has an `else` into a local fun for the
`else` clauses. Lynx translates the fun as a function value, so the
function (here `Burnish.Lower.lower/1`) takes Lynx's dispatcher, like a
function handed a closure, though nothing in the source is higher-order.

- Instead: `case` around a `with` that has no `else`.
- Would help: inlining the compiler's `with`/`else` fun, which is only
  ever applied in place.

## Helper functions break structural recursion

`lower({:+, _, [a, b]})` calling `op(:add, a, b)`, which calls
`lower(a)` and `lower(b)`, is mutual recursion Lean cannot show
structural: "failed to eliminate recursive application «op/3» …".
Inlining the helper into each clause makes it structural, at the cost
of repeating it per operator.

- Would help: inlining small non-recursive helpers before translation,
  or a default `termination_by sizeOf` measure for a cycle whose calls
  pass subterms of the original argument.

## A guard that falls through stops Lean generating equations

`lower/1`'s variable clause is `{name, _, context} when is_atom(context)`,
whose pattern overlaps the operator clauses after it. Lynx encodes the
guard's failure as a call to the remaining clauses, and Lean then fails
to generate `«lower/1».eq_def` for the structural definition ("failed to
generate equational theorem … no progress at goal"), so the function
cannot be unfolded at all.

- Instead: `termination_suffix &Lower.lower/1, ~LEAN"termination_by
  sizeOf _0"`. Lean proves well-founded definitions' equations from
  `WellFounded.fix_eq`, which always works, and the decreasing proofs
  went through unaided.
It happened again in `Burnish.Positions.positions/1`, whose clauses
`{def, _, [_, body]} when def in @defs` came before literal ones such as
`{:quote, _, _}`. There the function is mutually recursive with a
helper, and the cheaper fix was clauses with literal atoms, written once
with `for form <- @defs do def positions({unquote(form), ...})`.

- Would help: emitting `termination_by sizeOf` whenever a function has
  a guarded clause whose pattern overlaps a later one.

## Unfolding the whole definition leaves matches `dsimp` cannot reduce

After `rw [«reuse/2».eq_def]` on a call whose arguments match a known
clause, neither `dsimp` nor `simp only` reduces the generated `match`
(two discriminants with `@` aliases in the patterns). The per-clause
equations `«reuse/2».eq_1` to `eq_9` rewrite directly, and the catch-all
clause's `eq_10` takes the "no earlier clause matched" facts as
premises, which the functional induction principle already supplies.

- Would help: documenting `eq_N` as the way into a clause, and naming
  them after the clause's source line.

## `===` on tuples has no congruence lemma

The ensures `lower(x) === {:ok, expr}`, after the code had checked
`result_expr === expr` for `{:ok, result_expr} = lower(x)`, needs
`{:ok, a} =:= {:ok, b}` to follow from `a =:= b`. Lynx has
`compareExact_step` but no lemma for tuples elementwise, and
`eq_of_canonical` needs canonicity of a term the code computed.

- Instead: the code compares exactly what the law states
  (`if lower(candidate) === {:ok, expr}`), and the proof reuses the
  code's own test.
- Would help: `compareExact` lemmas for tuples and lists by elements.

## The fall-through encoding resists general lemmas

Lynx wraps clauses that fall through as
`(fun {v} body next => body next) (fun next => …) (fun _ => …)`. A lemma
stated over that shape ("if every branch returns, the whole returns")
does not unify with the generated term, so each use beta-reduces first
(`dsimp only`) and splits by hand; `split` on the remainder then gives
equations between tuples (`injections`, twice, then `subst_vars`) where
the input was already destructured.

- Would help: a named combinator (`Lynx.Except.fallthrough body next`)
  with `@[simp]` equations, so lemmas can be stated about it.

## `String` does not translate, so no rule about a string call is checked

A rule over `String.starts_with?/2` fails before Lean starts: "cyclic
module call to Enum.reduce/3 (… -> String -> Enum -> Enumerable ->
Enumerable.File.Stream -> Enum)". The same cycle as `Enum` and `Access`,
reached through a module that every Elixir program calls. `Map` and
`Keyword` translate (`is_map_key/2`, `:lists.keymember/3`), so rules
about their predicates are proved (`test/laws/calls_test.exs`).

- Would help: Lean models for `String`'s predicates, as for `:maps`.

## `rw` with a function picks an equation whose premise is unprovable

Rewriting `:lists.keyfind/3` on a cons cell with `rw [«keyfind/3»]`
chose the equation for a head that is not a tuple, leaving the goal
`∀ elements, h = .tuple elements → False` for an arbitrary `h`. Rewriting
with `«keyfind/3».eq_def` and splitting on the matches works.

- Instead: `rw [f.eq_def]`, then `repeat' split`.

## No guard says "proper list", so a law needs its own predicate

`length(xs) == 0 → xs == []` holds only for proper lists: `length/1`
raises on `[1 | 2]`, where `xs == []` is false. `is_list/1` admits both,
so the law states its premise with a recursive `proper_list?/1` written
in the test, and proves it with that function's induction principle.
Lynx's `Term.properList?` exists in Lean but has no Elixir name.

- Would help: a translatable "proper list" test, or a lemma linking
  `is_list/1` plus a successful `length/1` to `properList?`.

## One match over many two-argument clauses outgrows Lean's budget

`Burnish.Check.rewrite/2` had one clause per rule, each matching the
rule's name and its pattern. With twenty-two rules, `unfold; split` on
the translation ran out of heartbeats elaborating the match: the
patterns overlap in the second argument, and Lean compiles them into
one decision tree.

- Instead: `rewrite/2` dispatches on the rule's name to one function
  per rule (`add_zero/1`, …), each a pattern and a catch-all, and each
  rule's proof is a theorem of its own (`add_zero_spec`). Adding a rule
  now costs its own proof, not a longer elaboration of all of them.

It happened again in the positions law's spec, `evaluated?/2`: some
twenty clauses over a term and a path, each form's row of the table a
clause, timed out stating its equations even with literal atoms. Split
into `evaluated?/2`, which matches the term's shape, and `argument?/4`,
which matches the form's class from `Positions.class/1`, each match is
small and the equations come at once.

## A shared postlude can only name what every group translates

Lynx translates the functions a group's laws reach, so a postlude
shared by two groups cannot mention a function only one of them uses:
`boolean_spec` in `test/laws/semantics` failed in the core group,
whose laws never call `boolean?/1`, with "unknown identifier".

- Instead: a lemma lives with the one group that uses it.
- Would help: a way to ask a group to translate a module whole.

## Threading a state shows its plumbing in every proof

`Burnish.Core.eval/3` threads a state: each compound form evaluates an
operand, matches `{{:ok, value}, state}` to go on and passes anything
else (a raise) back untouched. Lynx translates each such `case` to its
own `bind` and `match` on the whole tuple, so the translation has no
notion that the forms share one shape, and a proof about any of them
takes the nested matches apart again. Porting the checker's rule proofs
from a stateless `eval/2` meant restating every form by hand through an
`andThen` combinator (`eval_not`, `eval_and`, ... in
`test/laws/semantics/Semantics/Core.lean`), with lemmas for it
(`andThen_congr`, `andThen_self`, `andThen_assoc`, `andThen_ok_R`), and
only then could the rule proofs read as the rules do.

- Instead: one `eval_*` lemma per form, proved once, and every later
  proof rewrites with those rather than unfolding `eval/3`.
- Would help: Lynx recognising a `case` that passes every other value
  through unchanged as a monadic bind, or a way to declare a result
  shape as a monad so the translation uses it.

## Overlapping clauses outgrow the budget for stating equations

`Burnish.Lower.reuse/2` matches a core term against the AST it came
from, one clause per pair of forms. Two more clauses for an `if` whose
new `else` is `nil`, overlapping the two-branch `if` clause, made Lean
time out stating the function's equations (a `whnf` timeout at the
default heartbeats; raising `maxHeartbeats` on the theorem did not
help, as the equations are generated apart from it). The same decision
as a `case` in one clause's body went through; Lean then splits that
clause into three equations, so the equation numbers (`eq_10` to
`eq_12`) drift from the functional-induction case numbers (`case10`),
and every later case is proved by an equation two higher.

  It happened again for a clause that overlaps only the catch-all, with
  a deep pattern (a `cond` of two clauses): the catch-all's equation
  carries every earlier pattern, negated, as a premise.

  And it shaped `and`, `or` and `not`: rather than a clause each beside
  those for `&&`, `||` and `!`, the existing clauses match any
  operator and decide in their body which one the original used.

- Instead: one clause, deciding in its body, and the proof splits the
  case with `by_cases` on the patterns the equations split on; or, for
  a form of its own, a small function in front of `reuse/2` that hands
  everything else on to it.
- Would help: equation lemmas for overlapping patterns at a cost that
  grows with the clauses, not their interactions; or lemmas named by
  clause rather than by position.

## A mutual pair that passes a computed value has no induction principle

`Burnish.Positions.positions/1` hands a call to `call/3` as
`call(class(form), form, args)`, so the translation binds `class(form)`
with `let` and passes it on. Lean then fails to derive
`«positions/1».induct` ("Cannot derive functional induction principle
(please report this issue)": the motive still depends on the bound
value). The equations themselves are fine. The pair also needs
lexicographic termination hints, `(sizeOf _0, 0)` and `(sizeOf _2, 1)`,
as `call/3` passes its `args` on unchanged.

- Instead: induction on a bound on `sizeOf` (`positions_every`), with
  each function unfolded by its `eq_def` and the helper's cases proved
  as a lemma given the bound.
- Hit in: `test/laws/positions/PositionsLaws/Proofs.lean`.
- Upstream: the trigger is Lynx's applied lambda around a `match` whose
  branch recurses under `>>=` (leanprover/lean4#15749, reported by José;
  no mutual recursion needed). Fixed by leanprover/lean4#16589, merged
  after v4.37.0-rc2, so Lynx's v4.36.0 toolchain still hits it.

## A postlude may mention only what every group using it reaches

Lynx translates the functions a laws group reaches, and builds every
file of every postlude the group names. The shared semantics of
`Burnish.Core` held lemmas about `integer?/1`, `total?/1` and
`replace/3`; a new group that reaches only `eval/3` failed to build the
postlude, as those functions had no translation in it.

- Instead: the postlude is split by what it needs (`test/laws/semantics`
  for evaluation, `test/laws/analyses` for the analyses), and lemmas
  about a function only one group reaches live in that group's proofs.
- Would help: translating the whole of a module a postlude imports, or
  building only the postlude files a group's proofs import.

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
model of `:binary.match/2` exhausts, where the real one answers. So
the law that it returns a boolean holds only of the patterns that are
not compiled, and the function stays out.

## A call through a protocol is a cycle between modules

`String.starts_with?/2` and `String.ends_with?/2` take a list of
prefixes, which they test with `Enum.any?/2`; `Enum.member?/2` and
`Enum.empty?/1` dispatch on `Enumerable`. Translating any of them
fails before Lean: `cyclic module call to Enum.reduce/3 (String ->
Enum -> Enumerable -> Enumerable.File.Stream -> Enum)`, as every
implementation of the protocol is reached and one of them calls back
into `Enum`, and a Lean module cannot import itself. So no law reaches
the commonest predicates the code writes, and
`Burnish.Core.returns_boolean?/1` leaves them out, though they would
let a dozen more files of the workspace lower their `and`, `or` and
`not` (`if not Enum.empty?(xs)` swaps its branches; `if
String.contains?(s, p), do: x, else: false` is `String.contains?(s,
p) && x`).

- Hit in: `test/laws/calls_test.exs`, the boolean laws.
- Would help: translating a module cycle as one Lean module (or one
  `mutual` block), or a law that names the protocol implementations
  it may reach, the others left as unknown calls.
- Worked around for the String predicates: `cutoff_impls Enumerable,
  except: [List]` and `cutoff IO` break both cycles, and the laws
  require a binary pattern, which reaches neither cut-off clause. A cut
  function returns `exhausted`, which the laws' "raises" excludes, so a
  clause the law did reach through a cutoff would fail, not hold
  vacuously. The `Enum` predicates take the enumerable itself, so no
  such requirement keeps the protocol out of their laws.

## A group's options do not reach what Lean realizes on demand

Lean builds some declarations of an imported module only when first
used, such as a function's functional-induction principle (`f.induct`)
and its equations. It builds them under the options the module was
imported with, which a file's `set_option` does not change. Lynx's
runner imported every file with no options, so a group's
`options: [maxHeartbeats: ...]` reached the translated modules but not
those realizations, and nor did a `set_option ... in` on the theorem
that needed one. This is likely what the entry on overlapping clauses
above ran into.

- Hit in: `test/laws/lower_test.exs` and `test/laws/check_test.exs`,
  when `Burnish.Lower.lower/1` gained four clauses for `<`, `>`, `<=`
  and `>=`. `«lower/1».induct` then took more than the default 200000
  heartbeats to realize, wherever it was first used (`lower_returns`
  in `test/laws/lowering`), and no option in the group or the file
  raised that.
- Instead: fixed in Lynx (branch `fix/beam-box/import-options` on
  `quinnwilton/lynx`). The runner gives the request's options to
  `finalizeImport`, so a group's `maxHeartbeats` reaches realizations,
  in postludes too. A runner test shows a postlude's realization of
  `List.zipWith.induct` failing under the group's budget. The two groups
  set `options: [maxHeartbeats: 800_000]`.
- Would help: the fix upstream.

## An equation between two functions is not a law

A law compares one run with another, and a run that calls a function
value it was given may not end: `Lynx.Exception.exhausted` cannot be
caught, so a law over an arbitrary closure, or over inputs that reach
code a group cuts off, cannot be proved. That two functions are equal
is still a plain Lean equation, but Lynx translates only what a law
reaches, and a `dynamic &M.f/n` declaration alone translates nothing.

- Hit in: `test/laws/defaults_test.exs`, which states that
  `Map.get/2` is `Map.get/3` with `nil`, and so for each entry of
  `Burnish.Defaults.defaults/0`.
- Instead: one law that holds trivially (`is_function` of a closure
  calling every pair) makes the group translate them, and the
  equations are theorems in a postlude, most of them `rfl`. Reaching
  `Enum` from a law also needed cut-offs for three cycles in the
  standard library (`Enum` → `Kernel.inspect` → `Inspect` → `Enum`,
  `Enum` → `IO` → `Enum`, and `String.Chars` →
  `Protocol.UndefinedError` → `Kernel` → `String.Chars`) and for
  `Enum.take_every_list/3`, whose termination Lean cannot show.
- Would help: a declaration that translates a function without a law,
  and a way to state an equation between functions in the law
  language.

## A modelled module has no functions to relate

Lynx models `GenServer` rather than translating it: a call to
`GenServer.start_link/2` must name a module known at compile time,
and translates to the model's own step, not to a Lean function
`«start_link/2»`. So the equation `GenServer.start_link/2` is
`GenServer.start_link/3` with `[]` cannot be stated, though the
standard library declares the default as any other.

- Hit in: `test/laws/defaults_test.exs`; `GenServer.start/3` and
  `GenServer.start_link/3` are left out of `Burnish.Defaults`.
- Would help: the model's entry points translated as functions too,
  each the call of the next with its default, as the source has them.

## A cutoff ignores its arguments, so `rfl` equates its calls

`cutoff &M.f/n` translates `M.f/n` as a constant that ignores its
arguments (`Lynx.Except.cutoff "M.f/n"`). A theorem relating two calls
of it is then true whatever the arguments: `Float.round/1 x =
Float.round/2 x 7` holds by `rfl`, though Elixir's default is `0`.
burnish's defaults equations had been proved by `rfl`, so where the
longer function was cut off they said nothing about the default (all of
them turned out right). They are now proved by `rw` with the shorter
function's definition, which leaves its translated call on the left and
closes only by reducible `rfl`, which does not unfold the cutoff.
A cutoff as an `opaque` constant, or one taking its arguments into an
uninterpreted function, would let such a statement be false where it is
false.

## Recursion on a term the function builds has no induction principle

`lower/1` lowers a `cond` of several clauses by lowering the `cond` of
the rest, `lower({:cond, meta, [[{k, rest}]]})`. Under its `termination_by
sizeOf` that call terminates, and Lean defines the function, but it
cannot derive `«lower/1».induct`: "Cannot derive functional induction
principle … Cannot reduce application of `«lower/1»._proof_45`", the
proof that the built argument is smaller. Every proof by induction on
`lower/1` then fails. Recursing on a variable bound with `=`
(`[first | [_, _ | _] = rest]`, then `lower(rest)`) fails the same way,
through the pattern's equation, and so does `lower([second, third |
more])`, which Lynx builds afresh rather than reusing the matched tail.

- Instead: `lower/1` takes the clause list itself, which no expression
  is, and recurses on the tail exactly as matched,
  `lower([{:->, _, [[c], t]} | rest])` then `lower(rest)`, with a clause
  for one clause alone before it so the tail is never empty.
- Would help: a decreasing proof functional induction can unfold, or a
  translation of `x = pattern` and of a rebuilt matched tail as the
  matched subterm itself.

## `and` in a `case` subject leaves a match Lean's `split` cannot reach

`case a === x and b === y do true -> ...; false -> ... end` translates
to a match on `Lynx.Except.andAlso`, whose own match on the `if` that
`=:=/2` gives is inside the subject. `split` takes the outer match on
the `Except` first, `split_ifs` needs Mathlib, and `simp` with a
hypothesis `compareExact … = .eq` stated by hand does not rewrite the
goal's `if`. Proving that such a function returns needed the
comparisons in a helper already proved to return (`kept/3`).

- Instead: a helper whose returning is already proved, or one `===` per
  `case`.
