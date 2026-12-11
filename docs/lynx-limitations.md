# Lynx limitations met while building burnish

What got in the way of proving burnish (and roux) with Lynx, at Lynx
`fc77a1e`. Each entry says what we hit, where, what we did instead, and
what would help upstream.

## Floats cannot be evaluated outside Lynx

`Lynx.Term.FiniteFloat.add`, `sub`, `mul` and `div` are `@[no_expose]`,
so the kernel cannot unfold them from another module: neither `rfl` nor
`cbv` evaluates `-0.0 + 0` to `0.0`, even on constants, and Lynx
exports no lemmas about adding or subtracting zero.

- Hit in: `test/laws/rules/RulesLaws/Proofs.lean`, the counterexamples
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
function such as `Burnish.Core.eval/2` is true but needs an induction
of its own, through every operator and library call it makes.

- Hit in: `test/laws/rules/RulesLaws/Proofs.lean` (`same_of_eq`) and
  `test/laws/core/CoreLaws/Proofs.lean` (`eval_never_exhausts`).
- Would help: Lynx proving, for each translated function that neither
  is cut off nor has a termination suffix, that it never returns
  `.error .exhausted`, and exporting the lemma.
