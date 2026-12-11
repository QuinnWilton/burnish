# Research notes

burnish is a `mix format` plugin that simplifies Elixir by equality
saturation, where every rewrite is proved to keep what the code does.
These notes record what such a system needs, the questions the
prototype has answered, and those still open. Lynx's limits, as burnish
meets them, are in `lynx-limitations.md`.

## The shape of the system

```
source ─parse─▶ AST ─lower─▶ core ─saturate─▶ e-graph ─extract─▶ core′ + steps
                                                                     │
          source′ ◀─print─ AST′ ◀─raise─ core′ ◀────── check (trusted) ┘
```

- **Lower**: the parts of the AST burnish rewrites become `Burnish.Core`
  expressions; everything else stays opaque, a leaf the rules cannot
  look inside.
- **Saturate and extract** (untrusted): the e-graph applies rules until
  it saturates or its budget runs out, then extracts the cheapest
  expression, with the steps that lead to it from the original.
- **Check** (trusted, proved): `Burnish.Check.check/2` replays the steps
  on the original expression, deciding each rule's side condition
  itself. What it accepts evaluates as the original does, value or
  exception, in every environment (`check_sound`). Anything else, the
  engine's bugs included, is refused and the code is left as it was.
- **Raise and print**: the checked expression goes back to AST and
  through `Code.quoted_to_algebra/2`, so the output is formatted as
  `mix format` would format it.

The engine is not trusted, so it is not on the proof's critical path:
an e-graph bug costs a missed simplification, never a wrong one. This is
the established route for verified rewriting: egg's explanations, the
Lean `egg` tactic (which reconstructs a Lean proof from egg's
explanation), the Isabelle AFP's verified checker for congruence-closure
certificates, CompCert's translation validators, and Peggy's
equivalence-preserving optimisations all keep the search untrusted and
check what it found.

## What is proved

Each item is a law in `test/laws`, checked by Lean through Lynx.

- **Rules over plain Elixir** (`rules_test.exs`): `x + 0 → x`,
  `x - x → 0`, `x && false → false` hold for integers or booleans, and
  `if x, do: false, else: true → !x` and others hold unguarded. Each
  unguarded arithmetic or boolean rule is refuted by a term on which
  its two sides differ.
- **The core's analyses** (`core_test.exs`): `integer?/1` is sound
  (every value is an integer) and `total?/1` is sound (evaluation
  returns), by induction over the expression.
- **Rules over the core**: `x + 0 → x` keeps the outcome exactly, and
  `x * 0 → 0` does for total integer `x`.
- **Congruence** (`semantics` postlude, `replace_congr`): replacing a
  subexpression with one that evaluates alike leaves the whole
  evaluating alike. A rule proved at the root holds anywhere.
- **The checker** (`check_test.exs`): for any steps at all, what
  `check/2` accepts evaluates as the original does.
- **The union-find** (`union_find_test.exs`): `find/2` returns from every
  id and is idempotent; `union/3` joins its two classes, keeps every
  class it had joined, and joins nothing else.

## Questions answered

**Can each rewrite rule carry a proof of equivalence?** Yes, when the
rule is a pair of Elixir functions (or `Burnish.Core` terms) and
equivalence means the same outcome: the same value, or the same
exception. Lynx translates both sides, and the proof is usually a few
lines of case analysis. The proofs are against the compiled code, after
the Elixir compiler's own rewrites: `false || x` is already `x` in the
BEAM, so that rule is proved of a no-op.

**What do the proofs find?** That the obvious rules are wrong on the
BEAM. `x + 0 → x` is wrong for floats (`-0.0 + 0` is `0.0`) and for
non-numbers (`:a + 0` raises where `:a` does not). `x * 0 → 0` drops
`x`'s exception. `a + b → b + a` changes which of two exceptions escapes.
`if c, do: t, else: t → t` drops `c`'s. Every one needs a side condition.
Obelos's rules, unguarded, are refutable by concrete counterexamples.

**Where do side conditions come from?** From analyses whose soundness
is itself a law: `integer?/1` (every value is an integer) and `total?/1`
(evaluation returns). A rule's side condition is then a hypothesis of
its theorem, and the checker decides it by running the analysis. A rule
that drops a pattern variable needs that variable total; a rule that
reorders two needs both total.

**Can the checker be trusted with input from an untrusted engine?** Yes,
and stating its law found a bug: malformed steps (a step that is not a
pair, steps that are not a list) raised `FunctionClauseError` from the
trusted code, where they should be refused. The law quantifies over
every term, so the proof forced `check/2` to be total.

**Does equality of terms in rules cause trouble?** Yes. `if_same`
compares branches with `===`, which is not equality of Lean terms (maps
with keys in different orders are `=:=`). Lynx's `eq_of_canonical`
bridges them for canonical terms, so the checker's proof carries
canonicity through every term it builds.

**Can the e-graph engine itself be proved?** Its union-find can: the
laws above. Termination needed a change to the code, as the termination
argument has to be in the code: `find/2` follows a parent only when it
is a smaller non-negative integer, a check that holds of every
union-find `union/3` builds, so it costs nothing and makes a corrupted
map end a chain rather than loop. Lean still cannot see the guard (see
`lynx-limitations.md`), so termination is a theorem, not a `termination_by`.

**What should the engine leave out?** Binders, colored contexts and
relational e-matching: a formatter's rules rewrite one expression in
place, and each of those features multiplies what the checker and its
proofs must cover. The engine needs exactly a union-find, a hashcons, a
rebuild for congruence, e-matching of one pattern at a time, class
analyses for the side conditions, extraction by cost, and explanations.

**What does the formatter plugin have to do?** A plugin that claims the
`.ex` and `.exs` extensions replaces Elixir's formatter for those files,
so it must format as well as simplify: rewrite the quoted form, then
print through `Code.quoted_to_algebra/2` with the comments
`Code.string_to_quoted_with_comments/2` returned, reattached by line. Its
output must be idempotent, as `mix format --check-formatted` reruns it.
AST metadata matters: `no_parens: true` on a call distinguishes a
variable from a zero-arity call, so terms raised from the core carry
the metadata the parser would give them, and synthesised code goes
through the same normaliser `Code.quoted_to_algebra/2` uses. Styler is
the precedent for a formatter plugin that rewrites, and its
documentation lists the semantic changes it accepts; burnish's
position is that it accepts none.

## Questions open

**How does the engine produce the steps?** Each union in the e-graph
records why: a rule at a matched node, or congruence. From that proof
forest, egg's explanations produce a path of rewrites between any two
terms of a class, which is what `check/2` replays. This is the largest
part of the engine not yet built.

**Can a class's analysis justify a step the checker decides on a
term?** Not directly, and this is the sharpest open question. An
e-class analysis is semantic: a class is integer-valued if any member
is, since its members evaluate alike. The checker decides `integer?/1`
on the concrete subterm at the step it replays, which may be a member
whose syntax shows nothing (`y + 0` where only `if c, do: 1, else: 2`
is integer by syntax). Three ways out:

- The explanation rewrites the subterm to the member that shows the
  condition, applies the rule, and rewrites back. The steps stay a flat
  path, but the path can grow with each condition it justifies.
- Certificates carry side-condition proofs: "`x` is integer because
  `x ≡ x′` by these steps and `integer?(x′)`". The checker's language
  and its proof grow, but a condition is justified once.
- The analysis is restricted to what is invariant under the rules in
  use, so that every member of a class agrees with its syntax. This is
  the simplest to check, and the weakest.

**What is lowered, and what stays opaque?** The core covers integer
arithmetic, booleans and `if`. Real code needs calls (opaque, never
total unless an analysis says so), pattern matching, pipes, and
guards. Each new form needs `eval/2` clauses, `replace/3` and `at/2`
clauses, and an arm in every induction; the proofs grow with the forms,
not with the rules.

**Does saturation terminate within a budget a formatter can afford?**
Equality saturation is unbounded in general; a formatter must stop in
milliseconds per file. The budget (iterations, nodes, time) needs
measuring on real code, and whatever it stops at is still sound, as the
checker decides.

**Does extraction keep the code readable?** Cost by AST size is the
default; a formatter also wants stability (no rewrite unless it is a
clear simplification), so the cost should prefer the original when two
are close.
