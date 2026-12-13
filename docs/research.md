# Research notes

burnish is a `mix format` plugin that simplifies Elixir by equality
saturation, where every rewrite is proved to keep what the code does.
These notes record what such a system needs, the questions the prototype
has answered, and those still open. Lynx's limits, as burnish meets
them, are in `lynx-limitations.md`.

## The shape of the system

```
source ─parse─▶ AST ─lower─▶ core ─saturate─▶ e-graph ─extract─▶ core′ + steps
                                                                     │
          source′ ◀─print─ AST′ ◀─validate─ raise ◀─ check (trusted) ┘
```

- **Lower**: the parts of the AST burnish rewrites become `Burnish.Core`
  expressions; everything else stays an opaque leaf.
- **Saturate and extract** (untrusted): the e-graph applies rules until
  it saturates or its budget runs out, then extracts the cheapest
  expression with the steps that lead to it.
- **Check** (trusted, proved): `Burnish.Check.check/2` replays the steps
  on the original, deciding each side condition itself. What it accepts
  evaluates as the original does, value or exception, in every
  environment (`check_sound`). Anything else, engine bugs included, is
  refused and the code left as it was.
- **Raise, validate and print**: the checked expression goes back to
  AST, reusing the original's layout (untrusted).
  `Burnish.Rewrite.valid?/3` accepts it only if it lowers to exactly the
  checked expression, and `Code.quoted_to_algebra/2` prints it as `mix
  format` would.

An e-graph bug therefore costs a missed simplification, never a wrong
one. Keeping the search untrusted and checking what it found is the
established route for verified rewriting: egg's explanations, the Lean
`egg` tactic (which reconstructs a Lean proof from egg's explanation),
the Isabelle AFP's verified checker for congruence-closure certificates,
CompCert's translation validators, and Peggy's equivalence-preserving
optimisations.

## What is proved

Each item is a law in `test/laws`, checked by Lean through Lynx.

- **The core's analyses** (`core_test.exs`): `integer?/1` (every value
  is an integer) and `total?/1` (evaluation returns) are sound, by
  induction over the expression.
- **Congruence** (`replace_congr`): replacing a subexpression with one
  that evaluates alike, in every environment that is a map, leaves the
  whole evaluating alike, so a rule proved at the root holds anywhere,
  under a binder too: what a `case` binds keeps the environment a map.
- **The whole trusted path** (`check_test.exs`, `valid_sound`): any AST
  the validator accepts in place of the original, however built, lowers
  to a term that evaluates as the original's does, in every environment
  and world. `Rewrite.rewrite/2` returns only such ASTs
  (`rewrite_valid`). With the lowering laws, the printed code means what
  the read code meant.
- **The checker** (`check_test.exs`), one theorem per rule: for any
  steps at all, what `check/2` accepts evaluates as the original does.
- **The union-find** (`union_find_test.exs`): `find/2` returns from
  every id and is idempotent; `union/3` joins its two classes, keeps
  every class it had joined, and joins nothing else.
- **Where the formatter rewrites** (`positions_test.exs`): every
  position `Burnish.Positions.positions/2` gives is evaluated, by a
  table the law states of which parts of each form Elixir evaluates (a
  function's body and not its head, a match's right and not its pattern,
  nothing in `quote`, a call's arguments only if it evaluates them).
  `Positions.put/3` replaces the code at its position and nothing else
  (a lens law and a frame law).
- **Lowering** (`lower_test.exs`, `meaning_test.exs`): each modelled
  form lowers to a fixed core term, given what its parts lower to. Each
  form lowered to something other than itself (`unless`, an `if` without
  `else`, a `cond` ending in `true`, `&&`, `||`) means that term, over any
  operands. A literal lowers to itself and a source variable to its
  name. Code that lowers holds no match (`=`) outside the scopes Elixir
  keeps a match's bindings to, so every variable it reads has one value.

## Questions answered

**Can each rewrite rule carry a proof of equivalence?** Yes, when the
rule is a pair of Elixir functions (or `Burnish.Core` terms) and
equivalence means the same value or the same exception. The proof is
usually a few lines of case analysis, against the compiled code:
`false || x` is already `x` in the BEAM, so that rule is proved of a no-op.

**What do the proofs find?** That the obvious rules are wrong on the
BEAM. `x + 0 → x` fails for floats (`-0.0 + 0` is `0.0`) and non-numbers
(`:a + 0` raises). `x * 0 → 0` drops `x`'s exception. `a + b → b + a`
changes which of two exceptions escapes. `if c, do: t, else: t → t`
drops `c`'s. Every one needs a side condition; Obelos's rules,
unguarded, have concrete counterexamples.

**Where do side conditions come from?** From analyses whose soundness is
a law (`integer?/1`, `total?/1`). A side condition is a hypothesis of
the rule's theorem, which the checker decides by running the analysis. A
rule that drops a pattern variable needs it total; one that reorders two
needs both total.

**Can the checker be trusted with input from an untrusted engine?** Yes.
Its law quantifies over every term, and stating it found a bug:
malformed steps (a step that is not a pair, steps that are not a list)
raised `FunctionClauseError` from the trusted code. The proof forced
`check/2` to be total.

**Does equality of terms in rules cause trouble?** Yes. `if_same`
compares branches with `===`, which is not Lean equality (maps with keys
in different orders are `=:=`). Lynx's `eq_of_canonical` bridges them
for canonical terms, so the checker's proof carries canonicity through
every term it builds.

**Can the e-graph engine itself be proved?** Its union-find can.
Termination had to be in the code: `find/2` follows a parent only when
it is a smaller non-negative integer, which every union-find `union/3`
builds satisfies, so a corrupted map ends a chain rather than loops.
Lean cannot see the guard (`lynx-limitations.md`), so termination is a
theorem, not a `termination_by`. Laws about the rest of the engine would
buy completeness, not soundness, so Lynx's effort belongs on the trusted
path (rules, analyses, checker, lowering). The rest is also hard to
translate: `Enum` on an arbitrary enumerable does not, and a closure
argument lifts a function to the `apply` level.

**What should the engine leave out?** Binders, colored contexts and
relational e-matching: a formatter's rules rewrite one expression in
place, and each feature multiplies what the checker's proofs must cover.
The engine needs a union-find, a hashcons, a rebuild for congruence,
single-pattern e-matching, class analyses for side conditions,
extraction by cost, and explanations.

**What does the formatter plugin have to do?** A plugin that claims
`.ex` and `.exs` replaces Elixir's formatter for them, so it must format
as well as simplify: rewrite the quoted form, then print through
`Code.quoted_to_algebra/2` with the comments from
`Code.string_to_quoted_with_comments/2` reattached by line. Its output
must be idempotent, as `mix format --check-formatted` reruns it.
`no_parens: true` distinguishes a variable from a zero-arity call, so
terms raised from the core carry the parser's metadata, and synthesised
code goes through the normaliser `Code.quoted_to_algebra/2` uses. Styler
is the precedent for a rewriting formatter plugin; its documentation
lists the semantic changes it accepts, and burnish accepts none.

**How does the engine produce the steps?** From a proof forest: every
union records its reason (a rule, or congruence), and `explain/3` turns
a rule edge on the path between two members into a step (forwards or
backwards) and a congruence edge into its children's explanations. A
backward step names the left side it restores, as going from `0` back to
`x * 0` loses `x`; the checker verifies that the rule rewrites it to
exactly the subterm in place.

**Can a class's analysis justify a step the checker decides on a term?**
Yes, through witnesses. A class is integer-valued if any member is, but
the checker decides `integer?/1` on the concrete subterm. So each class
keeps, per side condition, a member whose own syntax shows it, built
from its children's witnesses, and the explanation carries the original
subterm to the witness through congruence before the rule applies. Over
2,000 random expressions the engine simplified 884 and the checker
refused none.

**What does running it over real code show?** Over the corpus (5,082
files of real Elixir projects), the first version rewrote five files,
every one where code is data: `Ash.Expr.expr(1 + 1)`, a macro that reads
its argument's AST, became `Ash.Expr.expr(2)`, and `assert x == 4 + 45`,
whose failure message quotes the expression, became `assert x == 49`.
Whether an argument is evaluated is decided by lowering, outside the
proofs, and without compiling any call may be a macro. The formatter now
descends only into arguments known to be evaluated (`Kernel`'s
functions, the forms that run their blocks, Erlang modules and standard
modules that define no macros), and rewrites no macro's argument in the corpus. That
descent is `Burnish.Positions`, proved to keep to a stated table of what
Elixir evaluates (`positions_test.exs`); writing it out found a pipe's
right call tried as an expression of its own, though the pipe adds an
argument to it. A file it does not rewrite comes out byte-identical to
`mix format`'s output, as every file of roux, argus and burnish does.

**Is the table of what Elixir evaluates right?** Reviewed against Elixir
1.20, it had two holes, which none of the corpus's rewrites fell into.
It knew calls by name, not arity: `put_in/3` is a function but
`put_in/2` is a macro that reads its first argument as a path (as are
`get_in/1`, `update_in/2`, `pop_in/1` and `get_and_update_in/2`), and an
import may bring in a macro with a Kernel function's name at another
arity. And it trusted standard modules by name, though `alias My.Map`
(or `alias X, as: Map`, `require X, as: Map`, or a nested `defmodule
Map`) makes `Map` another module; 67 corpus files alias such a name.
Calls are now known by name and arity, the standard modules are those
that define no macros in the Elixir compiling burnish, and a name the
file aliases elsewhere is distrusted.

Files that call an Elixir module written as an atom
(`:"Elixir.Foo".bar(...)`, as interpolation does for `Kernel`'s macro
`to_string/1`) or override Kernel's imports (`import Kernel, except:
[max: 2, min: 2]`, where a name taken out may come back as another
module's macro) are left alone. Taking them, and the few that write an
interpolated charlist as a call to `List`, would reach twelve more files
at most, mostly copies of Elixir's own `Enum`, `String` and `Macro`, and
soundly would mean distrusting each name taken out.

A local call is the commonest call the table distrusts, but it is no
macro where the file's module defines that name and arity with `def` or
`defp`: Elixir refuses to compile a call that an import and a local
function both define ("imported M.foo/1 conflicts with local function"),
and a name and arity cannot be both function and macro.
`Positions.locals/1` lists those functions, an arity for each default a
head leaves out, and the table trusts a local call to one. Like
`aliased/1`, it stays out of the laws, which hold for any list. It lists
nothing for a file of several modules (a call in one may name the
other's function and be an import) or for a `def` a `quote` writes for
another module. It reaches four more workspace files; most such calls
sit beside a second module (a `defimpl` beside its struct) or call
another module's function.

The rest of the table holds and errs toward not rewriting: a `cond`
condition, a `receive` timeout, `unquote`'s code and the arguments of
the macros `in`, `is_nil`, `..` and `then` are evaluated but never
rewritten. `<>` (its operands are code wherever it is; no position
reaches it in a pattern) and `defimpl` (its body is a module body) are
now in the table, reaching eight more files of the workspace and the
corpus (`if(path, do: path, else: [])` is `path || []` in `URI`'s
`String.Chars` implementation). The other macros that evaluate their
arguments (`is_nil`, `in`, `then`, `tap`, `to_string`, `raise`) would
together reach one file more, so they stay out. The one assumption left
is what a macro injects: a `use` that imports a macro with a Kernel
function's name at another arity, aliases a standard module's name, or
overrides `Kernel` goes unnoticed without expanding macros.

**Which rules are worth proving?** Not the arithmetic identities: `x +
0` and `x * 1` occur five times in the corpus's library code, and
constant folding hides intent (`60 + 60 + 345` says where `465` came
from). The patterns that occur compare with booleans (`== true` 209
times, `== false` 233, `!!x` 52) or test emptiness (`length(x) == 0`,
45). Each is sound only for the right type: `x == true → x` needs `x`
boolean, and `length(x) == 0 → x == []` needs `x` a list, as `length/1`
raises where `==` does not. Most compare a variable or a field that may
be `nil`, where `== true` is a deliberate strictness check; only nine
compare a `?` predicate's result. The next rules need result-type facts
about calls, which Lynx can prove of a library function (that
`Map.has_key?/2` returns a boolean for a map, say).

The commonest rewritable shape in library code is `unless ... else`,
which Elixir 1.20 deprecates, and it needs no new rule: `unless c`
lowers to `if !c`, as `Kernel` defines it, and the proved `if_not` swaps
the branches (twice for `unless !c`, giving `if c`). An `unless` without
an `else` stays, as an `if` would need the negation back.

By the same count, result types for calls were not worth it then: about
fifteen sites compare a standard predicate or a comparison with a
boolean (now typed; see "How are calls modelled?"). The 177 `x == true`
compare a variable or a field, and 35 a project's own predicate, whose
result type is unknown.

The shapes counted since, and where they led:

- An `if` with one boolean literal branch (about eighty) became `&&` or
  `||`. Over a non-boolean condition only the negated forms are sound
  (`!c && x`), and the matcher proposes them only when `c` negates
  without parentheses and `x` reads as a boolean.
- A nested `if` sharing its `else` (fourteen) merges over `&&`, which
  needed regrouping (`a && (b && c)` prints its parentheses) and a cost
  that counts an `if`'s `do` key.
- A `cond` of one condition (nineteen; credo's `CondStatements`) is an
  `if` in the core and is printed as one, with no rule.
- Not worth it, or not sound: `if not c ... else` (about twenty) needs
  `c` boolean and is mostly a call. Ordering comparisons give three
  `max`/`min` shapes and no negated ones. `length(x) > 0` (forty;
  credo's `ExpensiveEmptyEnumCheck`) is not `x != []` on an improper
  list, where `length/1` raises. A `case` over `true` and `false` (about
  forty) raises on a non-boolean where an `if` would not; one over `nil`
  and a variable binds that variable.

**How much does it slow `mix format`?** Timed file by file over argus,
roux, burnish and ash (2026-12-12, one process), burnish takes twice
what Elixir's formatter alone does. Half the files cost it under a
millisecond, ninety-nine in a hundred under 25. The slowest, ash's 265
KB `changeset.ex`, takes half a second against Elixir's fifty
milliseconds, as burnish lowers and saturates each position and parses
back each rewrite it prints.

**Is a formatter's output stable?** Elixir's own is not on one shape:
since 1.19 (not 1.18), a call without parentheses whose first argument
is a multi-line call with two or more keywords, followed by two or more
keywords of its own, takes two passes to settle. Over the workspace,
every file a second burnish run changes is one Elixir's formatter alone
changes on a second run. Burnish's own last two causes are fixed.
`Code.quoted_to_algebra/2`'s normalizer wraps a keyword argument before
a do-block as a list literal, printed bracketed when a comment sits
among the arguments, so only rewritten code is now normalized. And
dropping the outer default of `Enum.map_join(xs, "", fn ys ->
Enum.join(ys, "") end)` moves the function to another argument, so the
inner call's old position named nothing and its default survived to a
second run. The formatter now repeats its pass until one changes
nothing; each rewrite makes the file lighter, so the passes end.

**Can lowering and raising be proved?** Raising can, and the proof
shaped the code. The law: for any printable core term and any original
AST, lowering what `raise_like/2` builds gives back that term. Rather
than prove its layout reuse, `raise_like/2` lowers its candidate and
falls back to `raise_ast/2` if that does not give back the term, so the
proof needs only `raise_ast/2`'s round trip and that `lower/1` never
raises (proved, on any input). Lynx cannot reach `map[key]`, `Keyword`,
`Enum` or `with ... else`, so `Burnish.Lower` is written in the shape
the proofs need (`lynx-limitations.md`).

No law reaches Elixir itself. The positions law proves the formatter
keeps to its table and its list of calls that evaluate their arguments,
not that they match Elixir. `Core.eval/3` is a shallow embedding
(operators by Elixir's own, a literal to itself, a variable by lookup),
so these hold by construction. Reading every variable from one
environment rests on Elixir's scoping: code with no match binds nothing
outside the clauses of a `case`, `fn` or `with` inside it (the
`binds_nothing` law's premise), though a macro could expand to a binding
(`var!(x) = ...`). A call's result is assumed to depend only on its
code, the environment and the calls before it, which every world the
proofs quantify over allows. And the printer does not keep the AST:
Elixir prints `(!if c do a else b end) + 1` as `!if c do a else b end +
1`, which parses as `!((if ...) + 1)`, and `mix format` changes
hand-written code the same way. Over random expressions the formatter's
printing path changed about one in fifty, so the formatter parses back
what it prints and keeps the original if the AST differs. A property
test checks that the whole pipeline, source to source, keeps evaluation.
The trust base is Elixir's parser, used to check the printer, and
`Core.eval/3` matching the compiler on the forms lowered.

**Can the pieces be proved as one?** Yes, by validating rather than
verifying the last step. Each piece had its own law, but they met only
in the formatter's glue, which took the engine's word that its term was
checked. CompCert composes every pass's theorem into one; here the glue
became `Burnish.Rewrite`, which uses only the engine's steps, and its
law covers the whole path. Composing the proved raise would not do, as
`raise_lowers` holds for printable terms, which have no calls, and the
rewrites that matter are around calls. So `valid?/3` lowers what was
raised and compares it with the checked term, and the law holds for any
printed AST; `raise_lowers` now says the comparison never refuses a
printable term. The comparison is `===`, Lean's equality only on
canonical terms, which `lower/1` keeps (`lower_canonical`).

**Does saturation stay within a formatter's budget?** Easily, with these
rules. On random expressions of up to 200 nodes, saturation takes well
under a millisecond, and a budget ten times larger (20,000 nodes, 20
rounds) finds nothing smaller. Side conditions prune (a variable is not
known to be an integer, so `add_comm` rarely fires on real code), and
without associativity, commutativity adds one mirrored node per sum, so
growth is linear. The known blow-up needs associativity and
commutativity together, which a formatter should not want, as it
reorders what the author wrote. Commutativity alone buys little (a few
nodes in thousands, by letting `0 + x` meet `add_zero`).

**Does extraction keep the code readable?** Not by size alone. Among
terms of one size, extraction returned the commuted twin (`b + a` where
the code wrote `a + b`) in about one simplified integer expression in a
hundred. Breaking ties by how many nodes the rules made, preferring the
author's, cut needless reorderings to one in three thousand. A rewrite
is still kept only when strictly smaller.

"Smaller" has to mean the code's size, not the core's. The core spells
`if c do x end` as `if c, do: x, else: nil`, so `if c do nil else x end`
and `if !c do x end` tie by node count, and the engine never preferred
the second. Extraction now weighs a term as the code it prints, counting
an `if`'s `else` key and nothing for an `else` of `nil`, as the
formatter's weight does. With a matcher proposing `if_not`'s left side,
the rewrite comes from a rule already proved; over the corpus it is the
most frequent rewrite yet.

**Which rules belong on by default?** Fewer than are proved. A rule that
decides by a literal (`if true`, `false && x`) removes what is often a
switch left in on purpose; one that removes a probable mistake (`x - x`,
`x == x`, `a && a`) hides what a linter flags. Both kinds are available
through the `:burnish` option, but off. Over the corpus the literal
rules rewrote one file, an elixir-ls test fixture holding `if true do
:ok else :error end` on purpose.

The formatter refuses two shapes the rules make that read worse, as it
refuses a block of statements as an operand. A rewrite may not make more
`if` blocks as operands (`a || if b do ... end`, from `if a do a else if
b ... end end`) than the code had. And turning `if !c do x else if d ...
end end` around nests the `else`'s `if` under `c`; the formatter's
weight counts an `if` whose `do` is an `if` one more, so the saved
negation no longer pays.

Counted by the rules behind each rewrite over the workspace and the
corpus, a few rules carry the default set. Of some eight hundred and
fifty rewrites, two in five use no rule (a default dropped, or a
one-condition `cond` printed as an `if`). Of the rest, `if_not` (an `if
!c` or `unless c` with an `else`, turned around) is in about a third and
`not_eq` (`!(a == b)`, mostly from `unless a == b`, printed `a != b`) in
a fifth. The `if` rules that make a boolean `&&` or `||` (`if_or`,
`if_true`, `if_false`, `if_bool`, `if_not_or`, `if_not_and`) and
`nested_and` share most of the rest. The arithmetic identities (`x + 0`,
`x * 1`, `x - 0`), `== true`, `== false`, `!!` and `|| false` rewrite
nothing: real code does not write them, or writes them of a value whose
type the core does not know.

**What does the formatter owe the code around a rewrite?** Two things
the core does not see. Comments stay on their lines, so swapping `if
!c`'s branches would leave each comment above the other branch; an
expression holding a comment is left alone. And the core's size is not
the code's (`if c, do: nil, else: x` is a smaller core than `if !c do x
end` but prints larger), so a rewrite is kept only when the AST it
prints has fewer nodes.

**Can a rule rewrite a call itself, not only what is around it?**
Partly. The world answers a call by its code, so changing a call's code
needs a proof that both codes run the same function on the same
arguments. A function with a default argument compiles as two, the
shorter calling the longer with the default, so `Map.get(m, k, nil)` and
`Map.get(m, k)` are the same call: as Lean functions, `Map.get/2` is
`Map.get/3` applied to `nil` (`test/laws/defaults`). `Burnish.Lower`
drops such a default before the call becomes a leaf, so both spellings
lower to the same `{:call, code}` and the meaning laws hold unchanged.
The equation is between functions, not runs, so it holds whatever the
arguments do, a closure that never returns included. `List.last/1` was
left out: Elixir inlines `last/2` into it, so it repeats `last/2`'s
first step rather than calling it, which is why the table must be
checked.

The table was widened from data: every standard function's literal
defaults, from its docs, against the calls the workspace writes. Only a
function's last default can be left out (the shorter arity fills that
one). The equation needs nothing of the longer function's code, so the
group cuts it off, and each equation is proved by rewriting with the
shorter function, not by `rfl`, which proves any default against a
cutoff. Until this was found `rfl` was used; every entry turned out
right. Three kinds stayed out: defaults that tell the reader something
(a unit, `:second`, in `DateTime.diff/3` and its kin; a timeout,
`GenServer.call/3`'s and `Task.yield/2`'s `5000`; an exit status,
`System.halt(0)`; an encoding, `URI.encode_query/2`'s `:www_form`; a
file name, `Code.compile_string/2`'s `"nofile"`); `Integer.to_string/2`,
which the compiler rewrites to `:erlang.integer_to_binary/2` before Lynx
sees it; and `GenServer.start_link/3`, which Lynx models rather than
translates (`docs/lynx-limitations.md`).

Pipeline rules mostly fail under this relation. On a list, `Enum.map(xs,
f) |> Enum.into(%{})` → `Map.new(xs, f)` calls `f` on the same elements
in order, but `Map.new/2` checks `is_function(f, 1)` first, so a
two-argument `f` raises `BadArityError` in the original and
`FunctionClauseError` in the rewrite. `Enum.filter |> Enum.count` →
`Enum.count/2` holds for lists only: on a map, `Enumerable`'s reduce
threads the closure through a dispatcher whose depth grows with the map,
so the runs exhaust at different depths. Reordering calls to closures
(`map |> filter` against `filter |> map`) changes the log. Some of these
hold under "raises iff the original raises"; under the strict relation,
a rule over closures needs to see the closure's body, so the next
increment worth trying is an `fn` whose body the core models.

**Can a `case` on literal patterns join the core?** The commonest one
can: `case c do true -> a; false -> b end`, clauses in either order
(some 450 times across the workspace, a third on a comparison). It is
the `if` exactly when every value of `c` is a boolean; otherwise the
`case` raises `CaseClauseError` where the `if` takes a branch. So
`Lower` lowers it to the `if` only when `Core.boolean?/1`, which the
checker already trusts, holds of the subject, and its meaning law
assumes only what `boolean_spec` gives. It needs no new core form, rule
or checker change: the `if` rules apply, so `case !(a > b)` swaps its
bodies and a `case` with bodies `true` and `false` becomes its subject.

It prints as a `case`, clauses in order, not as an `if`: burnish's own
code writes `case x do true -> ...; false -> ... end` throughout, by its
author's choice. It becomes an `if` only where the rewrite leaves a
subject no longer known to be a boolean, which `raise_like/2`'s check
catches.

An atom and a wildcard need no core form either: `case c do :a -> x; _
-> y end` is `if c == :a, do: x, else: y` for any subject, as an atom
pattern matches exactly what `==` with the atom accepts (Lynx's
`compare_eq_atom`). Integers stay out: `1` as a pattern matches only the
integer, where `== 1` takes `1.0` too. A prototype with `===` and `!==`
as core operators, lowering an integer clause and a wildcard to an `if`
on `===`, changed no file of the workspace or the corpus: no such `case`
has bodies the rules simplify, and the code's `===` sit where no rule
applies. Rules for `x === true` and the like would reach under ten
sites. A binding last clause (`y -> y`) also stays out, as the core
would have to substitute its variable. The lowered `case` prints back as
a `case` while the condition still compares with the atom, so the rules
change only a `case` whose bodies are `true` and `false` (`case
System.find_executable("git") do nil -> false; _path -> true end` is
`System.find_executable("git") != nil`) or whose branches simplify.
Printing it as the `if`, as a first try did, rewrote a third more
workspace files and simplified none.

A string works the same way, as only a binary itself is equal to a
binary (Lynx states this for atoms only; `test/laws/terms` proves it for
bitstrings). A string clause then a wildcard is about half as common as
an atom's across the workspace and the corpus. Strings now lower to
literals rather than opaque calls, so comparing with one is `total?/1`,
and `case s do "a" -> x; _ -> x end` is `x`. Over the workspace it
rewrites a handful of `case`s with bodies `true` and `false` into the
comparison (`case type do "ERC-20" -> true; _ -> false end` is `type ==
"ERC-20"`) and nothing else; over the corpus, nothing.

A `cond` of several conditions ending in `true` is exactly a chain of
`if`s and lowers so; a meaning law runs Elixir's own three-clause `cond`
against the chain. Unchecked, the rules merge clauses with one body (`a
-> 3; b -> 3` into `a || b -> 3`), fold a `cond` into `||`s, and turn it
around on a negated first condition, nesting the rest: some hundred and
sixty more files over the workspace and the corpus, about one rewritten
`cond` in three nested. The two refusals above take the nesting and the
`if` operands. Merging undoes a layout chosen clause by clause, so a
`cond` of several conditions is rewritten only into one of as many
clauses (`keeps_clauses?/2`, since `cond_clauses/1`, which counts a
`cond` nested anywhere in the rewritten expression). That leaves a negated last condition
turned around with the `true` clause (`!same_actor -> error; true ->
cng` into `same_actor -> cng; true -> error`) and a nested `if` merged
into its clause's condition: a dozen workspace files and four corpus
files. Dropping that one check would allow merges. `raise_like/2` prints
the chain back as a `cond`, each clause with its original meta and its
parts as written where they lower as before, so blank lines between
clauses stay.

**What keeps the rest of the conditionals from lowering?** Counted over
the workspace and the corpus (2026-12-12), nearly every `if` and
`unless` lowers, and nine `cond`s in ten. The rest match in the
condition (`if x = f() do ... end`, about a thousand `if`s and two
hundred and fifty `cond`s), binding a variable the branches and later
code read, and the core has no binder. Of `case`s, some nine hundred
lower, three thousand bind in a pattern or the subject, and nearly
thirty thousand match a structure (`{:ok, v}`, `%{}`), which a core of
values and comparisons cannot state. The last literal pattern was `[]`:
`case xs do [] -> a; _ -> b end` is exactly `xs == []`, as `==` with
`[]` is `===` (some two hundred and fifty with a wildcard). With `[]` a
core literal and that `case` lowered like one on an atom, burnish
rewrites seventeen more files (fourteen workspace, three corpus,
2026-12-12), each printed as `if xs != [] do ... end` (the empty branch
`nil`) or `xs == []` (boolean branches); the laws needed only `[]` added
to the guards they decide. An integer pattern would need `===` as a core
operator (`case x do 0 -> a; _ -> b end` is `x === 0`, not `x == 0`),
and of some ninety such `case`s one has branches a rule folds (`true`,
`false` or `nil`).

**What does the engine see and leave alone?** Mined over the workspace
and the corpus (2026-12-12): every conditional or boolean form that
lowers to something other than a call and that `Simplify` leaves as it
is, calls and variables abstracted. The commonest shapes are calls
joined by `&&`, `||`, `!` and `if`, and comparisons of a variable with a
literal. What a rule could fold in them holds only of a boolean (`c ||
false` is `c` only where `c` is `true` or `false`), and the calls are
not known to give one. The one shape left for want of a rule is not a
simplification: an `if` whose `else` is an `if` (some hundred and
seventy `if ... else if ...`) lowers to the same term as the `cond` it
could print as, so recasting it is layout, not meaning.

With each call in those terms replaced by a distinct `is_atom/1`, which
gives a boolean, about a thousand terms simplify. Their calls are mostly
not predicates (`opts[:key]`, that is `Access.get/2`, alone or in nearly
a fifth; a field; a pin), so no law could type them. The standard
predicates among them are each rare: `Code.ensure_loaded?/1` and
`function_exported?/3` about a dozen each, which call the runtime Lynx
does not model; `MapSet.member?/2` and `Enum.any?/2` ten, held back by
`:sets`' model (version 1 sets exhaust) and by the protocol
(`lynx-limitations.md`); `File.exists?/1`, `Enum.member?/2`,
`String.match?/2` and `Enum.empty?/1` fewer.

**Can the strict operators join the core?** The same way; they are the
commonest boolean forms the workspace writes. `a and b`, `a or b` and
`not a` raise on a non-boolean left operand (`BadBooleanError`, or
`ArgumentError` from Erlang's `not`), where `&&`, `||` and `!` take it
as truthy or falsy, and on a boolean the two agree. So `Lower` lowers
them to the core's `and`, `or` and `not` only when `Core.boolean?/1`
holds of the left operand, as each meaning law assumes; once `a` is
`true`, `a and b` returns `b` itself, as `&&` does. Each prints with the
operator it was written with, even when moved: `raise_like/2` looks in
the original for a part that lowers to each term it prints, wherever it
sat, so `if a != [] or b != [], do: x, else: false` becomes `(a != [] or
b != []) && x`. Only a strict operator the rewrite builds prints as
`&&`, `||` or `!`, no different on a boolean left operand. The lookup
needs no proof beyond that it returns, as `raise_like/2` keeps only a
candidate that lowers back.

**What would closures in the core buy, and what would they cost?** Less
than the pipelines suggest. The rules people reach for over `Enum`
reorder a closure's calls: `xs |> Enum.map(f) |> Enum.map(g)` calls
every `f` before any `g`; `Enum.map(xs, &g.(f.(&1)))` alternates them.
The fused form keeps burnish's relation only where the reordering cannot
show: `g` never raises and makes no calls, or `xs` is a list and `f`
never raises and makes no calls. Either needs the closure's body, for
`total?` to judge; the second also needs a list, which only a literal or
a call known to return one gives. Over the workspace and the corpus,
`length/1` compared with zero takes a variable 197 times, a field 73,
`Access.get/2` 11, a list literal 8, and a call that returns a list
(`Repo.all/1`, a module's own) a handful. A class analysis of proper
lists would have almost nothing to feed it, and a guard `is_list/1` does
not tell a proper list from an improper one, which `length_zero_proper`
needs.

A closure's body could join the core as a binder, `{:fn, x, body}`, and
its meaning law holds for any `body` (`test/laws/closures_test.exs`):
over a proper list, the body's outcome for each element in turn, the
state threaded through and the first raise ending the map, is what
`Enum.map_reduce/3` gives with a closure computing that outcome. Lynx
translates the closure to a pure Lean function and the dispatcher's call
of it to that function by a generated lemma, so the proof is an
induction on the list with no dispatcher depth to bound. The one
subtlety is an outcome that is no result, which the closure throws and
the enumeration catches as itself. Fusion is proved too:
`Enum.map(Enum.map(xs, f), g)` is one pass over a proper list whenever
either body is `total?/1`, whatever the other. That needed `total?/1`'s
claim strengthened to say the value is the same in every state, as in
the fused pass a total body runs after calls the second body made.

The cost is the engine's. Binders are what the e-graph was built to
leave out: a rule under a binder must respect what it captures, and
members of a class may differ in their free variables, so each needs its
own congruence and capture condition. And there is little to fuse: of
some two hundred chains of two `Enum.map/2` calls over the workspace and
the corpus, none has a body `total?/1` holds of, as nearly every body
calls a function or does arithmetic, which raises on a non-number.

Respelling a closure fares no better. `fn x -> f(x) end` and `&f/1`
behave alike when called but are different values, in Lynx's model too
(a function is its module, name, arity and captures), so they differ
under `==` and in a message. An equation between `Enum.map(xs, fn x ->
f(x) end)` and `Enum.map(xs, &f/1)` would hold only for callees that
only apply the function, proved per callee, for an `f` no law can range
over.

**Which relation should a formatter keep?** The strict one, on the
evidence so far. "Raises iff the original raises" would admit the
`Map.new/2` rewrite above, but a `rescue` clause, a supervisor's restart
log and a test's `assert_raise` all tell exceptions apart.
`test/laws/relation_test.exs` makes it concrete: `:a + 1` and `hd([])`
both raise, but under `catch :error, :badarith` the first returns and
the second raises, so contexts do not keep the weaker relation. Allowing
a different failure only where nothing catches needs the context, which
a formatter rewriting one expression at a time does not have. The rules
the strict relation rejects are few in the code counted, and each would
need a fact about its operands (a list, a one-argument function) the
syntax does not give; that, not the relation, keeps them out.

**Can a map built from `Enum.map/2` be one call of `Map.new/2` under the
strict relation? (2026-12-12)** Yes, when the function takes one
argument by its syntax. By its own definition `Map.new(xs, f)` is
`Enum.map(xs, f)` then `:maps.from_list/1` on anything but a map, and
`Map.new/1` and `Enum.into(_, %{})` of what `Enum.map/2` returns are
`:maps.from_list/1` too, so both sides make the same call. No fact about
`xs` is needed, and the one about `f` (arity one, which `Map.new/2`
checks even on an empty `xs`) is syntax. The answer above ("each would
need a fact about its operands") was wrong here: it held for
`Enum.map/2` against `:lists.map/2`, not against the callee's own
definition. `Burnish.Fusion` does it; `test/laws/fusion_test.exs` proves
the equations from the modules' code.

On a map that is no struct, `Map.new/2` walks `:maps.iterator/1`, which
Lynx models as the pairs in `:maps.to_list/1`'s order (on the BEAM, 50
random maps up to 20,000 keys agreed too), and `Enum.map/2` folds over
the same pairs. Lean cannot see `:maps.next/1`'s result shrink, so Lynx
bounds the walk by the dispatcher's call depth, one level a pair, while
the fold reaches `f` at a fixed depth through two of `Enum`'s closures;
a closure that itself calls closures can then exhaust on one side only.
The equation is exact for an `f` whose calls stop depending on the depth
past some `k`, at a depth past `k` and the map's size. Every closure
that returns on the BEAM, which has no depth, is such an `f`, but Lynx
cannot prove that of an arbitrary one.

Sets follow (2026-12-12): `MapSet.new(xs, f)` is `Enum.map(xs, f)` then
`:sets.from_list/2` on any `xs`, so no depth bound is needed, and
`MapSet.new/1` of a list is the same call. The equations sit in two law
groups, as `Enum.into/2` calls `MapSet.new/1`, which calls `Enum`, a
module cycle Lynx refuses: one cuts `MapSet.new/1` off to show
`Enum.into(_, MapSet.new())` calls it, the other never reaches
`Enum.into/2` and proves what it does. Of the 160 sets built from
`Enum.map/2` over the workspace and the corpus, 159 fuse; the other maps
by a variable.

On the corpus the formatter now changes 207 files, up from 187, fusing
29 pipelines; on the workspace it fuses about 90. A quarter of the
one-line pipelines it reaches use a capture like `&{&1.id, &1}`,
admitted when `&1` is its only placeholder. A variable `f` stays a call,
as it may hold a function of any arity.

**Can an indexed map be one call of `Enum.with_index/2`? (2026-12-12)**
On a proper list, yes: `Enum.with_index(xs, f)` calls `f` on each
element and index in turn, as mapping over `Enum.with_index(xs)` does
(`test/laws/indexed_test.exs`), and `fn {x, i} -> body end` becomes
`fn x, i -> body end`, which binds the same variables. Anywhere else
the call order differs: the pipeline enumerates first and maps after,
the fused call maps as it enumerates, so a stream's calls interleave
with `f`'s, and an improper list raises after `f`'s first calls. Under
`:same` the subject must be a proper list by its syntax: a list literal,
or `String.split/2` on a literal pattern other than `""` or
`Tuple.to_list/1`, each proved to return one or raise. `Enum` calls are
the commonest list-returning subjects but go through the `Enumerable`
protocol, which the laws cut off, so none is in the table. Of the 147
indexed maps over the workspace and the corpus, 8 fuse under `:same` and
98 under `:raises`; the rest take a nested pattern, several clauses or
a capture.

**Where does the smallest code read worse? (2026-12-12)** Run over the
workspace under `:raises`, every rewrite was sound, but some only
looked smaller. Four changes came out of reading them, all on the
untrusted side:
- A junction of a boolean and a value (`lookup(t, k) == [] &&
  insert(t, row)`, `verify(p) == true || {:error, e}`) returns two kinds
  of value where the `case` it came from read as a choice. The formatter
  refuses to make one; a variable on the right is taken to be a boolean,
  a value on the left is a default (`salt || nonce`).
- A junction whose operand runs over several lines reads worse than the
  `if` it came from, and is refused too.
- `unless a == b do x else y end` became `if a == b do y else x end`,
  moving a short error branch after a long body, where
  `if a != b do x else y end` weighs the same. Extraction now breaks
  ties by the author's branch order before the count of new nodes.
- `if is_nil(x), do: nil, else: f(x)` became `if !is_nil(x), do: f(x)`.
  `Lower` now reads `is_nil(x)` as `x == nil`, the macro's expansion
  (proved in `test/laws/meaning_test.exs`), so it becomes
  `if x != nil, do: f(x)`.

Of the first run's changes, 101 went and 27 came, the reordered
branches and `!= nil` among them.

**What does an opt-in looser relation buy, and where does it live?
(2026-12-12)** The formatter's `:relation` option, `:same` or `:raises`,
set in `.formatter.exs`, which `mix format` hands every plugin, so a
project or one of its directories chooses it. Under `:raises` a rewrite
keeps every value and whether the code raises, not which exception nor
what it calls before raising; as a `catch` tells those apart, the option
is the user's claim that no caller does, not a fact burnish proves. It
lives in `Burnish.Fusion`, not `Burnish.Check`, as the one rewrite it
admits so far, `Enum.map/2` piped into `Enum.join/2` as
`Enum.map_join/3`, rewrites a call the engine never sees. The pipeline
calls `f` on every element before converting any result to a string,
while `map_join` converts each as `f` returns it, so a result
`String.Chars` refuses raises before `f` sees the next element. The two
are equal when `f` returns binaries, which the syntax does not show.

The law (`test/laws/join`) proves the relation from `Enum`'s code on
anything `is_list/1` accepts and on a map that is no struct, for an `f`
whose calls stop depending on the depth, as both sides call `f` at
different dispatcher depths. Ranges are left to the property test:
`Enum` reaches them through depth-bounded recursions with guards over
any term, and the proof would cost much more. A struct or other
enumerable goes through the `Enumerable` protocol, which the group cuts
off; that both functions enumerate it in the same order rests on the
protocol's contract.

Measured: `:raises` adds 88 calls of `Enum.map_join/3` in 63 workspace
files and 41 in 29 corpus files, every one idempotent. Most of the
functions joined return binaries (interpolation, `String` functions,
`to_string/1`), where the rewrite is exact; the relation lets the
formatter take the rest, which it cannot tell apart.

Writing the law found a gap. Lynx audits the axioms of each law's proof,
but a postlude theorem no law uses, like the equations `Defaults` and
`Fusion` rest on, is only elaborated, where `sorry` is a warning. None
had one; `test/burnish/postludes_test.exs` now refuses one.

**What does burnish do to a project that adopts it? (2026-12-13)** Run
as the plugin, under `:raises`, in seven of my projects (heddle,
presubmit, pentiment, beam_spy, roux, quail, argus), then compiled with
warnings as errors and tested: every project kept the tests it passed,
and a second run changed nothing. A forced `mix format` took 0.1 to
0.4 s longer on the small projects and 0.7 s longer on argus's 1,611
files, on a loaded machine. The one wrong-looking change was in argus's
`test/fixtures`, which are written in a shape on purpose for argus's own
tests: `Enum.find(xs, nil, f)` lost its default, and with it the
`Enum.find/3` the fixture tests. That needs no proof to refuse, only a
way to say "not here": the `:exclude` option, matched against the
`:file` `mix format` hands the plugin. `mix format` caches by mtime, so
a project adding burnish runs `mix format --force` once.

**Can burnish rewrite code that binds variables? (2026-12-13)** Yes,
for `case` and `with` over the patterns most code writes. The search for
a rewrite worth showing in real code kept landing on the same shape:
Ash's `Ash.Type.Union` casts with two nested `case`s that each hand back
what they don't match, which is a two-clause `with`; Pleroma's
`SideEffects` writes `with {:ok, o, m} <- f(o, m) do {:ok, o, m} end`,
which is `f(o, m)`. Neither is a boolean rewrite, so the core needed
binders.

The core's `{:case, s, clauses}` evaluates `s` once and binds it as the
subject, under the key `0`, which names no source variable. The clauses
are a chain of `{:match, pattern, then, else}` ending in `{:fail}`,
which raises the `case_clause` an unmatched `case` raises, or in
`{:subject}`, which gives the subject back as a `with` does. So a `with`
of `n` clauses and no `else` is `n` nested `case`s whose fallback is the
subject, and the rewrite from nested `case`s to a `with` is the identity
on the core: only the printer chooses. Patterns are variables, `_`,
literals matched with `===`, list cells and tuples. A pattern that names
a variable twice compares the two in Elixir and not in the core, so it
doesn't lower; neither does a pin, a map, a guard or a match inside a
pattern.

Binders changed what a call is. A call's answer was keyed by its code
and the calls before it, which was enough when nothing bound a variable:
two evaluations of the same code saw the same variables. Under a binder
the same code can run with different values (`case a do x -> g(x)
end` against `case b do x -> g(x) end`), so the world now also sees the
values of the variables the code names, or every binding where it
calls `binding/0`.

Four checker rules cover the two examples, each with its theorem:
`match_var` (a clause `x -> x` gives back the subject), `match_self` (a
clause whose body builds its pattern again gives back the subject),
`match_same` (a clause whose body and fallback both give back the
subject is the subject) and `case_subject` (a `case` whose clauses give
back the subject is the subject). `match_self` holds only where the
pattern binds each name once and never binds `0`, and where rebuilding
gives back the very value matched. Proving it found two places where it
doesn't. A literal pattern matches with `===`, which is not Lean's
equality on terms Lynx's model leaves in a non-canonical form, so only
atoms, integers and `[]` count as rebuilt by themselves. And
`list_to_tuple/1` raises on a list too long for a tuple, so a tuple
pattern counts only up to 255 elements, which the checker counts
itself.

Whether the core's `match/3` matches as Elixir's `case` does is a claim
about Elixir, like which calls evaluate their arguments: the patterns
are syntax, which a law cannot range over. A property test in
`test/burnish/lower_test.exs` runs both on patterns and values from the
same few leaves, with values built in each pattern's shape so most
cases get past the shape and turn on the variables. Its first version
drew values on their own, rarely matched a shape, and missed a real
bug: `_name` lowered as `_`, but `{_z, _z}` matches only a pair of
equal values. `_name` now lowers as a variable, so naming it twice is
refused like any other.

Which rewrites the formatter takes is taste, kept apart from the proofs.
It takes a `case` to a `with` only when each clause binds something, as
`with nil <- find(x)` reads as a test of values that the `case` showed
better, and counts a `with` among the conditionals a discarded
statement must stay. burnish's own Lynx-translated modules keep their
`case`s, as their proofs follow each translation clause by clause; the
test that formats burnish with itself runs without the binder rules.

**Can burnish rewrite the loops real code writes by hand? (2026-12-13)**
Five of them, each proved from `Enum`'s and `Map`'s own code:

- A `case` on `Map.fetch/2` that gives back the value, or a literal where
  the key is missing, becomes `Map.get/3` (Phoenix's presence tracker).
- A list `Enum.reduce/3` that conses up from `[]` and is reversed becomes
  `Enum.map/2` (Lightning's run history, Glific's export).
- The same with a step that skips some elements becomes a `for` with a
  filter (Glific's out-of-office days).
- A reduce that counts with `Map.update(acc, key, 1, &(&1 + 1))` becomes
  `Enum.frequencies_by/2`, or `Enum.frequencies/1` where the key is the
  element (Credo's line endings check). A count of what `Enum.map/2`
  returns becomes a count by the function (Glific's survey results).
- Under `:raises`, values appended per key with
  `Map.update(acc, key, [value], &(&1 ++ [value]))` become
  `Enum.group_by/3` (kafka_ex's round robin assignment).

None of them goes through the engine. They rewrite syntax with a body,
which the core keeps opaque, so they live in `Fusion.fuse/2` on the
formatter's path, beside the `:raises` fusions, and `fuse/1`, which
lowering uses, is unchanged with its proofs. `fuse/2` runs them until
none applies, as one can open the way to another: Glific maps and then
counts, which becomes one count by the mapping function. Each makes the
code smaller, so this ends.

Each law quantifies over closures standing for the parts the rewrite
moves: the step's condition, the values it conses, the key. The reduce
and the map or `for` call those closures at the same dispatcher depth,
so the reversed laws hold for any closure. A `for` compiles to the same
`reduce` followed by `:lists.reverse/1`, which made the filtered case
the same proof as the plain one. The counting and grouping laws compare
a call made directly with one made through `Enum`'s own closure, a level
deeper, so they hold for closures whose calls stop depending on the
depth, as the join law does.

The two that gather into a map rest on an invariant rather than on
steps being equal. From a map of integer counts, `Map.update/4` adding
one is `Enum.frequencies/1`'s own step, and that step never raises, so
a count can wait for every call `Enum.map/2` makes first. Appending per
key and `Enum.group_by/3` don't build the same map at all:
`group_by` reverses the list and prepends, so it binds its keys in the
order of their last appearance, where the reduce binds them in the
order of their first. The law says the maps are equal by `===`, from
their lookups (`map_compareExact_eq_of_lookup`), not that they are the
same term. Proving it needed a Lynx fix: `group_by` keeps a deprecated
clause that calls `Dict`, which Elixir 1.20 no longer has, and Lynx
loaded a callee's module before it looked at the cutoffs.

The laws cover proper lists. On another enumerable both sides run the
same `Enumerable.reduce/3`, with steps whose results agree, which a
property test checks with a stream whose elements send messages, so the
interleaving of the enumeration's effects with the step's is checked
too. `group_by` is the exception: it enumerates everything before its
first step, which is why it needs `:raises`, along with the different
exception an unmatched element raises.

The syntax checks carry the rest. A step reads its accumulator only
where the shape says; any other mention of the accumulator's name, or a
call of `binding/0` or `var!/1`, which could reach it, keeps the
reduce. That a call in the step is not a macro that reads it some other
way is the same claim `Positions` makes for every call. Keys and values
of `group_by` are variables the pattern binds once, so calling them in
the other order changes nothing, and the pattern keeps every other
variable as `_`, as a variable named twice would compare.

Run over the real files, every rewrite landed and a second run changed
nothing, except in Credo's counter and ex_doc's listing, which hold a
comment inside the reduce: the formatter leaves an expression with a
comment in it alone. Without the comment, both rewrite. ex_doc's then
reads worse: its subject is a pipe, which the `for` prints inside its
generator. Whether to take such a rewrite is the formatter's taste,
and it doesn't weigh this yet. Built
code takes only the line of what it replaces, so the comments around it
stay where they were.

## Questions open

**How are calls modelled?** Partly answered. A rule about a call is
sound when the call's result has the needed type whatever its arguments,
and Lynx proves that from the callee's code: `Map.has_key?(m, k) == true
→ Map.has_key?(m, k)` and its `Keyword` twin hold because `is_map_key/2`
and `:lists.keymember/3` return a boolean or raise
(`test/laws/calls_test.exs`). Two limits showed.
`String.starts_with?/2`, `Enum.member?/2` and `Enum.empty?/1`, the
predicates the code writes most, reach the `Enumerable` protocol, a
cycle between modules Lynx cannot translate. `String.contains?/2`
translates but reaches a model of `:binary.match/2` that exhausts on a
compiled pattern (`docs/lynx-limitations.md`). The String predicates
came within reach by narrowing the claim to a literal string pattern, a
binary, for which each returns a boolean or raises whatever its subject.
The group cuts off every `Enumerable` implementation but `List`'s, and
`IO`, called only from clauses a binary pattern never reaches, so the
cycles go. They reach four workspace files. The `Enum` predicates stay
out, as the syntax does not type their enumerable. `x in [a, b]` over a
list literal expands to `:lists.member/2`, a boolean whatever the
elements, but reaches two files, too few for a law. And `length(xs) == 0
→ xs == []` is wrong in general: it changes the outcome on an improper
list, which no guard tells apart.

The engine's side is half done. The core's call form, `{:call, code}`,
is an opaque leaf for code the core does not model, so rules apply
around calls: `if !valid?(x)` swaps its branches. Evaluation threads a
state: a world answering each call by its code and the calls before it,
and a log of the calls made. Two expressions are equivalent when they
give the same result and state in every world: the same calls, in the
same order, and the same value or exception. So a world may react to
everything the program has done; the model assumes only that a real
call's result depends on what it is and what came before. A call's
result is unknown, so no rule may assume its type, and `total?` means
"never raises and makes no calls": `a && a → a` needs it, as `f() &&
f()` calls `f` twice.

Code that binds a variable (`=`) is not lowered, as the binding could
reach code the rewrite moves, unless it is a whole scope Elixir keeps
the binding to: an `if`'s or `unless`'s clause, any clause's body (a
`cond`'s, a `case`'s), or the right operand of `&&`, `||`, `and` or
`or`, which run in a `case` clause of their own. A `case`'s subject is
no such scope (its bindings are seen after it), and a clause's head, a
`cond`'s condition, is still looked in. Inside such a scope, it is a
call like any other code. A rewrite that moves it out of its scope (`if
c, do: b, else: b` to `b`) prints code that does not lower, which
`Rewrite.valid?/3` refuses; the lowering law says code that lowers holds
no match outside the scopes its law file states. That reaches
thirty-eight more files of the workspace and the corpus: `if c do nil
else ... end` with a multi-line binding `else`, now `if !c do ... end`;
`unless c do ... else ... end`, now an `if` turned around; and a `cond`
of one condition and `true`, now an `if`. The property test that formats
generated code found `and` and `or` missing from the list, as it writes
a `&&` on a boolean as `and`, whose right operand `Lower` then refused.
`Lower`'s test for a match now also stops at these scopes inside opaque
code (a function's body in a call's arguments, say), as the law's does:
four files more, each a default dropped from a call that passes a
function binding a variable.

Calls now have result types where one is proved. `returns_boolean?/1`
names Kernel's type checks, by name and arity, and `Map.has_key?/2`,
`Keyword.has_key?/2` and `Keyword.keyword?/1`. A world answers such a
call with a boolean or a raise (any other answer is no answer), so
`boolean?/1` holds of it and every rule needing a boolean operand
applies: `Map.has_key?(m, k) == true`, `!!is_atom(x)`, `if x < y, do:
true, else: e`. Each entry's law is that the function, from its own
code, returns a boolean or raises whatever its arguments, and the law
file does not compile unless its laws name exactly the table's entries.
Left out for want of a proof: `is_struct/2` and `is_exception/2`, which
raise an `ArgumentError` Lynx cannot follow, and `MapSet.member?/2`,
which reaches a model of `:sets` that exhausts
(`docs/lynx-limitations.md`). That the code calls the function it names
is a claim about the file: Kernel's imports cannot be shadowed without a
compile error, and the formatter leaves alone an expression calling a
module by a name the file aliases elsewhere.

Counted by the call in a boolean shape a rule simplifies (`== true`,
`!!`, the condition of an `if` with a `true` or `false` branch), the
calls left untyped are mostly not predicates (`Access.get/2`, far ahead,
then `Keyword.get/2`). The predicates `Code.ensure_loaded?/1` and
`function_exported?/3`, about a dozen sites each, have no law: Lynx
answers whether a module is loaded only for modules a law declares (its
`function_exported/3` does not return for any other) and does not model
`:code.ensure_loaded/1`, so "returns a boolean whatever the module"
cannot be stated, though both do.

A module's own predicates are the next source of types. Taking every
call whose name ends in `?` for a boolean, as an upper bound, simplifies
some twenty more workspace files, about half through a predicate the
same module defines (`same_store?`, `job_exists?`, `has_metadata?`): `if
same_store?(a, b), do: x, else: false` is `same_store?(a, b) && x`. But
the name is no type: `literal_equal?/2` in argus returns `:unknown` from
one clause, so the upper bound would wrongly rewrite `if
literal_equal?(o, v) == true` to `if literal_equal?(o, v)`. Sound
inference asks `Core.boolean?/1` of each clause's lowered body, a
greatest fixpoint over the module's functions (a recursive call assumed
boolean is sound for every run that returns), excluding clauses with
`rescue`, `catch` or `after`, a non-matching clause raising. Prototyped
over the workspace, it reaches no file: the predicates found return
their boolean through `Enum.any?/2`, `MapSet.member?/2` or a guarded
`case`, which the core does not type, or sit in a file of several
modules, where `locals/1` trusts nothing. It stays out until the core
types more. A guarded `case` whose every clause returns a literal
boolean returns a boolean or raises, as does `match?/2`, which expands
to one; prototyped as calls `returns_boolean?/1` names, they reach one
workspace file (in two copies), `if match?(%_{}, a) or match?(%_{}, b)
do true else ... end`, which reads no better as an `||`, so they stay
out too.

The ordering comparisons began in that table and moved into the core as
`{:op, :lt | :gt | :le | :ge, a, b}`: Erlang's term order is total, so a
comparison of any two terms returns a boolean, never raises, and is its
complement negated (`!(a > b)` is `a <= b`, floats and integers alike).
As calls they could only be typed; as operators, a rule can negate them.
The negated comparisons were burnish's own, in the workspace, not the
corpus: `if offset > size, do: nil, else: x` turned around to `if
!(offset > size)`. The rewrite now prints `if offset <= size`, and an
`!` printed over parentheses costs one more, so a condition that does
not fold (`if a or b, do: nil, else: x`) is no longer turned around.

The corpus has few sites for it: nineteen, eight of them in tests, in
`assert`'s arguments. In library code the boolean shapes hold mostly
fields (`user.is_disabled == true`, 140 of 643), `Access.get/2` (116)
and variables (82), whose types only inference could give. The cheapest
inference, a variable a guard holds to `is_boolean/1`, taken as a
boolean throughout its file, reaches at most four workspace files; the
guards are mostly on validators, whose bodies do not test the variable.
