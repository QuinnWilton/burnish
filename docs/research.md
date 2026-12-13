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
          source′ ◀─print─ AST′ ◀─validate─ raise ◀─ check (trusted) ┘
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
- **Raise, validate and print**: the checked expression goes back to
  AST, reusing the original's layout (untrusted), and
  `Burnish.Rewrite.valid?/3` accepts the AST only if it lowers to
  exactly the checked expression. It then goes through
  `Code.quoted_to_algebra/2`, so the output is formatted as `mix format`
  would format it.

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

- **The core's analyses** (`core_test.exs`): `integer?/1` is sound
  (every value is an integer) and `total?/1` is sound (evaluation
  returns), by induction over the expression.
- **Congruence** (`semantics` postlude, `replace_congr`): replacing a
  subexpression with one that evaluates alike leaves the whole
  evaluating alike. A rule proved at the root holds anywhere.
- **The whole trusted path** (`check_test.exs`, `valid_sound`): any AST
  the validator accepts in place of the original, however it was built,
  lowers to a term that evaluates as the original's does, in every
  environment and world; and `Rewrite.rewrite/2` returns only ASTs the
  validator accepts (`rewrite_valid`). With the lowering laws below, the
  printed code means what the read code meant.
- **The checker** (`check_test.exs`), with one theorem per rule: for
  any steps at all, what
  `check/2` accepts evaluates as the original does.
- **The union-find** (`union_find_test.exs`): `find/2` returns from every
  id and is idempotent; `union/3` joins its two classes, keeps every
  class it had joined, and joins nothing else.
- **Where the formatter rewrites** (`positions_test.exs`): every
  position `Burnish.Positions.positions/1` gives, and so every
  expression the formatter tries, is evaluated as code, by a table the
  law states of which parts of each form Elixir evaluates: a function's
  body and not its head, a match's right and not its pattern, nothing in
  `quote`, a call's arguments only if it evaluates them. And
  `Positions.put/3` replaces the code at its position and nothing apart
  from it (a lens law and a frame law).
- **Lowering** (`lower_test.exs`, `meaning_test.exs`): each form
  `lower/1` models lowers to a fixed core term, given what its parts
  lower to; each form lowered to something other than itself (`unless`,
  an `if` without `else`, a one-condition `cond`, `&&`, `||`) means that
  term, run over any operands; a literal lowers to itself and a variable
  to its name, if it is written in source; and code that lowers holds no
  match (`=`) anywhere, so every variable it reads has one value.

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
`lynx-limitations.md`), so termination is a theorem, not a `termination_by`. With
the checker in place, though, an engine bug costs a missed
simplification and never a wrong one, so laws about the engine buy
completeness, not soundness; Lynx's effort belongs on the trusted path
(rules, analyses, checker, lowering). The rest of the engine is also
hard to bring to Lynx as written: `Enum` on an arbitrary enumerable does
not translate, and a closure argument lifts a function to the `apply`
level (see `lynx-limitations.md`).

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

**How does the engine produce the steps?** From a proof forest: every
union records its reason (a rule, or congruence), and `explain/3` walks
the path between two members, turning a rule edge into a step (forwards
or backwards) and a congruence edge into the explanations of its
children, one path deeper. A backward step names the left side it
restores, as going from `0` back to `x * 0` loses `x`; the checker
verifies the rule rewrites that left side to exactly the subterm in
place, and its law still holds for any steps.

**Can a class's analysis justify a step the checker decides on a
term?** Yes, through witnesses. A class is integer-valued if any member
is, but the checker decides `integer?/1` on the concrete subterm in
front of it. So each class keeps, per side condition, a member whose
own syntax shows it, built from its children's witnesses; a rule is
instantiated with witnesses, and the explanation carries the original
subterm to the witness through congruence before the rule applies. Over
2,000 random expressions the engine simplified 884 and the checker
refused none.

**What does running it over real code show?** Run over the corpus
(5,082 files of real Elixir projects), the first version rewrote five
files, and every rewrite was in a place where code is data:
`Ash.Expr.expr(1 + 1)` (a macro that reads its argument's AST) became
`Ash.Expr.expr(2)`, and `assert x == 4 + 45` (whose failure message
quotes the expression) became `assert x == 49`. The proofs are about
evaluation, but whether an argument is evaluated is decided by
lowering, outside them, and without compiling any call may be a macro.
The formatter now descends only into arguments known to be evaluated
(`Kernel`'s functions, the forms that run their blocks, Erlang modules
and standard modules that define no macros), and it rewrites nothing in
the corpus. That descent is now `Burnish.Positions`, written so Lynx
translates it and proved to keep to a stated table of what Elixir
evaluates (`positions_test.exs`); writing it out showed one slip, a
pipe's right call tried as an expression of its own though the pipe
adds an argument to it. A file it does not rewrite comes out byte-identical to
`mix format`'s output: every file of roux, argus and burnish does.

**Is the table of what Elixir evaluates right?** Reviewed against
Elixir 1.20, it had two holes, neither of which the corpus's rewrites
fell into. It knew calls by name, not arity: `put_in/3` is a function
but `put_in/2` is a macro that reads its first argument as a path (as
are `get_in/1`, `update_in/2`, `pop_in/1` and `get_and_update_in/2`),
and an import may bring in a macro with a Kernel function's name at
another arity. And it trusted `Enum`, `Map` and the other standard
modules by name, though `alias My.Map` (or `alias X, as: Map`,
`require X, as: Map`, or a nested `defmodule Map`) makes `Map` another
module, whose calls may be macros; 67 corpus files alias such a name.
Calls are now known by name and arity, the standard modules are those
that define no macros in the Elixir compiling burnish, and a name the
file aliases elsewhere is distrusted. A file that calls an Elixir
module written as an atom (`:"Elixir.Foo".bar(...)`) is left alone,
as is `Kernel` written so, which interpolation uses for the macro
`to_string/1`. A file that overrides Kernel's imports
(`import Kernel, except: [max: 2, min: 2]`) is left alone too, as a
name it takes out may come back as another module's macro. Taking
such files, and the few that write an interpolated charlist as a call
to `List`, as any other would reach twelve more files at most, most of
them copies of Elixir's own `Enum`, `String` and `Macro`; doing it
soundly would mean distrusting each name taken out, over the table, so
they stay alone.

A local call is the commonest call the table distrusts, though it is
no macro where the file's module defines a function of that name and
arity with `def` or `defp`: Elixir refuses to compile a call that an
import (of a macro or a function) and a local function both define
("imported M.foo/1 conflicts with local function"), and a module cannot
define one name and arity as both a function and a macro. So
`Positions.locals/1` lists those functions, an arity for each default a
head leaves out, and the table trusts a local call to one. It stays out
of the laws, as `aliased/1` does: the law holds for any list. It lists
nothing for a file of several modules (a call in one may name the
other's function and be an import), or a `def` that a `quote` writes
for another module. In the workspace it reaches four more files; most
calls of the kind sit in files with a second module (a `defimpl`
beside its struct) or call a function another module defines.

The rest of the table holds, and errs on the side of not rewriting:
a `cond` condition, a `receive` timeout and the code in `unquote` are
evaluated but never rewritten, nor are the arguments of `in`, `is_nil`,
`..` or `then`, which are macros. Two such macros are now in it: `<>`,
whose operands are code wherever it is (in a pattern, where it is not,
no position reaches), and `defimpl`, whose body is a module body as
`defmodule`'s is. Code in an implementation beside its struct, and in
a string concatenation, was out of reach: eight more files of the
workspace and the corpus (`if(path, do: path, else: [])` is `path ||
[]` inside `URI`'s `String.Chars` implementation). The other
macros that evaluate their arguments (`is_nil`, `in`, `then`, `tap`,
`to_string`, `raise`), taken all together, would reach one file more,
so they stay out rather than each be reviewed. What it cannot see is what a
macro injects: a `use` that imports a macro with a Kernel function's
name at another arity, aliases a standard module's name, or overrides
`Kernel` would go unnoticed. Without expanding macros the formatter
cannot know; that is the one assumption the table still makes.

**Which rules are worth proving?** Not the arithmetic identities: `x + 0`
and `x * 1` occur five times in the corpus's library code, and constant
folding hides intent (`60 + 60 + 345` says where `465` came from). The
patterns that do occur compare with booleans (`== true` 209 times,
`== false` 233, `!!x` 52) or test emptiness (`length(x) == 0`, 45). Each
rewrite is sound only for a value of the right type: `x == true → x`
needs `x` boolean, and `length(x) == 0 → x == []` needs `x` a list, as
`length/1` raises where `==` does not. Most of them compare a variable
or a field that may be `nil`, where `== true` is a deliberate strictness
check; only nine compare a `?` predicate's result. The rules worth
proving next need result-type facts about calls, which is where Lynx
can prove a library function's result type (that `Map.has_key?/2`
returns a boolean for a map, say) and the formatter can use it.

Counting shapes rather than guessing pointed somewhere else: the most
common rewritable shape in library code is `unless ... else`, which
Elixir 1.20 deprecates. It needs no new rule. `unless c` lowers to
`if !c`, as `Kernel` defines it, and the proved `if_not` swaps the
branches; twice, it turns `unless !c` into `if c`. An `unless` without
an `else` stays, as an `if` would need the negation back.

Result types for calls, by the same count, were not worth it then:
about fifteen sites compare a standard predicate or a comparison with a
boolean (they are now typed; see "How are calls modelled?"). The 177 `x == true` compare a variable or a field, and 35
compare a predicate of the project's own, whose result type is unknown.

The shapes counted since, and where they led:

- An `if` with one boolean literal branch (about eighty) became `&&`
  or `||`. Over a non-boolean condition only the negated forms are
  sound (`!c && x`), and they read well only when `c` negates without
  parentheses and `x` reads as a boolean: the matcher proposes them only
  then, as the checker need not care.
- A nested `if` sharing its `else` (fourteen) merges over `&&`, which
  needed regrouping (`a && (b && c)` prints its parentheses) and a cost
  that counts an `if`'s `do` key, as the code does.
- A `cond` of one condition (nineteen; credo's `CondStatements`) is an
  `if` in the core, and is printed as one: a respelling, no rule.
- Not worth it, or not sound: Elixir's strict `and`, `or` and `not`
  are common, but the one shape a rule would change, `if not c ...
  else` (about twenty), needs `c` to be a boolean, and it is mostly a
  call. Ordering comparisons give three `max`/`min` shapes and no
  negated ones. `length(x) > 0` (forty; credo's
  `ExpensiveEmptyEnumCheck`) is not `x != []` on an improper list, where
  `length/1` raises. A `case` over `true` and `false` (about forty)
  raises on a non-boolean, as an `if` would not; one over `nil` and a
  variable binds that variable.

**How much does it slow `mix format`?** Timed file by file over argus,
roux, burnish and ash (2026-12-12, one process): burnish takes twice
what Elixir's formatter alone does. Half the files cost it under a
millisecond and ninety-nine in a hundred under 25; the slowest, ash's
265 KB `changeset.ex`, half a second against Elixir's fifty
milliseconds, as burnish lowers and saturates each position and parses
back each rewrite it prints.

**Is a formatter's output stable?** Checking that burnish's output is
stable under a second run found that Elixir's own formatter is not, on
one shape of call: since 1.19, a call without parentheses whose first
argument is a multi-line call with two or more keywords, followed by
two or more keywords of its own, takes two passes to settle. Elixir
1.18 settles it in one. Over the workspace, every file whose output a
second run changes is now one Elixir's formatter alone changes on a
second run. The last of burnish's own came from printing the whole
file through `Code.quoted_to_algebra/2`: its normalizer wraps a keyword
argument before a do-block as a list literal, which prints bracketed
when a comment sits among the arguments, so the parser's code is now
printed as the parser gave it and only the rewritten code normalized.
Another was a rewrite that keeps code it could itself rewrite:
`Enum.map_join(xs, "", fn ys -> Enum.join(ys, "") end)` drops the
outer default, which moves the function to another argument, so the
inner call's position from before names nothing, and only a second run
dropped its default. The formatter now repeats its pass over the code
as rewritten until a pass changes nothing; each rewrite makes the file
lighter, so the passes end.

**Can lowering and raising be proved?** Raising can, and the proof
shaped the code. The law: for any printable core term and any original
AST, lowering what `raise_like/2` builds gives back exactly that term.
Proving it directly would mean reasoning about how the original's
layout is reused; instead `raise_like/2` checks its own reuse, lowering
the candidate and building afresh with `raise_ast/2` if it does not
give back the term, so the proof needs only `raise_ast/2`'s round trip
and that nothing raises (`lower/1` is proved never to raise, on any
input). It is the checker's pattern again: untrusted cleverness,
checked by a small proved function. The first attempt to translate
`Burnish.Lower` found that Lynx cannot reach `map[key]`, `Keyword`,
`Enum` or `with ... else`, so the module is written in the shape the
proofs need (`lynx-limitations.md`).

What no law reaches is Elixir itself. Which parts of a form Elixir
evaluates is a table the positions law states, and which calls evaluate
their arguments is a list (`Kernel`'s functions, Erlang modules, the
standard modules that define no macros); the law proves the formatter
keeps to them, not that they are Elixir. `Core.eval/3` is a shallow
embedding: it evaluates each operator with Elixir's own, a literal to
itself and a variable by looking it up, so these hold by construction
rather than by proof. That reading every variable from one environment
is sound rests on Elixir's scoping: code with no match binds nothing
outside the clauses of a `case`, `fn` or `with` inside it, as the
`binds_nothing` law's premise; a macro the formatter cannot see past
could still expand to a binding (`var!(x) = ...`). A call's result is
assumed to depend only on its code, the environment and the calls made
before it, which every world the proofs quantify over allows. And the
printer and parser must keep the AST. The printer does not: Elixir prints
`(!if c do a else b end) + 1` as `!if c do a else b end + 1`, which
parses as `!((if ...) + 1)`. Elixir's own `mix format` does the same to
hand-written `(!if c do a else b end) + 1`, changing what the program
does. Over random expressions the formatter's own printing path changed
about one in fifty. So the formatter parses
back what it prints and keeps the original code if the AST differs, and
a property test runs the whole pipeline, from source text to source
text, checking that the result evaluates as the input did. The trust
base is Elixir's parser, used to check the printer, and `Core.eval/3`
matching the compiler on the forms lowered.

**Can the pieces be proved as one?** Yes, by validating rather than
verifying the last step. Each piece had its own law: the checker keeps
meaning, raising lowers back, each form means its core term. But they
met only in the formatter's glue, which took the engine's word that its
term was checked. CompCert's answer is one top-level theorem composing
every pass's; here the glue became `Burnish.Rewrite`, which uses only
the engine's steps, and its law covers the whole path. Composing the
proved raise would not do: `raise_lowers` holds for printable terms,
which have no calls, and the rewrites that matter are around calls. So
`valid?/3` lowers what was raised and compares it with the checked
term, and the law holds for any printed AST at all; `raise_lowers` now
says the comparison never refuses a printable term. The comparison is
`===`, Lean's equality only on canonical terms, which `lower/1` is
proved to keep (`lower_canonical`).

**Does saturation stay within a formatter's budget?** With these rules
it is not close. On random expressions of up to 200 nodes, saturation
takes well under a millisecond, and a budget ten times larger (20,000
nodes, 20 rounds) finds nothing smaller. Two things keep the e-graph
small. Side conditions prune: a variable is not known to be an integer,
so `add_comm` rarely fires on real code. And without associativity,
commutativity only adds one mirrored node per sum, so growth is linear
even when every operand is an integer literal. The well-known blow-up
of equality saturation comes with associativity and commutativity
together, which a formatter should not want anyway: it reorders what
the author wrote. Commutativity on its own buys little (a few nodes in
thousands, by letting `0 + x` meet `add_zero`).

**Does extraction keep the code readable?** Not by size alone. Among
terms of one size, extraction could pick the commuted twin, handing back
`b + a` where `a + b` was written: about one simplified integer
expression in a hundred. Extraction now breaks ties by how many nodes
the rules made, preferring the author's, and needless reorderings fell
to one in three thousand. A rewrite is still kept only when it is
strictly smaller.

And "smaller" has to mean the code's size, not the core's. The core
spells out what the code leaves implicit: `if c do x end` is
`if c, do: x, else: nil`, so by node count `if c do nil else x end`
and `if !c do x end` tie, and the engine never preferred the second.
Extraction now weighs a term as the code it prints, counting an `if`'s
`else` key and nothing for an `else` of `nil`, as the formatter's own
weight does; with a matcher proposing `if_not`'s left side, the rewrite
falls out of a rule already proved. Over the corpus it is the most
frequent rewrite yet.

**Which rules belong on by default?** Fewer than are proved. A rule
that decides by a literal (`if true`, `false && x`) removes code that
is often a switch left in on purpose; a rule that removes a probable
mistake (`x - x`, `x == x`, `a && a`) hides what a linter flags. Both
are proved and available through the `:burnish` option, but off. Over
the corpus the literal rules rewrote one file, an elixir-ls test
fixture holding `if true do :ok else :error end` on purpose.

Two shapes the rules make read worse than what they replace, and the
formatter refuses them, as it does a block of statements as an
operand. An `if` block as an operand (`a || if b do ... end`, from
`if a do a else if b ... end end`) sits in the middle of an expression,
and the formatter refuses a rewrite that makes more of them than the
code had. And turning `if !c do x else if d ... end end` around, to
drop the negation, nests the `if` that was the `else` under `c`: the
formatter's weight counts an `if` whose `do` is an `if` one more, so
the negation it saves no longer pays for it.

Counted by the rules behind each rewrite over the workspace and the
corpus, the default set is carried by a few. Of some eight hundred and
fifty rewrites, two in five use no rule: a default dropped, or a `cond`
of one condition printed as an `if`. Of the rest, `if_not` (an `if !c`
or `unless c` with an `else`, turned around) is in about a third and
`not_eq` (`!(a == b)`, mostly from an `unless a == b`, printed `a !=
b`) in a fifth; the `if` rules that make a boolean `&&` or `||`
(`if_or`, `if_true`, `if_false`, `if_bool`, `if_not_or`, `if_not_and`)
and `nested_and` share most of what is left. The arithmetic identities
(`x + 0`, `x * 1`, `x - 0`), `== true`, `== false`, `!!` and `||
false` rewrite nothing: real code does not write them, or writes them
of a value whose type the core does not know.

**What does the formatter owe the code around a rewrite?** Two things
the core does not see. Comments stay on their lines, so a rewrite that
swaps `if !c`'s branches leaves each comment above the other branch:
an expression holding a comment is left alone. And the core's size is
not the code's: `if !c do x end` has an implicit `else: nil`, so the
smaller core `if c, do: nil, else: x` prints larger. A rewrite is kept
only when the Elixir AST it prints has fewer nodes.

**Can a rule rewrite a call itself, not only what is around it?**
Partly. The world answers a call by its code, so two calls are the
same call when their code is the same; a rule that changes a call's
code must show that the two codes run the same function on the same
arguments. A function declared with a default argument is compiled as
two, the shorter calling the longer with the default, so
`Map.get(m, k, nil)` and `Map.get(m, k)` are the same call, and Lynx
shows it from the standard library's own code: `Map.get/2` is, as a
Lean function, `Map.get/3` applied to `nil` (`test/laws/defaults`).
`Burnish.Lower` writes such a call without the default before it
becomes a leaf, so the two spellings lower to the same `{:call, code}`
and the meaning laws hold unchanged. The equation is stated between
functions rather than as a law over runs, because it then holds whatever
the arguments do, a closure that never returns included. `List.last/1`
is the counter-example that shows the table must be checked: Elixir
inlines `last/2` into it, so it repeats `last/2`'s first step rather
than calling it, and it was left out.

The table was widened from data: every standard function's literal
defaults, read from its docs, against the calls the workspace writes.
Only the last default a function declares can be left out (the shorter
arity fills that one), and the equation needs the longer function's
code not at all, so the group cuts each longer function off. That
is also why each equation is proved by rewriting with the shorter
function and not by `rfl`: a cutoff ignores its arguments, so `rfl`
proves the longer function applied to any default equal to it (until
this was found, it did; every entry turned out right). Three kinds
stayed out. A default that says something, a unit (`:second`, in
`DateTime.diff/3` and its kin), a timeout (`GenServer.call/3`'s and
`Task.yield/2`'s `5000`), an exit status (`System.halt(0)`), an
encoding (`URI.encode_query/2`'s `:www_form`) or a file name
(`Code.compile_string/2`'s `"nofile"`), is noise to the machine but not
to the reader. `Integer.to_string/2` the compiler rewrites to
`:erlang.integer_to_binary/2` before Lynx sees it, so there is no call
to relate. And `GenServer.start_link/3`, which Lynx models rather than
translates (`docs/lynx-limitations.md`).

The rules that come to mind next, in pipelines, mostly fail under this
relation. `Enum.map(xs, f) |> Enum.into(%{})` → `Map.new(xs, f)` calls
`f` on the same elements in the same order on a list, but `Map.new/2`
checks `is_function(f, 1)` first, so with a two-argument `f` the
original raises `BadArityError` from inside `map` and the rewrite raises
`FunctionClauseError`: a different exception. `Enum.filter |>
Enum.count` → `Enum.count/2` holds for lists only, and a call to
`Enumerable`'s reduce on a map threads the closure through a dispatcher
whose depth grows with the map, so the two runs exhaust at different
depths and no single equation relates them. And any reordering of calls
to closures (`map |> filter` against `filter |> map`) changes the log.
Under a weaker relation, "raises iff the original raises", some of
these hold; under the strict one burnish uses, a rule over closures
needs to see the closure's body, and that is the next increment worth
trying: an `fn` whose body the core models.

**Can a `case` on literal patterns join the core?** The one the code
holds most often can: `case c do true -> a; false -> b end`, with its
clauses in either order (some 450 times across the workspace, a third
on a comparison). It is the `if` exactly when every value of `c` is a
boolean; on any other value the `case` raises `CaseClauseError` and the
`if` takes a branch. So `Lower` lowers it to the `if` only when
`Core.boolean?/1` holds of the lowered subject, the analysis the
checker already trusts, and the meaning law for it assumes only that
the subject's outcome is a boolean when it returns, which
`boolean_spec` gives for every such subject. No new core form, no new
rule and no change to the checker: the rules about `if` apply as they
are, so `case !(a > b)` swaps its bodies and a `case` whose bodies are
`true` and `false` becomes its subject.

What it is printed as is a choice the proofs leave open, and the
answer was not `if`. Burnish's own code writes `case x do true -> ...;
false -> ... end` throughout, a style its author chose, and a formatter
that rewrote the form whenever it could would fight that. So a `case` is
printed as a `case` with its clauses in their order; it becomes an `if`
only where the rewrite leaves a subject no longer known to be a boolean,
which `raise_like/2`'s check catches.

An atom and a wildcard need no core form of their own either: `case c
do :a -> x; _ -> y end` is `if c == :a, do: x, else: y`, as a pattern
that is an atom matches that atom alone, which is what `==` with an
atom decides (Lynx's `compare_eq_atom`), and the wildcard takes every
other value, so this one holds whatever the subject. Integers stay out:
`1` as a pattern matches only the integer, where `== 1` takes `1.0`
too. They could come in with `===` and `!==` as core operators, which
a pattern on an integer is; prototyped (the operators, their lowering,
and an integer clause and a wildcard to an `if` on `===`), it changed
no file of the workspace or the corpus, as no such `case` there has
bodies the rules simplify, and the `===` the code writes sit where no
rule applies. Rules for `x === true` and the like would reach the few
sites that write it, under ten. So does a last clause that binds (`y -> y`), whose variable the
core would have to substitute. Lowered and printed back as a `case`
while the condition still compares the subject with the atom, it
leaves the code as written; what the rules then find is a `case` whose
bodies are `true` and `false` (`case System.find_executable("git") do
nil -> false; _path -> true end` is `System.find_executable("git") !=
nil`), or whose branches simplify. Printing it as the `if`, as a first
try did, rewrote a third more files of the workspace and simplified
none of them.

A string is the same case: a string as a pattern matches that string
alone, and `==` with a binary decides exactly that, as the only term
equal to a binary is itself (Lynx states this for atoms only;
`test/laws/terms` proves it for bitstrings). A string clause and then a
wildcard is about half as common as an atom's across the workspace and
the corpus. It needed strings to lower to literals, where before every
string was an opaque call, a leaf the world answers: a string is now a
value, so comparing with one is `total?/1` and `case s do "a" -> x; _
-> x end` is `x`. Over the workspace it rewrites a handful of `case`s
whose bodies are `true` and `false` into the comparison
(`case type do "ERC-20" -> true; _ -> false end` is `type ==
"ERC-20"`), and changes nothing else; over the corpus, nothing.

A `cond` of several conditions, ending in `true`, is a chain of `if`s
as exactly, and `Lower` lowers it so; a meaning law runs Elixir's own
`cond` of three clauses against the chain. What the rules do to it,
left alone, is merge clauses with the same body into one condition
(`a -> 3; b -> 3` into `a || b -> 3`), fold a `cond` into `||`s, and
turn it around on a negated first condition, which nests the rest
under it: over the workspace and the corpus that touched some hundred
and sixty more files, and about one rewritten `cond` in three came out
nested. The two formatter refusals above take the nesting and the
`if` operands; merging clauses undoes a layout the author chose clause
by clause, so the formatter rewrites a `cond` of several conditions
only into a `cond` of as many clauses (`keeps_clauses?/2`). What is
left is a negated last condition turned around with the `true` clause
(`!same_actor -> error; true -> cng` into `same_actor -> cng; true ->
error`) and a nested `if` in a clause merged into its condition: a
dozen files in the workspace and four in the corpus. Allowing merges is
that one check, and would take the rest. `raise_like/2` prints the
chain back as a `cond`, each clause with its original meta and its
parts as written wherever they lower as before, so the blank lines
between clauses stay.

**What keeps the rest of the conditionals from lowering?** Counted
over the workspace and the corpus (2026-12-12), nearly every `if` and
`unless` lowers, and nine `cond`s in ten. What does not is a match in
the condition (`if x = f() do ... end`, about a thousand `if`s and two
hundred and fifty `cond`s), whose variable the branches, and the code
after, read: the core has no binder for it. And `case`: some nine
hundred lower, three thousand bind in a pattern or the subject, and
nearly thirty thousand match a structure (`{:ok, v}`, `%{}`), which a
core of values and comparisons cannot state. The one literal pattern
left was `[]` (`case xs do [] -> a; _ -> b end`, which is `xs == []`
exactly, as `==` with `[]` is `===`): some two hundred and fifty with a
wildcard. With `[]` a core literal and that `case` lowered as one on an
atom is, burnish rewrites seventeen more files (fourteen in the
workspace, three in the corpus, 2026-12-12), each a `case` printed as
`if xs != [] do ... end` (the empty branch `nil`) or as `xs == []`
(boolean branches); the laws needed only `[]` added to the guards they
already decide. An integer pattern is the last literal: `case x do 0
-> a; _ -> b end` is `x === 0`, not `x == 0`, which the core would
need as an operator of its own. Of some ninety such `case`s, one has
branches a rule folds (`true`, `false` or `nil`), so the operator would
buy one rewrite.

**What does the engine see and leave alone?** Mined over the workspace
and the corpus (2026-12-12): every conditional or boolean form that
lowers to something other than a call and that `Simplify` leaves as it
is, with calls and variables abstracted. The commonest shapes are
calls joined by `&&`, `||`, `!` and `if`, and comparisons of a
variable with a literal; what a rule could fold in them holds only of
a boolean (`c || false` is `c` only where `c` is `true` or `false`),
and the calls are not known to give one. The one shape the engine
cannot change for want of a rule is not a simplification: an `if`
whose `else` is an `if`, some hundred and seventy written as `if ...
else if ...`, lowers to the same term as the `cond` it could be printed
as, so recasting it is a choice of layout, not of meaning.

Which calls would rewrites need known to give a boolean? Over the same
terms, each call replaced by a distinct `is_atom/1` (which the engine
knows gives one): about a thousand terms then simplify. The calls they
hold are mostly not predicates at all (`opts[:key]`, which is
`Access.get/2`, alone or in nearly a fifth; a field; a pin), so no law
could type them. The standard predicates among them are each rare:
`Code.ensure_loaded?/1` and `function_exported?/3` about a dozen each,
which call the runtime Lynx does not model; `MapSet.member?/2` and
`Enum.any?/2` ten, the first held back by `:sets`' model (version 1
sets exhaust) and the second by its protocol (`lynx-limitations.md`);
`File.exists?/1`, `Enum.member?/2`, `String.match?/2` and
`Enum.empty?/1` fewer.

**Can the strict operators join the core?** The same way, and they are
the commonest boolean forms the workspace's code writes. `a and b`,
`a or b` and `not a` raise on a left operand that is not a boolean
(`BadBooleanError`, or `ArgumentError` from `:erlang.not/1`), where
`&&`, `||` and `!` take it as truthy or falsy; on a boolean the two
agree. So `Lower` lowers them to the core's `and`, `or` and `not` only
when `Core.boolean?/1` holds of the left operand, and each meaning law
assumes the same. Only the left operand matters: `a and b` returns `b`
itself, whatever it is, once `a` is `true`, as `&&` does. Each is
printed with the operator it was written with, and one the rewrite
moves keeps it too: where `raise_like/2` builds a form anew, it looks
in the original for a part that lowers to each term it prints, wherever
that part sat, so `if a != [] or b != [], do: x, else: false` becomes
`(a != [] or b != []) && x`. Only a strict operator the rewrite builds
itself is printed as `&&`, `||` or `!`, which the left operand being a
boolean makes no different. The lookup needs no proof beyond that it
returns: `raise_like/2` keeps only a candidate that lowers back.

**What would closures in the core buy, and what would they cost?** Less
than the pipelines suggest. The rules people reach for over `Enum`
reorder the calls a closure makes: `xs |> Enum.map(f) |> Enum.map(g)`
calls every `f` before any `g`, and `Enum.map(xs, &g.(f.(&1)))`
alternates them. Under the relation burnish keeps (the same calls, in
the same order, and the same value or exception) the fused form is the
original only where the reordering cannot show: `g` never raises and
makes no calls, or `xs` is a list (enumerating it does nothing) and `f`
never raises and makes no calls. Either needs the closure's body, which
`total?` would then judge, and the second needs a list, which only a
literal or a call known to return one gives. A count over the
workspace shows how little that leaves: tests of emptiness by `length`
or `Enum.count` (`length(xs) == 0`, `Enum.count(xs) > 0`) are common,
and nearly all test a variable, whose type nothing in the syntax
gives. Counted by the argument's form over the workspace and the
corpus, `length/1` compared with zero takes a variable 197 times, a
field 73, `Access.get/2` 11 and a list literal 8; a call to a function
that returns a list (`Repo.all/1`, a module's own) a handful. A class
analysis of proper lists, fed by literals and by calls proved to return
one, as `integer?/1` is fed, would have almost nothing to feed it: a
guard `is_list/1` does not tell a proper list from an improper one,
and `length_zero_proper` needs a proper one.

A closure's body could join the core as a binder, `{:fn, x, body}`,
and Lynx could prove the meaning of `{:map, xs, {:fn, x, body}}` as it
proves the others: the meaning law would run `Enum.map(xs, fn v ->
outcome(body, bind(env, x, v)) end)`, a concrete closure Lynx
translates, for any `body` at all, on a list `xs`. It holds
(`test/laws/closures_test.exs`): over a proper list, the body's outcome
for each element in turn, the state threaded through and the first
raise ending the map, is what `Enum.map_reduce/3` gives with a closure
computing that outcome. Lynx translates the closure to a pure Lean
function, and the dispatcher's call of it to that function by a lemma
Lynx generates, so the proof is an induction on the list with no
dispatcher depth to bound; the one Lean subtlety is an outcome that is
no result, which the closure throws out and the enumeration catches as
itself. The proof costs little. So does the
fusion rule's: `Enum.map(Enum.map(xs, f), g)` is one pass running `g`
on each `f` as it is computed, over a proper list, whenever `f`'s body
is `total?/1`, for any `g` at all, the second condition above; and,
the first, whenever `g`'s body is `total?/1`, for any `f` at all, as a
total `g` maps whatever list `f`'s map returns in every state. It needed
`total?/1`'s claim strengthened to say the value is the same in every
state, not only that the state is kept: a total body runs, in the
fused pass, after calls the second body made. What it costs is the
engine's: binders are what the e-graph was built to leave out (a rule
under a binder must respect what the binder captures, and two members
of a class may differ in their free variables), so each would need its
own congruence and its own side condition on capture. Nor would the
engine find much to fuse: of the chains of two `Enum.map/2` calls over
the workspace and the corpus, some two hundred, not one has a body
`total?/1` holds of, as nearly every body calls a function or does
arithmetic, which raises on a value that is not a number.

A rule that only changes how a closure is written fares no better.
`fn x -> f(x) end` and `&f/1` behave alike when called, but they are
different values, as Lynx models them too: a function is its module,
name, arity and captures, so they differ under `==` and in a message,
and an equation between `Enum.map(xs, fn x -> f(x) end)` and
`Enum.map(xs, &f/1)` would hold only for callees that do nothing with
the function but apply it, proved per callee, for an `f` no law can
range over.

**Which relation should a formatter keep?** The strict one, on the
evidence so far. "Raises iff the original raises" would admit
`Enum.map(xs, f) |> Enum.into(%{})` → `Map.new(xs, f)`, whose runs
differ only in which exception a two-argument `f` raises, but a
`rescue` clause, a supervisor's restart log and a test's
`assert_raise` all tell exceptions apart, and a formatter that changed
one would change what the program does there. A law makes it
concrete (`test/laws/relation_test.exs`): `:a + 1` and `hd([])` both
raise, so the weaker relation relates them, but under `catch :error,
:badarith` the first returns and the second still raises, so it is not
kept by the contexts code puts expressions in, and a rewrite of one
expression cannot rely on it. A relation that let the
rewrite fail differently only where nothing catches would need to know
the context, which a formatter rewriting one expression at a time does
not. The rules the strict relation rejects are few in the code
counted, and each would need a fact about its operands (a list, a
one-argument function) that the syntax does not give; that, not the
relation, is what keeps them out.


**Can a map built from `Enum.map/2` be one call of `Map.new/2` under
the strict relation? (2026-12-12)** Yes, when the function takes one
argument by its syntax. `Map.new(xs, f)` is, by its own definition,
`Enum.map(xs, f)` then `:maps.from_list/1` on anything but a map, and
`Map.new/1` and `Enum.into(_, %{})` of the list `Enum.map/2` returns
are `:maps.from_list/1` too, so the two sides make the same call: no
fact about `xs` is needed, and the one fact about `f` (arity one, as
`Map.new/2` checks it even of an empty `xs`) is syntax. The answer
above ("each would need a fact about its operands") was wrong for this
rule: it held for `Enum.map/2` against `:lists.map/2`, not against the
caller's own definition. `Burnish.Fusion` does it, and
`test/laws/fusion_test.exs` proves the equations from the modules'
code.

On a map that is no struct, `Map.new/2` walks `:maps.iterator/1`, which
Lynx models as the pairs in `:maps.to_list/1`'s order (on the BEAM, 50
random maps up to 20,000 keys agreed too), and `Enum.map/2` folds over
the same pairs, so the two build the same list. But the walk recurses
on what `:maps.next/1` returns, which Lean cannot see shrink, so Lynx
bounds it by the dispatcher's call depth, one level a pair, while the
fold reaches `f` through two of `Enum`'s closures at a fixed depth: the
two sides call `f` at different depths, and a closure that itself
calls closures can exhaust on one side and not the other. The equation
is exact only for an `f` whose calls stop depending on the depth past
some `k`, at a depth past `k` and the map's size; every closure that
returns on the BEAM, which has no depth, is such an `f`, but Lynx
cannot prove that of an arbitrary one.

Measured on the corpus, the formatter now changes 207 files, from
187, fusing 29 pipelines; on the workspace it fuses about 90. Of the
one-line pipelines it reaches, a quarter use a capture like
`&{&1.id, &1}`, admitted when `&1` is its only placeholder. A variable
`f` stays a call: it may hold a function of any arity.


**What does an opt-in looser relation buy, and where does it live?
(2026-12-12)** The `:relation` option of the formatter, `:same` or
`:raises`, in `.formatter.exs`, which `mix format` hands every plugin,
so a project or one of its directories chooses it. Under `:raises` a
rewrite keeps every value and whether the code raises, not which
exception nor what it calls before raising: as the relation law shows,
a `catch` tells those apart, so the option is the user's claim that no
caller does, not a fact burnish proves. It lives in `Burnish.Fusion`,
not in `Burnish.Check`: the one rewrite it admits so far,
`Enum.map/2` piped into `Enum.join/2` as `Enum.map_join/3`, is a
rewrite of a call, which `Fusion` makes and the engine never sees, and
the engine has no rule that needs it. The pipeline calls `f` on every
element before it turns any result into a string, and `map_join` turns
each as `f` returns it, so a result `String.Chars` refuses raises before
`f` sees the next element: when `f` returns binaries the two are
equal, but nothing in the syntax says it does.

The law (`test/laws/join`) proves the relation from `Enum`'s code on
anything `is_list/1` accepts and on a map that is no struct. Both call
`f` through `Enum`'s closures at different depths of the dispatcher,
so, as with `Map.new/2` on a map, it is stated for an `f` whose calls
stop depending on the depth. Ranges are left to the property test:
`Enum` reaches a range through recursions Lynx bounds by the depth, with
guards over any term, and the proof would cost much more than the
lists and maps did. A struct or any other enumerable goes through the
`Enumerable` protocol, which the group cuts off; that both functions
enumerate it in the same order rests on the protocol's contract.

Measured: `:raises` adds 88 calls of `Enum.map_join/3` in 63 workspace
files and 41 in 29 corpus files, every one idempotent. Most of the
functions joined return binaries (interpolation, `String` functions,
`to_string/1`), where the rewrite is exact; the relation is what lets
the formatter take the rest, and those it cannot tell apart.

Writing the law found a gap: Lynx audits the axioms of each law's
proof, but a postlude theorem no law uses is only elaborated, where
`sorry` is a warning, and the equations `Defaults` and `Fusion` rest on
are such theorems. None had one; `test/burnish/postludes_test.exs` now
refuses one.

## Questions open

**How are calls modelled?** Partly answered. A rule about a call is
sound when the call's result has the type the rule needs whatever its
arguments, and Lynx proves that from the called function's own code:
`Map.has_key?(m, k) == true → Map.has_key?(m, k)` and its `Keyword` twin
hold because `is_map_key/2` and `:lists.keymember/3` return a boolean or
raise, and the rewrite raises exactly when the original does
(`test/laws/calls_test.exs`). Two limits showed. The predicates the
code writes most (`String.starts_with?/2`, `Enum.member?/2`,
`Enum.empty?/1`) reach the `Enumerable` protocol, a cycle between
modules Lynx cannot translate, and `String.contains?/2`, which does
translate, reaches a model of `:binary.match/2` that exhausts on a
compiled pattern (`docs/lynx-limitations.md`). The String predicates
came within reach by narrowing the claim to what the code shows: with
a literal string for a pattern, the pattern is a binary, and for a
binary pattern each returns a boolean or raises, whatever its subject.
The group cuts off every `Enumerable` implementation but `List`'s, and
`IO`, which only the clauses a binary pattern never reaches call, so
the cycles go and the laws stay about the clauses that run. Over the
workspace they reach four files. The `Enum` predicates stay out: their
argument is the enumerable itself, which the syntax does not type.
`x in [a, b]` over a list literal expands to `:lists.member/2`, a
boolean whatever the elements, but taken for one it reaches two files,
too few for a law. And some rules from the corpus are wrong in general: `length(xs) == 0 →
xs == []` changes the outcome on an improper list, and no guard tells
the two apart, so it needs a fact the formatter cannot see in the
syntax.

The engine's side is half done. The core has a call form, `{:call,
code}`, an opaque leaf for any code the core does not model, so rules
now apply around calls: `if !valid?(x)` swaps its branches. Evaluation
threads a state, a world that answers each call by its code and the
calls made before it, and a log of the calls made, and two expressions
are equivalent when they give the same result and the same state in
every world: the same calls, in the same order, and the same value or
exception. A world may so react to everything the program has done; what
the model assumes of a real call is only that its result depends on what
it is and on what came before it. A call's result is unknown,
so no rule may assume its type, and `total?` now means "never raises and
makes no calls": `a && a → a` needs it, as `f() && f()` calls `f` twice.
Code that binds a variable (`=`) is not lowered at all, as the binding
could reach code the rewrite moves, unless it is a whole scope Elixir
keeps the binding to: an `if`'s or `unless`'s clause, the body of any
clause (a `cond`'s, a `case`'s), or the right operand of `&&`, `||`,
`and` or `or`, which run in a `case` clause of their own (a `case`'s subject is no
such scope: its bindings are seen after it, and a clause's head, a
`cond`'s condition, is still looked in). There it is a call like
any other code. A rewrite that moves it out of its scope (`if c, do: b,
else: b` to `b`) prints code that does not lower, so `Rewrite.valid?/3`
refuses it; the lowering law now says code that lowers holds no match
outside such a scope, the scopes stated in the law file. That reaches
thirty-eight more files of the workspace and the corpus: `if c do nil
else ... end` with a multi-line `else` that binds, now `if !c do ...
end`; `unless c do ... else ... end`, now an `if` with its clauses
turned around; and a `cond` of one condition and `true`, now an `if`. The
property test that formats generated code found `and` and `or` missing
from the list once it generated code that binds in those scopes: it
writes a `&&` on a boolean as `and`, whose right operand Lower then
refused.
The same scopes inside code the core leaves opaque (a function's body
in a call's arguments, say) no longer keep it from being a call, as
`Lower`'s test for a match now stops at them as the law's does: four
files more, each a default dropped from a call that passes a function
binding a variable.

Calls now have result types where one is proved. `returns_boolean?/1`
names Kernel's type checks, by name and arity, and
`Map.has_key?/2`, `Keyword.has_key?/2` and `Keyword.keyword?/1`; a
world answers such a call with a boolean or by raising, any other
answer being no answer, and `boolean?/1` holds of the call. So every
rule that needs a boolean operand applies to one: `Map.has_key?(m, k)
== true`, `!!is_atom(x)`, `if x < y, do: true, else: e`. Each entry has
its law: the function, from its own code, returns a boolean or raises
whatever its arguments, and the law file refuses to compile unless its
laws name exactly the table's entries. Two left out for want of a
proof: `is_struct/2` and `is_exception/2` raise an `ArgumentError`
Lynx cannot follow, and `MapSet.member?/2` reaches a model of `:sets`
that exhausts (`docs/lynx-limitations.md`). That the code calls the
function it names is a claim about the file: Kernel's imports cannot be
shadowed without a compile error, and the formatter leaves alone an
expression calling a module by a name the file aliases elsewhere.

Counted by the call in a boolean shape a rule simplifies (`== true`,
`!!`, the condition of an `if` with a `true` or `false` branch), the
calls left untyped are mostly not predicates (`Access.get/2`, far
ahead, then `Keyword.get/2`). Two that are, `Code.ensure_loaded?/1` and
`function_exported?/3`, are about a dozen sites each, and neither has a
law: whether a module is loaded is a fact about the running system,
which Lynx answers only for modules a law declares (its
`function_exported/3` does not return for any other), and
`:code.ensure_loaded/1` it does not model at all, so "returns a boolean
whatever the module" cannot be stated, though it is what both do.

A module's own predicates are the next source of types. Taking every
call whose name ends in `?` for one that returns a boolean, as an upper
bound, simplifies some twenty more files of the workspace, about half
of them through a predicate the same module defines (`same_store?`,
`job_exists?`, `has_metadata?`): `if same_store?(a, b), do: x, else:
false` is `same_store?(a, b) && x`. But the name is no type:
`literal_equal?/2` in argus returns `:unknown` from one clause, so
the upper bound would have rewritten `if literal_equal?(o, v) == true`
to `if literal_equal?(o, v)`, wrongly. Inferring the type soundly means
lowering each clause's body and asking `Core.boolean?/1` of it, a
greatest fixpoint over the module's functions (a recursive call
assumed boolean is sound for every run that returns), any clause with
`rescue`, `catch` or `after` excluded, and a clause that does not match
raising. Prototyped and run over the workspace, it reaches no file:
the predicates the upper bound found return their boolean through
`Enum.any?/2`, `MapSet.member?/2` or a guarded `case`, none of which the
core types, or sit in a file of several modules, where `locals/1`
trusts nothing. The inference stays out until the core types more.
Of those, a guarded `case` can be typed from its syntax alone: one
whose every clause returns a literal boolean returns a boolean or
raises, whatever its patterns, and so does `match?/2`, which expands to
one. Prototyped as calls `returns_boolean?/1` names, they reach one file
of the workspace (in two copies), `if match?(%_{}, a) or match?(%_{},
b) do true else ... end`, which reads no better as an `||`; so they
stay out too.

The ordering comparisons began in that table and moved into the core,
as `{:op, :lt | :gt | :le | :ge, a, b}`: Erlang's term order is total,
so a comparison of any two terms returns a boolean, never raises, and
is its complement negated (`!(a > b)` is `a <= b`, floats and integers
alike). As calls they could only be typed; as operators a rule can
negate them. The workspace's own projects, not the corpus, are where
negated comparisons showed up, made by burnish itself: `if offset >
size, do: nil, else: x` turned around to `if !(offset > size)`. The
rewrite now prints `if offset <= size`, and an `!` that would print
over parentheses costs one more, so a condition that does not fold
(`if a or b, do: nil, else: x`) is no longer turned around at all.

The corpus has few sites for it, as counted before: nineteen, eight of
them in tests, where they sit in `assert`'s arguments. In library code
the boolean shapes hold mostly fields (`user.is_disabled == true`, 140
of 643), `Access.get/2` (116) and variables (82), whose types only
inference could give. The cheapest inference, a variable a guard holds
to `is_boolean/1`, reaches at most four files of the workspace, taking
every such variable of a file for a boolean throughout it; the guards
are mostly on validators, whose bodies do not test the variable.
