# How burnish works

burnish is a `mix format` plugin that changes code, which is an odd thing for a formatter to do. People run `mix format` from an editor hook or a pre-commit script and never look at the diff, because it has never changed what a program does. A plugin that rewrites code has to be held to the same standard, and most of burnish's design comes from trying to meet it.

This guide begins with why the obvious rewrites are wrong. It then follows a couple of rewrites from source text to printed code, and ends with the results of running burnish on real projects.

## The obvious rewrites are wrong

Four simplifications that look safe:

```elixir
x + 0                      # => x
if c, do: t, else: t       # => t
if c, do: true, else: e    # => c || e
a and b                    # => a && b
```

All four are wrong in Elixir. `-0.0 + 0` is `0.0`, so the first changes a float's sign, and `:a + 0` raises where `:a` alone doesn't. The second drops `c`, and when `c` is a function call the program stops making that call. In the third, a `c` of `5` makes the `if` return `true` while `||` returns `5`. The fourth trades an exception for a value: `1 and :x` raises `BadBooleanError`, and `1 && :x` is `:x`.

Each one does hold under some condition. `x + 0` is `x` when `x` is an integer. The two equal branches collapse when `c` can't raise or call anything, and the last two are fine when `c` or `a` is a boolean. burnish therefore needs a precise definition of "does the same thing", plus some way of checking, at each spot in a file, that a rule's condition holds there.

## A tiny language

Rewriting happens in a small language called `Burnish.Core`, never on Elixir's AST. Each expression is translated in, simplified, and translated back out. The language is a single type:

```elixir
@type t() ::
        {:lit, term()}
        | {:var, atom()}
        | {:op, op(), t(), t()}
        | {:not, t()}
        | {:and, t(), t()}
        | {:or, t(), t()}
        | {:if, t(), t(), t()}
        | {:call, term()}
```

It has literals, variables, the strict operators `+ - * == != < > <= >=`, and then `!`, `&&`, `||` and `if`. `Burnish.Lower` fits a good deal more of Elixir onto those forms. `unless c` becomes `if !c`, as `Kernel` defines it. A `cond` turns into a chain of `if`s, and a `case` that tests for one atom and otherwise falls through turns into an `if` on `==`. `and`, `or` and `not` become `&&`, `||` and `!` only when the left side is known to be a boolean, since they disagree on anything else. `is_nil(x)` is lowered as `x == nil`, the macro's own expansion.

Anything left over becomes a `{:call, code}`, an opaque leaf holding the original Elixir. This `unless` comes from a parser, and its lowered form follows it:

```elixir
unless tag == :upper_ident do
  {:error, tag}
else
  parse(state)
end
```

```elixir
{:if, {:not, {:op, :eq, {:var, :tag}, {:lit, :upper_ident}}},
 {:call, {:error, {:tag, [line: 2], nil}}},
 {:call, {:parse, [line: 4], [{:state, [line: 4], nil}]}}}
```

Even the tuple is a call. The core has no tuples and gets by without them, because simplifying this expression only requires knowing that each leaf is evaluated once, where it stands. The code inside a leaf is visited later as an expression in its own right.

The rest of the design depends on what a call means. `Core.eval/3` assigns every expression a meaning, and a call means whatever the world says it does. The evaluator looks up the answer by the call's code and the list of calls made before it, then logs the call:

```elixir
def eval({:call, code}, _env, state), do: call(code, state)
```

Nothing constrains a world, so one can react to every call the program has made so far. Because of this, "the rewrite makes the same calls in the same order" becomes a provable statement. If a rule skipped a call, repeated one or swapped two, some world would answer differently and the rule's proof would fail.

## Finding a smaller program

Most simplifiers apply rules one at a time until none apply. Order matters with that approach, because one rule can destroy the shape another needed, and the result ends up worse than it might have been.

burnish uses equality saturation, where the order of rules stops mattering. It keeps an e-graph, a set of equivalence classes in which each node's children are whole classes instead of single terms. Applying a rule deletes nothing: the right-hand side is added and recorded as equal to the left. Since children are classes, a handful of nodes can stand for an enormous number of equivalent programs. After a few rounds of applying every rule everywhere, burnish takes the cheapest program in the root's class.

Two rules apply to the `unless` above. `if_not` says `if !c do a else b end` equals `if c do b else a end`, and `not_eq` says `!(a == b)` equals `a != b`. Saturation leaves three equal programs in the e-graph: the original, `if tag == :upper_ident` with the branches swapped, and `if tag != :upper_ident` with the branches where they were. The last two are the same size.

Choosing between them is a matter of taste, and extraction is where burnish settles it. Among programs of one size it prefers whichever keeps the branches in the order the author wrote them, and after that whichever has the fewest nodes invented by the rules. The error stays first:

```elixir
if tag != :upper_ident do
  {:error, tag}
else
  parse(state)
end
```

The cost function weighs code as it will be printed. An `if` with no `else` costs less than one with `else: nil`, though the core sees a single term, and a `!` in front of an operator costs extra for the parentheses it will need. Saturation stops after six rounds or 2,000 nodes. Real code rarely comes close to either limit, as expressions are small and most rules have side conditions that fail.

## Don't trust the search

An e-graph has many parts: a union-find, a hash-consing table, a rebuild step that restores congruence, pattern matching over classes, and analyses tracking facts per class. burnish proves none of it.

Whenever the e-graph merges two classes it records the reason. After extraction, `EGraph.explain/3` walks those records and produces the list of steps leading from the original program to the chosen one. The `unless` needs a single step:

```elixir
[not_eq: [1]]
```

This reads as "apply `not_eq` at the `if`'s condition". `Burnish.Check` replays the steps on the original term, one by one. Every rule is an ordinary function that either matches its left-hand side and builds the right, or refuses:

```elixir
defp not_eq({:not, {:op, :eq, a, b}}), do: {:ok, {:op, :ne, a, b}}
defp not_eq(_expr), do: :error
```

The checker decides side conditions itself, on the concrete term it has been given, and takes nothing from the e-graph on faith:

```elixir
defp add_zero({:op, :add, x, {:lit, 0}}) do
  case Core.integer?(x) do
    true -> {:ok, x}
    false -> :error
  end
end
```

`Core.integer?/1` is an analysis that answers `true` only when every value of the expression is an integer, something it can tell from literals and arithmetic over them. A plain variable gets `false`, so `x + 0` is left alone unless burnish can see that `x` is an integer.

Should a bug in the search produce a step that doesn't apply, the checker returns `:error` and the formatter leaves the code untouched. Only the checker's output is ever printed, which frees the search to be as clever as it likes. Compiler writers know this arrangement as translation validation. The optimizer goes unproved, a small checker is proved in its place, and the checker runs on every output.

## Proving the checker

The checker is proved in Lean with [Lynx](https://github.com/josevalim/lynx), which translates Elixir modules into Lean definitions under the BEAM's semantics. The proof is therefore about the code in `lib/burnish/check.ex` itself, and no separate model has to be kept in sync by hand.

Laws live in ExUnit files. The checker as a whole rests on this one:

```elixir
law check_sound(expr, steps, env, state),
  requires: is_map(env),
  ensures: kept?(expr, steps, env, state),
  proof: ~LEAN"exact CheckLaws.check_sound _ _ _ _ canonical_expr canonical_steps requires"
```

`kept?/4` says that when the checker accepts the steps, the result evaluates to the same value or exception as the original, after the same calls, for any variables and in any world. The law covers every expression and every list of steps, including lists no e-graph would ever produce.

Most per-rule proofs are short. The `distinct?/1` rewrite in the README, where `if c, do: false, else: e` becomes `!c && e`, comes from this rule:

```elixir
defp if_not_and({:if, c, {:lit, false}, e}), do: {:ok, {:and, {:not, c}, e}}
defp if_not_and(_expr), do: :error
```

```lean
theorem if_not_and_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_not_and/1» s) := by
  unfold «if_not_and/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    rw [eval_if, eval_and, eval_not, andThen_assoc]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl
```

Read aloud, the proof goes like this. Both sides evaluate `c` first, in the same state. The cases then split on whether `c`'s value is truthy. If so, the `if` gives `false`, and since `!c` is `false` the `&&` gives `false` too, without evaluating `e`. Otherwise both evaluate `e`. No condition on `c` appears anywhere, so the rule applies to any call, whereas rewriting `if c, do: true, else: e` to `c || e` needs `c` to be a boolean.

Stating the laws turned up real problems. The checker used to raise `FunctionClauseError` on malformed steps, and a law over every possible input doesn't allow that, so `check/2` is now total. Rules comparing branches with `===` also failed to line up with Lean's equality on maps whose keys are stored in a different order. The proofs now carry the fact that every term is in canonical form.

Two more laws cover the trusted code outside the checker. `valid_sound` says that any printed AST `Rewrite.valid?/3` accepts lowers to a term that evaluates exactly as the original does. `rewrite_valid` says that `Rewrite.rewrite/2` only ever returns ASTs that `valid?/3` accepts. Between them they cover the path from the AST burnish read to the AST it hands to the printer.

## Getting back to Elixir

The checker's output is a core term, and what's wanted is Elixir, preferably Elixir that still looks like what the author wrote. `Lower.raise_like/2` rebuilds the AST from the term and reuses the original wherever possible. An unchanged subterm is printed exactly as written, a moved one keeps its original spelling, and a one-line `if` stays on one line. burnish then lowers what it built and requires the result to be exactly the checked term. When it isn't, the code is built from scratch instead, by a path with a round-trip proof of its own.

Some things lie outside what Lynx can see. Elixir's printer changes code in a few edge cases, so the formatter parses back everything it prints and compares. Comments aren't in the AST at all, as Elixir keeps them by line number, and moving code around could strand one. An expression with a comment inside is left alone for that reason. A formatter also has to be idempotent, so burnish repeats its pass until a pass changes nothing. The passes are bound to end because each rewrite makes the file strictly smaller.

Code that burnish didn't rewrite is never reprinted from an AST. A file with nothing to simplify comes out byte for byte as `mix format` would print it.

## Taste

A proved rewrite still has to be worth taking. The first test is size, meaning the printed code must have fewer nodes than the original. Several refusals come on top, each one added after reading what burnish did to real code.

It won't build a junction of a boolean and a value. This line is shorter than the `case` it came from and behaves identically:

```elixir
:ets.lookup(t, k) == [] && :ets.insert(t, {k, v})
```

It also returns either `false` or whatever `:ets.insert/2` returns, with a side effect tucked inside an operator. The `case` read as a choice, so burnish keeps it. `salt || nonce` is fine, the left side being a value and the right its default.

It won't build an operator whose operand runs over several lines, since an `if` with a long `else` reads better than `cond || <eight lines>`.

It won't merge the clauses of a multi-clause `cond`. Nor will it turn a discarded conditional, one whose value is thrown away, into an operator expression.

These refusals need no proofs, as all they can do is turn a rewrite down.

## Where it's allowed to rewrite

The first version of burnish rewrote five files in a corpus of open source code and got every one of them wrong. `Ash.Expr.expr(1 + 1)` became `Ash.Expr.expr(2)`, but `expr` is a macro that reads its argument's AST, so the rewrite changed what Ash saw. `assert x == 4 + 45` became `assert x == 49`, and since `assert` quotes the expression it was given, the failure message changed with it.

burnish can't tell whether a call is a macro without compiling the project. `Burnish.Positions` therefore descends only into places known to be evaluated: the arguments of `Kernel`'s functions, the bodies of the special forms that run their blocks, calls into Erlang modules, and calls into standard library modules that define no macros. Everything else is left exactly as written. A law proves that the descent keeps to that table. Whether the table matches Elixir is a claim about Elixir itself. It has been reviewed against Elixir 1.20, but it can't be proved.

Two further guards surround it. A file that aliases something else to a standard library name, as in `alias MyApp.Map`, loses burnish's trust in that name. A file that overrides `Kernel`'s imports is left alone entirely, because `+` might no longer be `+`.

## Library calls

Several of the more useful rewrites have nothing to do with operators.

People often write a default argument out by hand, as in `Enum.join(xs, "")`. Dropping it is safe because Elixir compiles `Enum.join/1` as a call of `Enum.join/2` with `""`. `Burnish.Defaults` keeps a table of such functions, and each entry has its own equation in Lean, proved from the standard library's compiled code. The law file won't compile unless its equations name exactly the entries in the table, so the table and the proofs can't drift apart.

Fusions merge two library calls into one. `Enum.map(xs, f) |> Map.new()` becomes `Map.new(xs, f)`, and the proof comes from `Map`'s and `Enum`'s own source as Lynx translates it: `Map.new/2` turns out to be `Enum.map/2` followed by the same call that `Map.new/1` makes. The rewrite needs one fact about `f`, that it takes one argument, and gets it from the syntax. Either `f` is an `fn` whose clauses take one argument or it is a capture like `&foo/1`. `MapSet.new/2` works the same way.

`Enum.with_index/2` took the most care. Pairing each element with an index and then taking the pair apart again,

```elixir
xs |> Enum.with_index() |> Enum.map(fn {x, i} -> f(x, i) end)
```

can become `Enum.with_index(xs, fn x, i -> f(x, i) end)`, though only on some subjects. On a list, both versions call the function on each element in order. A stream behaves differently: the first version runs the whole stream before calling the function once, and the second interleaves the two. A test can tell them apart if the stream and the function both send messages. By default, then, burnish fuses only where it can see that `xs` is a list, which means a list literal, `Tuple.to_list/1`, or `String.split/2` with a literal pattern. Each of those is proved to return a list or raise.

## How strict to be

Up to this point every rewrite keeps the code's value, its exception, and each call it makes, in order. burnish calls this relation `:same` and uses it by default. It is strict enough to rule out some rewrites people badly want.

Take `Enum.map/2` piped into `Enum.join/2`, which nearly everyone would sooner write as `Enum.map_join/3`. The two return the same thing whenever they return, and each raises whenever the other does. They don't always raise the same exception. Suppose `f` returns a tuple for the first element and raises on the second. The pipeline calls `f` on every element before it converts anything to a string, so it raises `f`'s error. `map_join` converts each result as soon as `f` returns it, so it raises `Protocol.UndefinedError` on the tuple before `f` ever sees the second element.

That difference is observable in general, and a law in `test/laws/relation_test.exs` says so: `:a + 1` and `hd([])` both raise, but `catch :error, :badarith` returns for one and not the other. A `rescue` clause, a supervisor's crash log and a test's `assert_raise` can all tell exceptions apart.

The choice is left to the user. With `relation: :raises` burnish keeps every value and whether the code raises, though not which exception or what was called before raising. Under `:raises` it fuses `map_join` and indexes any enumerable with `with_index/2`. `.formatter.exs` can differ per directory, so `lib/` can choose `:raises` while `test/` stays strict. Setting the option amounts to a claim that nothing depends on which exception comes out, and burnish has no means of checking it.

## Running it on real code

burnish was run with `relation: :raises` over 107 open source projects and several of its author's own, 16,411 files in total. It changed 566 of them, in 826 places. Most of the taste rules came from reading through those changes. The last round of reading removed about a hundred, among them the `ets` junctions above, branch swaps that buried an error case beneath a long body, and `if !is_nil(x)` where `if x != nil` reads better.

Electric's storage code produced one of the nicer rewrites of that run. It polls for a file:

```elixir
cond do
  File.exists?(Snapshot.chunk_file_path(opts, chunk_number), [:raw]) ->
    Snapshot.stream_chunk_lines(opts, chunk_number)

  last_snapshot_chunk(opts) != nil ->
    []

  true ->
    if shape_gone?(opts) do
      []
    else
      Process.sleep(50)

      wait_for_chunk_file_or_snapshot_end(
        opts,
        chunk_number,
        max_wait_time,
        total_wait_time + 50
      )
    end
end
```

Two branches return `[]`, and burnish merges them:

```elixir
  last_snapshot_chunk(opts) != nil || shape_gone?(opts) ->
    []

  true ->
    Process.sleep(50)

    wait_for_chunk_file_or_snapshot_end(
      opts,
      chunk_number,
      max_wait_time,
      total_wait_time + 50
    )
```

The calls and their order are unchanged, and the nesting is one level shallower.

The next test was to use it for real. burnish went into seven of its author's projects as a plugin with `relation: :raises`, `mix format` was run in earnest, and each project's tests were run on the result.

| Project | Files | `mix format` | With burnish | Files changed |
|---|---|---|---|---|
| heddle | 39 | 0.46 s | 0.60 s | 2 |
| presubmit | 113 | 0.47 s | 0.62 s | 1 |
| pentiment | 36 | 0.47 s | 0.61 s | 3 |
| beam_spy | 75 | 0.41 s | 0.83 s | 3 |
| roux | 165 | 0.47 s | 0.74 s | 3 |
| quail | 49 | 0.48 s | 0.58 s | 0 |
| argus | 1,611 | 3.12 s | 3.82 s | 40 |

Each time is the median of five runs of `mix format --check-formatted --force`. The laptop was busy with other work when they were taken, so they wander by a few tenths of a second between runs, and on a quieter day the argus baseline was 1.2 s. The gap between the two columns is more reliable than either column: a tenth to a third of a second on a small project, and well under a second on a large one.

Argus was the instructive one. Its first run changed 52 files, and the changes under `test/fixtures` were wrong in a way no proof could catch. Fixture files hold code written in a particular shape so that argus's own tests can check what the analyzer makes of it. One of them calls `Enum.find(archives, nil, &:zlib.gunzip/1)` to show that argus follows the function into `Enum.find/3`. burnish dropped the `nil`, correctly, and in doing so produced the `Enum.find/2` the fixture existed to avoid. The `:exclude` option exists for cases like this. With `exclude: ["test/fixtures"]` the run changed 40 files, and all 40 changes were fit to commit. Argus's test suite gave the same totals with and without the rewrites.

Every run was idempotent, in that a second `mix format --check-formatted` passed. Every project compiled, and the tests that passed before still passed. beam_spy has some tests that already fail on OTP 29, and they fail the same way on either side of the rewrite.

## What you're trusting

For a rewrite burnish prints to be correct, a few things have to be right.

You're trusting Elixir, the BEAM and Lean, and Lynx's translation of Elixir into Lean. Lynx is a young project, as burnish is, and burnish's proofs lean on it. Where Lynx can't model something the law cuts it off, and `docs/lynx-limitations.md` lists every place that happened.

Then there is the table of which arguments Elixir evaluates, reviewed but not proved, and Elixir's printer and parser, which burnish checks by parsing its output back.

A few rewrites under `:raises` rest on tests where the others have proofs: `map_join` on ranges and structs, and `with_index/2` on streams. Lynx stops at Elixir's `Enumerable` protocol, so those depend on the protocol's contract and on property tests.

The e-graph, the extraction, the cost function and the taste rules need no trust at all. If one of them is wrong, the worst outcome is a rewrite that reads badly or one that burnish misses. A rewrite that changes what the program does can't come out of them.

## Where it goes from here

Closures are the largest open question. Fusing two `Enum.map/2` calls into one requires reasoning about the functions' bodies. That means binders in the core, which the e-graph was built to leave out. `test/laws/closures_test.exs` proves what the fused map would mean, so the semantics are ready, but it's unclear whether the engine work would pay for itself. Of roughly two hundred chains of two `Enum.map/2` calls counted in the corpus, not one had a body simple enough for the fusion to be sound.

Credo is the other direction. Many of its refactoring checks flag code that has an exact rewrite, and burnish could apply those fixes with a proof behind each. `docs/research.md` keeps the questions burnish has answered and those it hasn't. Reports of any rewrite it gets wrong are very welcome.
