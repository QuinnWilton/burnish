# burnish

A mix format plugin that simplifies Elixir by equality saturation over its
own small e-graph engine, where every rewrite rule carries a Lean proof of
equivalence (through [Lynx](https://github.com/josevalim/lynx)) and the
engine is proved correct as far as Lynx allows. Research stage.

## Architecture

- `Burnish.Core` — the expressions burnish rewrites and `eval/2`, their
  meaning; every rule is proved against `eval/2`. One clause per form,
  with literal patterns: Lynx translates those to match arms, and Lean's
  functional induction gives the proofs one case per clause.

## Laws

`BURNISH_LAWS=1 mix deps.get && BURNISH_LAWS=1 mix test --only laws`
proves the laws in `test/laws` in Lean with Lynx (needs elan:
`export PATH=$HOME/.elan/bin:$PATH`; built in `_build/laws`).

- `test/laws/rules_test.exs` proves rules over plain Elixir (the
  `Burnish.Test.Rule.rule/3` macro): a rule's two sides give the same
  value or raise the same exception. Unguarded rules that are wrong on
  some term are refuted in `Proofs.lean` by a concrete counterexample.
- `test/laws/core_test.exs` proves `Burnish.Core`: the `integer?/1` and
  `total?/1` analyses sound, rules over the core, and in its postlude
  `replace_congr`, that rewriting a subexpression to one that evaluates
  alike leaves the whole evaluating alike.

Lynx's limits as burnish meets them are in `docs/lynx-limitations.md`:
add to it whenever Lynx gets in the way of a proof.

## Development commands

```bash
mix test                      # run all tests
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
