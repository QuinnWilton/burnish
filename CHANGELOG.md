# Changelog

## Unreleased

- `Burnish.Formatter`, a `mix format` plugin that simplifies expressions
  before formatting them, through an e-graph whose every rewrite is
  replayed by a checker proved in Lean. It simplifies only arguments
  known to be evaluated, never patterns, guards, quoted code or macro
  arguments, and prints a file with nothing to simplify exactly as
  Elixir's formatter does.
