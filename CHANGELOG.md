# Changelog

## Unreleased

- `Burnish.Formatter`, a `mix format` plugin that simplifies expressions
  before formatting them, through an e-graph whose every rewrite is
  replayed by a checker proved in Lean. It simplifies only arguments
  known to be evaluated, never patterns, guards, quoted code or macro
  arguments, and prints a file with nothing to simplify exactly as
  Elixir's formatter does.
- The formatter parses back what it prints and keeps a file's original
  code if the result is not the code it meant: Elixir prints
  `(!if c do a else b end) + 1` as `!if c do a else b end + 1`, which
  means `!((if ...) + 1)`.
