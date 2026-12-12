# Lynx is a dependency only under BURNISH_LAWS, so its macros are listed
# here rather than imported.
laws_macros = [
  laws: 2,
  law: 2,
  postlude: 1,
  cutoff: 1,
  cutoff_impls: 2,
  dynamic: 1,
  termination_suffix: 2,
  rule: 3,
  returns_boolean: 2,
  returns_boolean_on_binary: 2
]

[
  inputs: ["{mix,.formatter}.exs", "{config,lib,test}/**/*.{ex,exs}"],
  locals_without_parens: laws_macros
]
