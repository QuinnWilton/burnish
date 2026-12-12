defmodule Burnish.CallsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  import Burnish.Test.Rule

  require Integer

  # The patterns the corpus holds, over the calls that produce them: a
  # rule about a call is sound when the call's result has the type the
  # rule needs, whatever its arguments.

  # Map.has_key?(m, k) == true → Map.has_key?(m, k)
  rule has_key_true({m, k}), Map.has_key?(m, k) == true, Map.has_key?(m, k)

  # !!Map.has_key?(m, k) → Map.has_key?(m, k)
  rule has_key_not_not({m, k}), !!Map.has_key?(m, k), Map.has_key?(m, k)

  # Keyword.has_key?(kw, k) == true → Keyword.has_key?(kw, k)
  rule keyword_true({kw, k}), Keyword.has_key?(kw, k) == true, Keyword.has_key?(kw, k)

  # length(xs) == 0 → xs == []
  # credo:disable-for-next-line Credo.Check.Warning.ExpensiveEmptyEnumCheck
  rule length_zero(xs), length(xs) == 0, xs == []

  # The calls `Burnish.Core.returns_boolean?/1` names return a boolean
  # when they return, whatever their arguments.
  Module.register_attribute(__MODULE__, :boolean_laws, accumulate: true)

  returns_boolean is_atom_boolean(x), is_atom(x)
  returns_boolean is_binary_boolean(x), is_binary(x)
  returns_boolean is_bitstring_boolean(x), is_bitstring(x)
  returns_boolean is_boolean_boolean(x), is_boolean(x)
  returns_boolean is_float_boolean(x), is_float(x)
  returns_boolean is_function_boolean(x), is_function(x)
  returns_boolean is_function_arity_boolean({x, n}), is_function(x, n)
  returns_boolean is_integer_boolean(x), is_integer(x)
  returns_boolean is_list_boolean(x), is_list(x)
  returns_boolean is_map_boolean(x), is_map(x)
  returns_boolean is_map_key_boolean({m, k}), is_map_key(m, k)
  returns_boolean is_nil_boolean(x), is_nil(x)
  returns_boolean is_number_boolean(x), is_number(x)
  returns_boolean is_pid_boolean(x), is_pid(x)
  returns_boolean is_port_boolean(x), is_port(x)
  returns_boolean is_reference_boolean(x), is_reference(x)
  returns_boolean is_tuple_boolean(x), is_tuple(x)
  returns_boolean is_struct_boolean(x), is_struct(x)
  returns_boolean is_exception_boolean(x), is_exception(x)
  returns_boolean not_boolean(x), not x
  returns_boolean exact_boolean({x, y}), x === y
  returns_boolean not_exact_boolean({x, y}), x !== y
  returns_boolean map_has_key_boolean({m, k}), Map.has_key?(m, k)
  returns_boolean keyword_has_key_boolean({kw, k}), Keyword.has_key?(kw, k)
  returns_boolean keyword_boolean(kw), Keyword.keyword?(kw)
  returns_boolean map_equal_boolean({a, b}), Map.equal?(a, b)
  returns_boolean keymember_boolean({l, k, p}), List.keymember?(l, k, p)
  returns_boolean is_even_boolean(x), Integer.is_even(x)
  returns_boolean is_odd_boolean(x), Integer.is_odd(x)

  # The String predicates `Burnish.Core.returns_boolean?/1` names with a
  # literal string as their pattern return a boolean when they return,
  # whatever their subject, for a binary pattern.
  Module.register_attribute(__MODULE__, :binary_pattern_laws, accumulate: true)
  returns_boolean_on_binary contains_boolean({s, p}), String.contains?(s, p)
  returns_boolean_on_binary ends_with_boolean({s, p}), String.ends_with?(s, p)
  returns_boolean_on_binary starts_with_boolean({s, p}), String.starts_with?(s, p)

  {functions, remotes} = Burnish.Core.boolean_calls()

  if Enum.sort(@boolean_laws) != Enum.sort(functions ++ remotes) do
    raise "the boolean laws do not cover Burnish.Core.boolean_calls/0 exactly"
  end

  if Enum.sort(@binary_pattern_laws) != Enum.sort(Burnish.Core.binary_pattern_calls()) do
    raise "the binary pattern laws do not cover Burnish.Core.binary_pattern_calls/0 exactly"
  end

  # Whether `xs` is a proper list: no guard can say so.
  @doc false
  def proper_list?([]), do: true
  def proper_list?([_ | tail]), do: proper_list?(tail)
  def proper_list?(_xs), do: false

  laws "rules about calls" do
    postlude ["sides", "calls"]

    cutoff_impls Enumerable, except: [List]
    cutoff IO

    # `String` reaches every `Enumerable` implementation through its
    # list-of-patterns clause, one of which calls back into `Enum`, and
    # `IO` through its compiled-pattern clause: cycles Lynx cannot
    # translate. A binary pattern reaches neither clause, so the laws
    # below hold without them.
    law starts_with_boolean(s, p),
      requires: is_binary(p),
      ensures: starts_with_boolean?({s, p}),
      proof:
        ~LEAN"exact ⟨0, fun _ _ => by simp only [Lynx.apply_eq]; exact CallsLaws.starts_with_boolean _ _ _ requires⟩"

    law ends_with_boolean(s, p),
      requires: is_binary(p),
      ensures: ends_with_boolean?({s, p}),
      proof:
        ~LEAN"exact ⟨0, fun _ _ => by simp only [Lynx.apply_eq]; exact CallsLaws.ends_with_boolean _ _ _ requires⟩"

    law contains_boolean(s, p),
      requires: is_binary(p),
      ensures: contains_boolean?({s, p}),
      proof: ~LEAN"exact CallsLaws.contains_boolean _ _ requires"

    law has_key_true(m, k),
      ensures: has_key_true?({m, k}),
      proof: ~LEAN"exact CallsLaws.has_key_true _ _"

    law has_key_not_not(m, k),
      ensures: has_key_not_not?({m, k}),
      proof: ~LEAN"exact CallsLaws.has_key_not_not _ _"

    law keyword_true(kw, k),
      ensures: keyword_true?({kw, k}),
      proof: ~LEAN"exact CallsLaws.keyword_true _ _"

    law is_atom_boolean(x),
      ensures: is_atom_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_atom_boolean _"

    law is_binary_boolean(x),
      ensures: is_binary_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_binary_boolean _"

    law is_bitstring_boolean(x),
      ensures: is_bitstring_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_bitstring_boolean _"

    law is_boolean_boolean(x),
      ensures: is_boolean_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_boolean_boolean _"

    law is_float_boolean(x),
      ensures: is_float_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_float_boolean _"

    law is_function_boolean(x),
      ensures: is_function_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_function_boolean _"

    law is_function_arity_boolean(x, n),
      ensures: is_function_arity_boolean?({x, n}),
      proof: ~LEAN"exact CallsLaws.is_function_arity_boolean _ _"

    law is_integer_boolean(x),
      ensures: is_integer_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_integer_boolean _"

    law is_list_boolean(x),
      ensures: is_list_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_list_boolean _"

    law is_map_boolean(x),
      ensures: is_map_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_map_boolean _"

    law is_map_key_boolean(m, k),
      ensures: is_map_key_boolean?({m, k}),
      proof: ~LEAN"exact CallsLaws.is_map_key_boolean _ _"

    law is_nil_boolean(x),
      ensures: is_nil_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_nil_boolean _"

    law is_number_boolean(x),
      ensures: is_number_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_number_boolean _"

    law is_pid_boolean(x),
      ensures: is_pid_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_pid_boolean _"

    law is_port_boolean(x),
      ensures: is_port_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_port_boolean _"

    law is_reference_boolean(x),
      ensures: is_reference_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_reference_boolean _"

    law is_tuple_boolean(x),
      ensures: is_tuple_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_tuple_boolean _"

    law is_struct_boolean(x),
      ensures: is_struct_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_struct_boolean _"

    law is_exception_boolean(x),
      ensures: is_exception_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_exception_boolean _"

    law not_boolean(x),
      ensures: not_boolean?(x),
      proof: ~LEAN"exact CallsLaws.not_boolean _"

    law exact_boolean(x, y),
      ensures: exact_boolean?({x, y}),
      proof: ~LEAN"exact CallsLaws.exact_boolean _ _"

    law not_exact_boolean(x, y),
      ensures: not_exact_boolean?({x, y}),
      proof: ~LEAN"exact CallsLaws.not_exact_boolean _ _"

    law map_has_key_boolean(m, k),
      ensures: map_has_key_boolean?({m, k}),
      proof: ~LEAN"exact CallsLaws.map_has_key_boolean _ _"

    law keyword_has_key_boolean(kw, k),
      ensures: keyword_has_key_boolean?({kw, k}),
      proof: ~LEAN"exact CallsLaws.keyword_has_key_boolean _ _"

    law keyword_boolean(kw),
      ensures: keyword_boolean?(kw),
      proof: ~LEAN"exact CallsLaws.keyword_boolean _"

    law map_equal_boolean(a, b),
      ensures: map_equal_boolean?({a, b}),
      proof: ~LEAN"exact CallsLaws.map_equal_boolean _ _"

    law keymember_boolean(l, k, p),
      ensures: keymember_boolean?({l, k, p}),
      proof: ~LEAN"exact CallsLaws.keymember_boolean _ _ _"

    law is_even_boolean(x),
      ensures: is_even_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_even_boolean _"

    law is_odd_boolean(x),
      ensures: is_odd_boolean?(x),
      proof: ~LEAN"exact CallsLaws.is_odd_boolean _"

    # Sound only for proper lists: on `[1 | 2]`, `length/1` raises and
    # `xs == []` is false (`CallsLaws.length_zero_wrong`). `is_list/1`
    # does not tell the two apart, so no guard admits the rule.
    law length_zero_proper(xs),
      requires: proper_list?(xs),
      ensures: length_zero?(xs),
      proof: ~LEAN"exact CallsLaws.length_zero_proper _ requires"
  end
end
