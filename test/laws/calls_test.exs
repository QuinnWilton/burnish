defmodule Burnish.CallsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  import Burnish.Test.Rule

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

  # Whether `xs` is a proper list: no guard can say so.
  @doc false
  def proper_list?([]), do: true
  def proper_list?([_ | tail]), do: proper_list?(tail)
  def proper_list?(_xs), do: false

  laws "rules about calls" do
    postlude ["sides", "calls"]

    law has_key_true(m, k),
      ensures: has_key_true?({m, k}),
      proof: ~LEAN"exact CallsLaws.has_key_true _ _"

    law has_key_not_not(m, k),
      ensures: has_key_not_not?({m, k}),
      proof: ~LEAN"exact CallsLaws.has_key_not_not _ _"

    law keyword_true(kw, k),
      ensures: keyword_true?({kw, k}),
      proof: ~LEAN"exact CallsLaws.keyword_true _ _"

    # Sound only for proper lists: on `[1 | 2]`, `length/1` raises and
    # `xs == []` is false (`CallsLaws.length_zero_wrong`). `is_list/1`
    # does not tell the two apart, so no guard admits the rule.
    law length_zero_proper(xs),
      requires: proper_list?(xs),
      ensures: length_zero?(xs),
      proof: ~LEAN"exact CallsLaws.length_zero_proper _ requires"
  end
end
