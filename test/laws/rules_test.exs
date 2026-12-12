defmodule Burnish.RulesLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  import Burnish.Test.Rule

  # x + 0 → x
  rule add_zero(x), x + 0, x

  # x - x → 0, the rule under test: its left side is the point.
  # credo:disable-for-next-line Credo.Check.Warning.OperationOnSameValues
  rule sub_same(x), x - x, 0

  # x && false → false
  rule and_false(x), x && false, false

  # if x, do: false, else: true → !x
  rule if_not(x), if(x, do: false, else: true), !x

  # false || x → x
  rule or_false(x), false || x, x

  # [x] ++ xs → [x | xs]
  rule cons({x, xs}), [x] ++ xs, [x | xs]

  laws "rewrite rules" do
    postlude ["sides", "rules"]

    law add_zero_integer(x),
      requires: is_integer(x),
      ensures: add_zero?(x),
      proof: ~LEAN"exact RulesLaws.add_zero_integer _ requires"

    law sub_same_integer(x),
      requires: is_integer(x),
      ensures: sub_same?(x),
      proof: ~LEAN"exact RulesLaws.sub_same_integer _ requires"

    law and_false_boolean(x),
      requires: is_boolean(x),
      ensures: and_false?(x),
      proof: ~LEAN"exact RulesLaws.and_false_boolean _ requires"

    law if_not(x),
      ensures: if_not?(x),
      proof: ~LEAN"exact RulesLaws.if_not _"

    law or_false(x),
      ensures: or_false?(x),
      proof: ~LEAN"exact RulesLaws.or_false _"

    law cons(x, xs),
      ensures: cons?({x, xs}),
      proof: ~LEAN"exact RulesLaws.cons _ _"
  end
end
