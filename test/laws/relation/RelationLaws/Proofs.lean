module

public import Elixir.Burnish.RelationLawsTest
public import Erlang.program

@[expose] public section

/-!
"Raises iff the original raises" is not kept by a context that catches:
`:a + 1` and `hd([])` both raise, but `catch :error, :badarith` returns
from the first and not from the second. The law is one run, at any call
depth past the one the closure calling `caught/1` takes.
-/

namespace RelationLaws

open Lynx
open Elixir.Burnish.RelationLawsTest

theorem weak_relation_not_kept_by_catch (k : Nat) :
    «weak_relation_not_kept_by_catch:ensures/0» (Dispatcher.ofTable Erlang.program.fun_table (k + 1)) =
      .ok Term.true := by
  simp [«weak_relation_not_kept_by_catch:ensures/0», «raises?/1», «caught/1», «bad_sum/1», «bad_head/1»,
    «-weak_relation_not_kept_by_catch:ensures/0-fun-0-/0», «-weak_relation_not_kept_by_catch:ensures/0-fun-1-/0»,
    «-weak_relation_not_kept_by_catch:ensures/0-fun-2-/0», «-weak_relation_not_kept_by_catch:ensures/0-fun-3-/0»,
    «-weak_relation_not_kept_by_catch:ensures/0-fun-4-/0», Erlang.erlang.«+/2», Erlang.erlang.«hd/1»,
    Exception.classTerm, Exception.reason, Exception.withReason]

end RelationLaws
