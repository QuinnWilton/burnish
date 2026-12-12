module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

/-!
What `Burnish.Test.Rule.rule/3`'s `name?/1` computes from a rule's two
sides, and the lemma every rule law ends with: equal sides that never
exhaust give the same outcome. Shared by the groups that state rules.
-/

namespace Sides

open Lynx

/-- A side's outcome, as the rule's comparison catches it. -/
def outcome (side : Except Exception Term) : Except Exception Term :=
  Lynx.Except.tryWith
    (do
      let v ← side
      pure (Term.tuple #[Term.atom "ok", v]))
    (fun r => pure r)
    (fun e =>
      have c := Exception.classTerm e
      have r := Exception.reason e
      pure (Term.tuple #[c, r]))

/-- What a rule's `name?/1` computes from its two sides. -/
def same (l r : Except Exception Term) : Except Exception Term := do
  let a ← outcome l
  let b ← outcome r
  Erlang.erlang.«=:=/2» a b

/-- Equal sides that never exhaust give the same outcome. -/
theorem same_of_eq {l r : Except Exception Term} (h : l = r) (nx : l ≠ .error .exhausted) :
    same l r = .ok Term.true := by
  subst h
  cases l with
  | ok v => simp [same, outcome]
  | error e =>
    have ne : e ≠ .exhausted := fun h => nx (by rw [h])
    simp [same, outcome, Lynx.Except.tryWith_error _ _ _ ne]

end Sides
