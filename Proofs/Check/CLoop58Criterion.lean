module

import Proofs.CLoop58Criterion

/-! Final check: print the full criterion signature and axiom dependencies, and use the
explicit instance `K = Q = F2^2` with `q x y = x + y` to verify that the interface
hypotheses are satisfiable (a non-vacuous wiring check). -/

open CLoop58.Criterion

#print CLoop58.Criterion.Target
#print axioms CLoop58.Criterion.criterion
#print axioms CLoop58.Criterion.hasCharacter_of_realized
#print axioms CLoop58.Criterion.Extension.realized_of_hasCharacter

theorem f2_hK : ∀ a : ZMod 2 × ZMod 2, a + a = 0 := by decide

theorem f2_steiner : Steiner (0 : ZMod 2 × ZMod 2) (fun x y => x + y) :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem f2_moreThanTwo : MoreThanTwo (0 : ZMod 2 × ZMod 2) :=
  ⟨(1, 0), (0, 1), by decide, by decide, by decide⟩

theorem f2_hasCharacter : HasCharacter (0 : ZMod 2 × ZMod 2) (fun x y => x + y) :=
  ⟨fun x => x.1 == 1, by decide, by decide, by decide⟩

/-- Non-vacuity: the hypotheses (exponent 2, Steiner, MoreThanTwo, Realized/HasCharacter)
hold simultaneously on the F2^2 instance, with concrete witnesses in both directions. -/
theorem f2_realized : Realized (ZMod 2 × ZMod 2) (0 : ZMod 2 × ZMod 2) (fun x y => x + y) :=
  Extension.realized_of_hasCharacter f2_hK f2_moreThanTwo f2_steiner f2_moreThanTwo f2_hasCharacter

theorem f2_target : Target (ZMod 2 × ZMod 2) (0 : ZMod 2 × ZMod 2) (fun x y => x + y) :=
  criterion _ _ _

#print axioms f2_realized
#print axioms f2_target
