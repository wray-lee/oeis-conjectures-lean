import Proofs.ContactMain

/-!
Checks for the contact statistics of lattice paths between two boundaries.
-/

namespace Contacts

open Finset

#print axioms contact_formula
#print axioms cnt_top_right
#print axioms cnt_top_bot
#print axioms Extremal.staircase
#print axioms sumOnly_iff

/-- The hypothesis of `sumOnly_iff` is satisfiable: `T = NNEE` and `B = ENEN`. -/
example : Region 4 (range 2) (odds 2) where
  subT := by decide
  subB := by decide
  card := by decide
  lt := fun i h1 h2 =>
    (by decide : ∀ i < 4, 0 < i → ht (odds 2) i < ht (range 2) i) i h2 h1

/-- There are five paths between `NNEE` and `ENEN`. -/
example : (Paths 4 (range 2) (odds 2)).card = 5 := by decide

/-- Two bottom and no left contacts, one of each, no bottom and two left contacts. -/
example : cnt 4 (range 2) (odds 2) (fun P => ec 4 P (odds 2)) (fun P => nc 4 P (range 2)) 2 0 = 1 ∧
    cnt 4 (range 2) (odds 2) (fun P => ec 4 P (odds 2)) (fun P => nc 4 P (range 2)) 1 1 = 1 ∧
    cnt 4 (range 2) (odds 2) (fun P => ec 4 P (odds 2)) (fun P => nc 4 P (range 2)) 0 2 = 1 := by
  decide

/-- The property fails for `T = NNEE` and `B = EENN`. -/
example : ¬ SumOnly 4 (range 2) (low 2) := by
  intro h
  exact absurd (h 2 0 1 1 rfl) (by decide)

end Contacts
