import Proofs.ContactAll

/-!
Checks for Conjecture 6.6 of Elizalde and Rubey.
-/

namespace Contacts

open Finset

#print axioms end_case
#print axioms no_left
#print axioms no_right
#print axioms touchLemma
#print axioms equi_staircase_all
#print axioms conjecture_6_6

/-- `T = NNEE` and `B = EENN` satisfy the hypothesis. -/
lemma region_ex : Region 4 (range 2) (low 2) where
  subT := by decide
  subB := by decide
  card := by decide
  lt := fun i h1 h2 =>
    (by decide : ∀ i < 4, 0 < i → ht (low 2) i < ht (range 2) i) i h2 h1

/-- The first statement is false for `T = NNEE` and `B = EENN`. -/
example : ¬ SameDist 4 (range 2) (low 2) (fun P => ec 4 P (low 2)) (fun P => nc 4 P (range 2))
    (fun P => ec 4 P (low 2)) (fun P => ec 4 P (range 2)) := by
  intro h
  have h1 := ((conjecture_6_6 region_ex).out 1 5).1 h
  obtain ⟨n, hn, h2⟩ := h1
  obtain rfl : n = 2 := by omega
  revert h2
  decide

/-- The first statement is true for `T = NENE` and `B = EENN`. -/
example : SameDist 4 (evens 2) (low 2) (fun P => ec 4 P (low 2)) (fun P => nc 4 P (evens 2))
    (fun P => ec 4 P (low 2)) (fun P => ec 4 P (evens 2)) := by
  have h := (conjecture_6_6 (region_low 2)).out 1 5
  exact h.2 ⟨2, rfl, Or.inl rfl⟩

end Contacts
