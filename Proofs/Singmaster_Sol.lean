import Proofs.Singmaster_Core
import Proofs.Singmaster_Enum
import Mathlib.Tactic
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Singmaster N(27744) = 2: the set of solutions is exactly the two explicit lists.
split out of `Singmaster_27744` to keep each module's elaboration within the memory cap.
The finite enumeration `coresOf_27744_enum` (in `Singmaster_Enum`) is now a
pure kernel certificate; see `Singmaster_CertL`..`Cert4` and `Singmaster_EnumGen`. -/

namespace Singmaster

open List

/-- Solutions of length `n`: nondecreasing lists of positive integers with
sum = product. -/
def Sol (n : ℕ) : Set (List ℕ) :=
  {l | l.length = n ∧ l.Pairwise (· ≤ ·) ∧ (∀ a ∈ l, 1 ≤ a) ∧
    l.sum = l.prod}

/-- The two solutions for n = 27744, as explicit lists. -/
def solA : List ℕ := List.replicate 27742 1 ++ [2, 27744]

def solB : List ℕ :=
  List.replicate 27736 1 ++ [2, 2, 2, 2, 2, 2, 5, 87]

theorem coresOf_27744 :
    coresOf 27744 = [[2, 27744], [2, 2, 2, 2, 2, 2, 5, 87]] :=
  coresOf_27744_enum

theorem core_sol_A : IsCoreSolution 27744 [2, 27744] := by
  refine ⟨by norm_num, by norm_num [List.prod_cons, List.sum_cons], ?_, by norm_num⟩
  rw [List.pairwise_pair]
  norm_num

theorem core8_pairwise : ([2, 2, 2, 2, 2, 2, 5, 87] : List ℕ).Pairwise (· ≤ ·) := by
  repeat rw [List.pairwise_cons]
  simp

theorem core_sol_B : IsCoreSolution 27744 [2, 2, 2, 2, 2, 2, 5, 87] := by
  refine ⟨by norm_num, by norm_num [List.prod_cons, List.sum_cons], core8_pairwise, by norm_num⟩

theorem solA_length : solA.length = 27744 := by
  unfold solA
  rw [length_append, length_replicate]
  norm_num

theorem solB_length : solB.length = 27744 := by
  unfold solB
  rw [length_append, length_replicate]
  norm_num

theorem solA_sum_prod : solA.sum = solA.prod := by
  unfold solA
  rw [sum_append, prod_append, sum_const_nat, prod_replicate]
  norm_num

theorem solB_sum_prod : solB.sum = solB.prod := by
  unfold solB
  rw [sum_append, prod_append, sum_const_nat, prod_replicate]
  norm_num

theorem solA_pairwise : solA.Pairwise (· ≤ ·) := by
  unfold solA
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
  · rw [List.pairwise_pair]
    norm_num
  · intro a ha b hb
    have ha1 : a = 1 := by
      rw [List.mem_replicate] at ha
      exact ha.2
    have hb2 : b = 2 ∨ b = 27744 := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · left; rfl
      · right; rfl
    omega

theorem solB_pairwise : solB.Pairwise (· ≤ ·) := by
  unfold solB
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), core8_pairwise, ?_⟩
  intro a ha b hb
  have ha1 : a = 1 := by
    rw [List.mem_replicate] at ha
    exact ha.2
  have hb2 : 2 ≤ b := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  omega

theorem solA_pos : ∀ a ∈ solA, 1 ≤ a := by
  intro a ha
  unfold solA at ha
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · rw [List.mem_replicate] at ha
    rw [ha.2]
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num

theorem solB_pos : ∀ a ∈ solB, 1 ≤ a := by
  intro a ha
  unfold solB at ha
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · rw [List.mem_replicate] at ha
    rw [ha.2]
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem sol_mem_A : solA ∈ Sol 27744 :=
  ⟨solA_length, solA_pairwise, solA_pos, solA_sum_prod⟩

theorem sol_mem_B : solB ∈ Sol 27744 :=
  ⟨solB_length, solB_pairwise, solB_pos, solB_sum_prod⟩



end Singmaster
