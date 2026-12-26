import Proofs.BhUp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The cost of an element of affine type B

J. B. Lewis and B. E. Tenner, "Bargain hunting in a Coxeter group", Ann. Comb. 28 (2024), 961-976,
arXiv:2302.04404, Conjecture 4.2.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w : Equiv.Perm ℤ}

/-- `j` is good for `w`: `w` restricts to a bijection from `±[j]` to itself. -/
def IsGood (w : Equiv.Perm ℤ) (j : ℤ) : Prop :=
  Set.BijOn w {i | 1 ≤ |i| ∧ |i| ≤ j} {i | 1 ≤ |i| ∧ |i| ≤ j}

/-- `j` is very good for `w`: it is good, and the restriction is an even-signed permutation. -/
def IsVeryGood (w : Equiv.Perm ℤ) (j : ℤ) : Prop :=
  IsGood w j ∧ Even #{i ∈ Icc (1 : ℤ) j | w i < 0}

open Classical in
/-- The number of type C blocks. -/
noncomputable def blC (n : ℕ) (w : Equiv.Perm ℤ) : ℕ := 1 + #{j ∈ Icc (1 : ℤ) (n - 1) | IsGood w j}

open Classical in
/-- The number of type B blocks. -/
noncomputable def blB (n : ℕ) (w : Equiv.Perm ℤ) : ℕ :=
  1 + #{j ∈ Icc (1 : ℤ) (n - 1) | IsVeryGood w j}

/-- The cost of a factorization into transpositions, where `t` has the cost `dis n t / 2`. -/
def cost (n : ℕ) (l : List (Equiv.Perm ℤ)) : ℚ := (l.map fun t => (dis n t : ℚ) / 2).sum

theorem isGood_iff (h : InC n w) {j : ℤ} : IsGood w j ↔ Pres w j := by
  constructor
  · intro hg
    refine pres_of h fun i hi => ?_
    have hi := mem_Icc.1 hi
    have e : |i| = i := abs_of_pos (by omega)
    exact (hg.mapsTo (show i ∈ {i : ℤ | 1 ≤ |i| ∧ |i| ≤ j} from ⟨by omega, by omega⟩)).2
  · intro hp
    refine ⟨fun i hi => ?_, w.injective.injOn, fun k hk => ?_⟩
    · obtain ⟨h1, h2⟩ := hi
      have : i ≠ 0 := by rintro rfl; simp at h1
      exact ⟨abs_pos.2 (h.ne_zero this), (hp i).2 h2⟩
    · obtain ⟨h1, h2⟩ := hk
      obtain ⟨i, rfl⟩ := w.surjective k
      have : i ≠ 0 := by rintro rfl; rw [h.zero] at h1; simp at h1
      exact ⟨i, ⟨abs_pos.2 this, (hp i).1 h2⟩, rfl⟩

theorem nc_eq (j : ℤ) : nc w j = #{i ∈ Icc (1 : ℤ) j | w i < 0} := by
  unfold nc
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem bl_diff (h : InC n w) : blC n w = blB n w + #(badS n w) := by
  classical
  have e : ({j ∈ Icc (1 : ℤ) (n - 1) | IsGood w j} : Finset ℤ) =
      ({j ∈ Icc (1 : ℤ) (n - 1) | IsVeryGood w j} : Finset ℤ) ∪ badS n w := by
    ext j
    simp only [mem_filter, mem_union, mem_badS, IsVeryGood, isGood_iff h, mem_Icc]
    constructor
    · rintro ⟨a, b⟩
      by_cases c : Even #{i ∈ Icc (1 : ℤ) j | w i < 0}
      · exact Or.inl ⟨a, b, c⟩
      · refine Or.inr ⟨a.1, a.2, b, ?_⟩
        rw [nc_eq]; exact_mod_cast Nat.not_even_iff_odd.1 c
    · rintro (⟨a, b, _⟩ | c)
      · exact ⟨a, b⟩
      · exact ⟨⟨c.l, c.u⟩, c.p⟩
  have d : Disjoint ({j ∈ Icc (1 : ℤ) (n - 1) | IsVeryGood w j} : Finset ℤ) (badS n w) := by
    rw [disjoint_left]
    intro j h1 h2
    have h1 := (mem_filter.1 h1).2.2
    have h2 := (mem_badS.1 h2).o
    rw [nc_eq] at h2
    exact (Nat.not_odd_iff_even.2 h1) (by exact_mod_cast h2)
  unfold blC blB
  rw [e, card_union_of_disjoint d]; omega

theorem cost_eq (l : List (Equiv.Perm ℤ)) : cost n l = ((l.map (dis n)).sum : ℤ) / 2 := by
  unfold cost
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

/-- **Conjecture 4.2 of Lewis and Tenner.** For every element `w` of affine type B, the minimal cost
of a factorization of `w` into transpositions is `dis(w) / 2 + bl_C(w) - bl_B(w)`. -/
theorem affine_B_cost (hw : InB n w) :
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTransp n t) ∧ l.prod = w ∧ cost n l = c}
      ((dis n w : ℚ) / 2 + blC n w - blB n w) := by
  have e : (dis n w : ℚ) / 2 + blC n w - blB n w = (phi n w : ℚ) / 2 := by
    rw [bl_diff hw.1]; unfold phi; push_cast; ring
  rw [e]
  constructor
  · obtain ⟨l, h1, h2, h3⟩ := upper hw
    refine ⟨l, h1, h2, ?_⟩
    have := lower l h1
    rw [h2] at this
    rw [cost_eq, le_antisymm h3 this]
  · rintro _ ⟨l, h1, rfl, rfl⟩
    rw [cost_eq]
    have : (phi n l.prod : ℚ) ≤ ((l.map (dis n)).sum : ℤ) := by exact_mod_cast lower l h1
    linarith

/-- The cost and half of the displacement differ by at most `n - 1` if `n ≥ 1`. -/
theorem bl_diff_le (hw : InC n w) (hn : 1 ≤ n) : blC n w ≤ blB n w + (n - 1) := by
  have h : #(badS n w) ≤ #(Icc (1 : ℤ) (n - 1)) :=
    card_le_card fun j hj => mem_Icc.2 ⟨(mem_badS.1 hj).l, (mem_badS.1 hj).u⟩
  rw [Int.card_Icc] at h
  rw [bl_diff hw]; omega

end Bargain
