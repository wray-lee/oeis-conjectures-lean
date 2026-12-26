import Proofs.BhStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Affine type D: evenness conditions and transpositions

The affine Weyl group of type D with window size `n` consists of the affine signed permutations `w`
for which the numbers of `i > 0` with `w i < 0` and of `i < n + 1` with `w i > n + 1` are even.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- Affine type D. -/
def InD (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  InC n w ∧ Even {i : ℤ | 0 < i ∧ w i < 0}.ncard ∧
    Even {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}.ncard

/-! ### The symmetry that exchanges `0` and `n + 1` -/

/-- The map `i ↦ n + 1 - i`. -/
def rv (n : ℕ) : Equiv.Perm ℤ := Equiv.subLeft ((n : ℤ) + 1)

/-- Conjugation with `i ↦ n + 1 - i`. -/
def fl (n : ℕ) (w : Equiv.Perm ℤ) : Equiv.Perm ℤ := rv n * w * rv n

theorem rv_apply (i : ℤ) : rv n i = n + 1 - i := rfl
theorem fl_apply (i : ℤ) : fl n w i = n + 1 - w (n + 1 - i) := rfl
theorem fl_fl : fl n (fl n w) = w := by ext i; simp [fl_apply]
theorem fl_mul : fl n (w * v) = fl n w * fl n v := by ext i; simp [fl_apply]
theorem fl_one : fl n 1 = 1 := by ext i; simp [fl_apply]

theorem InC.fl (h : InC n w) : InC n (fl n w) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := h.refl' (n + 1 - i)
    rw [show (2 * n + 2 - (n + 1 - i) : ℤ) = n + 1 - -i by ring] at this
    rw [fl_apply, fl_apply, this]; ring
  · have := h.shift (n + 1 - (i + (2 * n + 2)))
    rw [show (n + 1 - (i + (2 * n + 2)) + (2 * n + 2) : ℤ) = n + 1 - i by ring] at this
    rw [fl_apply, fl_apply]; linarith

theorem ncard_fl : {i : ℤ | 0 < i ∧ fl n w i < 0}.ncard =
    {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}.ncard := by
  have := Set.ncard_image_of_injective {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i} (rv n).injective
  rw [← this]; congr 1; ext k; constructor
  · rintro ⟨h0, h1⟩
    rw [fl_apply] at h1
    exact ⟨n + 1 - k, ⟨by omega, by omega⟩, by rw [rv_apply]; ring⟩
  · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
    refine ⟨by rw [rv_apply]; omega, ?_⟩
    rw [fl_apply, rv_apply, show (n + 1 - (n + 1 - i) : ℤ) = i by ring]; omega

theorem InD.mul (h : InD n w) (h' : InD n v) : InD n (w * v) := by
  refine ⟨h.1.mul h'.1, even_mul h.1 h'.1 h.2.1 h'.2.1, ?_⟩
  rw [← ncard_fl, fl_mul]
  exact even_mul h.1.fl h'.1.fl (by rw [ncard_fl]; exact h.2.2) (by rw [ncard_fl]; exact h'.2.2)

theorem InD.fl (h : InD n w) : InD n (fl n w) := by
  refine ⟨h.1.fl, by rw [ncard_fl]; exact h.2.2, ?_⟩
  rw [← ncard_fl, fl_fl]; exact h.2.1

theorem InD.one : InD n 1 := by
  refine ⟨InC.one, (InB.one (n := n)).2, ?_⟩
  rw [← ncard_fl, fl_one]; exact (InB.one (n := n)).2

theorem sum_rv (f : ℤ → ℤ) : ∑ i ∈ Icc (1 : ℤ) n, f (n + 1 - i) = ∑ i ∈ Icc (1 : ℤ) n, f i := by
  refine sum_nbij' (fun i => n + 1 - i) (fun i => n + 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at *; omega
  · intro i hi; rw [mem_Icc] at *; omega
  · intro i _; ring
  · intro i _; ring
  · intro i _; rfl

theorem dis_fl : dis n (fl n w) = dis n w := by
  unfold dis
  rw [← sum_rv]
  refine sum_congr rfl fun i _ => ?_
  rw [fl_apply, show (n + 1 - (n + 1 - i) : ℤ) = i by ring, ← abs_neg]; congr 1; ring

theorem Cl.rv {x y : ℤ} (h : Cl n x y) : Cl n (n + 1 - x) (n + 1 - y) := by
  rcases h with ⟨k, h⟩ | ⟨k, h⟩
  · exact Or.inl ⟨-k, by linarith⟩
  · exact Or.inr ⟨1 - k, by linarith⟩

theorem Cl.rv' {x y : ℤ} (h : Cl n (n + 1 - x) y) : Cl n x (n + 1 - y) := by
  have := h.rv; rwa [show (n + 1 - (n + 1 - x) : ℤ) = x by ring] at this

/-- The second evenness condition with the inequalities in the other direction. -/
theorem ncard_mid (h : InC n w) : {i : ℤ | (n + 1 : ℤ) < i ∧ w i < n + 1}.ncard =
    {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}.ncard := by
  have := Set.ncard_image_of_injective {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}
    (Equiv.subLeft (2 * n + 2 : ℤ)).injective
  rw [← this]; congr 1; ext k; constructor
  · rintro ⟨h0, h1⟩
    refine ⟨2 * n + 2 - k, ⟨by omega, ?_⟩, by simp⟩
    rw [h.refl']; omega
  · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, Equiv.subLeft_apply, h.refl']
    omega

/-! ### The evenness conditions as sums -/

theorem kge {k m : ℤ} (h : (2 * n + 2 : ℤ) * m < (2 * n + 2) * k) : m < k :=
  lt_of_mul_lt_mul_left h (by omega)

theorem kmul {k m : ℤ} (h : m ≤ k) : (2 * n + 2 : ℤ) * m ≤ (2 * n + 2) * k :=
  mul_le_mul_of_nonneg_left h (by omega)

theorem ediv_val {z m : ℤ} (h1 : (2 * n + 2 : ℤ) * m ≤ z) (h2 : z < (2 * n + 2) * (m + 1)) :
    z / (2 * n + 2) = m := by
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv z (2 * n + 2)
  have r0 := Int.emod_nonneg z N0.ne'
  have r1 := Int.emod_lt_of_pos z N0
  have a1 : m < z / (2 * n + 2) + 1 := kge (n := n) (by linarith)
  have a2 : z / (2 * n + 2) < m + 1 := kge (n := n) (by linarith)
  omega

/-- The part of the first evenness condition that belongs to one class. -/
theorem card_class (h : InC n w) {r : ℤ} (hr : r ∈ Icc (1 : ℤ) n) (s : Finset ℤ)
    (hs : ∀ i, i ∈ s ↔ (0 < i ∧ w i < 0) ∧ Cl n r i) : (#s : ℤ) = |w r / (2 * n + 2)| := by
  have hr' := mem_Icc.1 hr
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv (w r) (2 * n + 2)
  have r0 := Int.emod_nonneg (w r) N0.ne'
  have r1 := Int.emod_lt_of_pos (w r) N0
  have r2 : w r % (2 * n + 2) ≠ 0 := by
    intro h0
    refine nd_win hr ?_
    have h3 := h.shiftk 0 (w r / (2 * n + 2))
    rw [h.zero] at h3
    have : r = 0 + (2 * n + 2) * (w r / (2 * n + 2)) := w.injective (by rw [h3]; omega)
    exact ⟨2 * (w r / (2 * n + 2)), by linarith⟩
  set m := w r / (2 * n + 2) with hm
  rcases le_or_gt m 0 with h0 | h0
  · have : s = (Ico (0 : ℤ) (-m)).image fun k => r + (2 * n + 2) * k := by
      ext i
      rw [hs, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩ | ⟨k, hk⟩⟩
        · have ei : i = r + (2 * n + 2) * (-k) := by linarith
          rw [ei, h.shiftk] at h2
          refine ⟨-k, mem_Ico.2 ⟨?_, ?_⟩, ei.symm⟩
          · have := kge (n := n) (m := -1) (k := -k) (by linarith); omega
          · exact kge (n := n) (by linarith)
        · have ei : i = -r + (2 * n + 2) * k := by linarith
          rw [ei, h.shiftk, h.odd] at h2
          have a1 := kge (n := n) (m := 0) (k := k) (by linarith)
          have a2 := kge (n := n) (m := k) (k := m + 1) (by linarith)
          omega
      · rintro ⟨k, hk, rfl⟩
        rw [mem_Ico] at hk
        have a1 := kmul (n := n) hk.1
        have a2 := kmul (n := n) (show k ≤ -m - 1 by omega)
        exact ⟨⟨by linarith, by rw [h.shiftk]; linarith⟩, Or.inl ⟨-k, by ring⟩⟩
    rw [this, card_image_of_injective, Int.card_Ico, abs_of_nonpos h0]
    · omega
    · intro x y hxy
      have : (2 * n + 2 : ℤ) * x = (2 * n + 2) * y := by simpa using hxy
      exact mul_left_cancel₀ N0.ne' this
  · have : s = (Icc (1 : ℤ) m).image fun k => -r + (2 * n + 2) * k := by
      ext i
      rw [hs, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩ | ⟨k, hk⟩⟩
        · have ei : i = r + (2 * n + 2) * (-k) := by linarith
          rw [ei, h.shiftk] at h2
          have a1 := kge (n := n) (m := -1) (k := -k) (by linarith)
          have a2 := kge (n := n) (m := -k) (k := -m) (by linarith)
          omega
        · have ei : i = -r + (2 * n + 2) * k := by linarith
          rw [ei, h.shiftk, h.odd] at h2
          refine ⟨k, mem_Icc.2 ⟨?_, ?_⟩, ei.symm⟩
          · have := kge (n := n) (m := 0) (k := k) (by linarith); omega
          · have := kge (n := n) (m := k) (k := m + 1) (by linarith); omega
      · rintro ⟨k, hk, rfl⟩
        rw [mem_Icc] at hk
        have a1 := kmul (n := n) hk.1
        have a2 := kmul (n := n) hk.2
        exact ⟨⟨by linarith, by rw [h.shiftk, h.odd]; omega⟩, Or.inr ⟨k, by ring⟩⟩
    rw [this, card_image_of_injective, Int.card_Icc, abs_of_pos h0]
    · omega
    · intro x y hxy
      have : (2 * n + 2 : ℤ) * x = (2 * n + 2) * y := by simpa using hxy
      exact mul_left_cancel₀ N0.ne' this

theorem ncard_S (h : InC n w) : ({i : ℤ | 0 < i ∧ w i < 0}.ncard : ℤ) =
    ∑ r ∈ Icc (1 : ℤ) n, |w r / (2 * n + 2)| := by
  classical
  have e : h.fin.toFinset = (Icc (1 : ℤ) n).biUnion fun r => {i ∈ h.fin.toFinset | Cl n r i} := by
    ext i
    simp only [mem_biUnion, mem_filter, Set.Finite.mem_toFinset]
    constructor
    · intro hi
      have : ¬ (2 * n + 2 : ℤ) ∣ 2 * i := h.nonfix (by have := hi.1; have := hi.2; omega)
      obtain ⟨r, hr, hc⟩ := rep_cl this
      exact ⟨r, hr, hi, hc⟩
    · rintro ⟨r, _, hi, _⟩; exact hi
  rw [Set.ncard_eq_toFinset_card _ h.fin, e, card_biUnion]
  · rw [Nat.cast_sum]
    refine sum_congr rfl fun r hr => card_class h hr _ fun i => ?_
    simp
  · intro r hr s hs hrs
    change Disjoint _ _
    rw [disjoint_left]
    intro i h1 h2
    exact hrs (cl_unique hr hs ((mem_filter.1 h1).2.trans (mem_filter.1 h2).2.symm))

theorem ncard_Z (h : InC n w) : ({i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}.ncard : ℤ) =
    ∑ r ∈ Icc (1 : ℤ) n, |(n + 1 - w r) / (2 * n + 2)| := by
  rw [← ncard_fl, ncard_S h.fl, ← sum_rv]
  refine sum_congr rfl fun i _ => ?_
  rw [fl_apply, show (n + 1 - (n + 1 - i) : ℤ) = i by ring]

theorem inD_iff (h : InC n w) : InD n w ↔ Even (∑ r ∈ Icc (1 : ℤ) n, |w r / (2 * n + 2)|) ∧
    Even (∑ r ∈ Icc (1 : ℤ) n, |(n + 1 - w r) / (2 * n + 2)|) := by
  rw [← ncard_S h, ← ncard_Z h, Int.even_natCast, Int.even_natCast]
  exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩

end Bargain
