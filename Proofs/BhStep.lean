import Proofs.BhLow

/-!
# Tools for the upper bound

Existence of the transpositions that we use, the change of the displacement for a pair that is moved
in the right direction, and the number of negative values.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- An involutive transposition of type B that exchanges `x` and `y`. -/
structure TB (n : ℕ) (t : Equiv.Perm ℤ) (x y : ℤ) : Prop extends Tr n t x y where
  b : InB n t
  s : t * t = 1

theorem TB.isTransp {x y : ℤ} (h : TB n t x y) : IsTransp n t :=
  ⟨h.b, x, y, h.ne, h.tx, h.ty, h.fix⟩

theorem nd_win {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n) : ¬ (2 * n + 2 : ℤ) ∣ 2 * a := by
  rw [mem_Icc] at ha
  exact not_dvd_two (by omega) (by rw [abs_of_pos] <;> omega)

theorem nd_neg {a : ℤ} (ha : ¬ (2 * n + 2 : ℤ) ∣ 2 * a) : ¬ (2 * n + 2 : ℤ) ∣ 2 * (-a) := by
  rwa [show 2 * -a = -(2 * a) by ring, dvd_neg]

theorem nd_add {a : ℤ} (ha : ¬ (2 * n + 2 : ℤ) ∣ 2 * a) (k : ℤ) :
    ¬ (2 * n + 2 : ℤ) ∣ 2 * (a + (2 * n + 2) * k) := by
  rwa [show 2 * (a + (2 * n + 2) * k) = 2 * a + (2 * n + 2) * (2 * k) by ring,
    Int.dvd_add_left (dvd_mul_right _ _)]

theorem even_empty (h : ∀ i, 0 < i → 0 ≤ t i) : Even {i : ℤ | 0 < i ∧ t i < 0}.ncard := by
  have : {i : ℤ | 0 < i ∧ t i < 0} = ∅ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact h i
  rw [this]; simp

theorem even_pair {a b : ℤ} (hab : a ≠ b) (h : ∀ i, (0 < i ∧ t i < 0) ↔ i = a ∨ i = b) :
    Even {i : ℤ | 0 < i ∧ t i < 0}.ncard := by
  have : {i : ℤ | 0 < i ∧ t i < 0} = {a, b} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; exact h i
  rw [this, Set.ncard_pair hab]; decide

/-- Values of a transposition on the class of `x`. -/
theorem Tr.val {x y i : ℤ} (h : Tr n t x y) (hc : Cl n i x) :
    ∃ m : ℤ, (i = x + (2 * n + 2) * m ∧ t i = y + (2 * n + 2) * m) ∨
      (i = -x + (2 * n + 2) * m ∧ t i = -y + (2 * n + 2) * m) := by
  rcases hc with ⟨m, hm⟩ | ⟨m, hm⟩
  · have e : i = x + (2 * n + 2) * m := by linarith
    exact ⟨m, Or.inl ⟨e, by rw [e, h.c.shiftk, h.tx]⟩⟩
  · have e : i = -x + (2 * n + 2) * m := by linarith
    exact ⟨m, Or.inr ⟨e, by rw [e, h.c.shiftk, h.c.odd, h.tx]⟩⟩

theorem ex1 {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n) (hab : a ≠ b) :
    ∃ t, TB n t a b := by
  have ha' := mem_Icc.1 ha
  have hb' := mem_Icc.1 hb
  obtain ⟨t, h, hs⟩ := exists_tr (n := n) (x := a) (y := b)
    (fun h => hab (cl_unique ha hb (Or.inl h))) (nd_win ha) (nd_win hb)
  refine ⟨t, h, ⟨h.c, even_empty fun i hi => ?_⟩, hs⟩
  by_cases c1 : Cl n i a
  · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.val c1 <;> rcases tri n m with rfl | c | c <;> omega
  by_cases c2 : Cl n i b
  · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.symm.val c2 <;> rcases tri n m with rfl | c | c <;> omega
  rw [h.fix i c1 c2]; omega

theorem ex2 {a b : ℤ} (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n) (hab : a ≠ b) :
    ∃ t, TB n t a (-b) := by
  have ha' := mem_Icc.1 ha
  have hb' := mem_Icc.1 hb
  obtain ⟨t, h, hs⟩ := exists_tr (n := n) (x := a) (y := -b)
    (fun h => hab (cl_unique ha hb (Or.inr (by simpa using h)))) (nd_win ha) (nd_neg (nd_win hb))
  refine ⟨t, h, ⟨h.c, even_pair hab fun i => ⟨?_, ?_⟩⟩, hs⟩
  · rintro ⟨h0, h1⟩
    by_cases c1 : Cl n i a
    · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.val c1 <;> rcases tri n m with rfl | c | c <;> omega
    by_cases c2 : Cl n i (-b)
    · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.symm.val c2 <;>
        rcases tri n m with rfl | c | c <;> omega
    rw [h.fix i c1 c2] at h1; omega
  · rintro (rfl | rfl)
    · rw [h.tx]; omega
    · have := h.neg.ty; rw [neg_neg] at this; rw [this]; omega

theorem ex3 {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n) : ∃ t, TB n t a (2 * n + 2 - a) := by
  have ha' := mem_Icc.1 ha
  have h1 := nd_win ha
  obtain ⟨t, h, hs⟩ := exists_tr (n := n) (x := a) (y := 2 * n + 2 - a)
    (fun h => h1 (by
      have := dvd_add h (dvd_refl (2 * n + 2 : ℤ))
      rwa [show a - (2 * n + 2 - a) + (2 * n + 2) = 2 * a by ring] at this)) h1
    (by have := nd_add (nd_neg h1) 1; rwa [show -a + (2 * n + 2 : ℤ) * 1 = 2 * n + 2 - a by ring] at this)
  refine ⟨t, h, ⟨h.c, even_empty fun i hi => ?_⟩, hs⟩
  have cc : Cl n (2 * n + 2 - a) a := Or.inr ⟨1, by ring⟩
  by_cases c1 : Cl n i a
  · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.val c1 <;> rcases tri n m with rfl | c | c <;> omega
  rw [h.fix i c1 fun c => c1 (c.trans cc)]; omega

theorem ex4 {a : ℤ} (ha : a ∈ Icc (1 : ℤ) n) : ∃ t, TB n t a (-(2 * n + 2) - a) := by
  have ha' := mem_Icc.1 ha
  have h1 := nd_win ha
  obtain ⟨t, h, hs⟩ := exists_tr (n := n) (x := a) (y := -(2 * n + 2) - a)
    (fun h => h1 (by
      have := dvd_sub h (dvd_refl (2 * n + 2 : ℤ))
      rwa [show a - (-(2 * n + 2) - a) - (2 * n + 2 : ℤ) = 2 * a by ring] at this)) h1
    (by
      have := nd_add (nd_neg h1) (-1)
      rwa [show -a + (2 * n + 2 : ℤ) * -1 = -(2 * n + 2) - a by ring] at this)
  refine ⟨t, h, ⟨h.c, even_pair (a := a) (b := a + (2 * n + 2)) (by omega) fun i => ⟨?_, ?_⟩⟩, hs⟩
  · rintro ⟨h0, h2⟩
    have cc : Cl n (-(2 * n + 2) - a) a := Or.inr ⟨-1, by ring⟩
    by_cases c1 : Cl n i a
    · obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h.val c1
      · rcases tri n m with rfl | c | c
        · omega
        · omega
        · rcases tri n (m - 1) with d | d | d
          · right; rw [e1, show m = 1 by omega]; ring
          · have : (2 * n + 2 : ℤ) * (m - 1) = (2 * n + 2) * m - (2 * n + 2) := by ring
            omega
          · have : (2 * n + 2 : ℤ) * (m - 1) = (2 * n + 2) * m - (2 * n + 2) := by ring
            omega
      · rcases tri n m with rfl | c | c <;> omega
    rw [h.fix i c1 fun c => c1 (c.trans cc)] at h2; omega
  · rintro (rfl | rfl)
    · rw [h.tx]; omega
    · rw [h.c.shift, h.tx]; omega

/-- A pair that is moved in the right direction. -/
theorem full {x y : ℤ} (hw : InC n w) (h : Tr n t x y) (xy : x < y) (h1 : y ≤ w x)
    (h2 : w y ≤ x) : dis n (w * t) + dis n t ≤ dis n w := by
  have a1 : |w y - x| = x - w y := by rw [abs_of_nonpos] <;> omega
  have a2 : |w x - x| = w x - x := abs_of_nonneg (by omega)
  have a3 : |w x - y| = w x - y := abs_of_nonneg (by omega)
  have a4 : |w y - y| = y - w y := by rw [abs_of_nonpos] <;> omega
  have a5 : |y - x| = y - x := abs_of_pos (by omega)
  by_cases hc : Cl n x y
  · have := abs_class hw hc
    rw [dis_same hw h hc, h.dis_same hc]; omega
  · rw [dis_diff hw h hc, h.dis_diff hc]; omega

theorem phi_step (h1 : dis n (w * t) + dis n t ≤ dis n w)
    (h2 : ∀ j, Bad n (w * t) j → Bad n w j) : phi n (w * t) + dis n t ≤ phi n w := by
  have : #(badS n (w * t)) ≤ #(badS n w) :=
    card_le_card fun j hj => mem_badS.2 (h2 j (mem_badS.1 hj))
  unfold phi; omega

theorem phi_step' {k : ℤ} (h1 : dis n (w * t) + dis n t ≤ dis n w + 2)
    (h2 : ∀ j, Bad n (w * t) j → Bad n w j) (hk : Bad n w k) (hk' : ¬ Bad n (w * t) k) :
    phi n (w * t) + dis n t ≤ phi n w := by
  have : #(badS n (w * t)) < #(badS n w) := by
    refine card_lt_card ⟨fun j hj => mem_badS.2 (h2 j (mem_badS.1 hj)), fun h => ?_⟩
    exact hk' (mem_badS.1 (h (mem_badS.2 hk)))
  unfold phi; omega

/-! ### Number of negative values -/

theorem nc_zero {j : ℤ} (h : ∀ i ∈ Icc (1 : ℤ) j, 0 ≤ w i) : nc w j = 0 :=
  sum_eq_zero fun i hi => by rw [if_neg (not_lt.2 (h i hi))]

theorem nc_one {j a : ℤ} (ha : a ∈ Icc (1 : ℤ) j) (h0 : w a < 0)
    (h : ∀ i ∈ Icc (1 : ℤ) j, i ≠ a → 0 ≤ w i) : nc w j = 1 := by
  unfold nc
  rw [sum_one (G := fun _ => 0) ha]
  · simp [h0]
  · intro i hi h1; rw [if_neg (not_lt.2 (h i hi h1))]

theorem nc_two {j a b : ℤ} (ha : a ∈ Icc (1 : ℤ) j) (hb : b ∈ Icc (1 : ℤ) j) (hab : a ≠ b)
    (h0 : w a < 0) (h1 : w b < 0) (h : ∀ i ∈ Icc (1 : ℤ) j, i ≠ a → i ≠ b → 0 ≤ w i) :
    nc w j = 2 := by
  unfold nc
  rw [sum_two (G := fun _ => 0) ha hb hab]
  · simp [h0, h1]
  · intro i hi h1 h2; rw [if_neg (not_lt.2 (h i hi h1 h2))]

theorem nc_ext {j k : ℤ} (hjk : j ≤ k) (h : ∀ i, j < i → i ≤ k → 0 ≤ w i) : nc w k = nc w j := by
  refine (sum_subset (Icc_subset_Icc_right hjk) fun i hi hn => ?_).symm
  have h1 := mem_Icc.1 hi
  rw [if_neg (not_lt.2 (h i (by by_contra hc; exact hn (mem_Icc.2 ⟨h1.1, by omega⟩)) h1.2))]

theorem nc_ext1 {j k a : ℤ} (ha : j < a) (hak : a ≤ k) (hj : 1 ≤ j)
    (hs : ∀ i ∈ Icc (1 : ℤ) j, v i = w i)
    (h0 : v a < 0) (h : ∀ i, j < i → i ≤ k → i ≠ a → 0 ≤ v i) : nc v k = nc w j + 1 := by
  have e : ∑ i ∈ Icc (1 : ℤ) k, (if i ≤ j ∧ w i < 0 then 1 else 0 : ℤ) = nc w j := by
    refine (sum_subset (Icc_subset_Icc_right (by omega : j ≤ k)) fun i hi hn => ?_).symm.trans ?_
    · have h1 := mem_Icc.1 hi
      rw [if_neg]; rintro ⟨h2, _⟩; exact hn (mem_Icc.2 ⟨h1.1, h2⟩)
    · exact sum_congr rfl fun i hi => by simp [(mem_Icc.1 hi).2]
  unfold nc at e ⊢
  rw [sum_one (G := fun i => if i ≤ j ∧ w i < 0 then 1 else 0) (mem_Icc.2 ⟨by omega, hak⟩), e]
  · have : ¬ a ≤ j := by omega
    simp [h0, this]
  · intro i hi h1
    have hi := mem_Icc.1 hi
    by_cases c : i ≤ j
    · rw [hs i (mem_Icc.2 ⟨hi.1, c⟩)]; simp [c]
    · rw [if_neg (not_lt.2 (h i (by omega) hi.2 h1))]; simp [c]

end Bargain
