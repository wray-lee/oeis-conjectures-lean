import Proofs.RhMain

/-!
# Heights in the finite type C

J. B. Lewis and B. E. Tenner, "Disarray, reduced words, and 321-avoidance in George groups",
arXiv:2404.06379, first part of Question 4.8.  The signed permutations of `{-n, ..., n}` are identified
with the elements of the affine group that map `[-n, n]` to itself.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w t : Equiv.Perm ℤ}

/-- Signed permutations of `{-n, ..., n}`. -/
def Fin' (n : ℕ) (w : Equiv.Perm ℤ) : Prop := InC n w ∧ ∀ i : ℤ, |i| ≤ n → |w i| ≤ n

/-- The reflections of the group of signed permutations. -/
def IsRfB (n : ℕ) (t : Equiv.Perm ℤ) : Prop := IsRf .long .long n t ∧ Fin' n t

/-- The height of the root of the reflection `t` in the root system of type C, where the simple root
`0` is long. -/
noncomputable def htC (n : ℕ) (t : Equiv.Perm ℤ) : ℚ :=
  ∑ j ∈ range n, (if j = 0 then 1 / 2 else 1) * (coef .long .long n t j : ℚ)

/-- The number of `i` with `j < i ≤ n` and `w i < 0`. -/
def neg (n : ℕ) (w : Equiv.Perm ℤ) (j : ℕ) : ℕ := #{i ∈ Icc (j + 1 : ℤ) n | w i < 0}

open Classical in
/-- The number of `1 ≤ j < n` such that `w` maps `[-j, j]` to itself and `neg n w j` is odd. -/
noncomputable def oddc (n : ℕ) (w : Equiv.Perm ℤ) : ℕ :=
  #{j ∈ Ico 1 n | (∀ i : ℤ, |i| ≤ (j : ℕ) → |w i| ≤ (j : ℕ)) ∧ Odd (neg n w j)}

theorem rgf {j : ℕ} (hj : j ≤ n) {z : ℤ} (hz : |z| ≤ n) : (rg n (j + 1) z = 0 ∧ |z| ≤ j) ∨
    (rg n (j + 1) z = 1 ∧ j < z) ∨ (rg n (j + 1) z = -1 ∧ z < -j) := by
  rw [abs_le] at hz
  by_cases h0 : |z| ≤ j
  · exact Or.inl ⟨(rg_zero hj).2 h0, h0⟩
  rw [abs_le] at h0
  by_cases h1 : (j : ℤ) < z
  · exact Or.inr (Or.inl ⟨(rg_oneD hj).2 (abs_le.2 ⟨by omega, by omega⟩), h1⟩)
  · refine Or.inr (Or.inr ⟨?_, by omega⟩)
    have := (rg_oneD (i := -z) hj).2 (abs_le.2 ⟨by omega, by omega⟩)
    rw [rg_neg] at this; omega

theorem crs_keep (h : Fin' n w) {j : ℕ} (hj : j ≤ n) (hk : ∀ i : ℤ, |i| ≤ j → |w i| ≤ j) :
    crs n w j = 2 * neg n w j := by
  have hp : Pre n w (j + 1) 0 := (pre_iff h.1 _ _).1 (by simpa only [rg_zero hj] using hk)
  have e : ∀ i ∈ Icc (1 : ℤ) n, cr n j i (w i) = if j + 1 ≤ i ∧ w i < 0 then 2 else 0 := by
    intro i hi
    rw [mem_Icc] at hi
    have hi' : |i| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    have a1 := rgf hj hi'
    have a2 := rgf hj (h.2 i hi')
    have a3 := hp.par h.1 i
    have a4 := hp i
    have a5 := dc_eq (n := n) (w := w) j i
    unfold dc at a4 a5
    rw [abs_le] at a1 a2
    split_ifs <;> omega
  unfold crs neg
  rw [sum_congr rfl e, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext i
  simp only [mem_filter, mem_Icc]
  omega

open Classical in
theorem htf_fin (h : Fin' n w) {j : ℕ} (hj : j ≤ n) : htf .long .long n w j = crs n w j / 2 +
    if (∀ i : ℤ, |i| ≤ j → |w i| ≤ j) ∧ Odd (neg n w j) then 1 else 0 := by
  have hC := h.1
  have f := fc_even (q := j + 1) hC
  rw [fc_eq] at f
  have k0 := pre_iff hC (j + 1) 0
  have k1 := pre_iff hC (j + 1) 1
  simp only [rg_zero hj, rg_oneD hj] at k0 k1
  have c2 : ∀ i ∈ Icc (1 : ℤ) n, cr n j i (w i) ≤ 2 := by
    intro i hi
    rw [mem_Icc] at hi
    have hi' : |i| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    have a1 := rgf hj hi'
    have a2 := rgf hj (h.2 i hi')
    have a5 := dc_eq (n := n) (w := w) j i
    unfold dc at a5
    omega
  -- a class with two crossings
  have c3 : crs n w j = 2 → ∀ i ∈ Icc (1 : ℤ) n, cr n j i (w i) = 2 →
      ∀ i : ℤ, |i| ≤ j → |w i| ≤ j := by
    intro e i hi e2
    rw [k0]
    have hi1 := mem_Icc.1 hi
    have hi' : |i| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    have a1 := rgf hj hi'
    have a2 := rgf hj (h.2 i hi')
    have a5 := dc_eq (n := n) (w := w) j i
    have a6 := a5
    unfold dc at a5
    intro z hz
    by_cases c : Cl n z i
    · have := par_cf (q := j + 1) c; omega
    by_cases hz2 : (2 * n + 2 : ℤ) ∣ 2 * z
    · exact dc_central hC hz2
    have b1 := cf_le2 (dc_cf (q := j + 1) hC) dc_nonneg (nd_win hi) hz2 fun c' => c c'.symm
    have b2 : fc n w (j + 1) = ∑ i ∈ Icc (1 : ℤ) n, dc n w (j + 1) i := rfl
    have b3 := dc_nonneg (n := n) (w := w) (q := j + 1) z
    rw [fc_eq] at b2
    omega
  have c4 : (∀ i : ℤ, |i - (n + 1)| ≤ n - j → |w i - (n + 1)| ≤ n - j) → crs n w j = 0 := by
    rw [k1]
    intro hp
    refine sum_eq_zero fun i hi => ?_
    rw [mem_Icc] at hi
    have hi' : |i| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    have a1 := rgf hj hi'
    have a2 := rgf hj (h.2 i hi')
    have a3 := hp.par hC i
    have a4 := hp i
    have a5 := dc_eq (n := n) (w := w) j i
    unfold dc at a4 a5
    omega
  have c5 : KeepsE .long .long n w j ∧ Odd (crs n w j / 2) ↔
      (∀ i : ℤ, |i| ≤ j → |w i| ≤ j) ∧ Odd (neg n w j) := by
    unfold KeepsE
    constructor
    · rintro ⟨⟨_, a⟩ | ⟨_, a⟩, b⟩
      · rw [crs_keep h hj a, Nat.mul_div_cancel_left _ two_pos] at b; exact ⟨a, b⟩
      · rw [c4 a] at b; simp at b
    · rintro ⟨a, b⟩
      exact ⟨Or.inl ⟨by simp, a⟩, by rwa [crs_keep h hj a, Nat.mul_div_cancel_left _ two_pos]⟩
  unfold htf
  simp only [c5]
  refine max_eq_left ?_
  rw [if_pos (by simp), Finset.sup_le_iff]
  intro i hi
  have d1 := c2 i hi
  have d2 : cr n j i (w i) ≤ crs n w j :=
    single_le_sum (f := fun i => cr n j i (w i)) (fun _ _ => Nat.zero_le _) hi
  by_cases d3 : crs n w j = 2 ∧ cr n j i (w i) = 2
  · have a := c3 d3.1 i hi d3.2
    have b := crs_keep h hj a
    rw [if_pos ⟨a, by rw [show neg n w j = 1 by omega]; exact odd_one⟩]; omega
  · omega

theorem crs_n (h : Fin' n w) : crs n w n = 0 := by
  rw [crs_keep h le_rfl h.2]
  unfold neg
  rw [Icc_eq_empty (by omega)]; rfl

theorem dis_crs (h : Fin' n w) : dis n w = ∑ j ∈ range n, (crs n w j : ℤ) := by
  have e : Icc (1 : ℤ) (n + 1) = (range (n + 1)).image fun j : ℕ => (j + 1 : ℤ) := by
    ext i
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hi; exact ⟨(i - 1).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have e1 : dis n w = ∑ q ∈ Icc (1 : ℤ) (n + 1), fc n w q := by
    unfold dis fc
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_dist i (w i)).symm
  rw [e1, e, sum_image (by intro a _ b _ hab; simpa using hab), sum_range_succ, fc_eq, crs_n h]
  simp only [fc_eq, Nat.cast_zero, add_zero]

theorem htC_sum (l : List (Equiv.Perm ℤ)) : (l.map (htC n)).sum =
    ∑ j ∈ range n, (if j = 0 then 1 / 2 else 1) *
      ((l.map fun t => coef .long .long n t j).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, ih, htC, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by push_cast; ring

theorem fin_value (hn : 2 ≤ n) (h : Fin' n w) :
    ∑ j ∈ range n, (if j = 0 then 1 / 2 else 1) * (htf .long .long n w j : ℚ) =
      (dis n w : ℚ) / 2 - (neg n w 0 / 2 : ℕ) + oddc n w := by
  classical
  have h2 : ∀ j, (2 : ℕ) ∣ crs n w j := fun j => by
    have := fc_even (q := j + 1) h.1
    rw [fc_eq] at this; exact_mod_cast this
  have h0 : ∀ i : ℤ, |i| ≤ (0 : ℕ) → |w i| ≤ (0 : ℕ) := by
    intro i hi
    have : i = 0 := by simpa using hi
    have h3 := h.1.odd 0
    rw [neg_zero] at h3
    rw [this, show w 0 = 0 by omega]; simp
  have c0 := crs_keep h (Nat.zero_le n) h0
  have t0 := htf_fin h (Nat.zero_le n)
  have k : ((∀ i : ℤ, |i| ≤ (0 : ℕ) → |w i| ≤ (0 : ℕ)) ∧ Odd (neg n w 0)) ↔ Odd (neg n w 0) :=
    and_iff_right h0
  simp only [c0, Nat.mul_div_cancel_left _ two_pos, k] at t0
  have e : ∀ j ∈ Ico 1 n, (if j = 0 then 1 / 2 else 1) * (htf .long .long n w j : ℚ) =
      (crs n w j : ℚ) * (1 / 2) +
        if (∀ i : ℤ, |i| ≤ (j : ℕ) → |w i| ≤ (j : ℕ)) ∧ Odd (neg n w j) then 1 else 0 := by
    intro j hj
    rw [mem_Ico] at hj
    rw [if_neg (by omega), htf_fin h (by omega)]
    obtain ⟨m, hm⟩ := h2 j
    rw [hm, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  have s : ∀ f : ℕ → ℚ, ∑ j ∈ range n, f j = f 0 + ∑ j ∈ Ico 1 n, f j := fun f => by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have d : (dis n w : ℚ) = ∑ j ∈ range n, (crs n w j : ℚ) := by rw [dis_crs h]; push_cast; rfl
  rw [d, s, s, sum_congr rfl e, sum_add_distrib, ← sum_mul, sum_boole, t0, c0]
  unfold oddc
  have p : (neg n w 0 : ℚ) = 2 * ((neg n w 0 / 2 : ℕ) : ℚ) +
      if Odd (neg n w 0) then 1 else 0 := by
    have := Nat.div_add_mod (neg n w 0) 2
    split_ifs with o
    · rw [Nat.odd_iff] at o; rw [o] at this; exact_mod_cast this.symm
    · rw [Nat.not_odd_iff_even, Nat.even_iff] at o; rw [o] at this; exact_mod_cast this.symm
  rw [if_pos rfl]
  push_cast
  linarith

/-- **An answer to the first part of Question 4.8 of Lewis and Tenner.**  The height of a signed
permutation `w` with respect to the root system of type C is `dis w / 2 - ⌊neg w / 2⌋ + oddc w`. -/
theorem finite_C (hn : 2 ≤ n) (h : Fin' n w) :
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsRfB n t) ∧ l.prod = w ∧
      (l.map (htC n)).sum = c}
      ((dis n w : ℚ) / 2 - (neg n w 0 / 2 : ℕ) + oddc n w) := by
  have hG : InG .long .long n w := ⟨h.1, by simp, by simp⟩
  rw [← fin_value hn h]
  constructor
  · obtain ⟨l, h1, h2, h3⟩ := finite_height hn (by simp) hG h.2
    refine ⟨l, fun t ht => ⟨(h1 t ht).1, (h1 t ht).1.1.1, (h1 t ht).2⟩, h2, ?_⟩
    rw [htC_sum]
    exact sum_congr rfl fun j hj => by rw [h3 j (mem_range.1 hj).le]
  · rintro _ ⟨l, h1, h2, rfl⟩
    rw [htC_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
    exact_mod_cast (height_formula hn (by simp) hG).2 l (fun t ht => (h1 t ht).1) h2 j
      (mem_range.1 hj).le

end Bargain
