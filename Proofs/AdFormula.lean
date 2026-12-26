import Proofs.AdMain

/-!
# The formula for the cost of an element of affine type D

This file states the answer to Question 4.4 of Lewis and Tenner (arXiv:2302.04404) in elementary
terms and derives it from `Proofs.AdMain`.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w : Equiv.Perm ℤ}

/-- The number of images of the cut between `j` and `j + 1` that are between `x` and `y`.  The
integer `c` stands for the cut between `c - 1` and `c`; the images of the cut `j + 1` under
`z ↦ -z` and `z ↦ z + (2 n + 2)` are the cuts `c` with `c ≡ j + 1` or `c ≡ -j`. -/
def cr (n j : ℕ) (x y : ℤ) : ℕ :=
  #{c ∈ Ioc (min x y) (max x y) | (2 * n + 2 : ℤ) ∣ c - (j + 1) ∨ (2 * n + 2 : ℤ) ∣ c + j}

/-- The number of crossings of the cut `j` by all paths from `i` to `w i` with `1 ≤ i ≤ n`. -/
def crs (n : ℕ) (w : Equiv.Perm ℤ) (j : ℕ) : ℕ := ∑ i ∈ Icc (1 : ℤ) n, cr n j i (w i)

/-- `w` maps the integers on one side of the cut `j` to integers on the same side: either the
integers in `[-j, j]` or the integers in `[j + 1, 2 n + 1 - j]`. -/
def Keeps (n : ℕ) (w : Equiv.Perm ℤ) (j : ℕ) : Prop :=
  (∀ i : ℤ, |i| ≤ j → |w i| ≤ j) ∨
    ∀ i : ℤ, |i - (n + 1)| ≤ n - j → |w i - (n + 1)| ≤ n - j

open Classical in
/-- The formula for the cost: the sum over all cuts `j` of the maximum of `crs / 2 + b` and the
largest number of crossings by one path, where `b = 1` if `w` keeps a side of the cut and `crs / 2`
is odd, and `b = 0` otherwise. -/
noncomputable def costD (n : ℕ) (w : Equiv.Perm ℤ) : ℕ :=
  ∑ j ∈ range (n + 1), max (crs n w j / 2 + if Keeps n w j ∧ Odd (crs n w j / 2) then 1 else 0)
    ((Icc (1 : ℤ) n).sup fun i => cr n j i (w i))

theorem sg_jump {q z : ℤ} (h : sg n q (z - 1) ≠ sg n q z) : (2 * n + 2 : ℤ) ∣ z - q := by
  have h1 := sg_mono (n := n) q (show z - 1 ≤ z by omega)
  have a := sg_le (n := n) q z
  have b := sg_lt (n := n) q (z - 1)
  have c := kmul (n := n) (show sg n q (z - 1) + 1 ≤ sg n q z by omega)
  exact ⟨sg n q z, by omega⟩

theorem rg_jump_iff {q z : ℤ} : rg n q (z - 1) ≠ rg n q z ↔
    (2 * n + 2 : ℤ) ∣ z - q ∨ (2 * n + 2 : ℤ) ∣ z + q - 1 := by
  constructor
  · intro h
    by_cases h1 : sg n q (z - 1) = sg n q z
    · right
      have h2 : sg n q (1 - z - 1) ≠ sg n q (1 - z) := by
        rw [show 1 - z - 1 = -z by ring, show 1 - z = -(z - 1) by ring]
        unfold rg at h; omega
      have := (dvd_neg).2 (sg_jump h2)
      rwa [show -(1 - z - q) = z + q - 1 by ring] at this
    · exact Or.inl (sg_jump h1)
  · have key : (∀ u, rg n q u = rg n z u) → rg n q (z - 1) ≠ rg n q z := fun e => by
      have := rg_self (n := n) z
      rw [e, e]; omega
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact key fun u => by rw [show z = q + (2 * n + 2) * k by linarith, rg_per]
    · exact key fun u => by rw [show z = 1 - q + (2 * n + 2) * k by linarith, rg_per, rg_refl]

theorem rg_card (q : ℤ) {a b : ℤ} (h : a ≤ b) : rg n q b - rg n q a =
    (#{c ∈ Ioc a b | (2 * n + 2 : ℤ) ∣ c - q ∨ (2 * n + 2 : ℤ) ∣ c + q - 1} : ℤ) := by
  obtain ⟨k, rfl⟩ := Int.le.dest h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring]
    generalize hb' : a + (k : ℤ) = b at ih ⊢
    have hb : a ≤ b := by omega
    have e : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
      ext i; simp only [mem_insert, mem_Ioc]; omega
    have j := rg_jump_iff (n := n) (q := q) (z := b + 1)
    have s := rg_step (n := n) q (b + 1)
    rw [add_sub_cancel_right] at j s
    rw [e, filter_insert]
    split_ifs with hc
    · rw [card_insert_of_notMem (by simp)]
      have := j.2 hc
      push_cast; omega
    · have : rg n q b = rg n q (b + 1) := not_not.1 fun h => hc (j.1 h)
      omega

theorem dc_eq (j : ℕ) (i : ℤ) : dc n w (j + 1) i = cr n j i (w i) := by
  unfold dc cr
  simp only [show ∀ c : ℤ, c + j = c + (j + 1) - 1 by intro c; ring]
  rcases le_total i (w i) with h | h
  · rw [min_eq_left h, max_eq_right h, ← rg_card _ h]
    have := rg_mono (n := n) (j + 1) h; omega
  · rw [min_eq_right h, max_eq_left h, ← rg_card _ h]
    have := rg_mono (n := n) (j + 1) h; omega

theorem fc_eq (j : ℕ) : fc n w (j + 1) = crs n w j := by
  unfold fc crs; rw [Nat.cast_sum]; exact sum_congr rfl fun i _ => dc_eq j i

theorem rg_zero {j : ℕ} (hj : j ≤ n) {i : ℤ} : rg n (j + 1) i = 0 ↔ |i| ≤ j := by
  have a := rg_self (n := n) (j + 1)
  rw [add_sub_cancel_right] at a
  have c : rg n (j + 1) j = 0 := by
    have h1 : sg n (j + 1) j = -1 := ediv_val (by linarith) (by linarith)
    have h2 : sg n (j + 1) (-j) = -1 := ediv_val (by linarith) (by linarith)
    unfold rg; rw [h1, h2]; ring
  rw [abs_le]
  constructor
  · intro h
    constructor
    · by_contra hc
      have := rg_mono (n := n) (j + 1) (show i ≤ -(j + 1) by omega)
      rw [rg_neg] at this; omega
    · by_contra hc
      have := rg_mono (n := n) (j + 1) (show (j + 1 : ℤ) ≤ i by omega); omega
  · rintro ⟨h1, h2⟩
    have h3 := rg_mono (n := n) (j + 1) h1
    have h4 := rg_mono (n := n) (j + 1) h2
    rw [rg_neg] at h3; omega

theorem rg_oneD {j : ℕ} (hj : j ≤ n) {i : ℤ} : rg n (j + 1) i = 1 ↔ |i - (n + 1)| ≤ n - j := by
  have s := rg_self (n := n) (j + 1)
  have a : rg n (j + 1) j = 0 := (rg_zero hj).2 (by simp)
  rw [add_sub_cancel_right] at s
  have b := rg_shift (n := n) (j + 1) (-(j + 1)) 1
  have c := rg_shift (n := n) (j + 1) (-j) 1
  rw [rg_neg] at b c
  rw [abs_le]
  constructor
  · intro h
    constructor
    · by_contra hc
      have := rg_mono (n := n) (j + 1) (show i ≤ j by omega); omega
    · by_contra hc
      have := rg_mono (n := n) (j + 1) (show (-j + (2 * n + 2) * 1 : ℤ) ≤ i by omega); omega
  · rintro ⟨h1, h2⟩
    have h3 := rg_mono (n := n) (j + 1) (show (j + 1 : ℤ) ≤ i by omega)
    have h4 := rg_mono (n := n) (j + 1) (show i ≤ -(j + 1) + (2 * n + 2) * 1 by omega)
    omega

theorem keeps_iff (h : InC n w) {j : ℕ} (hj : j ≤ n) : Keeps n w j ↔ ∃ p, Pre n w (j + 1) p := by
  have key : ∀ m, (∀ i, rg n (j + 1) i = m → rg n (j + 1) (w i) = m) ↔ Pre n w (j + 1) m := by
    intro m
    constructor
    · intro H i hi
      obtain ⟨⟨s, _, s2, s3⟩, _⟩ := lift (q := j + 1) h i m (by omega)
      have := H s s2; omega
    · intro H i hi
      have := H i (by rw [hi, sub_self]; exact dvd_zero _)
      unfold dc at this; omega
  have k0 := key 0
  have k1 := key 1
  simp only [rg_zero hj, rg_oneD hj] at k0 k1
  unfold Keeps
  rw [k0, k1]
  constructor
  · rintro (H | H)
    · exact ⟨_, H⟩
    · exact ⟨_, H⟩
  · rintro ⟨p, H⟩
    rcases Int.even_or_odd' p with ⟨c, rfl | rfl⟩
    · exact Or.inl fun i hi => H i (by omega)
    · exact Or.inr fun i hi => H i (by omega)

open Classical in
theorem sumc_eq (h : InC n w) : sumc n w = costD n w := by
  have e : Icc (1 : ℤ) (n + 1) = (range (n + 1)).image fun j : ℕ => (j + 1 : ℤ) := by
    ext i
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hi; exact ⟨(i - 1).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  unfold sumc costD
  rw [e, sum_image (by intro a _ b _ hab; simpa using hab), Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have f := fc_even (q := j + 1) h
  rw [fc_eq] at f
  have b : bc n w (j + 1) = ((if Keeps n w j ∧ Odd (crs n w j / 2) then 1 else 0 : ℕ) : ℤ) := by
    unfold bc
    rw [← keeps_iff h (by rw [mem_range] at hj; omega), fc_eq]
    have : (¬ (4 : ℤ) ∣ crs n w j) ↔ Odd (crs n w j / 2) := by rw [Nat.odd_iff]; omega
    simp only [this]
    split_ifs <;> rfl
  unfold phic
  rw [fc_eq, b]
  simp only [dc_eq, Int.toNat_natCast]
  push_cast; rfl

/-- **An answer to Question 4.4 of Lewis and Tenner.** The minimal cost of a factorization of an
element `w` of affine type D into transpositions is `costD n w`. -/
theorem affine_D_formula (hn : 2 ≤ n) (hw : InD n w) :
    IsLeast {c : ℚ | ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTrD n t) ∧ l.prod = w ∧ cost n l = c}
      (costD n w) := by
  have e := sumc_eq hw.1
  constructor
  · obtain ⟨c, ⟨l, a1, a2, a3⟩, h2⟩ := sumc_up hn (costD n w) w hw e
    have h3 := (sumc_list l a1).2
    rw [a2, a3] at h3
    have : c = costD n w := by omega
    exact ⟨l, a1, a2, by rw [cost_eq, a3, this]; push_cast; ring⟩
  · rintro _ ⟨l, a1, a2, rfl⟩
    have h3 := (sumc_list l a1).2
    rw [a2, e] at h3
    rw [cost_eq]
    have : (2 * (costD n w : ℤ) : ℚ) ≤ ((l.map (dis n)).sum : ℤ) := by exact_mod_cast h3
    push_cast at this ⊢
    linarith

end Bargain
