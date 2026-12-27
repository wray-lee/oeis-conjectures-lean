import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Double negation degrees of bounded BCK-algebras (Conjecture 4.8 of arXiv:2209.13704)

For `2 ≤ k ≤ n` there is a bounded BCK-algebra of order `n` with exactly `k` elements `x` such that
`¬¬x = x`. Hence every rational number in `(0, 1]` is the double negation degree of a finite
bounded BCK-algebra.
-/

namespace BckDouble

/-- A bounded BCK-algebra; `star x y = zero` means `x ≤ y`, and `one` is the largest element. -/
structure BoundedBCK (A : Type*) where
  star : A → A → A
  zero : A
  one : A
  star_star_star : ∀ x y z, star (star (star x y) (star x z)) (star z y) = zero
  star_star_self : ∀ x y, star (star x (star x y)) y = zero
  star_self : ∀ x, star x x = zero
  zero_star : ∀ x, star zero x = zero
  antisymm : ∀ x y, star x y = zero → star y x = zero → x = y
  star_one : ∀ x, star x one = zero

namespace BoundedBCK

variable {A : Type*} (B : BoundedBCK A)

/-- Negation `¬x = 1 * x`. -/
def neg (x : A) : A := B.star B.one x

/-- The number of elements with `¬¬x = x`. -/
def numDN [Fintype A] [DecidableEq A] : ℕ :=
  (Finset.univ.filter fun x => B.neg (B.neg x) = x).card

/-- The double negation degree. -/
def degree [Fintype A] [DecidableEq A] : ℚ := B.numDN / Fintype.card A

end BoundedBCK

/-- The operation on `ℕ`: a flat part `{0, …, r}` below the chain `r + 1 < r + 2 < ⋯`. -/
def s (r x y : ℕ) : ℕ :=
  if x ≤ r then (if y ≤ r then (if x = y then 0 else x) else 0)
  else if y ≤ r then x else if y < x then r + (x - y) else 0

theorem s_le (r x y : ℕ) : s r x y ≤ x := by
  unfold s; split_ifs <;> omega

theorem s_ff {r x y : ℕ} (hx : x ≤ r) (hy : y ≤ r) (h : x ≠ y) : s r x y = x := by
  simp [s, hx, hy, h]
theorem s_self (r x : ℕ) : s r x x = 0 := by
  unfold s; split_ifs <;> omega
theorem s_fc {r x y : ℕ} (hx : x ≤ r) (hy : r < y) : s r x y = 0 := by
  unfold s; split_ifs <;> omega
theorem s_cf {r x y : ℕ} (hx : r < x) (hy : y ≤ r) : s r x y = x := by
  unfold s; split_ifs <;> omega
theorem s_cc {r x y : ℕ} (hy : r < y) (h : y < x) : s r x y = r + (x - y) := by
  unfold s; split_ifs <;> omega
theorem s_zero {r x y : ℕ} (hy : r < y) (h : x ≤ y) : s r x y = 0 := by
  unfold s; split_ifs <;> omega
theorem s_z (r x : ℕ) : s r 0 x = 0 := by
  unfold s; split_ifs <;> omega
theorem s_x0 (r x : ℕ) : s r x 0 = x := by
  unfold s; split_ifs <;> omega

theorem s_bck2 (r x y : ℕ) : s r (s r x (s r x y)) y = 0 := by
  rcases le_or_gt x r with hx | hx <;> rcases le_or_gt y r with hy | hy
  · by_cases h : x = y
    · subst h; rw [s_self, s_x0, s_self]
    · rw [s_ff hx hy h, s_self, s_z]
  · rw [s_fc hx hy, s_x0, s_fc hx hy]
  · rw [s_cf hx hy, s_self, s_z]
  · rcases le_or_gt x y with h | h
    · rw [s_zero hy h, s_x0, s_zero hy h]
    · rw [s_cc hy h, s_cc (x := x) (y := r + (x - y)) (by omega) (by omega)]
      exact s_zero hy (by omega)

theorem s_bck1 (r x y z : ℕ) : s r (s r (s r x y) (s r x z)) (s r z y) = 0 := by
  rcases le_or_gt x r with hx | hx <;> rcases le_or_gt y r with hy | hy <;>
    rcases le_or_gt z r with hz | hz
  · by_cases h : x = y
    · subst h; rw [s_self, s_z, s_z]
    · rw [s_ff hx hy h]
      by_cases h' : x = z
      · subst h'; rw [s_self, s_x0, s_ff hx hy h, s_self]
      · rw [s_ff hx hz h', s_self, s_z]
  · rw [s_cf hz hy]
    exact s_zero hz (le_trans (s_le _ _ _) (le_trans (s_le _ _ _) (by omega)))
  · rw [s_fc hx hy, s_z, s_z]
  · rw [s_fc hx hy, s_z, s_z]
  · rw [s_cf hx hy, s_cf hx hz, s_self, s_z]
  · rw [s_cf hx hy, s_cf hz hy]
    rcases le_or_gt x z with h | h
    · rw [s_zero hz h, s_x0, s_zero hz h]
    · rw [s_cc hz h, s_cc (x := x) (y := r + (x - z)) (by omega) (by omega)]
      exact s_zero hz (by omega)
  · rw [s_cf hx hz, s_fc hz hy, s_x0]
    rcases le_or_gt x y with h | h
    · rw [s_zero hy h, s_z]
    · rw [s_cc hy h]
      exact s_zero hx (by omega)
  · rcases le_or_gt x y with h | h
    · rw [s_zero hy h, s_z, s_z]
    · rw [s_cc hy h]
      rcases le_or_gt x z with h1 | h1
      · rw [s_zero hz h1, s_x0, s_cc hy (by omega)]
        exact s_zero (by omega) (by omega)
      · rw [s_cc hz h1]
        rcases le_or_gt z y with h2 | h2
        · rw [s_zero (x := r + (x - y)) (by omega) (by omega), s_z]
        · rw [s_cc (x := r + (x - y)) (by omega) (by omega), s_cc hy h2]
          exact s_zero (by omega) (by omega)

theorem s_antisymm (r x y : ℕ) (h1 : s r x y = 0) (h2 : s r y x = 0) : x = y := by
  unfold s at h1 h2; split_ifs at h1 h2 <;> omega

/-- The algebra on `Fin n` with the flat part `{0, …, n - k}`. -/
def alg (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : BoundedBCK (Fin n) where
  star x y := ⟨s (n - k) x y, lt_of_le_of_lt (s_le _ _ _) x.isLt⟩
  zero := ⟨0, by omega⟩
  one := ⟨n - 1, by omega⟩
  star_star_star x y z := Fin.ext (s_bck1 _ _ _ _)
  star_star_self x y := Fin.ext (s_bck2 _ _ _)
  star_self x := Fin.ext (s_self _ _)
  zero_star x := Fin.ext (s_z _ _)
  antisymm x y h1 h2 := Fin.ext (s_antisymm _ _ _ (congrArg Fin.val h1) (congrArg Fin.val h2))
  star_one x := Fin.ext (s_zero (by simp only; omega) (by have := x.isLt; simp only; omega))

theorem dn_iff {r t x : ℕ} (ht : r < t) (hx : x ≤ t) :
    s r t (s r t x) = x ↔ x = 0 ∨ r < x := by
  rcases le_or_gt x r with h | h
  · rw [s_cf ht h, s_self]; omega
  · rcases eq_or_lt_of_le hx with rfl | h'
    · rw [s_self, s_x0]; omega
    · rw [s_cc h h', s_cc (x := t) (y := r + (t - x)) (by omega) (by omega)]; omega

theorem numDN_alg (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : (alg n k hk hkn).numDN = k := by
  unfold BoundedBCK.numDN
  rw [← Finset.card_map Fin.valEmbedding]
  have h : (Finset.univ.filter fun x : Fin n =>
      (alg n k hk hkn).neg ((alg n k hk hkn).neg x) = x).map Fin.valEmbedding =
      insert 0 (Finset.Ioo (n - k) n) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := (dn_iff (r := n - k) (t := n - 1) (x := x) (by omega) (by omega)).1
        (congrArg Fin.val hx)
      have := x.isLt
      omega
    · intro hy
      have hyn : y < n := by omega
      exact ⟨⟨y, hyn⟩, Fin.ext ((dn_iff (r := n - k) (t := n - 1) (x := y) (by omega)
        (by omega)).2 (by omega)), rfl⟩
  rw [h, Finset.card_insert_of_notMem (by simp), Nat.card_Ioo]
  omega

/-- Conjecture 4.8 of arXiv:2209.13704, first part: for `n ≥ 3` (even `n ≥ 2`) every possible double
negation degree `k / n`, `2 ≤ k ≤ n`, is obtained by a bounded BCK-algebra of order `n`. -/
theorem exists_degree_eq (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ B : BoundedBCK (Fin n), B.degree = (k : ℚ) / n :=
  ⟨alg n k hk hkn, by rw [BoundedBCK.degree, numDN_alg, Fintype.card_fin]⟩

/-- Conjecture 4.8 of arXiv:2209.13704, second part. -/
theorem exists_degree_eq_rat (q : ℚ) (h0 : 0 < q) (h1 : q ≤ 1) :
    ∃ (n : ℕ) (B : BoundedBCK (Fin n)), B.degree = q := by
  have hn : 0 < q.num := Rat.num_pos.2 h0
  have hd : q.num ≤ q.den := by
    have := Rat.num_le_denom_iff.2 h1
    exact this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hn.le
  obtain ⟨B, hB⟩ := exists_degree_eq (2 * q.den) (2 * a) (by omega) (by omega)
  refine ⟨_, B, hB.trans ?_⟩
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have h2 : (a : ℚ) = q.num := by rw [ha]; rfl
  push_cast
  rw [h2, mul_div_mul_left _ _ two_ne_zero, Rat.num_div_den]

end BckDouble
