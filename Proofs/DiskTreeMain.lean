import Proofs.DiskTree
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Conjecture 4.3 of Fu, Lin and Wang

Over the di-sk trees with `n` nodes the triples `(omi, riop, rpop)` and `(omi, rpop, riop)`, the
triples `(omi, iop, rpop)` and `(omi, rpop, iop)`, and the pairs `(riop, pop)` and `(pop, riop)`
are equidistributed.
-/

namespace DiskTree

open Finset PowerSeries Tree

/-! ### The functional equations -/

section equations
variable {R : Type*} [CommRing R] (t x y : R)

/-- `(iop, rpop)`, root `⊕`. -/
lemma F_true : Jr true iop rpop t x y = X * (C (x * y) * A (x * y) +
    (J iop rpop t x y - A (x * y)) + C x * A x * Jr false iop rpop t x y +
    (J iop rpop t x 1 - A (x * 1)) * Jr false iop rpop t 1 y) := by
  have h1 : C (x * y) * A (x * y) + (J iop rpop t x y - A (x * y)) =
      gf (fun T => x * y * (if T.omi = 0 then (x * y) ^ T.size else 0) +
        if T.omi = 0 then 0 else t ^ T.omi * x ^ iop T * y ^ rpop T) *
      gf (fun T => if T.label = none then (1 : R) else 0) := by
    rw [J_sub_A (fun _ => iop_mono) (fun _ => rpop_mono), gf_nil, mul_one, A, C_mul_gf, gf_add]
  rw [h1, J_sub_A (fun _ => iop_mono) (fun _ => rpop_mono), Jr, gfr_eq, Jr, Jr, gfr, gfr, A,
    C_mul_gf, gf_mul_gf, gf_mul_gf, gf_mul_gf, conv_add, conv_add]
  congr 2
  funext L S
  rcases hS : S.label with _ | b
  · obtain rfl := eq_nil_of_label hS
    by_cases hL : L.omi = 0 <;> simp [hL, omi_node, iop_node, rpop_node] <;> ring
  · cases b
    · have := omi_of_label hS
      by_cases hL : L.omi = 0 <;> simp [hL, this, omi_node, iop_node, rpop_node] <;> ring
    · simp

/-- `(iop, rpop)`, root `⊖`. -/
lemma F_false : Jr false iop rpop t x y = X * (C t * (J iop rpop t x y * A y +
    J iop rpop t x 1 * (Jr true iop rpop t 1 y - (A (1 * y) - 1)))) := by
  rw [Jr_sub_A (fun _ => iop_mono) (fun _ => rpop_mono), Jr, gfr_eq, J, J, A, gf_mul_gf,
    gf_mul_gf, conv_add, conv, conv]
  congr 1
  ext n
  rw [coeff_C_mul, coeff_mk, coeff_mk]
  simp only [mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun L _ => sum_congr rfl fun S _ => ?_
  rcases hS : S.label with _ | b
  · obtain rfl := eq_nil_of_label hS
    by_cases hL : L.omi = 0 <;>
      simp [hL, omi_node, iop_node, rpop_node, iop_mono, rpop_mono] <;> ring
  · cases b
    · simp [omi_of_label hS]
    · by_cases hL : L.omi = 0 <;> by_cases h : S.omi = 0 <;>
        simp [hL, h, omi_node, iop_node, rpop_node, iop_mono, rpop_mono] <;> ring

/-- `(riop, rpop)`, root `⊕`. -/
lemma G_true : Jr true riop rpop t x y = X * (C (x * y) * A (x * y) +
    C x * (J riop rpop t x y - A (x * y)) + J riop rpop t 1 1 * Jr false riop rpop t x y) := by
  have h1 : C (x * y) * A (x * y) + C x * (J riop rpop t x y - A (x * y)) =
      gf (fun T => x * y * (if T.omi = 0 then (x * y) ^ T.size else 0) +
        x * if T.omi = 0 then 0 else t ^ T.omi * x ^ riop T * y ^ rpop T) *
      gf (fun T => if T.label = none then (1 : R) else 0) := by
    rw [J_sub_A (fun _ => riop_mono) (fun _ => rpop_mono), gf_nil, mul_one, A, C_mul_gf,
      C_mul_gf, gf_add]
  rw [h1, Jr, gfr_eq, Jr, gfr, J, gf_mul_gf, gf_mul_gf, conv_add]
  congr 2
  funext L S
  rcases hS : S.label with _ | b
  · obtain rfl := eq_nil_of_label hS
    by_cases hL : L.omi = 0
    · simp [hL, omi_node, riop_node, rpop_node]
      rw [riop_mono hL]; ring
    · simp [hL, omi_node, riop_node, rpop_node]; ring
  · cases b
    · have := omi_of_label hS
      simp [this, omi_node, riop_node, rpop_node]; ring
    · simp

/-- `(riop, rpop)`, root `⊖`. -/
lemma G_false : Jr false riop rpop t x y = X * (C t * (J riop rpop t 1 y * A (x * y) +
    J riop rpop t 1 1 * (Jr true riop rpop t x y - (A (x * y) - 1)))) := by
  rw [Jr_sub_A (fun _ => riop_mono) (fun _ => rpop_mono), Jr, gfr_eq, J, J, A, gf_mul_gf,
    gf_mul_gf, conv_add, conv, conv]
  congr 1
  ext n
  rw [coeff_C_mul, coeff_mk, coeff_mk]
  simp only [mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun L _ => sum_congr rfl fun S _ => ?_
  rcases hS : S.label with _ | b
  · obtain rfl := eq_nil_of_label hS
    by_cases hL : L.omi = 0 <;>
      simp [hL, omi_node, riop_node, rpop_node, rpop_mono] <;> ring
  · cases b
    · simp [omi_of_label hS]
    · by_cases hL : L.omi = 0 <;> by_cases h : S.omi = 0 <;>
        simp [hL, h, omi_node, riop_node, rpop_node, riop_mono, rpop_mono] <;> ring

/-- `(riop, pop)`, root `⊕`. -/
lemma H_true : Jr true riop pop t x y = X * (C (x * y) * A (x * y) +
    C x * (J riop pop t x y - A (x * y)) + A y * Jr false riop pop t x y +
    (J riop pop t 1 y - A (1 * y)) * Jr false riop pop t x 1) := by
  have h1 : C (x * y) * A (x * y) + C x * (J riop pop t x y - A (x * y)) =
      gf (fun T => x * y * (if T.omi = 0 then (x * y) ^ T.size else 0) +
        x * if T.omi = 0 then 0 else t ^ T.omi * x ^ riop T * y ^ pop T) *
      gf (fun T => if T.label = none then (1 : R) else 0) := by
    rw [J_sub_A (fun _ => riop_mono) (fun _ => pop_mono), gf_nil, mul_one, A, C_mul_gf,
      C_mul_gf, gf_add]
  rw [h1, J_sub_A (fun _ => riop_mono) (fun _ => pop_mono), Jr, gfr_eq, Jr, Jr, gfr, gfr, A,
    gf_mul_gf, gf_mul_gf, gf_mul_gf, conv_add, conv_add]
  congr 2
  funext L S
  rcases hS : S.label with _ | b
  · obtain rfl := eq_nil_of_label hS
    by_cases hL : L.omi = 0
    · simp [hL, omi_node, riop_node, pop_node]
      rw [riop_mono hL]; ring
    · simp [hL, omi_node, riop_node, pop_node]; ring
  · cases b
    · have := omi_of_label hS
      by_cases hL : L.omi = 0 <;> simp [hL, this, omi_node, riop_node, pop_node] <;> ring
    · simp

/-- `(riop, pop)`, root `⊖`. -/
lemma H_false : Jr false riop pop t x y = X * (C t * (A y * A (x * y) +
    (J riop pop t 1 y - A (1 * y)) * A x +
    A y * (Jr true riop pop t x y - (A (x * y) - 1)) +
    (J riop pop t 1 y - A (1 * y)) * (Jr true riop pop t x 1 - (A (x * 1) - 1)))) := by
  rw [Jr_sub_A (fun _ => riop_mono) (fun _ => pop_mono),
    Jr_sub_A (fun _ => riop_mono) (fun _ => pop_mono),
    J_sub_A (fun _ => riop_mono) (fun _ => pop_mono), Jr, gfr_eq, A, A, A, gf_mul_gf,
    gf_mul_gf, gf_mul_gf, gf_mul_gf, conv_add, conv_add, conv_add, conv, conv]
  congr 1
  ext n
  rw [coeff_C_mul, coeff_mk, coeff_mk]
  simp only [mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun L _ => sum_congr rfl fun S _ => ?_
  rcases hS : S.label with _ | b
  · obtain rfl := eq_nil_of_label hS
    by_cases hL : L.omi = 0 <;>
      simp [hL, omi_node, riop_node, pop_node] <;> ring
  · cases b
    · simp [omi_of_label hS]
    · by_cases hL : L.omi = 0 <;> by_cases h : S.omi = 0 <;>
        simp [hL, h, omi_node, riop_node, pop_node, riop_mono, pop_mono] <;> ring

end equations

/-! ### Algebra -/

section algebra
variable {R : Type*} [CommRing R] {z t x y S P M a b c U V : R}

/-- Relations between the generating function `S` of all di-sk trees and its two parts. -/
structure Base (z t S P M : R) : Prop where
  hS : S = 1 + P + M
  hP : P = z * S * (1 + M)
  hM : M = t * z * S * (1 + P)
  hU : IsUnit (1 + t * z * S)
  hs : IsUnit S

lemma Base.cubic (h : Base z t S P M) :
    S - t * z ^ 2 * S ^ 3 = (1 + z * S) * (1 + t * z * S) := by
  have h1 : (1 + P) * (1 + t * z * S) = S := by linear_combination -h.hS - h.hM
  have h2 : (1 + M) * (1 + z * S) = S := by linear_combination -h.hS - h.hP
  linear_combination (-(1 + z * S) * (1 + t * z * S)) * h.hS
    + (-(1 + z * S)) * h1 - (1 + t * z * S) * h2

/-- The common endgame of the equations in one variable. -/
lemma Base.one_var (h : Base z t S P M) {X : R}
    (hX : X * ((1 - x * z) * (1 + t * z * S) - t * z * S * (1 + z * S)) = 1 + t * z * S) :
    X * (1 + z * S - x * z * S) = S := by
  refine h.hU.mul_left_cancel ?_
  linear_combination S * hX - X * h.cubic

lemma one_iop (h : Base z t S P M) {X Xp Xm : R} (ha : a * (1 - x * z) = 1)
    (h0 : X = 1 + Xp + Xm)
    (hp : Xp = z * (x * a + (X - a) + x * a * Xm + (X - a) * M))
    (hm : Xm = t * z * X * (1 + P)) :
    X * (1 + z * S - x * z * S) = S := by
  have h1 : (1 + P) * (1 + t * z * S) = S := by linear_combination -h.hS - h.hM
  have h2 : (1 + M) * (1 + z * S) = S := by linear_combination -h.hS - h.hP
  have h3 : X - a = a * Xm + z * (X - a) * (1 + M) := by
    linear_combination h0 + hp - (1 + Xm) * ha
  have h4 : (1 + t * z * S) * Xm = t * z * X * S := by
    linear_combination (1 + t * z * S) * hm + t * z * X * h1
  have h5 : X - a = a * (1 + z * S) * Xm := by
    linear_combination (1 + z * S) * h3 + z * (X - a) * h2
  refine h.one_var ?_
  linear_combination (1 + t * z * S) * (1 - x * z) * h5 + a * (1 - x * z) * (1 + z * S) * h4
    + ((1 + t * z * S) + (1 + z * S) * t * z * X * S) * ha

lemma one_riop (h : Base z t S P M) {X Xp Xm : R} (ha : a * (1 - x * z) = 1)
    (h0 : X = 1 + Xp + Xm)
    (hp : Xp = z * (x * a + x * (X - a) + S * Xm))
    (hm : Xm = t * z * (S * a + S * (Xp - (a - 1)))) :
    X * (1 + z * S - x * z * S) = S := by
  have h4 : (1 + t * z * S) * Xm = t * z * X * S := by
    linear_combination hm - t * z * S * h0
  refine h.one_var ?_
  linear_combination (1 + t * z * S) * (h0 + hp) + (1 + z * S) * h4

lemma one_rpop (h : Base z t S P M) {X Xp Xm : R} (ha : a * (1 - x * z) = 1)
    (h0 : X = 1 + Xp + Xm)
    (hp : Xp = z * (x * a + (X - a) + S * Xm))
    (hm : Xm = t * z * (X * a + S * (Xp - (a - 1)))) :
    X * (1 + z * S - x * z * S) = S := by
  have h3 : X - a = z * (X - a) + (1 + z * S) * Xm := by
    linear_combination h0 + hp - ha
  have h4 : (1 + t * z * S) * Xm = t * z * (a * X + S * (X - a)) := by
    linear_combination hm - t * z * S * h0
  have h5 : (X - a) * (1 + t * z * S) = t * z * (1 + z * S) * S * a * X := by
    linear_combination S * (1 + t * z * S) * h3 + S * (1 + z * S) * h4 - (X - a) * h.cubic
  refine h.one_var ?_
  linear_combination (1 - x * z) * h5
    + ((1 + t * z * S) + (1 + z * S) * t * z * X * S) * ha

/-- The pair `(iop, rpop)`. -/
lemma two_iop_rpop (h : Base z t S P M) {F Fp Fm X Y Yp Ym A : R}
    (ha : a * (1 - x * z) = 1) (hb : b * (1 - y * z) = 1) (hA : A = 1 + x * y * z * A)
    (hX : X * (1 + z * S - x * z * S) = S) (hY : Y * (1 + z * S - y * z * S) = S)
    (hY0 : Y = 1 + Yp + Ym) (hYm : Ym = t * z * (Y * b + S * (Yp - (b - 1))))
    (h0 : F = 1 + Fp + Fm)
    (hp : Fp = z * (x * y * A + (F - A) + x * a * Fm + (X - a) * Ym))
    (hm : Fm = t * z * (F * b + X * (Yp - (b - 1)))) :
    S * (1 + t * z * S) * ((1 - z - t * z * a * b) * F) =
      S * (1 + t * z * S) * (1 - z) * A - t * z * a * b * X * Y *
        ((1 + z * S - S) * (1 + t * z * S) + z * S * (1 - z) * (1 + z * S - S + t * S)) := by
  have h1 : F = A + z * (F - A) + a * Fm + z * (X - a) * Ym := by
    linear_combination h0 + hp - hA - Fm * ha
  have h2 : Fm = t * z * (F * b + X * (Y - Ym - b)) := by
    linear_combination hm - t * z * X * hY0
  have hX' : S * (a - X) = a * X * (1 + z * S - S) := by
    linear_combination (-a) * hX + X * S * ha
  have hY' : S * (b - Y) = b * Y * (1 + z * S - S) := by
    linear_combination (-b) * hY + Y * S * hb
  have h4 : Ym * (1 + t * z * S) = t * z * b * Y * S * (1 - z) := by
    linear_combination hYm - t * z * S * hY0 - t * z * hY'
  linear_combination S * (1 + t * z * S) * h1 + S * (1 + t * z * S) * a * h2
    - (1 + t * z * S) * a * t * z * X * hY' - z * (1 + t * z * S) * Ym * hX'
    - z * a * X * (t * S + (1 + z * S - S)) * h4

/-- The pair `(riop, rpop)`. -/
lemma two_riop_rpop (h : Base z t S P M) {F Fp Fm X Y A : R} (hA : A = 1 + x * y * z * A)
    (hX : X * (1 + z * S - x * z * S) = S)
    (h0 : F = 1 + Fp + Fm)
    (hp : Fp = z * (x * y * A + x * (F - A) + S * Fm))
    (hm : Fm = t * z * (Y * A + S * (Fp - (A - 1)))) :
    (1 + t * z * S) * (F - A) = t * z * (1 + z * S) * A * X * Y := by
  have h1 : F = A + x * z * (F - A) + (1 + z * S) * Fm := by
    linear_combination h0 + hp - hA
  have h2 : (1 + t * z * S) * Fm = t * z * (A * Y + S * (F - A)) := by
    linear_combination hm - t * z * S * h0
  refine h.hs.mul_left_cancel ?_
  linear_combination X * S * ((1 + t * z * S) * h1 + (1 + z * S) * h2) - X * (F - A) * h.cubic
    - (F - A) * (1 + t * z * S) * hX

lemma one_pop (h : Base z 1 S P M) (hV : IsUnit (1 + z * S)) {X Xp Xm : R}
    (ha : a * (1 - x * z) = 1) (h0 : X = 1 + Xp + Xm)
    (hp : Xp = z * (x * a + (X - a) + a * Xm + (X - a) * M))
    (hm : Xm = z * (a * a + (X - a) + a * (Xp - (a - 1)) + (X - a) * P)) :
    X * (1 + z * S - x * z * S) = S := by
  have h1 : S - z * S ^ 2 = 1 + z * S := by
    refine hV.mul_left_cancel ?_
    linear_combination h.cubic
  have h2 : X - a = z * ((X - a) * (S + 1) + a * X) := by
    linear_combination h0 + hp + hm - ha - z * a * h0 - z * (X - a) * h.hS
  linear_combination S ^ 2 * (1 - x * z) * h2 + S ^ 2 * (1 - z * (S + 1) + z * X) * ha
    - (S * (X * (1 - x * z) - 1) + X) * h1

/-- The pair `(riop, pop)`. -/
lemma two_riop_pop {F Fp Fm X Xp Xm Y A : R} (hS : S = 1 + P + M)
    (ha : a * (1 - x * z) = 1) (hb : b * (1 - y * z) = 1) (hA : A = 1 + x * y * z * A)
    (hY : Y * (1 + z * S - y * z * S) = S)
    (hX0 : X = 1 + Xp + Xm) (h0 : F = 1 + Fp + Fm)
    (hp : Fp = z * (x * y * A + x * (F - A) + b * Fm + (Y - b) * Xm))
    (hm : Fm = z * (b * A + (Y - b) * a + b * (Fp - (A - 1)) + (Y - b) * (Xp - (a - 1)))) :
    S * (((1 - x * z) * (1 - y * z) - z) * F) =
      S * (1 - x * z) * (1 - y * z) * A - z * (1 + z * S - S) * X * Y := by
  have h1 : F = A + x * z * (F - A) + z * (b * F + (Y - b) * X) := by
    linear_combination h0 + hp + hm - hA - z * b * h0 - z * (Y - b) * hX0
  have hY' : S * (b - Y) * (1 - y * z) = Y * (1 + z * S - S) := by
    linear_combination (-1) * hY + S * hb
  linear_combination S * (1 - y * z) * h1 + z * S * F * hb - z * X * hY'

end algebra

/-! ### The coefficient ring -/

/-- The coefficient ring `ℤ[t][c][o]`. -/
abbrev Q := Polynomial (Polynomial (Polynomial ℤ))
/-- The outer variable. -/
noncomputable abbrev o : Q := Polynomial.X
/-- The middle variable. -/
noncomputable abbrev c : Q := Polynomial.C Polynomial.X
/-- The variable for `omi`. -/
noncomputable abbrev τ : Q := Polynomial.C (Polynomial.C Polynomial.X)

section specialise
variable {R : Type*} [CommRing R] (t x y : R)

lemma A_mul (s : R) : A s * (1 - C s * X) = 1 := by linear_combination A_eq s

lemma A_eq' : A (x * y) = 1 + C x * C y * X * A (x * y) := by
  conv_lhs => rw [A_eq]
  simp

lemma isUnit_of_const {f : PowerSeries R} (h : constantCoeff f = 1) : IsUnit f :=
  isUnit_iff_constantCoeff.2 (h ▸ isUnit_one)

lemma const_J {f g : Tree → ℕ} (hf : f nil = 0) (hg : g nil = 0) :
    constantCoeff (J f g t x y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [J, gf, D, hf, hg]

/-- Generating function of all di-sk trees. -/
noncomputable def S : PowerSeries R := J riop rpop t 1 1
/-- The part of `S` with root `⊕`. -/
noncomputable def Sp : PowerSeries R := Jr true riop rpop t 1 1
/-- The part of `S` with root `⊖`. -/
noncomputable def Sm : PowerSeries R := Jr false riop rpop t 1 1

lemma J_one (f g : Tree → ℕ) : J f g t 1 1 = S t := by simp [S, J]
lemma Jr_true_one (f g : Tree → ℕ) : Jr true f g t 1 1 = Sp t := by simp [Sp, Jr]
lemma Jr_false_one (f g : Tree → ℕ) : Jr false f g t 1 1 = Sm t := by simp [Sm, Jr]

lemma base : Base (X : PowerSeries R) (C t) (S t) (Sp t) (Sm t) where
  hS := J_split rfl rfl _ _ _
  hP := by
    have h := G_true t 1 1
    simp only [Jr_true_one, Jr_false_one, J_one, map_one, mul_one, one_mul] at h
    rw [h]; ring
  hM := by
    have h := G_false t 1 1
    simp only [Jr_true_one, Jr_false_one, J_one, map_one, mul_one, one_mul] at h
    rw [h]; ring
  hU := isUnit_of_const (by simp)
  hs := isUnit_of_const (const_J _ _ _ rfl rfl)

/-- `iop` alone. -/
lemma iop_eq : J iop rpop t x 1 * (1 + X * S t - C x * X * S t) = S t := by
  have h1 := F_true t x 1
  have h2 := F_false t x 1
  simp only [mul_one, Jr_true_one, Jr_false_one] at h1 h2
  exact one_iop (base t) (A_mul x) (J_split rfl rfl _ _ _) (by rw [h1]) (by rw [h2]; ring)

/-- `riop` alone. -/
lemma riop_eq : J riop rpop t x 1 * (1 + X * S t - C x * X * S t) = S t := by
  have h1 := G_true t x 1
  have h2 := G_false t x 1
  simp only [mul_one, J_one] at h1 h2
  exact one_riop (base t) (A_mul x) (J_split rfl rfl _ _ _) (by rw [h1]) (by rw [h2]; ring)

/-- `rpop` alone. -/
lemma rpop_eq : J riop rpop t 1 y * (1 + X * S t - C y * X * S t) = S t := by
  have h1 := G_true t 1 y
  have h2 := G_false t 1 y
  simp only [one_mul, J_one, map_one] at h1 h2
  exact one_rpop (base t) (A_mul y) (J_split rfl rfl _ _ _) (by rw [h1]) (by rw [h2]; ring)

lemma base_one : Base (X : PowerSeries R) 1 (S 1) (Sp 1) (Sm 1) := by simpa using base (1 : R)

/-- `pop` alone, without `omi`. -/
lemma pop_eq : J riop pop 1 1 y * (1 + X * S 1 - C y * X * S 1) = S 1 := by
  have h1 := H_true 1 1 y
  have h2 := H_false 1 1 y
  simp only [one_mul, mul_one, Jr_true_one, Jr_false_one, map_one] at h1 h2
  exact one_pop base_one (isUnit_of_const (by simp)) (A_mul y) (J_split rfl rfl _ _ _)
    (by rw [h1]) (by rw [h2]; ring)

lemma uniq {f g : PowerSeries R} (hf : f * (1 + X * S t - C x * X * S t) = S t)
    (hg : g * (1 + X * S t - C x * X * S t) = S t) : f = g :=
  (isUnit_of_const (by simp)).mul_right_cancel (hf.trans hg.symm)

/-- The common generating function of `iop`, `riop` and `rpop`, jointly with `omi`. -/
noncomputable def E : PowerSeries R := J riop rpop t x 1

lemma E_eq : E t x * (1 + X * S t - C x * X * S t) = S t := riop_eq t x
lemma E_iop : J iop rpop t x 1 = E t x := uniq t x (iop_eq t x) (riop_eq t x)
lemma E_rpop : J riop rpop t 1 y = E t y := uniq t y (rpop_eq t y) (riop_eq t y)
lemma E_rpop' : J iop rpop t 1 y = E t y := by rw [← E_rpop]; simp [J]
lemma E_riop : J riop pop t x 1 = E t x := by simp [J, E]
lemma E_pop : J riop pop 1 1 y = E 1 y := uniq 1 y (pop_eq y) (riop_eq 1 y)

/-- The generating function of `(omi, riop, rpop)`. -/
theorem riop_rpop_formula :
    (1 + C t * X * S t) * (J riop rpop t x y - A (x * y)) =
      C t * X * (1 + X * S t) * A (x * y) * E t x * E t y := by
  have h1 := G_true t x y
  have h2 := G_false t x y
  rw [J_one, E_rpop] at h2
  rw [J_one] at h1
  refine two_riop_rpop (x := C x) (y := C y) (base t) (A_eq' x y) (E_eq t x)
    (J_split rfl rfl _ _ _) (by rw [h1, map_mul]) (by rw [h2]; ring)

/-- The generating function of `(omi, iop, rpop)`. -/
theorem iop_rpop_formula :
    S t * (1 + C t * X * S t) * ((1 - X - C t * X * A x * A y) * J iop rpop t x y) =
      S t * (1 + C t * X * S t) * (1 - X) * A (x * y) - C t * X * A x * A y * E t x * E t y *
        ((1 + X * S t - S t) * (1 + C t * X * S t) +
          X * S t * (1 - X) * (1 + X * S t - S t + C t * S t)) := by
  have h1 := F_true t x y
  have h2 := F_false t x y
  have h3 := F_false t 1 y
  rw [J_one, E_rpop', one_mul] at h3
  rw [E_iop, mul_one] at h1
  rw [E_iop, one_mul] at h2
  refine two_iop_rpop (x := C x) (y := C y) (base t) (A_mul x) (A_mul y) (A_eq' x y) (E_eq t x)
    (E_eq t y) (by rw [← E_rpop']; exact J_split rfl rfl _ _ _) (by rw [h3]; ring)
    (J_split rfl rfl _ _ _) (by rw [h1, map_mul]) (by rw [h2]; ring)

/-- The generating function of `(riop, pop)`. -/
theorem riop_pop_formula :
    S 1 * (((1 - C x * X) * (1 - C y * X) - X) * J riop pop 1 x y) =
      S 1 * (1 - C x * X) * (1 - C y * X) * A (x * y) -
        X * (1 + X * S 1 - S 1) * E 1 x * E 1 y := by
  have h1 := H_true 1 x y
  have h2 := H_false 1 x y
  rw [E_pop, one_mul] at h1 h2
  rw [mul_one] at h2
  refine two_riop_pop (x := C x) (y := C y) (base_one (R := R)).hS (A_mul x) (A_mul y)
    (A_eq' x y) (E_eq 1 y) (by rw [← E_riop]; exact J_split rfl rfl _ _ _)
    (J_split rfl rfl _ _ _) (by rw [h1, map_mul]) (by rw [h2, map_one]; ring)

theorem riop_rpop_gf : J riop rpop t x y = J riop rpop t y x := by
  have h1 := riop_rpop_formula t x y
  have h2 := riop_rpop_formula t y x
  rw [mul_comm y x] at h2
  exact sub_left_injective ((base t).hU.mul_left_cancel (h1.trans (Eq.trans (by ring) h2.symm)))

theorem iop_rpop_gf : J iop rpop t x y = J iop rpop t y x := by
  have h1 := iop_rpop_formula t x y
  have h2 := iop_rpop_formula t y x
  rw [mul_comm y x] at h2
  have hu : IsUnit (1 - X - C t * X * A x * A y : PowerSeries R) := isUnit_of_const (by simp)
  refine ((base t).hs.mul (base t).hU).mul hu |>.mul_left_cancel ?_
  linear_combination h1 - h2

theorem riop_pop_gf : J riop pop 1 x y = J riop pop 1 y x := by
  have h1 := riop_pop_formula x y
  have h2 := riop_pop_formula y x
  rw [mul_comm y x] at h2
  have hu : IsUnit ((1 - C x * X) * (1 - C y * X) - X : PowerSeries R) :=
    isUnit_of_const (by simp)
  refine (base (1 : R)).hs.mul hu |>.mul_left_cancel ?_
  linear_combination h1 - h2

end specialise

/-! ### Extraction of coefficients -/

lemma coeff_sum (s : Finset Tree) (h f g : Tree → ℕ) (k a b : ℕ) :
    (((∑ T ∈ s, τ ^ h T * o ^ f T * c ^ g T : Q).coeff a).coeff b).coeff k =
      (#{T ∈ s | h T = k ∧ f T = a ∧ g T = b} : ℤ) := by
  have key : ∀ T, (((τ ^ h T * o ^ f T * c ^ g T : Q).coeff a).coeff b).coeff k =
      if h T = k ∧ f T = a ∧ g T = b then (1 : ℤ) else 0 := by
    intro T
    rw [mul_right_comm, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : a = f T
    · rw [if_pos h1, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h2 : b = g T
      · rw [if_pos h2, mul_one, Polynomial.coeff_X_pow]
        simp [h1, h2, eq_comm]
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    sum_congr rfl fun T _ => key T, sum_boole]

lemma card_of_gf {h f g f' g' : Tree → ℕ}
    (H : gf (fun T => τ ^ h T * o ^ f T * c ^ g T) = gf fun T => τ ^ h T * o ^ f' T * c ^ g' T)
    (n k a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ h T = k ∧ f T = a ∧ g T = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ h T = k ∧ f' T = a ∧ g' T = b} := by
  have key : ∀ f g : Tree → ℕ,
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ h T = k ∧ f T = a ∧ g T = b} =
        #{T ∈ D n | h T = k ∧ f T = a ∧ g T = b} := by
    intro f g
    refine Nat.subtype_card _ fun T => ?_
    simp only [mem_filter, mem_D, and_assoc]
  rw [key, key]
  have h1 := congrArg (fun p => (((coeff n p).coeff a).coeff b).coeff k) H
  simp only [gf, coeff_mk, coeff_sum] at h1
  exact_mod_cast h1

/-- **Conjecture 4.3**, first symmetry: `(omi, riop, rpop) ~ (omi, rpop, riop)`. -/
theorem omi_riop_rpop (n k a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.riop = a ∧ T.rpop = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.rpop = a ∧ T.riop = b} :=
  card_of_gf ((riop_rpop_gf τ o c).trans (congrArg gf (funext fun _ => mul_right_comm _ _ _)))
    n k a b

/-- **Conjecture 4.3**, second symmetry: `(omi, iop, rpop) ~ (omi, rpop, iop)`. -/
theorem omi_iop_rpop (n k a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.iop = a ∧ T.rpop = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.omi = k ∧ T.rpop = a ∧ T.iop = b} :=
  card_of_gf ((iop_rpop_gf τ o c).trans (congrArg gf (funext fun _ => mul_right_comm _ _ _)))
    n k a b

/-- **Conjecture 4.3**, third symmetry: `(riop, pop) ~ (pop, riop)`. -/
theorem riop_pop (n a b : ℕ) :
    Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.riop = a ∧ T.pop = b} =
      Nat.card {T : Tree // T.IsDisk ∧ T.size = n ∧ T.pop = a ∧ T.riop = b} := by
  have H := card_of_gf (h := fun _ => 0) (f := riop) (g := pop) (f' := pop) (g' := riop)
    (by simpa [J, mul_comm] using riop_pop_gf o c) n 0 a b
  simpa using H

end DiskTree
