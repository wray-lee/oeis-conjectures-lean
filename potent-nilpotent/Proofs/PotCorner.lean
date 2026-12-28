module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of Matrices into Potent and Square-Zero Matrices", arXiv:2102.10460v1,
   https://arxiv.org/abs/2102.10460v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Papers.arxiv_2102_10460.Basic
public import Papers.arxiv_2102_10460.ExamplesAndSharpness
public import Papers.arxiv_2102_10460.FieldDecomposition

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Corner-Ring Potent Lifting Modulo a Nilpotent Jacobson Radical

The local corner-ring step: over a finite commutative local ring whose maximal ideal
satisfies an m-th power vanishing hypothesis (with 2 ≤ m), every square matrix decomposes
as a potent matrix plus a nilpotent matrix whose m-th power vanishes, via a Schur complement
in the corner ring of the idempotent lifting the support of the field decomposition of the
reduction modulo the maximal ideal. Also contains the central nilpotent obstruction used for
sharpness.
-/

@[expose] public section

namespace PotentNilp

open Papers.arxiv_2102_10460

/-! ### Basic algebraic facts -/

/-- If `b` lies in the corner of an idempotent `e`, then `e * b * e = b`. -/
theorem corner_absorb {S : Type*} [Semiring S] {e : S} (he : IsIdempotentElem e) (b : he.Corner) :
    e * b.1 * e = b.1 := by
  obtain ⟨y, hy⟩ := b.2
  rw [← hy]
  calc
    e * (e * y * e) * e = (e * e) * y * (e * e) := by noncomm_ring
    _ = e * y * e := by rw [he.eq]

/-- Powers of a corner element have the expected underlying value. -/
theorem corner_val_pow {S : Type*} [Semiring S] {e : S} (he : IsIdempotentElem e) (b : he.Corner) :
    ∀ {m : ℕ}, 1 ≤ m → (b ^ m).1 = b.1 ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    conv_lhs => rw [pow_succ, IsIdempotentElem.Corner.val_mul, corner_val_pow he b (by omega)]
    rw [← pow_succ]

/-- If `z` is a corner element whose m-th power vanishes in the ambient ring, then `1 - z`
is a unit in the corner ring, with inverse the finite geometric sum. -/
theorem isUnit_one_sub_corner {S : Type*} [Ring S] {e : S} (he : IsIdempotentElem e)
    (z : he.Corner) {m : ℕ} (hm : 1 ≤ m) (hz : z.1 ^ m = 0) : IsUnit (1 - z) := by
  classical
  have hzpow : z ^ m = 0 := by
    apply Subtype.ext
    rw [corner_val_pow he z hm, IsIdempotentElem.Corner.val_zero]
    exact hz
  let w : he.Corner := ∑ j ∈ Finset.range m, z ^ j
  have hgeom : ∀ t : ℕ, (1 - z) * ∑ j ∈ Finset.range t, z ^ j = 1 - z ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ', sub_mul, one_mul]
      abel
  refine isUnit_iff_exists.mpr ⟨w, ?_, ?_⟩
  · rw [hgeom m, hzpow, sub_zero]
  · have hcomm : w * (1 - z) = (1 - z) * w := by
      have h1 : ∀ j : ℕ, (z ^ j) * z = z * (z ^ j) := fun j => by
        rw [← pow_succ', ← pow_succ]
      change (∑ j ∈ Finset.range m, z ^ j) * (1 - z) = (1 - z) * w
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, sub_mul, mul_one, one_mul, h1 j]
    rw [hcomm]
    change (1 - z) * (∑ j ∈ Finset.range m, z ^ j) = 1
    rw [hgeom m, hzpow, sub_zero]


/-- The Jacobson radical of a matrix ring over a local ring is the matrix ideal of the maximal
ideal. -/
theorem matrix_jacobson_eq_maximalIdeal' {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] :
    Ring.jacobson (Matrix ι ι R) = (IsLocalRing.maximalIdeal R).matrix ι := by
  have h1 : TwoSidedIdeal.asIdeal (⊥ : TwoSidedIdeal (Matrix ι ι R)).jacobson =
      Ring.jacobson (Matrix ι ι R) := by
    rw [TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]
  have h2 : TwoSidedIdeal.asIdeal ((⊥ : TwoSidedIdeal R).jacobson.matrix ι) =
      (IsLocalRing.maximalIdeal R).matrix ι := by
    rw [TwoSidedIdeal.asIdeal_matrix, TwoSidedIdeal.asIdeal_jacobson,
      TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]
  rw [← h1, ← TwoSidedIdeal.matrix_jacobson_bot, h2]

/-- The quotient of a matrix ring over a local ring by its Jacobson radical is the matrix ring
over the residue field. -/
noncomputable def localMatrixQuotJacobsonEquiv' {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι R ⧸ Ring.jacobson (Matrix ι ι R)) ≃+*
      Matrix ι ι (R ⧸ IsLocalRing.maximalIdeal R) := by
  let I := IsLocalRing.maximalIdeal R
  let f : Matrix ι ι R →+* Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix
  have hf_surj : Function.Surjective f := by
    intro B
    choose a ha using fun i j ↦ Ideal.Quotient.mk_surjective (B i j)
    refine ⟨Matrix.of a, ?_⟩
    ext i j
    exact ha i j
  have hf_ker : Ring.jacobson (Matrix ι ι R) = RingHom.ker f := by
    ext M
    rw [matrix_jacobson_eq_maximalIdeal', Ideal.mem_matrix, RingHom.mem_ker]
    constructor
    · intro hM
      ext i j
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hM i j)
    · intro hM i j
      have hij : (f M) i j = 0 := congrFun (congrFun hM i) j
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hij
  exact (Ideal.quotEquivOfEq hf_ker).trans (RingHom.quotientKerEquivOfSurjective hf_surj)

/-- The matrix quotient equivalence sends the class of a matrix to its entrywise reduction. -/
theorem localMatrixQuotJacobsonEquiv'_mk {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    localMatrixQuotJacobsonEquiv' (Ideal.Quotient.mk (Ring.jacobson (Matrix ι ι R)) M) =
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).mapMatrix M :=
  rfl

/-- The m-th power of the Jacobson radical of a matrix ring over a local ring is contained in
the matrix ideal of the m-th power of the maximal ideal. -/
theorem matrix_jacobson_pow_le {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]
    [DecidableEq ι] : ∀ k : ℕ,
      Ring.jacobson (Matrix ι ι R) ^ k ≤ ((IsLocalRing.maximalIdeal R) ^ k).matrix ι
  | 0 => by
    rw [Submodule.pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.matrix_top]
  | g + 1 => by
    have hrec : ((IsLocalRing.maximalIdeal R).matrix ι) ^ g ≤
        ((IsLocalRing.maximalIdeal R) ^ g).matrix ι := by
      rw [← matrix_jacobson_eq_maximalIdeal']
      exact matrix_jacobson_pow_le g
    calc
      Ring.jacobson (Matrix ι ι R) ^ (g + 1) =
          ((IsLocalRing.maximalIdeal R).matrix ι) ^ g *
            (IsLocalRing.maximalIdeal R).matrix ι := by
        rw [Submodule.pow_succ, matrix_jacobson_eq_maximalIdeal']
      _ ≤ ((IsLocalRing.maximalIdeal R) ^ g).matrix ι *
            (IsLocalRing.maximalIdeal R).matrix ι :=
        Ideal.mul_mono_left hrec
      _ ≤ ((IsLocalRing.maximalIdeal R) ^ g * IsLocalRing.maximalIdeal R).matrix ι := by
        rw [Ideal.mul_le]
        intro U hU V hV i j
        rw [Matrix.mul_apply]
        exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_mul (hU i l) (hV l j)
      _ = ((IsLocalRing.maximalIdeal R) ^ (g + 1)).matrix ι := by rw [Submodule.pow_succ]

/-- An element of an ideal whose m-th power vanishes has vanishing m-th power. -/
theorem pow_eq_zero_of_mem_pow {S : Type*} [Ring S] {J : Ideal S} {m : ℕ} (hJ : J ^ m = ⊥)
    {x : S} (hx : x ∈ J) : x ^ m = 0 := by
  have hmem : x ^ m ∈ J ^ m := Ideal.pow_mem_pow hx m
  rwa [hJ, Ideal.mem_bot] at hmem

/-- The quotient map restricted to a corner gives a ring homomorphism from the corner ring to
the corner ring of the image idempotent in the quotient. -/
noncomputable def cornerQuotHom {S : Type*} [Ring S] (J : Ideal S) [J.IsTwoSided] {e : S}
    (he : IsIdempotentElem e) : he.Corner →+* (he.map (Ideal.Quotient.mk J)).Corner where
  toFun b := (he.map (Ideal.Quotient.mk J)).compress b.1
  map_one' := by
    apply Subtype.ext
    simp only [IsIdempotentElem.Corner.val_one, IsIdempotentElem.val_compress]
    have hidem : (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e =
        (Ideal.Quotient.mk J) e := by
      rw [← map_mul, ← map_mul, he.eq, he.eq]
    exact hidem
  map_zero' := by
    apply Subtype.ext
    simp [IsIdempotentElem.Corner.val_zero]
  map_mul' := by
    intro b c
    apply Subtype.ext
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
    have hc : e * c.1 * e = c.1 := corner_absorb he c
    have hpre : e * (b.1 * c.1) * e = (e * b.1 * e) * (e * c.1 * e) := by
      have hb : e * b.1 * e = b.1 := corner_absorb he b
      have hc' : e * c.1 * e = c.1 := hc
      have hbc : e * (b.1 * c.1) * e = b.1 * c.1 := by
        have htmp := corner_absorb he (b * c)
        rwa [IsIdempotentElem.Corner.val_mul] at htmp
      rw [hbc]
      symm
      calc
        (e * b.1 * e) * (e * c.1 * e) = b.1 * (e * c.1 * e) := by rw [hb]
        _ = b.1 * c.1 := by rw [hc']
    calc
      (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) (b.1 * c.1) * (Ideal.Quotient.mk J) e =
          (Ideal.Quotient.mk J) (e * (b.1 * c.1) * e) := by
        simp only [map_mul]
      _ = (Ideal.Quotient.mk J) ((e * b.1 * e) * (e * c.1 * e)) := by rw [hpre]
      _ = (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) b.1 * (Ideal.Quotient.mk J) e *
            ((Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) c.1 * (Ideal.Quotient.mk J) e) := by
        simp only [map_mul]
  map_add' := by
    intro b c
    apply Subtype.ext
    simp only [IsIdempotentElem.Corner.val_add, IsIdempotentElem.val_compress]
    have hpre : e * (b.1 + c.1) * e = e * b.1 * e + e * c.1 * e := by
      rw [mul_add, add_mul]
    calc
      (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) (b.1 + c.1) * (Ideal.Quotient.mk J) e =
          (Ideal.Quotient.mk J) (e * (b.1 + c.1) * e) := by
        simp only [map_mul]
      _ = (Ideal.Quotient.mk J) (e * b.1 * e) + (Ideal.Quotient.mk J) (e * c.1 * e) := by
        rw [hpre, map_add]
      _ = (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) b.1 * (Ideal.Quotient.mk J) e +
            ((Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) c.1 * (Ideal.Quotient.mk J) e) := by
        simp only [map_mul]

/-- The underlying value of the corner quotient homomorphism at a corner element. -/
theorem cornerQuotHom_val {S : Type*} [Ring S] (J : Ideal S) [J.IsTwoSided] {e : S}
    (he : IsIdempotentElem e) (b : he.Corner) :
    (cornerQuotHom J he b).1 =
      (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) b.1 * (Ideal.Quotient.mk J) e := by
  change (((he.map (Ideal.Quotient.mk J)).compress b.1).1) = _
  rw [IsIdempotentElem.val_compress]

/-- A corner element that is a unit in the quotient corner ring is a unit in the corner ring,
when the kernel ideal has vanishing m-th power. -/
theorem isUnit_corner_of_isUnit_quotient {S : Type*} [Ring S] [Finite S] (J : Ideal S)
    [J.IsTwoSided] {m : ℕ} (hJ : J ^ m = ⊥) {e : S} (he : IsIdempotentElem e) (b : he.Corner)
    (hb : IsUnit (cornerQuotHom J he b)) : IsUnit b := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    rw [Submodule.pow_zero, Ideal.one_eq_top] at hJ
    have h10 : (1 : S) = 0 := Ideal.mem_bot.mp (hJ ▸ Submodule.mem_top)
    have hzero : ∀ x : S, x = 0 := fun x => by rw [← mul_one x, h10, mul_zero]
    have hb1 : b = 1 := by
      apply Subtype.ext
      rw [hzero b.1, IsIdempotentElem.Corner.val_one, hzero e]
    exact hb1 ▸ isUnit_one
  · have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨u, hu⟩ := hb
    have hbar1' : cornerQuotHom J he b * (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner) = 1 := by
      rw [← hu]
      exact u.mul_inv
    have hbar2 : (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner) * cornerQuotHom J he b = 1 := by
      rw [← hu]
      exact u.inv_mul
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : he.Corner,
        cornerQuotHom J he c₀ = (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner) := by
      obtain ⟨v, hv⟩ := (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).2
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective v
      refine ⟨he.compress y, ?_⟩
      apply Subtype.ext
      rw [cornerQuotHom_val, IsIdempotentElem.val_compress]
      have hidemq : (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e =
          (Ideal.Quotient.mk J) e := by rw [← map_mul, he.eq]
      have hvc : (Ideal.Quotient.mk J) e * v * (Ideal.Quotient.mk J) e =
          (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 := hv
      have hvc' : (Ideal.Quotient.mk J) e *
          (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 * (Ideal.Quotient.mk J) e =
          (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 := by
        calc
          (Ideal.Quotient.mk J) e *
              (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 * (Ideal.Quotient.mk J) e =
              (Ideal.Quotient.mk J) e * (fun x ↦ (Ideal.Quotient.mk J) e * x *
                (Ideal.Quotient.mk J) e) v * (Ideal.Quotient.mk J) e := by rw [hv]
          _ = ((Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e) * v *
              ((Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e) := by
            change (Ideal.Quotient.mk J) e * ((Ideal.Quotient.mk J) e * v * (Ideal.Quotient.mk J) e) *
                (Ideal.Quotient.mk J) e = _
            simp only [mul_assoc]
          _ = (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 := by
            rw [hidemq]
            exact hv
      have hright : (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 *
          (Ideal.Quotient.mk J) e =
          (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 := by
        calc
          (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 * (Ideal.Quotient.mk J) e =
              ((Ideal.Quotient.mk J) e *
                (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 * (Ideal.Quotient.mk J) e) *
                (Ideal.Quotient.mk J) e := by rw [hvc']
          _ = (Ideal.Quotient.mk J) e *
                (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 *
                ((Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e) := by noncomm_ring
          _ = (Ideal.Quotient.mk J) e *
                (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 * (Ideal.Quotient.mk J) e := by
            rw [hidemq]
          _ = (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 := hvc'
      calc
        (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) (e * y * e) * (Ideal.Quotient.mk J) e =
            (Ideal.Quotient.mk J) e * ((Ideal.Quotient.mk J) e * ((Ideal.Quotient.mk J) y) *
              (Ideal.Quotient.mk J) e) * (Ideal.Quotient.mk J) e := by rw [map_mul, map_mul]
        _ = (Ideal.Quotient.mk J) e * ((Ideal.Quotient.mk J) e * v * (Ideal.Quotient.mk J) e) *
              (Ideal.Quotient.mk J) e := by rw [hy]
        _ = (Ideal.Quotient.mk J) e * (Ideal.Quotient.mk J) e * v * (Ideal.Quotient.mk J) e *
              (Ideal.Quotient.mk J) e := by noncomm_ring
        _ = ((Ideal.Quotient.mk J) e * v * (Ideal.Quotient.mk J) e) * (Ideal.Quotient.mk J) e := by
            rw [hidemq]
        _ = (↑u⁻¹ : (he.map (Ideal.Quotient.mk J)).Corner).1 := by
            rw [hvc]
            exact hright
    set zb : he.Corner := 1 - b * c₀ with hzb
    set zc : he.Corner := 1 - c₀ * b with hzc
    have hmem_of_quot_zero : ∀ z : he.Corner, cornerQuotHom J he z = 0 → z.1 ∈ J := by
      intro z hz
      have hval := congrArg Subtype.val hz
      rw [cornerQuotHom_val] at hval
      simp only [IsIdempotentElem.Corner.val_zero] at hval
      have hmem : (Ideal.Quotient.mk J) (e * z.1 * e) = 0 := by
        rw [map_mul, map_mul]; exact hval
      rw [corner_absorb he z] at hmem
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hmem
    have hzbJ : zb.1 ∈ J := by
      apply hmem_of_quot_zero zb
      rw [hzb]
      simp only [map_sub, map_mul, map_one, hc₀, hbar1', sub_self]
    have hzcJ : zc.1 ∈ J := by
      apply hmem_of_quot_zero zc
      rw [hzc]
      simp only [map_sub, map_mul, map_one, hc₀, hbar2, sub_self]
    have hbunit : IsUnit (1 - zb) :=
      isUnit_one_sub_corner he zb hmpos (pow_eq_zero_of_mem_pow hJ hzbJ)
    have hbeq : b * c₀ = 1 - zb := by rw [hzb, sub_sub_self]
    have : Finite he.Corner := Subtype.finite
    have hfin : IsUnit (b * c₀) := hbeq ▸ hbunit
    exact isUnit_of_mul_isUnit_left hfin

/-- If `x * y = 0` and `y * x = 0` in a semiring, then `(x + y) ^ m = x ^ m + y ^ m` for `m ≥ 1`. -/
theorem add_pow_of_mul_eq_zero' {S : Type*} [Semiring S] {x y : S} (hxy : x * y = 0)
    (hyx : y * x = 0) : ∀ m : ℕ, 1 ≤ m → (x + y) ^ m = x ^ m + y ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := add_pow_of_mul_eq_zero' hxy hyx (m + 1) (by omega)
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    have hxpow_y : x ^ (m + 1) * y = 0 := by
      rw [pow_succ, mul_assoc, hxy, mul_zero]
    have hypow_x : y ^ (m + 1) * x = 0 := by
      rw [pow_succ, mul_assoc, hyx, mul_zero]
    rw [hxpow_y, hypow_x, add_zero, zero_add, ← pow_succ, ← pow_succ]

/-- Schur-complement potent lifting in a corner ring. Let `E` be an idempotent in a finite
ring `S`, `J` an ideal with `J ^ m = ⊥` (`2 ≤ m`), `P₁` a corner element that is a unit in
the corner ring, `N` a corner element with `N * N = 0`, and the Peirce components
`X = E * A * (1 - E)`, `Y = (1 - E) * A * E`, `Z₀ = (1 - E) * A * (1 - E)` lying in `J` and
orthogonal to `N`, with `A = P₁ + N + X + Y + Z₀`. Then `A` is a potent matrix plus a
nilpotent matrix whose `m`-th power vanishes. -/
theorem schur_potent_aux {S : Type*} [Ring S] [Finite S] (J : Ideal S) [J.IsTwoSided]
    {m : ℕ} (hm : 2 ≤ m) (hJ : J ^ m = ⊥) {E : S} (he : IsIdempotentElem E)
    {P₁ N A : S}
    (hP₁E : E * P₁ * E = P₁)
    (hP₁unit : IsUnit (he.compress P₁))
    (hX : E * A * (1 - E) ∈ J) (hY : (1 - E) * A * E ∈ J)
    (hZ : (1 - E) * A * (1 - E) ∈ J)
    (hXN : (E * A * (1 - E)) * N = 0)
    (hNY : N * ((1 - E) * A * E) = 0)
    (hNZ0 : N * ((1 - E) * A * (1 - E)) = 0) (hZ0N : ((1 - E) * A * (1 - E)) * N = 0)
    (hN2 : N * N = 0)
    (hAeq : A = P₁ + N + E * A * (1 - E) + (1 - E) * A * E + (1 - E) * A * (1 - E)) :
    ∃ P' N' : S, IsPotent P' ∧ N' ^ m = 0 ∧ A = P' + N' := by
  classical
  have hE : E * E = E := he.eq
  have hm1 : 1 ≤ m := by omega
  set X : S := E * A * (1 - E) with hXdef
  set Y : S := (1 - E) * A * E with hYdef
  set Z0 : S := (1 - E) * A * (1 - E) with hZdef
  have hXJ : X ∈ J := hX
  have hYJ : Y ∈ J := hY
  have hZJ : Z0 ∈ J := hZ
  have hXN' : X * N = 0 := hXN
  have hNY' : N * Y = 0 := hNY
  have hNZ0' : N * Z0 = 0 := hNZ0
  have hZ0N' : Z0 * N = 0 := hZ0N
  have hAeq' : A = P₁ + N + X + Y + Z0 := hAeq
  -- The inverse of `P₁` in the corner ring, as an element of `S`.
  obtain ⟨u, hu⟩ := hP₁unit
  set c : he.Corner := (↑u⁻¹ : he.Corner) with hcdef
  set Q₁ : S := c.1 with hQ₁def
  have hQE : E * Q₁ * E = Q₁ := corner_absorb he c
  have h1c : he.compress P₁ * c = 1 := by
    rw [← hu]
    exact u.mul_inv
  have h2c : c * he.compress P₁ = 1 := by
    rw [← hu]
    exact u.inv_mul
  have hP₁Q : P₁ * Q₁ = E := by
    have hval := congrArg Subtype.val h1c
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress] at hval
    rwa [hP₁E] at hval
  have hQP₁ : Q₁ * P₁ = E := by
    have hval := congrArg Subtype.val h2c
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress] at hval
    rwa [hP₁E] at hval
  -- Basic idempotent identities.
  have hE1E : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have h1EE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE, sub_self]
  -- Corner absorption.
  have hEP₁ : E * P₁ = P₁ := by
    calc
      E * P₁ = E * (E * P₁ * E) := by rw [hP₁E]
      _ = (E * E) * P₁ * E := by simp only [mul_assoc]
      _ = P₁ := by rw [hE, hP₁E]
  have hP₁E' : P₁ * E = P₁ := by
    calc
      P₁ * E = (E * P₁ * E) * E := by rw [hP₁E]
      _ = E * P₁ * (E * E) := by simp only [mul_assoc]
      _ = P₁ := by rw [hE, hP₁E]
  have hEQ₁ : E * Q₁ = Q₁ := by
    calc
      E * Q₁ = E * (E * Q₁ * E) := by rw [hQE]
      _ = (E * E) * Q₁ * E := by simp only [mul_assoc]
      _ = Q₁ := by rw [hE, hQE]
  have hQ₁E : Q₁ * E = Q₁ := by
    calc
      Q₁ * E = (E * Q₁ * E) * E := by rw [hQE]
      _ = E * Q₁ * (E * E) := by simp only [mul_assoc]
      _ = Q₁ := by rw [hE, hQE]
  -- Position of X and Y relative to E.
  have hXE : X * E = 0 := by
    calc
      X * E = E * A * ((1 - E) * E) := by simp only [hXdef, mul_assoc]
      _ = 0 := by rw [h1EE, mul_zero]
  have hEX : E * X = X := by
    calc
      E * X = (E * E) * A * (1 - E) := by simp only [hXdef, mul_assoc]
      _ = X := by rw [hE]
  have hYE : Y * E = Y := by
    calc
      Y * E = (1 - E) * A * (E * E) := by simp only [hYdef, mul_assoc]
      _ = Y := by rw [hE]
  have hEY : E * Y = 0 := by
    calc
      E * Y = (E * (1 - E)) * A * E := by simp only [hYdef, mul_assoc]
      _ = 0 := by rw [hE1E, zero_mul, zero_mul]
  -- Membership and nilpotency facts.
  have hYXmem : Y * Q₁ * X ∈ J := by
    have h1 : Y * Q₁ ∈ J := Ideal.IsTwoSided.mul_mem_of_left Q₁ hYJ
    exact Ideal.IsTwoSided.mul_mem_of_left X h1
  set Z : S := Z0 - Y * Q₁ * X with hZdef2
  have hZmem : Z ∈ J := sub_mem hZJ hYXmem
  have hZm : Z ^ m = 0 := pow_eq_zero_of_mem_pow hJ hZmem
  have hNYX : N * (Y * Q₁ * X) = 0 := by
    calc
      N * (Y * Q₁ * X) = (N * Y) * Q₁ * X := by simp only [mul_assoc]
      _ = 0 := by rw [hNY', zero_mul, zero_mul]
  have hYXN : (Y * Q₁ * X) * N = 0 := by
    calc
      (Y * Q₁ * X) * N = Y * Q₁ * (X * N) := by simp only [mul_assoc]
      _ = 0 := by rw [hXN', mul_zero]
  have hNZ : N * Z = 0 := by
    show N * (Z0 - Y * Q₁ * X) = 0
    rw [mul_sub, hNZ0', hNYX, sub_zero]
  have hZN : Z * N = 0 := by
    show (Z0 - Y * Q₁ * X) * N = 0
    rw [sub_mul, hZ0N', hYXN, sub_zero]
  have hNm : N ^ m = 0 := pow_eq_zero_of_le hm (by rw [pow_two]; exact hN2)
  have hN'm : (N + Z) ^ m = 0 := by
    rw [add_pow_of_mul_eq_zero' hNZ hZN m hm1, hNm, hZm, add_zero]
  have hAfinal : A = (P₁ + X + Y + Y * Q₁ * X) + (N + Z) := by
    rw [hAeq', hZdef2]
    abel
  -- The Schur complement potent element.
  set P' : S := P₁ + X + Y + Y * Q₁ * X with hP'def
  set L : S := E + Y * Q₁ with hLdef
  set R' : S := E + Q₁ * X with hR'def
  set w : S := Q₁ * X * Y * Q₁ with hWdef
  have hLP₁ : L * P₁ = P₁ + Y := by
    calc
      L * P₁ = E * P₁ + Y * Q₁ * P₁ := by rw [hLdef, add_mul]
      _ = P₁ + Y * (Q₁ * P₁) := by rw [hEP₁]; simp only [mul_assoc]
      _ = P₁ + Y := by rw [hQP₁, hYE]
  have hP'fact : (P₁ + Y) * R' = P' := by
    calc
      (P₁ + Y) * R' = P₁ * E + P₁ * (Q₁ * X) + (Y * E + Y * (Q₁ * X)) := by
        rw [hR'def, add_mul, mul_add, mul_add]
      _ = P₁ + E * X + (Y + Y * Q₁ * X) := by
        rw [hP₁E', hYE, ← mul_assoc P₁ Q₁ X, hP₁Q, ← mul_assoc Y Q₁ X]
      _ = P' := by rw [hEX, hP'def]; abel
  have hLP₁R : L * P₁ * R' = P' := by rw [hLP₁, hP'fact]
  have hR'L : R' * L = E + w := by
    have hEYQ : E * (Y * Q₁) = 0 := by rw [← mul_assoc, hEY, zero_mul]
    have hQXE : (Q₁ * X) * E = 0 := by rw [mul_assoc, hXE, mul_zero]
    calc
      R' * L = (E * E + E * (Y * Q₁)) + ((Q₁ * X) * E + (Q₁ * X) * (Y * Q₁)) := by
        rw [hR'def, hLdef, add_mul, mul_add, mul_add]
      _ = E + w := by
        rw [hE, hEYQ, hQXE, hWdef]
        simp only [mul_assoc, add_zero, zero_add]
  have hwJ : w ∈ J := by
    have h1 : Q₁ * X ∈ J := Ideal.mul_mem_left J Q₁ hXJ
    have h2 : Q₁ * X * Y ∈ J := Ideal.IsTwoSided.mul_mem_of_left Y h1
    have h3 : Q₁ * X * Y * Q₁ ∈ J := Ideal.IsTwoSided.mul_mem_of_left Q₁ h2
    exact h3
  have hwm : w ^ m = 0 := pow_eq_zero_of_mem_pow hJ hwJ
  have hEw : E * w = w := by
    calc
      E * w = (E * Q₁) * X * Y * Q₁ := by rw [hWdef]; simp only [mul_assoc]
      _ = w := by rw [hEQ₁]
  have hwE : w * E = w := by
    calc
      w * E = Q₁ * X * Y * (Q₁ * E) := by rw [hWdef]; simp only [mul_assoc]
      _ = w := by rw [hQ₁E]
  have hwcorner : E * w * E = w := by rw [hEw, hwE]
  have hcompEq : he.compress (E + w) = 1 - he.compress (-w) := by
    apply Subtype.ext
    simp only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_sub,
      IsIdempotentElem.Corner.val_one]
    have hneg : E * (-w) * E = -(E * w * E) := by rw [mul_neg, neg_mul]
    rw [hneg, hwcorner, sub_neg_eq_add]
    calc
      E * (E + w) * E = E + E * w * E := by rw [mul_add, add_mul, hE, hE]
      _ = E + w := by rw [hwcorner]
  have hunitEw : IsUnit (he.compress (E + w)) := by
    rw [hcompEq]
    apply isUnit_one_sub_corner he (he.compress (-w)) hm1
    have hvalneg : (he.compress (-w)).1 = -w := by
      rw [IsIdempotentElem.val_compress]
      calc
        E * (-w) * E = -(E * w * E) := by rw [mul_neg, neg_mul]
        _ = -w := by rw [hwcorner]
    rw [hvalneg, neg_pow, hwm, mul_zero]
  -- Finite order of `U = P₁ * (E + w)` in the corner ring.
  set U : S := P₁ * (E + w) with hUdef
  haveI : Finite he.Corner := Subtype.finite
  have hUcunit : IsUnit (he.compress P₁ * he.compress (E + w)) := IsUnit.mul ⟨u, hu⟩ hunitEw
  obtain ⟨t, ht2, ht1, -⟩ := exists_pow_eq_one_of_isUnit_of_finite hUcunit
  set d : ℕ := t - 1 with hddef
  have hd1 : 1 ≤ d := by omega
  have hUd : U ^ d = E := by
    have hval := congrArg Subtype.val ht1
    rw [corner_val_pow he _ hd1] at hval
    simp only [IsIdempotentElem.Corner.val_one] at hval
    have hEwE : E * (E + w) * E = E + w := by
      rw [mul_add, add_mul, hE, hE, hwcorner]
    have hUcval : (he.compress P₁ * he.compress (E + w)).1 = U := by
      rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
        IsIdempotentElem.val_compress, hP₁E, hEwE]
    rwa [hUcval] at hval
  -- Potency induction.
  have hLE : L * E = L := by
    calc
      L * E = E * E + Y * (Q₁ * E) := by rw [hLdef, add_mul]; simp only [mul_assoc]
      _ = L := by rw [hE, hQ₁E]
  have hstep : ∀ j : ℕ, (L * U ^ j * P₁ * R') * (L * P₁ * R') = L * U ^ (j + 1) * P₁ * R' := by
    intro j
    have hmid : P₁ * R' * (L * P₁) = U * P₁ := by
      calc
        P₁ * R' * (L * P₁) = P₁ * (R' * L) * P₁ := by simp only [mul_assoc]
        _ = P₁ * (E + w) * P₁ := by rw [hR'L]
        _ = U * P₁ := rfl
    calc
      (L * U ^ j * P₁ * R') * (L * P₁ * R') = L * U ^ j * (P₁ * R' * (L * P₁)) * R' := by
        simp only [mul_assoc]
      _ = L * U ^ j * (U * P₁) * R' := by rw [hmid]
      _ = L * (U ^ j * U) * P₁ * R' := by simp only [mul_assoc]
      _ = L * U ^ (j + 1) * P₁ * R' := by rw [pow_succ]
  have hpow : ∀ j : ℕ, P' ^ (j + 1) = L * U ^ j * P₁ * R' := by
    intro j
    induction j with
    | zero =>
      rw [pow_one, pow_zero, mul_one]
      exact hLP₁R.symm
    | succ j ih =>
      rw [pow_succ, ih, ← hLP₁R]
      exact hstep j
  have hfin : P' ^ (d + 1) = P' := by
    rw [hpow d, hUd, hLE]
    exact hLP₁R
  exact ⟨P', N + Z, ⟨d + 1, by omega, hfin⟩, hN'm, hAfinal⟩

/-- Over a finite commutative local ring whose maximal ideal satisfies `M ^ m = ⊥` (with
`2 ≤ m`), every square matrix is potent plus nilpotent of order at most `m`. -/
theorem isPotentAddNilpotentOrderLE_matrix_of_isLocalRing_pow {R ι : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 2 ≤ m)
    (hM : IsLocalRing.maximalIdeal R ^ m = ⊥) (A : Matrix ι ι R) :
    IsPotentAddNilpotentOrderLE m A := by
  classical
  let S := Matrix ι ι R
  let I := IsLocalRing.maximalIdeal R
  let J := Ring.jacobson S
  have hJm : J ^ m = ⊥ := by
    have hle : J ^ m ≤ ((IsLocalRing.maximalIdeal R) ^ m).matrix ι :=
      matrix_jacobson_pow_le m
    rw [hM, Ideal.matrix_bot] at hle
    exact le_antisymm hle bot_le
  have hJnil : IsNilpotent J := ⟨m, hJm⟩
  let eqv : S ⧸ J ≃+* Matrix ι ι (R ⧸ I) := localMatrixQuotJacobsonEquiv'
  have : Finite (R ⧸ I) := Quotient.finite _
  let _ := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  let Abar_mat : Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix A
  obtain ⟨k, Ptilde, Ntilde, hk, hsum_tilde, hN_tilde, hP_tilde, hE_tilde, hPE_tilde,
    hEP_tilde, hEN_tilde, hNE_tilde⟩ :=
    exists_potent_sqZero_decomp_of_finite_field Abar_mat
  have hreg_tilde : IsVonNeumannRegularElem Ntilde :=
    isVonNeumannRegularElem_matrix_of_field Ntilde
  let Phat : S ⧸ J := eqv.symm Ptilde
  let Nhat : S ⧸ J := eqv.symm Ntilde
  let Ehat : S ⧸ J := Phat ^ (k - 1)
  have hAbar_eq : Ideal.Quotient.mk J A = Phat + Nhat := by
    have heqvA : eqv (Ideal.Quotient.mk J A) = Abar_mat := localMatrixQuotJacobsonEquiv'_mk A
    calc
      Ideal.Quotient.mk J A = eqv.symm Abar_mat := by rw [← heqvA, eqv.symm_apply_apply]
      _ = Phat + Nhat := by rw [hsum_tilde, map_add]
  have hNhat_sq : IsSquareZero Nhat := by
    rw [isSquareZero_iff, ← map_pow, hN_tilde, map_zero]
  have hehat : IsIdempotentElem Ehat := by
    change IsIdempotentElem (eqv.symm Ptilde ^ (k - 1))
    rw [← map_pow]
    exact hE_tilde.map eqv.symm
  have hPEhat : Phat * Ehat = Phat := by
    change eqv.symm Ptilde * eqv.symm Ptilde ^ (k - 1) = eqv.symm Ptilde
    rw [← map_pow, ← map_mul, hPE_tilde]
  have hEPhat : Ehat * Phat = Phat := by
    change eqv.symm Ptilde ^ (k - 1) * eqv.symm Ptilde = eqv.symm Ptilde
    rw [← map_pow, ← map_mul, hEP_tilde]
  have hENhat : Ehat * Nhat = Nhat := by
    change eqv.symm Ptilde ^ (k - 1) * eqv.symm Ntilde = eqv.symm Ntilde
    rw [← map_pow, ← map_mul, hEN_tilde]
  have hNEhat : Nhat * Ehat = Nhat := by
    change eqv.symm Ntilde * eqv.symm Ptilde ^ (k - 1) = eqv.symm Ntilde
    rw [← map_pow, ← map_mul, hNE_tilde]
  have hreg_Nhat : IsVonNeumannRegularElem Nhat :=
    eqv.symm.isVonNeumannRegularElem_iff.mpr hreg_tilde
  obtain ⟨E, he, hmkE⟩ := exists_isIdempotentElem_mk_eq_of_isNilpotent J hJnil hehat
  -- Lift `Nhat` inside the corner ring `he.Corner`, then take its underlying value.
  set barE : IsIdempotentElem ((Ideal.Quotient.mk J) E) := he.map (Ideal.Quotient.mk J) with hbarEdef
  set barN : barE.Corner := barE.compress Nhat with hbarNdef
  have hbarNval : barN.1 = Nhat := by
    rw [hbarNdef, IsIdempotentElem.val_compress, hmkE, hENhat, hNEhat]
  have hbarN_sq : IsSquareZero barN := by
    rw [isSquareZero_iff]
    apply Subtype.ext
    rw [corner_val_pow barE barN (by omega), hbarNval, hNhat_sq.eq,
      IsIdempotentElem.Corner.val_zero]
  have hbarN_reg : IsVonNeumannRegularElem barN := by
    obtain ⟨B, hB⟩ := hreg_Nhat
    refine ⟨barE.compress (Ehat * B * Ehat), ?_⟩
    rw [isInnerInverse_iff]
    apply Subtype.ext
    have hB'abs : (Ideal.Quotient.mk J) E * (Ehat * B * Ehat) * (Ideal.Quotient.mk J) E =
        Ehat * B * Ehat := by
      rw [hmkE]
      calc
        Ehat * (Ehat * B * Ehat) * Ehat = (Ehat * Ehat) * B * (Ehat * Ehat) := by
          simp only [mul_assoc]
        _ = Ehat * B * Ehat := by rw [hehat.eq]
    have hB' : Nhat * B * Nhat = Nhat := isInnerInverse_iff.mp hB
    calc
      (barN * barE.compress (Ehat * B * Ehat) * barN).1 =
          Nhat * (Ehat * B * Ehat) * Nhat := by
        simp only [IsIdempotentElem.Corner.val_mul, hbarNval,
          IsIdempotentElem.val_compress, hB'abs]
      _ = Nhat * B * Nhat := by
        calc
          Nhat * (Ehat * B * Ehat) * Nhat = (Nhat * Ehat) * B * (Ehat * Nhat) := by
            simp only [mul_assoc]
          _ = Nhat * B * Nhat := by rw [hNEhat, hENhat]
      _ = Nhat := hB'
      _ = barN.1 := hbarNval.symm
  have hsurj : Function.Surjective (cornerQuotHom J he) := by
    intro cbar
    obtain ⟨v, hv⟩ := cbar.2
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨he.compress y, ?_⟩
    apply Subtype.ext
    have hidem : (Ideal.Quotient.mk J) E * (Ideal.Quotient.mk J) E =
        (Ideal.Quotient.mk J) E := by rw [← map_mul, he.eq]
    calc
      (cornerQuotHom J he (he.compress y)).1 =
          (Ideal.Quotient.mk J) E * (Ideal.Quotient.mk J) (E * y * E) *
            (Ideal.Quotient.mk J) E := by
        rw [cornerQuotHom_val, IsIdempotentElem.val_compress]
      _ = (Ideal.Quotient.mk J) E * ((Ideal.Quotient.mk J) y) * (Ideal.Quotient.mk J) E := by
        rw [map_mul, map_mul]
        calc
          (Ideal.Quotient.mk J) E * ((Ideal.Quotient.mk J) E * (Ideal.Quotient.mk J) y *
              (Ideal.Quotient.mk J) E) * (Ideal.Quotient.mk J) E =
              ((Ideal.Quotient.mk J) E * (Ideal.Quotient.mk J) E) * (Ideal.Quotient.mk J) y *
              ((Ideal.Quotient.mk J) E * (Ideal.Quotient.mk J) E) := by simp only [mul_assoc]
          _ = (Ideal.Quotient.mk J) E * ((Ideal.Quotient.mk J) y) * (Ideal.Quotient.mk J) E := by
            rw [hidem]
      _ = cbar.1 := by
        rw [hy]
        exact hv
  set Ī : Ideal he.Corner := RingHom.ker (cornerQuotHom J he) with hĪdef
  have hĪnil : ∀ x ∈ Ī, IsNilpotent x := by
    intro x hx
    have hx0 : cornerQuotHom J he x = 0 := hx
    have hxval : (Ideal.Quotient.mk J) x.1 = 0 := by
      have h1 := congrArg Subtype.val hx0
      rw [cornerQuotHom_val] at h1
      simp only [IsIdempotentElem.Corner.val_zero] at h1
      have h2 : (Ideal.Quotient.mk J) (E * x.1 * E) = 0 := by
        rw [map_mul, map_mul]; exact h1
      rwa [corner_absorb he x] at h2
    refine ⟨m, ?_⟩
    apply Subtype.ext
    rw [corner_val_pow he x (by omega), IsIdempotentElem.Corner.val_zero]
    exact pow_eq_zero_of_mem_pow hJm ((Ideal.Quotient.eq_zero_iff_mem).mp hxval)
  let eC : he.Corner ⧸ Ī ≃+* barE.Corner :=
    RingHom.quotientKerEquivOfSurjective hsurj
  set barNbar : he.Corner ⧸ Ī := eC.symm barN with hbarNbardef
  have heCbar : eC barNbar = barN := eC.apply_symm_apply barN
  have hbarNbar_sq : IsSquareZero barNbar := by
    rw [isSquareZero_iff]
    apply eC.injective
    rw [map_pow, heCbar, hbarN_sq.eq, map_zero]
  have hbarNbar_reg : IsVonNeumannRegularElem barNbar := by
    rw [← eC.isVonNeumannRegularElem_iff, heCbar]
    exact hbarN_reg
  obtain ⟨n, hn_sq, hmk_n⟩ :=
    exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem_of_isNil Ī hĪnil hbarNbar_sq
      hbarNbar_reg
  set N : S := n.1 with hNdef
  have hN2 : N * N = 0 := by
    have hval := congrArg Subtype.val hn_sq.eq
    rw [corner_val_pow he n (by omega), IsIdempotentElem.Corner.val_zero] at hval
    rw [hNdef, ← pow_two]
    exact hval
  have hNcorner : E * N * E = N := corner_absorb he n
  have hEN : E * N = N := by
    calc
      E * N = E * (E * N * E) := by rw [hNcorner]
      _ = (E * E) * N * E := by simp only [mul_assoc]
      _ = N := by rw [he.eq, hNcorner]
  have hNE : N * E = N := by
    calc
      N * E = (E * N * E) * E := by rw [hNcorner]
      _ = E * N * (E * E) := by simp only [mul_assoc]
      _ = N := by rw [he.eq, hNcorner]
  have hmkN : Ideal.Quotient.mk J N = Nhat := by
    have h1 : cornerQuotHom J he n = barN := by
      have h2 := congrArg eC hmk_n
      rw [heCbar] at h2
      have h3 : eC (Ideal.Quotient.mk Ī n) = cornerQuotHom J he n := rfl
      rw [h3] at h2
      exact h2
    have hval := congrArg Subtype.val h1
    rw [cornerQuotHom_val, hbarNval] at hval
    have h3 : (Ideal.Quotient.mk J) (E * N * E) = Nhat := by
      rw [map_mul, map_mul]; exact hval
    rwa [hNcorner] at h3
  -- The corner component `P₁ = E * A * E - N` and its unit property in the corner.
  set P₁ : S := E * A * E - N with hP₁def
  have hP₁corner : E * P₁ * E = P₁ := by
    have h1 : E * (E * A * E) * E = E * A * E := by
      calc
        E * (E * A * E) * E = (E * E) * A * (E * E) := by simp only [mul_assoc]
        _ = E * A * E := by rw [he.eq]
    calc
      E * P₁ * E = E * (E * A * E) * E - E * N * E := by
        rw [hP₁def, mul_sub, sub_mul]
      _ = P₁ := by rw [h1, hNcorner, hP₁def]
  have hmkP₁ : Ideal.Quotient.mk J P₁ = Phat := by
    have hmkEAE : Ideal.Quotient.mk J (E * A * E) = Phat + Nhat := by
      calc
        Ideal.Quotient.mk J (E * A * E) = Ehat * (Phat + Nhat) * Ehat := by
          simp only [map_mul, hmkE, hAbar_eq]
        _ = Phat + Nhat := by
          rw [mul_add, add_mul, hEPhat, hENhat, hPEhat, hNEhat]
    rw [hP₁def, map_sub, hmkEAE, hmkN, add_sub_cancel_right]
  have hP₁unit : IsUnit (he.compress P₁) := by
    apply isUnit_corner_of_isUnit_quotient J hJm he (he.compress P₁)
    have hpeq : cornerQuotHom J he (he.compress P₁) = barE.compress Phat := by
      apply Subtype.ext
      rw [cornerQuotHom_val, IsIdempotentElem.val_compress, hP₁corner, hmkP₁]
      simp only [IsIdempotentElem.val_compress]
    rw [hpeq]
    have hmulE : ∀ x y : S ⧸ J, (Ehat * x * Ehat) * (Ehat * y * Ehat) =
        Ehat * x * Ehat * y * Ehat := by
      intro x y
      calc
        (Ehat * x * Ehat) * (Ehat * y * Ehat) = Ehat * x * (Ehat * Ehat) * y * Ehat := by
          simp only [mul_assoc]
        _ = Ehat * x * Ehat * y * Ehat := by rw [hehat.eq]
    have hk1 : (k - 2) + 1 = k - 1 := by omega
    refine isUnit_iff_exists.mpr ⟨barE.compress (Phat ^ (k - 2)), ?_, ?_⟩
    · apply Subtype.ext
      rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
        IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one, hmkE]
      calc
        Ehat * Phat * Ehat * (Ehat * Phat ^ (k - 2) * Ehat) =
            Ehat * Phat * Ehat * Phat ^ (k - 2) * Ehat := hmulE Phat (Phat ^ (k - 2))
        _ = Phat * Phat ^ (k - 2) * Ehat := by rw [hEPhat, hPEhat]
        _ = Ehat := by
          rw [← pow_succ', hk1]
          exact hehat.eq
    · apply Subtype.ext
      rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
        IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one, hmkE]
      calc
        Ehat * Phat ^ (k - 2) * Ehat * (Ehat * Phat * Ehat) =
            Ehat * Phat ^ (k - 2) * Ehat * Phat * Ehat := hmulE (Phat ^ (k - 2)) Phat
        _ = Ehat * Phat ^ (k - 2) * Phat * Ehat := by
          calc
            Ehat * Phat ^ (k - 2) * Ehat * Phat * Ehat =
                Ehat * Phat ^ (k - 2) * (Ehat * Phat) * Ehat := by simp only [mul_assoc]
            _ = Ehat * Phat ^ (k - 2) * Phat * Ehat := by rw [hEPhat]
        _ = Ehat * (Phat ^ (k - 2) * Phat) * Ehat := by
          rw [mul_assoc Ehat (Phat ^ (k - 2)) Phat]
        _ = Ehat := by
          have hpow : Phat ^ (k - 2) * Phat = Phat ^ (k - 1) := by
            rw [← pow_succ, hk1]
          calc
            Ehat * (Phat ^ (k - 2) * Phat) * Ehat = Ehat * Phat ^ (k - 1) * Ehat := by
              rw [hpow]
            _ = Ehat * Ehat * Ehat := rfl
            _ = Ehat := by rw [hehat.eq, hehat.eq]
  -- Peirce component membership and orthogonality hypotheses for the Schur theorem.
  have hEsum1 : Ehat * (Phat + Nhat) = Phat + Nhat := by
    rw [mul_add, hEPhat, hENhat]
  have hEsum2 : (Phat + Nhat) * Ehat = Phat + Nhat := by
    rw [add_mul, hPEhat, hNEhat]
  have hXJ : E * A * (1 - E) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, map_sub, map_one, hmkE,
      hAbar_eq, mul_sub, mul_one, hEsum1, hEsum2, sub_self]
  have hYJ : (1 - E) * A * E ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, map_sub, map_one, hmkE,
      hAbar_eq, sub_mul, sub_mul, one_mul, hEsum1, hEsum2, sub_self]
  have hZJ : (1 - E) * A * (1 - E) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, map_sub, map_one, hmkE,
      hAbar_eq, sub_mul, sub_mul, one_mul, hEsum1, mul_sub, mul_one, hEsum2, sub_self]
  have hXN : (E * A * (1 - E)) * N = 0 := by
    have h1EN : (1 - E) * N = 0 := by rw [sub_mul, one_mul, hEN, sub_self]
    calc
      (E * A * (1 - E)) * N = E * A * ((1 - E) * N) := by simp only [mul_assoc]
      _ = 0 := by rw [h1EN, mul_zero]
  have hNY : N * ((1 - E) * A * E) = 0 := by
    calc
      N * ((1 - E) * A * E) = (N * (1 - E)) * A * E := by simp only [mul_assoc]
      _ = 0 := by
        have hN1E : N * (1 - E) = 0 := by
          rw [mul_sub, mul_one, hNE, sub_self]
        rw [hN1E, zero_mul, zero_mul]
  have hNZ0 : N * ((1 - E) * A * (1 - E)) = 0 := by
    calc
      N * ((1 - E) * A * (1 - E)) = (N * (1 - E)) * A * (1 - E) := by simp only [mul_assoc]
      _ = 0 := by
        have hN1E : N * (1 - E) = 0 := by
          rw [mul_sub, mul_one, hNE, sub_self]
        rw [hN1E, zero_mul, zero_mul]
  have hZ0N : ((1 - E) * A * (1 - E)) * N = 0 := by
    calc
      ((1 - E) * A * (1 - E)) * N = (1 - E) * A * ((1 - E) * N) := by simp only [mul_assoc]
      _ = 0 := by
        have h1EN : (1 - E) * N = 0 := by
          rw [sub_mul, one_mul, hEN, sub_self]
        rw [h1EN, mul_zero]
  have hAeq : A = P₁ + N + E * A * (1 - E) + (1 - E) * A * E + (1 - E) * A * (1 - E) := by
    have hpeirce : E * A * E + E * A * (1 - E) + (1 - E) * A * E +
        (1 - E) * A * (1 - E) = A := by noncomm_ring
    calc
      A = E * A * E + E * A * (1 - E) + (1 - E) * A * E + (1 - E) * A * (1 - E) := by
        rw [hpeirce]
      _ = P₁ + N + E * A * (1 - E) + (1 - E) * A * E + (1 - E) * A * (1 - E) := by
        rw [hP₁def]
        abel
  exact schur_potent_aux J hm hJm he hP₁corner hP₁unit hXJ hYJ hZJ hXN hNY hNZ0 hZ0N hN2
    hAeq

end PotentNilp
