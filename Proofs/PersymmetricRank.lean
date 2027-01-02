import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Exact count of full-rank m-times persymmetric matrices over finite fields

This file proves the conjecture of Jorgen Cherly, *On a conjecture concerning the fraction of
invertible m-times persymmetric matrices over F_2*, arXiv:1008.4048 (2010), eq. (2.1), in full
generality over every finite field `F` of cardinality `q`.

For positive integers `s 0, ..., s (m - 1)` with `δ = ∑ i, s i ≤ k`, an `m`-times
persymmetric (stacked Hankel) `δ × k` matrix over `F` stacks `m` Hankel blocks of sizes
`s i × k`, determined by `a i : Fin (s i + k - 1) → F`. We prove:

1. The number of such matrices of full row rank `δ` is
   `q ^ (δ - m) * ∏ j ∈ Finset.Icc 1 m, (q ^ k - q ^ (δ - j))`.
2. The full-rank fraction is `∏ j ∈ Finset.Icc 1 m, (1 - ((q : ℚ) ^ (k - δ + j))⁻¹)`,
   depending only on `m` and the column surplus `k - δ`.
3. When `δ = k`, the fraction of invertible `m`-times persymmetric `k × k` matrices is
   `∏ j ∈ Finset.Icc 1 m, (1 - ((q : ℚ) ^ j)⁻¹)`, specializing to Cherly's formula over `ZMod 2`.
-/

open Finset Matrix

namespace PersymmetricRank

/-! ### Part 1: Stacked Hankel (m-times persymmetric) matrices -/

/-- Parameter tuple for a stacked Hankel (persymmetric) matrix with block index `ι`,
block heights `s : ι → ℕ`, and `k` columns. -/
abbrev PersymmetricParam (F : Type*) {ι : Type*} (s : ι → ℕ) (k : ℕ) : Type _ :=
  ∀ i : ι, Fin (s i + k - 1) → F

/-- The stacked Hankel matrix associated to parameter tuple `a`, indexed by
`(i : ι) × Fin (s i)` rows and `Fin k` columns. -/
def persymmetricMatrix {F : Type*} {ι : Type*} {s : ι → ℕ} {k : ℕ}
    (a : PersymmetricParam F s k) : Matrix ((i : ι) × Fin (s i)) (Fin k) F :=
  fun p c => a p.1 ⟨p.2.val + c.val, by have := p.2.isLt; have := c.isLt; omega⟩

/-- The same `m`-times persymmetric matrix with rows reindexed by `Fin (∑ i, s i)`. -/
def persymmetricFinMatrix {F : Type*} {m : ℕ} {s : Fin m → ℕ} {k : ℕ}
    (a : PersymmetricParam F s k) : Matrix (Fin (∑ i, s i)) (Fin k) F :=
  (persymmetricMatrix a).submatrix finSigmaFinEquiv.symm (Equiv.refl _)

/-- The square `k × k` `m`-times persymmetric matrix when `∑ i, s i = k`. -/
def persymmetricSquareMatrix {F : Type*} {m : ℕ} {s : Fin m → ℕ} {k : ℕ}
    (a : PersymmetricParam F s k) (hδ : ∑ i, s i = k) : Matrix (Fin k) (Fin k) F :=
  (persymmetricFinMatrix a).submatrix (finCongr hδ.symm) (Equiv.refl _)

/-- Distinct parameter tuples yield distinct stacked Hankel matrices when all `s i ≥ 1`
and `k ≥ 1`. -/
theorem persymmetricMatrix_injective {F : Type*} {ι : Type*} {s : ι → ℕ} {k : ℕ}
    (hs : ∀ i, 1 ≤ s i) (hk : 1 ≤ k) :
    Function.Injective (@persymmetricMatrix F ι s k) := by
  intro a b hab
  funext i t
  by_cases ht : t.val < k
  · have h := congrFun (congrFun hab ⟨i, ⟨0, hs i⟩⟩) ⟨t.val, ht⟩
    simpa [persymmetricMatrix] using h
  · have hr : t.val - (k - 1) < s i := by have := t.isLt; omega
    have h := congrFun (congrFun hab ⟨i, ⟨t.val - (k - 1), hr⟩⟩) ⟨k - 1, by omega⟩
    have heq : (⟨t.val - (k - 1) + (k - 1), by omega⟩ : Fin (s i + k - 1)) = t := by
      ext; dsimp; omega
    simpa [persymmetricMatrix, heq] using h

theorem persymmetricFinMatrix_injective {F : Type*} {m : ℕ} {s : Fin m → ℕ} {k : ℕ}
    (hs : ∀ i, 1 ≤ s i) (hk : 1 ≤ k) :
    Function.Injective (@persymmetricFinMatrix F m s k) := by
  intro a b hab
  apply persymmetricMatrix_injective hs hk
  ext p c
  have h := congrFun (congrFun hab (finSigmaFinEquiv p)) c
  simpa [persymmetricFinMatrix] using h

theorem persymmetricSquareMatrix_injective {F : Type*} {m : ℕ} {s : Fin m → ℕ} {k : ℕ}
    (hs : ∀ i, 1 ≤ s i) (hk : 1 ≤ k) (hδ : ∑ i, s i = k) :
    Function.Injective (fun a : PersymmetricParam F s k => persymmetricSquareMatrix a hδ) := by
  intro a b hab
  apply persymmetricFinMatrix_injective hs hk
  ext r c
  have h := congrFun (congrFun hab (finCongr hδ r)) c
  simpa [persymmetricSquareMatrix] using h

lemma persymmetricFinMatrix_rank {F : Type*} [Field F] {m : ℕ} {s : Fin m → ℕ} {k : ℕ}
    (a : PersymmetricParam F s k) :
    (persymmetricFinMatrix a).rank = (persymmetricMatrix a).rank :=
  Matrix.rank_submatrix _ finSigmaFinEquiv.symm (Equiv.refl _)

lemma rank_eq_sum_iff_linearIndependent_row {F : Type*} [Field F] {m : ℕ} {s : Fin m → ℕ}
    {k : ℕ} (a : PersymmetricParam F s k) :
    (persymmetricMatrix a).rank = ∑ i, s i ↔ LinearIndependent F (persymmetricMatrix a).row := by
  have hcard : Fintype.card ((i : Fin m) × Fin (s i)) = ∑ i, s i := by
    simp [Fintype.card_sigma]
  rw [Matrix.rank_eq_finrank_span_row, ← hcard, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, eq_comm]

lemma persymmetricSquareMatrix_isUnit_iff {F : Type*} [Field F] {m : ℕ} {s : Fin m → ℕ} {k : ℕ}
    (a : PersymmetricParam F s k) (hδ : ∑ i, s i = k) :
    IsUnit (persymmetricSquareMatrix a hδ) ↔ (persymmetricMatrix a).rank = ∑ i, s i := by
  rw [← Matrix.linearIndependent_row_iff_isUnit]
  have hcard : Fintype.card (Fin k) = ∑ i, s i := by simp [hδ]
  have hrank : (persymmetricSquareMatrix a hδ).rank = (persymmetricMatrix a).rank := by
    rw [persymmetricSquareMatrix, Matrix.rank_submatrix, persymmetricFinMatrix_rank]
  rw [← hrank, Matrix.rank_eq_finrank_span_row, ← hcard,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

/-- Parameter tuples whose stacked Hankel matrix has linearly independent rows. -/
abbrev FullRankParam (F : Type*) [Field F] {ι : Type*} (s : ι → ℕ) (k : ℕ) : Type _ :=
  { a : PersymmetricParam F s k // LinearIndependent F (persymmetricMatrix a).row }

/-! ### Part 2: Field-extension action on the dual space -/

section FieldExtension

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Action of `x : K` on an `F`-linear functional `f : K →ₗ[F] F` by pre-multiplying by `x`. -/
def mulAct (x : K) (f : K →ₗ[F] F) : K →ₗ[F] F :=
  f.comp (LinearMap.mulLeft F x)

@[simp]
lemma mulAct_apply (x : K) (f : K →ₗ[F] F) (y : K) : mulAct x f y = f (x * y) := rfl

lemma mulAct_one (f : K →ₗ[F] F) : mulAct (1 : K) f = f := by
  ext y; simp

lemma mulAct_mul (x y : K) (f : K →ₗ[F] F) : mulAct (x * y) f = mulAct x (mulAct y f) := by
  ext z; simp only [mulAct_apply]; congr 1; ring

lemma mulAct_comm (x y : K) (f : K →ₗ[F] F) : mulAct x (mulAct y f) = mulAct y (mulAct x f) := by
  rw [← mulAct_mul, ← mulAct_mul, mul_comm]

/-- Multiplication action by a unit `u : Kˣ` is an `F`-linear automorphism of `K →ₗ[F] F`. -/
def mulActLinearEquiv (u : Kˣ) : (K →ₗ[F] F) ≃ₗ[F] (K →ₗ[F] F) where
  toFun := mulAct (u : K)
  invFun := mulAct (u⁻¹ : K)
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp
  left_inv f := by ext y; simp
  right_inv f := by ext y; simp

lemma mulAct_inj_of_ne_zero {τ : K →ₗ[F] F} (hτ : τ ≠ 0) :
    Function.Injective (fun u : Kˣ => mulAct (u : K) τ) := by
  intro u₁ u₂ h
  by_contra hne
  have hdiff : (u₁ : K) - (u₂ : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply hτ
  ext z
  have hz := LinearMap.congr_fun h (((u₁ : K) - (u₂ : K))⁻¹ * z)
  simp only [mulAct_apply] at hz
  have hsub : τ (((u₁ : K) - (u₂ : K)) * (((u₁ : K) - (u₂ : K))⁻¹ * z)) = 0 := by
    rw [sub_mul, map_sub, hz, sub_self]
  simpa [mul_inv_cancel_left₀ hdiff] using hsub

lemma mulAct_ne_zero_of_unit (u : Kˣ) {τ : K →ₗ[F] F} (hτ : τ ≠ 0) : mulAct (u : K) τ ≠ 0 := by
  intro h
  apply hτ
  ext y
  have := LinearMap.congr_fun h ((u⁻¹ : K) * y)
  simpa [mulAct_apply, ← mul_assoc] using this

/-- Over a finite field extension `K / F`, the unit group `Kˣ` acts simply transitively on
nonzero `F`-linear functionals `K →ₗ[F] F`. -/
lemma mulAct_surj_of_ne_zero [Finite F] (pb : PowerBasis F K) {τ : K →ₗ[F] F} (hτ : τ ≠ 0)
    {f : K →ₗ[F] F} (hf : f ≠ 0) : ∃ u : Kˣ, mulAct (u : K) τ = f := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite K := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Finite (K →ₗ[F] F) := Finite.of_equiv _ (pb.basis.constr F).toEquiv
  let _ : Fintype (K →ₗ[F] F) := Fintype.ofFinite (K →ₗ[F] F)
  let φ : Kˣ → { g : K →ₗ[F] F // g ≠ 0 } :=
    fun u => ⟨mulAct (u : K) τ, mulAct_ne_zero_of_unit u hτ⟩
  have hinj : Function.Injective φ := fun u₁ u₂ h =>
    mulAct_inj_of_ne_zero hτ (congrArg Subtype.val h)
  have hcardK : Fintype.card K = Fintype.card F ^ pb.dim := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hcardDual : Fintype.card (K →ₗ[F] F) = Fintype.card F ^ pb.dim := by
    rw [Fintype.card_congr (pb.basis.constr F).symm.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card Kˣ = Fintype.card { g : K →ₗ[F] F // g ≠ 0 } := by
    rw [Fintype.card_units, Fintype.card_subtype_compl, hcardK, hcardDual]
    simp
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩).2
  obtain ⟨u, hu⟩ := hsurj ⟨f, hf⟩
  exact ⟨u, congrArg Subtype.val hu⟩

/-- The `s`-extended family of functionals `(pb.gen ^ r · f i)` for `r < s i`. -/
def extFamily (pb : PowerBasis F K) {m : ℕ} (s : Fin m → ℕ)
    (f : Fin m → (K →ₗ[F] F)) : ((i : Fin m) × Fin (s i)) → (K →ₗ[F] F) :=
  fun p => mulAct (pb.gen ^ p.2.val) (f p.1)

/-- Tuples of `m` functionals whose `s`-extension is `F`-linearly independent. -/
abbrev ESet (pb : PowerBasis F K) {m : ℕ} (s : Fin m → ℕ) : Type _ :=
  { f : Fin m → (K →ₗ[F] F) // LinearIndependent F (extFamily pb s f) }

/-- Tuples in `ESet pb s` with coordinate `c` normalized to `τ`. -/
abbrev EFix (pb : PowerBasis F K) {m : ℕ} (s : Fin m → ℕ) (c : Fin m) (τ : K →ₗ[F] F) : Type _ :=
  { f : Fin m → (K →ₗ[F] F) // f c = τ ∧ LinearIndependent F (extFamily pb s f) }

lemma linearIndependent_mulAct (u : Kˣ) {ι : Type*} {v : ι → (K →ₗ[F] F)}
    (hv : LinearIndependent F v) :
    LinearIndependent F (fun i => mulAct (u : K) (v i)) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  apply hv s g _ i hi
  ext y
  have h1 := LinearMap.congr_fun hg ((u⁻¹ : K) * y)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mulAct_apply, LinearMap.zero_apply,
    ← mul_assoc] at h1
  simpa using h1

/-- Lemma 1 (`Kˣ`-normalization): fixing coordinate `c` to any nonzero functional `τ` divides
`|ESet pb s|` by `|Kˣ| = q ^ pb.dim - 1`. -/
theorem card_ESet_eq_mul_card_EFix [Fintype F] (pb : PowerBasis F K) {m : ℕ} (s : Fin m → ℕ)
    (c : Fin m) (hsc : 1 ≤ s c) {τ : K →ₗ[F] F} (hτ : τ ≠ 0) :
    Nat.card (ESet pb s) = (Fintype.card F ^ pb.dim - 1) * Nat.card (EFix pb s c τ) := by
  classical
  have _ : Finite K := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  let φ : Kˣ × EFix pb s c τ → ESet pb s := fun ⟨u, f⟩ =>
    ⟨fun i => mulAct (u : K) (f.1 i), by
      have hlin : extFamily pb s (fun i => mulAct (u : K) (f.1 i)) =
          fun p => mulAct (u : K) (extFamily pb s f.1 p) := by
        funext p; exact mulAct_comm _ _ _
      rw [hlin]
      exact linearIndependent_mulAct u f.2.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨u₁, f₁⟩ ⟨u₂, f₂⟩ h
    have hv : (fun i => mulAct (u₁ : K) (f₁.1 i)) = fun i => mulAct (u₂ : K) (f₂.1 i) :=
      congrArg Subtype.val h
    have hc : mulAct (u₁ : K) τ = mulAct (u₂ : K) τ := by
      have := congrFun hv c
      rwa [f₁.2.1, f₂.2.1] at this
    have hu : u₁ = u₂ := mulAct_inj_of_ne_zero hτ hc
    subst hu
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    ext y
    have hi := LinearMap.congr_fun (congrFun hv i) (((u₁⁻¹ : Kˣ) : K) * y)
    simp only [mulAct_apply, ← mul_assoc, Units.mul_inv, one_mul] at hi
    exact hi
  have hφ_surj : Function.Surjective φ := by
    intro g
    have hgc : g.1 c ≠ 0 := by
      have hne := g.2.ne_zero ⟨c, ⟨0, hsc⟩⟩
      simpa [extFamily, pow_zero, mulAct_one] using hne
    obtain ⟨u, hu⟩ := mulAct_surj_of_ne_zero pb hτ hgc
    let f : EFix pb s c τ := ⟨fun i => mulAct ((u⁻¹ : Kˣ) : K) (g.1 i), by
      constructor
      · dsimp only
        rw [← hu, ← mulAct_mul, Units.inv_mul, mulAct_one]
      · have hlin : extFamily pb s (fun i => mulAct ((u⁻¹ : Kˣ) : K) (g.1 i)) =
            fun p => mulAct ((u⁻¹ : Kˣ) : K) (extFamily pb s g.1 p) := by
          funext p; exact mulAct_comm _ _ _
        rw [hlin]
        exact linearIndependent_mulAct u⁻¹ g.2⟩
    refine ⟨⟨u, f⟩, Subtype.ext ?_⟩
    funext i
    ext y
    simp [φ, f, mulAct_apply]
  let e : Kˣ × EFix pb s c τ ≃ ESet pb s := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_units,
    Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card]

/-! ### Part 3: Anti-triangular block elimination and the Master Lemma -/

/-- The last dual basis functional sending `pb.gen ^ (pb.dim - 1)` to `1` and all lower powers
`pb.gen ^ j` (`j < pb.dim - 1`) to `0`. -/
noncomputable def lastDual (pb : PowerBasis F K) (hN : 1 ≤ pb.dim) : K →ₗ[F] F :=
  pb.basis.constr F (Pi.single ⟨pb.dim - 1, by omega⟩ (1 : F))

lemma lastDual_apply_pow (pb : PowerBasis F K) (hN : 1 ≤ pb.dim) {t : ℕ} (ht : t < pb.dim) :
    lastDual pb hN (pb.gen ^ t) = if t = pb.dim - 1 then 1 else 0 := by
  have hb : pb.gen ^ t = pb.basis ⟨t, ht⟩ := (pb.basis_eq_pow ⟨t, ht⟩).symm
  rw [hb, lastDual, pb.basis.constr_basis, Pi.single_apply]
  simp [Fin.ext_iff]

lemma lastDual_ne_zero (pb : PowerBasis F K) (hN : 1 ≤ pb.dim) : lastDual pb hN ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (pb.gen ^ (pb.dim - 1))
  rw [lastDual_apply_pow pb hN (by omega)] at this
  simp at this

/-- Pure linear-algebra block elimination: if rows `R₀` vanish on the first `N - sc` columns and
are anti-triangular with `1`s on the anti-diagonal `r + j = N - 1`, then `Sum.elim R₀ R₁` is
linearly independent iff the restriction of `R₁` to the first `N - sc` columns is. -/
lemma linearIndependent_block_elim {I : Type*} [Finite I] {N sc : ℕ} (hle : sc ≤ N)
    (R₀ : Fin sc → (Fin N → F)) (R₁ : I → (Fin N → F))
    (hzero : ∀ (r : Fin sc) (j : Fin N), r.val + j.val < N - 1 → R₀ r j = 0)
    (hone : ∀ (r : Fin sc), R₀ r ⟨N - 1 - r.val, by omega⟩ = 1) :
    LinearIndependent F (Sum.elim R₀ R₁) ↔
      LinearIndependent F (fun α (j : Fin (N - sc)) => R₁ α ⟨j.val, by omega⟩) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hR0_left : ∀ (r : Fin sc) (j : Fin (N - sc)), R₀ r ⟨j.val, by omega⟩ = 0 := fun r j =>
    hzero r ⟨j.val, by omega⟩ (by dsimp; have := r.isLt; have := j.isLt; omega)
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h w hw
    have hex : ∀ t : ℕ, t ≤ sc → ∃ u : Fin sc → F, ∀ r : Fin sc, sc - t ≤ r.val →
        (∑ r' : Fin sc, u r' * R₀ r' ⟨N - 1 - r.val, by omega⟩) +
          ∑ α : I, w α * R₁ α ⟨N - 1 - r.val, by omega⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨0, fun r hr => absurd hr (by have := r.isLt; omega)⟩
      | succ t ih =>
        intro ht
        obtain ⟨u, hu⟩ := ih (by omega)
        let r₀ : Fin sc := ⟨sc - (t + 1), by omega⟩
        let c₀ : Fin N := ⟨N - 1 - r₀.val, by omega⟩
        let val : F := -((∑ r' ∈ Finset.univ.erase r₀, u r' * R₀ r' c₀) +
          ∑ α : I, w α * R₁ α c₀)
        refine ⟨Function.update u r₀ val, fun r hr => ?_⟩
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), Function.update_self,
            hone r₀, mul_one]
          have heq : ∑ r' ∈ Finset.univ.erase r₀, Function.update u r₀ val r' * R₀ r' c₀ =
              ∑ r' ∈ Finset.univ.erase r₀, u r' * R₀ r' c₀ :=
            Finset.sum_congr rfl fun r' hr' => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
          change val + (∑ r' ∈ Finset.univ.erase r₀, Function.update u r₀ val r' * R₀ r' c₀) +
            ∑ α : I, w α * R₁ α c₀ = 0
          rw [heq]; dsimp only [val]; ring
        · have hr_gt : sc - t ≤ r.val := by
            have hne : r.val ≠ sc - (t + 1) := fun h => hrr₀ (Fin.ext h)
            omega
          have hsum_eq : ∑ r' : Fin sc,
              Function.update u r₀ val r' * R₀ r' ⟨N - 1 - r.val, by omega⟩ =
              ∑ r' : Fin sc, u r' * R₀ r' ⟨N - 1 - r.val, by omega⟩ := by
            refine Finset.sum_congr rfl fun r' _ => ?_
            by_cases h' : r' = r₀
            · subst h'
              have hz := hzero r₀ ⟨N - 1 - r.val, by omega⟩ (by dsimp [r₀]; omega)
              rw [hz, mul_zero, mul_zero]
            · rw [Function.update_of_ne h']
          rw [hsum_eq]
          exact hu r hr_gt
    obtain ⟨u, hu⟩ := hex sc le_rfl
    have hcomb : ∑ x : Fin sc ⊕ I, Sum.elim u w x • Sum.elim R₀ R₁ x = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      by_cases hj : j.val < N - sc
      · have h0 : ∑ r : Fin sc, u r * R₀ r j = 0 :=
          Finset.sum_eq_zero fun r _ => by
            simpa using congrArg (u r * ·) (hR0_left r ⟨j.val, hj⟩)
        have hwj := congrFun hw ⟨j.val, hj⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwj
        rw [h0, zero_add]
        exact hwj
      · let r : Fin sc := ⟨N - 1 - j.val, by have := j.isLt; omega⟩
        have hj_eq : (⟨N - 1 - r.val, by omega⟩ : Fin N) = j := by
          ext; dsimp [r]; have := j.isLt; omega
        have hru := hu r (by omega)
        simpa [hj_eq] using hru
    intro α
    simpa using h (Sum.elim u w) hcomb (Sum.inr α)
  · intro h g hg
    have hw0 : ∀ α : I, g (Sum.inr α) = 0 := by
      apply h
      ext j
      have hj := congrFun hg ⟨j.val, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hj
      have h0 : ∑ r : Fin sc, g (Sum.inl r) * R₀ r ⟨j.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hR0_left r j, mul_zero]
      simpa [h0] using hj
    have hu0 : ∀ t : ℕ, ∀ r : Fin sc, sc - 1 - r.val = t → g (Sum.inl r) = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro r hr
        have hj := congrFun hg ⟨N - 1 - r.val, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hj
        have hR1 : ∑ α : I, g (Sum.inr α) * R₁ α ⟨N - 1 - r.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun α _ => by rw [hw0 α, zero_mul]
        rw [hR1, add_zero] at hj
        have hsplit : ∑ r' : Fin sc, g (Sum.inl r') * R₀ r' ⟨N - 1 - r.val, by omega⟩ =
            g (Sum.inl r) * R₀ r ⟨N - 1 - r.val, by omega⟩ := by
          refine Finset.sum_eq_single r (fun r' _ hne => ?_) (fun h => absurd (Finset.mem_univ r) h)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · rw [hzero r' ⟨N - 1 - r.val, by omega⟩ (by dsimp; omega), mul_zero]
          · rw [ih (sc - 1 - r'.val) (by omega) r' rfl, zero_mul]
        rw [hsplit, hone r, mul_one] at hj
        exact hj
    intro x
    rcases x with r | α
    · exact hu0 (sc - 1 - r.val) r rfl
    · exact hw0 α

/-- Coordinate evaluation of `K →ₗ[F] F` on the power basis `1, pb.gen, ..., pb.gen ^ (N - 1)`. -/
noncomputable def dualCoordEquiv (pb : PowerBasis F K) : (K →ₗ[F] F) ≃ₗ[F] (Fin pb.dim → F) :=
  (pb.basis.constr F).symm

@[simp]
lemma dualCoordEquiv_apply (pb : PowerBasis F K) (f : K →ₗ[F] F) (j : Fin pb.dim) :
    dualCoordEquiv pb f j = f (pb.gen ^ j.val) := by
  change (pb.basis.constr F).symm f j = f (pb.gen ^ j.val)
  have h := LinearMap.congr_fun ((pb.basis.constr F).apply_symm_apply f) (pb.basis j)
  rw [pb.basis.constr_basis, pb.basis_eq_pow] at h
  exact h

/-- Equivalence between `EFix pb s c (lastDual pb hN)` and full-rank stacked Hankel parameters
on the remaining blocks `i ≠ c` of width `pb.dim - s c`, together with the unconstrained
trailing coordinates of each remaining functional. -/
noncomputable def efixLastDualEquiv (pb : PowerBasis F K) {m : ℕ} (s : Fin m → ℕ) (c : Fin m)
    (hs : ∀ i, 1 ≤ s i) (hN : 1 ≤ pb.dim) (hsc_le : s c ≤ pb.dim)
    (hdom : ∀ i : Fin m, i ≠ c → s i ≤ s c + 1) :
    EFix pb s c (lastDual pb hN) ≃
      FullRankParam F (fun i : { i : Fin m // i ≠ c } => s i.1) (pb.dim - s c) ×
        (∀ i : { i : Fin m // i ≠ c }, Fin (s c + 1 - s i.1) → F) := by
  classical
  let k := pb.dim - s c
  have hlen : ∀ i : { i : Fin m // i ≠ c }, s i.1 + k - 1 ≤ pb.dim := by
    intro i; have := hdom i.1 i.2; have := hs i.1; omega
  let splitCoord : ∀ i : { i : Fin m // i ≠ c },
      (Fin pb.dim → F) ≃ (Fin (s i.1 + k - 1) → F) × (Fin (s c + 1 - s i.1) → F) := fun i =>
    { toFun := fun v =>
        (fun t => v ⟨t.val, by have := t.isLt; have := hlen i; omega⟩,
         fun t => v ⟨s i.1 + k - 1 + t.val, by
           have := t.isLt; have := hdom i.1 i.2; have := hs i.1; omega⟩)
      invFun := fun ⟨u, w⟩ j =>
        if hj : j.val < s i.1 + k - 1 then u ⟨j.val, hj⟩
        else w ⟨j.val - (s i.1 + k - 1), by
          have := j.isLt; have := hdom i.1 i.2; have := hs i.1; omega⟩
      left_inv := fun v => by
        funext j
        by_cases hj : j.val < s i.1 + k - 1
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨u, w⟩ => by
        ext t
        · simp [t.isLt]
        · have hnot : ¬ (s i.1 + k - 1 + t.val < s i.1 + k - 1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  let baseEquiv : { f : Fin m → (K →ₗ[F] F) // f c = lastDual pb hN } ≃
      PersymmetricParam F (fun i : { i : Fin m // i ≠ c } => s i.1) k ×
        (∀ i : { i : Fin m // i ≠ c }, Fin (s c + 1 - s i.1) → F) :=
    { toFun := fun f =>
        (fun i => (splitCoord i (dualCoordEquiv pb (f.1 i.1))).1,
         fun i => (splitCoord i (dualCoordEquiv pb (f.1 i.1))).2)
      invFun := fun ⟨a, b⟩ =>
        ⟨fun i => if hi : i = c then lastDual pb hN
          else (dualCoordEquiv pb).symm ((splitCoord ⟨i, hi⟩).symm (a ⟨i, hi⟩, b ⟨i, hi⟩)),
         by simp⟩
      left_inv := fun f => by
        ext i : 2
        by_cases hi : i = c
        · subst hi; simp [f.2]
        · simp [hi]
      right_inv := fun ⟨a, b⟩ => by
        ext i t
        · simp [i.2]
        · simp [i.2] }
  have hli_iff : ∀ f : { f : Fin m → (K →ₗ[F] F) // f c = lastDual pb hN },
      LinearIndependent F (extFamily pb s f.1) ↔
        LinearIndependent F (persymmetricMatrix (baseEquiv f).1).row := by
    intro f
    rw [← (dualCoordEquiv pb).toLinearMap.linearIndependent_iff (dualCoordEquiv pb).ker]
    let rowEquiv : Fin (s c) ⊕ ((i : { i : Fin m // i ≠ c }) × Fin (s i.1)) ≃
        (i : Fin m) × Fin (s i) :=
      { toFun := Sum.elim (fun r => ⟨c, r⟩) (fun p => ⟨p.1.1, p.2⟩)
        invFun := fun p => if h : p.1 = c then Sum.inl (h ▸ p.2) else Sum.inr ⟨⟨p.1, h⟩, p.2⟩
        left_inv := fun x => by
          cases x with
          | inl r => simp
          | inr p => simp [p.1.2]
        right_inv := fun p => by
          by_cases h : p.1 = c
          · rcases p with ⟨i, r⟩; subst h; simp
          · simp [h] }
    rw [← linearIndependent_equiv rowEquiv]
    let R₀ : Fin (s c) → (Fin pb.dim → F) :=
      fun r j => dualCoordEquiv pb (extFamily pb s f.1 ⟨c, r⟩) j
    let R₁ : ((i : { i : Fin m // i ≠ c }) × Fin (s i.1)) → (Fin pb.dim → F) :=
      fun p j => dualCoordEquiv pb (extFamily pb s f.1 ⟨p.1.1, p.2⟩) j
    have hcomp : ((dualCoordEquiv pb).toLinearMap ∘ extFamily pb s f.1) ∘ rowEquiv =
        Sum.elim R₀ R₁ := by
      funext x; cases x <;> rfl
    rw [hcomp]
    have hzero : ∀ (r : Fin (s c)) (j : Fin pb.dim), r.val + j.val < pb.dim - 1 → R₀ r j = 0 := by
      intro r j hlt
      simp only [R₀, dualCoordEquiv_apply, extFamily, mulAct_apply, f.2, ← pow_add]
      rw [lastDual_apply_pow pb hN (by omega)]
      simp [Nat.ne_of_lt hlt]
    have hone : ∀ (r : Fin (s c)), R₀ r ⟨pb.dim - 1 - r.val, by omega⟩ = 1 := by
      intro r
      simp only [R₀, dualCoordEquiv_apply, extFamily, mulAct_apply, f.2, ← pow_add]
      have hsum : r.val + (pb.dim - 1 - r.val) = pb.dim - 1 := by have := r.isLt; omega
      rw [hsum, lastDual_apply_pow pb hN (by omega)]
      simp
    rw [linearIndependent_block_elim hsc_le R₀ R₁ hzero hone]
    have hR1_eq : (fun p (j : Fin k) => R₁ p ⟨j.val, by omega⟩) =
        (persymmetricMatrix (baseEquiv f).1).row := by
      funext p j
      simp only [R₁, dualCoordEquiv_apply, extFamily, mulAct_apply, ← pow_add,
        Matrix.row_apply, persymmetricMatrix, baseEquiv, splitCoord]
      have hlt : p.2.val + j.val < pb.dim := by
        have := p.2.isLt; have := j.isLt; have := hlen p.1; omega
      exact (dualCoordEquiv_apply pb (f.1 p.1.1) ⟨p.2.val + j.val, hlt⟩).symm
    rw [hR1_eq]
  exact
    { toFun := fun f =>
        (⟨(baseEquiv ⟨f.1, f.2.1⟩).1, (hli_iff ⟨f.1, f.2.1⟩).1 f.2.2⟩,
         (baseEquiv ⟨f.1, f.2.1⟩).2)
      invFun := fun ⟨a, b⟩ =>
        let g := baseEquiv.symm (a.1, b)
        ⟨g.1, g.2, (hli_iff g).2 (by simpa [g] using a.2)⟩
      left_inv := fun f => by
        apply Subtype.ext
        exact congrArg (fun x => x.1) (baseEquiv.left_inv ⟨f.1, f.2.1⟩)
      right_inv := fun ⟨a, b⟩ => by
        have h : baseEquiv (baseEquiv.symm (a.1, b)) = (a.1, b) :=
          baseEquiv.apply_symm_apply (a.1, b)
        have h1 : (baseEquiv (baseEquiv.symm (a.1, b))).1 = a.1 := congrArg Prod.fst h
        have h2 : (baseEquiv (baseEquiv.symm (a.1, b))).2 = b := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2 }

/-- Lemma 2 (Master Lemma): cardinality of `EFix pb s c (lastDual pb hN)` expressed via
full-rank stacked Hankel matrices of width `pb.dim - s c`. -/
theorem card_EFix_lastDual [Fintype F] (pb : PowerBasis F K) {m : ℕ} (s : Fin m → ℕ) (c : Fin m)
    (hs : ∀ i, 1 ≤ s i) (hN : 1 ≤ pb.dim) (hsc_le : s c ≤ pb.dim)
    (hdom : ∀ i : Fin m, i ≠ c → s i ≤ s c + 1) :
    Nat.card (EFix pb s c (lastDual pb hN)) =
      Nat.card (FullRankParam F (fun i : { i : Fin m // i ≠ c } => s i.1) (pb.dim - s c)) *
        Fintype.card F ^ (∑ i : { i : Fin m // i ≠ c }, (s c + 1 - s i.1)) := by
  rw [Nat.card_congr (efixLastDualEquiv pb s c hs hN hsc_le hdom), Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

end FieldExtension

/-! ### Part 4: Exact count of ESet and FullRankParam over any finite field -/

/-- Existence of a finite field extension `K / F` with a power basis of any positive degree `N`. -/
lemma exists_powerBasis_of_pos (F : Type*) [Field F] [Finite F] {N : ℕ} (hN : 1 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (pb : PowerBasis F K), pb.dim = N := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero N := ⟨by omega⟩
  let K := FiniteField.Extension F p N
  have hfr : Module.finrank F K = N := FiniteField.finrank_extension F p N
  let pb : PowerBasis F K := Field.powerBasisOfFiniteOfSeparable F K
  refine ⟨K, inferInstance, inferInstance, pb, ?_⟩
  rw [← pb.finrank, hfr]

/-- Base case `s = (1, ..., 1)`: `|ESet pb (fun _ => 1)| = ∏ j < m, (q ^ N - q ^ j)`. -/
lemma card_ESet_all_ones {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ pb.dim) :
    Nat.card (ESet pb (fun _ : Fin m => 1)) =
      (Fintype.card F ^ pb.dim - 1) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (Fintype.card F ^ pb.dim - Fintype.card F ^ (m - j)) := by
  classical
  have : FiniteDimensional F K := pb.finite
  have : Finite (K →ₗ[F] F) := Finite.of_equiv _ (dualCoordEquiv pb).symm.toEquiv
  let e : ESet pb (fun _ : Fin m => 1) ≃
      { f : Fin m → (K →ₗ[F] F) // LinearIndependent F f } :=
    { toFun := fun f =>
        ⟨f.1, by
          have h : f.1 = extFamily pb (fun _ : Fin m => 1) f.1 ∘ (fun i => ⟨i, ⟨0, by omega⟩⟩) := by
            funext i; simp [extFamily, pow_zero, mulAct_one]
          rw [h]
          exact f.2.comp _ (fun i j hij => congrArg Sigma.fst hij)⟩
      invFun := fun f =>
        ⟨f.1, by
          let σ : ((i : Fin m) × Fin 1) ≃ Fin m :=
            { toFun := fun p => p.1
              invFun := fun i => ⟨i, ⟨0, by omega⟩⟩
              left_inv := fun ⟨i, ⟨r, hr⟩⟩ => by
                have : r = 0 := by omega
                subst this; rfl
              right_inv := fun _ => rfl }
          have h : extFamily pb (fun _ : Fin m => 1) f.1 = f.1 ∘ σ := by
            funext ⟨i, ⟨r, hr⟩⟩
            have : r = 0 := by omega
            subst this; simp [extFamily, σ, pow_zero, mulAct_one]
          rw [h]
          exact f.2.comp σ σ.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfr : Module.finrank F (K →ₗ[F] F) = pb.dim := by
    rw [(dualCoordEquiv pb).finrank_eq, Module.finrank_fin_fun]
  rw [Nat.card_congr e, card_linearIndependent (by rw [hfr]; exact hle), hfr]
  have h0 : ∏ i : Fin m, (Fintype.card F ^ pb.dim - Fintype.card F ^ i.val) =
      ∏ i ∈ Finset.range m, (Fintype.card F ^ pb.dim - Fintype.card F ^ i) :=
    Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ pb.dim - Fintype.card F ^ i) m
  rw [h0]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_comm]
  congr 1
  refine Finset.prod_bij (fun i _ => m' - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨m' - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    congr 2; omega

/-- Theorem A: exact cardinality of `ESet pb s` for every finite field `F`, `m ≥ 1`,
`s i ≥ 1`, and `∑ i, s i ≤ pb.dim`. -/
theorem card_ESet {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ) (s : Fin m → ℕ), (∀ i, 1 ≤ s i) → ∑ i, (s i - 1) = d →
      ∀ {K : Type} [Field K] [Algebra F K] (pb : PowerBasis F K), ∑ i, s i ≤ pb.dim →
      Nat.card (ESet pb s) =
        (Fintype.card F ^ pb.dim - 1) *
          ∏ j ∈ Finset.Icc 1 (m - 1),
            (Fintype.card F ^ pb.dim - Fintype.card F ^ (∑ i, s i - j)) := by
  intro d
  induction d with
  | zero =>
    intro s hs hd K _ _ pb hle
    have hall1 : s = fun _ => 1 := by
      funext i
      have h0 : s i - 1 = 0 := by
        have hsum0 : ∀ j ∈ Finset.univ, s j - 1 = 0 := Finset.sum_eq_zero_iff.mp hd
        exact hsum0 i (Finset.mem_univ i)
      have := hs i; omega
    subst hall1
    have hsum : ∑ _ : Fin m, (1 : ℕ) = m := by simp
    rw [hsum]
    exact card_ESet_all_ones pb hm (by simpa [hsum] using hle)
  | succ d ih =>
    intro s hs hd K _ _ pb hle
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨c, _, hc_max⟩ := Finset.exists_max_image Finset.univ s hne
    have hsc2 : 2 ≤ s c := by
      by_contra hlt
      have hsum0 : ∑ i : Fin m, (s i - 1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have := hc_max i (Finset.mem_univ i); have := hs i; omega
      omega
    let s' : Fin m → ℕ := Function.update s c (s c - 1)
    have hs' : ∀ i, 1 ≤ s' i := by
      intro i
      by_cases hi : i = c
      · subst hi; simp [s']; omega
      · simpa [s', hi] using hs i
    have hsum_s' : ∑ i : Fin m, s' i + 1 = ∑ i : Fin m, s i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have heq : ∑ i ∈ Finset.univ.erase c, s' i = ∑ i ∈ Finset.univ.erase c, s i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [heq]; simp only [s', Function.update_self]; omega
    have hd' : ∑ i : Fin m, (s' i - 1) = d := by
      have hsub : ∑ i : Fin m, (s' i - 1) + 1 = ∑ i : Fin m, (s i - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        have heq : ∑ i ∈ Finset.univ.erase c, (s' i - 1) =
            ∑ i ∈ Finset.univ.erase c, (s i - 1) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [s', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [heq]; simp only [s', Function.update_self]; omega
      omega
    have hδ_ge : m + 1 ≤ ∑ i : Fin m, s i := by
      have h1 : ∑ i : Fin m, 1 ≤ ∑ i : Fin m, s' i := Finset.sum_le_sum fun i _ => hs' i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    have hN2 : 2 ≤ pb.dim := by omega
    have hN1 : 1 ≤ pb.dim - 1 := by omega
    obtain ⟨K', _, _, pb', hpb'⟩ := exists_powerBasis_of_pos F hN1
    have hle' : ∑ i, s' i ≤ pb'.dim := by omega
    have hIH := ih s' hs' hd' pb' hle'
    have hN_pos : 1 ≤ pb.dim := by omega
    have hN'_pos : 1 ≤ pb'.dim := by omega
    have hsc_le : s c ≤ pb.dim := by
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ c); omega
    have hsc'_le : s' c ≤ pb'.dim := by simp [s']; omega
    have hdom : ∀ i : Fin m, i ≠ c → s i ≤ s c + 1 := fun i _ =>
      (hc_max i (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hdom' : ∀ i : Fin m, i ≠ c → s' i ≤ s' c + 1 := by
      intro i hi
      simp only [s', Function.update_self, Function.update_of_ne hi]
      have := hc_max i (Finset.mem_univ i); omega
    have hEF := card_EFix_lastDual pb s c hs hN_pos hsc_le hdom
    have hEF' := card_EFix_lastDual pb' s' c hs' hN'_pos hsc'_le hdom'
    have hwidth : pb'.dim - s' c = pb.dim - s c := by simp [s', hpb']; omega
    have hs_eq_sub : (fun i : { i : Fin m // i ≠ c } => s' i.1) =
        (fun i : { i : Fin m // i ≠ c } => s i.1) := by
      funext i; exact Function.update_of_ne i.2 _ _
    have hFR_eq :
        Nat.card (FullRankParam F (fun i : { i : Fin m // i ≠ c } => s' i.1) (pb'.dim - s' c)) =
        Nat.card (FullRankParam F (fun i : { i : Fin m // i ≠ c } => s i.1) (pb.dim - s c)) := by
      rw [hwidth, hs_eq_sub]
    have hexp : ∑ i : { i : Fin m // i ≠ c }, (s c + 1 - s i.1) =
        (∑ i : { i : Fin m // i ≠ c }, (s' c + 1 - s' i.1)) + (m - 1) := by
      have hcard_sub : Fintype.card { i : Fin m // i ≠ c } = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hstep : ∀ i : { i : Fin m // i ≠ c }, s c + 1 - s i.1 = (s' c + 1 - s' i.1) + 1 := by
        intro i
        have h1 : s' i.1 = s i.1 := Function.update_of_ne i.2 _ _
        have h2 : s' c = s c - 1 := Function.update_self _ _ _
        have h3 := hc_max i.1 (Finset.mem_univ i.1)
        omega
      calc ∑ i : { i : Fin m // i ≠ c }, (s c + 1 - s i.1)
          = ∑ i : { i : Fin m // i ≠ c }, ((s' c + 1 - s' i.1) + 1) :=
              Finset.sum_congr rfl fun i _ => hstep i
        _ = (∑ i : { i : Fin m // i ≠ c }, (s' c + 1 - s' i.1)) +
              Fintype.card { i : Fin m // i ≠ c } := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ = (∑ i : { i : Fin m // i ≠ c }, (s' c + 1 - s' i.1)) + (m - 1) := by rw [hcard_sub]
    have hEF_rel : Nat.card (EFix pb s c (lastDual pb hN_pos)) =
        Fintype.card F ^ (m - 1) * Nat.card (EFix pb' s' c (lastDual pb' hN'_pos)) := by
      rw [hEF, hEF', hFR_eq, hexp, pow_add]
      ring
    have hL1' := card_ESet_eq_mul_card_EFix pb' s' c (hs' c) (lastDual_ne_zero pb' hN'_pos)
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hpos' : 0 < Fintype.card F ^ pb'.dim - 1 := by
      have : 1 < Fintype.card F ^ pb'.dim := one_lt_pow₀ (by omega) (by omega)
      omega
    have hEF'_val : Nat.card (EFix pb' s' c (lastDual pb' hN'_pos)) =
        ∏ j ∈ Finset.Icc 1 (m - 1),
          (Fintype.card F ^ pb'.dim - Fintype.card F ^ (∑ i, s' i - j)) := by
      apply Nat.eq_of_mul_eq_mul_left hpos'
      rw [← hL1', hIH]
    rw [card_ESet_eq_mul_card_EFix pb s c (hs c) (lastDual_ne_zero pb hN_pos), hEF_rel, hEF'_val]
    congr 1
    have hpow_prod : Fintype.card F ^ (m - 1) = ∏ _j ∈ Finset.Icc 1 (m - 1), Fintype.card F := by
      simp
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have h1 : pb'.dim + 1 = pb.dim := by omega
    have h2 : (∑ i, s' i - j) + 1 = ∑ i, s i - j := by omega
    rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ', h1, h2]

/-- Main Theorem (arbitrary finite field `F`): the number of full-rank `m`-times persymmetric
`(∑ i, s i) × k` parameter tuples over `F` is
`q ^ (δ - m) * ∏ j ∈ Finset.Icc 1 m, (q ^ k - q ^ (δ - j))`. -/
theorem card_fullRankParam {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → ℕ) (k : ℕ) (hs : ∀ i, 1 ≤ s i) (hδk : ∑ i, s i ≤ k) :
    Nat.card (FullRankParam F s k) =
      Fintype.card F ^ (∑ i, s i - m) *
        ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ k - Fintype.card F ^ (∑ i, s i - j)) := by
  classical
  set δ := ∑ i, s i
  have hδm : m ≤ δ := by
    calc m = ∑ _ : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, s i := Finset.sum_le_sum fun i _ => hs i
  have hδ_pos : 1 ≤ δ := by omega
  let N := k + δ
  have hN_pos : 1 ≤ N := by omega
  obtain ⟨K, _, _, pb, hpb⟩ := exists_powerBasis_of_pos F hN_pos
  let sPlus : Fin (m + 1) → ℕ := Fin.snoc s δ
  have hsPlus : ∀ i : Fin (m + 1), 1 ≤ sPlus i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [sPlus] using hδ_pos
    · simpa [sPlus] using hs j
  have hsumPlus : ∑ i : Fin (m + 1), sPlus i = δ + δ := by
    rw [Fin.sum_univ_castSucc]
    simp [sPlus, δ]
  have hlePlus : ∑ i : Fin (m + 1), sPlus i ≤ pb.dim := by omega
  have hES := card_ESet (F := F) (by omega : 1 ≤ m + 1) (∑ i, (sPlus i - 1)) sPlus hsPlus rfl pb
    hlePlus
  have hL1 := card_ESet_eq_mul_card_EFix pb sPlus (Fin.last m) (hsPlus (Fin.last m))
    (lastDual_ne_zero pb (by omega))
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqN_pos : 0 < Fintype.card F ^ pb.dim - 1 := by
    have : 1 < Fintype.card F ^ pb.dim := one_lt_pow₀ (by omega) (by omega)
    omega
  have hEF_val : Nat.card (EFix pb sPlus (Fin.last m) (lastDual pb (by omega))) =
      ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ (k + δ) - Fintype.card F ^ (δ + δ - j)) := by
    apply Nat.eq_of_mul_eq_mul_left hqN_pos
    rw [← hL1, hES, hpb, hsumPlus, Nat.add_sub_cancel]
  have hdom : ∀ i : Fin (m + 1), i ≠ Fin.last m → sPlus i ≤ sPlus (Fin.last m) + 1 := by
    intro i hi
    refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) i hi
    simp only [sPlus, Fin.snoc_castSucc, Fin.snoc_last]
    have hle_j : s j ≤ δ := Finset.single_le_sum (fun x _ => Nat.zero_le (s x)) (Finset.mem_univ j)
    omega
  have hEF_master := card_EFix_lastDual pb sPlus (Fin.last m) hsPlus (by omega)
    (by simp [sPlus]; omega) hdom
  let subEquiv : Fin m ≃ { i : Fin (m + 1) // i ≠ Fin.last m } :=
    { toFun := fun j => ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      invFun := fun i => ⟨i.1.val, by
        have := i.1.isLt; have := Fin.val_ne_of_ne i.2; simp at this; omega⟩
      left_inv := fun j => by ext; rfl
      right_inv := fun i => by ext; rfl }
  have hsPlus_sub : ∀ i : { i : Fin (m + 1) // i ≠ Fin.last m },
      s (subEquiv.symm i) = sPlus i.1 := by
    intro i
    have hcast : (subEquiv.symm i).castSucc = i.1 := by ext; rfl
    rw [← hcast]
    simp [sPlus]
  have hwidth : pb.dim - sPlus (Fin.last m) = k := by simp [sPlus, hpb, N]
  let frEquiv : FullRankParam F (fun i : { i : Fin (m + 1) // i ≠ Fin.last m } => sPlus i.1)
      (pb.dim - sPlus (Fin.last m)) ≃ FullRankParam F s k :=
    { toFun := fun a =>
        ⟨fun j t => a.1 (subEquiv j) ⟨t.val, by
          have := t.isLt; simp [subEquiv, sPlus]; omega⟩, by
          let eRow : ((j : Fin m) × Fin (s j)) ≃
              ((i : { i : Fin (m + 1) // i ≠ Fin.last m }) × Fin (sPlus i.1)) :=
            { toFun := fun p => ⟨subEquiv p.1, ⟨p.2.val, by
                simp [subEquiv, sPlus]⟩⟩
              invFun := fun p => ⟨subEquiv.symm p.1, ⟨p.2.val, by
                have hp := p.2.isLt; rw [hsPlus_sub p.1]; exact hp⟩⟩
              left_inv := fun ⟨j, r⟩ => Sigma.ext (by simp) (by simp)
              right_inv := fun ⟨i, r⟩ => Sigma.ext (by simp) (by
                refine (Fin.heq_ext_iff ?_).2 rfl
                have h := hsPlus_sub i
                simp [subEquiv, sPlus, ← h]) }
          let eCol : (Fin (pb.dim - sPlus (Fin.last m)) → F) ≃ₗ[F] (Fin k → F) :=
            LinearEquiv.funCongrLeft F F (finCongr hwidth.symm)
          have hlin : (persymmetricMatrix (fun j t => a.1 (subEquiv j) ⟨t.val, by
              have := t.isLt; simp [subEquiv, sPlus]; omega⟩)).row =
              eCol.toLinearMap ∘ (persymmetricMatrix a.1).row ∘ eRow := by
            funext p c
            simp only [Function.comp_apply, eCol, eRow, LinearEquiv.coe_toLinearMap,
              LinearEquiv.funCongrLeft_apply, Matrix.row_apply, persymmetricMatrix]
            rfl
          rw [hlin]
          exact (eCol.toLinearMap.linearIndependent_iff eCol.ker).2
            (a.2.comp eRow eRow.injective)⟩
      invFun := fun a =>
        ⟨fun i t => a.1 (subEquiv.symm i) ⟨t.val, by
          have ht := t.isLt; have hseq := hsPlus_sub i; dsimp at ht; omega⟩, by
          let eRow : ((i : { i : Fin (m + 1) // i ≠ Fin.last m }) × Fin (sPlus i.1)) ≃
              ((j : Fin m) × Fin (s j)) :=
            { toFun := fun p => ⟨subEquiv.symm p.1, ⟨p.2.val, by
                have hp := p.2.isLt; rw [hsPlus_sub p.1]; exact hp⟩⟩
              invFun := fun p => ⟨subEquiv p.1, ⟨p.2.val, by
                simp [subEquiv, sPlus]⟩⟩
              left_inv := fun ⟨i, r⟩ => Sigma.ext (by simp) (by
                refine (Fin.heq_ext_iff ?_).2 rfl
                have h := hsPlus_sub i
                simp [subEquiv, sPlus, ← h])
              right_inv := fun ⟨j, r⟩ => Sigma.ext (by simp) (by simp) }
          let eCol : (Fin k → F) ≃ₗ[F] (Fin (pb.dim - sPlus (Fin.last m)) → F) :=
            LinearEquiv.funCongrLeft F F (finCongr hwidth)
          have hlin : (persymmetricMatrix (fun i t => a.1 (subEquiv.symm i) ⟨t.val, by
              have ht := t.isLt; have hseq := hsPlus_sub i; dsimp at ht; omega⟩)).row =
              eCol.toLinearMap ∘ (persymmetricMatrix a.1).row ∘ eRow := by
            funext p c
            simp only [Function.comp_apply, eCol, eRow, LinearEquiv.coe_toLinearMap,
              LinearEquiv.funCongrLeft_apply, Matrix.row_apply, persymmetricMatrix]
            rfl
          rw [hlin]
          exact (eCol.toLinearMap.linearIndependent_iff eCol.ker).2
            (a.2.comp eRow eRow.injective)⟩
      left_inv := fun a => by
        refine Subtype.ext ?_
        funext i t
        dsimp
        have hsub : subEquiv (subEquiv.symm i) = i := subEquiv.apply_symm_apply i
        have h1 : ∀ (i₁ i₂ : { i : Fin (m + 1) // i ≠ Fin.last m }) (hi : i₁ = i₂)
            (t₁ : Fin (sPlus i₁.1 + (pb.dim - sPlus (Fin.last m)) - 1))
            (t₂ : Fin (sPlus i₂.1 + (pb.dim - sPlus (Fin.last m)) - 1)),
            t₁.val = t₂.val → a.1 i₁ t₁ = a.1 i₂ t₂ := by
          rintro i₁ _ rfl t₁ t₂ ht
          exact congrArg (a.1 i₁) (Fin.ext ht)
        exact h1 _ _ hsub _ _ rfl
      right_inv := fun a => by
        refine Subtype.ext ?_
        funext j t
        rfl }
  have hexp_sum : ∑ i : { i : Fin (m + 1) // i ≠ Fin.last m },
      (sPlus (Fin.last m) + 1 - sPlus i.1) + (δ - m) = m * δ := by
    have hrew : ∑ i : { i : Fin (m + 1) // i ≠ Fin.last m },
        (sPlus (Fin.last m) + 1 - sPlus i.1) = ∑ j : Fin m, (δ + 1 - s j) := by
      rw [← Equiv.sum_comp subEquiv]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [subEquiv, sPlus]
    rw [hrew]
    have hadd : ∑ j : Fin m, (δ + 1 - s j) + ∑ j : Fin m, s j = ∑ j : Fin m, (δ + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle_j : s j ≤ δ :=
        Finset.single_le_sum (fun x _ => Nat.zero_le (s x)) (Finset.mem_univ j)
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    change ∑ j : Fin m, (δ + 1 - s j) + δ = m * (δ + 1) at hadd
    rw [Nat.mul_add, mul_one] at hadd
    omega
  have hprod_factor :
      ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ (k + δ) - Fintype.card F ^ (δ + δ - j)) =
      Fintype.card F ^ (m * δ) *
        ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ k - Fintype.card F ^ (δ - j)) := by
    have hpow_prod : Fintype.card F ^ (m * δ) =
        ∏ _j ∈ Finset.Icc 1 m, Fintype.card F ^ δ := by
      simp [pow_mul']
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hsub : δ + δ - j = (δ - j) + δ := by omega
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, hsub, add_comm δ k, add_comm δ (δ - j)]
  have hq_pow_pos : 0 < Fintype.card F ^ (m * δ) := pow_pos (by omega) _
  apply Nat.eq_of_mul_eq_mul_left hq_pow_pos
  calc Fintype.card F ^ (m * δ) * Nat.card (FullRankParam F s k)
      = Fintype.card F ^ (δ - m) *
          (Nat.card (FullRankParam F s k) *
            Fintype.card F ^ (∑ i : { i : Fin (m + 1) // i ≠ Fin.last m },
              (sPlus (Fin.last m) + 1 - sPlus i.1))) := by
        rw [← hexp_sum, pow_add]; ring
    _ = Fintype.card F ^ (δ - m) *
          Nat.card (EFix pb sPlus (Fin.last m) (lastDual pb (by omega))) := by
        rw [hEF_master, Nat.card_congr frEquiv]
    _ = Fintype.card F ^ (δ - m) *
          (Fintype.card F ^ (m * δ) *
            ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ k - Fintype.card F ^ (δ - j))) := by
        rw [hEF_val, hprod_factor]
    _ = Fintype.card F ^ (m * δ) *
          (Fintype.card F ^ (δ - m) *
            ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ k - Fintype.card F ^ (δ - j))) := by
        ring

/-! ### Part 5: Public theorems on matrices, fractions, and Cherly's conjecture over F_2 -/

/-- The set of `m`-times persymmetric `(∑ i, s i) × k` matrices over `F`. -/
def IsPersymmetric {F : Type*} {m : ℕ} (s : Fin m → ℕ) (k : ℕ)
    (M : Matrix (Fin (∑ i, s i)) (Fin k) F) : Prop :=
  ∃ a : PersymmetricParam F s k, persymmetricFinMatrix a = M

/-- The total number of `m`-times persymmetric `(∑ i, s i) × k` matrices over `F` is
`q ^ (∑ i, (s i + k - 1))`. -/
theorem card_persymmetric {F : Type*} [Fintype F] {m : ℕ} (s : Fin m → ℕ) (k : ℕ)
    (hs : ∀ i, 1 ≤ s i) (hk : 1 ≤ k) :
    Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) F // IsPersymmetric s k M } =
      Fintype.card F ^ (∑ i : Fin m, (s i + k - 1)) := by
  let e : PersymmetricParam F s k ≃
      { M : Matrix (Fin (∑ i, s i)) (Fin k) F // IsPersymmetric s k M } :=
    Equiv.ofBijective (fun a => ⟨persymmetricFinMatrix a, a, rfl⟩)
      ⟨fun a b h => persymmetricFinMatrix_injective hs hk (congrArg Subtype.val h),
       fun ⟨M, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

/-- Main Theorem (matrix count): the number of rank-`δ` `m`-times persymmetric `δ × k`
matrices over a finite field `F` of cardinality `q` is
`q ^ (δ - m) * ∏ j ∈ Finset.Icc 1 m, (q ^ k - q ^ (δ - j))`. -/
theorem card_fullRank_persymmetric {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → ℕ) (k : ℕ) (hs : ∀ i, 1 ≤ s i) (hδk : ∑ i, s i ≤ k) :
    Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) F //
        IsPersymmetric s k M ∧ M.rank = ∑ i, s i } =
      Fintype.card F ^ (∑ i, s i - m) *
        ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ k - Fintype.card F ^ (∑ i, s i - j)) := by
  have hk : 1 ≤ k := by
    have : 1 ≤ ∑ i, s i := by
      calc 1 ≤ s ⟨0, hm⟩ := hs ⟨0, hm⟩
        _ ≤ ∑ i, s i := Finset.single_le_sum (fun x _ => Nat.zero_le (s x)) (Finset.mem_univ _)
    omega
  let e : FullRankParam F s k ≃
      { M : Matrix (Fin (∑ i, s i)) (Fin k) F // IsPersymmetric s k M ∧ M.rank = ∑ i, s i } :=
    Equiv.ofBijective
      (fun a => ⟨persymmetricFinMatrix a.1, ⟨a.1, rfl⟩,
        by rw [persymmetricFinMatrix_rank, rank_eq_sum_iff_linearIndependent_row]; exact a.2⟩)
      ⟨fun a b h => Subtype.ext (persymmetricFinMatrix_injective hs hk (congrArg Subtype.val h)),
       fun ⟨M, ⟨a, ha⟩, hrk⟩ => by
         refine ⟨⟨a, (rank_eq_sum_iff_linearIndependent_row a).1 ?_⟩, Subtype.ext ha⟩
         rwa [← persymmetricFinMatrix_rank, ha]⟩
  rw [← Nat.card_congr e]
  exact card_fullRankParam hm s k hs hδk

/-- Square invertible count over any finite field `F`: when `∑ i, s i = k`, the number of
invertible `m`-times persymmetric `k × k` matrices is
`q ^ (k - m) * ∏ j ∈ Finset.Icc 1 m, (q ^ k - q ^ (k - j))`. -/
theorem card_invertible_persymmetric {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → ℕ) (k : ℕ) (hs : ∀ i, 1 ≤ s i) (hδ : ∑ i, s i = k) :
    Nat.card { M : Matrix (Fin k) (Fin k) F //
        (∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M) ∧ IsUnit M } =
      Fintype.card F ^ (k - m) *
        ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ k - Fintype.card F ^ (k - j)) := by
  have hk : 1 ≤ k := by
    have : 1 ≤ ∑ i, s i := by
      calc 1 ≤ s ⟨0, hm⟩ := hs ⟨0, hm⟩
        _ ≤ ∑ i, s i := Finset.single_le_sum (fun x _ => Nat.zero_le (s x)) (Finset.mem_univ _)
    omega
  let e : FullRankParam F s k ≃
      { M : Matrix (Fin k) (Fin k) F //
          (∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M) ∧ IsUnit M } :=
    Equiv.ofBijective
      (fun a => ⟨persymmetricSquareMatrix a.1 hδ, ⟨a.1, rfl⟩,
        (persymmetricSquareMatrix_isUnit_iff a.1 hδ).2
          ((rank_eq_sum_iff_linearIndependent_row a.1).2 a.2)⟩)
      ⟨fun a b h =>
        Subtype.ext (persymmetricSquareMatrix_injective hs hk hδ (congrArg Subtype.val h)),
       fun ⟨M, ⟨a, ha⟩, hu⟩ => by
         have hrk : (persymmetricMatrix a).rank = ∑ i, s i :=
           (persymmetricSquareMatrix_isUnit_iff a hδ).1 (ha.symm ▸ hu)
         exact ⟨⟨a, (rank_eq_sum_iff_linearIndependent_row a).1 hrk⟩, Subtype.ext ha⟩⟩
  rw [← Nat.card_congr e, card_fullRankParam hm s k hs hδ.le, hδ]

/-- Full-rank fraction over any finite field `F` of cardinality `q`: the ratio equals
`∏ j ∈ Finset.Icc 1 m, (1 - ((q : ℚ) ^ (k - δ + j))⁻¹)`, independent of the block heights `s`. -/
theorem fraction_fullRank_persymmetric {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → ℕ) (k : ℕ) (hs : ∀ i, 1 ≤ s i) (hδk : ∑ i, s i ≤ k) :
    (Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) F //
        IsPersymmetric s k M ∧ M.rank = ∑ i, s i } : ℚ) /
      (Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) F // IsPersymmetric s k M } : ℚ) =
      ∏ j ∈ Finset.Icc 1 m, (1 - ((Fintype.card F : ℚ) ^ (k - ∑ i, s i + j))⁻¹) := by
  set q := Fintype.card F
  set δ := ∑ i, s i
  have hδm : m ≤ δ := by
    calc m = ∑ _ : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, s i := Finset.sum_le_sum fun i _ => hs i
  have hk : 1 ≤ k := by omega
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [card_fullRank_persymmetric hm s k hs hδk, card_persymmetric s k hs hk]
  have hexp : ∑ i : Fin m, (s i + k - 1) = (δ - m) + m * k := by
    have h1 : ∑ i : Fin m, (s i + k - 1) + m = ∑ i : Fin m, (s i + k) := by
      have h2 : ∑ i : Fin m, (s i + k - 1) + ∑ _ : Fin m, 1 = ∑ i : Fin m, (s i + k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hs i; omega
      simpa using h2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    change ∑ i : Fin m, (s i + k - 1) + m = δ + m * k at h1
    omega
  rw [hexp, pow_add]
  push_cast
  have hcancel : ((q : ℚ) ^ (δ - m) * ∏ j ∈ Finset.Icc 1 m, ((q ^ k - q ^ (δ - j) : ℕ) : ℚ)) /
      ((q : ℚ) ^ (δ - m) * (q : ℚ) ^ (m * k)) =
      (∏ j ∈ Finset.Icc 1 m, ((q ^ k - q ^ (δ - j) : ℕ) : ℚ)) / (q : ℚ) ^ (m * k) :=
    mul_div_mul_left _ _ (pow_ne_zero _ hq0)
  rw [hcancel]
  have hpow_prod : (q : ℚ) ^ (m * k) = ∏ _j ∈ Finset.Icc 1 m, (q : ℚ) ^ k := by
    simp [pow_mul']
  rw [hpow_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hle_pow : q ^ (δ - j) ≤ q ^ k := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, sub_div, div_self (pow_ne_zero _ hq0)]
  congr 1
  have hqk : (q : ℚ) ^ k = (q : ℚ) ^ (δ - j) * (q : ℚ) ^ (k - δ + j) := by
    rw [← pow_add]; congr 1; omega
  rw [hqk, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0), one_div]

/-- Invertible fraction over any finite field `F` of cardinality `q`: when `∑ i, s i = k`,
the fraction of invertible `m`-times persymmetric `k × k` matrices is
`∏ j ∈ Finset.Icc 1 m, (1 - ((q : ℚ) ^ j)⁻¹)`. -/
theorem fraction_invertible_persymmetric {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → ℕ) (k : ℕ) (hs : ∀ i, 1 ≤ s i) (hδ : ∑ i, s i = k) :
    (Nat.card { M : Matrix (Fin k) (Fin k) F //
        (∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M) ∧ IsUnit M } : ℚ) /
      (Nat.card { M : Matrix (Fin k) (Fin k) F //
        ∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M } : ℚ) =
      ∏ j ∈ Finset.Icc 1 m, (1 - ((Fintype.card F : ℚ) ^ j)⁻¹) := by
  have hk : 1 ≤ k := by
    have : 1 ≤ ∑ i, s i := by
      calc 1 ≤ s ⟨0, hm⟩ := hs ⟨0, hm⟩
        _ ≤ ∑ i, s i := Finset.single_le_sum (fun x _ => Nat.zero_le (s x)) (Finset.mem_univ _)
    omega
  have hnum : Nat.card { M : Matrix (Fin k) (Fin k) F //
        (∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M) ∧ IsUnit M } =
      Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) F //
        IsPersymmetric s k M ∧ M.rank = ∑ i, s i } := by
    rw [card_invertible_persymmetric hm s k hs hδ, card_fullRank_persymmetric hm s k hs hδ.le, hδ]
  have hden : Nat.card { M : Matrix (Fin k) (Fin k) F //
        ∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M } =
      Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) F // IsPersymmetric s k M } := by
    let e1 : PersymmetricParam F s k ≃
        { M : Matrix (Fin k) (Fin k) F //
          ∃ a : PersymmetricParam F s k, persymmetricSquareMatrix a hδ = M } :=
      Equiv.ofBijective (fun a => ⟨persymmetricSquareMatrix a hδ, a, rfl⟩)
        ⟨fun a b h => persymmetricSquareMatrix_injective hs hk hδ (congrArg Subtype.val h),
         fun ⟨M, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    let e2 : PersymmetricParam F s k ≃
        { M : Matrix (Fin (∑ i, s i)) (Fin k) F // IsPersymmetric s k M } :=
      Equiv.ofBijective (fun a => ⟨persymmetricFinMatrix a, a, rfl⟩)
        ⟨fun a b h => persymmetricFinMatrix_injective hs hk (congrArg Subtype.val h),
         fun ⟨M, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    rw [← Nat.card_congr e1, ← Nat.card_congr e2]
  rw [hnum, hden, fraction_fullRank_persymmetric hm s k hs hδ.le, hδ]
  simp

/-- Cherly's Conjecture (arXiv:1008.4048, eq. 2.1): the number of rank-`δ` `m`-times
persymmetric `δ × k` matrices over `F_2 = ZMod 2` is
`2 ^ (δ - m) * ∏ j ∈ Finset.Icc 1 m, (2 ^ k - 2 ^ (δ - j))`. -/
theorem cherly_conjecture_F2 {m : ℕ} (hm : 1 ≤ m) (s : Fin m → ℕ) (k : ℕ)
    (hs : ∀ i, 1 ≤ s i) (hδk : ∑ i, s i ≤ k) :
    Nat.card { M : Matrix (Fin (∑ i, s i)) (Fin k) (ZMod 2) //
        IsPersymmetric s k M ∧ M.rank = ∑ i, s i } =
      2 ^ (∑ i, s i - m) *
        ∏ j ∈ Finset.Icc 1 m, (2 ^ k - 2 ^ (∑ i, s i - j)) := by
  simpa [ZMod.card] using card_fullRank_persymmetric (F := ZMod 2) hm s k hs hδk

/-- Cherly's invertible fraction formula (arXiv:1008.4048, Abstract): the fraction of invertible
`m`-times persymmetric `k × k` matrices over `F_2 = ZMod 2` is
`∏ j ∈ Finset.Icc 1 m, (1 - ((2 : ℚ) ^ j)⁻¹)`. -/
theorem cherly_invertible_fraction_F2 {m : ℕ} (hm : 1 ≤ m) (s : Fin m → ℕ) (k : ℕ)
    (hs : ∀ i, 1 ≤ s i) (hδ : ∑ i, s i = k) :
    (Nat.card { M : Matrix (Fin k) (Fin k) (ZMod 2) //
        (∃ a : PersymmetricParam (ZMod 2) s k, persymmetricSquareMatrix a hδ = M) ∧
          IsUnit M } : ℚ) /
      (Nat.card { M : Matrix (Fin k) (Fin k) (ZMod 2) //
        ∃ a : PersymmetricParam (ZMod 2) s k, persymmetricSquareMatrix a hδ = M } : ℚ) =
      ∏ j ∈ Finset.Icc 1 m, (1 - ((2 : ℚ) ^ j)⁻¹) := by
  simpa [ZMod.card] using fraction_invertible_persymmetric (F := ZMod 2) hm s k hs hδ

end PersymmetricRank
