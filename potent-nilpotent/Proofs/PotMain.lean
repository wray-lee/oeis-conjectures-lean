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

public import Papers.arxiv_2102_10460.MainDecomposition
public import Proofs.PotCorner

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

/-!
# Potent Plus Nilpotent of Order at most m: Global Theorem, Bound Conjecture, Sharpness

Generalization of the square-zero main theorem to nilpotent order m: every matrix over a
finite commutative ring whose Jacobson radical satisfies Ring.jacobson R ^ m = bot (with
2 <= m) is a sum of a potent matrix and a nilpotent matrix of order at most m. Specializing
to R = ZMod (p ^ m) settles the potent nilpotent bound conjecture of Danchev, García and
Gómez Lozano. The bound is sharp (the scalar matrix p . 1 over ZMod (p ^ m) needs order
m), and the characteristic-p^m analogue for arbitrary finite commutative rings is false,
witnessed by the scalar matrix of the class of X in ZMod (p ^ m)[X] / (X ^ (k + 1)).
-/

@[expose] public section

namespace PotentNilp

open Papers.arxiv_2102_10460

/-! ### The central nilpotent obstruction -/

/-- A central element A with A ^ r = 0 that is potent plus nilpotent of order at most k
satisfies A ^ k = 0: the potent part P = A - N is nilpotent of index r + k - 1 by the
binomial theorem, and a potent element that is nilpotent must vanish. -/
theorem pow_eq_zero_of_central_isPotentAddNilpotentOrderLE {S : Type*} [Ring S] {A : S}
    (hA : ∀ x : S, Commute A x) {r : ℕ} (hAr : A ^ r = 0) {k : ℕ}
    (hk : IsPotentAddNilpotentOrderLE k A) : A ^ k = 0 := by
  obtain ⟨P, N, ⟨t, ht2, htPt⟩, hNk, hsum⟩ := hk
  have hP_eq : P = A + (-N) := by
    rw [← sub_eq_add_neg]
    exact eq_sub_of_add_eq hsum.symm
  have hcomm : Commute A (-N) := (hA N).neg_right
  have hnegpow : (-N) ^ k = 0 := by rw [neg_pow, hNk, mul_zero]
  have hPT : P ^ (r + k - 1) = 0 := by
    rw [hP_eq, hcomm.add_pow]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < r + k - 1 + 1 := Finset.mem_range.mp hi
    by_cases hir : r ≤ i
    · simp only [pow_eq_zero_of_le hir hAr, zero_mul, mul_zero]
    · have hkle : k ≤ r + k - 1 - i := by omega
      simp only [pow_eq_zero_of_le hkle hnegpow, mul_zero, zero_mul]
  have hPm_obj : IsMPotent t P := ⟨ht2, htPt⟩
  have hP_iter : P = P ^ (1 + (r + k) * (t - 1)) :=
    (hPm_obj.pow_one_add_mul_sub_one (r + k)).symm
  have hmul1 : (r + k) * 1 ≤ (r + k) * (t - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hle : r + k - 1 ≤ 1 + (r + k) * (t - 1) := by omega
  have hP0 : P = 0 := hP_iter.trans (pow_eq_zero_of_le hle hPT)
  have hAeq : A = N := by rw [hsum, hP0, zero_add]
  rw [hAeq]
  exact hNk

/-! ### Transport of the decomposition property -/

/-- Ring equivalences preserve and reflect being potent plus nilpotent of order at most m. -/
theorem ringEquiv_isPotentAddNilpotentOrderLE_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {m : ℕ} {a : R} :
    IsPotentAddNilpotentOrderLE m (e a) ↔ IsPotentAddNilpotentOrderLE m a := by
  constructor
  · rintro ⟨P, N, hP, hN, hsum⟩
    refine ⟨e.symm P, e.symm N, (ringEquiv_isPotent_iff e.symm).mpr hP, ?_, ?_⟩
    · apply e.injective
      rw [map_pow, RingEquiv.apply_symm_apply, hN, map_zero]
    · apply e.injective
      rw [map_add, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← hsum]
  · rintro ⟨P, N, hP, hN, hsum⟩
    refine ⟨e P, e N, (ringEquiv_isPotent_iff e).mpr hP, ?_, ?_⟩
    · rw [← map_pow, hN, map_zero]
    · rw [← map_add, ← hsum]

/-- Over a finite index type, a tuple is potent plus nilpotent of order at most m
iff every component is. -/
theorem isPotentAddNilpotentOrderLE_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] {m : ℕ} {a : ∀ i, R i} :
    IsPotentAddNilpotentOrderLE m a ↔ ∀ i, IsPotentAddNilpotentOrderLE m (a i) := by
  classical
  constructor
  · rintro ⟨p, n, hp, hn, ha⟩ i
    refine ⟨p i, n i, (isPotent_pi_iff.mp hp) i, ?_, congrFun ha i⟩
    have h := congrFun hn i
    simpa using h
  · intro ha
    choose p n hp hn hsum using ha
    refine ⟨p, n, IsPotent.pi hp, ?_, funext hsum⟩
    funext i
    rw [Pi.pow_apply]
    exact hn i

/-! ### Local factors of the Artinian decomposition -/

private lemma isUnit_mk_of_notMem_maximal_pow {R : Type*} [CommRing R] (I : MaximalSpectrum R)
    {m : ℕ} {x : R} (hx : x ∉ I.asIdeal) :
    IsUnit (Ideal.Quotient.mk (I.asIdeal ^ m) x) := by
  have hlt : I.asIdeal < Ideal.span {x} ⊔ I.asIdeal := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    apply hx
    rw [heq]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have htop : Ideal.span {x} ⊔ I.asIdeal = ⊤ := by
    by_contra hne
    exact hlt.ne (I.isMaximal.eq_of_le hne le_sup_right)
  have hmem1 : (1 : R) ∈ Ideal.span {x} ⊔ I.asIdeal := htop ▸ Submodule.mem_top
  obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.mp hmem1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu
  have hsub : 1 - x * a = y := by
    rw [← huy, ha]
    ring
  have hsq : (1 - x * a) ^ m ∈ I.asIdeal ^ m := by
    rw [hsub]
    exact Ideal.pow_mem_pow hy m
  have hgeom : ∀ t : ℕ, x * a * (∑ j ∈ Finset.range t, (1 - x * a) ^ j) =
      1 - (1 - x * a) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  let b : R := a * ∑ j ∈ Finset.range m, (1 - x * a) ^ j
  have hxb : 1 - x * b = (1 - x * a) ^ m := by
    calc
      1 - x * b = 1 - (1 - (1 - x * a) ^ m) := by
        simp only [b]
        rw [← mul_assoc, hgeom m]
      _ = (1 - x * a) ^ m := by ring
  have hmul : Ideal.Quotient.mk (I.asIdeal ^ m) x * Ideal.Quotient.mk (I.asIdeal ^ m) b = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (I.asIdeal ^ m)), ← map_sub]
    rw [← neg_eq_zero, ← map_neg, neg_sub, Ideal.Quotient.eq_zero_iff_mem, hxb]
    exact hsq
  exact IsUnit.of_mul_eq_one _ hmul

private lemma isLocalRing_quotient_maximalIdeal_pow {R : Type*} [CommRing R]
    (I : MaximalSpectrum R) {m : ℕ} (hm0 : m ≠ 0) :
    IsLocalRing (R ⧸ I.asIdeal ^ m) := by
  have hne : I.asIdeal ^ m ≠ ⊤ :=
    ne_top_of_le_ne_top I.isMaximal.ne_top (Ideal.pow_le_self hm0)
  have _ : Nontrivial (R ⧸ I.asIdeal ^ m) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun xbar ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  by_cases hx : x ∈ I.asIdeal
  · right
    have h1x : 1 - x ∉ I.asIdeal := by
      intro hmem
      have h1 : (1 : R) ∈ I.asIdeal := by
        simpa using I.asIdeal.add_mem hmem hx
      exact I.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    rw [← map_one (Ideal.Quotient.mk (I.asIdeal ^ m)), ← map_sub]
    exact isUnit_mk_of_notMem_maximal_pow I h1x
  · left
    exact isUnit_mk_of_notMem_maximal_pow I hx

private lemma maximalIdeal_pow_quotient_maximalIdeal_pow {R : Type*} [CommRing R]
    (I : MaximalSpectrum R) {m : ℕ} (hm0 : m ≠ 0) :
    @IsLocalRing.maximalIdeal (R ⧸ I.asIdeal ^ m) _ (isLocalRing_quotient_maximalIdeal_pow I hm0) ^ m =
      ⊥ := by
  let _ := isLocalRing_quotient_maximalIdeal_pow I hm0
  have hle : IsLocalRing.maximalIdeal (R ⧸ I.asIdeal ^ m) ≤
      Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ m)) I.asIdeal := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy
    have hxI : x ∈ I.asIdeal := by
      by_contra hnot
      exact hy (isUnit_mk_of_notMem_maximal_pow I hnot)
    exact Ideal.mem_map_of_mem _ hxI
  have hpow : ∀ t : ℕ, (IsLocalRing.maximalIdeal (R ⧸ I.asIdeal ^ m)) ^ t ≤
      (Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ m)) I.asIdeal) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ, Ideal.mul_le]
      intro u hu v hv
      exact Ideal.mul_mem_mul (ih hu) (hle hv)
  have hKbot : (Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ m)) I.asIdeal) ^ m ≤ ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
  exact le_antisymm (le_trans (hpow m) hKbot) bot_le

private noncomputable def finiteCommRingEquivPiQuotMaximalPow {R : Type*} [CommRing R] [Finite R]
    {m : ℕ} (hJ : Ring.jacobson R ^ m = ⊥) :
    R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ m := by
  have : IsArtinianRing R := isArtinian_of_finite
  have hnil : nilradical R = Ring.jacobson R := by
    rw [nilradical, ← IsArtinianRing.jacobson_eq_radical, Ideal.zero_eq_bot, Ideal.jacobson_bot]
  have hnil2 : nilradical R ^ m = ⊥ := by rw [hnil, hJ]
  exact ((AlgEquiv.quotientBot R R).symm.toRingEquiv).trans
    ((Ideal.quotEquivOfEq hnil2.symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R m).toRingEquiv)

/-! ### The global theorem -/

/-- Every matrix over a finite commutative ring whose Jacobson radical satisfies
Ring.jacobson R ^ m = ⊥ (with 2 ≤ m) is a sum of a potent matrix and a nilpotent matrix
of order at most m. -/
theorem isPotentAddNilpotentOrderLE_matrix_of_jacobson_pow_eq_bot {R ι : Type*} [CommRing R]
    [Finite R] [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 2 ≤ m)
    (hJ : Ring.jacobson R ^ m = ⊥) (A : Matrix ι ι R) :
    IsPotentAddNilpotentOrderLE m A := by
  have : IsArtinianRing R := isArtinian_of_finite
  let eR := finiteCommRingEquivPiQuotMaximalPow hJ
  let eqv : Matrix ι ι R ≃+* ∀ I : MaximalSpectrum R, Matrix ι ι (R ⧸ I.asIdeal ^ m) :=
    eR.mapMatrix.trans Matrix.piRingEquiv
  rw [← ringEquiv_isPotentAddNilpotentOrderLE_iff eqv, isPotentAddNilpotentOrderLE_pi_iff]
  intro I
  let _ : IsLocalRing (R ⧸ I.asIdeal ^ m) :=
    isLocalRing_quotient_maximalIdeal_pow I (by omega)
  have : Finite (R ⧸ I.asIdeal ^ m) := Quotient.finite _
  exact isPotentAddNilpotentOrderLE_matrix_of_isLocalRing_pow hm
    (maximalIdeal_pow_quotient_maximalIdeal_pow I (by omega)) (eqv A I)

/-! ### The bound conjecture over ZMod (p ^ m) -/

/-- For every prime p and 1 ≤ m, the Jacobson radical of ZMod (p ^ m) satisfies
Ring.jacobson (ZMod (p ^ m)) ^ m = ⊥. -/
theorem jacobson_pow_zmod_prime_pow_eq_bot {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Ring.jacobson (ZMod (p ^ m)) ^ m = ⊥ := by
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have _ : IsArtinianRing (ZMod (p ^ m)) := isArtinian_of_finite
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson (ZMod (p ^ m))
  have hdvd_of_mem : ∀ x : ZMod (p ^ m), x ∈ Ring.jacobson (ZMod (p ^ m)) → p ∣ x.val := by
    intro x hx
    have hxk : x ^ k = 0 := Ideal.pow_eq_zero_of_mem hk le_rfl hx
    have hx_cast : ((x.val ^ k : ℕ) : ZMod (p ^ m)) = 0 := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, hxk]
    have hdiv_sq : p ^ m ∣ x.val ^ k := (ZMod.natCast_eq_zero_iff (x.val ^ k) (p ^ m)).mp hx_cast
    have hdiv_p : p ∣ x.val ^ k :=
      dvd_trans ⟨p ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm]⟩ hdiv_sq
    exact hp.dvd_of_dvd_pow hdiv_p
  have hle : Ring.jacobson (ZMod (p ^ m)) ≤ Ideal.span {(p : ZMod (p ^ m))} := by
    intro x hx
    obtain ⟨q, hq⟩ := hdvd_of_mem x hx
    rw [Ideal.mem_span_singleton]
    refine ⟨((q : ℕ) : ZMod (p ^ m)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hq]
    exact Nat.cast_mul p q
  have hpow : ∀ t : ℕ, (Ring.jacobson (ZMod (p ^ m))) ^ t ≤
      (Ideal.span {(p : ZMod (p ^ m))}) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ, Ideal.mul_le]
      intro u hu v hv
      exact Ideal.mul_mem_mul (ih hu) (hle hv)
  have hspan : ∀ t : ℕ, (Ideal.span {(p : ZMod (p ^ m))}) ^ t =
      Ideal.span {((p : ZMod (p ^ m))) ^ t} := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ, ih, Ideal.span_singleton_mul_span_singleton]
  have hz : ((p : ZMod (p ^ m))) ^ m = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ m) (p ^ m)).mpr (dvd_refl _)
  have hbot : (Ideal.span {(p : ZMod (p ^ m))}) ^ m = ⊥ := by
    rw [hspan m, hz]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  exact le_antisymm (le_trans (hpow m) (le_of_eq hbot)) bot_le

/-- Settlement of the potent nilpotent bound conjecture of Danchev, García and Gómez
Lozano: for every m, n ≥ 2 and prime p, every n × n matrix over ZMod (p ^ m) is a sum of
a potent matrix and a nilpotent matrix of order at most m. -/
theorem potentNilpotentBoundConjecture : PotentNilpotentBoundConjecture := by
  rw [potentNilpotentBoundConjecture_iff]
  intro m n p hm _hn hp A
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  exact isPotentAddNilpotentOrderLE_matrix_of_jacobson_pow_eq_bot hm
    (jacobson_pow_zmod_prime_pow_eq_bot hp (by omega)) A

/-! ### Sharpness of the bound -/

/-- The nilpotency bound m is sharp for every 2 ≤ m, 1 ≤ n and prime p: the scalar
matrix (p : ZMod (p ^ m)) • 1 is potent plus nilpotent of order at most m (it is itself
nilpotent of order m), but not of order at most m - 1. -/
theorem sharpness_potentNilpotentBound {m n p : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hp : p.Prime) :
    let A : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) := (p : ZMod (p ^ m)) • 1
    IsPotentAddNilpotentOrderLE m A ∧ ¬ IsPotentAddNilpotentOrderLE (m - 1) A := by
  let A : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) := (p : ZMod (p ^ m)) • 1
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hA_eq : A = algebraMap (ZMod (p ^ m)) (Matrix (Fin n) (Fin n) (ZMod (p ^ m)))
      (p : ZMod (p ^ m)) := by
    ext i j
    by_cases hij : i = j <;> simp [A, hij, Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  have hz : ((p : ZMod (p ^ m))) ^ m = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ m) (p ^ m)).mpr (dvd_refl _)
  have hAm : A ^ m = 0 := by
    rw [hA_eq, ← map_pow, hz, map_zero]
  have hAm1 : A ^ (m - 1) ≠ 0 := by
    rw [hA_eq]
    intro hsq
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hsq
    simp only [← map_pow, Matrix.algebraMap_matrix_apply, ite_true, Matrix.zero_apply] at h00
    have hcast : ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = 0 := by
      rw [Nat.cast_pow]
      exact h00
    have hdvd : p ^ m ∣ p ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hpos : 0 < p ^ (m - 1) := pow_pos hp.pos _
    have hlt : p ^ (m - 1) < p ^ m := pow_lt_pow_right₀ hp.one_lt (by omega)
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  refine ⟨isPotentAddNilpotentOrderLE_of_pow_eq_zero hAm, ?_⟩
  intro hdecomp
  have hA0 : A ^ (m - 1) = 0 := by
    apply pow_eq_zero_of_central_isPotentAddNilpotentOrderLE _ hAm hdecomp
    intro x
    rw [hA_eq]
    exact Algebra.commutes _ x
  exact hAm1 hA0

/-! ### Failure of the characteristic-p^m analogue -/

/-- The finite commutative ring ZMod (p ^ m)[X] / (X ^ (k + 1)). -/
abbrev PotCounterRing (p m k : ℕ) : Type :=
  Polynomial (ZMod (p ^ m)) ⧸
    Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1)} :
      Set (Polynomial (ZMod (p ^ m))))

/-- Residue class of X in PotCounterRing p m k. -/
noncomputable def potCounterElem (p m k : ℕ) : PotCounterRing p m k :=
  Ideal.Quotient.mk _ Polynomial.X

/-- PotCounterRing p m k is finite for prime p. -/
theorem finite_potCounterRing {p m k : ℕ} (hp : p.Prime) : Finite (PotCounterRing p m k) := by
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let toVec : PotCounterRing p m k → (Fin (k + 1) → ZMod (p ^ m)) :=
    Quotient.lift (fun f i ↦ f.coeff i.1) fun f g hfg ↦ by
      have hmem : f - g ∈
          Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1)} :
            Set (Polynomial (ZMod (p ^ m)))) :=
        (Submodule.quotientRel_def _).mp hfg
      have hdvd : (Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1) ∣ f - g :=
        Ideal.mem_span_singleton.mp hmem
      have hcoeff := Polynomial.X_pow_dvd_iff.mp hdvd
      ext i
      have hi : (f - g).coeff i.1 = 0 := hcoeff i.1 i.2
      rw [Polynomial.coeff_sub] at hi
      exact sub_eq_zero.mp hi
  have hinj : Function.Injective toVec := by
    intro x y hxy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcoeff : ∀ d < k + 1, (f - g).coeff d = 0 := fun d hd ↦ by
      rw [Polynomial.coeff_sub, sub_eq_zero]
      exact congrFun hxy ⟨d, hd⟩
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr (Polynomial.X_pow_dvd_iff.mpr hcoeff)
  exact Finite.of_injective toVec hinj

/-- PotCounterRing p m k has characteristic p ^ m for prime p and 1 ≤ m. -/
theorem charP_potCounterRing {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    CharP (PotCounterRing p m k) (p ^ m) := by
  have hm0 : m ≠ 0 := by omega
  let _ : Nontrivial (ZMod (p ^ m)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt hm0).ne'
  refine ⟨fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
  · have hj_eq : Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1)} :
          Set (Polynomial (ZMod (p ^ m)))))
        (Polynomial.C (j : ZMod (p ^ m))) = 0 := by
      have hC : Polynomial.C (j : ZMod (p ^ m)) = ((j : ℕ) : Polynomial (ZMod (p ^ m))) := by simp
      rw [hC, map_natCast]
      exact hj
    have hdvd : (Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1) ∣
        Polynomial.C (j : ZMod (p ^ m)) :=
      Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hj_eq)
    by_contra hpj
    have hj_ne : (j : ZMod (p ^ m)) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hC_ne : Polynomial.C (j : ZMod (p ^ m)) ≠ 0 := Polynomial.C_ne_zero.mpr hj_ne
    have hlt : (Polynomial.C (j : ZMod (p ^ m))).natDegree <
        ((Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1)).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      omega
    exact (Polynomial.monic_X_pow (k + 1)).not_dvd_of_natDegree_lt hC_ne hlt hdvd
  · have hj0 : (j : ZMod (p ^ m)) = 0 := (ZMod.natCast_eq_zero_iff j (p ^ m)).mpr hj
    calc
      (j : PotCounterRing p m k) = Ideal.Quotient.mk _ ((j : ℕ) : Polynomial (ZMod (p ^ m))) := by
          rw [map_natCast]
      _ = Ideal.Quotient.mk _ (Polynomial.C (j : ZMod (p ^ m))) := by simp
      _ = 0 := by rw [hj0, Polynomial.C_0, map_zero]

/-- The k-th power of the class of X in PotCounterRing p m k is nonzero. -/
theorem potCounterElem_pow_ne_zero {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    potCounterElem p m k ^ k ≠ 0 := by
  have hm0 : m ≠ 0 := by omega
  let _ : Nontrivial (ZMod (p ^ m)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt hm0).ne'
  intro hsq
  have hsq' : Ideal.Quotient.mk
      (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1)} :
        Set (Polynomial (ZMod (p ^ m)))))
      ((Polynomial.X : Polynomial (ZMod (p ^ m))) ^ k) = 0 := by
    rw [map_pow]
    exact hsq
  have hdvd : (Polynomial.X : Polynomial (ZMod (p ^ m))) ^ (k + 1) ∣
      (Polynomial.X : Polynomial (ZMod (p ^ m))) ^ k :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hsq')
  have hcoeff := Polynomial.X_pow_dvd_iff.mp hdvd k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_X_pow_self] at hcoeff
  exact one_ne_zero hcoeff

/-- The (k + 1)-th power of the class of X in PotCounterRing p m k vanishes. -/
theorem potCounterElem_pow_succ_eq_zero (p m k : ℕ) : potCounterElem p m k ^ (k + 1) = 0 := by
  rw [potCounterElem, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Negative answer to the characteristic question: for every 2 ≤ m, 1 ≤ n, prime p and
1 ≤ k, there is a finite commutative ring of characteristic p ^ m carrying an n × n
matrix that is not a sum of a potent matrix and a nilpotent of order at most k (namely
ZMod (p ^ m)[X] / (X ^ (k + 1)) and the scalar matrix of the class of X). -/
theorem exists_finite_commRing_charP_prime_pow_not_isPotentAddNilpotentOrderLE {m n p k : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ (R : Type) (_ : CommRing R), Finite R ∧ CharP R (p ^ m) ∧
      ∃ A : Matrix (Fin n) (Fin n) R, ¬ IsPotentAddNilpotentOrderLE k A := by
  refine ⟨PotCounterRing p m k, inferInstance, finite_potCounterRing hp,
    charP_potCounterRing hp (by omega), ?_⟩
  refine ⟨algebraMap (PotCounterRing p m k)
    (Matrix (Fin n) (Fin n) (PotCounterRing p m k)) (potCounterElem p m k), ?_⟩
  intro hdecomp
  have hcentral : ∀ x : Matrix (Fin n) (Fin n) (PotCounterRing p m k),
      Commute (algebraMap (PotCounterRing p m k)
        (Matrix (Fin n) (Fin n) (PotCounterRing p m k)) (potCounterElem p m k)) x :=
    fun x ↦ Algebra.commutes _ x
  have hpow : (algebraMap (PotCounterRing p m k)
      (Matrix (Fin n) (Fin n) (PotCounterRing p m k)) (potCounterElem p m k)) ^ (k + 1) = 0 := by
    rw [← map_pow, potCounterElem_pow_succ_eq_zero, map_zero]
  have hA0 : (algebraMap (PotCounterRing p m k)
      (Matrix (Fin n) (Fin n) (PotCounterRing p m k)) (potCounterElem p m k)) ^ k = 0 :=
    pow_eq_zero_of_central_isPotentAddNilpotentOrderLE hcentral hpow hdecomp
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) (PotCounterRing p m k) ↦
    M ⟨0, hn⟩ ⟨0, hn⟩) hA0
  simp only [← map_pow, Matrix.algebraMap_matrix_apply, ite_true, Matrix.zero_apply] at h00
  exact potCounterElem_pow_ne_zero hp (by omega) h00

end PotentNilp
