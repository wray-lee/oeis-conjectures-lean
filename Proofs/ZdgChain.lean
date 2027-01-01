import Proofs.ZdgQuaternion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Clique numbers of zero-divisor graphs of `2 × 2` matrices over finite chain rings

For a finite commutative chain ring `R` with residue field of size `q` and nilpotency index `t`,
the zero-divisor graph of `M₂(R)` has clique number `q ^ (2 t) - 1` if `t` is even and
`q ^ (2 t - 1) + 1` if `t` is odd.  For odd primes this determines the clique number of the
zero-divisor graph of the Lipschitz quaternions modulo `p ^ t`.
-/

namespace ZdgChain

open Matrix Finset
open scoped Classical

universe u

/-- A finite chain ring, presented by a generator `π` of the ideal of non-units with nilpotency
index `t`; `q` is the size of the residue field. -/
structure Chain {R : Type u} [CommRing R] (π : R) (t q : ℕ) : Prop where
  one_le : 1 ≤ t
  nonunit : ∀ x : R, ¬IsUnit x ↔ π ∣ x
  pow : π ^ t = 0
  ne : π ^ (t - 1) ≠ 0
  card : Nat.card R = q ^ t

section Ring

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

theorem Chain.nontrivial (h : Chain π t q) : Nontrivial R := ⟨⟨_, 0, h.ne⟩⟩

theorem Chain.two_le (h : Chain π t q) : 2 ≤ q := by
  have := h.nontrivial
  have h1 : 1 < Nat.card R := Finite.one_lt_card
  rw [h.card] at h1
  by_contra hq
  have : q ^ t ≤ 1 ^ t := Nat.pow_le_pow_left (by omega) t
  rw [one_pow] at this
  omega

theorem Chain.eq_unit_mul (h : Chain π t q) {x : R} (hx : x ≠ 0) :
    ∃ j < t, ∃ u : Rˣ, x = u * π ^ j := by
  classical
  set j := Nat.findGreatest (fun i => π ^ i ∣ x) t with hjdef
  have hj : π ^ j ∣ x :=
    Nat.findGreatest_spec (P := fun i => π ^ i ∣ x) (m := 0) (Nat.zero_le _) (by simp)
  have hjt : j < t := by
    refine lt_of_le_of_ne (Nat.findGreatest_le t) fun e => hx ?_
    rw [e, h.pow] at hj
    exact zero_dvd_iff.mp hj
  obtain ⟨y, hy⟩ := hj
  refine ⟨j, hjt, ?_⟩
  have hu : IsUnit y := by
    by_contra hu
    obtain ⟨z, hz⟩ := (h.nonunit y).1 hu
    have : π ^ (j + 1) ∣ x := ⟨z, by rw [hy, hz, pow_succ, mul_assoc]⟩
    exact Nat.findGreatest_is_greatest (P := fun i => π ^ i ∣ x) (k := j + 1) (n := t)
      (by omega) hjt this
  exact ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]; exact hy⟩

theorem Chain.pow_mul_eq_zero (h : Chain π t q) {i : ℕ} (hi : i ≤ t) (x : R) :
    π ^ i * x = 0 ↔ π ^ (t - i) ∣ x := by
  constructor
  · intro hx
    by_cases h0 : x = 0
    · simp [h0]
    obtain ⟨j, hj, v, rfl⟩ := h.eq_unit_mul h0
    have h1 : π ^ (i + j) = 0 := by
      have : (v : R) * π ^ (i + j) = 0 := by rw [← hx, pow_add]; ring
      exact (v.isUnit.mul_right_eq_zero).1 this
    have h2 : t ≤ i + j := by
      by_contra h2
      refine h.ne ?_
      rw [show t - 1 = (t - 1 - (i + j)) + (i + j) by omega, pow_add, h1, mul_zero]
    exact (pow_dvd_pow π (by omega)).mul_left _
  · rintro ⟨c, rfl⟩
    rw [← mul_assoc, ← pow_add, show i + (t - i) = t by omega, h.pow, zero_mul]

/-- The multiples of `a`. -/
noncomputable def dv (a : R) : Finset R := univ.filter (a ∣ ·)

theorem Chain.card_dv (h : Chain π t q) {i : ℕ} (hi : i ≤ t) :
    (dv (π ^ i)).card = q ^ (t - i) := by
  classical
  have mem : ∀ (a x : R), x ∈ dv a ↔ a ∣ x := fun a x => by simp [dv]
  set r := Nat.card (R ⧸ Ideal.span {π}) with hr
  have hs := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {π}))
  set s := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {π}))
  have step : ∀ i < t, (dv (π ^ i)).card = r * (dv (π ^ (i + 1))).card := by
    intro i hi
    let f : (R ⧸ Ideal.span {π}) × dv (π ^ (i + 1)) → dv (π ^ i) := fun p =>
      ⟨π ^ i * s p.1 + p.2.1, (mem _ _).2 (dvd_add (dvd_mul_right _ _)
        (dvd_trans (pow_dvd_pow π (by omega)) ((mem _ _).1 p.2.2)))⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨c, w, hw⟩ ⟨c', w', hw'⟩ e
        have e' : π ^ i * s c + w = π ^ i * s c' + w' := congrArg Subtype.val e
        obtain ⟨d, hd⟩ := dvd_sub ((mem _ _).1 hw') ((mem _ _).1 hw)
        have h0 : π ^ i * (s c - s c' - π * d) = 0 := by
          rw [pow_succ] at hd
          linear_combination e' + hd
        have h1 : π ∣ s c - s c' - π * d :=
          dvd_trans (dvd_pow_self π (by omega)) ((h.pow_mul_eq_zero (by omega) _).1 h0)
        have h2 : π ∣ s c - s c' := by
          have := dvd_add h1 (dvd_mul_right π d)
          rwa [sub_add_cancel] at this
        have hc : c = c' := by
          rw [← hs c, ← hs c', Ideal.Quotient.eq, Ideal.mem_span_singleton]
          exact h2
        subst hc
        have : w = w' := add_left_cancel e'
        subst this
        rfl
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := (mem _ _).1 hx
        have h1 : π ∣ y - s (Ideal.Quotient.mk _ y) := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hs]
        refine ⟨(Ideal.Quotient.mk _ y,
          ⟨π ^ i * (y - s (Ideal.Quotient.mk _ y)), (mem _ _).2 ?_⟩), Subtype.ext ?_⟩
        · rw [pow_succ]; exact mul_dvd_mul_left _ h1
        · change π ^ i * s _ + π ^ i * (y - s _) = x
          rw [hy]; ring
    have := Nat.card_eq_of_bijective f hf
    rw [Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard] at this
    exact this.symm
  have down : ∀ j ≤ t, (dv (π ^ (t - j))).card = r ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have : dv (π ^ (t - 0)) = {0} := by
        ext x
        rw [mem, Nat.sub_zero, h.pow, zero_dvd_iff, mem_singleton]
      rw [this, card_singleton, pow_zero]
    | succ j ih =>
      intro hj
      rw [step (t - (j + 1)) (by omega), show t - (j + 1) + 1 = t - j by omega, ih (by omega),
        pow_succ, mul_comm]
  have hR : (dv (π ^ (t - t))).card = q ^ t := by
    have : dv (π ^ (t - t)) = univ := by
      ext x
      simp [mem]
    rw [this, card_univ, ← Nat.card_eq_fintype_card, h.card]
  have hrq : r = q := by
    have := h.one_le
    exact Nat.pow_left_injective (by omega : t ≠ 0) ((down t le_rfl).symm.trans hR)
  have := down (t - i) (by omega)
  rwa [show t - (t - i) = i by omega, hrq] at this

theorem Chain.card_dv_self (h : Chain π t q) : (dv π).card = q ^ (t - 1) := by
  have := h.card_dv h.one_le
  rwa [pow_one] at this

theorem Chain.card_units_le (h : Chain π t q) :
    (univ.filter fun x : R => IsUnit x).card + q ^ (t - 1) ≤ q ^ t := by
  have e : (univ.filter fun x : R => IsUnit x) = univ \ dv π := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, dv, ← h.nonunit x, not_not]
  rw [e, ← h.card_dv_self, card_sdiff_add_card_eq_card (subset_univ _), card_univ,
    ← Nat.card_eq_fintype_card, h.card]

/-! ### Matrices -/

/-- The normal form `diag(1, d)`. -/
def E (d : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, d]

omit [Fintype R] [DecidableEq R] in
theorem E_mul_eq_zero (d : R) (z : Matrix (Fin 2) (Fin 2) R) :
    E d * z = 0 ↔ (z 0 0 = 0 ∧ z 0 1 = 0) ∧ d * z 1 0 = 0 ∧ d * z 1 1 = 0 := by
  constructor
  · intro h
    have c := fun i j => congrFun (congrFun h i) j
    have c00 := c 0 0
    have c01 := c 0 1
    have c10 := c 1 0
    have c11 := c 1 1
    simp [E, Matrix.mul_apply, Fin.sum_univ_two] at c00 c01 c10 c11
    exact ⟨⟨c00, c01⟩, c10, c11⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two, *]

omit [Fintype R] [DecidableEq R] in
theorem mul_E_eq_zero (d : R) (z : Matrix (Fin 2) (Fin 2) R) :
    z * E d = 0 ↔ (z 0 0 = 0 ∧ z 1 0 = 0) ∧ z 0 1 * d = 0 ∧ z 1 1 * d = 0 := by
  constructor
  · intro h
    have c := fun i j => congrFun (congrFun h i) j
    have c00 := c 0 0
    have c01 := c 0 1
    have c10 := c 1 0
    have c11 := c 1 1
    simp [E, Matrix.mul_apply, Fin.sum_univ_two] at c00 c01 c10 c11
    exact ⟨⟨c00, c10⟩, c01, c11⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two, *]

omit [Fintype R] [DecidableEq R] in
theorem exists_E_of_isUnit (y : Matrix (Fin 2) (Fin 2) R) (hy : IsUnit (y 0 0)) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ, ∃ d : R, y = P * E d * Q := by
  obtain ⟨a, ha⟩ := hy
  have hai : y 0 0 * (↑a⁻¹ : R) = 1 := by rw [← ha, Units.mul_inv]
  have hP : IsUnit (!![y 0 0, 0; y 1 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, ← ha]
    simp
  have hQ : IsUnit (!![1, ↑a⁻¹ * y 0 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  refine ⟨hP.unit, hQ.unit, y 1 1 - y 1 0 * (↑a⁻¹ * y 0 1), ?_⟩
  rw [IsUnit.unit_spec, IsUnit.unit_spec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← mul_assoc, hai, one_mul]

omit [Fintype R] [DecidableEq R] in
theorem exists_E (x : Matrix (Fin 2) (Fin 2) R) (hx : ∃ i j, IsUnit (x i j)) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ, ∃ d : R, x = P * E d * Q := by
  have hS : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let S : (Matrix (Fin 2) (Fin 2) R)ˣ := ⟨_, _, hS, hS⟩
  have hl : ∀ (y : Matrix (Fin 2) (Fin 2) R) (j), ((S : Matrix (Fin 2) (Fin 2) R) * y) 0 j = y 1 j := by
    intro y j
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : ∀ (y : Matrix (Fin 2) (Fin 2) R) (i), (y * (S : Matrix (Fin 2) (Fin 2) R)) i 0 = y i 1 := by
    intro y i
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSS : (S : Matrix (Fin 2) (Fin 2) R) * S = 1 := hS
  obtain ⟨i, j, h⟩ := hx
  fin_cases i <;> fin_cases j
  · exact exists_E_of_isUnit x h
  · obtain ⟨P, Q, d, e⟩ := exists_E_of_isUnit (x * S.val) (by rw [hr]; exact h)
    refine ⟨P, Q * S, d, ?_⟩
    rw [Units.val_mul, ← mul_assoc, ← e, mul_assoc, hSS, mul_one]
  · obtain ⟨P, Q, d, e⟩ := exists_E_of_isUnit (S.val * x) (by rw [hl]; exact h)
    refine ⟨S * P, Q, d, ?_⟩
    rw [Units.val_mul, mul_assoc (S : Matrix (Fin 2) (Fin 2) R),
      mul_assoc (S : Matrix (Fin 2) (Fin 2) R), ← e, ← mul_assoc, hSS, one_mul]
  · obtain ⟨P, Q, d, e⟩ := exists_E_of_isUnit (S.val * x * S.val) (by rw [hr, hl]; exact h)
    refine ⟨S * P, Q * S, d, ?_⟩
    have : (S : Matrix (Fin 2) (Fin 2) R) * P * E d * (Q * S) = S * (P * E d * Q) * S := by
      simp only [mul_assoc]
    rw [Units.val_mul, Units.val_mul, this, ← e]
    simp only [← mul_assoc, hSS, one_mul]
    rw [mul_assoc, hSS, mul_one]

/-- A matrix with an entry outside `(π)`. -/
def Prim (π : R) (x : Matrix (Fin 2) (Fin 2) R) : Prop := ¬∀ i j, π ∣ x i j

theorem Chain.exists_E_of_prim (h : Chain π t q) {x : Matrix (Fin 2) (Fin 2) R} (hx : Prim π x) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ, ∃ d : R, x = P * E d * Q := by
  refine exists_E x ?_
  by_contra hc
  exact hx fun i j => (h.nonunit _).1 fun hu => hc ⟨i, j, hu⟩

theorem card_le_of_injOn_pair {α : Type*} {A : Finset α} {K L : Finset R} (f g : α → R)
    (hf : ∀ y ∈ A, f y ∈ K) (hg : ∀ y ∈ A, g y ∈ L)
    (inj : ∀ y ∈ A, ∀ y' ∈ A, f y = f y' → g y = g y' → y = y') : A.card ≤ K.card * L.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun y => (f y, g y))
    (fun y hy => mem_product.2 ⟨hf y hy, hg y hy⟩) fun y hy y' hy' e => ?_
  exact inj y hy y' hy' (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- The annihilators of a primitive matrix with non-zero second invariant factor are small. -/
theorem Chain.card_ann_le (h : Chain π t q) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ) {d : R}
    (hd : d ≠ 0) :
    (univ.filter fun y => (P : Matrix (Fin 2) (Fin 2) R) * E d * Q * y = 0).card
        ≤ q ^ (t - 1) * q ^ (t - 1) ∧
      (univ.filter fun y => y * ((P : Matrix (Fin 2) (Fin 2) R) * E d * Q) = 0).card
        ≤ q ^ (t - 1) * q ^ (t - 1) := by
  set K : Finset R := univ.filter fun c => d * c = 0 with hKdef
  have hK : K.card ≤ q ^ (t - 1) := by
    obtain ⟨e, he, u, hu⟩ := h.eq_unit_mul hd
    have : K = dv (π ^ (t - e)) := by
      ext c
      simp only [hKdef, dv, mem_filter, mem_univ, true_and]
      rw [hu, mul_assoc, u.isUnit.mul_right_eq_zero, h.pow_mul_eq_zero he.le]
    rw [this, h.card_dv (by omega)]
    have := h.two_le
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (card_le_of_injOn_pair (K := K) (L := K)
      (fun y => ((Q : Matrix (Fin 2) (Fin 2) R) * y) 1 0)
      (fun y => ((Q : Matrix (Fin 2) (Fin 2) R) * y) 1 1) ?_ ?_ ?_) (Nat.mul_le_mul hK hK),
    le_trans (card_le_of_injOn_pair (K := K) (L := K)
      (fun y => (y * (P : Matrix (Fin 2) (Fin 2) R)) 0 1)
      (fun y => (y * (P : Matrix (Fin 2) (Fin 2) R)) 1 1) ?_ ?_ ?_) (Nat.mul_le_mul hK hK)⟩
  all_goals
    have key : ∀ y, (P : Matrix (Fin 2) (Fin 2) R) * E d * Q * y = 0 ↔
        E d * ((Q : Matrix (Fin 2) (Fin 2) R) * y) = 0 := fun y => by
      rw [mul_assoc, mul_assoc, P.mul_right_eq_zero]
    have key' : ∀ y, y * ((P : Matrix (Fin 2) (Fin 2) R) * E d * Q) = 0 ↔
        (y * (P : Matrix (Fin 2) (Fin 2) R)) * E d = 0 := fun y => by
      rw [← mul_assoc, ← mul_assoc, Q.mul_left_eq_zero]
  · intro y hy
    rw [mem_filter, key, E_mul_eq_zero] at hy
    simpa [K] using hy.2.2.1
  · intro y hy
    rw [mem_filter, key, E_mul_eq_zero] at hy
    simpa [K] using hy.2.2.2
  · intro y hy y' hy' e1 e2
    rw [mem_filter, key, E_mul_eq_zero] at hy hy'
    refine (Q.mul_right_inj).1 ?_
    ext i j
    fin_cases i <;> fin_cases j
    · exact hy.2.1.1.trans hy'.2.1.1.symm
    · exact hy.2.1.2.trans hy'.2.1.2.symm
    · exact e1
    · exact e2
  · intro y hy
    rw [mem_filter, key', mul_E_eq_zero] at hy
    simpa [K, mul_comm] using hy.2.2.1
  · intro y hy
    rw [mem_filter, key', mul_E_eq_zero] at hy
    simpa [K, mul_comm] using hy.2.2.2
  · intro y hy y' hy' e1 e2
    rw [mem_filter, key', mul_E_eq_zero] at hy hy'
    refine (P.mul_left_inj).1 ?_
    ext i j
    fin_cases i <;> fin_cases j
    · exact hy.2.1.1.trans hy'.2.1.1.symm
    · exact e1
    · exact hy.2.1.2.trans hy'.2.1.2.symm
    · exact e2

/-- The annihilators in `M₂((π))` of a primitive matrix of rank one. -/
theorem Chain.card_ann_radical_le (h : Chain π t q) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (V : Finset (Matrix (Fin 2) (Fin 2) R)) (hV : ∀ y ∈ V, ∀ i j, π ∣ y i j)
    (hx : ∀ y ∈ V, (P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R) * y = 0 ∨
      y * ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) = 0) :
    V.card ≤ q ^ (t - 1) * (q ^ (t - 1) + (q ^ (t - 1) - 1)) := by
  set I := dv π with hI
  have memI : ∀ c, c ∈ I ↔ π ∣ c := fun c => by simp [I, dv]
  have hIc : I.card = q ^ (t - 1) := h.card_dv_self
  set T : Finset (R × R) := (I ×ˢ I).filter fun p => p.1 = 0 ∨ p.2 = 0 with hT
  have hTc : T.card ≤ q ^ (t - 1) + (q ^ (t - 1) - 1) := by
    have hsub : T ⊆ ({0} ×ˢ I) ∪ ((I.erase 0) ×ˢ {0}) := by
      rintro ⟨a, b⟩ hp
      simp only [hT, mem_filter, mem_product] at hp
      simp only [mem_union, mem_product, mem_singleton, mem_erase]
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, hp.1.2⟩
      · exact Or.inr ⟨⟨ha, hp.1.1⟩, hp.2.resolve_left ha⟩
    refine le_trans (card_le_card hsub) (le_trans (card_union_le _ _) ?_)
    simp only [card_product, card_singleton, one_mul, mul_one]
    rw [card_erase_of_mem ((memI 0).2 (dvd_zero _)), hIc]
  set z : Matrix (Fin 2) (Fin 2) R → Matrix (Fin 2) (Fin 2) R := fun y =>
    (Q : Matrix (Fin 2) (Fin 2) R) * y * P with hz
  have zI : ∀ y ∈ V, ∀ i j, π ∣ z y i j := by
    intro y hy i j
    simp only [hz, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add
      (Dvd.dvd.mul_right (dvd_add ((hV y hy 0 0).mul_left _) ((hV y hy 1 0).mul_left _)) _)
      (Dvd.dvd.mul_right (dvd_add ((hV y hy 0 1).mul_left _) ((hV y hy 1 1).mul_left _)) _)
  have zP : ∀ y ∈ V, z y 0 0 = 0 ∧ (z y 0 1 = 0 ∨ z y 1 0 = 0) := by
    intro y hy
    rcases hx y hy with e | e
    · rw [mul_assoc, mul_assoc, P.mul_right_eq_zero] at e
      have : E (0 : R) * z y = 0 := by
        rw [hz]
        dsimp only
        rw [← mul_assoc, e, zero_mul]
      rw [E_mul_eq_zero] at this
      exact ⟨this.1.1, Or.inl this.1.2⟩
    · rw [← mul_assoc, ← mul_assoc, Q.mul_left_eq_zero] at e
      have : z y * E (0 : R) = 0 := by
        rw [hz]
        dsimp only
        rw [mul_assoc (Q : Matrix (Fin 2) (Fin 2) R), mul_assoc (Q : Matrix (Fin 2) (Fin 2) R), e,
          mul_zero]
      rw [mul_E_eq_zero] at this
      exact ⟨this.1.1, Or.inr this.1.2⟩
  have : V.card ≤ (I ×ˢ T).card := by
    refine card_le_card_of_injOn (fun y => (z y 1 1, (z y 0 1, z y 1 0))) (fun y hy => ?_)
      fun y hy y' hy' e => ?_
    · simp only [hT, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_product, memI]
      exact ⟨zI y hy 1 1, ⟨zI y hy 0 1, zI y hy 1 0⟩, (zP y hy).2⟩
    · simp only [Prod.mk.injEq] at e
      have ez : z y = z y' := by
        ext i j
        fin_cases i <;> fin_cases j
        · exact (zP y hy).1.trans (zP y' hy').1.symm
        · exact e.2.1
        · exact e.2.2
        · exact e.1
      exact (Q.mul_right_inj).1 ((P.mul_left_inj).1 ez)
  rw [card_product, hIc] at this
  exact le_trans this (Nat.mul_le_mul_left _ hTc)

/-! ### Primitive matrices of rank one -/

/-- The column space. -/
def Im (x : Matrix (Fin 2) (Fin 2) R) : Finset (Fin 2 → R) := univ.image (x *ᵥ ·)

/-- The kernel. -/
def Ker (x : Matrix (Fin 2) (Fin 2) R) : Finset (Fin 2 → R) := univ.filter fun w => x *ᵥ w = 0

theorem mul_eq_zero_iff_Im_subset (x y : Matrix (Fin 2) (Fin 2) R) :
    x * y = 0 ↔ Im y ⊆ Ker x := by
  constructor
  · intro h w hw
    obtain ⟨v, -, rfl⟩ := mem_image.1 hw
    simp [Ker, mulVec_mulVec, h]
  · intro h
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := h (mem_image_of_mem (y *ᵥ ·) (mem_univ (Pi.single i 1)))
    simp only [Ker, mem_filter, mem_univ, true_and, mulVec_mulVec] at this
    rw [zero_mulVec]
    exact this

omit [Fintype R] [DecidableEq R] in
theorem E_zero_mulVec (v : Fin 2 → R) : E (0 : R) *ᵥ v = ![v 0, 0] := by
  ext i
  fin_cases i <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two]

theorem card_Im_Ker (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    (Im ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R))).card = Fintype.card R ∧
      (Ker ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R))).card = Fintype.card R := by
  have hP : ∀ v, (↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ((P : Matrix (Fin 2) (Fin 2) R) *ᵥ v) = v :=
    fun v => by rw [mulVec_mulVec, P.inv_mul, one_mulVec]
  have hQ : ∀ v, (Q : Matrix (Fin 2) (Fin 2) R) *ᵥ ((↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ v) = v :=
    fun v => by rw [mulVec_mulVec, Q.mul_inv, one_mulVec]
  have hQ' : ∀ v, (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ((Q : Matrix (Fin 2) (Fin 2) R) *ᵥ v) = v :=
    fun v => by rw [mulVec_mulVec, Q.inv_mul, one_mulVec]
  have hx : ∀ w, ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) *ᵥ w =
      (P : Matrix (Fin 2) (Fin 2) R) *ᵥ ![((Q : Matrix (Fin 2) (Fin 2) R) *ᵥ w) 0, 0] := fun w => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, E_zero_mulVec]
  constructor
  · have : Im ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) =
        univ.image fun c : R => (P : Matrix (Fin 2) (Fin 2) R) *ᵥ ![c, 0] := by
      ext v
      simp only [Im, mem_image, mem_univ, true_and, hx]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨c, rfl⟩
        exact ⟨(↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ![c, 0], by rw [hQ]; rfl⟩
    rw [this, card_image_of_injective, card_univ]
    intro a b e
    have := congrArg ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ·) e
    simp only [hP] at this
    exact congrFun this 0
  · have : Ker ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) =
        univ.image fun c : R => (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ![0, c] := by
      ext w
      simp only [Ker, mem_filter, mem_image, mem_univ, true_and, hx]
      constructor
      · intro hw
        have h0 := congrArg ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ·) hw
        simp only [hP, mulVec_zero] at h0
        have h00 : ((Q : Matrix (Fin 2) (Fin 2) R) *ᵥ w) 0 = 0 := congrFun h0 0
        refine ⟨((Q : Matrix (Fin 2) (Fin 2) R) *ᵥ w) 1, ?_⟩
        conv_rhs => rw [← hQ' w]
        congr 1
        ext i
        fin_cases i
        · exact h00.symm
        · rfl
      · rintro ⟨c, rfl⟩
        rw [hQ]
        have : (![(![0, c] : Fin 2 → R) 0, 0] : Fin 2 → R) = 0 := by
          ext i
          fin_cases i <;> rfl
        rw [this, mulVec_zero]
    rw [this, card_image_of_injective, card_univ]
    intro a b e
    have := congrArg ((Q : Matrix (Fin 2) (Fin 2) R) *ᵥ ·) e
    simp only [hQ] at this
    exact congrFun this 1

/-- Two primitive rank one matrices with the same column space and kernel are associates. -/
theorem eq_smul_of_Im_Ker (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ) (y : Matrix (Fin 2) (Fin 2) R)
    (hI : Im y ⊆ Im ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)))
    (hK : Ker ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) ⊆ Ker y) :
    ∃ c : R, y = c • ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) := by
  set z : Matrix (Fin 2) (Fin 2) R :=
    (↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) * y * (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) with hz
  have hy : y = (P : Matrix (Fin 2) (Fin 2) R) * z * Q := by
    rw [hz]
    simp only [← mul_assoc, P.mul_inv, one_mul]
    rw [mul_assoc, Q.inv_mul, mul_one]
  have row : (↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) * y = E (0 : R) * ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) * y) := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨w, -, hw⟩ := mem_image.1 (hI (mem_image_of_mem (y *ᵥ ·) (mem_univ (Pi.single i 1))))
    have e : ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) * y) *ᵥ Pi.single i 1 =
        E (0 : R) *ᵥ ((Q : Matrix (Fin 2) (Fin 2) R) *ᵥ w) := by
      rw [← mulVec_mulVec, ← hw, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, P.inv_mul,
        one_mul]
    have idem : E (0 : R) * E (0 : R) = E (0 : R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    have twice : ∀ u : Fin 2 → R, E (0 : R) *ᵥ (E (0 : R) *ᵥ u) = E (0 : R) *ᵥ u := fun u => by
      rw [mulVec_mulVec, idem]
    rw [← mulVec_mulVec (Pi.single i 1) (E (0 : R)), e]
    exact (twice _).symm
  have col : (y * (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R)) *ᵥ ![0, 1] = 0 := by
    have : (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ ![0, 1] ∈
        Ker ((P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)) := by
      simp only [Ker, mem_filter, mem_univ, true_and]
      rw [mulVec_mulVec, mul_assoc, Q.mul_inv, mul_one, ← mulVec_mulVec, E_zero_mulVec]
      have : (![(![0, 1] : Fin 2 → R) 0, 0] : Fin 2 → R) = 0 := by
        ext i
        fin_cases i <;> rfl
      rw [this, mulVec_zero]
    have := hK this
    simp only [Ker, mem_filter, mem_univ, true_and] at this
    rwa [mulVec_mulVec] at this
  have r : ∀ j, z 1 j = 0 := by
    intro j
    have : z = E (0 : R) * z := by
      rw [hz, ← mul_assoc (E (0 : R)), ← row]
    have := congrFun (congrFun this 1) j
    simpa [E, Matrix.mul_apply, Fin.sum_univ_two] using this
  have c : ∀ i, z i 1 = 0 := by
    intro i
    have h0 : z *ᵥ ![0, 1] = 0 := by
      rw [hz, mul_assoc, ← mulVec_mulVec, col, mulVec_zero]
    have := congrFun h0 i
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  refine ⟨z 0 0, ?_⟩
  have : z = z 0 0 • E (0 : R) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [E]
    · simpa [E] using c 0
    · simpa [E] using r 0
    · simpa [E] using r 1
  conv_lhs => rw [hy, this]
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-! ### The upper bound -/

/-- A clique in the sense of the zero-divisor graph, with `0` added. -/
def Cl (D : Finset (Matrix (Fin 2) (Fin 2) R)) : Prop :=
  0 ∈ D ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x * y = 0 ∨ y * x = 0

/-- The weighted size: square-zero elements count `W` times. -/
def wt (W : ℕ) (D : Finset (Matrix (Fin 2) (Fin 2) R)) : ℕ :=
  W * (D.filter fun x => x * x = 0).card + (D.filter fun x => ¬x * x = 0).card

theorem wt_le_mul {W : ℕ} (hW : 1 ≤ W) (D : Finset (Matrix (Fin 2) (Fin 2) R)) :
    wt W D ≤ W * D.card := by
  unfold wt
  rw [← card_filter_add_card_filter_not (s := D) (fun x => x * x = 0), mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hW) _

/-- The case of a primitive element whose second invariant factor is non-zero. -/
theorem Chain.card_le_of_rank_two (h : Chain π t q) {D : Finset (Matrix (Fin 2) (Fin 2) R)}
    (hD : Cl D) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ) {d : R} (hd : d ≠ 0)
    (hx : (P : Matrix (Fin 2) (Fin 2) R) * E d * Q ∈ D) :
    D.card ≤ q ^ (t - 1) * q ^ (t - 1) + q ^ (t - 1) * q ^ (t - 1) := by
  set x := (P : Matrix (Fin 2) (Fin 2) R) * E d * Q with hxdef
  obtain ⟨hA, hB⟩ := h.card_ann_le P Q hd
  rw [← hxdef] at hA hB
  set A := univ.filter fun y => x * y = 0
  set B := univ.filter fun y => y * x = 0
  have hsub : D ⊆ insert x (A ∪ B) := by
    intro y hy
    rw [mem_insert, mem_union]
    by_cases e : y = x
    · exact Or.inl e
    · refine Or.inr ?_
      rcases hD.2 x hx y hy (Ne.symm e) with h' | h'
      · exact Or.inl (by simpa [A] using h')
      · exact Or.inr (by simpa [B] using h')
  have h0 : 1 ≤ (A ∩ B).card :=
    card_pos.2 ⟨0, by simp [A, B]⟩
  have := card_le_card hsub
  have := card_insert_le x (A ∪ B)
  have := card_union_add_card_inter A B
  omega

theorem arith₁ {a q : ℕ} (hq : 2 ≤ q) : a * a + a * a ≤ q * (a * a) := by
  have := Nat.mul_le_mul_right (a * a) hq
  omega

theorem arith₂ {a q u v n : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hu : u + a ≤ q * a)
    (hv : v ≤ a * (a + (a - 1))) (hn : n ≤ 2) (W : ℕ) : W * (u + v) + n ≤ W * (q * (a * a)) + 2 := by
  have : u + v ≤ q * (a * a) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    rw [Nat.add_sub_cancel] at hv
    have e : (r + 2) * ((b + 1) * (b + 1)) =
        (r + 2) * (b + 1) - (b + 1) + (b + 1) * (b + 1 + b) + r * (b * b + b) := by
      have e1 : (r + 2) * (b + 1) - (b + 1) = (r + 1) * (b + 1) := by
        rw [show (r + 2) * (b + 1) = (r + 1) * (b + 1) + (b + 1) by ring, Nat.add_sub_cancel]
      rw [e1]
      ring
    omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ this) hn

theorem arith₃ {a q v n : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hv : v ≤ a * (a + (a - 1))) (hn : n ≤ 3)
    {W : ℕ} (hW : 1 ≤ W) : W * v + n ≤ W * (q * (a * a)) + 2 := by
  have : v + 1 ≤ q * (a * a) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hv
    have h2 := Nat.mul_le_mul_right ((b + 1) * (b + 1)) hq
    have e : 2 * ((b + 1) * (b + 1)) = (b + 1) * (b + 1 + b) + (b + 1) := by ring
    omega
  have := Nat.mul_le_mul_left W this
  rw [mul_add, mul_one] at this
  omega

/-- The case where every primitive element has rank one. -/
theorem Chain.wt_le_of_rank_one (h : Chain π t q) [DecidablePred (Prim π)]
    {D : Finset (Matrix (Fin 2) (Fin 2) R)} (hD : Cl D)
    (hr : ∀ x ∈ D, Prim π x → ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ,
      x = (P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R))
    {x₁ : Matrix (Fin 2) (Fin 2) R} (hx₁ : x₁ ∈ D) (px₁ : Prim π x₁) {W : ℕ} (hW : 1 ≤ W) :
    wt W D ≤ W * (q * (q ^ (t - 1) * q ^ (t - 1))) + 2 := by
  set a := q ^ (t - 1) with ha
  have hq := h.two_le
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
  have hqa : q ^ t = q * a := by
    have := h.one_le
    rw [ha, ← pow_succ', Nat.sub_add_cancel this]
  set U := D.filter (Prim π) with hU
  set V := D.filter (fun x => ¬Prim π x) with hVdef
  set N := U.filter (fun x => ¬x * x = 0) with hNdef
  set L := U.filter (fun x => x * x = 0) with hLdef
  have hwt : wt W D ≤ W * (L.card + V.card) + N.card := by
    have split : ∀ p : Matrix (Fin 2) (Fin 2) R → Prop, [DecidablePred p] →
        (D.filter p).card = (U.filter p).card + (V.filter p).card := by
      intro p _
      rw [hU, hVdef, filter_comm, filter_comm (p := fun x => ¬Prim π x),
        card_filter_add_card_filter_not]
    unfold wt
    rw [split, split, ← hLdef, ← hNdef]
    have h1 := card_filter_add_card_filter_not (s := V) (fun x => x * x = 0)
    have h2 := Nat.le_mul_of_pos_left (V.filter fun x => ¬x * x = 0).card hW
    rw [← h1]
    simp only [mul_add]
    omega
  have memU : ∀ x ∈ U, x ∈ D ∧ (Im x).card = Fintype.card R ∧ (Ker x).card = Fintype.card R := by
    intro x hx
    rw [hU, mem_filter] at hx
    obtain ⟨P, Q, e⟩ := hr x hx.1 hx.2
    rw [e]
    exact ⟨e ▸ hx.1, card_Im_Ker P Q⟩
  have adj : ∀ x ∈ U, ∀ y ∈ U, x * y = 0 → Im y = Ker x := by
    intro x hx y hy e
    refine eq_of_subset_of_card_le ((mul_eq_zero_iff_Im_subset x y).1 e) ?_
    rw [(memU x hx).2.2, (memU y hy).2.1]
  have edge : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Im y = Ker x ∨ Im x = Ker y := by
    intro x hx y hy ne
    rcases hD.2 x (memU x hx).1 y (memU y hy).1 ne with e | e
    · exact Or.inl (adj x hx y hy e)
    · exact Or.inr (adj y hy x hx e)
  have loop : ∀ x ∈ U, (x * x = 0 ↔ Im x = Ker x) := fun x hx =>
    ⟨adj x hx x hx, fun e => (mul_eq_zero_iff_Im_subset x x).2 e.le⟩
  have memN : ∀ y ∈ N, y ∈ U ∧ Im y ≠ Ker y := fun y hy => by
    rw [hNdef, mem_filter] at hy
    exact ⟨hy.1, fun e => hy.2 ((loop y hy.1).2 e)⟩
  have injI : ∀ S : Finset (Fin 2 → R), (N.filter fun y => Im y = S).card ≤ 1 := by
    intro S
    refine card_le_one.2 fun y hy z hz => ?_
    rw [mem_filter] at hy hz
    by_contra ne
    rcases edge y (memN y hy.1).1 z (memN z hz.1).1 ne with e | e
    · exact (memN y hy.1).2 ((hy.2.trans hz.2.symm).trans e)
    · exact (memN z hz.1).2 ((hz.2.trans hy.2.symm).trans e)
  have injK : ∀ S : Finset (Fin 2 → R), (N.filter fun y => Ker y = S).card ≤ 1 := by
    intro S
    refine card_le_one.2 fun y hy z hz => ?_
    rw [mem_filter] at hy hz
    by_contra ne
    rcases edge y (memN y hy.1).1 z (memN z hz.1).1 ne with e | e
    · exact (memN z hz.1).2 (e.trans (hy.2.trans hz.2.symm))
    · exact (memN y hy.1).2 (e.trans (hz.2.trans hy.2.symm))
  have hV : V.card ≤ a * (a + (a - 1)) := by
    have hx1 : x₁ ∈ D := hx₁
    obtain ⟨P, Q, e⟩ := hr x₁ hx1 px₁
    refine h.card_ann_radical_le P Q V (fun y hy => ?_) fun y hy => ?_
    · rw [hVdef, mem_filter] at hy
      exact not_not.1 hy.2
    · rw [hVdef, mem_filter] at hy
      rw [← e]
      refine hD.2 x₁ hx1 y hy.1 fun c => hy.2 (c ▸ px₁)
  rcases L.eq_empty_or_nonempty with hL | ⟨x₀, hx₀⟩
  · have hN : N.card ≤ 3 := by
      rcases N.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · simp [h0]
      have hsub : N ⊆ insert b ((N.filter fun y => Im y = Ker b) ∪ N.filter fun y => Ker y = Im b) := by
        intro y hy
        rw [mem_insert, mem_union]
        by_cases e : y = b
        · exact Or.inl e
        · rcases edge b (memN b hb).1 y (memN y hy).1 (Ne.symm e) with h' | h'
          · exact Or.inr (Or.inl (mem_filter.2 ⟨hy, h'⟩))
          · exact Or.inr (Or.inr (mem_filter.2 ⟨hy, h'.symm⟩))
      have := card_le_card hsub
      have := card_insert_le b ((N.filter fun y => Im y = Ker b) ∪ N.filter fun y => Ker y = Im b)
      have := card_union_le (N.filter fun y => Im y = Ker b) (N.filter fun y => Ker y = Im b)
      have := injI (Ker b)
      have := injK (Im b)
      omega
    rw [hL, card_empty, zero_add] at hwt
    exact hwt.trans (arith₃ hq ha1 hV hN hW)
  · have hx0U : x₀ ∈ U := (mem_filter.1 hx₀).1
    have l0 : Im x₀ = Ker x₀ := (loop x₀ hx0U).1 (mem_filter.1 hx₀).2
    have hN : N.card ≤ 2 := by
      have hsub : N ⊆ (N.filter fun y => Im y = Im x₀) ∪ N.filter fun y => Ker y = Im x₀ := by
        intro y hy
        rw [mem_union]
        have ne : x₀ ≠ y := fun c => (memN y hy).2 (c ▸ l0)
        rcases edge x₀ hx0U y (memN y hy).1 ne with h' | h'
        · exact Or.inl (mem_filter.2 ⟨hy, h'.trans l0.symm⟩)
        · exact Or.inr (mem_filter.2 ⟨hy, h'.symm⟩)
      have := card_le_card hsub
      have := card_union_le (N.filter fun y => Im y = Im x₀) (N.filter fun y => Ker y = Im x₀)
      have := injI (Im x₀)
      have := injK (Im x₀)
      omega
    have hLc : L.card + a ≤ q * a := by
      obtain ⟨hx0D, px0⟩ := mem_filter.1 hx0U
      obtain ⟨P, Q, e0⟩ := hr x₀ hx0D px0
      have hsub : L ⊆ (univ.filter fun c : R => IsUnit c).image fun c => c • x₀ := by
        intro y hy
        have hyU : y ∈ U := (mem_filter.1 hy).1
        have ly : Im y = Ker y := (loop y hyU).1 (mem_filter.1 hy).2
        rw [mem_image]
        have same : Im y = Im x₀ ∧ Ker y = Ker x₀ := by
          by_cases e : x₀ = y
          · subst e; exact ⟨rfl, rfl⟩
          rcases edge x₀ hx0U y hyU e with h' | h'
          · have h1 : Im y = Im x₀ := h'.trans l0.symm
            exact ⟨h1, ly.symm.trans h'⟩
          · have h1 : Im x₀ = Im y := h'.trans ly.symm
            exact ⟨h1.symm, h'.symm.trans l0⟩
        have s1 := same.1
        have s2 := same.2
        rw [e0] at s1 s2
        obtain ⟨c, hc⟩ := eq_smul_of_Im_Ker P Q y s1.le s2.ge
        rw [← e0] at hc
        refine ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, hc.symm⟩
        by_contra hu
        have : π ∣ c := (h.nonunit c).1 hu
        exact (mem_filter.1 hyU).2 fun i j => by
          rw [hc]
          exact this.mul_right _
      have := (card_le_card hsub).trans card_image_le
      have := h.card_units_le
      rw [← ha, hqa] at this
      omega
    exact hwt.trans (arith₂ hq ha1 hLc hV hN W)

end Ring

/-! ### Reduction modulo `π ^ (t - 2)` and induction -/

theorem Chain.quotient {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}
    (h : Chain π t q) (ht : 3 ≤ t) :
    Chain (Ideal.Quotient.mk (Ideal.span {π ^ (t - 2)}) π) (t - 2) q := by
  classical
  set J := Ideal.span {π ^ (t - 2)} with hJ
  have eq0 : ∀ x : R, Ideal.Quotient.mk J x = 0 ↔ π ^ (t - 2) ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
  have hπ : π ∣ π ^ (t - 2) := dvd_pow_self π (by omega)
  have nil : IsNilpotent π := ⟨t, h.pow⟩
  have unit_iff : ∀ x : R, IsUnit (Ideal.Quotient.mk J x) ↔ IsUnit x := by
    intro x
    refine ⟨fun hx => ?_, fun hx => hx.map _⟩
    obtain ⟨y', hy'⟩ := hx.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have : π ^ (t - 2) ∣ x * y - 1 := by
      rw [← eq0, map_sub, map_mul, map_one, hy', sub_self]
    obtain ⟨c, hc⟩ := hπ.trans this
    have : IsUnit (x * y) := by
      rw [show x * y = 1 + π * c by rw [← hc]; ring]
      exact ((Commute.all π c).isNilpotent_mul_right nil).isUnit_one_add
    exact isUnit_of_mul_isUnit_left this
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro x'
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    rw [unit_iff, h.nonunit]
    constructor
    · exact map_dvd _
    · rintro ⟨c', hc'⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
      have : π ^ (t - 2) ∣ x - π * c := by rw [← eq0, map_sub, map_mul, hc', sub_self]
      have := dvd_add (hπ.trans this) (dvd_mul_right π c)
      rwa [sub_add_cancel] at this
  · rw [← map_pow, eq0]
  · rw [← map_pow, Ne, eq0]
    rintro ⟨c, hc⟩
    refine h.ne ?_
    rw [show t - 1 = 2 + (t - 2 - 1) by omega, pow_add, hc, ← mul_assoc, ← pow_add,
      show 2 + (t - 2) = t by omega, h.pow, zero_mul]
  · have c1 : Nat.card J = q ^ 2 := by
      have e : (J : Set R) = (dv (π ^ (t - 2)) : Set R) := by
        ext x
        simp [hJ, dv, Ideal.mem_span_singleton]
      change Nat.card (J : Set R) = _
      rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, h.card_dv (by omega),
        show t - (t - 2) = 2 by omega]
    have c2 := Submodule.card_eq_card_quotient_mul_card J
    rw [h.card, c1] at c2
    have : q ^ (t - 2) * q ^ 2 = q ^ t := by rw [← pow_add, show t - 2 + 2 = t by omega]
    have hq := h.two_le
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) (this.trans (c2.trans (mul_comm _ _)))).symm

/-- The bound for the weighted size. -/
def bnd (W q t : ℕ) : ℕ := if Even t then W * q ^ (2 * t) else W * q ^ (2 * t - 1) + 2

theorem le_bnd {W q t n : ℕ} (hW : 1 ≤ W) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hn : n ≤ W * (q * (q ^ (t - 1) * q ^ (t - 1))) + 2) : n ≤ bnd W q t := by
  have e : q * (q ^ (t - 1) * q ^ (t - 1)) = q ^ (2 * t - 1) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [e] at hn
  unfold bnd
  split_ifs with he
  · have h2 : 2 ≤ t := by
      rcases he with ⟨k, hk⟩
      omega
    have h3 : q ^ (2 * t) = q ^ (2 * t - 1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    have h4 : 2 ≤ q ^ (2 * t - 1) := hq.trans (Nat.le_self_pow (by omega) q)
    have h5 := Nat.mul_le_mul_left (q ^ (2 * t - 1)) hq
    have h6 := Nat.mul_le_mul_left W (show q ^ (2 * t - 1) + 2 ≤ q ^ (2 * t) by rw [h3]; omega)
    rw [mul_add] at h6
    omega
  · exact hn

theorem wt_le_bnd : ∀ (t : ℕ) (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (π : R)
    (q : ℕ), Chain π t q → ∀ D : Finset (Matrix (Fin 2) (Fin 2) R), Cl D → ∀ W, 1 ≤ W →
    wt W D ≤ bnd W q t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t IH =>
    intro R _ _ _ π q h D hD W hW
    classical
    have hq := h.two_le
    have ht := h.one_le
    by_cases hp : ∃ x ∈ D, Prim π x
    · refine le_bnd hW hq ht ?_
      by_cases hr : ∀ x ∈ D, Prim π x → ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ,
          x = (P : Matrix (Fin 2) (Fin 2) R) * E (0 : R) * (Q : Matrix (Fin 2) (Fin 2) R)
      · obtain ⟨x₁, hx₁, px₁⟩ := hp
        exact h.wt_le_of_rank_one hD hr hx₁ px₁ hW
      · push Not at hr
        obtain ⟨x, hx, px, hne⟩ := hr
        obtain ⟨P, Q, d, e⟩ := h.exists_E_of_prim px
        have hd : d ≠ 0 := by
          rintro rfl
          exact hne P Q e
        have h1 := h.card_le_of_rank_two hD P Q hd (e ▸ hx)
        have h2 := h1.trans (arith₁ hq)
        exact (wt_le_mul hW D).trans ((Nat.mul_le_mul_left W h2).trans (Nat.le_add_right _ _))
    · have rad : ∀ x ∈ D, ∀ i j, π ∣ x i j := fun x hx =>
        not_not.1 fun c => hp ⟨x, hx, c⟩
      -- the number of matrices with all entries in a given ideal
      have box : ∀ (i : ℕ), i ≤ t → ∀ S : Finset (Matrix (Fin 2) (Fin 2) R),
          ∀ y₀ : Matrix (Fin 2) (Fin 2) R, (∀ y ∈ S, ∀ a b, π ^ i ∣ y a b - y₀ a b) → S.card ≤ (q ^ (t - i)) ^ 4 := by
        intro i hi S y₀ hS
        have hc := h.card_dv hi
        have : S.card ≤ (Fintype.piFinset fun _ : Fin 2 =>
            Fintype.piFinset fun _ : Fin 2 => dv (π ^ i)).card := by
          refine card_le_card_of_injOn (fun y a b => y a b - y₀ a b) (fun y hy => ?_)
            fun y _ y' _ e => ?_
          · simp only [mem_coe, Fintype.mem_piFinset, dv, mem_filter, mem_univ, true_and]
            exact fun a b => hS y hy a b
          · ext a b
            have := congrFun (congrFun e a) b
            exact sub_left_injective this
        simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hc] at this
        rwa [← pow_mul] at this
      have small : ∀ x ∈ D, t ≤ 2 → x * x = 0 := by
        intro x hx ht2
        ext a b
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        have z : ∀ u v : R, π ∣ u → π ∣ v → u * v = 0 := by
          rintro u v ⟨c, rfl⟩ ⟨d, rfl⟩
          have : π ^ 2 = 0 := by
            by_cases h2 : t = 2
            · rw [← h2]; exact h.pow
            · have : t = 1 := by omega
              rw [sq]
              have := h.pow
              rw [‹t = 1›, pow_one] at this
              rw [this, mul_zero]
          linear_combination (c * d) * this
        rw [z _ _ (rad x hx _ _) (rad x hx _ _), z _ _ (rad x hx _ _) (rad x hx _ _), add_zero]
      rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with t1 | t2 | t3
      · have hπ : π = 0 := by
          have := h.pow
          rwa [t1, pow_one] at this
        have : D = {0} := by
          refine eq_singleton_iff_unique_mem.2 ⟨hD.1, fun x hx => ?_⟩
          ext a b
          have := rad x hx a b
          rwa [hπ, zero_dvd_iff] at this
        have : wt W D = W := by
          unfold wt
          rw [this]
          simp [filter_singleton]
        rw [this, t1]
        unfold bnd
        rw [if_neg (by decide), show 2 * 1 - 1 = 1 by norm_num, pow_one]
        exact (Nat.le_mul_of_pos_right W (by omega)).trans (Nat.le_add_right _ _)
      · have h1 : D.card ≤ (q ^ (t - 1)) ^ 4 := by
          refine box 1 ht D 0 fun y hy a b => ?_
          rw [Matrix.zero_apply, sub_zero, pow_one]
          exact rad y hy a b
        refine (wt_le_mul hW D).trans ?_
        unfold bnd
        rw [if_pos (by rw [t2]; decide)]
        refine Nat.mul_le_mul_left W (h1.trans (le_of_eq ?_))
        rw [t2, ← pow_mul]
      · set J := Ideal.span {π ^ (t - 2)} with hJ
        have : Fintype (R ⧸ J) := Fintype.ofFinite _
        set mk := Ideal.Quotient.mk J with hmk
        have eq0 : ∀ x : R, mk x = 0 ↔ π ^ (t - 2) ∣ x := fun x => by
          rw [hmk, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
        have h' : Chain (mk π) (t - 2) q := h.quotient t3
        -- `y = π • div y` for the elements of `D`
        let dvd' : Matrix (Fin 2) (Fin 2) R → Matrix (Fin 2) (Fin 2) R := fun y =>
          Matrix.of fun a b => if c : π ∣ y a b then c.choose else 0
        have hdv : ∀ y ∈ D, y = π • dvd' y := by
          intro y hy
          ext a b
          simp only [dvd', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dif_pos (rad y hy a b)]
          exact (rad y hy a b).choose_spec
        let r : Matrix (Fin 2) (Fin 2) R → Matrix (Fin 2) (Fin 2) (R ⧸ J) := fun y =>
          mk.mapMatrix (dvd' y)
        have mul_iff : ∀ y ∈ D, ∀ z ∈ D, (y * z = 0 ↔ r y * r z = 0) := by
          intro y hy z hz
          have e : y * z = π ^ 2 • (dvd' y * dvd' z) := by
            conv_lhs => rw [hdv y hy, hdv z hz]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
          have key : ∀ c : R, π ^ 2 * c = 0 ↔ mk c = 0 := fun c => by
            rw [eq0, h.pow_mul_eq_zero (by omega)]
          simp only [r, ← map_mul]
          rw [e]
          constructor
          · intro c
            ext a b
            exact (key _).1 (congrFun (congrFun c a) b)
          · intro c
            ext a b
            exact (key _).2 (congrFun (congrFun c a) b)
        have r0 : r 0 = 0 := by
          have := (hdv 0 hD.1).symm
          ext a b
          change mk (dvd' 0 a b) = 0
          rw [eq0]
          have h1 : π ^ 1 * dvd' 0 a b = 0 := by
            rw [pow_one]
            exact congrFun (congrFun this a) b
          exact (pow_dvd_pow π (by omega)).trans ((h.pow_mul_eq_zero ht _).1 h1)
        set D' := D.image r with hD'
        have hCl : Cl D' := by
          refine ⟨mem_image.2 ⟨0, hD.1, r0⟩, ?_⟩
          rintro _ hu _ hv ne
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
          rcases hD.2 y hy z hz (fun c => ne (c ▸ rfl)) with e | e
          · exact Or.inl ((mul_iff y hy z hz).1 e)
          · exact Or.inr ((mul_iff z hz y hy).1 e)
        have sq : (D.filter fun x => x * x = 0).card
            ≤ q ^ 4 * (D'.filter fun x => x * x = 0).card := by
          refine card_le_mul_card_image_of_maps_to (f := r) (fun y hy => ?_) _ fun e _ => ?_
          · obtain ⟨hy, e⟩ := mem_filter.1 hy
            exact mem_filter.2 ⟨mem_image_of_mem _ hy, (mul_iff y hy y hy).1 e⟩
          rcases ((D.filter fun x => x * x = 0).filter fun y => r y = e).eq_empty_or_nonempty with
            h0 | ⟨y₀, hy₀⟩
          · simp [h0]
          have hb := box (t - 1) (by omega)
            ((D.filter fun x => x * x = 0).filter fun y => r y = e) y₀ ?_
          · rwa [show t - (t - 1) = 1 by omega, pow_one] at hb
          intro y hy a b
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hy₀
          have hyD := (mem_filter.1 hy1).1
          have hzD := (mem_filter.1 hz1).1
          have h1 : mk (dvd' y a b - dvd' y₀ a b) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact congrFun (congrFun (hy2.trans hz2.symm) a) b
          rw [eq0] at h1
          have h2 := mul_dvd_mul_left π h1
          rw [← pow_succ', show t - 2 + 1 = t - 1 by omega, mul_sub] at h2
          have ea := congrFun (congrFun (hdv y hyD) a) b
          have eb := congrFun (congrFun (hdv y₀ hzD) a) b
          rw [Matrix.smul_apply, smul_eq_mul] at ea eb
          rwa [ea, eb]
        have nsq : (D.filter fun x => ¬x * x = 0).card ≤ (D'.filter fun x => ¬x * x = 0).card := by
          refine card_le_card_of_injOn r (fun y hy => ?_) fun y hy z hz e => ?_
          · obtain ⟨hy, ne⟩ := mem_filter.1 hy
            exact mem_filter.2 ⟨mem_image_of_mem _ hy, fun c => ne ((mul_iff y hy y hy).2 c)⟩
          · obtain ⟨hy, ne⟩ := mem_filter.1 hy
            obtain ⟨hz, -⟩ := mem_filter.1 hz
            by_contra c
            refine ne ((mul_iff y hy y hy).2 ?_)
            rcases hD.2 y hy z hz c with m | m
            · have := (mul_iff y hy z hz).1 m
              rwa [← e] at this
            · have := (mul_iff z hz y hy).1 m
              rwa [← e] at this
        have hW' : 1 ≤ W * q ^ 4 := Nat.mul_pos hW (Nat.pow_pos (by omega))
        have ih := IH (t - 2) (by omega) (R ⧸ J) (mk π) q h' D' hCl (W * q ^ 4) hW'
        have step : wt W D ≤ wt (W * q ^ 4) D' := by
          unfold wt
          rw [mul_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left W sq) nsq
        refine step.trans (ih.trans (le_of_eq ?_))
        have ev : Even (t - 2) ↔ Even t := by
          rw [Nat.even_sub (by omega)]
          simp
        unfold bnd
        simp only [ev]
        split_ifs
        · rw [mul_assoc, ← pow_add]
          congr 2
          omega
        · rw [mul_assoc, ← pow_add]
          congr 3
          omega

/-! ### Cliques of the required size -/

section Lower

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

/-- The matrices whose entries lie in prescribed sets. -/
def boxM (S : Fin 2 → Fin 2 → Finset R) : Finset (Matrix (Fin 2) (Fin 2) R) :=
  (Fintype.piFinset fun i => Fintype.piFinset fun j => S i j : Finset (Fin 2 → Fin 2 → R)).map
    Matrix.of.toEmbedding

theorem mem_boxM {S : Fin 2 → Fin 2 → Finset R} {x : Matrix (Fin 2) (Fin 2) R} :
    x ∈ boxM S ↔ ∀ i j, x i j ∈ S i j := by
  simp only [boxM, mem_map, Fintype.mem_piFinset, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · exact fun h => ⟨Matrix.of.symm x, h, rfl⟩

theorem card_boxM (S : Fin 2 → Fin 2 → Finset R) :
    (boxM S).card = (S 0 0).card * (S 0 1).card * ((S 1 0).card * (S 1 1).card) := by
  simp [boxM, Fintype.card_piFinset, Fin.prod_univ_two]

theorem Chain.zprod (h : Chain π t q) {x y : R} {a b : ℕ} (hx : π ^ a ∣ x) (hy : π ^ b ∣ y)
    (hab : t ≤ a + b) : x * y = 0 := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  have : π ^ (a + b) = 0 := by
    rw [show a + b = t + (a + b - t) by omega, pow_add, h.pow, zero_mul]
  rw [pow_add] at this
  linear_combination (c * d) * this

theorem Chain.exists_clique (h : Chain π t q) :
    ∃ D : Finset (Matrix (Fin 2) (Fin 2) R), Cl D ∧
      D.card = (if Even t then q ^ (2 * t) else q ^ (2 * t - 1) + 2) ∧
      (D.filter fun x => x * x = 0).card = (if Even t then q ^ (2 * t) else q ^ (2 * t - 1)) ∧
      ∀ x ∈ D, ∀ y ∈ D, x * x = 0 → y * y = 0 → x * y = 0 := by
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  have ht := h.one_le
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    have two : ∀ x ∈ boxM (fun _ _ => dv (π ^ k)), ∀ y ∈ boxM (fun _ _ => dv (π ^ k)),
        x * y = 0 := by
      intro x hx y hy
      ext i j
      rw [mem_boxM] at hx hy
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
        h.zprod ((mem _ _).1 (hx _ _)) ((mem _ _).1 (hy _ _)) (by omega),
        h.zprod ((mem _ _).1 (hx _ _)) ((mem _ _).1 (hy _ _)) (by omega), add_zero]
    have hc : (boxM fun _ _ : Fin 2 => dv (π ^ k)).card = q ^ (2 * t) := by
      rw [card_boxM]
      simp only [h.card_dv (show k ≤ t by omega), ← pow_add]
      congr 1
      omega
    refine ⟨boxM fun _ _ => dv (π ^ k), ⟨mem_boxM.2 fun i j => (mem _ _).2 (dvd_zero _),
      fun x hx y hy _ => Or.inl (two x hx y hy)⟩, hc, ?_, fun x hx y hy _ _ => two x hx y hy⟩
    rw [filter_true_of_mem fun x hx => two x hx x hx]
    exact hc
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
    set S : Fin 2 → Fin 2 → Finset R := fun i j =>
      if i = 0 ∧ j = 1 then dv (π ^ k) else dv (π ^ (k + 1)) with hS
    set a : Matrix (Fin 2) (Fin 2) R := !![π ^ k, 0; 0, 0] with ha
    set b : Matrix (Fin 2) (Fin 2) R := !![0, 0; 0, π ^ k] with hb
    have low : ∀ z ∈ boxM S, ∀ i j, π ^ k ∣ z i j := by
      intro z hz i j
      have := mem_boxM.1 hz i j
      simp only [hS] at this
      split_ifs at this
      · exact (mem _ _).1 this
      · exact (pow_dvd_pow π (Nat.le_succ k)).trans ((mem _ _).1 this)
    have high : ∀ z ∈ boxM S, ∀ i j, ¬(i = 0 ∧ j = 1) → π ^ (k + 1) ∣ z i j := by
      intro z hz i j n
      have := mem_boxM.1 hz i j
      simp only [hS, if_neg n] at this
      exact (mem _ _).1 this
    have mem0 : (0 : Matrix (Fin 2) (Fin 2) R) ∈ boxM S := by
      refine mem_boxM.2 fun i j => ?_
      simp only [hS]
      split_ifs <;> exact (mem _ _).2 (dvd_zero _)
    have nz : π ^ k ≠ 0 := fun c => h.ne (by
      rw [show t - 1 = k + k by omega, pow_add, c, zero_mul])
    have np : ¬π ^ (k + 1) ∣ π ^ k := by
      rintro ⟨c, hc⟩
      refine h.ne ?_
      rw [show t - 1 = k + k by omega, pow_add]
      conv_lhs => arg 1; rw [hc]
      rw [mul_right_comm, ← pow_add, show k + 1 + k = t by omega, h.pow, zero_mul]
    have zz : ∀ z ∈ boxM S, ∀ w ∈ boxM S, z * w = 0 := by
      intro z hz w hw
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      have e1 : z i 0 * w 0 j = 0 :=
        h.zprod (high z hz i 0 (by simp)) (low w hw 0 j) (by omega)
      have e2 : z i 1 * w 1 j = 0 :=
        h.zprod (low z hz i 1) (high w hw 1 j (by simp)) (by omega)
      rw [e1, e2, add_zero]
    have za : ∀ z ∈ boxM S, z * a = 0 := by
      intro z hz
      have e : ∀ i, z i 0 * π ^ k = 0 := fun i =>
        h.zprod (high z hz i 0 (by simp)) (dvd_refl _) (by omega)
      ext i j
      fin_cases j <;> simp [ha, Matrix.mul_apply, Fin.sum_univ_two, e]
    have bz : ∀ z ∈ boxM S, b * z = 0 := by
      intro z hz
      have e : ∀ j, π ^ k * z 1 j = 0 := fun j =>
        h.zprod (dvd_refl _) (high z hz 1 j (by simp)) (by omega)
      ext i j
      fin_cases i <;> simp [hb, Matrix.mul_apply, Fin.sum_univ_two, e]
    have ab : a * b = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, Matrix.mul_apply, Fin.sum_univ_two]
    have ba : b * a = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, Matrix.mul_apply, Fin.sum_univ_two]
    have anS : a ∉ boxM S := fun c => np (by
      have := high a c 0 0 (by simp)
      simpa [ha] using this)
    have bnS : b ∉ boxM S := fun c => np (by
      have := high b c 1 1 (by simp)
      simpa [hb] using this)
    have anb : a ≠ b := fun c => nz (by
      have := congrFun (congrFun c 0) 0
      simpa [ha, hb] using this)
    have pk : π ^ k * π ^ k ≠ 0 := by
      rw [← pow_add, show k + k = t - 1 by omega]
      exact h.ne
    have haa : a * a ≠ 0 := fun c => pk (by
      have := congrFun (congrFun c 0) 0
      simpa [ha, Matrix.mul_apply, Fin.sum_univ_two] using this)
    have hbb : b * b ≠ 0 := fun c => pk (by
      have := congrFun (congrFun c 1) 1
      simpa [hb, Matrix.mul_apply, Fin.sum_univ_two] using this)
    have sqf : (insert a (insert b (boxM S))).filter (fun x => x * x = 0) = boxM S := by
      rw [filter_insert, if_neg haa, filter_insert, if_neg hbb,
        filter_true_of_mem fun z hz => zz z hz z hz]
    have bc : (boxM S).card = q ^ (2 * t - 1) := by
      rw [card_boxM]
      simp only [hS, Fin.isValue, zero_ne_one, and_false, if_false, and_self, if_true,
        one_ne_zero, false_and, h.card_dv (show k ≤ t by omega),
        h.card_dv (show k + 1 ≤ t by omega), ← pow_add]
      rw [show t - (k + 1) + (t - k) + (t - (k + 1) + (t - (k + 1))) = 2 * t - 1 by omega]
    refine ⟨insert a (insert b (boxM S)), ⟨mem_insert_of_mem (mem_insert_of_mem mem0), ?_⟩, ?_,
      by rw [sqf, bc], fun x hx y hy sx sy => ?_⟩
    rotate_left 2
    · have mx : x ∈ boxM S := sqf ▸ mem_filter.2 ⟨hx, sx⟩
      have my : y ∈ boxM S := sqf ▸ mem_filter.2 ⟨hy, sy⟩
      exact zz x mx y my
    · intro x hx y hy ne
      simp only [mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact absurd rfl ne
      · exact Or.inl ab
      · exact Or.inr (za _ hy)
      · exact Or.inl ba
      · exact absurd rfl ne
      · exact Or.inl (bz _ hy)
      · exact Or.inl (za _ hx)
      · exact Or.inr (bz _ hx)
      · exact Or.inl (zz _ hx _ hy)
    · rw [card_insert_of_notMem, card_insert_of_notMem bnS, bc]
      rw [mem_insert, not_or]
      exact ⟨anb, anS⟩

end Lower

/-! ### The zero-divisor graph -/

section Graph

variable {R : Type u} [CommRing R]

/-- The nonzero zero divisors of `M₂(R)`. -/
def IsVertex (x : Matrix (Fin 2) (Fin 2) R) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

variable (R) in
/-- The undirected zero-divisor graph of `M₂(R)`. -/
def mzdg : SimpleGraph {x : Matrix (Fin 2) (Fin 2) R // IsVertex x} where
  Adj x y := x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The clique number of the zero-divisor graph of `2 × 2` matrices over a finite chain ring. -/
theorem cliqueNum_matrix [Fintype R] [DecidableEq R] {π : R} {t q : ℕ} (h : Chain π t q) :
    (mzdg R).cliqueNum = if Even t then q ^ (2 * t) - 1 else q ^ (2 * t - 1) + 1 := by
  classical
  have hq := h.two_le
  have ht := h.one_le
  have : Fintype {x : Matrix (Fin 2) (Fin 2) R // IsVertex x} := Fintype.ofFinite _
  obtain ⟨D, hD, hc, -⟩ := h.exists_clique
  have big : 3 ≤ D.card := by
    rw [hc]
    split_ifs with he
    · have : q ^ 2 ≤ q ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      omega
    · have : q ^ 1 ≤ q ^ (2 * t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at this
      omega
  have low : D.card - 1 ≤ (mzdg R).cliqueNum := by
    have hv : ∀ x ∈ D.erase 0, IsVertex x := by
      intro x hx
      obtain ⟨x0, xD⟩ := mem_erase.1 hx
      have : 0 < ((D.erase 0).erase x).card := by
        rw [card_erase_of_mem hx, card_erase_of_mem hD.1]
        omega
      obtain ⟨y, hy⟩ := card_pos.1 this
      obtain ⟨yx, hy⟩ := mem_erase.1 hy
      obtain ⟨y0, yD⟩ := mem_erase.1 hy
      exact ⟨x0, y, y0, hD.2 x xD y yD (Ne.symm yx)⟩
    have hcl : (mzdg R).IsClique ((D.erase 0).subtype IsVertex : Set _) := by
      intro v hv' w hw' ne
      have m : ∀ z : {x : Matrix (Fin 2) (Fin 2) R // IsVertex x},
          z ∈ (((D.erase 0).subtype IsVertex : Finset _) : Set _) → z.1 ∈ D := fun z hz =>
        (mem_erase.1 (mem_subtype.1 hz)).2
      exact ⟨ne, hD.2 _ (m v hv') _ (m w hw') fun c => ne (Subtype.ext c)⟩
    have := hcl.card_le_cliqueNum
    rwa [card_subtype, filter_true_of_mem hv, card_erase_of_mem hD.1] at this
  have up : (mzdg R).cliqueNum + 1 ≤ bnd 1 q t := by
    obtain ⟨s, hs⟩ := (mzdg R).exists_isNClique_cliqueNum
    set C := s.image Subtype.val with hC
    have h0 : (0 : Matrix (Fin 2) (Fin 2) R) ∉ C := by
      intro c
      obtain ⟨v, -, hv⟩ := mem_image.1 c
      exact v.2.1 hv
    have hCl : Cl (insert 0 C) := by
      refine ⟨mem_insert_self _ _, fun x hx y hy ne => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl (zero_mul _)
      rcases mem_insert.1 hy with rfl | hy
      · exact Or.inl (mul_zero _)
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      exact (hs.isClique hv hw fun c => ne (c ▸ rfl)).2
    have := wt_le_bnd t R π q h (insert 0 C) hCl 1 le_rfl
    unfold wt at this
    rw [one_mul, card_filter_add_card_filter_not, card_insert_of_notMem h0, hC,
      card_image_of_injective _ Subtype.val_injective, hs.card_eq] at this
    exact this
  rw [hc] at low big
  unfold bnd at up
  split_ifs at low up big ⊢ <;> omega

end Graph

/-! ### `ℤ / p ^ t` and the Lipschitz quaternions -/

theorem chain_zmod (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t) : Chain (p : ZMod (p ^ t)) t p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : ∀ x : ZMod (p ^ t), (p : ZMod (p ^ t)) ∣ x ↔ p ∣ x.val := by
    intro x
    constructor
    · rintro ⟨c, rfl⟩
      have h1 : p ∣ p ^ t := dvd_pow_self p (by omega)
      have := congrArg (ZMod.castHom h1 (ZMod p)) (ZMod.natCast_zmod_val ((p : ZMod (p ^ t)) * c))
      rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
        ZMod.natCast_eq_zero_iff] at this
      exact this
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]⟩
  refine ⟨ht, fun x => ?_, ?_, ?_, ?_⟩
  · have h1 : IsUnit x ↔ Nat.Coprime x.val (p ^ t) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact ZMod.isUnit_iff_coprime _ _
    rw [h1, hdvd, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      hp.coprime_iff_not_dvd, not_not]
  · rw [← Nat.cast_pow, ZMod.natCast_self]
  · rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  · rw [Nat.card_zmod]

theorem exists_sq_add_sq (p t : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a b : ZMod (p ^ t), a ^ 2 + b ^ 2 + 1 = 0 := by
  have hp : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have key : ∀ m : ℕ, 1 ≤ m → ∃ a b : ℤ, ¬(p : ℤ) ∣ a ∧ (p : ℤ) ^ m ∣ a ^ 2 + b ^ 2 + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨a, b, hab⟩ : ∃ a b : ZMod p, a ≠ 0 ∧ a ^ 2 + b ^ 2 + 1 = 0 := by
        obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
        by_cases ha : a = 0
        · refine ⟨b, a, fun hb => ?_, by rw [add_comm (b ^ 2), hab, neg_add_cancel]⟩
          rw [ha, hb] at hab
          simp at hab
        · exact ⟨a, b, ha, by rw [hab, neg_add_cancel]⟩
      refine ⟨a.val, b.val, ?_, ?_⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hab.1
      · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hab.2
    | succ m hm ih =>
      obtain ⟨a, b, ha, g, hg⟩ := ih
      have h2 : ¬(p : ℤ) ∣ 2 * a := by
        intro c
        rcases hpZ.dvd_or_dvd c with c | c
        · have : p ∣ 2 := by exact_mod_cast c
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
        · exact ha c
      obtain ⟨c, s, hcs⟩ := (hpZ.coprime_iff_not_dvd.2 h2)
      have pm : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self _ (by omega)
      refine ⟨a - (p : ℤ) ^ m * g * s, b, fun c' => ha ?_, ?_⟩
      · have := dvd_add c' (show (p : ℤ) ∣ (p : ℤ) ^ m * g * s from (pm.mul_right _).mul_right _)
        rwa [sub_add_cancel] at this
      · have e : (a - (p : ℤ) ^ m * g * s) ^ 2 + b ^ 2 + 1 =
            (p : ℤ) ^ m * (p * (g * c)) + (p : ℤ) ^ m * ((p : ℤ) ^ m * (g ^ 2 * s ^ 2)) := by
          linear_combination hg - ((p : ℤ) ^ m * g) * hcs
        rw [e, pow_succ]
        exact dvd_add (mul_dvd_mul_left _ (dvd_mul_right _ _))
          (mul_dvd_mul_left _ (pm.mul_right _))
  obtain ⟨a, b, -, h⟩ := key (t + 1) (by omega)
  refine ⟨a, b, ?_⟩
  have : ((a ^ 2 + b ^ 2 + 1 : ℤ) : ZMod (p ^ t)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact (pow_dvd_pow _ (Nat.le_succ t)).trans h
  simpa using this

open Quaternion

/-- The splitting `ℍ[S] → M₂(S)` when `a² + b² = -1`. -/
def toM {S : Type*} [CommRing S] (a b : S) (h : a ^ 2 + b ^ 2 + 1 = 0) :
    ℍ[S] →+* Matrix (Fin 2) (Fin 2) S where
  toFun x := !![x.re + a * x.imI - b * x.imK, b * x.imI + x.imJ + a * x.imK;
    b * x.imI - x.imJ + a * x.imK, x.re - a * x.imI + b * x.imK]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
    · linear_combination (-(x.imI * y.imI + x.imK * y.imK)) * h
    · linear_combination (-(x.imI * y.imK - x.imK * y.imI)) * h
    · linear_combination (-(x.imK * y.imI - x.imI * y.imK)) * h
    · linear_combination (-(x.imI * y.imI + x.imK * y.imK)) * h

theorem toM_bijective {N : ℕ} [NeZero N] (h2 : IsUnit (2 : ZMod N)) (a b : ZMod N)
    (h : a ^ 2 + b ^ 2 + 1 = 0) : Function.Bijective (toM a b h) := by
  have inj : Function.Injective (toM a b h) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ∀ i j, toM a b h x i j = 0 := fun i j => by rw [hx]; rfl
    have e00 : x.re + a * x.imI - b * x.imK = 0 := e 0 0
    have e01 : b * x.imI + x.imJ + a * x.imK = 0 := e 0 1
    have e10 : b * x.imI - x.imJ + a * x.imK = 0 := e 1 0
    have e11 : x.re - a * x.imI + b * x.imK = 0 := e 1 1
    have c : ∀ z : ZMod N, 2 * z = 0 → z = 0 := fun z hz => (h2.mul_right_eq_zero).1 hz
    have r0 : x.re = 0 := c _ (by linear_combination e00 + e11)
    have j0 : x.imJ = 0 := c _ (by linear_combination e01 - e10)
    have u : a * x.imI - b * x.imK = 0 := c _ (by linear_combination e00 - e11)
    have v : b * x.imI + a * x.imK = 0 := c _ (by linear_combination e01 + e10)
    have i0 : x.imI = 0 := by linear_combination (-a) * u + (-b) * v + x.imI * h
    have k0 : x.imK = 0 := by linear_combination b * u + (-a) * v + x.imK * h
    ext <;> assumption
  have : Finite ℍ[ZMod N] := Finite.of_equiv _ (QuaternionAlgebra.equivProd _ _ _).symm
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
  have e : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod N)) = N ^ 4 := by
    change Nat.card (Fin 2 → Fin 2 → ZMod N) = N ^ 4
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul]
  rw [e, ZdgQuat.card_quaternion]

theorem cliqueNum_le_of_iso {α β : Type*} [Finite α] [Finite β] {G : SimpleGraph α}
    {H : SimpleGraph β} (f : G ≃g H) : G.cliqueNum ≤ H.cliqueNum := by
  have : Fintype α := Fintype.ofFinite _
  have : Fintype β := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have : H.IsClique (s.map f.toEquiv.toEmbedding : Set β) := by
    intro x hx y hy ne
    rw [coe_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact f.map_adj_iff.2 (hs.isClique hu hv fun c => ne (c ▸ rfl))
  have h := this.card_le_cliqueNum
  rwa [card_map, hs.card_eq] at h

theorem cliqueNum_iso {α β : Type*} [Finite α] [Finite β] {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) : G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_of_iso f) (cliqueNum_le_of_iso f.symm)

/-- The clique number of the zero-divisor graph of the Lipschitz quaternions modulo an odd prime
power. -/
theorem cliqueNum_zdg_odd_prime_pow (p t : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ht : 1 ≤ t) :
    (ZdgQuat.zdg (p ^ t)).cliqueNum =
      if Even t then p ^ (2 * t) - 1 else p ^ (2 * t - 1) + 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : IsUnit (2 : ZMod (p ^ t)) := by
    have : Nat.Coprime 2 (p ^ t) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 (p ^ t)).2 this
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq p t hp2
  set e : ℍ[ZMod (p ^ t)] ≃+* Matrix (Fin 2) (Fin 2) (ZMod (p ^ t)) :=
    RingEquiv.ofBijective (toM a b hab) (toM_bijective h2 a b hab) with he
  have hv : ∀ x, ZdgQuat.IsVertex (p ^ t) x ↔ IsVertex (e x) := by
    intro x
    unfold ZdgQuat.IsVertex IsVertex
    rw [Ne, Ne, map_eq_zero_iff e e.injective]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, y0, hy⟩
      refine ⟨e y, (map_eq_zero_iff e e.injective).not.2 y0, ?_⟩
      simpa only [← map_mul, map_eq_zero_iff e e.injective] using hy
    · rintro ⟨y, y0, hy⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      refine ⟨z, fun c => y0 (by rw [c, map_zero]), ?_⟩
      simpa only [← map_mul, map_eq_zero_iff e e.injective] using hy
  let f : ZdgQuat.zdg (p ^ t) ≃g mzdg (ZMod (p ^ t)) :=
    { toEquiv := e.toEquiv.subtypeEquiv hv
      map_rel_iff' := by
        intro x y
        change (_ ≠ _ ∧ (e x.1 * e y.1 = 0 ∨ e y.1 * e x.1 = 0)) ↔
          (x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0))
        simp only [← map_mul, map_eq_zero_iff e e.injective, Ne, EmbeddingLike.apply_eq_iff_eq] }
  have : Finite ℍ[ZMod (p ^ t)] := Finite.of_equiv _ e.toEquiv.symm
  rw [cliqueNum_iso f, cliqueNum_matrix (chain_zmod p t ht)]

end ZdgChain
