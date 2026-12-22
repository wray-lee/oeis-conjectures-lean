import Proofs.LehmerHomomesy_Orbit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
Orbit character `chi`: definitions, the last-four-values expression,
orbit invariance, `sum chi = 0`, the homomesy bridge, the occGen Fourier
identity, and the sign flip under right multiplication by `swap (n-2) (n-1)`.
-/

namespace LehmerHomomesy

/-- `(-1) ^ (L_{n-2} + L_{n-4})`, written with the last four values of `σ`. -/
def chi {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) : ℤ :=
  (-1) ^ ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf σ ⟨n - 4, by omega⟩).1)

/-- `σ` restricted to the positions `idx` has the relative order of `pat`. -/
def Matches {n k : ℕ} (pat : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n)) (idx : Fin k → Fin n) : Prop :=
  ∀ a b : Fin k, σ (idx a) < σ (idx b) ↔ pat a < pat b

open Classical in
/-- Average over `S_n` of `chi` restricted to the permutations matching `pat` at `idx`. -/
noncomputable def tailCoeff {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), if Matches pat σ idx then (chi hn σ : ℚ) else 0) / (n.factorial : ℚ)

/-- `idx` uses the position `n - 4 + t`. -/
def UsesTail {n k : ℕ} (idx : Fin k → Fin n) (t : ℕ) : Prop := ∃ a : Fin k, (idx a).1 + 4 = n + t

/-- The adjacency mask is respected. -/
def Respects {n k : ℕ} (adj : Fin (k - 1) → Bool) (idx : Fin k → Fin n) : Prop :=
  ∀ i : Fin (k - 1), adj i = true → (idx ⟨i.1 + 1, by omega⟩).1 = (idx ⟨i.1, by omega⟩).1 + 1

/-! ### Lehmer digits at the last four positions -/

/-- The Lehmer digit at `n-2` is the indicator `σ(n-1) < σ(n-2)`. -/
theorem lehmerCodeOf_last2 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (lehmerCodeOf σ ⟨n - 2, by omega⟩).1 =
      if σ ⟨n - 1, by omega⟩ < σ ⟨n - 2, by omega⟩ then 1 else 0 := by
  change ((Finset.univ : Finset (Fin n)).filter fun j =>
      (⟨n - 2, by omega⟩ : Fin n) < j ∧ σ j < σ ⟨n - 2, by omega⟩).card = _
  by_cases h : σ ⟨n - 1, by omega⟩ < σ ⟨n - 2, by omega⟩
  · rw [if_pos h]
    have hset : (Finset.univ.filter fun j =>
          (⟨n - 2, by omega⟩ : Fin n) < j ∧ σ j < σ ⟨n - 2, by omega⟩) =
        {⟨n - 1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hj1, -⟩
        have hj : j.1 = n - 1 := by
          have h1 := Fin.lt_def.mp hj1
          have h2 := j.2
          simp only at h1
          omega
        exact Fin.ext hj
      · intro hj
        subst hj
        refine ⟨?_, h⟩
        show (⟨n - 2, by omega⟩ : Fin n).1 < (⟨n - 1, by omega⟩ : Fin n).1
        simp only
        omega
    rw [hset, Finset.card_singleton]
  · rw [if_neg h]
    have hset : (Finset.univ.filter fun j =>
          (⟨n - 2, by omega⟩ : Fin n) < j ∧ σ j < σ ⟨n - 2, by omega⟩) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hj1, hj2⟩
      have hj : j = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        have h1 := Fin.lt_def.mp hj1
        have h2 := j.2
        simp only at h1 ⊢
        omega
      rw [hj] at hj2
      exact h hj2
    rw [hset, Finset.card_empty]

/-- The Lehmer digit at `n-4` counts last-three values below `σ(n-4)`. -/
theorem lehmerCodeOf_last4 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (lehmerCodeOf σ ⟨n - 4, by omega⟩).1 =
      ((if σ ⟨n - 3, by omega⟩ < σ ⟨n - 4, by omega⟩ then 1 else 0) +
        (if σ ⟨n - 2, by omega⟩ < σ ⟨n - 4, by omega⟩ then 1 else 0) +
        (if σ ⟨n - 1, by omega⟩ < σ ⟨n - 4, by omega⟩ then 1 else 0)) := by
  have heq : ((Finset.univ : Finset (Fin n)).filter fun j =>
        (⟨n - 4, by omega⟩ : Fin n) < j ∧ σ j < σ ⟨n - 4, by omega⟩) =
      ({(⟨n - 3, by omega⟩ : Fin n), (⟨n - 2, by omega⟩ : Fin n),
        (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)).filter
        (fun j => σ j < σ ⟨n - 4, by omega⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj2⟩
      have hlt : n - 4 < j.1 := hj1
      have hle : j.1 < n := j.2
      have hcases : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
      rcases hcases with h | h | h
      · exact ⟨Or.inl (Fin.ext h), hj2⟩
      · exact ⟨Or.inr (Or.inl (Fin.ext h)), hj2⟩
      · exact ⟨Or.inr (Or.inr (Fin.ext h)), hj2⟩
    · rintro ⟨hj, hj2⟩
      rcases hj with h | h | h
      · subst h
        exact ⟨Fin.mk_lt_mk.mpr (by omega), hj2⟩
      · subst h
        exact ⟨Fin.mk_lt_mk.mpr (by omega), hj2⟩
      · subst h
        exact ⟨Fin.mk_lt_mk.mpr (by omega), hj2⟩
  have hcard : ∀ c : Fin n,
      ({c} : Finset (Fin n)).filter (fun j => σ j < σ ⟨n - 4, by omega⟩) =
        if σ c < σ ⟨n - 4, by omega⟩ then {c} else ∅ := by
    intro c
    by_cases hc : σ c < σ ⟨n - 4, by omega⟩
    · rw [if_pos hc, Finset.filter_true_of_mem]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hc
    · rw [if_neg hc, Finset.filter_false_of_mem]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hc
  -- The target .1 is definitionally the filter card.
  show ((Finset.univ : Finset (Fin n)).filter fun j =>
      (⟨n - 4, by omega⟩ : Fin n) < j ∧ σ j < σ ⟨n - 4, by omega⟩).card = _
  rw [heq]
  have hsplit : ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) =
      {⟨n - 3, by omega⟩} ∪ ({⟨n - 2, by omega⟩} ∪ {⟨n - 1, by omega⟩}) := by
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  rw [hsplit, Finset.filter_union, Finset.filter_union]
  have hdisjA : Disjoint
      (({⟨n - 2, by omega⟩} : Finset (Fin n)).filter (fun j => σ j < σ ⟨n - 4, by omega⟩))
      (({⟨n - 1, by omega⟩} : Finset (Fin n)).filter (fun j => σ j < σ ⟨n - 4, by omega⟩)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    have h1 := Finset.mem_filter.mp hx
    have h2 := Finset.mem_filter.mp hx2
    rw [Finset.mem_singleton] at h1 h2
    have heq2 := h1.1.symm.trans h2.1
    have hv := congrArg Fin.val heq2
    simp only at hv
    omega
  have hdisjB : Disjoint
      (({⟨n - 3, by omega⟩} : Finset (Fin n)).filter (fun j => σ j < σ ⟨n - 4, by omega⟩))
      ((Finset.filter (fun j => σ j < σ ⟨n - 4, by omega⟩) {⟨n - 2, by omega⟩}) ∪
        (Finset.filter (fun j => σ j < σ ⟨n - 4, by omega⟩) {⟨n - 1, by omega⟩})) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    have h1 := Finset.mem_filter.mp hx
    rw [Finset.mem_singleton] at h1
    rcases Finset.mem_union.mp hx2 with h | h
    · have h2 := Finset.mem_filter.mp h
      rw [Finset.mem_singleton] at h2
      have heq2 := h1.1.symm.trans h2.1
      have hv := congrArg Fin.val heq2
      simp only at hv
      omega
    · have h2 := Finset.mem_filter.mp h
      rw [Finset.mem_singleton] at h2
      have heq2 := h1.1.symm.trans h2.1
      have hv := congrArg Fin.val heq2
      simp only at hv
      omega
  rw [Finset.card_union_of_disjoint hdisjB, Finset.card_union_of_disjoint hdisjA]
  rw [hcard, hcard, hcard]
  split_ifs <;> simp_all

/-- `chi` from the last four values only. -/
theorem chi_eq_lastFour {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    chi hn σ = (-1) ^ ((if σ ⟨n - 1, by omega⟩ < σ ⟨n - 2, by omega⟩ then 1 else 0) +
      ((if σ ⟨n - 3, by omega⟩ < σ ⟨n - 4, by omega⟩ then 1 else 0) +
        (if σ ⟨n - 2, by omega⟩ < σ ⟨n - 4, by omega⟩ then 1 else 0) +
        (if σ ⟨n - 1, by omega⟩ < σ ⟨n - 4, by omega⟩ then 1 else 0))) := by
  unfold chi
  rw [lehmerCodeOf_last2 hn σ, lehmerCodeOf_last4 hn σ]

/-- `chi` takes only values `±1`. -/
theorem chi_eq_one_or_neg_one {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    chi hn σ = 1 ∨ chi hn σ = -1 := by
  unfold chi
  rcases Nat.even_or_odd ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
    (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) with h | h
  · left
    obtain ⟨t, ht⟩ := h
    have h2 : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
        (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) = 2 * t := by omega
    rw [h2, pow_mul]
    simp
  · right
    obtain ⟨t, ht⟩ := h
    have h2 : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
        (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) = 2 * t + 1 := by omega
    rw [h2, pow_add, pow_mul]
    simp

/-- Exponent parity form of `chi`. -/
theorem chi_eq_pow_parity {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    chi hn σ = (-1) ^ (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
      (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) % 2) := by
  unfold chi
  have hmod : ((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
      (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) =
      2 * (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
        (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) / 2) +
        (((lehmerCodeOf σ ⟨n - 2, by omega⟩).1 +
          (lehmerCodeOf σ ⟨n - 4, by omega⟩).1) % 2) := (Nat.div_add_mod _ 2).symm
  rw [hmod, pow_add, pow_mul]
  simp

/-! ### Orbit invariance -/

/-- `chi` is invariant under Lehmer rotation. -/
theorem chi_lehmerRot_pow {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    chi hn ((lehmerRot ^ k) σ) = chi hn σ := by
  have hn4 : (⟨n - 4, by omega⟩ : Fin n).1 + 2 < n := by simp only; omega
  have heven : Even (n - (⟨n - 4, by omega⟩ : Fin n).1 - 2) := by
    use 1
    simp only
    omega
  have hpar := parity_add_invariant σ ⟨n - 4, by omega⟩ hn4 heven k
  have heq2 : (⟨(⟨n - 4, by omega⟩ : Fin n).1 + 2, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [heq2] at hpar
  have hcomm : ∀ (τ : Equiv.Perm (Fin n)),
      ((lehmerCodeOf τ ⟨n - 2, by omega⟩).1 + (lehmerCodeOf τ ⟨n - 4, by omega⟩).1) % 2 =
      ((lehmerCodeOf τ ⟨n - 4, by omega⟩).1 + (lehmerCodeOf τ ⟨n - 2, by omega⟩).1) % 2 := by
    intro τ
    rw [Nat.add_comm]
  rw [chi_eq_pow_parity, chi_eq_pow_parity, hcomm, hcomm, hpar]

/-! ### Sign flip under right multiplication by `swap (n-2) (n-1)` -/

/-- `chi` flips sign under `σ ↦ σ * swap (n-2) (n-1)`. -/
theorem chi_mul_swap_last_two {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    chi hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) = -chi hn σ := by
  set a : Fin n := ⟨n - 2, by omega⟩ with hadef
  set b : Fin n := ⟨n - 1, by omega⟩ with hbdef
  set p : Fin n := ⟨n - 3, by omega⟩ with hpdef
  set q : Fin n := ⟨n - 4, by omega⟩ with hqdef
  have hab : a ≠ b := by
    intro h; have := congrArg Fin.val h; simp only [hadef, hbdef] at this; omega
  have hne : ∀ x : Fin n, x ≠ a → x ≠ b → (σ * Equiv.swap a b) x = σ x := by
    intro x hx hy
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have hχ : ∀ τ : Equiv.Perm (Fin n),
      chi hn τ = (-1 : ℤ) ^ ((if τ b < τ a then 1 else 0) +
        ((if τ p < τ q then 1 else 0) + (if τ a < τ q then 1 else 0) +
          (if τ b < τ q then 1 else 0))) := by
    intro τ
    have e := chi_eq_lastFour hn τ
    exact e
  have hpa1 : p ≠ a := by
    intro h; have := congrArg Fin.val h; simp only [hpdef, hadef] at this; omega
  have hpa2 : p ≠ b := by
    intro h; have := congrArg Fin.val h; simp only [hpdef, hbdef] at this; omega
  have hqa1 : q ≠ a := by
    intro h; have := congrArg Fin.val h; simp only [hqdef, hadef] at this; omega
  have hqa2 : q ≠ b := by
    intro h; have := congrArg Fin.val h; simp only [hqdef, hbdef] at this; omega
  have hp_eq : (σ * Equiv.swap a b) p = σ p := hne p hpa1 hpa2
  have hq_eq : (σ * Equiv.swap a b) q = σ q := hne q hqa1 hqa2
  have ha_eq : (σ * Equiv.swap a b) a = σ b := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hb_eq : (σ * Equiv.swap a b) b = σ a := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hne_ab : σ a ≠ σ b := σ.injective.ne hab
  -- Abbreviate the four indicators for σ and for σ*swap.
  set I1 : ℕ := if σ b < σ a then 1 else 0 with hI1
  set I2 : ℕ := if σ p < σ q then 1 else 0 with hI2
  set I3 : ℕ := if σ a < σ q then 1 else 0 with hI3
  set I4 : ℕ := if σ b < σ q then 1 else 0 with hI4
  have hswapI1 : (if (σ * Equiv.swap a b) b < (σ * Equiv.swap a b) a then 1 else 0) =
      (if σ a < σ b then 1 else 0) := by rw [ha_eq, hb_eq]
  have hswapI2 : (if (σ * Equiv.swap a b) p < (σ * Equiv.swap a b) q then 1 else 0) = I2 := by
    rw [hp_eq, hq_eq]
  have hswapI3 : (if (σ * Equiv.swap a b) a < (σ * Equiv.swap a b) q then 1 else 0) = I4 := by
    rw [ha_eq, hq_eq]
  have hswapI4 : (if (σ * Equiv.swap a b) b < (σ * Equiv.swap a b) q then 1 else 0) = I3 := by
    rw [hb_eq, hq_eq]
  have hpair : (if σ a < σ b then 1 else 0) + I1 = 1 := by
    by_cases h1 : σ b < σ a
    · have h2 : ¬ σ a < σ b := fun h => absurd (lt_trans h h1) (lt_irrefl _)
      simp [hI1, h1, h2]
    · have h2 : σ a < σ b := by
        rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hne_ab
        · exact absurd hgt h1
      simp [hI1, h1, h2]
  have hI1eq : I1 = (if σ b < σ a then 1 else 0) := rfl
  have hI2eq : I2 = (if σ p < σ q then 1 else 0) := rfl
  have hI3eq : I3 = (if σ a < σ q then 1 else 0) := rfl
  have hI4eq : I4 = (if σ b < σ q then 1 else 0) := rfl
  rw [hχ (σ * Equiv.swap a b), hχ σ, hswapI1, hswapI2, hswapI3, hswapI4]
  simp only [← hI1eq, ← hI2eq, ← hI3eq, ← hI4eq]
  by_cases h1 : σ b < σ a
  · have h2 : ¬ σ a < σ b := fun h => absurd (lt_trans h h1) (lt_irrefl _)
    have hI1v : I1 = 1 := by rw [hI1eq, if_pos h1]
    have hifv : (if σ a < σ b then (1 : ℕ) else 0) = 0 := if_neg h2
    rw [hifv, hI1v]
    have eL : (0 : ℕ) + ((I2 + I4) + I3) = I2 + I3 + I4 := by omega
    have eR : (1 : ℕ) + ((I2 + I3) + I4) = 1 + (I2 + I3 + I4) := by omega
    rw [eL, eR, pow_add, pow_add, pow_add, pow_one]
    rw [← pow_add, ← pow_add]
    simp [mul_assoc, add_comm, add_left_comm]
  · have h2 : σ a < σ b := by
      rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hne_ab
      · exact absurd hgt h1
    have hI1v : I1 = 0 := by rw [hI1eq, if_neg h1]
    have hifv : (if σ a < σ b then (1 : ℕ) else 0) = 1 := if_pos h2
    rw [hifv, hI1v]
    have eL : (1 : ℕ) + ((I2 + I4) + I3) = 1 + (I2 + I3 + I4) := by omega
    have eR : (0 : ℕ) + ((I2 + I3) + I4) = I2 + I3 + I4 := by omega
    rw [eL, eR, pow_add]
    simp

/-! ### `sum chi = 0` and the homomesy bridge -/

theorem sum_chi_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), chi hn σ = 0 := by
  classical
  have hswap : ∀ σ : Equiv.Perm (Fin n),
      chi hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) = -chi hn σ :=
    fun σ => chi_mul_swap_last_two hn σ
  have hcomp : (∑ σ : Equiv.Perm (Fin n),
        chi hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩)) =
      ∑ σ : Equiv.Perm (Fin n), chi hn σ := by
    have h := Equiv.sum_comp
      (Equiv.mulRight (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩))
      (fun σ => chi hn σ)
    exact h
  have hneg : (∑ σ : Equiv.Perm (Fin n), chi hn σ) =
      ∑ σ : Equiv.Perm (Fin n),
        chi hn (σ * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) := hcomp.symm
  rw [Finset.sum_congr rfl (fun σ _ => hswap σ)] at hneg
  have hneg2 : (∑ σ : Equiv.Perm (Fin n), chi hn σ) =
      -(∑ σ : Equiv.Perm (Fin n), chi hn σ) := by
    conv_lhs => rw [hneg]
    exact Finset.sum_neg_distrib (fun σ => chi hn σ)
  have h2 : (2 : ℤ) * (∑ σ : Equiv.Perm (Fin n), chi hn σ) = 0 := by linarith [hneg2]
  have : (∑ σ : Equiv.Perm (Fin n), chi hn σ) = 0 := by linarith
  exact this

theorem sum_mul_chi_eq_zero_of_homomesic {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin n) → ℤ)
    (hf : IsHomomesicZ f) : ∑ σ, f σ * chi hn σ = 0 := by
  have hconst := (isHomomesicZ_iff_sum_eq f).mp hf
  set P := orbitPeriod n with hPdef
  set A : ℤ := ∑ j ∈ Finset.range P, f ((lehmerRot ^ j) 1) with hAdef
  have hPpos : (P : ℤ) ≠ 0 := by
    have hpos : 0 < P := orbitPeriod_pos n
    exact_mod_cast hpos.ne'
  have hdouble : (P : ℤ) * (∑ σ : Equiv.Perm (Fin n), f σ * chi hn σ) = 0 := by
    calc (P : ℤ) * (∑ σ : Equiv.Perm (Fin n), f σ * chi hn σ)
        = ∑ _j ∈ Finset.range P, ∑ σ : Equiv.Perm (Fin n), f σ * chi hn σ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range P, ∑ σ : Equiv.Perm (Fin n),
            f ((lehmerRot ^ j) σ) * chi hn ((lehmerRot ^ j) σ) := by
          apply Finset.sum_congr rfl
          intro j _
          have hcomp := Equiv.sum_comp (lehmerRot ^ j) (fun σ => f σ * chi hn σ)
          rw [← hcomp]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Finset.range P,
            f ((lehmerRot ^ j) σ) * chi hn ((lehmerRot ^ j) σ) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), A * chi hn σ := by
          apply Finset.sum_congr rfl
          intro σ _
          have hterm : ∀ j : ℕ, f ((lehmerRot ^ j) σ) * chi hn ((lehmerRot ^ j) σ) =
              f ((lehmerRot ^ j) σ) * chi hn σ := by
            intro j
            rw [chi_lehmerRot_pow hn σ j]
          rw [Finset.sum_congr rfl (fun j _ => hterm j)]
          rw [← Finset.sum_mul, hconst σ 1]
      _ = A * (∑ σ : Equiv.Perm (Fin n), chi hn σ) := by rw [Finset.mul_sum]
      _ = 0 := by rw [sum_chi_eq_zero hn, mul_zero]
  exact (mul_eq_zero.mp hdouble).elim (fun h => absurd h hPpos) id

/-! ### Occurrence Fourier identity -/

open Classical in
theorem sum_occGen_mul_chi {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ) * chi hn σ : ℤ) : ℚ) =
      n.factorial * ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeff hn pat idx := by
  classical
  have hfact : (n.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  have hcard : ∀ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℚ) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        if Matches pat σ idx then (1 : ℚ) else 0 := by
    intro σ
    have hset : (Finset.univ.filter (isOccGen pat adj σ)) =
        (Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx)).filter
          (fun idx => Matches pat σ idx) := by
      ext idx
      constructor
      · intro hidx
        rw [Finset.mem_filter] at hidx ⊢
        obtain ⟨-, hocc⟩ := hidx
        obtain ⟨h1, h2, h3⟩ := hocc
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h1, h2⟩, h3⟩
      · intro hidx
        rw [Finset.mem_filter] at hidx ⊢
        obtain ⟨hmem, h3⟩ := hidx
        rw [Finset.mem_filter] at hmem
        obtain ⟨-, h1, h2⟩ := hmem
        exact ⟨Finset.mem_univ idx, h1, h2, h3⟩
    unfold occGen
    rw [hset, Finset.card_filter]
    push_cast
    rfl
  have hLHS : ((∑ σ : Equiv.Perm (Fin n), (occGen pat adj σ : ℤ) * chi hn σ : ℤ) : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ idx ∈ Finset.univ.filter
        (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
          (if Matches pat σ idx then (chi hn σ : ℚ) else 0) := by
    have hcast : ∀ σ : Equiv.Perm (Fin n),
        (((occGen pat adj σ : ℤ) * chi hn σ : ℤ) : ℚ) =
        (occGen pat adj σ : ℚ) * (chi hn σ : ℚ) := by
      intro σ
      push_cast
      ring
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rw [hcard σ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro idx _
    split_ifs <;> simp
  rw [hLHS, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx _
  unfold tailCoeff
  rw [mul_div_cancel₀ _ hfact]

end LehmerHomomesy
