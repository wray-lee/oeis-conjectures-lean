import Proofs.LehmerFin_Defs
import Proofs.LehmerCob
import Proofs.LehmerHomomesy_Orbit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis

/-!
Resonance vanishing on homomesic pattern combinations and the rank estimate
obtained from convergent families of linear functionals.
-/

open Finset
open Filter Topology

namespace LehmerLim

/-- `ζ^m = 1` for `ζ = exp(-2πiξ/m)` when `m ≠ 0`. -/
theorem zeta_pow_eq_one (ξ : ℤ) {m : ℕ} (hm : m ≠ 0) : (zeta ξ m) ^ m = 1 := by
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (-(2 * Real.pi * Complex.I * ξ) / m) =
      (-ξ) * (2 * Real.pi * Complex.I) := by
    field_simp
  have harg2 : (-ξ : ℂ) * (2 * Real.pi * Complex.I) = ((-ξ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, harg2, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Under the resonance condition the product of the roots of unity is `1`. -/
theorem zeta_prod_eq_one {n r : ℕ} (p : Fin r → Fin n) (ξ : Fin r → ℤ)
    (hres : ∑ i, (ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) = 0) :
    ∏ i, zeta (ξ i) (n - (p i).1) = 1 := by
  have hcast : ((∑ i, (ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) : ℚ) : ℂ) = 0 := by
    rw [hres]; norm_num
  have hsumC : ∑ i, (-(2 * Real.pi * Complex.I * ξ i) / ((n - (p i).1 : ℕ) : ℂ)) = 0 := by
    have hterm : ∀ i : Fin r,
        (-(2 * Real.pi * Complex.I * ξ i) / ((n - (p i).1 : ℕ) : ℂ)) =
          (2 * Real.pi * Complex.I) *
            (-(((ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) : ℚ) : ℂ)) := by
      intro i
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    have h2 : (∑ i, -(((ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) : ℚ) : ℂ)) = 0 := by
      have h3 : (∑ i, (((ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) : ℚ) : ℂ)) = 0 := by
        rw [← Rat.cast_sum]
        exact hcast
      rw [Finset.sum_neg_distrib, h3, neg_zero]
    rw [h2, mul_zero]
  unfold zeta
  rw [← Complex.exp_sum, hsumC, Complex.exp_zero]

/-- The character is invariant under Lehmer code rotation at resonance. -/
theorem zeta_prod_lehmerRot {n r : ℕ} (p : Fin r → Fin n) (ξ : Fin r → ℤ)
    (hres : ∑ i, (ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) = 0) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i, zeta (ξ i) (n - (p i).1) ^
      (LehmerHomomesy.lehmerCodeOf ((LehmerHomomesy.lehmerRot ^ k) σ) (p i)).1) =
    ∏ i, zeta (ξ i) (n - (p i).1) ^
      (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := by
  have hfactor : ∀ i : Fin r, zeta (ξ i) (n - (p i).1) ^
        (LehmerHomomesy.lehmerCodeOf ((LehmerHomomesy.lehmerRot ^ k) σ) (p i)).1 =
      zeta (ξ i) (n - (p i).1) ^
        (LehmerHomomesy.lehmerCodeOf σ (p i)).1 * zeta (ξ i) (n - (p i).1) ^ k := by
    intro i
    have hm0 : n - (p i).1 ≠ 0 := by have hlt := (p i).2; omega
    have hz1 := zeta_pow_eq_one (ξ i) hm0
    rw [LehmerHomomesy.lehmerRot_pow_apply]
    conv_rhs => rw [← pow_add]
    have hmod : (zeta (ξ i) (n - (p i).1)) ^
        (((LehmerHomomesy.lehmerCodeOf σ (p i)).1 + k) % (n - (p i).1)) =
        (zeta (ξ i) (n - (p i).1)) ^
        ((LehmerHomomesy.lehmerCodeOf σ (p i)).1 + k) := by
      conv_rhs => rw [← Nat.mod_add_div ((LehmerHomomesy.lehmerCodeOf σ (p i)).1 + k)
        (n - (p i).1)]
      rw [pow_add, pow_mul, hz1, one_pow, mul_one]
    rw [hmod]
  rw [Finset.prod_congr rfl (fun i _ => hfactor i), Finset.prod_mul_distrib]
  have hsecond : (∏ i, zeta (ξ i) (n - (p i).1) ^ k) = (∏ i, zeta (ξ i) (n - (p i).1)) ^ k :=
    Finset.prod_pow (s := Finset.univ) (f := fun i => zeta (ξ i) (n - (p i).1)) (n := k)
  rw [hsecond, zeta_prod_eq_one p ξ hres, one_pow, mul_one]

/-- The average of a homomesic rational combination over each orbit is constant. -/
theorem patComb_orbit_avg_const {k n : ℕ} (c : Equiv.Perm (Fin k) → ℚ)
    (hc : c ∈ LehmerHomomesy.homSpace k n) (σ τ : Equiv.Perm (Fin n)) :
    (∑ x ∈ LehmerHomomesy.orbitFinset σ, LehmerHomomesy.patComb c x) /
        (LehmerHomomesy.orbitPeriod n : ℚ) =
      (∑ x ∈ LehmerHomomesy.orbitFinset τ, LehmerHomomesy.patComb c x) /
        (LehmerHomomesy.orbitPeriod n : ℚ) := by
  have h := hc σ τ
  simp only [LehmerHomomesy.orbitFinset_card] at h
  exact h

/-- `exp(-2πiξ/m) ≠ 1` when `m ∤ ξ` in ℤ. -/
theorem zeta_ne_one_of_not_dvd (ξ : ℤ) {m : ℕ} (hm : m ≠ 0)
    (hnd : ¬ ((m : ℤ)) ∣ ξ) : zeta ξ m ≠ 1 := by
  intro h1
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold zeta at h1
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
  apply hnd
  have hmC : (m : ℂ) ≠ 0 := hm0'
  have h2 : (-(2 * Real.pi * Complex.I * ξ) / (m : ℂ)) = q * (2 * Real.pi * Complex.I) := hq
  have h3 : (ξ : ℂ) = (-q) * (m : ℤ) := by
    have hpiC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_pos.ne']
    have hmul : (-(2 * Real.pi * Complex.I * ξ)) = (q * (2 * Real.pi * Complex.I)) * m := by
      rw [← h2]
      field_simp
    have hcancel : (-ξ : ℂ) = q * m := by
      apply mul_left_cancel₀ hpiC
      linear_combination hmul
    have : (ξ : ℂ) = (-q) * m := by linear_combination -hcancel
    push_cast
    linear_combination this
  use -q
  have h4 : ξ = (-q) * (m : ℤ) := by exact_mod_cast h3
  rw [h4, mul_comm]

/-- The sum of the resonance character over all permutations vanishes. -/
theorem sum_zeta_prod_eq_zero {n r : ℕ} (p : Fin r → Fin n) (ξ : Fin r → ℤ)
    (hp : Function.Injective p) (i₀ : Fin r)
    (hnd : ¬ ((n - (p i₀).1 : ℕ) : ℤ) ∣ ξ i₀) :
    ∑ σ : Equiv.Perm (Fin n),
      ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 = 0 := by
  classical
  set m₀ := n - (p i₀).1 with hm₀def
  have hm₀ne : m₀ ≠ 0 := by
    have hlt := (p i₀).2; omega
  have hωne : zeta (ξ i₀) m₀ ≠ 1 := zeta_ne_one_of_not_dvd (ξ i₀) hm₀ne hnd
  have hωm : (zeta (ξ i₀) m₀) ^ m₀ = 1 := zeta_pow_eq_one (ξ i₀) hm₀ne
  have hsum0 : ∑ a ∈ Finset.range m₀, (zeta (ξ i₀) m₀) ^ a = 0 := by
    have h := geom_sum_mul (zeta (ξ i₀) m₀) m₀
    rw [hωm, sub_self] at h
    have hne : zeta (ξ i₀) m₀ - 1 ≠ 0 := sub_ne_zero.mpr hωne
    exact (mul_eq_zero.mp h).elim id (fun h0 => absurd h0 hne)
  have hsumF : (∑ a : Fin m₀, (zeta (ξ i₀) m₀) ^ a.1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => (zeta (ξ i₀) m₀) ^ a) m₀]
    exact hsum0
  -- Reindex by Lehmer codes via `lehmerEquiv`.
  have hreindex : (∑ σ : Equiv.Perm (Fin n),
        ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1) =
      ∑ cd : LehmerHomomesy.LehmerCode n,
        ∏ i, zeta (ξ i) (n - (p i).1) ^ (cd (p i)).1 := by
    have h := (LehmerHomomesy.lehmerEquiv n).sum_comp
      (fun cd => ∏ i, zeta (ξ i) (n - (p i).1) ^ (cd (p i)).1)
    simp only [LehmerHomomesy.lehmerEquiv_apply] at h
    exact h
  rw [hreindex]
  have hsplit : (∑ cd : LehmerHomomesy.LehmerCode n,
        ∏ i, zeta (ξ i) (n - (p i).1) ^ (cd (p i)).1) = 0 := by
    classical
    have hprod : (∏ j : Fin n, ∑ a : Fin (n - j.1),
          (∏ i ∈ Finset.univ.filter (fun i => p i = j),
            zeta (ξ i) (n - j.1) ^ a.1)) =
        ∑ cd : LehmerHomomesy.LehmerCode n,
          ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (fun i => p i = j),
            zeta (ξ i) (n - j.1) ^ (cd j).1 := Fintype.prod_sum _
    have hinner_eq : ∀ cd : LehmerHomomesy.LehmerCode n,
        (∏ j : Fin n, ∏ i ∈ Finset.univ.filter (fun i => p i = j),
          zeta (ξ i) (n - j.1) ^ (cd j).1) =
        ∏ i, zeta (ξ i) (n - (p i).1) ^ (cd (p i)).1 := by
      intro cd
      have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := p) (fun i _ => Finset.mem_univ (p i))
        (fun i => zeta (ξ i) (n - (p i).1) ^ (cd (p i)).1)
      rw [← hfib]
      apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [← hi.2]
    have hsum_eq : (∑ cd : LehmerHomomesy.LehmerCode n,
          ∏ i, zeta (ξ i) (n - (p i).1) ^ (cd (p i)).1) =
        ∏ j : Fin n, ∑ a : Fin (n - j.1),
          (∏ i ∈ Finset.univ.filter (fun i => p i = j),
            zeta (ξ i) (n - j.1) ^ a.1) := by
      rw [hprod]
      apply Finset.sum_congr rfl
      intro cd _
      exact (hinner_eq cd).symm
    rw [hsum_eq]
    set j₀ := p i₀ with hj₀def
    have hfactor_j₀ : (∑ a : Fin (n - j₀.1),
          ∏ i ∈ Finset.univ.filter (fun i => p i = j₀),
            zeta (ξ i) (n - j₀.1) ^ a.1) = 0 := by
      have hfilter : Finset.univ.filter (fun i => p i = j₀) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi
          exact hp (hi.trans hj₀def.symm ▸ rfl)
        · intro hi
          rw [hi, hj₀def]
      rw [hfilter]
      simp only [Finset.prod_singleton]
      have hjm : n - j₀.1 = m₀ := rfl
      rw [hjm]
      exact hsumF
    have hzero_factor : ∃ j : Fin n, (∑ a : Fin (n - j.1),
          ∏ i ∈ Finset.univ.filter (fun i => p i = j),
            zeta (ξ i) (n - j.1) ^ a.1) = 0 := ⟨j₀, hfactor_j₀⟩
    obtain ⟨j, hj⟩ := hzero_factor
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  exact hsplit

theorem resonance_sum_eq_zero {k n r : ℕ} (c : Equiv.Perm (Fin k) → ℚ)
    (hc : c ∈ LehmerHomomesy.homSpace k n)
    (p : Fin r → Fin n) (ξ : Fin r → ℤ) (hp : Function.Injective p)
    (hres : ∑ i, (ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) = 0) (i₀ : Fin r)
    (hnd : ¬ ((n - (p i₀).1 : ℕ) : ℤ) ∣ ξ i₀) :
    ∑ σ : Equiv.Perm (Fin n), (LehmerHomomesy.patComb c σ : ℂ) *
      ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 = 0 := by
  classical
  set P := LehmerHomomesy.orbitPeriod n with hPdef
  have hPne : (P : ℂ) ≠ 0 := by
    exact_mod_cast (LehmerHomomesy.orbitPeriod_pos n).ne'
  -- The orbit average of `patComb c` as a complex number.
  set κq : ℚ := (∑ x ∈ LehmerHomomesy.orbitFinset (1 : Equiv.Perm (Fin n)), LehmerHomomesy.patComb c x) / (P : ℚ) with hκqdef
  set κ : ℂ := (κq : ℂ) with hκdef
  have hκ : ∀ σ : Equiv.Perm (Fin n),
      (∑ x ∈ LehmerHomomesy.orbitFinset σ, (LehmerHomomesy.patComb c x : ℂ)) = κ * P := by
    intro σ
    have hQ := patComb_orbit_avg_const c hc σ 1
    have hPneQ : (P : ℚ) ≠ 0 := by
      exact_mod_cast (LehmerHomomesy.orbitPeriod_pos n).ne'
    have hsumQ : (∑ x ∈ LehmerHomomesy.orbitFinset σ, LehmerHomomesy.patComb c x) =
        κq * P := by
      have h1 : (∑ x ∈ LehmerHomomesy.orbitFinset σ, LehmerHomomesy.patComb c x) / (P : ℚ) =
          (∑ x ∈ LehmerHomomesy.orbitFinset 1, LehmerHomomesy.patComb c x) / (P : ℚ) := hQ
      have hκqeq : κq = (∑ x ∈ LehmerHomomesy.orbitFinset 1, LehmerHomomesy.patComb c x) / (P : ℚ) := rfl
      rw [← hκqeq] at h1
      field_simp at h1 ⊢
      linear_combination h1
    have hcast : ((∑ x ∈ LehmerHomomesy.orbitFinset σ, LehmerHomomesy.patComb c x : ℚ) : ℂ) =
        κ * P := by
      rw [hsumQ]
      push_cast
      ring
    have hsumC : (∑ x ∈ LehmerHomomesy.orbitFinset σ, (LehmerHomomesy.patComb c x : ℂ)) =
        ((∑ x ∈ LehmerHomomesy.orbitFinset σ, LehmerHomomesy.patComb c x : ℚ) : ℂ) := by
      push_cast
      rfl
    rw [hsumC]
    exact hcast
  -- Double counting over the orbit period.
  set S : ℂ := ∑ σ : Equiv.Perm (Fin n), (LehmerHomomesy.patComb c σ : ℂ) *
    ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 with hSdef
  have hdouble : (P : ℂ) * S = 0 := by
    calc (P : ℂ) * S
        = ∑ _j ∈ Finset.range P, ∑ σ : Equiv.Perm (Fin n),
            (LehmerHomomesy.patComb c σ : ℂ) *
              ∏ i, zeta (ξ i) (n - (p i).1) ^
                (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := by
          rw [hSdef, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range P, ∑ σ : Equiv.Perm (Fin n),
            (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ) *
              ∏ i, zeta (ξ i) (n - (p i).1) ^
                (LehmerHomomesy.lehmerCodeOf ((LehmerHomomesy.lehmerRot ^ j) σ) (p i)).1 := by
          apply Finset.sum_congr rfl
          intro j _
          have hcomp := Equiv.sum_comp (LehmerHomomesy.lehmerRot ^ j)
            (fun σ => (LehmerHomomesy.patComb c σ : ℂ) *
              ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1)
          rw [← hcomp]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Finset.range P,
            (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ) *
              ∏ i, zeta (ξ i) (n - (p i).1) ^
                (LehmerHomomesy.lehmerCodeOf ((LehmerHomomesy.lehmerRot ^ j) σ) (p i)).1 :=
          Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), κ * P *
            ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := by
          apply Finset.sum_congr rfl
          intro σ _
          have hterm : ∀ j : ℕ,
              (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ) *
                ∏ i, zeta (ξ i) (n - (p i).1) ^
                  (LehmerHomomesy.lehmerCodeOf ((LehmerHomomesy.lehmerRot ^ j) σ) (p i)).1 =
              (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ) *
                ∏ i, zeta (ξ i) (n - (p i).1) ^
                  (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := by
            intro j
            rw [zeta_prod_lehmerRot p ξ hres j σ]
          rw [Finset.sum_congr rfl (fun j _ => hterm j)]
          have horbit : (∑ j ∈ Finset.range P,
                (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ)) = κ * P := by
            have h1 := hκ σ
            have h2 : (∑ j ∈ Finset.range P,
                  (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ)) =
                ∑ x ∈ LehmerHomomesy.orbitFinset σ, (LehmerHomomesy.patComb c x : ℂ) := by
              have h3 : (∑ x ∈ LehmerHomomesy.orbitFinset σ, (LehmerHomomesy.patComb c x : ℂ)) =
                  ∑ j ∈ Finset.range P,
                    (LehmerHomomesy.patComb c ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ) := by
                unfold LehmerHomomesy.orbitFinset
                rw [Finset.sum_image]
                intro x hx y hy hxy
                simp only [Finset.coe_range, Set.mem_Iio] at hx hy
                dsimp only at hxy
                by_cases hxyne : x = y
                · exact hxyne
                rcases lt_or_gt_of_ne hxyne with hlt | hgt
                · have hfix : (LehmerHomomesy.lehmerRot ^ (y - x)) σ = σ := by
                    have h1 : (LehmerHomomesy.lehmerRot ^ y) σ =
                        (LehmerHomomesy.lehmerRot ^ x) ((LehmerHomomesy.lehmerRot ^ (y - x)) σ) := by
                      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
                    rw [h1] at hxy
                    exact (LehmerHomomesy.lehmerRot ^ x).injective hxy.symm
                  have hdvd : LehmerHomomesy.orbitPeriod n ∣ (y - x) := by
                    unfold LehmerHomomesy.orbitPeriod
                    rw [Finset.lcm_dvd_iff]
                    intro v hv
                    simp only [Finset.mem_Icc] at hv
                    have hi : n - (⟨n - v, by omega⟩ : Fin n).1 = v := by simp; omega
                    rw [← hi]
                    exact LehmerHomomesy.dvd_of_lehmerRot_pow_eq σ (by omega) hfix ⟨n - v, by omega⟩
                  have hle : LehmerHomomesy.orbitPeriod n ≤ y - x :=
                    Nat.le_of_dvd (by omega) hdvd
                  have hPeq : P = LehmerHomomesy.orbitPeriod n := rfl
                  omega
                · have hfix : (LehmerHomomesy.lehmerRot ^ (x - y)) σ = σ := by
                    have h1 : (LehmerHomomesy.lehmerRot ^ x) σ =
                        (LehmerHomomesy.lehmerRot ^ y) ((LehmerHomomesy.lehmerRot ^ (x - y)) σ) := by
                      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
                    rw [h1] at hxy
                    exact (LehmerHomomesy.lehmerRot ^ y).injective hxy
                  have hdvd : LehmerHomomesy.orbitPeriod n ∣ (x - y) := by
                    unfold LehmerHomomesy.orbitPeriod
                    rw [Finset.lcm_dvd_iff]
                    intro v hv
                    simp only [Finset.mem_Icc] at hv
                    have hi : n - (⟨n - v, by omega⟩ : Fin n).1 = v := by simp; omega
                    rw [← hi]
                    exact LehmerHomomesy.dvd_of_lehmerRot_pow_eq σ (by omega) hfix ⟨n - v, by omega⟩
                  have hle : LehmerHomomesy.orbitPeriod n ≤ x - y :=
                    Nat.le_of_dvd (by omega) hdvd
                  have hPeq : P = LehmerHomomesy.orbitPeriod n := rfl
                  omega
              rw [← h3]
            rw [h2]
            exact h1
          rw [← Finset.sum_mul, horbit]
      _ = κ * P * ∑ σ : Equiv.Perm (Fin n),
            ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [sum_zeta_prod_eq_zero p ξ hp i₀ hnd, mul_zero]
  exact (mul_eq_zero.mp hdouble).elim (fun h => absurd h hPne) id

theorem eventually_finrank_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℕ → Submodule ℚ (ι → ℚ))
    (lam : ℕ → E → (ι → ℂ) →ₗ[ℂ] ℂ) (lim : E → (ι → ℂ) →ₗ[ℂ] ℂ)
    (hlim : ∀ e v, Tendsto (fun n => lam n e v) atTop (𝓝 (lim e v)))
    (hvan : ∀ e, ∀ᶠ n in atTop, ∀ c ∈ H n, lam n e (fun i => (c i : ℂ)) = 0) :
    ∀ᶠ n in atTop, Module.finrank ℚ (H n) ≤
      Module.finrank ℂ (⨅ e, LinearMap.ker (lim e) : Submodule ℂ (ι → ℂ)) := by
  classical
  set K : Submodule ℂ (ι → ℂ) := ⨅ e, LinearMap.ker (lim e) with hKdef
  set d : ℕ := Module.finrank ℂ K with hddef
  set N : ℕ := Fintype.card ι with hNdef
  set R : ℕ := N - d with hRdef
  have hfinrankV : Module.finrank ℂ (ι → ℂ) = N := by
    simp [hNdef, Module.finrank_pi_fintype]
  have hfinrank_ann : Module.finrank ℂ K.dualAnnihilator = R := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq K
    have hdEq : Module.finrank ℂ K = d := rfl
    rw [hdEq, hfinrankV] at h
    have hdle : d ≤ N := by
      have hle : Module.finrank ℂ K ≤ Module.finrank ℂ (ι → ℂ) :=
        Submodule.finrank_le K
      rw [hdEq, hfinrankV] at hle
      exact hle
    have hReq : R = N - d := rfl
    omega
  -- The span of the limit functionals has finrank `R`.
  set S : Submodule ℂ (Module.Dual ℂ (ι → ℂ)) :=
    Submodule.span ℂ (Set.range lim) with hSdef
  have hfinrankS : Module.finrank ℂ S = R := by
    have h1 : S = K.dualAnnihilator := by
      apply le_antisymm
      · rw [hSdef, Submodule.span_le]
        rintro ψ ⟨e, rfl⟩
        show lim e ∈ K.dualAnnihilator
        rw [Submodule.mem_dualAnnihilator]
        intro w hw
        rw [hKdef] at hw
        have hwe := (Submodule.mem_iInf _).mp hw e
        exact LinearMap.mem_ker.mp hwe
      · intro ψ hψ
        have hker : K ≤ LinearMap.ker ψ := by
          intro w hw
          rw [LinearMap.mem_ker]
          exact (Submodule.mem_dualAnnihilator _).mp hψ w hw
        have hKeq : K = ⨅ e, LinearMap.ker (lim e) := rfl
        have hle : (⨅ e, LinearMap.ker (lim e)) ≤ LinearMap.ker ψ := hker
        have hmem := FiniteDimensional.mem_span_of_iInf_ker_le_ker hle
        exact hmem
    rw [h1]
    exact hfinrank_ann
  -- Choose a basis of `S` consisting of limit functionals.
  obtain ⟨e₀, he₀mem, he₀span, he₀inj⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range lim)
  have hR_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range lim)) = R := hfinrankS
  have he₀inj' : LinearIndependent ℂ
      (fun j : Fin R => e₀ (Fin.cast hfinrankS.symm j)) := by
    exact he₀inj.comp _ (Fin.cast_injective hfinrankS.symm)
  -- Recover parameters `e_j` with `lim (e_j) = e₀_j`.
  have hex : ∀ j : Fin R, ∃ e : E, lim e = e₀ (Fin.cast hfinrankS.symm j) := by
    intro j
    have hmem := he₀mem (Fin.cast hfinrankS.symm j)
    obtain ⟨e, he⟩ := hmem
    exact ⟨e, he⟩
  choose e₁ he₁ using hex
  have hlim_inj : LinearIndependent ℂ (fun j => lim (e₁ j)) := by
    have h : (fun j => lim (e₁ j)) = (fun j => e₀ (Fin.cast hfinrankS.symm j)) := by
      funext j
      exact he₁ j
    rw [h]
    exact he₀inj'
  -- Coefficient vectors; `coeffLin` is a linear equivalence.
  let coeffLin : ((ι → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun ψ i => ψ (Pi.single i 1)
      map_add' := fun ψ φ => by funext i; simp [map_add]
      map_smul' := fun c ψ => by funext i; simp [map_smul] }
  have hcoeff_bijective : Function.Bijective coeffLin := by
    constructor
    · intro ψ φ h
      apply LinearMap.ext
      intro w
      have hw : w = ∑ i, w i • Pi.single i (1 : ℂ) := by
        funext j
        simp [Pi.single_apply, Finset.sum_apply]
      have h2 : ∀ i, ψ (Pi.single i (1 : ℂ)) = φ (Pi.single i (1 : ℂ)) := by
        intro i
        have hci := congrFun h i
        exact hci
      calc ψ w = ψ (∑ i, w i • Pi.single i (1 : ℂ)) := by conv_lhs => rw [hw]
        _ = ∑ i, w i • ψ (Pi.single i (1 : ℂ)) := by simp [map_sum, map_smul]
        _ = ∑ i, w i • φ (Pi.single i (1 : ℂ)) := by simp [h2]
        _ = φ (∑ i, w i • Pi.single i (1 : ℂ)) := by simp [map_sum, map_smul]
        _ = φ w := by conv_rhs => rw [hw]
    · intro w
      use ∑ i, w i • (LinearMap.proj i)
      funext j
      simp [coeffLin, Pi.single_apply]
  have hcoeff_inj : LinearIndependent ℂ
      (fun j => coeffLin (lim (e₁ j))) := by
    exact hlim_inj.map' coeffLin (LinearMap.ker_eq_bot.mpr hcoeff_bijective.injective)
  -- Convergence of coefficient vectors.
  have hcoeff_tendsto : Tendsto (fun n => fun j => coeffLin (lam n (e₁ j))) atTop
      (𝓝 (fun j => coeffLin (lim (e₁ j)))) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_pi_nhds]
    intro i
    exact hlim (e₁ j) (Pi.single i 1)
  have hevent : ∀ᶠ n in atTop,
      LinearIndependent ℂ (fun j => coeffLin (lam n (e₁ j))) := by
    have hopen := hcoeff_inj.eventually
    exact hcoeff_tendsto.eventually hopen
  -- Intersect with vanishing.
  have hvanR : ∀ᶠ n in atTop, ∀ j : Fin R, ∀ c ∈ H n,
      lam n (e₁ j) (fun i => (c i : ℂ)) = 0 := by
    have h : ∀ j : Fin R, ∀ᶠ n in atTop, ∀ c ∈ H n,
        lam n (e₁ j) (fun i => (c i : ℂ)) = 0 := fun j => hvan (e₁ j)
    exact Filter.eventually_all.mpr h
  filter_upwards [hevent, hvanR] with n hn_inj hn_van
  -- From independence of coefficient vectors to independence of functionals.
  have hlam_inj : LinearIndependent ℂ (fun j => lam n (e₁ j)) := by
    rw [Fintype.linearIndependent_iff] at hn_inj ⊢
    intro g hg j
    apply hn_inj g
    have h2 : (∑ j, g j • coeffLin (lam n (e₁ j))) = coeffLin (∑ j, g j • lam n (e₁ j)) := by
      simp [map_sum, map_smul]
    rw [hg] at h2
    simp at h2
    exact h2
  -- Take a ℚ-basis of `H n`, viewed in `ι → ℂ`; it has finrank many vectors.
  set b := Module.finBasis ℚ (H n) with hbdef
  have hcard : Fintype.card (Fin (Module.finrank ℚ (H n))) = Module.finrank ℚ (H n) := by
    simp
  have hb_inj_ℚ : LinearIndependent ℚ (fun j => (b j : ι → ℚ)) := by
    have h := b.linearIndependent
    have h2 := h.map' (H n).subtype (by simp)
    exact h2
  have hb_inj_ℂ : LinearIndependent ℂ (fun j => (fun i => ((b j : ι → ℚ) i : ℂ))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j₀
    have hfinj : Function.Injective (fun j => (b j : ι → ℚ)) := by
      have h := b.linearIndependent
      exact fun j₁ j₂ h12 => by
        have h3 : (b j₁ : ι → ℚ) = (b j₂ : ι → ℚ) := h12
        have h4 : b j₁ = b j₂ := Subtype.ext h3
        exact b.injective h4
    have hset_inj : LinearIndepOn ℚ id (Set.range (fun j => (b j : ι → ℚ))) := by
      rw [linearIndepOn_id_range_iff hfinj]
      exact hb_inj_ℚ
    set B := Module.Basis.extend hset_inj with hBdef
    -- Index of `b j₀` in the extended basis.
    set x₀ : hset_inj.extend (Set.subset_univ _) := ⟨(b j₀ : ι → ℚ), by
      exact hset_inj.subset_extend (Set.subset_univ _) ⟨j₀, rfl⟩⟩ with hx₀def
    have hBx₀ : B x₀ = (b j₀ : ι → ℚ) := Module.Basis.extend_apply_self _ _
    -- The ℚ-coordinate functional for `x₀`, extended ℂ-linearly via matrix entries.
    set φ : (ι → ℚ) →ₗ[ℚ] ℚ := B.coord x₀ with hφdef
    have hφ_apply : ∀ j, φ (b j : ι → ℚ) = if j = j₀ then 1 else 0 := by
      intro j
      set xj : hset_inj.extend (Set.subset_univ _) :=
        ⟨(b j : ι → ℚ), hset_inj.subset_extend (Set.subset_univ _) ⟨j, rfl⟩⟩
      have hxj : B xj = (b j : ι → ℚ) := Module.Basis.extend_apply_self hset_inj xj
      have hcoord : φ (b j : ι → ℚ) = (B.repr (b j : ι → ℚ)) x₀ := rfl
      rw [hcoord, ← hxj, B.repr_self]
      by_cases hjj : j = j₀
      · rw [if_pos hjj]
        have hidx : xj = x₀ := Subtype.ext (by simp [xj, hx₀def, hjj])
        rw [hidx, Finsupp.single_eq_same]
      · rw [if_neg hjj]
        have hidx : xj ≠ x₀ := by
          intro hbad
          have hval : (b j : ι → ℚ) = (b j₀ : ι → ℚ) := congrArg (fun x => x.val) hbad
          exact hjj (hfinj hval)
        rw [Finsupp.single_eq_of_ne hidx.symm]
    let φℂ : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ i, (φ (Pi.single i 1) : ℂ) • LinearMap.proj i
    have hφℂ_cast : ∀ v : ι → ℚ, φℂ (fun i => (v i : ℂ)) = (φ v : ℂ) := by
      intro v
      have hv : v = ∑ i, v i • Pi.single i (1 : ℚ) := by
        funext i; simp [Pi.single_apply, Finset.sum_apply]
      have hfv : φ v = ∑ i, v i * φ (Pi.single i 1) := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hfv]
      simp [φℂ, LinearMap.sum_apply, mul_comm]
    have h0 := congrArg φℂ hg
    rw [map_zero, map_sum] at h0
    simpa only [map_smul, smul_eq_mul, hφℂ_cast, hφ_apply, apply_ite ((↑) : ℚ → ℂ),
      Rat.cast_one, Rat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h0
  -- Map `ι → ℂ` to `Fin R → ℂ` via `lam n (e₁ j)`; independence implies surjectivity.
  let Ψ : (ι → ℂ) →ₗ[ℂ] (Fin R → ℂ) := LinearMap.pi fun j => lam n (e₁ j)
  have hsurj : LinearMap.range Ψ = ⊤ := by
    by_contra hne
    have hex : ∃ y, y ∉ LinearMap.range Ψ := by
      by_contra h
      apply hne
      exact eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩
    obtain ⟨ψ, hψne, hψ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hex.choose_spec inferInstance
    have hsum0 : ∑ j : Fin R, ψ (Pi.single j 1) • lam n (e₁ j) = 0 := by
      apply LinearMap.ext; intro v
      have hv : Ψ v = ∑ j : Fin R, (lam n (e₁ j) v) • Pi.single j (1 : ℂ) := by
        funext j; simp [Ψ, Pi.single_apply, Finset.sum_apply]
      have hmem : ψ (Ψ v) = 0 := by
        have : ψ (Ψ v) ∈ Submodule.map ψ (LinearMap.range Ψ) := ⟨Ψ v, ⟨v, rfl⟩, rfl⟩
        rw [hψ0] at this; exact (Submodule.mem_bot ℂ).mp this
      rw [hv, map_sum] at hmem
      simpa [LinearMap.sum_apply, map_smul, smul_eq_mul, mul_comm] using hmem
    have hc0 : ∀ j : Fin R, ψ (Pi.single j 1) = 0 :=
      Fintype.linearIndependent_iff.mp hlam_inj _ hsum0
    apply hψne
    have hw : hex.choose = ∑ j : Fin R, hex.choose j • Pi.single j (1 : ℂ) := by
      funext j; simp [Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [hw]
    simp [map_sum, map_smul, hc0]
  have hker_dim : Module.finrank ℂ (LinearMap.ker Ψ) = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hsurj, finrank_top, hfinrankV] at hrn
    have hfinR : Module.finrank ℂ (Fin R → ℂ) = R := by simp
    rw [hfinR] at hrn
    have hdle : d ≤ N := by
      have hle : Module.finrank ℂ K ≤ Module.finrank ℂ (ι → ℂ) := Submodule.finrank_le K
      rwa [hfinrankV] at hle
    omega
  -- Embed the cast of the ℚ-basis of `H n` into `ker Ψ`.
  let vb : Fin (Module.finrank ℚ (H n)) → LinearMap.ker Ψ := fun j =>
    ⟨fun i => ((b j : ι → ℚ) i : ℂ), by
      rw [LinearMap.mem_ker]; funext r
      exact hn_van r (b j) (b j).2⟩
  have hvb_inj : LinearIndependent ℂ vb :=
    LinearIndependent.of_comp (LinearMap.ker Ψ).subtype hb_inj_ℂ
  have hle := hvb_inj.fintype_card_le_finrank
  rwa [hcard, hker_dim] at hle

end LehmerLim
