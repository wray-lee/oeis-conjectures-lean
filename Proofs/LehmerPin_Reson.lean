import Proofs.LehmerPin_First
import Proofs.LehmerAdj_Low
import Proofs.LehmerFin_Reson
import Proofs.LehmerCob_Defs
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Resonances with two adjacent places

The Fourier coefficients of a function with the same average on every orbit vanish at the characters
that are invariant under the rotation. For the two adjacent places with `q` and `q - 1` ranks we use
characters that balance `q` and `q - 1` separately. If the denominators in the two groups are
coprime, such places exist for every large `n` (`Bal.exists_places`).
-/

open Finset Filter Topology

namespace LehmerLim

open private orbit_injOn_range from Proofs.LehmerHomomesy_Orbit

theorem homFun_sum_eq_zero {n r : ℕ} {F : Equiv.Perm (Fin n) → ℚ} (hF : F ∈ LehmerAdj.homFun n)
    (p : Fin r → Fin n) (ξ : Fin r → ℤ) (hp : Function.Injective p)
    (hres : ∑ i, (ξ i : ℚ) / ((n - (p i).1 : ℕ) : ℚ) = 0) (i₀ : Fin r)
    (hnd : ¬ ((n - (p i₀).1 : ℕ) : ℤ) ∣ ξ i₀) :
    ∑ σ : Equiv.Perm (Fin n), (F σ : ℂ) *
      ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 = 0 := by
  set P := LehmerHomomesy.orbitPeriod n
  set χ : Equiv.Perm (Fin n) → ℂ := fun σ =>
    ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 with hχ
  have hP : (P : ℚ) ≠ 0 := by exact_mod_cast (LehmerHomomesy.orbitPeriod_pos n).ne'
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast (LehmerHomomesy.orbitPeriod_pos n).ne'
  have h1 : ∀ σ, ∑ j ∈ range P, F ((LehmerHomomesy.lehmerRot ^ j) σ) =
      ∑ x ∈ LehmerHomomesy.orbitFinset 1, F x := by
    intro σ
    have h := hF σ 1
    rw [LehmerHomomesy.orbitFinset_card, LehmerHomomesy.orbitFinset_card,
      div_left_inj' hP] at h
    rw [← h]
    exact (sum_image fun a ha b hb hab =>
      orbit_injOn_range σ ha hb hab).symm
  have h2 : ∀ j σ, χ ((LehmerHomomesy.lehmerRot ^ j) σ) = χ σ := fun j σ =>
    zeta_prod_lehmerRot p ξ hres j σ
  have h3 : (P : ℂ) * ∑ σ, (F σ : ℂ) * χ σ =
      ((∑ x ∈ LehmerHomomesy.orbitFinset 1, F x : ℚ) : ℂ) * ∑ σ, χ σ := by
    calc (P : ℂ) * ∑ σ, (F σ : ℂ) * χ σ
        = ∑ _j ∈ range P, ∑ σ, (F σ : ℂ) * χ σ := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ = ∑ j ∈ range P, ∑ σ, (F ((LehmerHomomesy.lehmerRot ^ j) σ) : ℂ) * χ σ := by
          refine sum_congr rfl fun j _ => ?_
          rw [← Equiv.sum_comp (LehmerHomomesy.lehmerRot ^ j)]
          exact sum_congr rfl fun σ _ => by rw [h2]
      _ = _ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun σ _ => ?_
          rw [← sum_mul, ← h1 σ]
          push_cast
          rfl
  rw [sum_zeta_prod_eq_zero p ξ hp i₀ hnd, mul_zero] at h3
  exact (mul_eq_zero.mp h3).resolve_left hPC

/-- The Fourier coefficient of a combination of the patterns whose last two letters are adjacent. -/
noncomputable def FhatV {k : ℕ} (n : ℕ) {r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (m : Fin r → ℕ)
    (ξ : Fin r → ℤ) : ℂ :=
  ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    (∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) σ : ℂ)) * charP m ξ σ

theorem FhatV_eq_zero {k n r : ℕ} {c : Equiv.Perm (Fin k) → ℚ}
    (hc : c ∈ LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n) {m : Fin r → ℕ} {ξ : Fin r → ℤ}
    (hm : StrictAnti m) (hpos : ∀ i, 1 ≤ m i) (hle : ∀ i, m i ≤ n)
    (hres : ∑ i, (ξ i : ℚ) / (m i : ℚ) = 0) (i₀ : Fin r) (h0 : ξ i₀ ≠ 0)
    (hbig : (ξ i₀).natAbs < m i₀) : FhatV n (fun pat => (c pat : ℂ)) m ξ = 0 := by
  let p : Fin r → Fin n := fun i => ⟨n - m i, by have := hpos i; have := hle i; omega⟩
  have hpm : ∀ i, n - (p i).1 = m i := fun i => by have := hle i; simp only [p]; omega
  have hp : Function.Injective p := fun i j h => by
    refine hm.injective ?_
    rw [← hpm i, ← hpm j, h]
  have h := homFun_sum_eq_zero (F := LehmerAdj.vinc (LehmerAdj.lastAdj k) n c) hc p ξ hp
    (by simpa only [hpm] using hres) i₀ (by
      rw [hpm]
      intro hd
      have h1 := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_natCast] at h1
      have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
      omega)
  rw [FhatV]
  refine mul_eq_zero_of_right _ (Eq.trans (sum_congr rfl fun σ _ => ?_) h)
  congr 1
  · change _ = ((∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) σ : ℚ) : ℚ) : ℂ)
    push_cast
    rfl
  · rw [charP]
    refine prod_congr rfl fun i _ => ?_
    have h1 : zeta (ξ i) (n - (p i).1) = zeta (ξ i) (m i) := by rw [hpm]
    rw [h1, digit, dif_pos (p i).2]

/-! ## Places in exact resonance -/

/-- Ratios `ρ i > 1` of the places to the place of `x` (for `s i = false`) or `x'` (for
`s i = true`), with coprime denominators in the two groups, and frequencies that balance `f` at `x`
and `g` at `x'`. -/
structure Bal {r : ℕ} (ρ : Fin r → ℚ) (s : Fin r → Bool) (ξ : Fin r → ℤ) (f g : ℤ) : Prop where
  anti : StrictAnti ρ
  one_lt : ∀ i, 1 < ρ i
  ne : ∀ i, ξ i ≠ 0
  cop : ∃ B B' : ℕ, 0 < B ∧ 0 < B' ∧ B.Coprime B' ∧ ∀ i, ∃ t : ℕ,
    ρ i * ((if s i then B' else B : ℕ) : ℚ) = t
  sum_f : ∑ i, (if s i then 0 else (ξ i : ℚ) / ρ i) + f = 0
  sum_g : ∑ i, (if s i then (ξ i : ℚ) / ρ i else 0) + g = 0

/-- A sequence of naturals in a residue class with prescribed density. -/
lemma exists_mod_seq {A a : ℕ} (hA : 0 < A) {y : ℝ} (hy : 0 < y) :
    ∃ q : ℕ → ℕ, (∀ n, q n % A = a % A) ∧ Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 y) := by
  refine ⟨fun n => a + A * ⌊y / A * n⌋₊, fun n => Nat.add_mul_mod_self_left _ _ _, ?_⟩
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have h1 : Tendsto (fun n : ℕ => (⌊y / A * n⌋₊ : ℝ) / n) atTop (𝓝 (y / A)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (a : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 := h2.add (h1.const_mul (A : ℝ))
  rw [zero_add, mul_div_cancel₀ _ hA'] at h3
  refine h3.congr fun n => ?_
  push_cast
  ring

/-- For balanced frequencies there are places in exact resonance for every large `n`. -/
theorem Bal.exists_places {r : ℕ} {ρ : Fin r → ℚ} {s : Fin r → Bool} {ξ : Fin r → ℤ} {f g : ℤ}
    (H : Bal ρ s ξ f g) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) (h1 : ∀ i, (ρ i : ℝ) * y < 1) :
    ∃ (q : ℕ → ℕ) (m : ℕ → Fin r → ℕ), Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 y) ∧
      PosH (fun i => (ρ i : ℝ) * y) ξ m ∧ (∀ᶠ n in atTop, ∀ i, q n < m n i) ∧
      (∀ᶠ n in atTop, q n ≤ n) ∧
      ∀ᶠ n in atTop, ∑ i, (ξ i : ℚ) / (m n i : ℚ) + f / (q n : ℚ) + g / ((q n - 1 : ℕ) : ℚ) = 0 := by
  obtain ⟨B, B', hB, hB', hcop, hint⟩ := H.cop
  choose t ht using hint
  let a := Nat.chineseRemainder hcop 0 1
  obtain ⟨q, hqm, hq⟩ := exists_mod_seq (A := B * B') (a := a.1) (Nat.mul_pos hB hB') hy
  have hqB : ∀ n, B ∣ q n := fun n => by
    have h2 : q n ≡ a.1 [MOD B] := Nat.ModEq.of_mul_right B' (hqm n)
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans a.2.1)
  have htop : Tendsto q atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hq.pos_mul_atTop hy tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hqB' : ∀ n, 1 ≤ q n → B' ∣ q n - 1 := fun n h => by
    have h2 : q n ≡ a.1 [MOD B'] := Nat.ModEq.of_mul_left B (hqm n)
    exact (Nat.modEq_iff_dvd' h).mp (h2.trans a.2.2).symm
  let d : ℕ → Fin r → ℕ := fun n i => if s i then (q n - 1) / B' else q n / B
  let m : ℕ → Fin r → ℕ := fun n i => t i * d n i
  have hm : ∀ n, 1 ≤ q n → ∀ i, (m n i : ℚ) = ρ i * ((if s i then q n - 1 else q n : ℕ) : ℚ) := by
    intro n hn i
    have h3 := ht i
    simp only [m, d]
    rw [Nat.cast_mul, ← h3]
    split_ifs with hs
    · obtain ⟨e, he⟩ := hqB' n hn
      rw [he, Nat.mul_div_cancel_left _ hB']
      push_cast; ring
    · obtain ⟨e, he⟩ := hqB n
      rw [he, Nat.mul_div_cancel_left _ hB]
      push_cast; ring
  have hq1 := tendsto_pred_ratio hy hq
  have hge := htop.eventually_ge_atTop 1
  have hlim : ∀ i, Tendsto (fun n => (m n i : ℝ) / n) atTop (𝓝 ((ρ i : ℝ) * y)) := by
    intro i
    have h4 : Tendsto (fun n => ((if s i then q n - 1 else q n : ℕ) : ℝ) / n) atTop (𝓝 y) := by
      cases s i
      · simpa using hq
      · simpa using hq1
    refine (h4.const_mul (ρ i : ℝ)).congr' ?_
    filter_upwards [hge] with n hn
    have h5 : (m n i : ℝ) = (ρ i : ℝ) * ((if s i then q n - 1 else q n : ℕ) : ℝ) := by
      have h := congrArg ((↑) : ℚ → ℝ) (hm n hn i)
      rwa [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at h
    rw [h5, mul_div_assoc]
  have hcmp : ∀ {u v : ℕ → ℕ} {α β : ℝ}, Tendsto (fun n => (u n : ℝ) / n) atTop (𝓝 α) →
      Tendsto (fun n => (v n : ℝ) / n) atTop (𝓝 β) → α < β → ∀ᶠ n in atTop, u n < v n := by
    intro u v α β hu hv hab
    filter_upwards [hu.eventually_lt hv hab, eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hn
  have hid : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_self (by exact_mod_cast (by omega : n ≠ 0))).symm)
  have hρ : ∀ i, (1 : ℝ) < ρ i := fun i => by exact_mod_cast H.one_lt i
  refine ⟨q, m, hq, ⟨fun i => mul_pos (zero_lt_one.trans (hρ i)) hy, H.ne, ?_, hlim, ?_⟩, ?_, ?_, ?_⟩
  · have h : ∀ᶠ n in atTop, ∀ i j : Fin r, i < j → m n j < m n i := by
      rw [eventually_all]; intro i
      rw [eventually_all]; intro j
      rw [eventually_imp_distrib_left]; intro hij
      exact hcmp (hlim j) (hlim i)
        (mul_lt_mul_of_pos_right (by exact_mod_cast H.anti hij) hy)
    exact h.mono fun n hn i j hij => hn i j hij
  · rw [eventually_all]; intro i
    exact (hcmp (hlim i) hid (h1 i)).mono fun n h => h.le
  · rw [eventually_all]; intro i
    exact hcmp hq (hlim i) (lt_mul_of_one_lt_left hy (hρ i))
  · exact (hcmp hq hid hy1).mono fun n h => h.le
  · filter_upwards [htop.eventually_ge_atTop 2] with n hn
    have hq0 : (q n : ℚ) ≠ 0 := by exact_mod_cast (by omega : q n ≠ 0)
    have hq0' : ((q n - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q n - 1 ≠ 0)
    have h6 : ∀ i, (ξ i : ℚ) / (m n i : ℚ) =
        (if s i then 0 else (ξ i : ℚ) / ρ i) / (q n : ℚ) +
          (if s i then (ξ i : ℚ) / ρ i else 0) / ((q n - 1 : ℕ) : ℚ) := by
      intro i
      rw [hm n (by omega) i]
      split_ifs <;> rw [zero_div, div_mul_eq_div_div]
      · rw [zero_add]
      · rw [add_zero]
    rw [sum_congr rfl fun i _ => h6 i, sum_add_distrib, ← sum_div, ← sum_div]
    have e1 := H.sum_f
    have e2 := H.sum_g
    rw [eq_neg_of_add_eq_zero_left e1, eq_neg_of_add_eq_zero_left e2]
    ring

end LehmerLim
