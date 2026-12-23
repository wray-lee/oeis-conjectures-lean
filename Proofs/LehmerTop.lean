import Proofs.LehmerFin_Reson
import Proofs.LehmerFin_Omega
import Proofs.LehmerFin_Limit
import Proofs.LehmerTop_Count
import Proofs.LehmerDen_SwapCond
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The dimension of the space of homomesic pattern combinations

For every `k` and all sufficiently large `n`, the space of rational combinations of the classical
patterns of length `k` that are homomesic under Lehmer code rotation on `S_n` has dimension
`∑ r, (k + 1 - r).choose (2 * r)`.
-/

open Finset Filter Topology

namespace LehmerLim

/-- The normalized Fourier coefficient as a linear functional. -/
noncomputable def lamN {k r : ℕ} (n : ℕ) (m : Fin r → ℕ) (ξ : Fin r → ℤ) :
    (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ where
  toFun c := (n : ℂ) ^ ((r : ℤ) - k) * Fhat n c m ξ
  map_add' c d := by
    simp only [Fhat, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' q c := by
    simp only [Fhat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∀ σ : Equiv.Perm (Fin n),
        (∑ pat, q * c pat * (LehmerHomomesy.occClassical pat σ : ℂ)) * charP m ξ σ =
          q * ((∑ pat, c pat * (LehmerHomomesy.occClassical pat σ : ℂ)) * charP m ξ σ) := fun σ => by
      rw [← mul_assoc, mul_sum]
      simp only [mul_assoc]
    simp only [h, ← mul_sum]
    ring

/-- The limit functional as a linear functional. -/
noncomputable def limL (k r : ℕ) (y : Fin r → ℚ) (ξ : Fin r → ℤ) :
    (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ α, limM k (Pi.single α 1) (List.ofFn fun i => (ξ i, (y i : ℝ))) • LinearMap.proj α

lemma limL_apply {k r : ℕ} {y : Fin r → ℚ} {ξ : Fin r → ℤ} (hy : StrictAnti y) (h0 : ∀ i, 0 < y i)
    (h1 : ∀ i, y i < 1) (hξ : ∀ i, ξ i ≠ 0) (c : Equiv.Perm (Fin k) → ℂ) :
    limL k r y ξ c = limM k c (List.ofFn fun i => (ξ i, (y i : ℝ))) := by
  rw [limM_eq_sum c (fun i => (y i : ℝ)) (fun i j h => Rat.cast_lt.mpr (hy h))
    (fun i => by exact_mod_cast h0 i) (fun i => by exact_mod_cast h1 i) ξ hξ]
  simp [limL, LinearMap.sum_apply, mul_comm]

/-- Integral positions at which a resonance holds exactly. -/
lemma exists_pos {r : ℕ} {ξ : Fin r → ℤ} {y : Fin r → ℚ} (h : Resonant ξ y) :
    ∃ m : ℕ → Fin r → ℕ, PosSeq (fun i => (y i : ℝ)) m ∧
      (∀ n, ∑ i, (ξ i : ℚ) / (m n i : ℚ) = 0) ∧ ∀ i, Tendsto (fun n => m n i) atTop atTop := by
  let D : ℕ := ∏ i, (y i).den
  have hD : 0 < D := prod_pos fun i _ => (y i).pos
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hM : ∀ i, ∃ M : ℕ, (M : ℚ) = y i * D := fun i => by
    obtain ⟨e, he⟩ : (y i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(y i).num.toNat * e, ?_⟩
    have h1 : (((y i).num.toNat : ℤ) : ℚ) = (y i).num := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.mpr (h.pos i)).le]
    have h2 : y i * (y i).den = (y i).num := Rat.mul_den_eq_num _
    rw [he]
    push_cast at h1 ⊢
    rw [h1, ← mul_assoc, h2]
  choose M hM using hM
  have hM0 : ∀ i, 0 < M i := fun i => by
    have : (0 : ℚ) < M i := by rw [hM]; exact mul_pos (h.pos i) hDq
    exact_mod_cast this
  have hdiv : Tendsto (fun n : ℕ => n / D) atTop atTop := Nat.tendsto_div_const_atTop hD.ne'
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n / D := hdiv.eventually_ge_atTop 1
  refine ⟨fun n i => M i * (n / D), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hev] with n hn i j hij
    refine Nat.mul_lt_mul_of_pos_right ?_ hn
    have : (M j : ℚ) < M i := by rw [hM, hM]; exact mul_lt_mul_of_pos_right (h.anti hij) hDq
    exact_mod_cast this
  · filter_upwards [hev] with n hn i using Nat.mul_pos (hM0 i) hn
  · filter_upwards [hev] with n hn i
    have h1 : M i < D := by
      have : (M i : ℚ) < D := by
        rw [hM]; exact mul_lt_of_lt_one_left hDq (h.lt_one i)
      exact_mod_cast this
    exact (Nat.mul_lt_mul_of_pos_right h1 hn).trans_le (Nat.mul_div_le n D)
  · intro i
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (D : ℝ)⁻¹)
      (inv_nonneg.mpr hDr.le)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (M i : ℝ)
    have h3 : (M i : ℝ) * (D : ℝ)⁻¹ = y i := by
      have : (M i : ℝ) = y i * D := by exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) (hM i)
      rw [this]; field_simp
    rw [h3] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    have h4 : ⌊(D : ℝ)⁻¹ * n⌋₊ = n / D := by
      rw [inv_mul_eq_div, Nat.floor_div_eq_div]
    rw [h4]
    push_cast
    ring
  · intro n
    have h1 : ∀ i, (ξ i : ℚ) / ((M i * (n / D) : ℕ) : ℚ) =
        (ξ i : ℚ) / y i * ((D : ℚ) * (n / D : ℕ))⁻¹ := fun i => by
      rw [Nat.cast_mul, hM, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      ring
    simp only [h1]
    rw [← sum_mul, h.sum_eq, zero_mul]
  · intro i
    exact hdiv.const_mul_atTop' (hM0 i)

/-- At a resonance the Fourier coefficients of homomesic combinations vanish. -/
lemma lamN_eq_zero {k r : ℕ} {n : ℕ} {m : Fin r → ℕ} {ξ : Fin r → ℤ} (hanti : StrictAnti m)
    (hpos : ∀ i, 1 ≤ m i) (hlt : ∀ i, m i < n) (hres : ∑ i, (ξ i : ℚ) / (m i : ℚ) = 0) (i₀ : Fin r)
    (hξ : ξ i₀ ≠ 0) (hbig : (ξ i₀).natAbs < m i₀) (c : Equiv.Perm (Fin k) → ℚ)
    (hc : c ∈ LehmerHomomesy.homSpace k n) : lamN n m ξ (fun i => (c i : ℂ)) = 0 := by
  let p : Fin r → Fin n := fun i => ⟨n - m i, by have := hpos i; have := hlt i; omega⟩
  have hp : ∀ i, n - (p i).1 = m i := fun i => Nat.sub_sub_self (hlt i).le
  have hinj : Function.Injective p := fun i j hij => hanti.injective (by rw [← hp i, ← hp j, hij])
  have key := resonance_sum_eq_zero c hc p ξ hinj (by simp only [hp]; exact hres) i₀ (by
    rw [hp]
    intro hd
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hξ) (Int.natCast_dvd.mp hd)) (not_le.mpr hbig))
  have e : ∀ σ : Equiv.Perm (Fin n),
      (∑ pat, (c pat : ℂ) * (LehmerHomomesy.occClassical pat σ : ℂ)) * charP m ξ σ =
        (LehmerHomomesy.patComb c σ : ℂ) *
          ∏ i, zeta (ξ i) (n - (p i).1) ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := by
    intro σ
    congr 1
    · simp only [LehmerHomomesy.patComb]; push_cast; rfl
    · unfold charP
      refine prod_congr rfl fun i _ => ?_
      have h1 : digit σ (n - m i) = (LehmerHomomesy.lehmerCodeOf σ (p i)).1 := dif_pos (p i).2
      rw [h1]
      exact congrArg (fun q => zeta (ξ i) q ^ (LehmerHomomesy.lehmerCodeOf σ (p i)).1) (hp i).symm
  change (n : ℂ) ^ ((r : ℤ) - k) * Fhat n (fun i => (c i : ℂ)) m ξ = 0
  unfold Fhat
  simp only [e]
  rw [key, mul_zero, mul_zero]

/-- The values of the limit functionals on the counting functions. -/
lemma limL_cntFun {k' ρ r : ℕ} (a b : Fin ρ → ℕ) (hb : ∀ i, 1 ≤ b i)
    (hN : ρ + ∑ i, a i + ∑ i, b i ≤ k' + 1) (hr : ρ ≤ r) (y : Fin r → ℚ) (ξ : Fin r → ℤ)
    (hy : StrictAnti y) (h0 : ∀ i, 0 < y i) (h1 : ∀ i, y i < 1) (hξ : ∀ i, ξ i ≠ 0) :
    limL (k' + 1) r y ξ (LehmerSwap.cntFun (K := ℂ) (m := k') ρ a b) =
      if h : ρ = r then ((k' + 1 - (ρ + ∑ i, a i + ∑ i, b i)).factorial : ℂ)⁻¹ *
        ∏ i : Fin ρ, ((1 - (y (Fin.cast h i) : ℂ)) ^ a i / (a i).factorial) *
          ((y (Fin.cast h i) : ℂ) ^ b i / (b i).factorial *
            -∑ j ∈ range (b i), ((b i).factorial : ℂ) / (b i - j).factorial *
              (2 * Real.pi * Complex.I * ξ (Fin.cast h i))⁻¹ ^ (j + 1))
      else 0 := by
  have hy' : StrictAnti fun i => (y i : ℝ) := fun i j h => Rat.cast_lt.mpr (hy h)
  have h0' : ∀ i, (0 : ℝ) < y i := fun i => by exact_mod_cast h0 i
  have h1' : ∀ i, (y i : ℝ) < 1 := fun i => by exact_mod_cast h1 i
  have hm := posSeq_floor _ hy' h0' h1'
  rw [limL_apply hy h0 h1 hξ]
  have e1 := hasLim_limM (LehmerSwap.cntFun (K := ℂ) (m := k') ρ a b) _ h0' ξ hξ _ hm
  have e2 := hasLim_cntFun a b hb hN hr _ hy' h0' h1' ξ hξ _ hm
    fun u c => ⟨_, hasLim_limM c _ h0' ξ hξ _ hm⟩
  refine (tendsto_nhds_unique e1 e2).trans ?_
  split_ifs with h
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [integral_pow_mul_exp (b i) (hb i) _ (hξ _)]
    push_cast
    rfl
  · rfl

/-- The resonances with at least one position. -/
abbrev Reson : Type :=
  {e : Σ r : ℕ, (Fin r → ℤ) × (Fin r → ℚ) // 1 ≤ e.1 ∧ Resonant e.2.1 e.2.2}

/-- The coefficient vectors on which the limit functionals vanish at all resonances. -/
noncomputable def limSpace (k : ℕ) : Submodule ℂ (Equiv.Perm (Fin k) → ℂ) :=
  ⨅ e : Reson, LinearMap.ker (limL k e.1.1 e.1.2.2 e.1.2.1)

lemma mem_limSpace {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ} : c ∈ limSpace k ↔ InLim k c := by
  simp only [limSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h r hr η w hw
    rw [← limL_apply hw.anti hw.pos hw.lt_one hw.ne_zero]
    exact h ⟨⟨r, η, w⟩, hr, hw⟩
  · rintro h ⟨⟨r, η, w⟩, hr, hw⟩
    rw [limL_apply hw.anti hw.pos hw.lt_one hw.ne_zero]
    exact h r hr η w hw

/-- The dimension of the limit space is at most the claimed number. -/
theorem finrank_limSpace_le (k' : ℕ) : Module.finrank ℂ (limSpace (k' + 1)) ≤
    ∑ r ∈ range (k' + 2), (k' + 2 - r).choose (2 * r) := by
  refine finrank_le_of_values (fun r y ξ => limL (k' + 1) r y ξ)
    (fun ρ r a b hb hN hr y ξ hy h0 h1 hξ => limL_cntFun a b hb hN hr y ξ hy h0 h1 hξ)
    (limSpace (k' + 1)) (fun c hc => swapCond_of_inLim (mem_limSpace.mp hc)) ?_
  intro c hc r hr y ξ hres
  rw [limL_apply hres.anti hres.pos hres.lt_one hres.ne_zero]
  exact mem_limSpace.mp hc r (by omega) ξ y hres

/-- The dimension of the homomesic space is eventually at most that of the limit space. -/
theorem eventually_finrank_homSpace_le (k : ℕ) :
    ∀ᶠ n in atTop, Module.finrank ℚ (LehmerHomomesy.homSpace k n) ≤
      Module.finrank ℂ (limSpace k) := by
  classical
  choose m hm hsum hinf using fun e : Reson => exists_pos e.2.2
  refine eventually_finrank_le (fun n => LehmerHomomesy.homSpace k n)
    (fun n e => lamN n (m e n) e.1.2.1) (fun e => limL k e.1.1 e.1.2.2 e.1.2.1) ?_ ?_
  · intro e c
    have h := e.2.2
    rw [limL_apply h.anti h.pos h.lt_one h.ne_zero]
    exact hasLim_limM c _ (fun i => by exact_mod_cast h.pos i) _ h.ne_zero _ (hm e)
  · intro e
    have h := e.2.2
    let i₀ : Fin e.1.1 := ⟨0, e.2.1⟩
    filter_upwards [(hm e).anti, (hm e).pos, (hm e).lt,
      (hinf e i₀).eventually_gt_atTop (e.1.2.1 i₀).natAbs] with n h1 h2 h3 h4 c hc
    exact lamN_eq_zero h1 h2 h3 (hsum e n) i₀ (h.ne_zero i₀) h4 c hc

/-- **Main theorem.** For every `k` and all sufficiently large `n`, the space of rational
combinations of the classical patterns of length `k` that are homomesic under Lehmer code rotation
on `S_n` has dimension `∑ r ≤ k, (k + 1 - r).choose (2 * r)`. -/
theorem finrank_homSpace_eventually (k : ℕ) : ∃ n₀, ∀ n ≥ n₀,
    Module.finrank ℚ (LehmerHomomesy.homSpace k n) =
      ∑ r ∈ range (k + 1), (k + 1 - r).choose (2 * r) := by
  have hup : ∀ᶠ n in atTop, Module.finrank ℚ (LehmerHomomesy.homSpace k n) ≤
      ∑ r ∈ range (k + 1), (k + 1 - r).choose (2 * r) := by
    rcases k with _ | k'
    · refine Eventually.of_forall fun n => (Submodule.finrank_le _).trans ?_
      simp
    · exact (eventually_finrank_homSpace_le (k' + 1)).mono fun n h =>
        h.trans (finrank_limSpace_le k')
  obtain ⟨n₁, h₁⟩ := eventually_atTop.mp hup
  exact ⟨max n₁ ((k + 2) ^ 2), fun n hn => le_antisymm (h₁ n ((le_max_left _ _).trans hn))
    (LehmerHomomesy.le_finrank_homSpace ((le_max_right _ _).trans hn))⟩

end LehmerLim
