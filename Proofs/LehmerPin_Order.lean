import Proofs.LehmerPin_Coef
import Proofs.LehmerPin_Approx
import Proofs.LehmerTop
import Proofs.LehmerAdj_Low

/-!
# Limits of homomesic combinations: first order

A limit of homomesic combinations is a combination of the comparison of the last two letters, a
function that ignores the next-to-last letter and a function that ignores the last letter. The sum
of the two functions is in the classical limit space.
-/

open Finset Filter Topology Module

namespace LehmerLim

/-! ### Vanishing at resonances -/

/-- Places at which the resonance condition gives the vanishing of the coefficients. -/
structure GoodP {r : ℕ} (n : ℕ) (p : Fin r → ℕ) (ξ : Fin r → ℤ) : Prop where
  one : 1 ≤ n
  anti : StrictAnti p
  pos : ∀ i, 1 ≤ p i
  lt : ∀ i, p i < n
  res : ∑ i, (ξ i : ℚ) / (p i : ℚ) = 0
  big : ∃ i, ξ i ≠ 0 ∧ (ξ i).natAbs < p i

/-- The complex combinations of the homomesic combinations. -/
noncomputable abbrev homV (k n : ℕ) : Submodule ℂ (Equiv.Perm (Fin k) → ℂ) :=
  spanC (LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n)

/-- The complex combinations of the classical homomesic combinations. -/
noncomputable abbrev homC (k n : ℕ) : Submodule ℂ (Equiv.Perm (Fin k) → ℂ) :=
  spanC (LehmerHomomesy.homSpace k n)

section
variable {k n r : ℕ} {p : Fin r → ℕ} {ξ : Fin r → ℤ}

lemma GoodP.nV_zero (H : GoodP n p ξ) (e : ℕ) {c : Equiv.Perm (Fin k) → ℂ} (hc : c ∈ homV k n) :
    nV k n p ξ e c = 0 := by
  refine spanC_le_ker (fun d hd => ?_) c hc
  obtain ⟨i, h0, h1⟩ := H.big
  exact mul_eq_zero_of_right _ (FhatV_eq_zero hd H.anti H.pos (fun i => (H.lt i).le) H.res i h0 h1)

/-- The normalized classical coefficient as a linear map. -/
noncomputable def nF (k n : ℕ) {r : ℕ} (p : Fin r → ℕ) (ξ : Fin r → ℤ) (e : ℕ) :
    (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ where
  toFun c := (n : ℂ) ^ e * ((n : ℂ)⁻¹) ^ k * Fhat n c p ξ
  map_add' c d := by
    simp only [Fhat, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' q c := by
    simp only [Fhat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∀ σ : Equiv.Perm (Fin n),
        (∑ pat, q * c pat * (LehmerHomomesy.occClassical pat σ : ℂ)) * charP p ξ σ =
          q * ((∑ pat, c pat * (LehmerHomomesy.occClassical pat σ : ℂ)) * charP p ξ σ) := fun σ => by
      rw [← mul_assoc, mul_sum]
      simp only [mul_assoc]
    simp only [h, ← mul_sum]
    ring

lemma nF_apply (e : ℕ) (c : Equiv.Perm (Fin k) → ℂ) :
    nF k n p ξ e c = (n : ℂ) ^ e * ((n : ℂ)⁻¹) ^ k * Fhat n c p ξ := rfl

lemma nF_eq (hn : 1 ≤ n) (c : Equiv.Perm (Fin k) → ℂ) :
    nF k n p ξ r c = (n : ℂ) ^ ((r : ℤ) - k) * Fhat n c p ξ := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [nF_apply, zpow_sub₀ h0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

lemma GoodP.nF_zero (H : GoodP n p ξ) (e : ℕ) {c : Equiv.Perm (Fin k) → ℂ} (hc : c ∈ homC k n) :
    nF k n p ξ e c = 0 := by
  refine spanC_le_ker (fun d hd => ?_) c hc
  obtain ⟨i, h0, h1⟩ := H.big
  have h2 := lamN_eq_zero H.anti H.pos H.lt H.res i h0 h1 d hd
  have hn : (n : ℂ) ≠ 0 := by have := H.one; exact_mod_cast (by omega : n ≠ 0)
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp h2).resolve_left (zpow_ne_zero _ hn))

end

lemma cmp2_mem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (cmp2 : Equiv.Perm (Fin (m + 2)) → ℂ) ∈ homV (m + 2) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine Submodule.subset_span ⟨_, LehmerAdj.cK_mem N d, ?_⟩
  funext π
  change ((LehmerAdj.cK d π : ℚ) : ℂ) = cmp2 π
  unfold LehmerAdj.cK cmp2
  split_ifs <;> simp

/-- The normalized coefficients of a decomposed vector. -/
lemma nV_parts {m n r : ℕ} (hm : 1 ≤ m) {p : Fin r → ℕ} {ξ : Fin r → ℤ} (H : GoodP n p ξ) (e : ℕ)
    (t : ℂ) (β β' : Equiv.Perm (Fin (m + 1)) → ℂ) :
    nV (m + 2) n p ξ (e + 1) (t • cmp2 + Rl m β + Ll m β') =
      (nF (m + 1) n p ξ e β - nV (m + 1) n p ξ e β) +
        (nF (m + 1) n p ξ e β' - nE n p ξ e β') := by
  have hn : (n : ℂ) ≠ 0 := by have := H.one; exact_mod_cast (by omega : n ≠ 0)
  have h1 : (n : ℂ) ^ (e + 1) * ((n : ℂ)⁻¹) ^ (m + 2) = (n : ℂ) ^ e * ((n : ℂ)⁻¹) ^ (m + 1) := by
    rw [pow_succ, pow_succ _ (m + 1)]
    field_simp
  rw [map_add, map_add, map_smul, H.nV_zero _ (cmp2_mem hm H.one), smul_zero, zero_add, nV_apply,
    nV_apply, FhatV_Rl hm, FhatV_Ll, h1, nF_apply, nF_apply, nV_apply, nE]
  ring

/-! ### Convergence along linear maps -/

section
variable {ι : Type*} [Fintype ι]

/-- Values of pointwise convergent functionals along a convergent sequence. -/
lemma tendsto_apply' {lam : ℕ → (ι → ℂ) →ₗ[ℂ] ℂ} {f : (ι → ℂ) → ℂ}
    (h : ∀ v, Tendsto (fun n => lam n v) atTop (𝓝 (f v))) {x : ℕ → ι → ℂ} {v : ι → ℂ}
    (hx : Tendsto x atTop (𝓝 v)) : Tendsto (fun n => lam n (x n)) atTop (𝓝 (f v)) :=
  tendsto_apply (lim := linearMapOfTendsto f lam (tendsto_pi_nhds.mpr h)) h hx

end

lemma tendsto_inv_mul {f : ℕ → ℂ} {C : ℝ} (h : ∀ᶠ n in atTop, ‖f n‖ ≤ C) :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * f n) atTop (𝓝 0) :=
  (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).zero_mul_isBoundedUnder_le
    ⟨C, by simpa [Filter.eventually_map] using h⟩

lemma bdd_of_tendsto {f : ℕ → ℂ} {v : ℂ} (h : Tendsto f atTop (𝓝 v)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ C :=
  ⟨‖v‖ + 1, (h.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

lemma nV_succ {k n r : ℕ} (hn : 1 ≤ n) (p : Fin r → ℕ) (ξ : Fin r → ℤ) (e : ℕ)
    (c : Equiv.Perm (Fin k) → ℂ) : nV k n p ξ e c = (n : ℂ)⁻¹ * nV k n p ξ (e + 1) c := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [nV_apply, nV_apply, pow_succ]
  field_simp

lemma nE_succ {m n r : ℕ} (hn : 1 ≤ n) (p : Fin r → ℕ) (ξ : Fin r → ℤ) (e : ℕ)
    (c : Equiv.Perm (Fin (m + 1)) → ℂ) : nE n p ξ e c = (n : ℂ)⁻¹ * nE n p ξ (e + 1) c := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [nE, nE, pow_succ]
  field_simp
  ring

/-! ### Limits of homomesic combinations -/

/-- The limit functionals at balanced data vanish at limits of homomesic combinations. -/
lemma mem_limPin_of_limit {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℕ} {c : ℕ → Equiv.Perm (Fin k) → ℂ}
    {v : Equiv.Perm (Fin k) → ℂ} (hu : Tendsto u atTop atTop) (hc : ∀ n, c n ∈ homV k (u n))
    (hv : Tendsto c atTop (𝓝 v)) : v ∈ limPin k hk := by
  refine (mem_limPin hk).mpr fun e => ?_
  obtain ⟨lam, h1, h2⟩ := e.exists_lam hk
  refine tendsto_nhds_unique (tendsto_apply' (lam := fun n => lam (u n))
    (fun w => (h1 w).comp hu) hv) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hu.eventually h2] with n hn
  exact (spanC_le_ker hn (c n) (hc n)).symm

lemma mem_limSpace_of_limit {k : ℕ} {u : ℕ → ℕ} {c : ℕ → Equiv.Perm (Fin k) → ℂ}
    {v : Equiv.Perm (Fin k) → ℂ} (hu : Tendsto u atTop atTop) (hc : ∀ n, c n ∈ homC k (u n))
    (hv : Tendsto c atTop (𝓝 v)) : v ∈ limSpace k := by
  refine mem_limSpace.mpr fun r hr ξ y h => ?_
  obtain ⟨p, hp, hsum, hinf⟩ := exists_pos h
  have h1 : ∀ w : Equiv.Perm (Fin k) → ℂ, Tendsto (fun n => lamN n (p n) ξ w) atTop
      (𝓝 (limM k w (List.ofFn fun i => (ξ i, (y i : ℝ))))) := fun w =>
    hasLim_limM w _ (fun i => by exact_mod_cast h.pos i) _ h.ne_zero _ hp
  refine tendsto_nhds_unique (tendsto_apply' (lam := fun n => lamN (u n) (p (u n)) ξ)
    (fun w => (h1 w).comp hu) hv) (tendsto_const_nhds.congr' ?_)
  let i₀ : Fin r := ⟨0, hr⟩
  filter_upwards [hu.eventually hp.anti, hu.eventually hp.pos, hu.eventually hp.lt,
    hu.eventually ((hinf i₀).eventually_gt_atTop (ξ i₀).natAbs)] with n h1 h2 h3 h4
  exact (spanC_le_ker (fun d hd => lamN_eq_zero h1 h2 h3 (hsum _) i₀ (h.ne_zero i₀) h4 d hd) (c n)
    (hc n)).symm

/-- Elements of the classical limit space are limits of classical homomesic combinations. -/
lemma exists_homC {m : ℕ} {γ : Equiv.Perm (Fin (m + 1)) → ℂ} (hγ : γ ∈ limSpace (m + 1)) :
    ∃ g : ℕ → Equiv.Perm (Fin (m + 1)) → ℂ, (∀ n, g n ∈ homC (m + 1) n) ∧
      Tendsto g atTop (𝓝 γ) := by
  refine exists_approx (fun n => homC (m + 1) n) _
    (fun u c v hu hc hv => mem_limSpace_of_limit hu hc hv) ?_ hγ
  obtain ⟨n₀, h₀⟩ := finrank_homSpace_eventually (m + 1)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact ((finrank_limSpace_le m).trans (h₀ n hn).ge).trans (finrank_le_spanC _)

/-- The places of a resonance. -/
lemma good_of_pos {r : ℕ} (hr : 1 ≤ r) {ξ : Fin r → ℤ} {y : Fin r → ℚ} (h : Resonant ξ y)
    {p : ℕ → Fin r → ℕ} (hp : PosSeq (fun i => (y i : ℝ)) p)
    (hsum : ∀ n, ∑ i, (ξ i : ℚ) / (p n i : ℚ) = 0) (hinf : ∀ i, Tendsto (fun n => p n i) atTop atTop) :
    ∀ᶠ n in atTop, GoodP n (p n) ξ := by
  let i₀ : Fin r := ⟨0, hr⟩
  filter_upwards [hp.anti, hp.pos, hp.lt, (hinf i₀).eventually_gt_atTop (ξ i₀).natAbs,
    eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
  exact ⟨h5, h1, h2, h3, hsum n, i₀, h.ne_zero i₀, h4⟩

lemma PosSeq.toH {r : ℕ} {ξ : Fin r → ℤ} {y : Fin r → ℚ} (h : Resonant ξ y)
    {p : ℕ → Fin r → ℕ} (hp : PosSeq (fun i => (y i : ℝ)) p) : PosH (fun i => (y i : ℝ)) ξ p :=
  ⟨fun i => by exact_mod_cast h.pos i, h.ne_zero, hp.anti, hp.lim, hp.lt.mono fun _ h i => (h i).le⟩

/-- The sum of the two parts of a limit is in the classical limit space. -/
theorem sum_mem_limSpace {m : ℕ} (hm : 1 ≤ m) {u : ℕ → ℕ} {c : ℕ → Equiv.Perm (Fin (m + 2)) → ℂ}
    {t : ℂ} {β β' : Equiv.Perm (Fin (m + 1)) → ℂ} (hu : Tendsto u atTop atTop)
    (hc : ∀ n, c n ∈ homV (m + 2) (u n))
    (hv : Tendsto c atTop (𝓝 (t • cmp2 + Rl m β + Ll m β'))) : β + β' ∈ limSpace (m + 1) := by
  refine mem_limSpace.mpr fun r hr ξ y h => ?_
  obtain ⟨p, hp, hsum, hinf⟩ := exists_pos h
  have hG := good_of_pos hr h hp hsum hinf
  have H := hp.toH h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hz : StrictAnti fun i => (y i : ℝ) := fun i j hij => by
    have := h.anti hij
    beta_reduce
    exact_mod_cast this
  have hz1 : ∀ i, (y i : ℝ) < 1 := fun i => by exact_mod_cast h.lt_one i
  have hF : ∀ w : Equiv.Perm (Fin (m + 1)) → ℂ, Tendsto (fun n => nF (m + 1) n (p n) ξ (r + 1) w)
      atTop (𝓝 (limM (m + 1) w (List.ofFn fun i => (ξ i, (y i : ℝ))))) := fun w =>
    (hasLim_limM w _ H.pos _ h.ne_zero _ hp).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (nF_eq hn w).symm
  have hV : Tendsto (fun n => nV (m + 1) n (p n) ξ (r + 1) β) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := bounded_nV H hz hz1 (by omega : 2 ≤ m + 1) β
    refine (tendsto_inv_mul hC).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (nV_succ hn _ _ _ _).symm
  have hE : Tendsto (fun n => nE n (p n) ξ (r + 1) β') atTop (𝓝 0) := by
    obtain ⟨v, hv⟩ := tendsto_nE H β'
    obtain ⟨C, hC⟩ := bdd_of_tendsto hv
    refine (tendsto_inv_mul hC).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (nE_succ hn _ _ _ _).symm
  have h1 : Tendsto (fun n => nV (m + 2) n (p n) ξ (r + 2) (t • cmp2 + Rl m β + Ll m β')) atTop
      (𝓝 (limM (m + 1) (β + β') (List.ofFn fun i => (ξ i, (y i : ℝ))))) := by
    have h2 := (hF (β + β')).sub (hV.add hE)
    rw [add_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hG] with n hn
    rw [nV_parts hm hn, map_add]
    ring
  have h3 : Tendsto (fun n => nV (m + 2) (u n) (p (u n)) ξ (r + 2)
      (c n - (t • cmp2 + Rl m β + Ll m β'))) atTop (𝓝 0) :=
    tendsto_zero_of_bounded (K := ⊤) (φ := fun n => nV (m + 2) (u n) (p (u n)) ξ (r + 2))
      (fun v _ => by
        obtain ⟨C, hC⟩ := bounded_nV H hz hz1 (by omega : 2 ≤ m + 2) v
        exact ⟨C, hu.eventually hC⟩) (fun _ => trivial) (by
        have h4 := hv.sub_const (t • cmp2 + Rl m β + Ll m β')
        rwa [sub_self] at h4)
  refine tendsto_nhds_unique (h1.comp hu) ?_
  rw [← neg_zero]
  refine h3.neg.congr' ?_
  filter_upwards [hu.eventually hG] with n hn
  rw [map_sub, hn.nV_zero _ (hc n), zero_sub, neg_neg]
  rfl

end LehmerLim
