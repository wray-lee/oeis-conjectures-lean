import Proofs.LehmerDen_Jump

/-!
# The six limits for a pair of opposite high frequencies

The letters carrying the characters of frequencies `M` and `a - M` are either separate letters or
motions of other letters. After multiplication by `2 π i M` each of the six configurations tends to
a combination of the merged integrals `Mg`.
-/

open Finset MeasureTheory Filter Topology
open scoped ContDiff

namespace LehmerLim

lemma Tc_integrand {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (χ : Fin k → ℝ → ℂ)
    (hχ : ∀ i, Continuous (χ i)) : BM fun w => c (ordOf w) * ∏ i, χ i (w i) :=
  (BM_ord c).mul (BM.of_continuous
    (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i)))

lemma continuous_update_slot {k : ℕ} {χ : Fin k → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) (q : Fin k)
    {f : ℝ → ℂ} (hf : Continuous f) : ∀ i, Continuous (Function.update χ q f i) := by
  intro i
  rcases eq_or_ne i q with rfl | h
  · simpa using hf
  · simpa [h] using hχ i

/-- Linearity of `Tc` in one slot. -/
lemma Tc_lin {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) (χ : Fin k → ℝ → ℂ)
    (hχ : ∀ i, Continuous (χ i)) (a b : ℂ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Tc c (Function.update χ q fun x => a * f x + b * g x) =
      a * Tc c (Function.update χ q f) + b * Tc c (Function.update χ q g) := by
  have h1 := (Tc_integrand c _ (continuous_update_slot hχ q hf)).integrableOn
  have h2 := (Tc_integrand c _ (continuous_update_slot hχ q hg)).integrableOn
  unfold Tc
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have key : ∀ φ : ℝ → ℂ, ∏ i, Function.update χ q φ i (w i) =
      φ (w q) * ∏ i ∈ univ.erase q, χ i (w i) := by
    intro φ
    rw [← mul_prod_erase univ _ (mem_univ q), Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  simp only [key]
  ring

/-- Linearity of `Mg` in the merged density. -/
lemma Mg_lin {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (χ : Fin k → ℝ → ℂ)
    (hχ : ∀ i, Continuous (χ i)) (a b : ℂ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Mg c p q (fun x => a * f x + b * g x) χ = a * Mg c p q f χ + b * Mg c p q g χ := by
  have h : ∀ φ : ℝ → ℂ, Continuous φ → IntegrableOn (fun w : Fin k → ℝ =>
      (c (ordAdj p q (-1) w) - c (ordAdj p q 1 w)) * φ (w p) *
        ∏ i ∈ univ \ {p, q}, χ i (w i)) (cube k) := fun φ hφ =>
    ((((BM_ordAdj c p q (-1)).sub (BM_ordAdj c p q 1)).mul
      (BM.of_continuous (hφ.comp (continuous_apply p)))).mul (BM.of_continuous
        (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i)))).integrableOn
  unfold Mg
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h f hf).const_mul a) ((h g hg).const_mul b)]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

lemma ch_smooth (ξ : ℤ) : ContDiff ℝ ∞ (ch ξ) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma kap_smooth (ξ : ℤ) : ContDiff ℝ ∞ (kap ξ) := by
  unfold kap
  exact ContDiff.div_const (contDiff_const.sub (ch_smooth ξ)) _

lemma deriv_smooth {χ : ℝ → ℂ} (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (deriv χ) :=
  (contDiff_infty_iff_deriv.mp h).2

lemma opA_smooth (ξ : ℤ) {χ : ℝ → ℂ} (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (opA ξ χ) :=
  (deriv_smooth (h.mul (kap_smooth ξ))).neg

private lemma two_pi_ne {ξ : ℤ} (hξ : ξ ≠ 0) : (2 * Real.pi * Complex.I * ξ : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, hξ]

lemma hasDerivAt_kap {ξ : ℤ} (hξ : ξ ≠ 0) (x : ℝ) : HasDerivAt (kap ξ) (ch ξ x) x := by
  have h := ((hasDerivAt_ch ξ x).const_sub 1).div_const (2 * Real.pi * Complex.I * ξ : ℂ)
  refine h.congr_deriv ?_
  field_simp [two_pi_ne hξ]

/-- The leading part of a motion with a high frequency. -/
lemma opA_eq {ξ : ℤ} (hξ : ξ ≠ 0) {χ : ℝ → ℂ} (h : ContDiff ℝ ∞ χ) (x : ℝ) :
    opA ξ χ x = -(χ x * ch ξ x) - (2 * Real.pi * Complex.I * ξ : ℂ)⁻¹ *
      (deriv χ x * (1 - ch ξ x)) := by
  have hd : HasDerivAt χ (deriv χ x) x :=
    ((h.differentiable (by simp)) x).hasDerivAt
  have h2 : deriv (fun t => χ t * kap ξ t) x = deriv χ x * kap ξ x + χ x * ch ξ x :=
    (hd.mul (hasDerivAt_kap hξ x)).deriv
  rw [opA, h2, kap]
  field_simp [two_pi_ne hξ]
  ring

section Limits

variable {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (a : ℤ) {M : ℕ → ℤ}

/-- The integral with the densities `u`, `v` in the slots `p`, `q`. -/
noncomputable def Bc (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (χ : Fin k → ℝ → ℂ)
    (u v : ℝ → ℂ) : ℂ :=
  Tc c (Function.update (Function.update χ p u) q v)

private lemma Bc_linR (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i)) {u f g : ℝ → ℂ}
    (hu : Continuous u) (s t : ℂ) (hf : Continuous f) (hg : Continuous g) :
    Bc c p q χ u (fun x => s * f x + t * g x) = s * Bc c p q χ u f + t * Bc c p q χ u g :=
  Tc_lin c q _ (continuous_update_slot hχ p hu) s t hf hg

private lemma Bc_comm (hpq : p ≠ q) (χ : Fin k → ℝ → ℂ) (u v : ℝ → ℂ) :
    Bc c p q χ u v = Bc c q p χ v u := by
  unfold Bc; rw [Function.update_comm hpq]

private lemma Bc_linL (hpq : p ≠ q) (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i))
    {u f g : ℝ → ℂ} (hu : Continuous u) (s t : ℂ) (hf : Continuous f) (hg : Continuous g) :
    Bc c p q χ (fun x => s * f x + t * g x) u = s * Bc c p q χ f u + t * Bc c p q χ g u := by
  simp only [Bc_comm c hpq]
  exact Bc_linR c χ hχ hu s t hf hg

lemma tendsto_abs_sub (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => |a - M n|) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-|a|) hM)
  have := abs_sub_abs_le_abs_sub (M n) a
  rw [abs_sub_comm] at this
  linarith

lemma tendsto_inv_freq (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h : (fun n => ‖(2 * Real.pi * Complex.I * M n : ℂ)‖) =
      fun n => 2 * Real.pi * ((|M n| : ℤ) : ℝ) := by
    funext n
    simp [abs_of_pos Real.pi_pos]
  rw [h]
  exact Tendsto.const_mul_atTop (by positivity) (tendsto_intCast_atTop_atTop.comp hM)

lemma eventually_ne (hM : Tendsto (fun n => |M n|) atTop atTop) : ∀ᶠ n in atTop, M n ≠ 0 := by
  filter_upwards [hM.eventually_ge_atTop 1] with n hn h
  simp [h] at hn

/-- The ratio of the two frequencies tends to `-1`. -/
lemma tendsto_ratio (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      (2 * Real.pi * Complex.I * (a - M n : ℤ) : ℂ)⁻¹) atTop (𝓝 (-1)) := by
  have h2 := tendsto_inv_freq (tendsto_abs_sub a hM)
  have h : Tendsto (fun n => (2 * Real.pi * Complex.I * a : ℂ) *
      (2 * Real.pi * Complex.I * (a - M n : ℤ) : ℂ)⁻¹ - 1) atTop (𝓝 (-1)) := by
    simpa using (h2.const_mul (2 * Real.pi * Complex.I * a : ℂ)).sub_const 1
  refine h.congr' ?_
  filter_upwards [eventually_ne (tendsto_abs_sub a hM)] with n hn
  have := two_pi_ne hn
  field_simp
  push_cast
  ring

/-- The limit for two slots whose densities have leading parts `f ch M` and `g ch (a - M)`. -/
theorem tendsto_pair_gen (hpq : p ≠ q) {f f0 f1 g g0 g1 : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hf0 : ContDiff ℝ 1 f0) (hf1 : ContDiff ℝ 1 f1) (hg : ContDiff ℝ 1 g) (hg0 : ContDiff ℝ 1 g0)
    (hg1 : ContDiff ℝ 1 g1) (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) * Bc c p q χ
      (fun x => f x * ch (M n) x + (2 * Real.pi * Complex.I * M n : ℂ)⁻¹ *
        (f0 x + f1 x * ch (M n) x))
      (fun x => g x * ch (a - M n) x + (2 * Real.pi * Complex.I * (a - M n : ℤ) : ℂ)⁻¹ *
        (g0 x + g1 x * ch (a - M n) x))) atTop
      (𝓝 (Mg c p q (fun x => f x * g x * ch a x) χ)) := by
  have hχc : ∀ i, Continuous (χ i) := fun i => (hχ i).continuous
  have hM' := tendsto_abs_sub a hM
  have e1 := tendsto_inv_freq hM
  have e2 := tendsto_inv_freq hM'
  have er := tendsto_ratio a hM
  have pr : ∀ {u v : ℝ → ℂ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v → Tendsto (fun n =>
      (2 * Real.pi * Complex.I * M n : ℂ) * Bc c p q χ (fun x => u x * ch (M n) x)
        (fun x => v x * ch (a - M n) x)) atTop (𝓝 (Mg c p q (fun x => u x * v x * ch a x) χ)) :=
    fun hu hv => tendsto_osc_pair c hpq hu hv χ hχ a hM
  have sR : ∀ {u v : ℝ → ℂ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v → Tendsto (fun n =>
      Bc c p q χ u (fun x => v x * ch (a - M n) x)) atTop (𝓝 0) := fun hu hv =>
    tendsto_osc_single c q hv _ (continuous_update_slot hχc p hu.continuous) hM'
  have sL : ∀ {u v : ℝ → ℂ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v → Tendsto (fun n =>
      Bc c p q χ (fun x => u x * ch (M n) x) v) atTop (𝓝 0) := fun hu hv => by
    simp only [Bc_comm c hpq]
    exact tendsto_osc_single c p hu _ (continuous_update_slot hχc q hv.continuous) hM
  have t0 : Tendsto (fun _ : ℕ => Bc c p q χ f0 g0) atTop (𝓝 (Bc c p q χ f0 g0)) :=
    tendsto_const_nhds
  have T := ((((pr hf hg).add (er.mul (sL hf hg0))).add (e2.mul (pr hf hg1))).add
    (((sR hf0 hg).add (e2.mul t0)).add (e2.mul (sR hf0 hg1)))).add
    (((e1.mul (pr hf1 hg)).add (e2.mul (sL hf1 hg0))).add ((e2.mul e1).mul (pr hf1 hg1)))
  simp only [mul_zero, zero_mul, add_zero] at T
  refine T.congr' ?_
  filter_upwards [eventually_ne hM] with n hn
  have hz := two_pi_ne hn
  set m : ℂ := 2 * Real.pi * Complex.I * M n
  set m' : ℂ := (2 * Real.pi * Complex.I * (a - M n : ℤ))⁻¹
  have cm : ∀ {u : ℝ → ℂ} (ξ : ℤ), ContDiff ℝ 1 u → Continuous fun x => u x * ch ξ x :=
    fun ξ hu => hu.continuous.mul (continuous_ch ξ)
  have hR : ∀ {u : ℝ → ℂ}, Continuous u → Bc c p q χ u (fun x => g x * ch (a - M n) x + m' *
      (g0 x + g1 x * ch (a - M n) x)) = Bc c p q χ u (fun x => g x * ch (a - M n) x) +
        m' * (Bc c p q χ u g0 + Bc c p q χ u (fun x => g1 x * ch (a - M n) x)) := by
    intro u hu
    have h1 := Bc_linR c (p := p) (q := q) χ hχc hu 1 m'
      (g := fun x => g0 x + g1 x * ch (a - M n) x) (cm (a - M n) hg) (hg0.continuous.add (cm (a - M n) hg1))
    have h2 := Bc_linR c (p := p) (q := q) χ hχc hu 1 1 hg0.continuous (cm (a - M n) hg1)
    simp only [one_mul] at h1 h2
    exact h1.trans (by rw [← h2])
  have hQ : Continuous (fun x => g x * ch (a - M n) x + m' * (g0 x + g1 x * ch (a - M n) x)) :=
    (cm _ hg).add (continuous_const.mul (hg0.continuous.add (cm _ hg1)))
  have h1 := Bc_linL c hpq χ hχc hQ 1 m⁻¹
    (g := fun x => f0 x + f1 x * ch (M n) x) (cm (M n) hf) (hf0.continuous.add (cm (M n) hf1))
  have h2 := Bc_linL c hpq χ hχc hQ 1 1 hf0.continuous (cm (M n) hf1)
  simp only [one_mul] at h1 h2
  rw [h1, h2, hR (cm _ hf), hR hf0.continuous, hR (cm _ hf1)]
  field_simp
  ring

private lemma Mg_osc (hpq : p ≠ q) (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i)) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => Mg c p q (fun x => f x * ch (M n) x) χ) atTop (𝓝 0) :=
  tendsto_osc_Mg c hpq hf χ hχ hM

/-- The limit when both frequencies act on the same letter. -/
theorem tendsto_own_gen (q : Fin k) {g g0 g1 : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg0 : ContDiff ℝ 1 g0) (hg1 : ContDiff ℝ 1 g1) (χ : Fin k → ℝ → ℂ)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) * Tc c (Function.update χ q
      (opA (M n) fun x => g x * ch (a - M n) x + (2 * Real.pi * Complex.I * (a - M n : ℤ) : ℂ)⁻¹ *
        (g0 x + g1 x * ch (a - M n) x)))) atTop
      (𝓝 (∑ v ∈ univ \ {q}, Mg c v q (fun x => g x * χ v x * ch a x) χ)) := by
  have hχc : ∀ i, Continuous (χ i) := fun i => (hχ i).continuous
  have hM' := tendsto_abs_sub a hM
  have e2 := tendsto_inv_freq hM'
  have key : ∀ v ∈ univ \ {q}, Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      Mg c q v (fun x => (g x * ch (a - M n) x + (2 * Real.pi * Complex.I * (a - M n : ℤ) : ℂ)⁻¹ *
        (g0 x + g1 x * ch (a - M n) x)) * kap (M n) x * χ v x) χ) atTop
      (𝓝 (Mg c v q (fun x => g x * χ v x * ch a x) χ)) := by
    intro v hv
    have hvq : q ≠ v := by simp at hv; exact fun h => hv h.symm
    have o1 := Mg_osc c hvq χ hχc (hg.mul (hχ v)) hM'
    have o2 := Mg_osc c hvq χ hχc (hg1.mul (hχ v)) hM'
    have o3 := Mg_osc c hvq χ hχc (hg0.mul (hχ v)) hM
    have T := (o1.sub (tendsto_const_nhds (x := Mg c q v (fun x => g x * χ v x * ch a x) χ))).add
      (e2.mul (((tendsto_const_nhds (x := Mg c q v (fun x => g0 x * χ v x) χ)).add o2).sub
        (o3.add (tendsto_const_nhds (x := Mg c q v (fun x => g1 x * χ v x * ch a x) χ)))))
    simp only [zero_mul, add_zero, zero_sub] at T
    rw [← Mg_antisymm c hvq.symm] at T
    refine T.congr' ?_
    filter_upwards [eventually_ne hM] with n hn
    have hz := two_pi_ne hn
    have cm : ∀ {u : ℝ → ℂ} (ξ : ℤ), ContDiff ℝ 1 u → Continuous fun x => u x * χ v x * ch ξ x :=
      fun ξ hu => (hu.continuous.mul (hχc v)).mul (continuous_ch ξ)
    set m : ℂ := 2 * Real.pi * Complex.I * M n with hm
    set m' : ℂ := (2 * Real.pi * Complex.I * (a - M n : ℤ))⁻¹
    have c0 : Continuous fun x => g0 x * χ v x := hg0.continuous.mul (hχc v)
    have l1 := Mg_lin c q v χ hχc 1 (-1) (cm (a - M n) hg) (cm a hg)
    have l2 := Mg_lin c q v χ hχc 1 1 c0 (cm (a - M n) hg1)
    have l3 := Mg_lin c q v χ hχc 1 1 (cm (M n) hg0) (cm a hg1)
    have l4 := Mg_lin c q v χ hχc 1 (-1)
      (f := fun x => 1 * (g0 x * χ v x) + 1 * (g1 x * χ v x * ch (a - M n) x))
      (g := fun x => 1 * (g0 x * χ v x * ch (M n) x) + 1 * (g1 x * χ v x * ch a x))
      ((continuous_const.mul c0).add (continuous_const.mul (cm (a - M n) hg1)))
      ((continuous_const.mul (cm (M n) hg0)).add (continuous_const.mul (cm a hg1)))
    have l5 := Mg_lin c q v χ hχc 1 m'
      (f := fun x => 1 * (g x * χ v x * ch (a - M n) x) + (-1) * (g x * χ v x * ch a x))
      (g := fun x => 1 * (1 * (g0 x * χ v x) + 1 * (g1 x * χ v x * ch (a - M n) x)) +
        (-1) * (1 * (g0 x * χ v x * ch (M n) x) + 1 * (g1 x * χ v x * ch a x)))
      ((continuous_const.mul (cm (a - M n) hg)).add (continuous_const.mul (cm a hg)))
      ((continuous_const.mul ((continuous_const.mul c0).add
        (continuous_const.mul (cm (a - M n) hg1)))).add (continuous_const.mul
        ((continuous_const.mul (cm (M n) hg0)).add (continuous_const.mul (cm a hg1)))))
    have hH : Continuous fun x => (g x * ch (a - M n) x + m' * (g0 x + g1 x * ch (a - M n) x)) *
        kap (M n) x * χ v x :=
      (((hg.continuous.mul (continuous_ch _)).add (continuous_const.mul
        (hg0.continuous.add (hg1.continuous.mul (continuous_ch _))))).mul
        (kap_contDiff _).continuous).mul (hχc v)
    have l6 := Mg_lin c q v χ hχc m 0 hH hH
    rw [zero_mul, add_zero] at l6
    rw [← l6]
    have hfun : (fun x => m * ((g x * ch (a - M n) x + m' * (g0 x + g1 x * ch (a - M n) x)) *
        kap (M n) x * χ v x) + 0 * ((g x * ch (a - M n) x + m' * (g0 x + g1 x * ch (a - M n) x)) *
        kap (M n) x * χ v x)) =
        fun x => 1 * (1 * (g x * χ v x * ch (a - M n) x) + (-1) * (g x * χ v x * ch a x)) +
          m' * (1 * (1 * (g0 x * χ v x) + 1 * (g1 x * χ v x * ch (a - M n) x)) +
            (-1) * (1 * (g0 x * χ v x * ch (M n) x) + 1 * (g1 x * χ v x * ch a x))) := by
      funext x
      have hk : m * kap (M n) x = 1 - ch (M n) x := by
        rw [kap, ← hm]; field_simp
      have ha : ch a x = ch (M n) x * ch (a - M n) x := by
        rw [ch_mul]; congr 1; ring
      rw [ha]
      linear_combination ((g x * ch (a - M n) x + m' * (g0 x + g1 x * ch (a - M n) x)) * χ v x) * hk
    rw [hfun]
    refine Eq.trans ?_ l5.symm
    rw [l1]
    refine congrArg₂ (· + ·) (by ring) (congrArg (m' * ·) ?_)
    refine Eq.trans ?_ l4.symm
    rw [l2, l3]
    ring
  refine (tendsto_finsetSum _ key).congr fun n => ?_
  rw [← mul_sum]
  congr 1
  refine (Tc_neg_deriv c q (H := fun x => (g x * ch (a - M n) x +
    (2 * Real.pi * Complex.I * (a - M n : ℤ) : ℂ)⁻¹ * (g0 x + g1 x * ch (a - M n) x)) *
      kap (M n) x) ?_ (by simp [kap, ch_zero]) (by simp [kap, ch_one]) χ hχc).symm
  exact ((hg.mul (ch_contDiff _)).add (contDiff_const.mul
    (hg0.add (hg1.mul (ch_contDiff _))))).mul (kap_contDiff _)

end Limits

end LehmerLim
