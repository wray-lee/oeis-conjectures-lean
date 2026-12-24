import Proofs.LehmerPin_Uniq
import Proofs.LehmerPin_Osc
import Proofs.LehmerPin_Kappa
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Jumps from Fourier data

Coefficients of a sum `∑ v, D v * F (w v)` that are constant on the chambers of the cube vanish if
the sum vanishes almost everywhere and `F` is not constant on any interval.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- `F` is not constant on any interval in `[0, 1]`. -/
def Nlc (F : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ z, ∃ x ∈ Set.Ioo a b, F x ≠ z

section
variable {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ}

/-- Near a point with distinct coordinates the order is constant. -/
lemma nhds_order {w₀ : Fin k → ℝ} (h : Function.Injective w₀) :
    ∀ᶠ w in 𝓝 w₀, ∀ i j, w i < w j ↔ w₀ i < w₀ j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  rcases lt_trichotomy (w₀ i) (w₀ j) with h1 | h1 | h1
  · filter_upwards [(continuous_apply i).continuousAt.eventually_lt
      (continuous_apply j).continuousAt h1] with w hw
    exact iff_of_true hw h1
  · obtain rfl := h h1
    exact Eventually.of_forall fun w => iff_of_false (lt_irrefl _) (lt_irrefl _)
  · filter_upwards [(continuous_apply j).continuousAt.eventually_lt
      (continuous_apply i).continuousAt h1] with w hw
    exact iff_of_false hw.not_gt h1.not_gt

lemma jmp_ord {v q : Fin k} {w w' : Fin k → ℝ} (h : ∀ i j, w i < w j ↔ w' i < w' j) :
    jmp c v q w = jmp c v q w' := by
  have he : ∀ a b, w a = w b ↔ w' a = w' b := fun a b => by
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, h, h]
  have key : ∀ t : ℤ, ordAdj v q t w = ordAdj v q t w' := fun t =>
    ordOf_eq_of_lt_iff fun i j => by
      by_cases hi : i = q <;> by_cases hj : j = q <;>
        simp [hi, hj, Prod.Lex.toLex_lt_toLex, h, he]
  unfold jmp
  rw [key, key]

/-- Coefficients of a sum of values of `F` that vanishes almost everywhere near a point. -/
lemma coeff_zero {S : Finset (Fin k)} {D : Fin k → ℂ} {F : ℝ → ℂ} (hF : Continuous F) (hn : Nlc F)
    {w₀ : Fin k → ℝ} (h0 : ∀ i, w₀ i ∈ Set.Ioo (0 : ℝ) 1) {U : Set (Fin k → ℝ)} (hU : U ∈ 𝓝 w₀)
    (h : ∀ᵐ w : Fin k → ℝ, w ∈ U → ∑ v ∈ S, D v * F (w v) = 0) {v : Fin k} (hv : v ∈ S) :
    D v = 0 := by
  obtain ⟨V, hVU, hVo, hwV⟩ := mem_nhds_iff.mp hU
  have hc : Continuous fun w : Fin k → ℝ => ∑ v ∈ S, D v * F (w v) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hF.comp (continuous_apply i))
  have heq : Set.EqOn (fun w : Fin k → ℝ => ∑ v ∈ S, D v * F (w v)) (fun _ => 0) V :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' hVo.measurableSet).mpr (h.mono fun w hw hwv => hw (hVU hwv))) hVo
      hc.continuousOn continuousOn_const
  have hup : Continuous fun x => Function.update w₀ v x := continuous_const.update v continuous_id
  have hs : {x | Function.update w₀ v x ∈ V} ∈ 𝓝 (w₀ v) :=
    hup.continuousAt (hVo.mem_nhds (by rwa [Function.update_eq_self]))
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨x, hx, hne⟩ := hn (max a 0) (min b 1) (le_max_right _ _)
    ((max_lt hab.1 (h0 v).1).trans (lt_min hab.2 (h0 v).2)) (min_le_right _ _) (F (w₀ v))
  have h1 : Function.update w₀ v x ∈ V :=
    hsub ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have e1 := heq h1
  have e2 := heq hwV
  simp only at e1 e2
  rw [← add_sum_erase _ _ hv] at e1 e2
  rw [Function.update_self, sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (ne_of_mem_erase hi)]] at e1
  have e3 : D v * (F x - F (w₀ v)) = 0 := by linear_combination e1 - e2
  exact (mul_eq_zero.mp e3).resolve_right (sub_ne_zero.mpr hne)

lemma BM_sum {ι : Type*} (S : Finset ι) {G : ι → (Fin k → ℝ) → ℂ} (hG : ∀ i, BM (G i)) :
    BM fun w => ∑ i ∈ S, G i w := by
  choose hm B hB using hG
  exact ⟨Finset.measurable_fun_sum S fun i _ => hm i, ∑ i ∈ S, B i, fun w hw =>
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => hB i w hw)⟩

lemma prod_off (q : Fin k) (α : Fin k → ℤ) (w : Fin k → ℝ) :
    ∏ i, ch (α i) (w i) = ch (α q) (w q) * ∏ i ∈ univ \ {q}, ch (α i) (w i) := by
  rw [← mul_prod_erase univ _ (mem_univ q)]
  congr 2
  ext i; simp

lemma BM_prod (S : Finset (Fin k)) (α : Fin k → ℤ) :
    BM fun w : Fin k → ℝ => ∏ i ∈ S, ch (α i) (w i) :=
  BM.of_continuous (continuous_finsetProd _ fun i _ => (continuous_ch _).comp (continuous_apply i))

lemma prod_upd (q : Fin k) (α : Fin k → ℤ) (w : Fin k → ℝ) (t : ℝ) :
    ∏ i ∈ univ \ {q}, ch (α i) (Function.update w q t i) = ∏ i ∈ univ \ {q}, ch (α i) (w i) :=
  prod_congr rfl fun i hi => by rw [Function.update_of_ne (by simpa using hi)]

/-- Integrals of a function that does not depend on the letter `q`. -/
lemma int_zero_of_off {G : (Fin k → ℝ) → ℂ} (hG : BM G) {q : Fin k}
    (hoff : ∀ w t, G (Function.update w q t) = G w) {α : Fin k → ℤ} (hα : α q ≠ 0) :
    ∫ w in cube k, G w * ∏ i, ch (α i) (w i) = 0 := by
  rw [integral_cube_update q (hG.mul (BM_prod univ α)).integrableOn]
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  have e1 : ∀ t, G (Function.update w q t) * ∏ i, ch (α i) (Function.update w q t i) =
      G w * (∏ i ∈ univ \ {q}, ch (α i) (w i)) * ch (α q) t := fun t => by
    rw [hoff, prod_off q, prod_upd, Function.update_self]; ring
  simp only [e1]
  rw [integral_const_mul, integral_ch, if_neg hα, mul_zero]

/-- The order-preserving map to the open interval. -/
lemma sig_mem (w : Fin k → ℝ) : ∀ i, Real.sigmoid (w i) ∈ Set.Ioo (0 : ℝ) 1 := fun _ =>
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

lemma open_cube_nhds {w₀ : Fin k → ℝ} (h0 : ∀ i, w₀ i ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 w₀, w ∈ cube k := by
  have : ∀ᶠ w in 𝓝 w₀, ∀ i, w i ∈ Set.Ioo (0 : ℝ) 1 := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (h0 i))
  exact this.mono fun w hw => mem_cube.mpr fun i => Set.Ioo_subset_Icc_self (hw i)

lemma nlc_ch : Nlc (ch 1) := by
  intro a b _ hab _ z
  by_contra hcon
  push Not at hcon
  have hx : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have h1 : ch 1 =ᶠ[𝓝 ((a + b) / 2)] fun _ => z :=
    (isOpen_Ioo.mem_nhds hx |> fun h => Filter.eventually_of_mem h hcon)
  have h2 := h1.deriv_eq
  rw [(hasDerivAt_ch 1 _).deriv, deriv_const] at h2
  have h3 : ch 1 ((a + b) / 2) ≠ 0 := Complex.exp_ne_zero _
  simp [h3, Real.pi_ne_zero] at h2

end

open private Tc_deriv_gen from Proofs.LehmerDen_Jump

/-- The jump of `c` when the letter `q` crosses the letter `v` depends only on the order of the
letters other than `q` and `q'`. -/
theorem jump_indep {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ} {q q' : Fin k}
    (hq : q ∈ lastS k 2) (hq' : q' ∈ lastS k 2) (hqq : q ≠ q')
    (h : ∀ b : Fin k → ℤ, b q' ≠ 0 → mrgD 2 c (fun i => ch (b i)) q 1 = 0) {v : Fin k}
    (hv : v ∉ lastS k 2) {w w' : Fin k → ℝ} (hw : Function.Injective w)
    (hw' : Function.Injective w') (hww : ∀ i, i ≠ q → i ≠ q' → w i = w' i) :
    c (ordAdj v q (-1) w) - c (ordAdj v q 1 w) = c (ordAdj v q (-1) w') - c (ordAdj v q 1 w') := by
  have hS : ∀ v ∈ univ \ lastS k 2, v ≠ q ∧ v ≠ q' := fun v hv =>
    ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hq), fun h => (mem_sdiff.mp hv).2 (h ▸ hq')⟩
  set S := univ \ lastS k 2 with hSd
  let K : (Fin k → ℝ) → ℂ := fun w => ∑ v ∈ S, jmp c v q w * ch 1 (w v)
  let A : (Fin k → ℝ) → ℂ := fun w => ∫ t in Set.Icc (0 : ℝ) 1, K (Function.update w q' t)
  have hJ : ∀ v, BM fun w => jmp c v q w := fun v => (BM_ordAdj c v q 1).sub (BM_ordAdj c v q (-1))
  have hK : BM K := BM_sum S fun v => (hJ v).mul (BM_ch 1 v)
  have hA : BM A := by
    obtain ⟨hm, B, hB⟩ := hK
    refine ⟨?_, B, fun w hw => ?_⟩
    · have h1 : Measurable fun z : (Fin k → ℝ) × ℝ => K (Function.update z.1 q' z.2) :=
        hm.comp measurable_update'
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    · exact (norm_setIntegral_le_of_norm_le_const (C := B) (by simp) fun t ht =>
        hB _ (update_mem_cube hw q' ht)).trans (by simp)
  have hKoff : ∀ w w' : Fin k → ℝ, (∀ i, i ≠ q → w i = w' i) → K w = K w' := fun w w' hww =>
    sum_congr rfl fun v hv => by rw [jmp_congr (hS v hv).1 hww, hww v (hS v hv).1]
  have hAoff : ∀ w w' : Fin k → ℝ, (∀ i, i ≠ q → i ≠ q' → w i = w' i) → A w = A w' :=
    fun w w' hww => integral_congr_ae (Eventually.of_forall fun t => hKoff _ _ fun i hi => by
      by_cases h : i = q'
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h, hww i hi h])
  -- the coefficients of `K` with a nonzero frequency of `q'` vanish
  have hK0 : ∀ α : Fin k → ℤ, α q = 0 → α q' ≠ 0 →
      ∫ w in cube k, K w * ∏ i, ch (α i) (w i) = 0 := by
    intro α h0 h1
    have h2 := h α h1
    have h3 : ∀ v ∈ S, Mg c v q (fun x => ch (α v) x * ch 1 x) (fun i => ch (α i)) =
        -∫ w in cube k, jmp c v q w * ch 1 (w v) * ∏ i, ch (α i) (w i) := by
      intro v hv
      rw [Mg, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have h4 : ch 0 (w q) = 1 := by simp [ch]
      simp only
      rw [prod_off q, h0, h4, prod_split (hS v hv).1 fun i => ch (α i) (w i), jmp]
      ring
    rw [mrgD, sum_congr rfl h3, sum_neg_distrib, neg_eq_zero, ← integral_finsetSum _ fun v _ =>
      (((hJ v).mul (BM_ch 1 v)).mul (BM_prod univ α)).integrableOn] at h2
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [K, sum_mul])
  have hae : ∀ᵐ w ∂(volume.restrict (cube k)), K w - A w = 0 := by
    refine cube_uniq (hK.sub hA) fun α => ?_
    by_cases h0 : α q = 0
    · have e1 : ∫ w in cube k, (K w - A w) * ∏ i, ch (α i) (w i) =
          (∫ w in cube k, K w * ∏ i, ch (α i) (w i)) - ∫ w in cube k, A w * ∏ i, ch (α i) (w i) := by
        rw [← integral_sub (hK.mul (BM_prod univ α)).integrableOn
          (hA.mul (BM_prod univ α)).integrableOn]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp only [sub_mul])
      rw [e1]
      by_cases h1 : α q' = 0
      · rw [sub_eq_zero, integral_cube_update q' (hK.mul (BM_prod univ α)).integrableOn]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        have h4 : ∀ x, ch 0 x = 1 := fun x => by simp [ch]
        have e2 : ∀ t, ∏ i, ch (α i) (Function.update w q' t i) = ∏ i, ch (α i) (w i) := fun t => by
          rw [prod_off q', prod_off q' α w, prod_upd, h1, h4, h4]
        simp only [e2]
        exact integral_mul_const _ _
      · rw [hK0 α h0 h1, int_zero_of_off hA (q := q') (fun w t => hAoff _ _ fun i _ hi =>
          Function.update_of_ne hi _ _) h1, sub_zero]
    · refine int_zero_of_off (hK.sub hA) (q := q) (fun w t => ?_) h0
      rw [hKoff _ w fun i hi => Function.update_of_ne hi _ _,
        hAoff _ w fun i hi _ => Function.update_of_ne hi _ _]
  have hae' := (ae_restrict_iff' (measurableSet_cube k)).mp hae
  -- two points of the open cube
  set z : Fin k → ℝ := fun i => Real.sigmoid (w i) with hz
  set z' : Fin k → ℝ := fun i => Real.sigmoid (w' i) with hz'
  have hzi : Function.Injective z := Real.sigmoid_strictMono.injective.comp hw
  have hzi' : Function.Injective z' := Real.sigmoid_strictMono.injective.comp hw'
  let a : Fin k → ℝ := z' - z
  have ha : ∀ i, i ≠ q → i ≠ q' → a i = 0 := fun i h1 h2 => by
    simp only [a, Pi.sub_apply, hz, hz', hww i h1 h2, sub_self]
  have hae2 : ∀ᵐ x : Fin k → ℝ, x + a ∈ cube k → K (x + a) - A (x + a) = 0 :=
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hae'
  have hza : z + a = z' := by simp [a]
  have hsh : Tendsto (fun x : Fin k → ℝ => x + a) (𝓝 z) (𝓝 z') := by
    have h1 : Continuous fun x : Fin k → ℝ => x + a := continuous_id.add continuous_const
    have h2 := h1.tendsto z
    rwa [hza] at h2
  have hU : {x : Fin k → ℝ | (∀ i j, x i < x j ↔ z i < z j) ∧ x ∈ cube k ∧
      (∀ i j, (x + a) i < (x + a) j ↔ z' i < z' j) ∧ x + a ∈ cube k} ∈ 𝓝 z :=
    (nhds_order hzi).and ((open_cube_nhds (sig_mem w)).and
      ((hsh.eventually (nhds_order hzi')).and (hsh.eventually (open_cube_nhds (sig_mem w')))))
  have h1 := coeff_zero (S := S) (D := fun v => jmp c v q z - jmp c v q z') (continuous_ch 1)
    nlc_ch (sig_mem w) hU (by
      filter_upwards [hae', hae2] with x h1 h2 hx
      obtain ⟨o1, m1, o2, m2⟩ := hx
      have e1 : K x = ∑ v ∈ S, jmp c v q z * ch 1 (x v) :=
        sum_congr rfl fun v _ => by rw [jmp_ord o1]
      have e2 : K (x + a) = ∑ v ∈ S, jmp c v q z' * ch 1 (x v) :=
        sum_congr rfl fun v hv => by
          rw [jmp_ord o2, Pi.add_apply, ha v (hS v hv).1 (hS v hv).2, add_zero]
      have e3 : A (x + a) = A x := hAoff _ _ fun i h3 h4 => by
        rw [Pi.add_apply, ha i h3 h4, add_zero]
      simp only [sub_mul, sum_sub_distrib]
      rw [← e1, ← e2]
      linear_combination h1 m1 - h2 m2 - e3) (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
  have o : ∀ {x : Fin k → ℝ}, jmp c v q (fun i => Real.sigmoid (x i)) = jmp c v q x :=
    jmp_ord fun i j => Real.sigmoid_strictMono.lt_iff_lt
  have h2 : jmp c v q w = jmp c v q w' := by
    rw [← o (x := w), ← o (x := w')]
    exact sub_eq_zero.mp h1
  unfold jmp at h2
  linear_combination -h2

/-- A coefficient vector whose integrals vanish for one density of the last letter and all
characters of the other letters does not depend on the last letter. -/
theorem last_indep {m : ℕ} {c : Equiv.Perm (Fin (m + 1)) → ℂ} {H : ℝ → ℂ} (hH : ContDiff ℝ 1 H)
    (h01 : H 0 = H 1) (hn : Nlc H)
    (h : ∀ L : Fin m → ℤ,
      Tc c (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (L i)) fun x => -deriv H x) = 0)
    {w w' : Fin (m + 1) → ℝ} (hw : Function.Injective w) (hw' : Function.Injective w')
    (hww : ∀ i : Fin m, w i.castSucc = w' i.castSucc) : c (ordOf w) = c (ordOf w') := by
  set q := Fin.last m with hq
  let F : ℝ → ℂ := fun x => H x - H 1
  let K : (Fin (m + 1) → ℝ) → ℂ := fun w => ∑ v ∈ univ \ {q}, jmp c v q w * F (w v)
  have hFc : Continuous F := hH.continuous.sub continuous_const
  have hJ : ∀ v, BM fun w => jmp c v q w * F (w v) := fun v =>
    ((BM_ordAdj c v q 1).sub (BM_ordAdj c v q (-1))).mul
      (BM.of_continuous (hFc.comp (continuous_apply v)))
  have hK : BM K := BM_sum _ hJ
  have hae : ∀ᵐ w ∂(volume.restrict (cube (m + 1))), K w = 0 := by
    refine cube_uniq hK fun α => ?_
    by_cases h0 : α q = 0
    · have h1 := h fun i => α i.castSucc
      have e1 : (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i : Fin m => ch (α i.castSucc))
          fun x => -deriv H x) = Function.update (fun i => ch (α i)) q fun x => -deriv H x := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, hq, Function.update_self]
        · rw [Fin.snoc_castSucc, hq, Function.update_of_ne (Fin.castSucc_lt_last i).ne]
      rw [e1, Tc_deriv_gen c q hH _ fun i => continuous_ch _, h01, sub_self, zero_mul, zero_add] at h1
      have h2 : ∑ v ∈ univ \ {q}, ∫ w in cube (m + 1), jmp c v q w * F (w v) *
          ∏ i ∈ univ \ {q}, ch (α i) (w i) = 0 := h1
      rw [← integral_finsetSum _ fun v _ => ((hJ v).mul (BM_prod _ α)).integrableOn] at h2
      rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have h4 : ch 0 (w q) = 1 := by simp [ch]
      simp only [K, sum_mul]
      rw [prod_off q, h0, h4, one_mul]
    · refine int_zero_of_off hK (q := q) (fun w t => sum_congr rfl fun v hv => ?_) h0
      have hv' : v ≠ q := by simpa using hv
      rw [jmp_congr hv' fun i hi => Function.update_of_ne hi _ _, Function.update_of_ne hv']
  have hae' := (ae_restrict_iff' (measurableSet_cube (m + 1))).mp hae
  have hnF : Nlc F := fun a b h1 h2 h3 z => by
    obtain ⟨x, hx, hne⟩ := hn a b h1 h2 h3 (z + H 1)
    exact ⟨x, hx, fun he => hne (sub_eq_iff_eq_add.mp he)⟩
  have hz : ∀ v ≠ q, ∀ x : Fin (m + 1) → ℝ, Function.Injective x → jmp c v q x = 0 := by
    intro v hv x hx
    rw [← jmp_ord (w := fun i => Real.sigmoid (x i)) fun i j => Real.sigmoid_strictMono.lt_iff_lt]
    refine coeff_zero (S := univ \ {q}) (D := fun v => jmp c v q fun i => Real.sigmoid (x i)) hFc
      hnF (sig_mem x) ((nhds_order (Real.sigmoid_strictMono.injective.comp hx)).and
        (open_cube_nhds (sig_mem x))) ?_ (by simpa using hv)
    filter_upwards [hae'] with y h1 hy
    rw [← h1 hy.2]
    exact sum_congr rfl fun v _ => by
      rw [jmp_ord (w := y) hy.1]; rfl
  have hb : ∀ x : Fin (m + 1) → ℝ, Function.Injective x → c (ordOf x) = botC c q x := fun x hx => by
    rw [step_repr c q hx, sum_eq_zero, add_zero]
    intro v hv
    have := hz v (by simpa using hv) x hx
    unfold jmp at this
    rw [this, zero_mul]
  rw [hb w hw, hb w' hw']
  refine botC_congr fun i hi => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  exact hww j

end LehmerLim
