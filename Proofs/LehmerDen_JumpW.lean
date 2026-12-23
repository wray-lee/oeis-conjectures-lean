import Proofs.LehmerDen_Vol

/-!
# The jump of the symmetric integral at a level

Two elements with opposite high frequencies are placed at the level `y` and immediately below it.
After multiplication by `2 π i M` the symmetric integral tends to the functional `NN`.
-/

open Finset MeasureTheory Filter Topology
open scoped ContDiff

namespace LehmerLim

variable {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ)

private lemma update_comp_perm {β : Type*} (χ : Fin k → β) (σ : Equiv.Perm (Fin k)) (p : Fin k)
    (φ : β) : Function.update χ p φ ∘ σ = Function.update (χ ∘ σ) (σ.symm p) φ :=
  Function.update_comp_equiv χ σ p φ

/-- The two frequencies act on different letters. -/
lemma tendsto_two (σ : Equiv.Perm (Fin k)) {p q : Fin k} (hpq : p ≠ q) (a0 : ℤ) {M : ℕ → ℤ}
    (hM : Tendsto (fun n => |M n|) atTop atTop) {χ : Fin k → ℝ → ℂ} (hχ : ∀ u, ContDiff ℝ ∞ (χ u)) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      Tc c ((Function.update (Function.update χ p (opA (M n) (χ p))) q
        (opA (a0 - M n) (χ q))) ∘ σ)) atTop
      (𝓝 (Mg c (σ.symm p) (σ.symm q) (fun x => χ p x * χ q x * ch a0 x) (χ ∘ σ))) := by
  have h1 : ∀ u, ContDiff ℝ 1 (χ u) := fun u => (hχ u).of_le (by simp)
  have h2 : ∀ u, ContDiff ℝ 1 (deriv (χ u)) := fun u => (deriv_smooth (hχ u)).of_le (by simp)
  have T := tendsto_pair_gen c a0 (p := σ.symm p) (q := σ.symm q)
    (fun h => hpq (σ.symm.injective h)) (h1 p).neg (h2 p).neg (h2 p) (h1 q).neg (h2 q).neg (h2 q)
    (χ ∘ σ) (fun i => h1 _) hM
  have e : (fun x => -χ p x * -χ q x * ch a0 x) = fun x => χ p x * χ q x * ch a0 x := by
    funext x; simp
  rw [e] at T
  refine T.congr' ?_
  filter_upwards [eventually_ne hM, eventually_ne (tendsto_abs_sub a0 hM)] with n hn hn'
  congr 1
  rw [update_comp_perm, update_comp_perm, Bc]
  congr 2
  · congr 1
    funext x
    rw [opA_eq hn (hχ p)]
    ring
  · funext x
    rw [opA_eq hn' (hχ q)]
    ring

/-- The two frequencies act on the same letter. -/
lemma tendsto_one (σ : Equiv.Perm (Fin k)) (v : Fin k) (a0 : ℤ) {M : ℕ → ℤ}
    (hM : Tendsto (fun n => |M n|) atTop atTop) {χ : Fin k → ℝ → ℂ} (hχ : ∀ u, ContDiff ℝ ∞ (χ u)) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      Tc c (Function.update χ v (opA (M n) (opA (a0 - M n) (χ v))) ∘ σ)) atTop
      (𝓝 (∑ u ∈ univ \ {v}, -Mg c (σ.symm u) (σ.symm v)
        (fun x => χ u x * χ v x * ch a0 x) (χ ∘ σ))) := by
  have h1 : ∀ u, ContDiff ℝ 1 (χ u) := fun u => (hχ u).of_le (by simp)
  have h2 : ∀ u, ContDiff ℝ 1 (deriv (χ u)) := fun u => (deriv_smooth (hχ u)).of_le (by simp)
  have T := tendsto_own_gen c a0 (σ.symm v) (h1 v).neg (h2 v).neg (h2 v) (χ ∘ σ) (fun i => h1 _) hM
  have e : ∑ w ∈ univ \ {σ.symm v}, Mg c w (σ.symm v)
        (fun x => -χ v x * (χ ∘ σ) w x * ch a0 x) (χ ∘ σ) =
      ∑ u ∈ univ \ {v}, -Mg c (σ.symm u) (σ.symm v)
        (fun x => χ u x * χ v x * ch a0 x) (χ ∘ σ) := by
    refine sum_equiv σ (fun w => ?_) fun w _ => ?_
    · simp [Equiv.eq_symm_apply]
    · have hc : ∀ u, Continuous (χ u) := fun u => (h1 u).continuous
      have hg : Continuous fun x => χ (σ w) x * χ v x * ch a0 x :=
        ((hc _).mul (hc v)).mul (continuous_ch a0)
      have := Mg_lin c w (σ.symm v) (χ ∘ σ) (fun i => hc _) (-1) 0 hg hg
      rw [zero_mul, add_zero, neg_one_mul] at this
      rw [Equiv.symm_apply_apply, ← this]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring
  rw [e] at T
  refine T.congr' ?_
  filter_upwards [eventually_ne (tendsto_abs_sub a0 hM)] with n hn'
  congr 1
  rw [update_comp_perm]
  congr 3
  funext x
  rw [opA_eq hn' (hχ v)]
  ring

/-- The position function of the letter at the level `y` or to its left. -/
noncomputable def aTop (z : ℕ → ℝ) (y : ℝ) (a : ℕ) (J J' : List ℕ) (x : ℝ) : ℂ :=
  aM z J (a :: J') x - (y : ℂ)⁻¹ * aM z J J' x

/-- The limit functional for given lists of left and right elements. -/
noncomputable def NN (z : ℕ → ℝ) (ξ : ℕ → ℤ) (N : ℕ) (y : ℝ) (a b : ℕ) (a0 : ℤ)
    (JL JR : Fin k → List ℕ) : ℂ :=
  ∑ q : Fin k, ∑ p ∈ univ \ {q}, ∑ σ : Equiv.Perm (Fin k),
    VV (nu N) (posJ z y b) 2 (Function.update (Function.update (fun u => aM z (JL u) (JR u)) p
      (aTop z y a (JL p) (JR p))) q (aM z (JL q) (b :: JR q))) σ *
    Mg c (σ.symm p) (σ.symm q) (fun x => chiM ξ (JL p) (JR p) x * chiM ξ (JL q) (JR q) x * ch a0 x)
      (fun i => chiM ξ (JL (σ i)) (JR (σ i)))

lemma chiR_congr {ξ ξ' : ℕ → ℤ} : ∀ J : List ℕ, (∀ i ∈ J, ξ i = ξ' i) → chiR ξ J = chiR ξ' J
  | [], _ => rfl
  | i :: J, h => by
    rw [chiR, chiR, h i List.mem_cons_self,
      chiR_congr J fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- The positions with the element `b` at `s`. -/
noncomputable def zU (z : ℕ → ℝ) (b : ℕ) (s : ℝ) : ℕ → ℝ := Function.update z b s

/-- The frequencies with `m` at `a` and `a0 - m` at `b`. -/
def xU (ξ : ℕ → ℤ) (a b : ℕ) (a0 m : ℤ) : ℕ → ℤ :=
  Function.update (Function.update ξ a m) b (a0 - m)

/-- The assignment with `a` joined to the letter `p` and `b` joined to the letter `q`. -/
def Jab (a b : ℕ) (p q : Fin k) (JR : Fin k → List ℕ) : Fin k → List ℕ :=
  Function.update (Function.update JR q (b :: JR q)) p
    (a :: Function.update JR q (b :: JR q) p)

section

variable {z : ℕ → ℝ} {ξ : ℕ → ℤ} {N a b : ℕ} {y : ℝ} {t : ℕ → ℝ} {a0 : ℤ} {M : ℕ → ℤ}
  {JL JR : Fin k → List ℕ}

/-- The hypotheses on the two moving elements and the other elements. -/
structure JumpData (z : ℕ → ℝ) (a b : ℕ) (y : ℝ) (t : ℕ → ℝ) (JL JR : Fin k → List ℕ) : Prop where
  hy : 0 < y
  hy1 : y < 1
  hab : a ≠ b
  hza : z a = y
  hzb : z b = y
  ht : Tendsto t atTop (𝓝 y)
  hty : ∀ m, t m < y
  aL : ∀ u, a ∉ JL u
  bL : ∀ u, b ∉ JL u
  aR : ∀ u, a ∉ JR u
  bR : ∀ u, b ∉ JR u
  lt : ∀ u, ∀ j ∈ JR u, z j < y

lemma chiM_xU (h : JumpData z a b y t JL JR) (m : ℤ) (u : Fin k) :
    chiM (xU ξ a b a0 m) (JL u) (JR u) = chiM ξ (JL u) (JR u) := by
  have key : ∀ J : List ℕ, a ∉ J → b ∉ J → chiR (xU ξ a b a0 m) J = chiR ξ J := fun J ha hb =>
    chiR_congr J fun i hi => by
      have h1 : i ≠ b := fun he => hb (by rw [← he]; exact hi)
      have h2 : i ≠ a := fun he => ha (by rw [← he]; exact hi)
      rw [xU, Function.update_of_ne h1, Function.update_of_ne h2]
  unfold chiM
  rw [key _ (h.aR u) (h.bR u), key _ (h.aL u) (h.bL u)]

lemma xU_a (h : a ≠ b) (m : ℤ) : xU ξ a b a0 m a = m := by
  rw [xU, Function.update_of_ne h, Function.update_self]

lemma xU_b (m : ℤ) : xU ξ a b a0 m b = a0 - m := by
  rw [xU, Function.update_self]

lemma tendsto_VV_jump (h : JumpData z a b y t JL JR) {A : ℕ → Fin k → ℝ → ℂ} {A' : Fin k → ℝ → ℂ}
    (hm : ∀ m u, BP (A m u))
    (hlim : ∀ u, ∀ x ∈ Gz N, Tendsto (fun m => A m u x) atTop (𝓝 (A' u x)))
    {B : Fin k → ℝ} (hB : ∀ᶠ m in atTop, ∀ u x, ‖A m u x‖ ≤ B u) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun m => VV (nu N) (posz (zU z b (t m))) 1 (A m) σ) atTop
      (𝓝 (VV (nu N) (posJ z y b) 2 A' σ)) :=
  tendsto_VV (nu N) (fun m => measurable_posz _) (fun m u => (hm m u).1) (ae_nu N)
    (fun _ hx _ hx' => jump_lt h.ht h.hty hx hx') (fun _ hx => jump_cut h.hy1 h.ht h.hty hx)
    hlim hB σ

/-- The uniform bounds for the position functions. -/
noncomputable def Cb (z : ℕ → ℝ) (y : ℝ) (i : ℕ) : ℝ := ‖(z i : ℂ)⁻¹‖ + 2 / y + 1

lemma one_le_Cb (hy : 0 < y) (i : ℕ) : 1 ≤ Cb z y i := by
  unfold Cb
  have h1 := norm_nonneg (z i : ℂ)⁻¹
  have h2 : 0 ≤ 2 / y := by positivity
  linarith

lemma eventually_Cb (h : JumpData z a b y t JL JR) :
    ∀ᶠ m in atTop, ∀ i, ‖((zU z b (t m) i : ℝ) : ℂ)⁻¹‖ + 1 ≤ Cb z y i := by
  have hy := h.hy
  filter_upwards [h.ht.eventually (lt_mem_nhds (show y / 2 < y by linarith))] with m hm i
  unfold Cb zU
  rcases eq_or_ne i b with rfl | hi
  · rw [Function.update_self, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : (t m)⁻¹ ≤ 2 / y := by
      rw [show 2 / y = (y / 2)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by linarith) hm.le
    have := norm_nonneg (z i : ℂ)⁻¹
    linarith
  · rw [Function.update_of_ne hi]
    have : 0 ≤ 2 / y := by positivity
    linarith

lemma chiM_nil (J : List ℕ) : chiM ξ [] J = chiR ξ J := if_pos rfl

lemma aM_nil (J : List ℕ) : aM z [] J = LehmerLim.aR z J := if_pos rfl

lemma dfunOf_self (χ : Fin k → ℝ → ℂ) : dfunOf k c k χ = Tc c χ := dif_pos rfl

/-- The two elements join different letters. -/
lemma tendsto_term_two (h : JumpData z a b y t JL JR) (hM : Tendsto (fun n => |M n|) atTop atTop)
    {p q : Fin k} (hpq : p ≠ q) :
    Tendsto (fun m => (2 * Real.pi * Complex.I * M m : ℂ) *
      SS (nu N) (posz (zU z b (t m))) 1 (dfunOf k c)
        (fun u => aM (zU z b (t m)) (JL u) (Jab a b p q JR u))
        (fun u => chiM (xU ξ a b a0 (M m)) (JL u) (Jab a b p q JR u))) atTop
      (𝓝 (∑ σ : Equiv.Perm (Fin k),
        VV (nu N) (posJ z y b) 2 (Function.update (Function.update (fun u => aM z (JL u) (JR u)) p
          (aM z (JL p) (a :: JR p))) q (aM z (JL q) (b :: JR q))) σ *
        Mg c (σ.symm p) (σ.symm q)
          (fun x => chiM ξ (JL p) (JR p) x * chiM ξ (JL q) (JR q) x * ch a0 x)
          (fun i => chiM ξ (JL (σ i)) (JR (σ i))))) := by
  have hJ : ∀ u, Jab a b p q JR u = if u = p then a :: JR p else if u = q then b :: JR q else
      JR u := by
    intro u
    unfold Jab
    rcases eq_or_ne u p with rfl | hu
    · simp [hpq]
    · rcases eq_or_ne u q with rfl | hu' <;> simp [*]
  by_cases hp : JL p = []
  swap
  · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun m => ?_) |>.trans_eq
      ?_
    · rw [SS_zero_slot 1 _ _ p fun x => by simp [hJ, aM, hp], mul_zero]
    · congr 1
      refine (sum_eq_zero fun σ _ => ?_).symm
      rw [VV_zero_slot _ _ p fun x => by simp [hpq, aM, hp], zero_mul]
  by_cases hq : JL q = []
  swap
  · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun m => ?_) |>.trans_eq
      ?_
    · rw [SS_zero_slot 1 _ _ q fun x => by simp [hJ, aM, hq, hpq.symm], mul_zero]
    · congr 1
      refine (sum_eq_zero fun σ _ => ?_).symm
      rw [VV_zero_slot _ _ q fun x => by simp [aM, hq], zero_mul]
  have hBP := fun m u => BP_aM (zU z b (t m)) (JL u) (Jab a b p q JR u)
  have hχ : ∀ m, (fun u => chiM (xU ξ a b a0 (M m)) (JL u) (Jab a b p q JR u)) =
      Function.update (Function.update (fun u => chiM ξ (JL u) (JR u)) p
        (opA (M m) (chiM ξ (JL p) (JR p)))) q (opA (a0 - M m) (chiM ξ (JL q) (JR q))) := by
    intro m
    funext u
    have h1 := chiM_xU (ξ := ξ) (a0 := a0) h (M m) p
    have h2 := chiM_xU (ξ := ξ) (a0 := a0) h (M m) q
    rw [hp, chiM_nil, chiM_nil] at h1
    rw [hq, chiM_nil, chiM_nil] at h2
    rw [hJ u]
    rcases eq_or_ne u q with rfl | hu
    · rw [if_neg hpq.symm, if_pos rfl, Function.update_self, hq, chiM_nil, chiM_nil, chiR, h2, xU_b]
    · rw [Function.update_of_ne hu]
      rcases eq_or_ne u p with rfl | hu'
      · rw [if_pos rfl, Function.update_self, hp, chiM_nil, chiM_nil, chiR, h1, xU_a h.hab]
      · rw [if_neg hu', if_neg hu, Function.update_of_ne hu', chiM_xU h]
  have hV : ∀ σ : Equiv.Perm (Fin k), Tendsto (fun m => VV (nu N) (posz (zU z b (t m))) 1
      (fun u => aM (zU z b (t m)) (JL u) (Jab a b p q JR u)) σ) atTop
      (𝓝 (VV (nu N) (posJ z y b) 2 (Function.update (Function.update (fun u => aM z (JL u) (JR u)) p
          (aM z (JL p) (a :: JR p))) q (aM z (JL q) (b :: JR q))) σ)) := by
    refine fun σ => tendsto_VV_jump h hBP (fun u x hx => ?_)
      ((eventually_Cb h).mono fun m hm u x => aM_bound (one_le_Cb h.hy) (fun i _ => hm i) (fun i _ => hm i) x) σ
    simp only [hJ u]
    rcases eq_or_ne u q with rfl | hu
    · rw [if_neg hpq.symm, if_pos rfl, Function.update_self]
      exact tendsto_aM_b h.hy h.hzb h.ht h.hty hx (h.bR u)
    · rw [Function.update_of_ne hu]
      rcases eq_or_ne u p with rfl | hu'
      · rw [if_pos rfl, Function.update_self]
        refine tendsto_const_nhds.congr fun m => (aM_update (t m) hx (h.bL u) ?_).symm
        simp [h.hab.symm, h.bR u]
      · rw [if_neg hu', if_neg hu, Function.update_of_ne hu']
        exact tendsto_const_nhds.congr fun m => (aM_update (t m) hx (h.bL u) (h.bR u)).symm
  refine (tendsto_finsetSum univ fun σ _ => (hV σ).mul (tendsto_two c σ hpq a0 hM
    (χ := fun u => chiM ξ (JL u) (JR u)) fun u => chiM_smooth ξ _ _)).congr fun m => ?_
  rw [SS_eq_VV (nu N) (measurable_posz _) 1 _ (hBP m), hχ m, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [dfunOf_self]
  ring

/-- The two elements join the same letter. -/
lemma tendsto_term_one (h : JumpData z a b y t JL JR) (hM : Tendsto (fun n => |M n|) atTop atTop)
    (q : Fin k) :
    Tendsto (fun m => (2 * Real.pi * Complex.I * M m : ℂ) *
      SS (nu N) (posz (zU z b (t m))) 1 (dfunOf k c)
        (fun u => aM (zU z b (t m)) (JL u) (Jab a b q q JR u))
        (fun u => chiM (xU ξ a b a0 (M m)) (JL u) (Jab a b q q JR u))) atTop
      (𝓝 (∑ σ : Equiv.Perm (Fin k), (y : ℂ)⁻¹ *
        VV (nu N) (posJ z y b) 2 (Function.update (fun u => aM z (JL u) (JR u)) q
          (aM z (JL q) (b :: JR q))) σ *
        ∑ p ∈ univ \ {q}, -Mg c (σ.symm p) (σ.symm q)
          (fun x => chiM ξ (JL p) (JR p) x * chiM ξ (JL q) (JR q) x * ch a0 x)
          (fun i => chiM ξ (JL (σ i)) (JR (σ i))))) := by
  have hJ : ∀ u, Jab a b q q JR u = if u = q then a :: b :: JR q else JR u := by
    intro u
    unfold Jab
    rcases eq_or_ne u q with rfl | hu <;> simp [*]
  by_cases hq : JL q = []
  swap
  · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun m => ?_) |>.trans_eq
      ?_
    · rw [SS_zero_slot 1 _ _ q fun x => by simp [hJ, aM, hq], mul_zero]
    · congr 1
      refine (sum_eq_zero fun σ _ => ?_).symm
      rw [VV_zero_slot _ _ q fun x => by simp [aM, hq], mul_zero, zero_mul]
  have hχ : ∀ m, (fun u => chiM (xU ξ a b a0 (M m)) (JL u) (Jab a b q q JR u)) =
      Function.update (fun u => chiM ξ (JL u) (JR u)) q
        (opA (M m) (opA (a0 - M m) (chiM ξ (JL q) (JR q)))) := by
    intro m
    funext u
    have h2 := chiM_xU (ξ := ξ) (a0 := a0) h (M m) q
    rw [hq, chiM_nil, chiM_nil] at h2
    rw [hJ u]
    rcases eq_or_ne u q with rfl | hu
    · rw [if_pos rfl, Function.update_self, hq, chiM_nil, chiM_nil, chiR, chiR, h2, xU_b,
        xU_a h.hab]
    · rw [if_neg hu, Function.update_of_ne hu, chiM_xU h]
  let A : ℕ → Fin k → ℝ → ℂ := fun m => Function.update
    (fun u => aM (zU z b (t m)) (JL u) (JR u)) q (aM (zU z b (t m)) (JL q) (b :: JR q))
  have hBP : ∀ m u, BP (A m u) := by
    intro m u
    simp only [A]
    rcases eq_or_ne u q with rfl | hu
    · rw [Function.update_self]; exact BP_aM _ _ _
    · rw [Function.update_of_ne hu]; exact BP_aM _ _ _
  have hA : ∀ m, (fun u => aM (zU z b (t m)) (JL u) (Jab a b q q JR u)) =
      Function.update (A m) q fun x => (y : ℂ)⁻¹ * A m q x := by
    intro m
    funext u
    rw [hJ u]
    rcases eq_or_ne u q with rfl | hu
    · rw [if_pos rfl, Function.update_self]
      funext x
      simp only [A, Function.update_self, hq, aM_nil]
      have hz : zU z b (t m) a = y := by rw [zU, Function.update_of_ne h.hab, h.hza]
      have e : LehmerLim.aR (zU z b (t m)) (a :: b :: JR u) x = ((zU z b (t m) a : ℝ) : ℂ)⁻¹ *
          (if posz (zU z b (t m)) x < zU z b (t m) a then
            LehmerLim.aR (zU z b (t m)) (b :: JR u) x else 0) -
          if b :: JR u = [] ∧ x = lam a then 1 else 0 := rfl
      have hn : ¬ (b :: JR u = [] ∧ x = lam a) := fun h' => List.cons_ne_nil _ _ h'.1
      rw [e, hz, if_neg hn, sub_zero]
      congr 1
      split_ifs with hx
      · rfl
      · refine (aR_supp (List.cons_ne_nil _ _) (fun j hj => ?_) hx).symm
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [zU, Function.update_self]; exact h.hty m
        · rw [zU, Function.update_of_ne fun he => h.bR u (by rw [← he]; exact hj)]; exact h.lt u j hj
    · rw [if_neg hu, Function.update_of_ne hu]
      simp only [A, Function.update_of_ne hu]
  have hV : ∀ σ : Equiv.Perm (Fin k), Tendsto (fun m => VV (nu N) (posz (zU z b (t m))) 1 (A m) σ)
      atTop (𝓝 (VV (nu N) (posJ z y b) 2 (Function.update (fun u => aM z (JL u) (JR u)) q
          (aM z (JL q) (b :: JR q))) σ)) := by
    refine fun σ => tendsto_VV_jump h hBP (fun u x hx => ?_)
      (B := fun u => ((JL u).map (Cb z y)).prod + ((if u = q then b :: JR q else JR u).map
        (Cb z y)).prod) ((eventually_Cb h).mono fun m hm u x => ?_) σ
    · simp only [A]
      rcases eq_or_ne u q with rfl | hu
      · simp only [Function.update_self]
        exact tendsto_aM_b h.hy h.hzb h.ht h.hty hx (h.bR u)
      · simp only [Function.update_of_ne hu]
        exact tendsto_const_nhds.congr fun m => (aM_update (t m) hx (h.bL u) (h.bR u)).symm
    · simp only [A]
      rcases eq_or_ne u q with rfl | hu
      · rw [Function.update_self, if_pos rfl]; exact aM_bound (one_le_Cb h.hy) (fun i _ => hm i) (fun i _ => hm i) x
      · rw [Function.update_of_ne hu, if_neg hu]; exact aM_bound (one_le_Cb h.hy) (fun i _ => hm i) (fun i _ => hm i) x
  refine (tendsto_finsetSum univ fun σ _ => ((hV σ).const_mul (y : ℂ)⁻¹).mul (tendsto_one c σ q a0 hM
    (χ := fun u => chiM ξ (JL u) (JR u)) fun u => chiM_smooth ξ _ _)).congr fun m => ?_
  rw [hA m, SS_smul_slot, SS_eq_VV (nu N) (measurable_posz _) 1 _ (hBP m), hχ m, mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [dfunOf_self]
  ring

lemma tendsto_sumA {n : ℕ} : ∀ (l : List ℕ) {g : ℕ → (Fin n → List ℕ) → ℂ}
    {G : (Fin n → List ℕ) → ℂ},
    (∀ J, (∀ u, (J u).Sublist l) → Tendsto (fun m => g m J) atTop (𝓝 (G J))) →
      Tendsto (fun m => sumA n l (g m)) atTop (𝓝 (sumA n l G))
  | [], _, _, h => h _ fun _ => List.Sublist.refl _
  | i :: l, g, G, h => by
    refine tendsto_finsetSum _ fun v _ => tendsto_sumA l fun J hJ => h _ fun u => ?_
    rcases eq_or_ne u v with rfl | huv
    · simpa using (hJ u).cons_cons i
    · simpa [huv] using (hJ u).cons i

/-- The contributions of all pairs of letters add up to the factorised functional. -/
lemma NN_eq (h : JumpData z a b y t JL JR) : NN c z ξ N y a b a0 JL JR =
    ∑ q : Fin k, ((∑ σ : Equiv.Perm (Fin k), (y : ℂ)⁻¹ *
        VV (nu N) (posJ z y b) 2 (Function.update (fun u => aM z (JL u) (JR u)) q
          (aM z (JL q) (b :: JR q))) σ *
        ∑ p ∈ univ \ {q}, -Mg c (σ.symm p) (σ.symm q)
          (fun x => chiM ξ (JL p) (JR p) x * chiM ξ (JL q) (JR q) x * ch a0 x)
          (fun i => chiM ξ (JL (σ i)) (JR (σ i)))) +
      ∑ p ∈ univ \ {q}, ∑ σ : Equiv.Perm (Fin k),
        VV (nu N) (posJ z y b) 2 (Function.update (Function.update (fun u => aM z (JL u) (JR u)) p
          (aM z (JL p) (a :: JR p))) q (aM z (JL q) (b :: JR q))) σ *
        Mg c (σ.symm p) (σ.symm q)
          (fun x => chiM ξ (JL p) (JR p) x * chiM ξ (JL q) (JR q) x * ch a0 x)
          (fun i => chiM ξ (JL (σ i)) (JR (σ i)))) := by
  unfold NN
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_sum]
  refine Eq.trans ?_ (congrArg₂ (· + ·) sum_comm rfl)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hpq : p ≠ q := by simpa using hp
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hBP : ∀ u, BP (Function.update (fun u => aM z (JL u) (JR u)) q
      (aM z (JL q) (b :: JR q)) u) := by
    intro u
    rcases eq_or_ne u q with rfl | hu
    · rw [Function.update_self]; exact BP_aM _ _ _
    · rw [Function.update_of_ne hu]; exact BP_aM _ _ _
  have h1 := VV_lin (nu N) (measurable_posJ z y b) 2 hBP p (BP_aM z (JL p) (a :: JR p))
    (BP_aM z (JL p) (JR p)) (-(y : ℂ)⁻¹) σ
  have h2 : (fun x => aM z (JL p) (a :: JR p) x + -(y : ℂ)⁻¹ * aM z (JL p) (JR p) x) =
      aTop z y a (JL p) (JR p) := by
    funext x; unfold aTop; ring
  have h3 : Function.update (Function.update (fun u => aM z (JL u) (JR u)) q
      (aM z (JL q) (b :: JR q))) p (aM z (JL p) (JR p)) =
      Function.update (fun u => aM z (JL u) (JR u)) q (aM z (JL q) (b :: JR q)) := by
    refine Function.update_eq_self_iff.mpr ?_
    rw [Function.update_of_ne hpq]
  rw [h2, h3] at h1
  rw [Function.update_comm hpq, Function.update_comm hpq, h1]
  ring

/-- The jump of the limit functional at the level `y`. -/
theorem tendsto_jump {Λ R : List ℕ} (hy : 0 < y) (hy1 : y < 1) (hab : a ≠ b) (hza : z a = y)
    (hzb : z b = y) (ht : Tendsto t atTop (𝓝 y)) (hty : ∀ m, t m < y) (haΛ : a ∉ Λ) (hbΛ : b ∉ Λ)
    (haR : a ∉ R) (hbR : b ∉ R) (hR : ∀ j ∈ R, z j < y)
    (hM : Tendsto (fun n => |M n|) atTop atTop)
    (hA : ∀ᶠ m in atTop, Adm (zU z b (t m)) (xU ξ a b a0 (M m)) N (Λ.reverse ++ a :: b :: R)) :
    Tendsto (fun m => (2 * Real.pi * Complex.I * M m : ℂ) * ((k.factorial : ℂ) *
      limM k c ((Λ.reverse ++ a :: b :: R).map fun i => (xU ξ a b a0 (M m) i, zU z b (t m) i))))
      atTop (𝓝 (sumA k Λ fun JL => sumA k R fun JR => NN c z ξ N y a b a0 JL JR)) := by
  have key : Tendsto (fun m => sumA k Λ fun JL => sumA k R fun JR => ∑ p : Fin k, ∑ q : Fin k,
      (2 * Real.pi * Complex.I * M m : ℂ) * SS (nu N) (posz (zU z b (t m))) 1 (dfunOf k c)
        (fun u => aM (zU z b (t m)) (JL u) (Jab a b p q JR u))
        (fun u => chiM (xU ξ a b a0 (M m)) (JL u) (Jab a b p q JR u))) atTop
      (𝓝 (sumA k Λ fun JL => sumA k R fun JR => NN c z ξ N y a b a0 JL JR)) := by
    refine tendsto_sumA Λ fun JL hJL => tendsto_sumA R fun JR hJR => ?_
    have h : JumpData z a b y t JL JR :=
      { hy := hy, hy1 := hy1, hab := hab, hza := hza, hzb := hzb, ht := ht, hty := hty
        aL := fun u hu => haΛ ((hJL u).subset hu)
        bL := fun u hu => hbΛ ((hJL u).subset hu)
        aR := fun u hu => haR ((hJR u).subset hu)
        bR := fun u hu => hbR ((hJR u).subset hu)
        lt := fun u j hj => hR j ((hJR u).subset hj) }
    rw [NN_eq c h]
    refine (tendsto_finsetSum univ fun q _ => (tendsto_term_one c (a0 := a0) (ξ := ξ) (N := N) h hM
      q).add (tendsto_finsetSum (univ \ {q}) fun p hp => tendsto_term_two c (a0 := a0) (ξ := ξ)
        (N := N) h hM (p := p) (q := q) (by simpa using hp))).congr fun m => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sdiff_singleton_eq_erase]
    exact add_sum_erase univ (fun p => (2 * Real.pi * Complex.I * M m : ℂ) *
      SS (nu N) (posz (zU z b (t m))) 1 (dfunOf k c)
        (fun u => aM (zU z b (t m)) (JL u) (Jab a b p q JR u))
        (fun u => chiM (xU ξ a b a0 (M m)) (JL u) (Jab a b p q JR u))) (mem_univ q)
  refine key.congr' ?_
  filter_upwards [hA] with m hm
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [limM_eq_sides k c Λ (a :: b :: R) hm, mul_inv_cancel_left₀ hk, ← sumA_mul]
  refine sumA_congr Λ fun JL _ => ?_
  simp only [sumA]
  rw [mul_sum, sumA_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, sumA_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sumA_mul]
  rfl

end

end LehmerLim
