import Proofs.LehmerDen_Zero

/-!
# The jump functional at real positions

The jump functional is continuous in the positions of the elements as long as the comparisons of
different elements do not change. This extends its vanishing from rational to real positions.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

lemma posJ_lt_iff {z : ℕ → ℝ} {y : ℝ} {b : ℕ} {x x' : ℝ} (h : x ≠ lam b) (h' : x' ≠ lam b) :
    posJ z y b x < posJ z y b x' ↔ posz z x < posz z x' := by
  rw [posJ, posJ, if_neg h, if_neg h']
  split_ifs with h1 h2 h2
  · rfl
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact add_lt_add_iff_right 1

lemma posJ_lt_left {z : ℕ → ℝ} {y : ℝ} {b : ℕ} {x x' : ℝ} (h : x = lam b) (h' : x' ≠ lam b) :
    posJ z y b x < posJ z y b x' ↔ ¬ posz z x' < y := by
  rw [posJ, posJ, if_pos h, if_neg h']
  split_ifs with h1
  · exact ⟨fun h2 => absurd h1 (lt_asymm h2), fun h2 => absurd h1 h2⟩
  · exact ⟨fun _ => h1, fun _ => by linarith⟩

lemma posJ_lt_right {z : ℕ → ℝ} {y : ℝ} {b : ℕ} {x x' : ℝ} (h : x ≠ lam b) (h' : x' = lam b) :
    posJ z y b x < posJ z y b x' ↔ posz z x < y := by
  rw [posJ, posJ, if_neg h, if_pos h']
  split_ifs with h1
  · exact ⟨fun _ => h1, fun _ => h1⟩
  · exact ⟨fun h2 => by linarith, fun h2 => absurd h2 h1⟩

/-- A sequence of positions that converges without changing the coincidences. -/
structure PosLim (N : ℕ) (y : ℝ) (a b : ℕ) (zn : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : Prop where
  hy0 : 0 < y
  hy1 : y < 1
  haN : a < N
  lim : ∀ i < N, Tendsto (fun n => zn n i) atTop (𝓝 (z i))
  inj : ∀ i < N, ∀ j < N, z i = z j → i = j ∨ (∀ n, zn n i = zn n j)
  za : z a = y
  zna : ∀ n, zn n a = y
  pos : ∀ i < N, 0 < z i
  lt_one : ∀ i < N, z i < 1

section

variable {N : ℕ} {y : ℝ} {a b : ℕ} {zn : ℕ → ℕ → ℝ} {z : ℕ → ℝ}

/-- The points of the position space that do not coincide with an element. -/
def Gg (N : ℕ) (z : ℕ → ℝ) : Set ℝ := {x | x ∈ Gz N ∧ ∀ i < N, x ≠ z i}

lemma ae_Gg (h : PosLim N y a b zn z) : ∀ᵐ x ∂(nu N), x ∈ Gg N z := by
  have h1 : ∀ᵐ x ∂(nu N), ∀ i ∈ range N, x ≠ z i := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have h0 : (nu N) {z i} = 0 := by
      have hz : ∀ j, lam j ≠ z i := fun j hj =>
        lam_notMem j (hj ▸ ⟨h.pos i (mem_range.mp hi), h.lt_one i (mem_range.mp hi)⟩)
      unfold nu
      rw [Measure.add_apply, Measure.finsetSum_apply]
      simp [Measure.restrict_apply, hz, Measure.dirac_apply]
    exact compl_mem_ae_iff.mpr h0
  filter_upwards [ae_nu N, h1] with x hx hx1 using ⟨hx, fun i hi => hx1 i (mem_range.mpr hi)⟩

lemma posz_lim (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) :
    Tendsto (fun n => posz (zn n) x) atTop (𝓝 (posz z x)) := by
  rcases hx.1 with hx | ⟨i, hi, rfl⟩
  · simp only [posz_of_mem _ hx]; exact tendsto_const_nhds
  · simp only [posz_lam]; exact h.lim i hi

lemma eventually_comp {u v : ℕ → ℝ} {s t : ℝ} (hu : Tendsto u atTop (𝓝 s))
    (hv : Tendsto v atTop (𝓝 t)) (he : s = t → ∀ n, u n = v n) :
    ∀ᶠ n in atTop, (u n < v n ↔ s < t) := by
  rcases lt_trichotomy s t with h | h | h
  · filter_upwards [hu.eventually_lt hv h] with n hn using ⟨fun _ => h, fun _ => hn⟩
  · exact Eventually.of_forall fun n => by rw [he h n, h]; simp
  · filter_upwards [hv.eventually_lt hu h] with n hn
    exact ⟨fun h' => absurd h' (lt_asymm hn), fun h' => absurd h' (lt_asymm h)⟩

lemma posz_comp (h : PosLim N y a b zn z) {x x' : ℝ} (hx : x ∈ Gg N z) (hx' : x' ∈ Gg N z) :
    ∀ᶠ n in atTop, (posz (zn n) x < posz (zn n) x' ↔ posz z x < posz z x') := by
  refine eventually_comp (posz_lim h hx) (posz_lim h hx') fun he n => ?_
  rcases hx.1 with h1 | ⟨i, hi, rfl⟩ <;> rcases hx'.1 with h2 | ⟨j, hj, rfl⟩
  · rw [posz_of_mem _ h1, posz_of_mem _ h2] at *; exact he
  · rw [posz_of_mem _ h1, posz_lam] at he; exact absurd he (hx.2 j hj)
  · rw [posz_of_mem _ h2, posz_lam] at he; exact absurd he.symm (hx'.2 i hi)
  · rw [posz_lam, posz_lam] at *
    rcases h.inj i hi j hj he with rfl | h3
    · rfl
    · exact h3 n

lemma lam_mem_Gg (h : PosLim N y a b zn z) {i : ℕ} (hi : i < N) : lam i ∈ Gg N z :=
  ⟨Or.inr ⟨i, hi, rfl⟩, fun j hj he => lam_notMem i (he ▸ ⟨h.pos j hj, h.lt_one j hj⟩)⟩

lemma posz_comp_z (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) {i : ℕ} (hi : i < N) :
    ∀ᶠ n in atTop, (posz (zn n) x < zn n i ↔ posz z x < z i) := by
  have := posz_comp h hx (lam_mem_Gg h hi)
  simpa only [posz_lam] using this

lemma posz_comp_y (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) :
    ∀ᶠ n in atTop, (posz (zn n) x < y ↔ posz z x < y) := by
  have := posz_comp_z h hx h.haN
  simpa only [h.zna, h.za] using this

lemma aR_lim (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) : ∀ J : List ℕ,
    (∀ i ∈ J, i < N) → Tendsto (fun n => aR (zn n) J x) atTop (𝓝 (aR z J x))
  | [], _ => tendsto_const_nhds
  | i :: J, hJ => by
    have hi := hJ i List.mem_cons_self
    have IH := aR_lim h hx J fun j hj => hJ j (List.mem_cons_of_mem _ hj)
    simp only [aR]
    refine Tendsto.sub (Tendsto.mul ?_ ?_) tendsto_const_nhds
    · exact ((Complex.continuous_ofReal.tendsto _).comp (h.lim i hi)).inv₀
        (by exact_mod_cast (h.pos i hi).ne')
    · have h1 : Tendsto (fun n => if posz z x < z i then aR (zn n) J x else 0) atTop
          (𝓝 (if posz z x < z i then aR z J x else 0)) := by
        split_ifs
        · exact IH
        · exact tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [posz_comp_z h hx hi] with n hn
      simp only [hn]

lemma aL_lim (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) : ∀ J : List ℕ,
    (∀ i ∈ J, i < N) → Tendsto (fun n => aL (zn n) J x) atTop (𝓝 (aL z J x))
  | [], _ => tendsto_const_nhds
  | i :: J, hJ => by
    have hi := hJ i List.mem_cons_self
    have IH := aL_lim h hx J fun j hj => hJ j (List.mem_cons_of_mem _ hj)
    simp only [aL]
    refine Tendsto.sub (Tendsto.mul ?_ ?_) tendsto_const_nhds
    · exact (((Complex.continuous_ofReal.tendsto _).comp (h.lim i hi)).inv₀
        (by exact_mod_cast (h.pos i hi).ne')).neg
    · have h1 : Tendsto (fun n => if posz z x < z i then 0 else aL (zn n) J x) atTop
          (𝓝 (if posz z x < z i then 0 else aL z J x)) := by
        split_ifs
        · exact tendsto_const_nhds
        · exact IH
      refine h1.congr' ?_
      filter_upwards [posz_comp_z h hx hi] with n hn
      simp only [hn]

lemma aM_lim (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) {J J' : List ℕ}
    (hJ : ∀ i ∈ J, i < N) (hJ' : ∀ i ∈ J', i < N) :
    Tendsto (fun n => aM (zn n) J J' x) atTop (𝓝 (aM z J J' x)) := by
  unfold aM
  split_ifs
  · exact aR_lim h hx J' hJ'
  · exact aL_lim h hx J hJ
  · exact tendsto_const_nhds

/-- The comparisons of positions in the limit. -/
lemma posJ_comp (h : PosLim N y a b zn z) {x x' : ℝ} (hx : x ∈ Gg N z) (hx' : x' ∈ Gg N z) :
    ∀ᶠ n in atTop, (posJ (zn n) y b x < posJ (zn n) y b x' ↔ posJ z y b x < posJ z y b x') := by
  by_cases h1 : x = lam b <;> by_cases h2 : x' = lam b
  · subst h1; subst h2; simp
  · filter_upwards [posz_comp_y h hx'] with n hn
    rw [posJ_lt_left h1 h2, posJ_lt_left h1 h2, hn]
  · filter_upwards [posz_comp_y h hx] with n hn
    rw [posJ_lt_right h1 h2, posJ_lt_right h1 h2, hn]
  · filter_upwards [posz_comp h hx hx'] with n hn
    rw [posJ_lt_iff h1 h2, posJ_lt_iff h1 h2, hn]

lemma posJ_cut {w : ℕ → ℝ} (hy1 : y < 1) {x : ℝ} (hx : posz w x < 1) : posJ w y b x < 2 := by
  unfold posJ
  split_ifs <;> linarith

lemma posz_lt_one (h : PosLim N y a b zn z) {x : ℝ} (hx : x ∈ Gg N z) : posz z x < 1 := by
  rcases hx.1 with h1 | ⟨i, hi, rfl⟩
  · rw [posz_of_mem _ h1]; exact h1.2
  · rw [posz_lam]; exact h.lt_one i hi

/-- Bounds for the position functions. -/
noncomputable def Cc (z : ℕ → ℝ) (i : ℕ) : ℝ := ‖(z i : ℂ)⁻¹‖ + 2

lemma one_le_Cc (z : ℕ → ℝ) (i : ℕ) : 1 ≤ Cc z i := by
  have := norm_nonneg (z i : ℂ)⁻¹; unfold Cc; linarith

lemma eventually_Cc (h : PosLim N y a b zn z) :
    ∀ᶠ n in atTop, ∀ i < N, ‖((zn n i : ℝ) : ℂ)⁻¹‖ + 1 ≤ Cc z i := by
  have : ∀ᶠ n in atTop, ∀ i ∈ range N, ‖((zn n i : ℝ) : ℂ)⁻¹‖ + 1 ≤ Cc z i := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi := mem_range.mp hi
    have h1 : Tendsto (fun n => ‖((zn n i : ℝ) : ℂ)⁻¹‖) atTop (𝓝 ‖(z i : ℂ)⁻¹‖) :=
      (((Complex.continuous_ofReal.tendsto _).comp (h.lim i hi)).inv₀
        (by exact_mod_cast (h.pos i hi).ne')).norm
    filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    unfold Cc
    linarith
  exact this.mono fun n hn i hi => hn i (mem_range.mpr hi)

variable {k : ℕ}

/-- The jump functional is continuous along such sequences. -/
theorem NN_lim (c : Equiv.Perm (Fin k) → ℂ) (h : PosLim N y a b zn z) (hbN : b < N) (ξ : ℕ → ℤ)
    (a0 : ℤ) {JL JR : Fin k → List ℕ} (hL : ∀ u, ∀ i ∈ JL u, i < N) (hR : ∀ u, ∀ i ∈ JR u, i < N) :
    Tendsto (fun n => NN c (zn n) ξ N y a b a0 JL JR) atTop (𝓝 (NN c z ξ N y a b a0 JL JR)) := by
  unfold NN
  refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun p _ => tendsto_finsetSum _
    fun σ _ => Tendsto.mul_const _ ?_
  have hb : ∀ {J : List ℕ} {i : ℕ}, i < N → (∀ j ∈ J, j < N) → ∀ j ∈ i :: J, j < N := by
    intro J i hi hJ j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact hJ j hj
  let D : Fin k → ℝ := fun u => ((JL u).map (Cc z)).prod + ((JR u).map (Cc z)).prod
  let D1 : Fin k → ℝ := fun u => (((JL u).map (Cc z)).prod + ((a :: JR u).map (Cc z)).prod) +
    ‖(y : ℂ)⁻¹‖ * D u
  let D2 : Fin k → ℝ := fun u => ((JL u).map (Cc z)).prod + ((b :: JR u).map (Cc z)).prod
  refine tendsto_VV (nu N) (fun n => measurable_posJ _ _ _) (B := Function.update
    (Function.update D p (D1 p)) q (D2 q)) (fun n u => ?_) (ae_Gg h)
    (fun x hx x' hx' => posJ_comp h hx hx') (fun x hx => ?_) (fun u x hx => ?_) ?_ σ
  · rcases eq_or_ne u q with rfl | hu
    · rw [Function.update_self]; exact (BP_aM _ _ _).1
    · rw [Function.update_of_ne hu]
      rcases eq_or_ne u p with rfl | hu'
      · rw [Function.update_self]
        exact (BP_aM _ _ _).1.sub (measurable_const.mul (BP_aM _ _ _).1)
      · rw [Function.update_of_ne hu']; exact (BP_aM _ _ _).1
  · filter_upwards [(posz_lim h hx).eventually (gt_mem_nhds (posz_lt_one h hx))] with n hn
    exact ⟨fun _ => posJ_cut h.hy1 (posz_lt_one h hx), fun _ => posJ_cut h.hy1 hn⟩
  · rcases eq_or_ne u q with rfl | hu
    · simp only [Function.update_self]; exact aM_lim h hx (hL u) (hb hbN (hR u))
    · simp only [Function.update_of_ne hu]
      rcases eq_or_ne u p with rfl | hu'
      · simp only [Function.update_self]
        exact (aM_lim h hx (hL u) (hb h.haN (hR u))).sub
          ((aM_lim h hx (hL u) (hR u)).const_mul _)
      · simp only [Function.update_of_ne hu']; exact aM_lim h hx (hL u) (hR u)
  · filter_upwards [eventually_Cc h] with n hn u x
    have hB : ∀ {J J' : List ℕ}, (∀ i ∈ J, i < N) → (∀ i ∈ J', i < N) →
        ‖aM (zn n) J J' x‖ ≤ (J.map (Cc z)).prod + (J'.map (Cc z)).prod := fun h1 h2 =>
      aM_bound (one_le_Cc z) (fun i hi => hn i (h1 i hi)) (fun i hi => hn i (h2 i hi)) x
    rcases eq_or_ne u q with rfl | hu
    · simp only [Function.update_self]; exact hB (hL u) (hb hbN (hR u))
    · simp only [Function.update_of_ne hu]
      rcases eq_or_ne u p with rfl | hu'
      · simp only [Function.update_self]
        refine (norm_sub_le _ _).trans (add_le_add (hB (hL u) (hb h.haN (hR u))) ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB (hL u) (hR u)) (norm_nonneg _)
      · simp only [Function.update_of_ne hu']; exact hB (hL u) (hR u)

/-- The jump functional vanishes at real positions. -/
theorem NN_sum_zero_real {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {ξ : ℕ → ℤ} {yq : ℚ}
    {a0 : ℤ} {Λ R : List ℕ} (hA : Adm z ξ N (Λ.reverse ++ R)) (hy : 0 < yq) (hy1 : yq < 1)
    (hab : a ≠ b) (haN : a < N) (hbN : b < N) (hza : z a = yq) (hzb : z b = yq)
    (haΛ : a ∉ Λ) (hbΛ : b ∉ Λ) (haR : a ∉ R) (hbR : b ∉ R) (hΛ : ∀ j ∈ Λ, (yq : ℝ) < z j)
    (hR : ∀ j ∈ R, z j < yq) (hpos : ∀ i < N, 0 < z i) (hlt : ∀ i < N, z i < 1)
    (hinj : ∀ i < N, ∀ j < N, z i = z j → i = j ∨ (z i = yq ∧ (i = a ∨ i = b) ∧ (j = a ∨ j = b)))
    (hne : (a0 : ℝ) + yq * ((Λ.reverse ++ R).map fun i => (ξ i : ℝ) / z i).sum ≠ 0) :
    (sumA k Λ fun JL => sumA k R fun JR => NN c z ξ N (yq : ℝ) a b a0 JL JR) = 0 := by
  have hex : ∀ i, ∃ u : ℕ → ℚ, Tendsto (fun n => ((u n : ℚ) : ℝ)) atTop (𝓝 (z i)) := by
    intro i
    obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (𝕜 := ℝ) (z i))
    choose u hu using hv
    exact ⟨u, hvl.congr fun n => (hu n).symm⟩
  choose u hu using hex
  let wn : ℕ → ℕ → ℚ := fun n i => if i = a ∨ i = b then yq else u i n
  have hw : ∀ n i, (i = a ∨ i = b) → wn n i = yq := fun n i hi => if_pos hi
  have h : PosLim N (yq : ℝ) a b (fun n i => ((wn n i : ℚ) : ℝ)) z :=
    { hy0 := by exact_mod_cast hy
      hy1 := by exact_mod_cast hy1
      haN := haN
      lim := fun i _ => by
        by_cases hi : i = a ∨ i = b
        · simp only [hw _ i hi]
          have : z i = yq := by rcases hi with rfl | rfl <;> assumption
          rw [this]; exact tendsto_const_nhds
        · simp only [wn, if_neg hi]; exact hu i
      inj := fun i hi j hj he => by
        rcases hinj i hi j hj he with h1 | ⟨_, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr fun n => by rw [hw n i h1, hw n j h2]
      za := hza
      zna := fun n => by rw [hw n a (Or.inl rfl)]
      pos := hpos
      lt_one := hlt }
  have hlN : ∀ i ∈ Λ.reverse ++ R, i < N := hA.lt
  have hΛN : ∀ i ∈ Λ, i < N := fun i hi => hlN i (List.mem_append_left _ (List.mem_reverse.mpr hi))
  have hRN : ∀ i ∈ R, i < N := fun i hi => hlN i (List.mem_append_right _ hi)
  have hlim : Tendsto (fun n => sumA k Λ fun JL => sumA k R fun JR =>
      NN c (fun i => ((wn n i : ℚ) : ℝ)) ξ N (yq : ℝ) a b a0 JL JR) atTop
      (𝓝 (sumA k Λ fun JL => sumA k R fun JR => NN c z ξ N (yq : ℝ) a b a0 JL JR)) :=
    tendsto_sumA Λ fun JL hJL => tendsto_sumA R fun JR hJR =>
      NN_lim c h hbN ξ a0 (fun u i hi => hΛN i ((hJL u).subset hi))
        fun u i hi => hRN i ((hJR u).subset hi)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have e1 : ∀ᶠ n in atTop, ∀ i ∈ range N, ∀ j ∈ range N, z j < z i → (wn n j : ℝ) < wn n i :=
    (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => by
      by_cases hij : z j < z i
      · exact ((h.lim j (mem_range.mp hj)).eventually_lt (h.lim i (mem_range.mp hi)) hij).mono
          fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h' => absurd h' hij
  have e2 : ∀ᶠ n in atTop, ∀ i ∈ range N, (0 : ℝ) < wn n i ∧ (wn n i : ℝ) < 1 :=
    (eventually_all_finset _).mpr fun i hi =>
      ((h.lim i (mem_range.mp hi)).eventually (lt_mem_nhds (hpos i (mem_range.mp hi)))).and
        ((h.lim i (mem_range.mp hi)).eventually (gt_mem_nhds (hlt i (mem_range.mp hi))))
  have e3 : ∀ᶠ n in atTop, (a0 : ℝ) + yq * ((Λ.reverse ++ R).map fun i =>
      (ξ i : ℝ) / (wn n i : ℝ)).sum ≠ 0 := by
    have hs : ∀ l : List ℕ, (∀ i ∈ l, i < N) → Tendsto (fun n => (l.map fun i =>
        (ξ i : ℝ) / (wn n i : ℝ)).sum) atTop (𝓝 (l.map fun i => (ξ i : ℝ) / z i).sum) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons i l IH =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        exact (tendsto_const_nhds.div (h.lim i (hl i List.mem_cons_self))
          (hpos i (hl i List.mem_cons_self)).ne').add
          (IH fun j hj => hl j (List.mem_cons_of_mem _ hj))
    exact (tendsto_const_nhds.add ((hs _ hlN).const_mul _)).eventually_ne hne
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  have h1' : ∀ i < N, ∀ j < N, z j < z i → (wn n j : ℝ) < wn n i := fun i hi j hj =>
    h1 i (mem_range.mpr hi) j (mem_range.mpr hj)
  have wa : wn n a = yq := hw n a (Or.inl rfl)
  refine (NN_sum_zero hc (w := wn n) ⟨?_, hlN, fun i hi => (h2 i (mem_range.mpr (hlN i hi))).1,
    fun i hi => (h2 i (mem_range.mpr (hlN i hi))).2, hA.ne⟩ hy hy1 hab haN hbN wa
    (hw n b (Or.inr rfl)) haΛ hbΛ haR hbR (fun j hj => ?_) (fun j hj => ?_) ?_).symm
  · exact hA.anti.imp_of_mem fun hi hj hij => h1' _ (hlN _ hi) _ (hlN _ hj) hij
  · have := h1' j (hΛN j hj) a haN (by rw [hza]; exact hΛ j hj)
    rw [wa] at this; exact_mod_cast this
  · have := h1' a haN j (hRN j hj) (by rw [hza]; exact hR j hj)
    rw [wa] at this; exact_mod_cast this
  · intro h0
    apply h3
    have := congrArg (fun q : ℚ => (q : ℝ)) h0
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero, Rat.cast_intCast] at this
    rw [← this]
    congr 2
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by simp

/-- The jump functional vanishes at real positions, without a condition on the frequencies. -/
theorem NN_sum_zero_all {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {ξ : ℕ → ℤ} {yq : ℚ}
    {a0 : ℤ} {Λ R : List ℕ} (hA : Adm z ξ N (Λ.reverse ++ R)) (hy : 0 < yq) (hy1 : yq < 1)
    (hab : a ≠ b) (haN : a < N) (hbN : b < N) (hza : z a = yq) (hzb : z b = yq)
    (haΛ : a ∉ Λ) (hbΛ : b ∉ Λ) (haR : a ∉ R) (hbR : b ∉ R) (hΛ : ∀ j ∈ Λ, (yq : ℝ) < z j)
    (hR : ∀ j ∈ R, z j < yq) (hpos : ∀ i < N, 0 < z i) (hlt : ∀ i < N, z i < 1)
    (hinj : ∀ i < N, ∀ j < N, z i = z j → i = j ∨ (z i = yq ∧ (i = a ∨ i = b) ∧ (j = a ∨ j = b)))
    (h0 : Λ.reverse ++ R ≠ [] ∨ a0 ≠ 0) :
    (sumA k Λ fun JL => sumA k R fun JR => NN c z ξ N (yq : ℝ) a b a0 JL JR) = 0 := by
  by_cases hne : (a0 : ℝ) + yq * ((Λ.reverse ++ R).map fun i => (ξ i : ℝ) / z i).sum ≠ 0
  · exact NN_sum_zero_real hc hA hy hy1 hab haN hbN hza hzb haΛ hbΛ haR hbR hΛ hR hpos hlt hinj hne
  push Not at hne
  have hyR : (0 : ℝ) < yq := by exact_mod_cast hy
  have hl : Λ.reverse ++ R ≠ [] := by
    rcases h0 with h | h
    · exact h
    · intro hl
      rw [hl] at hne
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero] at hne
      exact h (by exact_mod_cast hne)
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hl
  have hlN : ∀ i ∈ Λ.reverse ++ R, i < N := hA.lt
  have hi0a : i0 ≠ a ∧ i0 ≠ b := by
    rcases List.mem_append.mp hi0 with hi | hi
    · exact ⟨fun he => haΛ (he ▸ List.mem_reverse.mp hi), fun he => hbΛ (he ▸ List.mem_reverse.mp hi)⟩
    · exact ⟨fun he => haR (he ▸ hi), fun he => hbR (he ▸ hi)⟩
  have p0 := hpos i0 (hlN i0 hi0)
  have p1 := hlt i0 (hlN i0 hi0)
  let d : ℕ → ℝ := fun n => (1 - z i0) / 2 * (1 / ((n : ℝ) + 1))
  have hd0 : ∀ n, 0 < d n := fun n => mul_pos (by linarith) (by positivity)
  have hd1 : ∀ n, d n < 1 - z i0 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 - z i0) / 2 by linarith)
    simp only [d]; linarith
  let zn : ℕ → ℕ → ℝ := fun n => Function.update z i0 (z i0 + d n)
  have zn_ne : ∀ n i, i ≠ i0 → zn n i = z i := fun n i hi => Function.update_of_ne hi _ _
  have zn_0 : ∀ n, zn n i0 = z i0 + d n := fun n => Function.update_self _ _ _
  have h : PosLim N (yq : ℝ) a b zn z :=
    { hy0 := hyR
      hy1 := by exact_mod_cast hy1
      haN := haN
      lim := fun i _ => by
        rcases eq_or_ne i i0 with rfl | hi
        · simp only [zn_0]
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((1 - z i) / 2)
          have := this.const_add (z i)
          rwa [mul_zero, add_zero] at this
        · simp only [zn_ne _ i hi]; exact tendsto_const_nhds
      inj := fun i hi j hj he => by
        rcases hinj i hi j hj he with h1 | ⟨_, h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr fun n => ?_
          rw [zn_ne n i (by rcases h1 with rfl | rfl; exacts [hi0a.1.symm, hi0a.2.symm]),
            zn_ne n j (by rcases h2 with rfl | rfl; exacts [hi0a.1.symm, hi0a.2.symm]), he]
      za := hza
      zna := fun n => by rw [zn_ne n a hi0a.1.symm, hza]
      pos := hpos
      lt_one := hlt }
  have hΛN : ∀ i ∈ Λ, i < N := fun i hi => hlN i (List.mem_append_left _ (List.mem_reverse.mpr hi))
  have hRN : ∀ i ∈ R, i < N := fun i hi => hlN i (List.mem_append_right _ hi)
  have hlim : Tendsto (fun n => sumA k Λ fun JL => sumA k R fun JR =>
      NN c (zn n) ξ N (yq : ℝ) a b a0 JL JR) atTop
      (𝓝 (sumA k Λ fun JL => sumA k R fun JR => NN c z ξ N (yq : ℝ) a b a0 JL JR)) :=
    tendsto_sumA Λ fun JL hJL => tendsto_sumA R fun JR hJR =>
      NN_lim c h hbN ξ a0 (fun u i hi => hΛN i ((hJL u).subset hi))
        fun u i hi => hRN i ((hJR u).subset hi)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have e1 : ∀ᶠ n in atTop, ∀ i ∈ range N, ∀ j ∈ range N, z j < z i → zn n j < zn n i :=
    (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => by
      by_cases hij : z j < z i
      · exact ((h.lim j (mem_range.mp hj)).eventually_lt (h.lim i (mem_range.mp hi)) hij).mono
          fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h' => absurd h' hij
  filter_upwards [e1] with n h1
  have h1' : ∀ i < N, ∀ j < N, z j < z i → zn n j < zn n i := fun i hi j hj =>
    h1 i (mem_range.mpr hi) j (mem_range.mpr hj)
  have wa : zn n a = yq := h.zna n
  have hzn0 : ∀ i < N, 0 < zn n i := fun i hi => by
    rcases eq_or_ne i i0 with rfl | hi'
    · rw [zn_0]; linarith [hd0 n]
    · rw [zn_ne n i hi']; exact hpos i hi
  have hzn1 : ∀ i < N, zn n i < 1 := fun i hi => by
    rcases eq_or_ne i i0 with rfl | hi'
    · rw [zn_0]; linarith [hd1 n]
    · rw [zn_ne n i hi']; exact hlt i hi
  refine (NN_sum_zero_real hc (z := zn n) ⟨?_, hlN, fun i hi => hzn0 i (hlN i hi),
    fun i hi => hzn1 i (hlN i hi), hA.ne⟩ hy hy1 hab haN hbN wa
    (by rw [zn_ne n b hi0a.2.symm, hzb]) haΛ hbΛ haR hbR (fun j hj => ?_) (fun j hj => ?_)
    hzn0 hzn1 (fun i hi j hj he => ?_) ?_).symm
  · exact hA.anti.imp_of_mem fun hi hj hij => h1' _ (hlN _ hi) _ (hlN _ hj) hij
  · have := h1' j (hΛN j hj) a haN (by rw [hza]; exact hΛ j hj)
    rwa [wa] at this
  · have := h1' a haN j (hRN j hj) (by rw [hza]; exact hR j hj)
    rwa [wa] at this
  · rcases lt_trichotomy (z i) (z j) with hij | hij | hij
    · exact absurd he (h1' j hj i hi hij).ne
    · rcases hinj i hi j hj hij with h2 | ⟨h2, h3, h4⟩
      · exact Or.inl h2
      · refine Or.inr ⟨?_, h3, h4⟩
        rw [zn_ne n i (by rcases h3 with rfl | rfl; exacts [hi0a.1.symm, hi0a.2.symm]), h2]
    · exact absurd he (h1' i hi j hj hij).ne'
  · have hnd : (Λ.reverse ++ R).Nodup := hA.anti.imp fun hij he => by
      rw [he] at hij; exact lt_irrefl _ hij
    have hm : i0 ∈ (Λ.reverse ++ R).toFinset := List.mem_toFinset.mpr hi0
    rw [← List.sum_toFinset _ hnd, ← add_sum_erase _ _ hm] at hne ⊢
    have h2 : ∑ i ∈ (Λ.reverse ++ R).toFinset.erase i0, (ξ i : ℝ) / zn n i =
        ∑ i ∈ (Λ.reverse ++ R).toFinset.erase i0, (ξ i : ℝ) / z i :=
      sum_congr rfl fun i hi => by rw [zn_ne n i (ne_of_mem_erase hi)]
    rw [h2, zn_0]
    intro h3
    have h4 : (ξ i0 : ℝ) / (z i0 + d n) = ξ i0 / z i0 := by
      have h5 := mul_left_cancel₀ hyR.ne' (add_left_cancel (h3.trans hne.symm))
      exact add_right_cancel h5
    have hx : (ξ i0 : ℝ) ≠ 0 := by exact_mod_cast hA.ne i0 hi0
    rw [div_eq_div_iff (by linarith [hd0 n]) p0.ne'] at h4
    have := mul_left_cancel₀ hx h4
    linarith [hd0 n]

end

end LehmerLim
