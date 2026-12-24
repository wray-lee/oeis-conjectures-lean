import Proofs.LehmerPin_Tail

/-!
# Functionals with a density at the last letter

The last letter carries a smooth density `φ` instead of a character. The states are functions of `φ`
with values in `Wv`, and the operators satisfy the relations `Ops`. If the functional at a density
`h` vanishes on all balanced lists of elements, then the coefficient vector has integral zero for all
characters of the other letters and one density of the last letter (`dens_free`).
-/

open Finset Module Filter Topology

namespace LehmerLim

/-! ### Elements, for general operators -/

section general

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℚ V] {N : End ℂ V} {I M : ℤ → End ℂ V}

/-- One more element at the position `q.2`, for states at the position `0`. -/
noncomputable def stepG (N : End ℂ V) (I M : ℤ → End ℂ V) (s : V) (q : ℤ × ℚ) : V :=
  ex N (q.2 : ℂ) ((I q.1 + (q.2 : ℂ)⁻¹ • M q.1) (ex N (0 - (q.2 : ℂ)) s))

lemma stepG_def (s : V) (q : ℤ × ℚ) : stepG N I M s q =
    ex N (q.2 : ℂ) ((I q.1 + (q.2 : ℂ)⁻¹ • M q.1) (ex N (0 - (q.2 : ℂ)) s)) := rfl

/-- The state after the elements `E`, at the position `0`. -/
noncomputable def stG (N : End ℂ V) (I M : ℤ → End ℂ V) (w : V) (E : List (ℤ × ℚ)) : V :=
  E.foldl (stepG N I M) (ex N 1 w)

lemma stG_append (w : V) (E : List (ℤ × ℚ)) (q : ℤ × ℚ) :
    stG N I M w (E ++ [q]) = stepG N I M (stG N I M w E) q := by
  unfold stG; rw [List.foldl_append]; rfl

lemma stepG_smul (s : V) (ξ : ℤ) {z : ℚ} (hz : z ≠ 0) :
    ex N (z : ℂ) (((z : ℂ) • I ξ + M ξ) (ex N (0 - (z : ℂ)) s)) = (z : ℂ) • stepG N I M s (ξ, z) := by
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have e : ∀ v : V, ((z : ℂ) • I ξ + M ξ) v = (z : ℂ) • (I ξ + (z : ℂ)⁻¹ • M ξ) v := by
    intro v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, mul_inv_cancel₀ hz',
      one_smul]
  rw [e, map_smul]; rfl

variable (h : Ops N I M) (hN : IsNilpotent N)
include h hN

lemma gen_stepG {w : V} {φ : V →ₗ[ℂ] ℂ} (H : ∀ E, AdmE E → φ (stG N I M w E) = 0)
    {g : End ℂ V} (hg : IsGen N I M g) (E : List (ℤ × ℚ)) (hE : AdmE E) :
    φ (g (stG N I M w E)) = 0 := by
  obtain ⟨m, hm0, hm1, hmE⟩ := exists_low E fun p hp => (hE.2.2 p hp).1
  have key : ∀ ξ : ℤ, ξ ≠ 0 → φ (M ξ (stG N I M w E)) = 0 ∧
      ∀ i, φ (cI N I (i + 1) ξ (stG N I M w E)) = 0 := by
    intro ξ hξ
    have h := h.lowest hN hξ φ (stG N I M w E) 0
      (s := (fun q : ℚ => (q : ℂ)) '' Set.Ioo 0 m)
      ((Set.Ioo_infinite hm0).image (Rat.cast_injective.injOn)) ?_
    · rwa [ex_zero] at h
    · rintro _ ⟨z, ⟨hz0, hzm⟩, rfl⟩
      simp only
      rw [stepG_smul _ ξ hz0.ne', ← stG_append, map_smul, H, smul_zero]
      refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨hE.2.1, List.pairwise_singleton _ _, ?_⟩,
        fun p hp => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact hE.1 p hp
        · rw [List.mem_singleton.mp hp]; exact hξ
      · intro p hp q hq
        rw [List.mem_singleton.mp hq]; exact hzm.trans_le (hmE p hp)
      · rcases List.mem_append.mp hp with hp | hp
        · exact hE.2.2 p hp
        · rw [List.mem_singleton.mp hp]; exact ⟨hz0, hzm.trans hm1⟩
  rcases hg with ⟨ξ, hξ, rfl⟩ | ⟨i, ξ, hξ, rfl⟩
  · exact (key ξ hξ).1
  · exact (key ξ hξ).2 i

lemma gen_listG {w : V} : ∀ (L : List (End ℂ V)) (φ : V →ₗ[ℂ] ℂ),
    (∀ E, AdmE E → φ (stG N I M w E) = 0) → (∀ g ∈ L, IsGen N I M g) →
      ∀ E, AdmE E → φ (L.prod (stG N I M w E)) = 0
  | [], φ, H, _, E, hE => by simpa using H E hE
  | g :: L, φ, H, hL, E, hE => by
    rw [List.prod_cons]
    exact gen_listG L (φ ∘ₗ g) (fun E hE => gen_stepG h hN H (hL g List.mem_cons_self) E hE)
      (fun x hx => hL x (List.mem_cons_of_mem _ hx)) E hE

theorem free_cActG {w : V} (hw : ∀ ξ : ℤ, ξ ≠ 0 → M ξ w = 0) {φ : V →ₗ[ℂ] ℂ}
    (H : ∀ E, AdmE E → φ (stG N I M w E) = 0) (l : List (ℕ × ℤ)) (hl : ∀ q ∈ l, q.2 ≠ 0) :
    φ (ex N 1 (cAct N I w l)) = 0 := by
  refine h.vanish_words hN hw φ (fun L hL => ?_) l hl
  exact gen_listG h hN L φ H hL [] ⟨by simp, List.Pairwise.nil, by simp⟩

end general

section low

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℚ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {N : End ℂ V} {I M : ℤ → End ℂ V}

lemma tendsto_exG {K : ℕ} (hN : N ^ K = 0) (hNc : Continuous N) {t : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝 0)) {v : ℕ → V} {v0 : V} (hv : Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n => ex N (t n) (v n)) atTop (𝓝 v0) := by
  have hc : ∀ i : ℕ, Continuous (N ^ i : End ℂ V) := by
    intro i
    induction i with
    | zero => exact continuous_id
    | succ i ih => rw [pow_succ']; exact hNc.comp ih
  have e0 : v0 = ex N 0 v0 := by rw [ex_zero]; rfl
  rw [e0]
  simp only [ex_eq_sum hN, LinearMap.sum_apply, LinearMap.smul_apply]
  exact tendsto_finsetSum _ fun i _ => ((ht.pow i).div_const _).smul (((hc i).tendsto v0).comp hv)

/-- The leading coefficient for two low elements. -/
theorem low_first {K : ℕ} (hN : N ^ K = 0) (hNc : Continuous N) (hIc : ∀ ξ, Continuous (I ξ))
    (hMc : ∀ ξ, Continuous (M ξ)) {φ : V →ₗ[ℂ] ℂ} (hφ : Continuous φ) (l p : ℤ) (H : V)
    {a b : ℕ → ℚ} (ha : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (b n : ℂ)) atTop (𝓝 0)) (ha0 : ∀ᶠ n in atTop, a n ≠ 0)
    (hb0 : ∀ᶠ n in atTop, b n ≠ 0)
    (h0 : ∀ᶠ n in atTop, φ (stepG N I M (stepG N I M H (p, b n)) (l, a n)) = 0) :
    φ (M l (M p H)) = 0 := by
  have one : ∀ (ξ : ℤ) {c : ℕ → ℚ} (_ : Tendsto (fun n => (c n : ℂ)) atTop (𝓝 0)) {v : ℕ → V}
      {v0 : V} (_ : Tendsto v atTop (𝓝 v0)), Tendsto (fun n =>
        ex N (c n : ℂ) (((c n : ℂ) • I ξ + M ξ) (ex N (0 - (c n : ℂ)) (v n)))) atTop (𝓝 (M ξ v0)) := by
    intro ξ c hc v v0 hv
    refine tendsto_exG hN hNc hc ?_
    have h1 := tendsto_exG hN hNc (by simpa using hc.const_sub 0) hv
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    simpa using (hc.smul (((hIc ξ).tendsto v0).comp h1)).add (((hMc ξ).tendsto v0).comp h1)
  have h1 := one l ha (one p hb (tendsto_const_nhds (x := H)))
  refine tendsto_nhds_unique ((hφ.tendsto _).comp h1) ?_
  refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
  filter_upwards [h0, ha0, hb0] with n h2 h3 h4
  simp only [Function.comp_apply]
  rw [stepG_smul H p h4, map_smul, map_smul, map_smul, stepG_smul _ l h3, map_smul, map_smul, h2,
    smul_zero, smul_zero]

end low

/-! ### Densities of the last letter -/

/-- Smooth densities. -/
abbrev SD : Type := {φ : ℝ → ℂ // Smooth φ}

/-- States with a density of the last letter. -/
abbrev Dv : Type := SD → Wv

/-- Motion of a density. -/
noncomputable def movD (ξ : ℤ) (φ : SD) : SD := ⟨opA ξ φ.1, opA_smooth ξ φ.2⟩

/-- Insertion of a letter on the left. -/
noncomputable def insD (k : ℕ) (η : ℤ) : End ℂ Dv := (insW k η).compLeft SD

/-- Motion of all letters. -/
noncomputable def motD (ξ : ℤ) : End ℂ Dv where
  toFun G φ := motW ξ (G φ) + G (movD ξ φ)
  map_add' G G' := by funext φ; simp only [Pi.add_apply, map_add]; abel
  map_smul' c G := by funext φ; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]

lemma insD_apply (k : ℕ) (η : ℤ) (G : Dv) (φ : SD) : insD k η G φ = insW k η (G φ) := rfl

lemma motD_apply (ξ : ℤ) (G : Dv) (φ : SD) : motD ξ G φ = motW ξ (G φ) + G (movD ξ φ) := rfl

theorem ops_D (k : ℕ) : Ops (insD k 0) (insD k) motD where
  zero := rfl
  comm ξ hξ η := by
    refine LinearMap.ext fun G => funext fun φ => ?_
    have h := congrArg (fun T : End ℂ Wv => T (G φ)) ((ops_W k).comm ξ hξ η)
    refine Eq.trans ?_ h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, insD_apply, motD_apply,
      map_add]
    abel

lemma insD_pow (k n : ℕ) (G : Dv) (φ : SD) :
    (insD k 0 ^ n : End ℂ Dv) G φ = (insW k 0 ^ n : End ℂ Wv) (G φ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, insD_apply, ih]

lemma insD_nilpotent (k : ℕ) : insD k 0 ^ (k + 1) = 0 := by
  refine LinearMap.ext fun G => funext fun φ => ?_
  rw [insD_pow, insW_nilpotent]; rfl

lemma exD_apply (k : ℕ) (t : ℂ) (G : Dv) (φ : SD) :
    ex (insD k 0) t G φ = ex (insW k 0) t (G φ) := by
  rw [ex_eq_sum (insD_nilpotent k), ex_eq_sum (insW_nilpotent k), LinearMap.sum_apply,
    LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, insD_pow]

lemma cID_apply (k : ℕ) (ξ : ℤ) (φ : SD) : ∀ (i : ℕ) (G : Dv),
    cI (insD k 0) (insD k) i ξ G φ = cI (insW k 0) (insW k) i ξ (G φ)
  | 0, G => by rw [cI_zero, cI_zero]; rfl
  | i + 1, G => by
    rw [cI_succ, cI_succ, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Pi.sub_apply, insD_apply,
      cID_apply k ξ φ i, cID_apply k ξ φ i, insD_apply]

lemma cActD_apply (k : ℕ) (G : Dv) (φ : SD) : ∀ l : List (ℕ × ℤ),
    cAct (insD k 0) (insD k) G l φ = cAct (insW k 0) (insW k) (G φ) l
  | [] => rfl
  | q :: l => by rw [cAct, cAct, cID_apply, cActD_apply k G φ l]

lemma continuous_insD (k : ℕ) (η : ℤ) : Continuous (insD k η) :=
  continuous_pi fun φ => (continuous_insW k η).comp (continuous_apply φ)

lemma continuous_motD (ξ : ℤ) : Continuous (motD ξ) :=
  continuous_pi fun φ => ((continuous_motW ξ).comp (continuous_apply φ)).add (continuous_apply _)

/-! ### From functionals of densities -/

/-- All letters but the last one carry characters. -/
noncomputable def toD (F : DFun) : Dv := fun φ j a =>
  F (j + 1) (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (a i)) φ.1)

lemma snoc_smooth {j : ℕ} (a : Fin j → ℤ) (φ : SD) :
    ∀ i, Smooth (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (a i)) φ.1 i) := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; exact φ.2
  · rw [Fin.snoc_castSucc]; exact ch_smooth _

lemma toD_dcons {k : ℕ} {F : DFun} (hF : Good (k + 1) F) (η : ℤ) :
    toD (dcons (ch η) F) = insD k η (toD F) := by
  funext φ j a
  rw [insD_apply, insW_apply]
  unfold toD dcons
  split_ifs with h
  · congr 1
    rw [Fin.cons_snoc_eq_snoc_cons]
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp
  · exact hF.supp _ _ (by omega)

lemma toD_iter {k : ℕ} {F : DFun} (hF : Good (k + 1) F) (n : ℕ) :
    toD (dI0^[n] F) = (insD k 0 ^ n : End ℂ Dv) (toD F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← dcons_ch_zero, toD_dcons (hF.iter n), ih, pow_succ',
      Module.End.mul_apply]

lemma toD_dExp {k : ℕ} {F : DFun} (hF : Good (k + 1) F) (s : ℝ) :
    toD (dExp (k + 1) s F) = ex (insD k 0) (s : ℂ) (toD F) := by
  have h1 : insD k 0 ^ (k + 1 + 1) = 0 := by rw [pow_succ, insD_nilpotent, zero_mul]
  rw [ex_eq_sum h1, LinearMap.sum_apply]
  funext φ j a
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  change ∑ n ∈ range (k + 1 + 1), (s : ℂ) ^ n / (n.factorial : ℂ) * toD (dI0^[n] F) φ j a = _
  refine sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, ← toD_iter hF n]
  rfl

lemma toD_dU {k : ℕ} {F : DFun} (hF : Good (k + 1) F) (hL : SlotLin F) {ξ : ℤ} (hξ : ξ ≠ 0) (y : ℝ) :
    toD (dU ξ y F) = (insD k ξ + (y : ℂ)⁻¹ • motD ξ) (toD F) := by
  funext φ j a
  have h1 := congrFun (congrFun (congrFun (toD_dcons hF ξ) φ) j) a
  rw [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← h1, motD_apply, Pi.add_apply,
    Pi.add_apply, motW_apply]
  set χ : Fin (j + 1) → ℝ → ℂ := Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (a i)) φ.1 with hχ
  have h2 : ∀ u : Fin j, F (j + 1) (Function.update χ u.castSucc (opA ξ (χ u.castSucc))) =
      (ξ : ℂ)⁻¹ * ((a u : ℂ) * toD F φ j a -
        ((a u + ξ : ℤ) : ℂ) * toD F φ j (Function.update a u (a u + ξ))) := by
    intro u
    have e0 : χ u.castSucc = ch (a u) := by rw [hχ, Fin.snoc_castSucc]
    have e1 : Function.update χ u.castSucc (ch (a u)) = χ := by
      rw [← e0]; exact Function.update_eq_self _ _
    have e2 : Function.update χ u.castSucc (ch (a u + ξ)) = Fin.snoc (α := fun _ => ℝ → ℂ)
        (fun i => ch (Function.update a u (a u + ξ) i)) φ.1 := by
      rw [hχ, ← Fin.snoc_update]
      congr 1
      funext i
      rcases eq_or_ne i u with rfl | hi
      · simp
      · simp [hi]
    rw [e0, opA_ch_eq hξ, hL (j + 1) u.castSucc χ (snoc_smooth a φ) _ _ _ _ (ch_smooth _)
      (ch_smooth _), e1, e2]
    unfold toD
    ring
  have h3 : F (j + 1) (Function.update χ (Fin.last j) (opA ξ (χ (Fin.last j)))) =
      toD F (movD ξ φ) j a := by
    rw [hχ, Fin.snoc_last, Fin.update_snoc_last]; rfl
  rw [← sum_congr rfl fun u _ => h2 u, ← h3, ← Fin.sum_univ_castSucc
    (f := fun u => F (j + 1) (Function.update χ u (opA ξ (χ u))))]
  rfl

/-- The word of operators, for a density of the last letter. -/
theorem toD_dRunB (k : ℕ) : ∀ (l : List (ℤ × ℚ)) (y₀ : ℝ), (∀ q ∈ l, q.1 ≠ 0) →
    ∀ F : DFun, Good (k + 1) F → SlotLin F →
      toD (dRunB (k + 1) 0 y₀ (l.map fun q => (q.1, (q.2 : ℝ))) F) =
        l.foldl (stepG (insD k 0) (insD k) motD) (ex (insD k 0) (y₀ : ℂ) (toD F)) := by
  intro l
  induction l with
  | nil =>
    intro y₀ _ F hF _
    rw [List.map_nil, dRunB, toD_dExp hF, sub_zero, List.foldl_nil]
  | cons q l ih =>
    intro y₀ hl F hF hL
    have hξ : q.1 ≠ 0 := hl q List.mem_cons_self
    rw [List.map_cons, dRunB, ih _ (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _
      ((hF.dExp (k + 1) _).dU _ _) ((hL.dExp (k + 1) _).dU _ _), toD_dU (hF.dExp (k + 1) _)
      (hL.dExp (k + 1) _) hξ, toD_dExp hF, List.foldl_cons]
    have e : ex (insD k 0) (0 - ((q.2 : ℚ) : ℂ)) (ex (insD k 0) (y₀ : ℂ) (toD F)) =
        ex (insD k 0) ((y₀ - (q.2 : ℝ) : ℝ) : ℂ) (toD F) := by
      rw [← Module.End.mul_apply, ← ex_add ⟨_, insD_nilpotent k⟩]
      congr 2; push_cast; ring
    rw [stepG_def, e, Complex.ofReal_ratCast]

lemma motD_toD (k : ℕ) (c : Equiv.Perm (Fin (k + 1)) → ℂ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    motD ξ (toD (dfunOf (k + 1) c)) = 0 := by
  have h1 := toD_dU (good_dfunOf (k + 1) c) (slotLin_dfunOf (k + 1) c) hξ 1
  have h2 := toD_dcons (good_dfunOf (k + 1) c) ξ
  have h3 : toD (dU ξ 1 (dfunOf (k + 1) c)) = toD (dcons (ch ξ) (dfunOf (k + 1) c)) := by
    funext φ j a
    unfold toD dU dcons
    refine add_eq_left.mpr (mul_eq_zero_of_right _ ?_)
    by_cases hj : j = k
    · subst hj
      simp only [dfunOf_self]
      exact sum_Tc_opA c hξ _ fun i => (snoc_smooth a φ i).of_le (by simp)
    · exact sum_eq_zero fun u _ => by simp only [dfunOf, dite_eq_right (by omega : ¬ j + 1 = k + 1)]
  rw [h3, h2, LinearMap.add_apply, left_eq_add, Complex.ofReal_one, inv_one, one_smul] at h1
  exact h1

/-- A condition at the empty sequence on all words of insertions is a condition on all
sequences. -/
lemma words_zero {k : ℕ} : ∀ (n : ℕ) (v : Wv), n ≤ k → (∀ l : List ℤ, insL k v l 0 (fun _ => 0) = 0) →
    ∀ b : Fin n → ℤ, v n b = 0
  | 0, v, _, H, b => by
    rw [show b = fun _ => 0 from funext fun i => i.elim0]; exact H []
  | n + 1, v, hn, H, b => by
    have h1 := words_zero (k := k) n (insW k (b 0) v) (by omega)
      (fun l => by rw [← insL_snoc]; exact H _) (Fin.tail b)
    rwa [insW_apply, if_pos (by omega), Fin.cons_self_tail] at h1

/-- If the functional with the density `h` of the last letter vanishes on all balanced lists of
elements, then all integrals with one other density of the last letter vanish. -/
theorem dens_free {m : ℕ} (c : Equiv.Perm (Fin (m + 1)) → ℂ) (h : SD)
    (H : ∀ E, AdmE E → (E.map fun q => (q.1 : ℚ) / q.2).sum = 0 →
      dRunB (m + 1) 0 1 (E.map fun q => (q.1, (q.2 : ℝ))) (dfunOf (m + 1) c) 1 (fun _ => h.1) = 0)
    (L : Fin m → ℤ) :
    Tc c (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (L i)) (opA 2 (opA (-1) h.1))) = 0 := by
  set w : Dv := toD (dfunOf (m + 1) c) with hw
  have hw0 : ∀ ξ : ℤ, ξ ≠ 0 → motD ξ w = 0 := fun ξ hξ => motD_toD m c hξ
  have hst : ∀ E, AdmE E → (E.map fun q => (q.1 : ℚ) / q.2).sum = 0 →
      stG (insD m 0) (insD m) motD w E h 0 (fun _ => 0) = 0 := by
    intro E hE hs
    have h1 := toD_dRunB m E 1 hE.1 (dfunOf (m + 1) c) (good_dfunOf _ c) (slotLin_dfunOf _ c)
    rw [Complex.ofReal_one] at h1
    unfold stG
    rw [hw, ← h1]
    refine Eq.trans ?_ (H E hE hs)
    unfold toD
    congr 1
  let ev : SD → Dv →ₗ[ℂ] ℂ := fun φ =>
    { toFun := fun G => G φ 0 fun _ => 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have evc : ∀ φ, Continuous (ev φ) := fun φ =>
    (continuous_apply _).comp ((continuous_apply 0).comp (continuous_apply φ))
  have mot0 : ∀ (ξ : ℤ) (G : Dv) (φ : SD), motD ξ G φ 0 (fun _ => 0) = G (movD ξ φ) 0 fun _ => 0 := by
    intro ξ G φ
    rw [motD_apply, Pi.add_apply, Pi.add_apply, motW_apply]
    simp
  set φ' : SD := movD 2 (movD (-1) h) with hφ'
  -- two low elements
  have hA : ∀ E, AdmE E → ev φ' (stG (insD m 0) (insD m) motD w E) = 0 := by
    intro E hE
    set σ : ℚ := (E.map fun e => (e.1 : ℚ) / e.2).sum with hσ
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    let r : ℕ → ℚ := fun n => 2 / (1 - σ / n)
    have hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun n : ℕ => (1 - (σ : ℝ) / n)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).div h1 one_ne_zero
      rw [div_one] at h2
      refine h2.congr fun n => ?_
      simp only [r]; push_cast; rfl
    have ha : Tendsto (fun n : ℕ => (((n : ℚ)⁻¹ : ℚ) : ℝ)) atTop (𝓝 0) := by
      simpa using hinv
    have hb : Tendsto (fun n : ℕ => ((r n * (n : ℚ)⁻¹ : ℚ) : ℝ)) atTop (𝓝 0) := by
      simpa using hr.mul hinv
    have cast : ∀ {u : ℕ → ℚ}, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (u n : ℂ)) atTop (𝓝 0) := by
      intro u hu
      have := (Complex.continuous_ofReal.tendsto 0).comp hu
      rw [Complex.ofReal_zero] at this
      refine this.congr fun n => ?_
      simp
    obtain ⟨z, hz0, hz1, hzE⟩ := exists_low E fun p hp => (hE.2.2 p hp).1
    have hgood : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 < r n ∧ r n * (n : ℚ)⁻¹ < z := by
      filter_upwards [eventually_gt_atTop 0, hr.eventually_const_lt (by norm_num : (1 : ℝ) < 2),
        hb.eventually_lt_const (by exact_mod_cast hz0 : (0 : ℝ) < z)] with n h1 h2 h3
      exact ⟨h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    have h1 := low_first (I := insD m) (M := motD) (insD_nilpotent m) (continuous_insD m 0)
      (continuous_insD m) continuous_motD (evc h) (-1) 2 (stG (insD m 0) (insD m) motD w E)
      (cast ha) (cast hb)
      (hgood.mono fun n hn => inv_ne_zero (by exact_mod_cast hn.1.ne'))
      (hgood.mono fun n hn => mul_ne_zero (by linarith [hn.2.1])
        (inv_ne_zero (by exact_mod_cast hn.1.ne')))
      (by
        filter_upwards [hgood] with n hn
        have hn0 : (0 : ℚ) < n := by exact_mod_cast hn.1
        have hni : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr hn0
        have hlt : (n : ℚ)⁻¹ < r n * (n : ℚ)⁻¹ := by nlinarith [hn.2.1]
        rw [← stG_append, ← stG_append]
        refine hst _ ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr
          ⟨hE.2.1, List.pairwise_singleton _ _, ?_⟩, List.pairwise_singleton _ _, ?_⟩,
          fun p hp => ?_⟩ ?_
        · rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact hE.1 p hp
            · rw [List.mem_singleton.mp hp]; norm_num
          · rw [List.mem_singleton.mp hp]; norm_num
        · intro p hp p' hp'
          rw [List.mem_singleton.mp hp']; exact hn.2.2.trans_le (hzE p hp)
        · intro p hp p' hp'
          rw [List.mem_singleton.mp hp']
          rcases List.mem_append.mp hp with hp | hp
          · exact (hlt.trans hn.2.2).trans_le (hzE p hp)
          · rw [List.mem_singleton.mp hp]; exact hlt
        · rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact hE.2.2 p hp
            · rw [List.mem_singleton.mp hp]
              exact ⟨hni.trans hlt, hn.2.2.trans hz1⟩
          · rw [List.mem_singleton.mp hp]
            exact ⟨hni, (hlt.trans hn.2.2).trans hz1⟩
        · have hd : 1 - σ / n ≠ 0 := by
            intro h0
            have : r n = 0 := by simp only [r]; rw [h0, div_zero]
            linarith [hn.2.1]
          have h5 : (2 : ℚ) / (r n * (n : ℚ)⁻¹) = n * (1 - σ / n) := by
            simp only [r]; field_simp
          rw [List.map_append, List.map_append, List.sum_append, List.sum_append, ← hσ]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          push_cast
          rw [h5]; field_simp; ring)
    change motD (-1) (motD 2 _) h 0 (fun _ => 0) = 0 at h1
    rw [mot0, mot0] at h1
    exact h1
  have hB : ∀ l : List (ℕ × ℤ), (∀ q ∈ l, q.2 ≠ 0) →
      ex (insW m 0) 1 (cAct (insW m 0) (insW m) (w φ') l) 0 (fun _ => 0) = 0 := by
    intro l hl
    have h1 := free_cActG (ops_D m) ⟨_, insD_nilpotent m⟩ hw0 hA l hl
    change ex (insD m 0) 1 _ φ' 0 (fun _ => 0) = 0 at h1
    rwa [exD_apply, cActD_apply] at h1
  have hom : Hom m (w φ') := by
    intro j a hj
    exact dite_eq_right (by intro h; exact hj (by exact_mod_cast Nat.succ_injective h))
  let e0 : Wv →ₗ[ℂ] ℂ :=
    { toFun := fun v => v 0 fun _ => 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : ∀ l : List ℤ, insL m (w φ') l 0 (fun _ => 0) = 0 := by
    intro l
    have h1 := insL_mem (k := m) (w := w φ') l
    change e0 (insL m (w φ') l) = 0
    generalize insL m (w φ') l = v at h1
    induction h1 using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r, l', hl', rfl⟩ := hv
      obtain ⟨m', hm'⟩ := Hom.cAct (k := m) hom l'
      exact pow_of_ex (d := 0) (fun m' hm' u hu => hu 0 _ (by exact_mod_cast hm'.symm)) hm'
        (hB l' hl') r
    | zero => exact map_zero e0
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have hD := words_zero m (w φ') le_rfl hC L
  rw [hw] at hD
  unfold toD at hD
  rw [dfunOf_self] at hD
  exact hD

end LehmerLim
