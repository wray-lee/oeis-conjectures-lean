import Proofs.LehmerPin_Kappa
import Proofs.LehmerPin_Bal0
import Proofs.LehmerPin_Cham

/-!
# The comparison of the last two letters has a constant coefficient

If the state of `c` satisfies the balance condition, then the function `kapP c` is constant
(`kapP_const`): the relation between the frequencies `1` and `2` of the last letter shows that
`kapP c` does not depend on its last letter, and the argument is repeated with one letter less.
-/

open Finset MeasureTheory

namespace LehmerLim

open private smooth_ch from Proofs.LehmerDen_Pair

/-- The density for the last letter. -/
noncomputable def dH (x : ℝ) : ℂ := ch 2 x - ch 1 x

lemma hasDerivAt_dH (x : ℝ) :
    HasDerivAt dH (-(2 * Real.pi * Complex.I) * (2 * ch 2 x - ch 1 x)) x := by
  have h := (hasDerivAt_ch 2 x).sub (hasDerivAt_ch 1 x)
  refine h.congr_deriv ?_
  push_cast; ring

lemma nlc_dH : Nlc dH := by
  intro a b _ hab _ z
  by_contra! h
  have hx : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have h1 : dH =ᶠ[nhds ((a + b) / 2)] fun _ => z :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h
  have h2 := (hasDerivAt_dH ((a + b) / 2)).unique ((hasDerivAt_const _ z).congr_of_eventuallyEq h1)
  have hpi : (-(2 * Real.pi * Complex.I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hpi)
  have h4 := congrArg norm h3
  rw [norm_mul, norm_ch, norm_ch] at h4
  norm_num at h4

lemma snoc_ch {n : ℕ} (L : Fin n → ℤ) (b : ℤ) :
    (fun i => ch ((Fin.snoc (α := fun _ => ℤ) L b : Fin (n + 1) → ℤ) i)) =
      Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (L i)) (ch b) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma resp_smul (k : ℕ) (t : ℂ) :
    Resp k k (LinearMap.graph (t • LinearMap.id : Wv →ₗ[ℂ] Wv)) where
  ins η v v' h := by
    rw [LinearMap.mem_graph_iff] at h ⊢
    change v' = t • v at h
    change insW k η v' = t • insW k η v
    rw [h, map_smul]
  mot ξ _ v v' h := by
    rw [LinearMap.mem_graph_iff] at h ⊢
    change v' = t • v at h
    change motW ξ v' = t • motW ξ v
    rw [h, map_smul]

lemma QZ.smul {m n₀ : ℕ} {t : ℂ} (ht : t ≠ 0) {v : Wv} (h : QZ m n₀ (t • v)) : QZ m n₀ v := by
  intro E p z hE hp hs i hi
  have h1 := h E p z hE hp hs i hi
  have h2 : stE m (t • v) (E ++ [(p, z)]) = t • stE m v (E ++ [(p, z)]) :=
    (resp_smul m t).wRun 0 ((E ++ [(p, z)]).map fun q => (q.1, (q.2 : ℝ))) 1
      (fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact hE.1 q' hq') (v := v) (v' := t • v) rfl
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_left ht

section
variable {m : ℕ} {κ : Equiv.Perm (Fin (m + 1)) → ℂ}

/-- The function without the last letter. -/
noncomputable def dropL (κ : Equiv.Perm (Fin (m + 1)) → ℂ) (ρ : Equiv.Perm (Fin m)) : ℂ :=
  κ (ordOf (Fin.snoc (α := fun _ => ℝ) (rw' ρ) (m : ℝ)))

lemma dropL_eq (h : ∀ w w' : Fin (m + 1) → ℝ, Function.Injective w → Function.Injective w' →
    (∀ i : Fin m, w i.castSucc = w' i.castSucc) → κ (ordOf w) = κ (ordOf w'))
    {w : Fin (m + 1) → ℝ} (hw : Function.Injective w) :
    κ (ordOf w) = dropL κ (ordOf fun i : Fin m => w i.castSucc) := by
  set A : Fin m → ℝ := fun i => w i.castSucc with hA
  have hAi : Function.Injective A := fun i j h => by simpa using hw h
  obtain ⟨t, ht⟩ := exists_far A A
  have ht' : ∀ i, A i < t := fun i => (abs_lt.mp (ht i).1).2
  have hρ : ∀ i, rw' (ordOf A) i < m := fun i => by unfold rw'; exact_mod_cast (ordOf A i).2
  rw [h w (Fin.snoc (α := fun _ => ℝ) A t) hw (snoc_inj hAi fun i => (ht' i).ne)
    fun i => by rw [Fin.snoc_castSucc]]
  unfold dropL
  congr 1
  refine ordOf_eq_of_lt_iff fun i j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp [(ht' j).not_gt, (hρ j).not_gt]
  · simp [ht' i, hρ i]
  · simp [rw'_lt, ordOf_lt_real hAi]

lemma dropL_rel (h : ∀ w w' : Fin (m + 1) → ℝ, Function.Injective w → Function.Injective w' →
    (∀ i : Fin m, w i.castSucc = w' i.castSucc) → κ (ordOf w) = κ (ordOf w')) :
    (fourW (m + 1) κ, fourW m (dropL κ)) ∈ lastRel := by
  intro j a b
  change fourW (m + 1) κ (j + 1) _ = if b = 0 then fourW m (dropL κ) j a else 0
  by_cases hj : j = m
  · subst hj
    have e1 : ∀ x, fourW (j + 1) κ (j + 1) x = Tc κ fun i => ch (x i) := fun x => dite_eq_left rfl
    have e2 : fourW j (dropL κ) j a = Tc (dropL κ) fun i => ch (a i) := dite_eq_left rfl
    rw [e1, e2]
    have h1 : Tc κ (fun i => ch ((Fin.snoc (α := fun _ => ℤ) a b : Fin (j + 1) → ℤ) i)) =
        ∫ w in cube (j + 1), (fun u : Fin j → ℝ => dropL κ (ordOf u) * ∏ i, ch (a i) (u i))
          (fun i => w i.castSucc) * ch b (w (Fin.last j)) := by
      unfold Tc
      refine integral_congr_ae ?_
      filter_upwards [ae_injective_cube (j + 1)] with w hw
      rw [dropL_eq h hw, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    rw [h1, integral_last (fun u : Fin j → ℝ => dropL κ (ordOf u) * ∏ i, ch (a i) (u i)) (ch b),
      integral_ch]
    unfold Tc
    split_ifs <;> simp
  · have e1 : ∀ x, fourW (m + 1) κ (j + 1) x = 0 := fun x => dite_eq_right (by omega)
    have e2 : fourW m (dropL κ) j a = 0 := dite_eq_right hj
    rw [e1, e2, ite_self]

lemma QZ.drop {n₀ : ℕ} {v v' : Wv} (hR : (v, v') ∈ lastRel) (h : QZ (m + 1) n₀ v) :
    QZ m n₀ v' := by
  intro E p z hE hp hs i hi
  have h1 := h E p z hE hp hs (i + 1) (by omega)
  have h2 := (resp_last m).wRun 0 ((E ++ [(p, z)]).map fun q => (q.1, (q.2 : ℝ))) 1
    (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact hE.1 q' hq') hR
  have h3 := h2 i (fun _ => 0) 0
  rw [if_pos rfl] at h3
  have h4 : (Fin.snoc (α := fun _ => ℤ) (fun _ : Fin i => (0 : ℤ)) 0 : Fin (i + 1) → ℤ) =
      fun _ => 0 := by
    funext u
    refine Fin.lastCases ?_ (fun u => ?_) u
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
  rw [h4] at h3
  exact h3.symm.trans h1

end

lemma const_of_QZ : ∀ (m : ℕ) (κ : Equiv.Perm (Fin m) → ℂ) (n₀ : ℕ), 0 < n₀ →
    QZ m n₀ (fourW m κ) → ∀ ρ ρ', κ ρ = κ ρ'
  | 0, κ, _, _, _, ρ, ρ' => by rw [Subsingleton.elim ρ ρ']
  | m + 1, κ, n₀, hn, h, ρ, ρ' => by
    have e1 : ∀ x, fourW (m + 1) κ (m + 1) x = Tc κ fun i => ch (x i) := fun x => dite_eq_left rfl
    have hH : ContDiff ℝ 1 dH := (ch_contDiff 2).sub (ch_contDiff 1)
    have h01 : dH 0 = dH 1 := by simp [dH, ch_zero, ch_one]
    have hT : ∀ L : Fin m → ℤ, Tc κ (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (L i))
        fun x => -deriv dH x) = 0 := by
      intro L
      have h1 := QZ.free hn h (fun j a hj => dite_eq_right (by exact_mod_cast hj))
        (fun ξ hξ => motW_fourW (m + 1) κ hξ) L
      rw [e1, e1, snoc_ch, snoc_ch] at h1
      have h2 : (fun x => -deriv dH x) = fun x => (4 * Real.pi * Complex.I : ℂ) * ch 2 x +
          (-(2 * Real.pi * Complex.I) : ℂ) * ch 1 x := by
        funext x; rw [(hasDerivAt_dH x).deriv]; ring
      have h3 := slotLin_dfunOf (m + 1) κ (m + 1) (Fin.last m)
        (Fin.snoc (α := fun _ => ℝ → ℂ) (fun i => ch (L i)) (ch 0)) (fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_last]; exact smooth_ch 0
          · rw [Fin.snoc_castSucc]; exact smooth_ch _)
        (4 * Real.pi * Complex.I) (-(2 * Real.pi * Complex.I)) (ch 2) (ch 1) (smooth_ch 2)
        (smooth_ch 1)
      rw [Fin.update_snoc_last, Fin.update_snoc_last, Fin.update_snoc_last] at h3
      have e2 : ∀ χ, dfunOf (m + 1) κ (m + 1) χ = Tc κ χ := fun χ => dite_eq_left rfl
      rw [e2, e2, e2] at h3
      rw [h2, h3]
      linear_combination (2 * Real.pi * Complex.I : ℂ) * h1
    have hI : ∀ w w' : Fin (m + 1) → ℝ, Function.Injective w → Function.Injective w' →
        (∀ i : Fin m, w i.castSucc = w' i.castSucc) → κ (ordOf w) = κ (ordOf w') :=
      fun w w' hw hw' hww => last_indep hH h01 nlc_dH hT hw hw' hww
    have h4 := const_of_QZ m (dropL κ) n₀ hn (h.drop (dropL_rel hI))
    rw [← ordOf_rw' ρ, ← ordOf_rw' ρ', dropL_eq hI (rw'_inj ρ), dropL_eq hI (rw'_inj ρ')]
    exact h4 _ _

/-- The coefficient of the comparison of the last two letters is constant. -/
theorem kapP_const {m : ℕ} {c : Equiv.Perm (Fin (m + 2)) → ℂ}
    (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    (h2 : Jin c (Fin.last (m + 1)) (Fin.last m).castSucc) (hw : BalZero (m + 2) (fourW (m + 2) c))
    (ρ ρ' : Equiv.Perm (Fin m)) : kapP c ρ = kapP c ρ' := by
  have hpi : (2 * Real.pi * Complex.I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by simp [Real.pi_ne_zero])
  exact const_of_QZ m (kapP c) _ (Nat.factorial_pos _)
    (QZ.smul hpi (qz_of_bal hw (kapP_rel h1 h2))) ρ ρ'

end LehmerLim
