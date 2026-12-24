import Proofs.LehmerPert
import Proofs.LehmerPin_Merge
import Proofs.LehmerPin_Rel

/-!
# Approximation of limits, and states of short length

If all limits of elements of `L n` are in `S` and `L n` has at least the dimension of `S`, every
element of `S` is a limit of elements of `L n` (`exists_approx`). On states of length at most `k` the
words of operators for `k` and `k + 1` letters agree (`wRun_short`).
-/

open Finset Filter Topology Module

namespace LehmerLim

section
variable {ι : Type*} [Fintype ι]

theorem exists_approx (L : ℕ → Submodule ℂ (ι → ℂ)) (S : Submodule ℂ (ι → ℂ))
    (h : ∀ (u : ℕ → ℕ) (c : ℕ → ι → ℂ) (v : ι → ℂ), Tendsto u atTop atTop →
      (∀ n, c n ∈ L (u n)) → Tendsto c atTop (𝓝 v) → v ∈ S)
    (hd : ∀ᶠ n in atTop, finrank ℂ S ≤ finrank ℂ (L n)) {v : ι → ℂ} (hv : v ∈ S) :
    ∃ g : ℕ → ι → ℂ, (∀ n, g n ∈ L n) ∧ Tendsto g atTop (𝓝 v) := by
  have hne : ∀ n, (L n : Set (ι → ℂ)).Nonempty := fun n => ⟨0, (L n).zero_mem⟩
  choose g hg hgd using fun n => (L n).isClosed_of_finiteDimensional.exists_infDist_eq_dist (hne n) v
  refine ⟨g, hg, ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    refine tendsto_const_nhds.congr fun n => ?_
    have h1 := hgd n
    rw [Metric.infDist_zero_of_mem (L n).zero_mem] at h1
    exact dist_eq_zero.mp h1.symm
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfar⟩ := hcon
  have hfr : ∃ᶠ n in atTop, ε ≤ dist (g n) v ∧ finrank ℂ S ≤ finrank ℂ (L n) :=
    (frequently_atTop.mpr hfar).and_eventually hd
  obtain ⟨u, hu, hP⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨T, hT⟩ := S.exists_isCompl
  let T' : Submodule ℂ (ι → ℂ) := ℂ ∙ v ⊔ T
  have hle : ℂ ∙ v ≤ S := (Submodule.span_singleton_le_iff_mem v S).mpr hv
  have hT' : S ⊓ T' = ℂ ∙ v := by
    rw [inf_comm, sup_inf_assoc_of_le T hle, inf_comm T S, hT.inf_eq_bot, sup_bot_eq]
  have hfin : finrank ℂ T' = 1 + finrank ℂ T := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v) T
    have h2 : ℂ ∙ v ⊓ T = ⊥ := le_bot_iff.mp ((inf_le_inf_right T hle).trans hT.inf_eq_bot.le)
    rw [h2, finrank_bot, add_zero, finrank_span_singleton hv0] at h1
    exact h1
  have key : ∀ n, ∃ x ∈ L (u n) ⊓ T', ‖x‖ = 1 := by
    intro n
    have h1 := (hP n).2
    have h2 := Submodule.finrank_add_eq_of_isCompl hT
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (L (u n)) T'
    have h4 := Submodule.finrank_le (L (u n) ⊔ T')
    have h5 : L (u n) ⊓ T' ≠ ⊥ := fun h0 => by
      rw [h0, finrank_bot] at h3
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h5
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, Submodule.smul_mem _ _ hw, ?_⟩
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  choose c hc hc1 using key
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : ι → ℂ) 1).tendsto_subseq
    (x := c) fun n => by simpa using hc1 n
  have hxS := h (u ∘ ψ) (c ∘ ψ) x (hu.tendsto_atTop.comp hψ.tendsto_atTop)
    (fun n => (hc (ψ n)).1) hlim
  have hxT : x ∈ T' := T'.isClosed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun n => (hc (ψ n)).2)
  have hxv : x ∈ ℂ ∙ v := hT' ▸ (⟨hxS, hxT⟩ : x ∈ S ⊓ T')
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have h6 : Tendsto (fun n => a⁻¹ • c (ψ n)) atTop (𝓝 v) := by
    have := hlim.const_smul a⁻¹
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp h6 ε hε).imp fun N hN => hN N le_rfl
  have h7 := (hP (ψ n)).1
  have h8 : Metric.infDist v (L (u (ψ n)) : Set (ι → ℂ)) ≤ dist v (a⁻¹ • c (ψ n)) :=
    Metric.infDist_le_dist_of_mem ((L _).smul_mem _ (hc (ψ n)).1)
  rw [hgd, dist_comm, dist_comm v] at h8
  linarith

end

/-- Equal states of length at most `k`. -/
def shortRel (k : ℕ) : Submodule ℂ (Wv × Wv) where
  carrier := {p | p.1 = p.2 ∧ ∀ j, k < j → p.2 j = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := fun {p q} hp hq => ⟨by rw [Prod.fst_add, Prod.snd_add, hp.1, hq.1], fun j hj => by
    rw [Prod.snd_add, Pi.add_apply, hp.2 j hj, hq.2 j hj, add_zero]⟩
  smul_mem' := fun c p hp => ⟨by rw [Prod.smul_fst, Prod.smul_snd, hp.1], fun j hj => by
    rw [Prod.smul_snd, Pi.smul_apply, hp.2 j hj, smul_zero]⟩

lemma resp_short (k : ℕ) : Resp (k + 1) k (shortRel k) where
  ins η v v' hv := by
    obtain ⟨h1, h2⟩ := hv
    change v = v' at h1
    change ∀ j, k < j → v' j = 0 at h2
    subst h1
    refine ⟨?_, fun j hj => ?_⟩
    · funext j a
      change insW (k + 1) η v j a = insW k η v j a
      rw [insW_apply, insW_apply]
      by_cases h : j < k
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg h]
        split_ifs
        · rw [h2 (j + 1) (by omega)]; rfl
        · rfl
    · funext a
      change insW k η v j a = 0
      rw [insW_apply, if_neg (by omega)]
  mot ξ hξ v v' hv := by
    obtain ⟨h1, h2⟩ := hv
    change v = v' at h1
    change ∀ j, k < j → v' j = 0 at h2
    subst h1
    refine ⟨rfl, fun j hj => ?_⟩
    funext a
    change motW ξ v j a = 0
    rw [motW_apply, h2 j hj]
    simp

lemma wRun_short {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (b y₀ : ℝ) (l : List (ℤ × ℝ))
    (hl : ∀ q ∈ l, q.1 ≠ 0) :
    wRun (k + 1) b y₀ l (fourW k c) = wRun k b y₀ l (fourW k c) :=
  ((resp_short k).wRun b l y₀ hl (v := fourW k c) (v' := fourW k c)
    ⟨rfl, fun j hj => funext fun a => dif_neg (by omega)⟩).1

lemma wRun_sub (k : ℕ) (b : ℝ) : ∀ (l : List (ℤ × ℝ)) (y₀ : ℝ) (v w : Wv),
    wRun k b y₀ l (v - w) = wRun k b y₀ l v - wRun k b y₀ l w
  | [], y₀, v, w => map_sub _ v w
  | (ξ, y) :: l, y₀, v, w => by
    simp only [wRun, map_sub]
    exact wRun_sub k b l y _ _

/-- The balance condition for the difference of two states with equal limit functionals. -/
lemma balZero_of_val {k : ℕ} {ρ : Equiv.Perm (Fin (k + 1)) → ℂ} {β : Equiv.Perm (Fin k) → ℂ}
    (h : ∀ e : PinData, e.val (k + 1) ρ = e.val k β) :
    BalZero (k + 1) (fourW (k + 1) ρ - fourW k β) := by
  intro e
  have hl : ∀ q ∈ e.word, q.1 ≠ 0 := fun q hq => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact e.bal.ne i
  have h1 := h e
  rw [PinData.val, PinData.val, dRunB_ch _ _ _ _ hl, dRunB_ch _ _ _ _ hl] at h1
  rw [wRun_sub, wRun_short β _ _ _ hl, Pi.sub_apply, Pi.sub_apply, h1, sub_self]

end LehmerLim
