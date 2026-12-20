import Proofs.Leaper_DiagThresh
import Proofs.Leaper_Diag2
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Genuine classification at the diagonal threshold `n = 6a+3`

For `a ≥ 3` every tour at `n = 6a+3` equals the turn tour or the straight
tour (the explicit `cycleEdges` built from `turnList` / `straightList` in
`Leaper_DiagThresh`); the two are distinct. For `a = 2` (`n = 15`) the same
holds with `turnList15` / `straightList15`. Uniformly: for `a ≥ 2` every
tour is one of the two exhibited tours, the two are distinct, hence there
are exactly two tours.

This is the non-vacuous replacement for `diagThresh_classify` (whose
conclusion is a tautology `(e∈E₁↔e∈E₂) ∨ E₁≠E₂`). Route: in family `(X,X)`
resp. `(Y,Y)` the *whole* indicator row of any tour is pinned blockwise by
already-exported forcing (forced block, `B₂` run, `B₃` tables, Lemma W′,
mirror forced block, tail sweeps); the two exhibited tours are then seen to
have exactly families `(X,X)` / `(Y,Y)` (their rows differ only in
`[2a,4a)`). Row equality upgrades via `edgeFinset_eq_of_ind`.
-/

namespace Leaper

variable {a : ℕ}

/-! ## The two exhibited tours, named -/

/-- Turn tour edge set (`a ≥ 3`): the `cycleEdges` of `turnList`. -/
noncomputable def turnTour (a : ℕ) (ha : 3 ≤ a) :
    Finset (Sym2 (Fin (6 * a + 3))) :=
  have hne : turnList a ha ≠ [] := by
    intro hnil
    unfold turnList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := turnVals_length ha
    rw [hnil] at this
    simp at this
  cycleEdges (turnList a ha) hne
    (chain_pmap_fin (by omega) (turnVals_chain ha) _)
    (by
      have hgl : ((turnList a ha).getLast hne).val = a + 1 := by
        show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
        exact (getLast_pmap_fin_val _ _ _ _).trans (turnVals_getLast ha)
      have hhd : ((turnList a ha).head hne).val = 0 := by
        show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
        exact (head_pmap_fin_val _ _ (by simp [turnVals]) _).trans (show (turnVals a).head _ = 0 from rfl)
      rw [piGraph_adj]
      refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
      intro heq
      have := congrArg Fin.val heq
      omega)

/-- Straight tour edge set (`a ≥ 3`): the `cycleEdges` of `straightList`. -/
noncomputable def straightTour (a : ℕ) (ha : 3 ≤ a) :
    Finset (Sym2 (Fin (6 * a + 3))) :=
  have hne : straightList a ha ≠ [] := by
    intro hnil
    unfold straightList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := straightVals_length ha
    rw [hnil] at this
    simp at this
  cycleEdges (straightList a ha) hne
    (chain_pmap_fin (by omega) (straightVals_chain ha) _)
    (by
      have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
        show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
        exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
      have hhd : ((straightList a ha).head hne).val = 0 := by
        show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
        exact (head_pmap_fin_val _ _ (by simp [straightVals]) _).trans (show (straightVals a).head _ = 0 from rfl)
      rw [piGraph_adj]
      refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
      intro heq
      have := congrArg Fin.val heq
      omega)

theorem turnTour_isTour (ha : 3 ≤ a) :
    IsTour (piGraph a (a + 1) (6 * a + 3)) (turnTour a ha) := by
  have hne : turnList a ha ≠ [] := by
    intro hnil
    unfold turnList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := turnVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (turnList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (turnVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((turnList a ha).getLast hne) ((turnList a ha).head hne) := by
    have hgl : ((turnList a ha).getLast hne).val = a + 1 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (turnVals_getLast ha)
    have hhd : ((turnList a ha).head hne).val = 0 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [turnVals]) _).trans (show (turnVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  unfold turnTour
  exact isTour_of_listCycle hne hchain hclose
    (nodup_pmap_fin (turnVals_nodup ha) _)
    (by unfold turnList; rw [List.length_pmap]; exact turnVals_length ha)
    (by omega)

theorem straightTour_isTour (ha : 3 ≤ a) :
    IsTour (piGraph a (a + 1) (6 * a + 3)) (straightTour a ha) := by
  have hne : straightList a ha ≠ [] := by
    intro hnil
    unfold straightList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := straightVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (straightList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (straightVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((straightList a ha).getLast hne) ((straightList a ha).head hne) := by
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have hhd : ((straightList a ha).head hne).val = 0 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [straightVals]) _).trans (show (straightVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  unfold straightTour
  exact isTour_of_listCycle hne hchain hclose
    (nodup_pmap_fin (straightVals_nodup ha) _)
    (by unfold straightList; rw [List.length_pmap]; exact straightVals_length ha)
    (by omega)

/-- The separator edge is in the turn tour (consecutive in `turnVals`). -/
theorem turnTour_sep_mem (ha : 3 ≤ a) :
    s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∈ turnTour a ha := by
  have hne : turnList a ha ≠ [] := by
    intro hnil
    unfold turnList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := turnVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (turnList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (turnVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((turnList a ha).getLast hne) ((turnList a ha).head hne) := by
    have hgl : ((turnList a ha).getLast hne).val = a + 1 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (turnVals_getLast ha)
    have hhd : ((turnList a ha).head hne).val = 0 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [turnVals]) _).trans (show (turnVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  have hinfix : [⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩] <:+: turnList a ha := by
    have hval : [3 * a + 1, 4 * a + 1] <:+: turnVals a := by
      refine ⟨[0, a, 2 * a + 1], [5 * a + 2, 6 * a + 2] ++ dSeg a ++ mSeg a ++ lSeg a, ?_⟩
      unfold turnVals
      simp only [List.append_assoc]
      rfl
    unfold turnList
    exact infix_pmap_fin_of _ _ _ hval
  exact mem_cycleEdges_of_chain hne hchain hclose (Or.inl hinfix)

/-- The separator edge is not in the straight tour. -/
theorem straightTour_sep_notMem (ha : 3 ≤ a) :
    s(⟨3 * a + 1, by omega⟩, ⟨4 * a + 1, by omega⟩) ∉ straightTour a ha := by
  have hne : straightList a ha ≠ [] := by
    intro hnil
    unfold straightList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := straightVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (straightList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (straightVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((straightList a ha).getLast hne) ((straightList a ha).head hne) := by
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have hhd : ((straightList a ha).head hne).val = 0 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [straightVals]) _).trans (show (straightVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  apply notMem_cycleEdges hne hchain hclose
  · intro hin
    exact straightVals_not_infix ha (infix_pmap_fin _ hin)
  · intro hin
    exact straightVals_not_infix' ha (infix_pmap_fin _ hin)
  · intro hcon
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have h1 : 3 * a + 1 = ((straightList a ha).getLast hne).val := congrArg Fin.val hcon.1
    omega
  · intro hcon
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have h1 : 4 * a + 1 = ((straightList a ha).getLast hne).val := congrArg Fin.val hcon.1
    omega

theorem turnTour_ne_straightTour (ha : 3 ≤ a) :
    turnTour a ha ≠ straightTour a ha :=
  tour_ne_of_mem_notMem (turnTour_sep_mem ha) (straightTour_sep_notMem ha)

/-! ## Family extraction (promoted from `diagThresh_classify` internals) -/

/-- φ extraction: `(x_{2a}, y_{2a})` is X or Y. -/
theorem fam_phi {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a) :
    (indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0) ∨
    (indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1) := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
  have hf := diag_forced_block hdeg hsub (by omega) (by omega)
  rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
    if_pos (by omega : a + 1 ≤ 2 * a),
    show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs
  have h1 := indA_le_one (E := E) a (2 * a)
  have h2 := indB_le_one (E := E) (a + 1) (2 * a)
  by_cases hc : indA E a (2 * a) = 1
  · exact Or.inl ⟨hc, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- ψ extraction: `(x_{2a+1}, y_{2a+1})` is X or Y. -/
theorem fam_psi {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a) :
    (indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) ∨
    (indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
  rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
    if_pos (by omega : a + 1 ≤ 2 * a + 1),
    show 2 * a + 1 - (a + 1) = a by omega, hyB,
    (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs
  have h1 := indA_le_one (E := E) a (2 * a + 1)
  have h2 := indB_le_one (E := E) (a + 1) (2 * a + 1)
  by_cases hc : indA E a (2 * a + 1) = 1
  · exact Or.inl ⟨hc, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-! ## Tail pinning for every tour -/

/-- Mirrored forced block, right-end form: for `j < a`, the reflected factor's
forced block at `j` reads `(x_{5a+2-j}, y_{5a+1-j}) = (1,1)` in `E`.
Covers positions `[4a+3, 5a+2]` (x) and frontier `y` at `5a+1`. -/
theorem tour_mirror_block {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a) :
    ∀ j < a, indA E a (5 * a + 2 - j) = 1 ∧ indB E (a + 1) (5 * a + 1 - j) = 1 := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hdeg' : ∀ v : Fin (6 * a + 3), degIn (reflEdges E) v = 2 := fun v => by
    rw [degIn_reflEdges]; exact hdeg _
  have hsub' := reflEdges_subset hsub
  have hf := diag_forced_block hdeg' hsub' (by omega) (by omega)
  intro j hj
  have h1 := indB_reflEdges (E := E) (a := a) (n := 6 * a + 3) (i := j) (by omega)
  have h2 := indA_reflEdges (E := E) (a := a) (n := 6 * a + 3) (i := j) (by omega)
  rw [(hf j hj).2] at h1
  rw [(hf j hj).1] at h2
  have e1 : 6 * a + 3 - 1 - (a + 1) - j = 5 * a + 1 - j := by omega
  have e2 : 6 * a + 3 - 1 - a - j = 5 * a + 2 - j := by omega
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h2.symm, h1.symm⟩

/-- Tail positions with no out-edges are `0` (needs `a ≥ 1` for the
`6a + a ≥ 6a+3` ones). -/
theorem tour_out_zero {E : Finset (Sym2 (Fin (6 * a + 3)))} (ha : 3 ≤ a) :
    indA E a (5 * a + 3) = 0 ∧ indA E a (5 * a + 4) = 0 ∧
      indA E a (6 * a) = 0 ∧ indA E a (6 * a + 1) = 0 ∧ indA E a (6 * a + 2) = 0 ∧
      indB E (a + 1) (5 * a + 2) = 0 ∧ indB E (a + 1) (5 * a + 3) = 0 ∧
      indB E (a + 1) (6 * a) = 0 ∧ indB E (a + 1) (6 * a + 1) = 0 ∧
      indB E (a + 1) (6 * a + 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold indA; rw [dif_neg (by omega : ¬ 5 * a + 3 + a < 6 * a + 3)]
  · unfold indA; rw [dif_neg (by omega : ¬ 5 * a + 4 + a < 6 * a + 3)]
  · unfold indA; rw [dif_neg (by omega : ¬ 6 * a + a < 6 * a + 3)]
  · unfold indA; rw [dif_neg (by omega : ¬ 6 * a + 1 + a < 6 * a + 3)]
  · unfold indA; rw [dif_neg (by omega : ¬ 6 * a + 2 + a < 6 * a + 3)]
  · unfold indB; rw [dif_neg (by omega : ¬ 5 * a + 2 + (a + 1) < 6 * a + 3)]
  · unfold indB; rw [dif_neg (by omega : ¬ 5 * a + 3 + (a + 1) < 6 * a + 3)]
  · unfold indB; rw [dif_neg (by omega : ¬ 6 * a + (a + 1) < 6 * a + 3)]
  · unfold indB; rw [dif_neg (by omega : ¬ 6 * a + 1 + (a + 1) < 6 * a + 3)]
  · unfold indB; rw [dif_neg (by omega : ¬ 6 * a + 2 + (a + 1) < 6 * a + 3)]

/-- Common tail: `x` on `[5a,6a)` is `1,1,...` from mirror + sweeps at
`6a,6a+1,6a+2`; `y` on `[5a,5a+2]` is `1,1,1`;
`x` on `[4a+3,5a+2]` is `1` (mirror); `x_{4a+2}=0`, `y_{4a+2}=1`, `x_{4a+3}=1`,
`y_{4a+1}=1` (W′); plus `y_{5a+1}=1` (mirror at `j=0`).
Also `x_{5a+2}=1` (mirror `j=0`) and `x_{5a}=1`, `y_{5a}=1` from tail sweeps. -/
theorem tour_common_tail {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a) :
    (∀ i, 5 * a ≤ i → i < 5 * a + 3 → indA E a i = 1) ∧
    indB E (a + 1) (5 * a) = 1 ∧ indB E (a + 1) (5 * a + 1) = 1 ∧
    indB E (a + 1) (5 * a + 2) = 0 ∧
    (∀ i, 4 * a + 3 ≤ i → i ≤ 5 * a + 2 → indA E a i = 1) ∧
    indA E a (4 * a + 2) = 0 ∧ indB E (a + 1) (4 * a + 2) = 1 ∧
    indA E a (4 * a + 3) = 1 ∧ indB E (a + 1) (4 * a + 1) = 1 ∧
    indA E a (5 * a + 2) = 1 ∧
    (∀ i, 4 * a + 2 ≤ i → i < 5 * a → indB E (a + 1) i = 1) := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hmb := tour_mirror_block htour ha
  have hW' := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
  rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
  rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
  have hz := tour_out_zero (E := E) (a := a) ha
  obtain ⟨hx53, hx54, hx60, hx61, hx62, hy52, hy53, hy60, hy61, hy62⟩ := hz
  have ht6a : indA E a (5 * a) + indB E (a + 1) (5 * a - 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a), show 6 * a - a = 5 * a by omega,
      if_pos (by omega : a + 1 ≤ 6 * a),
      show 6 * a - (a + 1) = 5 * a - 1 by omega, hx60, hy60] at hs
    exact hs
  have ht6a1 : indA E a (5 * a + 1) + indB E (a + 1) (5 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a + 1), show 6 * a + 1 - a = 5 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 6 * a + 1),
      show 6 * a + 1 - (a + 1) = 5 * a by omega, hx61, hy61] at hs
    exact hs
  have ht6a2 : indA E a (5 * a + 2) + indB E (a + 1) (5 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a + 2), show 6 * a + 2 - a = 5 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 6 * a + 2),
      show 6 * a + 2 - (a + 1) = 5 * a + 1 by omega, hx62, hy62] at hs
    exact hs
  have hx52 : indA E a (5 * a + 2) = 1 := (hmb 0 (by omega)).1
  have hy51 : indB E (a + 1) (5 * a + 1) = 1 := (hmb 0 (by omega)).2
  have hy50 : indB E (a + 1) (5 * a) = 1 := by
    have hb1 := indA_le_one (E := E) a (5 * a + 1)
    have hb2 := indB_le_one (E := E) (a + 1) (5 * a)
    omega
  have hx51 : indA E a (5 * a + 1) = 1 := by omega
  have hx50 : indA E a (5 * a) = 1 := by
    have hb1 := indA_le_one (E := E) a (5 * a)
    have hb2 := indB_le_one (E := E) (a + 1) (5 * a - 1)
    have hb3 := indB_le_one (E := E) (a + 1) (5 * a)
    omega
  have hy5am1 : indB E (a + 1) (5 * a - 1) = 1 := by omega
  -- x on [5a,6a): for i in range, i = 5a+2-j for j = 5a+2-i < a when i ≥ 4a+3;
  -- remaining i in [5a, 4a+3) empty since a≥3 gives 5a ≥ 4a+3.
  have hxB5 : ∀ i, 5 * a ≤ i → i < 5 * a + 3 → indA E a i = 1 := by
    intro i hi1 hi2
    have hj : 5 * a + 2 - i < a := by omega
    have := (hmb (5 * a + 2 - i) hj).1
    rwa [show 5 * a + 2 - (5 * a + 2 - i) = i by omega] at this
  have hxB4 : ∀ i, 4 * a + 3 ≤ i → i ≤ 5 * a + 2 → indA E a i = 1 := by
    intro i hi1 hi2
    have hj : 5 * a + 2 - i < a := by omega
    have := (hmb (5 * a + 2 - i) hj).1
    rwa [show 5 * a + 2 - (5 * a + 2 - i) = i by omega] at this
  have hyB4 : ∀ i, 4 * a + 2 ≤ i → i < 5 * a → indB E (a + 1) i = 1 := by
    intro i hi1 hi2
    by_cases h52 : i = 4 * a + 2
    · subst h52; exact hy2
    · by_cases h51 : i = 5 * a + 1 ∨ i = 5 * a
      · rcases h51 with rfl | rfl
        · exact hy51
        · exact hy50
      · -- i in [4a+3, 5a): y_i = mirror y at j = 5a+1-i < a
        have hj : 5 * a + 1 - i < a := by omega
        have := (hmb (5 * a + 1 - i) hj).2
        rwa [show 5 * a + 1 - (5 * a + 1 - i) = i by omega] at this
  exact ⟨hxB5, hy50, hy51, hy52, hxB4, hx0, hy2, hx3, hy1, hx52, hyB4⟩

/-! ## Row pinning, family `(X,X)` and `(Y,Y)` -/

/- Family `(X,X)`: the θ's are forced to `X,X,X` and the B₄ frontier values
are `x_{4a}=0,y_{4a}=0,x_{4a+1}=0,y_{4a+1}=1,x_{4a+2}=0,y_{4a+2}=1`,
`y_{5a-1}=1`. This is the row content of `diagThresh_XX_tour`'s proof
(`hs4a/hs4a1/hs4a2/hs4a3/hs5am1` + `ht6a` + W′), exported at row level. -/

/-! ## Families of the exhibited tours -/

/-- Consecutive entries of `turnVals` give cycle edges of `turnTour`:
value infix `[x,y]` lifts to `Fin` infix via `infix_pmap_fin_of`. -/
theorem turnTour_edge_of_infix {x y : ℕ} (hx : x < 6 * a + 3) (hy : y < 6 * a + 3)
    (ha : 3 ≤ a) (hin : [x, y] <:+: turnVals a) :
    s((⟨x, hx⟩ : Fin (6 * a + 3)), ⟨y, hy⟩) ∈ turnTour a ha := by
  have hne : turnList a ha ≠ [] := by
    intro hnil
    unfold turnList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := turnVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (turnList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (turnVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((turnList a ha).getLast hne) ((turnList a ha).head hne) := by
    have hgl : ((turnList a ha).getLast hne).val = a + 1 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (turnVals_getLast ha)
    have hhd : ((turnList a ha).head hne).val = 0 := by
      show (((turnVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [turnVals]) _).trans (show (turnVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  have hinfix : [(⟨x, hx⟩ : Fin (6 * a + 3)), ⟨y, hy⟩] <:+: turnList a ha := by
    unfold turnList
    exact infix_pmap_fin_of _ hx hy hin
  exact mem_cycleEdges_of_chain hne hchain hclose (Or.inl hinfix)

/-- Consecutive entries of `straightVals` give cycle edges of `straightTour`. -/
theorem straightTour_edge_of_infix {x y : ℕ} (hx : x < 6 * a + 3) (hy : y < 6 * a + 3)
    (ha : 3 ≤ a) (hin : [x, y] <:+: straightVals a) :
    s((⟨x, hx⟩ : Fin (6 * a + 3)), ⟨y, hy⟩) ∈ straightTour a ha := by
  have hne : straightList a ha ≠ [] := by
    intro hnil
    unfold straightList at hnil
    rw [List.pmap_eq_nil_iff] at hnil
    have := straightVals_length ha
    rw [hnil] at this
    simp at this
  have hchain : (straightList a ha).IsChain (piGraph a (a + 1) (6 * a + 3)).Adj :=
    chain_pmap_fin (by omega) (straightVals_chain ha) _
  have hclose : (piGraph a (a + 1) (6 * a + 3)).Adj
      ((straightList a ha).getLast hne) ((straightList a ha).head hne) := by
    have hgl : ((straightList a ha).getLast hne).val = a + 1 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).getLast hne).val = a + 1
      exact (getLast_pmap_fin_val _ _ _ _).trans (straightVals_getLast ha)
    have hhd : ((straightList a ha).head hne).val = 0 := by
      show (((straightVals a).pmap (fun v hv => (⟨v, hv⟩ : Fin (6 * a + 3))) _).head hne).val = 0
      exact (head_pmap_fin_val _ _ (by simp [straightVals]) _).trans (show (straightVals a).head _ = 0 from rfl)
    rw [piGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by omega)))⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  have hinfix : [(⟨x, hx⟩ : Fin (6 * a + 3)), ⟨y, hy⟩] <:+: straightList a ha := by
    unfold straightList
    exact infix_pmap_fin_of _ hx hy hin
  exact mem_cycleEdges_of_chain hne hchain hclose (Or.inl hinfix)

/-- φ x-part of `turnTour`: edge `(2a,3a)` is consecutive in `turnVals`
(the `U` segment ends `... 2a+1, 3a+1 ...`; wait — (2a,3a) occurs in `lSeg`
as `(2a, a)`?? No: `lSeg` head is `[2a]` followed by `(a-1,2a-1)`; the pair
`(2a,3a)` is the junction `dSeg` last `(4a+2, 3a)` → no. Directly: `mSeg`
contains `(3a+2,2a+2)`,... The a-edge `(2a,3a)` arises as `lSeg`'s closing
pair? Simplest: use the segment junction `mSeg` last `3a` followed by
`lSeg` head `2a` — that is edge `(3a,2a)` = same Sym2. Value infix
`[3a,2a]` at the `mSeg ++ lSeg` junction. -/
theorem turnTour_x2a (ha : 3 ≤ a) : indA (turnTour a ha) a (2 * a) = 1 := by
  rw [indA_eq_one_iff (show 2 * a + a < 6 * a + 3 by omega)]
  have hmem : s((⟨3 * a, by omega⟩ : Fin (6 * a + 3)), ⟨2 * a, by omega⟩) ∈
      turnTour a ha := by
    apply turnTour_edge_of_infix (by omega) (by omega) ha
    have hm : mSeg a = (List.range (a - 2)).flatMap
        (fun k => [3 * a + (k + 2), 2 * a + (k + 2)]) ++ [4 * a, 3 * a] := by
      have hsucc : ∀ m : ℕ, List.range (m + 1) = List.range m ++ [m] :=
        fun m => List.range_succ (n := m)
      unfold mSeg
      have e : a - 1 = (a - 2) + 1 := by omega
      rw [e, hsucc, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have ek : a - 2 + 2 = a := by omega
      rw [ek]
      have e1 : 3 * a + a = 4 * a := by omega
      have e2 : 2 * a + a = 3 * a := by omega
      rw [e1, e2]
    refine ⟨[0, a, 2 * a + 1, 3 * a + 1, 4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a ++
      (List.range (a - 2)).flatMap (fun k => [3 * a + (k + 2), 2 * a + (k + 2)]) ++ [4 * a],
      (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a]), ?_⟩
    unfold turnVals lSeg
    rw [hm]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have heq : (⟨3 * a, by omega⟩ : Fin (6 * a + 3)) = ⟨2 * a + a, by omega⟩ := by
    apply Fin.ext
    show 3 * a = 2 * a + a
    omega
  rw [heq] at hmem
  have hswap : s((⟨2 * a + a, by omega⟩ : Fin (6 * a + 3)), ⟨2 * a, by omega⟩) =
      s((⟨2 * a, by omega⟩ : Fin (6 * a + 3)), ⟨2 * a + a, by omega⟩) := Sym2.eq_swap
  rw [hswap] at hmem
  exact hmem

/-- ψ x-part of `turnTour`: edge `(2a+1,3a+1)` is consecutive in `U`. -/
theorem turnTour_x2a1 (ha : 3 ≤ a) : indA (turnTour a ha) a (2 * a + 1) = 1 := by
  rw [indA_eq_one_iff (show 2 * a + 1 + a < 6 * a + 3 by omega)]
  have hmem := turnTour_edge_of_infix (x := 2 * a + 1) (y := 3 * a + 1)
    (by omega) (by omega) ha (by
    refine ⟨[0, a], [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a ++ mSeg a ++ lSeg a, ?_⟩
    unfold turnVals
    simp only [List.append_assoc]
    rfl)
  have heq : (⟨3 * a + 1, by omega⟩ : Fin (6 * a + 3)) = ⟨2 * a + 1 + a, by omega⟩ := by
    apply Fin.ext
    show 3 * a + 1 = 2 * a + 1 + a
    omega
  rwa [heq] at hmem

/-- φ/ψ of `turnTour` are X: x-parts from consecutive pairs, y-parts from
`sweep_at_pos` at `2a,2a+1` (past x_a=0, y_{a-1}=1 resp. y_a=1, x_{a+1}=0
via `diag_tour_left_end` on `turnTour` itself) + ≤1 bounds. -/
theorem turnTour_famXX (ha : 3 ≤ a) :
    (indA (turnTour a ha) a (2 * a) = 1 ∧ indB (turnTour a ha) (a + 1) (2 * a) = 0) ∧
    (indA (turnTour a ha) a (2 * a + 1) = 1 ∧ indB (turnTour a ha) (a + 1) (2 * a + 1) = 0) := by
  have hT := turnTour_isTour ha
  have hdeg := degEqTwo_of_tour hT
  have hsub := tour_subset_edgeFinset hT
  have hleft := diag_tour_left_end hdeg hT (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hx2a := turnTour_x2a ha
  have hx2a1 := turnTour_x2a1 ha
  have hs2a := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
  have hf := diag_forced_block hdeg hsub (by omega) (by omega)
  rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
    if_pos (by omega : a + 1 ≤ 2 * a),
    show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs2a
  have hs2a1 := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
  rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
    if_pos (by omega : a + 1 ≤ 2 * a + 1),
    show 2 * a + 1 - (a + 1) = a by omega, hyB,
    (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs2a1
  have h1 := indB_le_one (E := turnTour a ha) (a + 1) (2 * a)
  have h2 := indB_le_one (E := turnTour a ha) (a + 1) (2 * a + 1)
  exact ⟨⟨hx2a, by omega⟩, ⟨hx2a1, by omega⟩⟩

/-- φ x-part of `straightTour`: edge `(3a+2,2a+1)`... the a-edge at `2a`
is absent; instead use degree: `x_{2a}+y_{2a}=1` (sweep) and
`y_{2a}=1` from consecutive pair `(2a+1,3a+2)` is a (a+1)-edge?? Pair
`(2a+1, 3a+2)`: diff a+1, so `y_{2a+1}=1` (ψ), and `(3a+2,2a+2)` in mSeg
gives `x_{2a+2}=1`. For φ: pair `(2a,3a)`? In straightVals, `2a` occurs
only in `[3a+1,2a]` segment, neighbours `3a+1` (diff a+1: y_{2a}=1) and
next `a-1` (diff a+1: y_{a-1}). So `y_{2a}=1`, hence `x_{2a}=0` by sweep.
Similarly `y_{2a+1}=1` from mSeg head pair `(3a+2,2a+2)`?? That pair is
diff a: x_{2a+2}. For ψ y: value `2a+1` in U′ segment `[0,a,2a+1]` followed
by mSeg head `3a+2`: diff a+1, so `y_{2a+1}=1`. -/
theorem straightTour_famYY (ha : 3 ≤ a) :
    (indA (straightTour a ha) a (2 * a) = 0 ∧ indB (straightTour a ha) (a + 1) (2 * a) = 1) ∧
    (indA (straightTour a ha) a (2 * a + 1) = 0 ∧ indB (straightTour a ha) (a + 1) (2 * a + 1) = 1) := by
  have hT := straightTour_isTour ha
  have hdeg := degEqTwo_of_tour hT
  have hsub := tour_subset_edgeFinset hT
  have hleft := diag_tour_left_end hdeg hT (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hf := diag_forced_block hdeg hsub (by omega) (by omega)
  have hs2a := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
  rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
    if_pos (by omega : a + 1 ≤ 2 * a),
    show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs2a
  have hs2a1 := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
  rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
    if_pos (by omega : a + 1 ≤ 2 * a + 1),
    show 2 * a + 1 - (a + 1) = a by omega, hyB,
    (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs2a1
  have hy2a : indB (straightTour a ha) (a + 1) (2 * a) = 1 := by
    rw [indB_eq_one_iff (show 2 * a + (a + 1) < 6 * a + 3 by omega)]
    have hmem : s((⟨3 * a + 1, by omega⟩ : Fin (6 * a + 3)), ⟨2 * a, by omega⟩) ∈
        straightTour a ha := by
      apply straightTour_edge_of_infix (by omega) (by omega) ha
      refine ⟨[0, a, 2 * a + 1] ++ mSeg a ++ [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a,
        (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a]), ?_⟩
      unfold straightVals
      simp only [List.append_assoc]
    have heq2 : (⟨3 * a + 1, by omega⟩ : Fin (6 * a + 3)) =
        ⟨2 * a + (a + 1), by omega⟩ := by
      apply Fin.ext
      show 3 * a + 1 = 2 * a + (a + 1)
      omega
    rw [heq2] at hmem
    have hswap : s((⟨2 * a + (a + 1), by omega⟩ : Fin (6 * a + 3)), ⟨2 * a, by omega⟩) =
        s((⟨2 * a, by omega⟩ : Fin (6 * a + 3)), ⟨2 * a + (a + 1), by omega⟩) :=
      Sym2.eq_swap
    rwa [hswap] at hmem
  have hy2a1 : indB (straightTour a ha) (a + 1) (2 * a + 1) = 1 := by
    rw [indB_eq_one_iff (show 2 * a + 1 + (a + 1) < 6 * a + 3 by omega)]
    have hmem := straightTour_edge_of_infix (x := 2 * a + 1) (y := 3 * a + 2)
      (by omega) (by omega) ha (by
      refine ⟨[0, a], [2 * a + 2] ++
          (List.range (a - 2)).flatMap (fun k => [3 * a + (k + 1 + 2), 2 * a + (k + 1 + 2)]) ++
        [4 * a + 1, 5 * a + 2, 6 * a + 2] ++ dSeg a ++ [3 * a + 1, 2 * a] ++
        (List.range (a - 1)).flatMap (fun k => [a - 1 - k, a - 1 - k + a]), ?_⟩
      unfold straightVals mSeg
      have hmhead : (List.range (a - 1)).flatMap (fun k => [3 * a + (k + 2), 2 * a + (k + 2)]) =
          [3 * a + 2, 2 * a + 2] ++ (List.range (a - 2)).flatMap
            (fun k => [3 * a + (k + 1 + 2), 2 * a + (k + 1 + 2)]) := by
        have h1 : ∀ m, (List.range (m + 1)).flatMap (fun k => [3 * a + (k + 2), 2 * a + (k + 2)]) =
            [3 * a + 2, 2 * a + 2] ++ (List.range m).flatMap
              (fun k => [3 * a + (k + 1 + 2), 2 * a + (k + 1 + 2)]) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ (n := m + 1)]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            rw [ih, List.range_succ (n := m)]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, ← List.append_assoc]
        have e : a - 1 = (a - 2) + 1 := by omega
        nth_rewrite 1 [e]
        exact h1 _
      rw [hmhead]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
    have heq : (⟨3 * a + 2, by omega⟩ : Fin (6 * a + 3)) =
        ⟨2 * a + 1 + (a + 1), by omega⟩ := by
      apply Fin.ext
      show 3 * a + 2 = 2 * a + 1 + (a + 1)
      omega
    rwa [heq] at hmem
  have h1 := indA_le_one (E := straightTour a ha) a (2 * a)
  have h2 := indA_le_one (E := straightTour a ha) a (2 * a + 1)
  exact ⟨⟨by omega, hy2a⟩, ⟨by omega, hy2a1⟩⟩


theorem xx_row {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a)
    (hphi : indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0)
    (hpsi : indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) :
    indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 0 ∧
      indA E a (3 * a + 1) = 1 ∧ indB E (a + 1) (3 * a + 1) = 0 ∧
      indA E a (3 * a + 2) = 1 ∧ indB E (a + 1) (3 * a + 2) = 0 ∧
      indA E a (4 * a) = 0 ∧ indB E (a + 1) (4 * a) = 0 ∧
      indB E (a + 1) (5 * a - 1) = 1 := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  obtain ⟨hbin, hrun3⟩ := diag_B3_XX hdeg hsub ha (by omega) hzero hphi hpsi hrun
  have hsum0 := hbin 0 (by rw [Finset.mem_range]; omega)
  have hsum1 := hbin 1 (by rw [Finset.mem_range]; omega)
  have hsum2 := hbin 2 (by rw [Finset.mem_range]; omega)
  simp only [Nat.add_zero] at hsum0
  have hW'c := diag_Wprime_cases hdeg hsub (by omega) (by omega)
  have hW'v := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'v
  have hx41 : indA E a (4 * a + 1) = 0 := by
    rcases hW'c with ⟨-, hA⟩ | ⟨-, -, -, -, h41⟩
    · omega
    · rwa [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at h41
  rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
  rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
  rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
  have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
    have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
    rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
  have hb : ∀ i : ℕ, indA E a i ≤ 1 ∧ indB E (a + 1) i ≤ 1 :=
    fun i => ⟨indA_le_one a i, indB_le_one (a + 1) i⟩
  have hs4a : indA E a (3 * a) + indB E (a + 1) (3 * a - 1) +
      indA E a (4 * a) + indB E (a + 1) (4 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
      if_pos (by omega : a + 1 ≤ 4 * a),
      show 4 * a - (a + 1) = 3 * a - 1 by omega] at hs
    exact hs
  have hs4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) +
      indA E a (4 * a + 1) + indB E (a + 1) (4 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
    exact hs
  have hs4a2 : indA E a (3 * a + 2) + indB E (a + 1) (3 * a + 1) +
      indA E a (4 * a + 2) + indB E (a + 1) (4 * a + 2) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 2), show 4 * a + 2 - a = 3 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 2),
      show 4 * a + 2 - (a + 1) = 3 * a + 1 by omega] at hs
    exact hs
  have hs4a3 : indA E a (3 * a + 3) + indB E (a + 1) (3 * a + 2) +
      indA E a (4 * a + 3) + indB E (a + 1) (4 * a + 3) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 3) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 3), show 4 * a + 3 - a = 3 * a + 3 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 3),
      show 4 * a + 3 - (a + 1) = 3 * a + 2 by omega] at hs
    exact hs
  have hs5am1 : indA E a (4 * a - 1) + indB E (a + 1) (4 * a - 2) +
      indA E a (5 * a - 1) + indB E (a + 1) (5 * a - 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a - 1) (by omega)
    rw [if_pos (by omega : a ≤ 5 * a - 1), show 5 * a - 1 - a = 4 * a - 1 by omega,
      if_pos (by omega : a + 1 ≤ 5 * a - 1),
      show 5 * a - 1 - (a + 1) = 4 * a - 2 by omega] at hs
    exact hs
  have hs5a : indA E a (4 * a) + indB E (a + 1) (4 * a - 1) +
      indA E a (5 * a) + indB E (a + 1) (5 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a) (by omega)
    rw [if_pos (by omega : a ≤ 5 * a), show 5 * a - a = 4 * a by omega,
      if_pos (by omega : a + 1 ≤ 5 * a),
      show 5 * a - (a + 1) = 4 * a - 1 by omega] at hs
    exact hs
  have hs5a1 : indA E a (4 * a + 1) + indB E (a + 1) (4 * a) +
      indA E a (5 * a + 1) + indB E (a + 1) (5 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 5 * a + 1),
      show 5 * a + 1 - (a + 1) = 4 * a by omega] at hs
    exact hs
  have ht6a : indA E a (5 * a) + indB E (a + 1) (5 * a - 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a), show 6 * a - a = 5 * a by omega,
      if_pos (by omega : a + 1 ≤ 6 * a),
      show 6 * a - (a + 1) = 5 * a - 1 by omega] at hs
    have hxout : indA E a (6 * a) = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ 6 * a + a < 6 * a + 3)]
    have hyout : indB E (a + 1) (6 * a) = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ 6 * a + (a + 1) < 6 * a + 3)]
    omega
  have ht6a1 : indA E a (5 * a + 1) + indB E (a + 1) (5 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a + 1), show 6 * a + 1 - a = 5 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 6 * a + 1),
      show 6 * a + 1 - (a + 1) = 5 * a by omega] at hs
    have hxout : indA E a (6 * a + 1) = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ 6 * a + 1 + a < 6 * a + 3)]
    have hyout : indB E (a + 1) (6 * a + 1) = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ 6 * a + 1 + (a + 1) < 6 * a + 3)]
    omega
  have ht6a2 : indA E a (5 * a + 2) + indB E (a + 1) (5 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 6 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 6 * a + 2), show 6 * a + 2 - a = 5 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 6 * a + 2),
      show 6 * a + 2 - (a + 1) = 5 * a + 1 by omega] at hs
    have hxout : indA E a (6 * a + 2) = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ 6 * a + 2 + a < 6 * a + 3)]
    have hyout : indB E (a + 1) (6 * a + 2) = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ 6 * a + 2 + (a + 1) < 6 * a + 3)]
    omega
  have hy5am1 : 5 ≤ a ∨ a = 3 → indB E (a + 1) (5 * a - 1) = 1 := by
    intro hcase
    by_cases ha5 : 5 ≤ a
    · have hx1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).1
      have hy2 := (hrun3 (a - 2) (by rw [Finset.mem_Ico]; omega)).2
      rw [show 3 * a + (a - 1) = 4 * a - 1 by omega] at hx1
      rw [show 3 * a + (a - 2) = 4 * a - 2 by omega] at hy2
      have hb1 : indA E a (5 * a - 1) ≤ 1 := (hb _).1
      have hb2 : indB E (a + 1) (5 * a - 1) ≤ 1 := (hb _).2
      omega
    · have ha3 : a = 3 := by omega
      subst ha3
      have hidx : (5 * (3 : ℕ) - 1) = 4 * 3 + 2 := by omega
      rwa [hidx]
  by_cases htheta0 : indA E a (3 * a) = 1
  · have hx31 : indA E a (3 * a + 1) = 1 := by
      have hb1 : indA E a (4 * a + 1) ≤ 1 := (hb _).1
      have hb2 : indB E (a + 1) (4 * a + 1) ≤ 1 := (hb _).2
      have hb3 : indA E a (3 * a + 1) ≤ 1 := (hb _).1
      have hb4 : indB E (a + 1) (3 * a) ≤ 1 := (hb _).2
      omega
    have hx32 : indA E a (3 * a + 2) = 1 := by
      have hb1 : indA E a (4 * a + 2) ≤ 1 := (hb _).1
      have hb2 : indB E (a + 1) (4 * a + 2) ≤ 1 := (hb _).2
      have hb3 : indA E a (3 * a + 2) ≤ 1 := (hb _).1
      have hb4 : indB E (a + 1) (3 * a + 1) ≤ 1 := (hb _).2
      omega
    have hy5 : indB E (a + 1) (5 * a - 1) = 1 ∨ a = 4 := by
      by_cases ha4 : a = 4
      · exact Or.inr ha4
      · by_cases ha5 : 5 ≤ a
        · exact Or.inl (hy5am1 (Or.inl ha5))
        · have ha3 : a = 3 := by omega
          exact Or.inl (hy5am1 (Or.inr ha3))
    have hx4a0 : indA E a (4 * a) = 0 := by
      have hb1 := (hb (4 * a)).1
      have hb2 := (hb (4 * a)).2
      rcases hy5 with hy5 | ha4
      · omega
      · -- a = 4: hs5am1 at 19 with hx3 (x19=1), hs5a, ht6a force chain
        subst ha4
        have hb5a : indA E 4 (5 * 4) ≤ 1 := (hb _).1
        have hb4a1y2 : indB E (4 + 1) (4 * 4 + 1) ≤ 1 := (hb _).2
        have hb4a3y : indB E (4 + 1) (4 * 4 + 3) ≤ 1 := (hb _).2
        have hb3ax : indA E 4 (3 * 4) ≤ 1 := (hb _).1
        have hb3ay : indB E (4 + 1) (3 * 4) ≤ 1 := (hb _).2
        have hb3a1x : indA E 4 (3 * 4 + 1) ≤ 1 := (hb _).1
        have hb3a1y : indB E (4 + 1) (3 * 4 + 1) ≤ 1 := (hb _).2
        have hb3a2x : indA E 4 (3 * 4 + 2) ≤ 1 := (hb _).1
        have hb3a2y : indB E (4 + 1) (3 * 4 + 2) ≤ 1 := (hb _).2
        have hb3a3y : indB E (4 + 1) (3 * 4 + 3) ≤ 1 := (hb _).2
        have hy4am1v : indB E (4 + 1) (4 * 4 - 1) ≤ 1 := (hb _).2
        have hb5a1x : indA E 4 (5 * 4 + 1) ≤ 1 := (hb _).1
        have hb5a1y : indB E (4 + 1) (5 * 4 + 1) ≤ 1 := (hb _).2
        have hb5a2x : indA E 4 (5 * 4 + 2) ≤ 1 := (hb _).1
        have hb4ax : indA E 4 (4 * 4) ≤ 1 := (hb _).1
        have hb4ay : indB E (4 + 1) (4 * 4) ≤ 1 := (hb _).2
        have hb4a2x : indA E 4 (4 * 4 + 2) ≤ 1 := (hb _).1
        have hb4a2y : indB E (4 + 1) (4 * 4 + 2) ≤ 1 := (hb _).2
        have hb4a3x : indA E 4 (4 * 4 + 3) ≤ 1 := (hb _).1
        have hb5am1x : indA E 4 (5 * 4 - 1) ≤ 1 := (hb _).1
        have hy15 : indB E (4 + 1) (4 * 4 - 1) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
          simpa using h1
        have hx15 : indA E 4 (4 * 4 - 1) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
          simpa using h1
        have hx19 : indA E 4 (5 * 4 - 1) = 1 := hx3
        have hy18 : indB E (4 + 1) (4 * 4 + 2) ≤ 1 := (hb _).2
        have hy19 : indB E (4 + 1) (5 * 4 - 1) ≤ 1 := (hb _).2
        omega
    have hy4a0 : indB E (a + 1) (4 * a) = 0 := by
      have hb1 := (hb (4 * a)).1
      have hb2 := (hb (4 * a)).2
      omega
    refine ⟨htheta0, by omega, hx31, by omega, hx32, by omega, hx4a0, hy4a0, ?_⟩
    rcases hy5 with hy5a | ha4
    · exact hy5a
    · subst ha4
      have hx19 : indA E 4 (5 * 4 - 1) = 1 := hx3
      have hb2 : indB E (4 + 1) (5 * 4 - 1) ≤ 1 := (hb _).2
      have hb1 : indA E 4 (5 * 4 - 1) ≤ 1 := (hb _).1
      have hb5ax : indA E 4 (5 * 4) ≤ 1 := (hb _).1
      have hb5ay : indB E (4 + 1) (5 * 4) ≤ 1 := (hb _).2
      have hy15 : indB E (4 + 1) (4 * 4 - 1) = 0 := by
        have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
        simpa using h1
      have hx15 : indA E 4 (4 * 4 - 1) = 0 := by
        have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
        simpa using h1
      omega
  · exfalso
    have hb5a : indA E a (5 * a) ≤ 1 := (hb _).1
    have hb5a1x : indA E a (5 * a + 1) ≤ 1 := (hb _).1
    have hb5a1y : indB E (a + 1) (5 * a + 1) ≤ 1 := (hb _).2
    have hb5a2x : indA E a (5 * a + 2) ≤ 1 := (hb _).1
    have hb4ax : indA E a (4 * a) ≤ 1 := (hb _).1
    have hb4ay : indB E (a + 1) (4 * a) ≤ 1 := (hb _).2
    have hb4a1x : indA E a (4 * a + 1) ≤ 1 := (hb _).1
    have hb4a1y : indB E (a + 1) (4 * a + 1) ≤ 1 := (hb _).2
    have hb4a2x : indA E a (4 * a + 2) ≤ 1 := (hb _).1
    have hb4a2y : indB E (a + 1) (4 * a + 2) ≤ 1 := (hb _).2
    have hb4a3x : indA E a (4 * a + 3) ≤ 1 := (hb _).1
    have hb4a3y : indB E (a + 1) (4 * a + 3) ≤ 1 := (hb _).2
    have hb5am1x : indA E a (5 * a - 1) ≤ 1 := (hb _).1
    have hb3ax : indA E a (3 * a) ≤ 1 := (hb _).1
    have hb3ay : indB E (a + 1) (3 * a) ≤ 1 := (hb _).2
    have hb3a1x : indA E a (3 * a + 1) ≤ 1 := (hb _).1
    have hb3a1y : indB E (a + 1) (3 * a + 1) ≤ 1 := (hb _).2
    have hb3a2x : indA E a (3 * a + 2) ≤ 1 := (hb _).1
    have hb3a2y : indB E (a + 1) (3 * a + 2) ≤ 1 := (hb _).2
    have hb3a3y : indB E (a + 1) (3 * a + 3) ≤ 1 := (hb _).2
    have hy4am1v : indB E (a + 1) (4 * a - 1) ≤ 1 := (hb _).2
    have hx3a3m1 : indA E a (4 * a - 1) ≤ 1 := (hb _).1
    have hy4am2 : indB E (a + 1) (4 * a - 2) ≤ 1 := (hb _).2
    by_cases ha5 : 5 ≤ a
    · have hy5 := hy5am1 (Or.inl ha5)
      have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
        have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
        rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
      have hx3a3 : indA E a (3 * a + 3) = 0 := by
        have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
        simpa using h1
      by_cases hx4a : indA E a (4 * a) = 1
      · omega
      · omega
    · by_cases ha4 : a = 4
      · subst ha4
        have hy4am1 : indB E (4 + 1) (4 * 4 - 1) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
          simpa using h1
        have hx3a3 : indA E 4 (3 * 4 + 3) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
          simpa using h1
        have hx15 : indA E 4 (4 * 4 - 1) = 0 := hx3a3
        have hx19 : indA E 4 (5 * 4 - 1) = 1 := hx3
        by_cases hx4a : indA E 4 (4 * 4) = 1
        · omega
        · omega
      · have ha3 : a = 3 := by omega
        subst ha3
        have hy5 := hy5am1 (Or.inr rfl)
        by_cases hx4a : indA E 3 (4 * 3) = 1
        · omega
        · omega

/-- Family `(Y,Y)`: θ at `3a+1` is forced to Y (mirror of `diagThresh_YY_tour`). -/
theorem yy_row {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a)
    (hphi : indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1)
    (hpsi : indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) :
    indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 1 ∧
      indA E a (3 * a + 1) = 0 ∧ indB E (a + 1) (3 * a + 1) = 1 ∧
      indA E a (4 * a) = 0 ∧ indB E (a + 1) (4 * a) = 0 := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  obtain ⟨hx3a, hy3a, htheta, hrun3⟩ :=
    diag_B3_YY hdeg hsub ha (by omega) hzero hphi hpsi hrun
  have hW' := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
  rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
  have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
    have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
    rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
  have hs4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) +
      indA E a (4 * a + 1) + indB E (a + 1) (4 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
    exact hs
  have hs4a : indA E a (3 * a) + indB E (a + 1) (3 * a - 1) +
      indA E a (4 * a) + indB E (a + 1) (4 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
      if_pos (by omega : a + 1 ≤ 4 * a),
      show 4 * a - (a + 1) = 3 * a - 1 by omega] at hs
    exact hs
  rcases htheta with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩
  · exfalso
    have hb : indA E a (4 * a + 1) ≤ 1 := indA_le_one a _
    omega
  · have hx51le := indA_le_one (E := E) a (4 * a + 1)
    have hy4ale := indB_le_one (E := E) (a + 1) (4 * a)
    have hx4ale := indA_le_one (E := E) a (4 * a)
    exact ⟨hx3a, hy3a, hth1, hth2, by omega, by omega⟩

/-! ## Main rows -/

/-- Common part of both rows in family `(X,X)` and `(Y,Y)`, plus the
family-specific `[2a,4a)` values. Concludes ∀i equality of the a-indicator
resp. (a+1)-indicator between any `(X,X)` tour and `turnTour`, and any
`(Y,Y)` tour and `straightTour`, once the exhibited tours' families are
known (`turnTour_famXX`, `straightTour_famYY` below). -/
theorem xx_eq_turnTour {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a)
    (hphi : indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0)
    (hpsi : indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) :
    E = turnTour a ha := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hsubT := tour_subset_edgeFinset (turnTour_isTour ha)
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  obtain ⟨hbin, hrun3⟩ := diag_B3_XX hdeg hsub ha (by omega) hzero hphi hpsi hrun
  obtain ⟨hx30, hy30, hx31, hy31, hx32, hy32, hx40, hy40, hy5am1⟩ :=
    xx_row htour ha hphi hpsi
  obtain ⟨hxB5, hy50, hy51, hy52, hxB4, hx42, hy42, hx43, hy41, hx52, hyB4⟩ :=
    tour_common_tail htour ha
  have hz := tour_out_zero (E := E) (a := a) ha
  apply edgeFinset_eq_of_ind hsub hsubT
  · intro i
    -- a-indicator: E vs turnTour. turnTour is a tour in family XX (proved
    -- below via cycleEdges adjacency); its row is pinned by the same
    -- lemmas, so equality reduces to both sides equal to the block values.
    -- We obtain turnTour's row from `turnTour_famXX` + `xx_row` +
    -- `tour_common_tail` applied to it (no cycleEdges computation).
    have hT := turnTour_isTour ha
    obtain ⟨tphi, tpsi⟩ := turnTour_famXX ha
    obtain ⟨thx30, thy30, thx31, thy31, thx32, thy32, thx40, thy40, thy5am1⟩ :=
      xx_row hT ha tphi tpsi
    obtain ⟨thxB5, thy50, thy51, thy52, thxB4, thx42, thy42, thx43, thy41, thx52, thyB4⟩ :=
      tour_common_tail hT ha
    have hTleft := diag_tour_left_end (degEqTwo_of_tour hT) hT (by omega)
    obtain ⟨thxB, thyB, thzero⟩ := hTleft
    have hTforced := diag_forced_block (degEqTwo_of_tour hT)
      (tour_subset_edgeFinset hT) (by omega) (by omega)
    have hEforced := diag_forced_block hdeg hsub (by omega) (by omega)
    have hTrun := diag_B2_run (degEqTwo_of_tour hT) (tour_subset_edgeFinset hT)
      (by omega) (by omega) ⟨thxB, thyB⟩ thzero
    obtain ⟨thbin, thrun3⟩ := diag_B3_XX (degEqTwo_of_tour hT)
      (tour_subset_edgeFinset hT) ha (by omega) thzero tphi tpsi hTrun
    have hzT := tour_out_zero (E := turnTour a ha) (a := a) ha
    by_cases hi : i < a
    · rw [(hEforced i hi).1, (hTforced i hi).1]
    · by_cases hi2 : i = a
      · subst hi2; rw [hxB, thxB]
      · by_cases hi3 : i < 2 * a
        · rw [(hzero i (by rw [Finset.mem_Ico]; omega)).1,
            (thzero i (by rw [Finset.mem_Ico]; omega)).1]
        · by_cases hi4 : i < 3 * a
          · by_cases h2a : i = 2 * a
            · subst h2a; rw [hphi.1, tphi.1]
            · by_cases h2a1 : i = 2 * a + 1
              · subst h2a1; rw [hpsi.1, tpsi.1]
              · have htE : i - 2 * a ∈ Finset.Ico 2 a := by
                  rw [Finset.mem_Ico]; omega
                have h1 := (hrun (i - 2 * a) htE).1
                have h2 := (hTrun (i - 2 * a) htE).1
                rw [show 2 * a + (i - 2 * a) = i by omega] at h1 h2
                rw [h1, h2]
          · by_cases hi5 : i < 4 * a
            · by_cases h3a : i = 3 * a
              · subst h3a; rw [hx30, thx30]
              · by_cases h3a1 : i = 3 * a + 1
                · subst h3a1; rw [hx31, thx31]
                · by_cases h3a2 : i = 3 * a + 2
                  · subst h3a2; rw [hx32, thx32]
                  · have ht3 : i - 3 * a ∈ Finset.Ico 3 a := by
                      rw [Finset.mem_Ico]; omega
                    have h1 := (hrun3 (i - 3 * a) ht3).1
                    have h2 := (thrun3 (i - 3 * a) ht3).1
                    rw [show 3 * a + (i - 3 * a) = i by omega] at h1 h2
                    rw [h1, h2]
            · by_cases hi6 : i < 5 * a
              · by_cases h4a : i = 4 * a
                · subst h4a; rw [hx40, thx40]
                · by_cases h4a2 : i = 4 * a + 2
                  · subst h4a2; rw [hx42, thx42]
                  · by_cases h4a1 : i = 4 * a + 1
                    · subst h4a1
                      have hbE := indA_le_one (E := E) a (4 * a + 1)
                      have hbT := indA_le_one (E := turnTour a ha) a (4 * a + 1)
                      -- both x_{4a+1} = 0 by sweep at 4a+1 with W′ `hy1`
                      have eE : indA E a (4 * a + 1) = 0 := by
                        have hWv := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
                        obtain ⟨hy1, hx0, hy2, hx3⟩ := hWv
                        rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
                        rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
                        rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
                        have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub
                          (i := 4 * a + 1) (by omega)
                        rw [if_pos (by omega : a ≤ 4 * a + 1),
                          show 4 * a + 1 - a = 3 * a + 1 by omega,
                          if_pos (by omega : a + 1 ≤ 4 * a + 1),
                          show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
                        have hb1 : indA E a (4 * a + 1) ≤ 1 := indA_le_one a _
                        have hb2 : indB E (a + 1) (3 * a) ≤ 1 := indB_le_one (a + 1) _
                        have hb3 : indA E a (3 * a + 1) ≤ 1 := indA_le_one a _
                        have heqy : indB E (a + 1) (3 * a) = 0 := hy30
                        omega
                      have eT : indA (turnTour a ha) a (4 * a + 1) = 0 := by
                        have hWv := diag_Wprime_tour_values (degEqTwo_of_tour hT) hT
                          (by omega) (by omega)
                        obtain ⟨hy1, hx0, hy2, hx3⟩ := hWv
                        rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
                        rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
                        rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
                        have hthx31 : indA (turnTour a ha) a (3 * a + 1) = 1 := thx31
                        have hthy31 : indB (turnTour a ha) (a + 1) (3 * a + 1) = 0 := thy31
                        have hs := sweep_at_pos (by omega : 1 ≤ a) (degEqTwo_of_tour hT)
                          (tour_subset_edgeFinset hT) (i := 4 * a + 1) (by omega)
                        rw [if_pos (by omega : a ≤ 4 * a + 1),
                          show 4 * a + 1 - a = 3 * a + 1 by omega,
                          if_pos (by omega : a + 1 ≤ 4 * a + 1),
                          show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
                        have hb1 : indA (turnTour a ha) a (4 * a + 1) ≤ 1 := indA_le_one a _
                        have hb2 : indB (turnTour a ha) (a + 1) (3 * a) ≤ 1 :=
                          indB_le_one (a + 1) _
                        have hb3 : indA (turnTour a ha) a (3 * a + 1) ≤ 1 := indA_le_one a _
                        have heqx : indA (turnTour a ha) a (3 * a + 1) = 1 := thx31
                        omega
                      rw [eE, eT]
                    · have h1 : 4 * a + 3 ≤ i := by omega
                      have h2 : i ≤ 5 * a + 2 := by omega
                      rw [hxB4 i h1 h2, thxB4 i h1 h2]
              · by_cases hi7 : i < 6 * a
                · by_cases hi7b : i < 5 * a + 3
                  · rw [hxB5 i (by omega) hi7b, thxB5 i (by omega) hi7b]
                  · have e1 : indA E a i = 0 := by
                      unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                    have e2 : indA (turnTour a ha) a i = 0 := by
                      unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                    rw [e1, e2]
                · by_cases hi8 : i = 6 * a
                  · subst hi8; rw [hz.2.2.1, hzT.2.2.1]
                  · by_cases hi9 : i = 6 * a + 1
                    · subst hi9; rw [hz.2.2.2.1, hzT.2.2.2.1]
                    · by_cases hi10 : i = 6 * a + 2
                      · subst hi10; rw [hz.2.2.2.2.1, hzT.2.2.2.2.1]
                      · -- i > 6a+2: both zero by dif_neg
                        have e1 : indA E a i = 0 := by
                          unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                        have e2 : indA (turnTour a ha) a i = 0 := by
                          unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                        rw [e1, e2]
  · intro i
    have hT := turnTour_isTour ha
    obtain ⟨tphi, tpsi⟩ := turnTour_famXX ha
    obtain ⟨thx30, thy30, thx31, thy31, thx32, thy32, thx40, thy40, thy5am1⟩ :=
      xx_row hT ha tphi tpsi
    obtain ⟨thxB5, thy50, thy51, thy52, thxB4, thx42, thy42, thx43, thy41, thx52, thyB4⟩ :=
      tour_common_tail hT ha
    have hTleft := diag_tour_left_end (degEqTwo_of_tour hT) hT (by omega)
    obtain ⟨thxB, thyB, thzero⟩ := hTleft
    have hTforced := diag_forced_block (degEqTwo_of_tour hT)
      (tour_subset_edgeFinset hT) (by omega) (by omega)
    have hEforced := diag_forced_block hdeg hsub (by omega) (by omega)
    have hTrun := diag_B2_run (degEqTwo_of_tour hT) (tour_subset_edgeFinset hT)
      (by omega) (by omega) ⟨thxB, thyB⟩ thzero
    obtain ⟨thbin, thrun3⟩ := diag_B3_XX (degEqTwo_of_tour hT)
      (tour_subset_edgeFinset hT) ha (by omega) thzero tphi tpsi hTrun
    have hzT := tour_out_zero (E := turnTour a ha) (a := a) ha
    by_cases hi : i < a
    · rw [(hEforced i hi).2, (hTforced i hi).2]
    · by_cases hi2 : i = a
      · subst hi2; rw [hyB, thyB]
      · by_cases hi3 : i < 2 * a
        · rw [(hzero i (by rw [Finset.mem_Ico]; omega)).2,
            (thzero i (by rw [Finset.mem_Ico]; omega)).2]
        · by_cases hi4 : i < 3 * a
          · by_cases h2a : i = 2 * a
            · subst h2a; rw [hphi.2, tphi.2]
            · by_cases h2a1 : i = 2 * a + 1
              · subst h2a1; rw [hpsi.2, tpsi.2]
              · have htE : i - 2 * a ∈ Finset.Ico 2 a := by
                  rw [Finset.mem_Ico]; omega
                have h1 := (hrun (i - 2 * a) htE).2
                have h2 := (hTrun (i - 2 * a) htE).2
                rw [show 2 * a + (i - 2 * a) = i by omega] at h1 h2
                rw [h1, h2]
          · by_cases hi5 : i < 4 * a
            · by_cases h3a : i = 3 * a
              · subst h3a; rw [hy30, thy30]
              · by_cases h3a1 : i = 3 * a + 1
                · subst h3a1; rw [hy31, thy31]
                · by_cases h3a2 : i = 3 * a + 2
                  · subst h3a2; rw [hy32, thy32]
                  · have ht3 : i - 3 * a ∈ Finset.Ico 3 a := by
                      rw [Finset.mem_Ico]; omega
                    have h1 := (hrun3 (i - 3 * a) ht3).2
                    have h2 := (thrun3 (i - 3 * a) ht3).2
                    rw [show 3 * a + (i - 3 * a) = i by omega] at h1 h2
                    rw [h1, h2]
            · by_cases hi6 : i < 5 * a
              · by_cases h4a : i = 4 * a
                · subst h4a; rw [hy40, thy40]
                · by_cases h4a1 : i = 4 * a + 1
                  · subst h4a1; rw [hy41, thy41]
                  · by_cases h4a2 : i = 4 * a + 2
                    · subst h4a2; rw [hy42, thy42]
                    · rw [hyB4 i (by omega) hi6, thyB4 i (by omega) hi6]
              · by_cases hi7 : i < 5 * a + 2
                · by_cases h50 : i = 5 * a
                  · subst h50; rw [hy50, thy50]
                  · by_cases h51 : i = 5 * a + 1
                    · subst h51; rw [hy51, thy51]
                    · -- i = 5a+2 handled below; here hi7 gives i ≤ 5a+1
                      omega
                · by_cases hi8 : i = 5 * a + 2
                  · subst hi8; rw [hy52, thy52]
                  · by_cases hi9 : i < 6 * a
                    · -- y on [5a+3,6a): zero by dif_neg when i+a+1 ≥ 6a+3
                      have e1 : indB E (a + 1) i = 0 := by
                        unfold indB
                        rw [dif_neg (by omega : ¬ i + (a + 1) < 6 * a + 3)]
                      have e2 : indB (turnTour a ha) (a + 1) i = 0 := by
                        unfold indB
                        rw [dif_neg (by omega : ¬ i + (a + 1) < 6 * a + 3)]
                      rw [e1, e2]
                    · have e1 : indB E (a + 1) i = 0 := by
                        unfold indB
                        rw [dif_neg (by omega : ¬ i + (a + 1) < 6 * a + 3)]
                      have e2 : indB (turnTour a ha) (a + 1) i = 0 := by
                        unfold indB
                        rw [dif_neg (by omega : ¬ i + (a + 1) < 6 * a + 3)]
                      rw [e1, e2]

/-! ## YY classification -/

/-- Family `(Y,Y)`: any tour equals `straightTour`. Same blockwise route as
`xx_eq_turnTour`: both rows pinned by `yy_row`/`tour_common_tail`/`B₂/B₃`
tables/forced block/zero block, family of `straightTour` from
`straightTour_famYY`. -/
theorem yy_eq_straightTour {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) (ha : 3 ≤ a)
    (hphi : indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1)
    (hpsi : indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) :
    E = straightTour a ha := by
  have hdeg := degEqTwo_of_tour htour
  have hsub := tour_subset_edgeFinset htour
  have hsubS := tour_subset_edgeFinset (straightTour_isTour ha)
  have hleft := diag_tour_left_end hdeg htour (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  obtain ⟨hx30, hy30, hx31, hy31, hx40, hy40⟩ :=
    yy_row htour ha hphi hpsi
  obtain ⟨hxB5, hy50, hy51, hy52, hxB4, hx42, hy42, hx43, hy41, hx52, hyB4⟩ :=
    tour_common_tail htour ha
  have hz := tour_out_zero (E := E) (a := a) ha
  -- straightTour's row data, from the same lemmas applied to it
  have hS := straightTour_isTour ha
  have hSdeg := degEqTwo_of_tour hS
  have hSsub := tour_subset_edgeFinset hS
  obtain ⟨sphi, spsi⟩ := straightTour_famYY ha
  obtain ⟨shx30, shy30, shx31, shy31, shx40, shy40⟩ :=
    yy_row hS ha sphi spsi
  obtain ⟨shxB5, shy50, shy51, shy52, shxB4, shx42, shy42, shx43, shy41, shx52, shyB4⟩ :=
    tour_common_tail hS ha
  have hSleft := diag_tour_left_end hSdeg hS (by omega)
  obtain ⟨shxB, shyB, shzero⟩ := hSleft
  have hSforced := diag_forced_block hSdeg hSsub (by omega) (by omega)
  have hEforced := diag_forced_block hdeg hsub (by omega) (by omega)
  have hSrun := diag_B2_run hSdeg hSsub (by omega) (by omega) ⟨shxB, shyB⟩ shzero
  obtain ⟨shx3a, shy3a, shtheta, shrun3⟩ :=
    diag_B3_YY hSdeg hSsub ha (by omega) shzero sphi spsi hSrun
  obtain ⟨ehx3a, ehy3a, ehttheta, ehrun3⟩ :=
    diag_B3_YY hdeg hsub ha (by omega) hzero hphi hpsi hrun
  have hzS := tour_out_zero (E := straightTour a ha) (a := a) ha
  apply edgeFinset_eq_of_ind hsub hsubS
  · intro i
    by_cases hi : i < a
    · rw [(hEforced i hi).1, (hSforced i hi).1]
    · by_cases hi2 : i = a
      · subst hi2; rw [hxB, shxB]
      · by_cases hi3 : i < 2 * a
        · rw [(hzero i (by rw [Finset.mem_Ico]; omega)).1,
            (shzero i (by rw [Finset.mem_Ico]; omega)).1]
        · by_cases hi4 : i < 3 * a
          · by_cases h2a : i = 2 * a
            · subst h2a; rw [hphi.1, sphi.1]
            · by_cases h2a1 : i = 2 * a + 1
              · subst h2a1; rw [hpsi.1, spsi.1]
              · have htE : i - 2 * a ∈ Finset.Ico 2 a := by
                  rw [Finset.mem_Ico]; omega
                have h1 := (hrun (i - 2 * a) htE).1
                have h2 := (hSrun (i - 2 * a) htE).1
                rw [show 2 * a + (i - 2 * a) = i by omega] at h1 h2
                rw [h1, h2]
          · by_cases hi5 : i < 4 * a
            · by_cases h3a : i = 3 * a
              · subst h3a; rw [hx30, shx30]
              · by_cases h3a1 : i = 3 * a + 1
                · subst h3a1; rw [hx31, shx31]
                · have ht3 : i - 3 * a ∈ Finset.Ico 2 a := by
                    rw [Finset.mem_Ico]; omega
                  have h1 := (ehrun3 (i - 3 * a) ht3).1
                  have h2 := (shrun3 (i - 3 * a) ht3).1
                  rw [show 3 * a + (i - 3 * a) = i by omega] at h1 h2
                  rw [h1, h2]
            · by_cases hi6 : i < 5 * a
              · by_cases h4a : i = 4 * a
                · subst h4a; rw [hx40, shx40]
                · by_cases h4a2 : i = 4 * a + 2
                  · subst h4a2; rw [hx42, shx42]
                  · by_cases h4a1 : i = 4 * a + 1
                    · subst h4a1
                      have eE : indA E a (4 * a + 1) = 0 := by
                        have hWv := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
                        obtain ⟨hy1, hx0, hy2, hx3⟩ := hWv
                        rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
                        rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
                        rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
                        have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub
                          (i := 4 * a + 1) (by omega)
                        rw [if_pos (by omega : a ≤ 4 * a + 1),
                          show 4 * a + 1 - a = 3 * a + 1 by omega,
                          if_pos (by omega : a + 1 ≤ 4 * a + 1),
                          show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
                        have hb1 : indA E a (4 * a + 1) ≤ 1 := indA_le_one a _
                        have hb2 : indB E (a + 1) (3 * a) ≤ 1 := indB_le_one (a + 1) _
                        have hb3 : indA E a (3 * a + 1) ≤ 1 := indA_le_one a _
                        have heqx : indA E a (3 * a + 1) = 0 := hx31
                        omega
                      have eS : indA (straightTour a ha) a (4 * a + 1) = 0 := by
                        have hWv := diag_Wprime_tour_values hSdeg hS (by omega) (by omega)
                        obtain ⟨hy1, hx0, hy2, hx3⟩ := hWv
                        rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
                        rw [show 6 * a + 3 - 2 * a - 1 = 4 * a + 2 by omega] at hx0 hy2
                        rw [show 6 * a + 3 - 2 * a = 4 * a + 3 by omega] at hx3
                        have hshx31 : indA (straightTour a ha) a (3 * a + 1) = 0 := shx31
                        have hshy31 : indB (straightTour a ha) (a + 1) (3 * a + 1) = 1 := shy31
                        have hs := sweep_at_pos (by omega : 1 ≤ a) hSdeg hSsub
                          (i := 4 * a + 1) (by omega)
                        rw [if_pos (by omega : a ≤ 4 * a + 1),
                          show 4 * a + 1 - a = 3 * a + 1 by omega,
                          if_pos (by omega : a + 1 ≤ 4 * a + 1),
                          show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
                        have hb1 : indA (straightTour a ha) a (4 * a + 1) ≤ 1 :=
                          indA_le_one a _
                        have hb2 : indB (straightTour a ha) (a + 1) (3 * a) ≤ 1 :=
                          indB_le_one (a + 1) _
                        have hb3 : indA (straightTour a ha) a (3 * a + 1) ≤ 1 :=
                          indA_le_one a _
                        have heqy : indB (straightTour a ha) (a + 1) (3 * a) = 1 := shy30
                        omega
                      rw [eE, eS]
                    · rw [hxB4 i (by omega) (by omega), shxB4 i (by omega) (by omega)]
              · by_cases hi7 : i < 6 * a
                · by_cases hi7b : i < 5 * a + 3
                  · rw [hxB5 i (by omega) hi7b, shxB5 i (by omega) hi7b]
                  · have e1 : indA E a i = 0 := by
                      unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                    have e2 : indA (straightTour a ha) a i = 0 := by
                      unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                    rw [e1, e2]
                · by_cases hi8 : i = 6 * a
                  · subst hi8; rw [hz.2.2.1, hzS.2.2.1]
                  · by_cases hi9 : i = 6 * a + 1
                    · subst hi9; rw [hz.2.2.2.1, hzS.2.2.2.1]
                    · by_cases hi10 : i = 6 * a + 2
                      · subst hi10; rw [hz.2.2.2.2.1, hzS.2.2.2.2.1]
                      · have e1 : indA E a i = 0 := by
                          unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                        have e2 : indA (straightTour a ha) a i = 0 := by
                          unfold indA; rw [dif_neg (by omega : ¬ i + a < 6 * a + 3)]
                        rw [e1, e2]
  · intro i
    by_cases hi : i < a
    · rw [(hEforced i hi).2, (hSforced i hi).2]
    · by_cases hi2 : i = a
      · subst hi2; rw [hyB, shyB]
      · by_cases hi3 : i < 2 * a
        · rw [(hzero i (by rw [Finset.mem_Ico]; omega)).2,
            (shzero i (by rw [Finset.mem_Ico]; omega)).2]
        · by_cases hi4 : i < 3 * a
          · by_cases h2a : i = 2 * a
            · subst h2a; rw [hphi.2, sphi.2]
            · by_cases h2a1 : i = 2 * a + 1
              · subst h2a1; rw [hpsi.2, spsi.2]
              · have htE : i - 2 * a ∈ Finset.Ico 2 a := by
                  rw [Finset.mem_Ico]; omega
                have h1 := (hrun (i - 2 * a) htE).2
                have h2 := (hSrun (i - 2 * a) htE).2
                rw [show 2 * a + (i - 2 * a) = i by omega] at h1 h2
                rw [h1, h2]
          · by_cases hi5 : i < 4 * a
            · by_cases h3a : i = 3 * a
              · subst h3a; rw [hy30, shy30]
              · by_cases h3a1 : i = 3 * a + 1
                · subst h3a1; rw [hy31, shy31]
                · have ht3 : i - 3 * a ∈ Finset.Ico 2 a := by
                    rw [Finset.mem_Ico]; omega
                  have h1 := (ehrun3 (i - 3 * a) ht3).2
                  have h2 := (shrun3 (i - 3 * a) ht3).2
                  rw [show 3 * a + (i - 3 * a) = i by omega] at h1 h2
                  rw [h1, h2]
            · by_cases hi6 : i < 5 * a
              · by_cases h4a : i = 4 * a
                · subst h4a; rw [hy40, shy40]
                · by_cases h4a1 : i = 4 * a + 1
                  · subst h4a1; rw [hy41, shy41]
                  · by_cases h4a2 : i = 4 * a + 2
                    · subst h4a2; rw [hy42, shy42]
                    · rw [hyB4 i (by omega) hi6, shyB4 i (by omega) hi6]
              · by_cases hi7 : i < 5 * a + 2
                · by_cases h50 : i = 5 * a
                  · subst h50; rw [hy50, shy50]
                  · by_cases h51 : i = 5 * a + 1
                    · subst h51; rw [hy51, shy51]
                    · omega
                · by_cases hi8 : i = 5 * a + 2
                  · subst hi8; rw [hy52, shy52]
                  · have e1 : indB E (a + 1) i = 0 := by
                      unfold indB
                      rw [dif_neg (by omega : ¬ i + (a + 1) < 6 * a + 3)]
                    have e2 : indB (straightTour a ha) (a + 1) i = 0 := by
                      unfold indB
                      rw [dif_neg (by omega : ¬ i + (a + 1) < 6 * a + 3)]
                    rw [e1, e2]

/-! ## Classification for `a ≥ 3` -/

/-- Every tour at `n = 6a+3` (`a ≥ 3`) is the turn or the straight tour:
mixed families excluded by `diagThresh_XY/YX_not_tour` + `not_closed_of_tour`
(the XY θ step from `diagThresh_classify`'s internal proof). -/
theorem diagThresh_tour_eq (ha : 3 ≤ a)
    {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) :
    E = turnTour a ha ∨ E = straightTour a ha := by
  rcases fam_phi htour ha with hphi | hphi <;> rcases fam_psi htour ha with hpsi | hpsi
  · exact Or.inl (xx_eq_turnTour htour ha hphi hpsi)
  · exfalso
    have hdeg := degEqTwo_of_tour htour
    have hsub := tour_subset_edgeFinset htour
    have hleft := diag_tour_left_end hdeg htour (by omega)
    obtain ⟨hxB, hyB, hzero⟩ := hleft
    have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
    obtain ⟨hth, hx31, hy31, hrun3⟩ :=
      diag_B3_XY hdeg hsub ha (by omega) hzero hphi hpsi hrun
    have hW' := diag_Wprime_tour_values hdeg htour (by omega) (by omega)
    obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
    rw [show 6 * a + 3 - 2 * a - 2 = 4 * a + 1 by omega] at hy1
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega, hx31, hy1] at hs
    have hb1 := indA_le_one (E := E) a (4 * a + 1)
    have htheta : indA E a (3 * a) = 1 := by
      rcases hth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    obtain ⟨S, hne, hproper, hclosed⟩ :=
      diagThresh_XY_not_tour hdeg ha hsub hphi hpsi htheta
    exact not_closed_of_tour htour hne hproper hclosed
  · exfalso
    have hdeg := degEqTwo_of_tour htour
    have hsub := tour_subset_edgeFinset htour
    obtain ⟨S, hne, hproper, hclosed⟩ :=
      diagThresh_YX_not_tour hdeg ha hsub hphi hpsi
    exact not_closed_of_tour htour hne hproper hclosed
  · exact Or.inr (yy_eq_straightTour htour ha hphi hpsi)

/-- Exactly two tours at `n = 6a+3` for `a ≥ 3` (existence from
`turnTour_isTour`/`straightTour_isTour`, distinctness from separator). -/
theorem diagThresh_exactly_two_tours (ha : 3 ≤ a) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (6 * a + 3))),
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₁ ∧
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₂ ∧
      E₁ ≠ E₂ ∧ ∀ E : Finset (Sym2 (Fin (6 * a + 3))),
        IsTour (piGraph a (a + 1) (6 * a + 3)) E → E = E₁ ∨ E = E₂ :=
  ⟨turnTour a ha, straightTour a ha, turnTour_isTour ha, straightTour_isTour ha,
    turnTour_ne_straightTour ha, fun E hE => diagThresh_tour_eq ha hE⟩

/-! ## `a = 2`, `n = 15` -/

/-- Turn tour at `n = 15`: `cycleEdges turnList15`. -/
noncomputable def turnTour2 : Finset (Sym2 (Fin 15)) :=
  have hchain1 : turnList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose1 : (piGraph 2 3 15).Adj
      (turnList15.getLast (by decide)) (turnList15.head (by decide)) := by
    decide +kernel
  cycleEdges turnList15 (by decide) hchain1 hclose1

/-- Straight tour at `n = 15`: `cycleEdges straightList15`. -/
noncomputable def straightTour2 : Finset (Sym2 (Fin 15)) :=
  have hchain2 : straightList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose2 : (piGraph 2 3 15).Adj
      (straightList15.getLast (by decide)) (straightList15.head (by decide)) := by
    decide +kernel
  cycleEdges straightList15 (by decide) hchain2 hclose2

theorem turnTour2_isTour : IsTour (piGraph 2 3 15) turnTour2 := by
  have hchain1 : turnList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose1 : (piGraph 2 3 15).Adj
      (turnList15.getLast (by decide)) (turnList15.head (by decide)) := by
    decide +kernel
  unfold turnTour2
  exact isTour_of_listCycle _ hchain1 hclose1 (by decide) (by decide) (by omega)

theorem straightTour2_isTour : IsTour (piGraph 2 3 15) straightTour2 := by
  have hchain2 : straightList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose2 : (piGraph 2 3 15).Adj
      (straightList15.getLast (by decide)) (straightList15.head (by decide)) := by
    decide +kernel
  unfold straightTour2
  exact isTour_of_listCycle _ hchain2 hclose2 (by decide) (by decide) (by omega)

theorem turnTour2_ne : turnTour2 ≠ straightTour2 := by
  have hchain1 : turnList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose1 : (piGraph 2 3 15).Adj
      (turnList15.getLast (by decide)) (turnList15.head (by decide)) := by
    decide +kernel
  have hchain2 : straightList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose2 : (piGraph 2 3 15).Adj
      (straightList15.getLast (by decide)) (straightList15.head (by decide)) := by
    decide +kernel
  have hmem : s((⟨4, by omega⟩ : Fin 15), (⟨6, by omega⟩ : Fin 15)) ∈ turnTour2 := by
    unfold turnTour2
    apply mem_cycleEdges_of_chain
    left
    decide
  have hnotmem : s((⟨4, by omega⟩ : Fin 15), (⟨6, by omega⟩ : Fin 15)) ∉
      straightTour2 := by
    unfold straightTour2
    apply notMem_cycleEdges
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  exact tour_ne_of_mem_notMem hmem hnotmem

/-- Indicator row of `turnTour2` (computed by `decide` in the proof below). -/
def rowTurnX2 : List ℕ := [1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0]

/-- Indicator row of `turnTour2` (b-indicator). -/
def rowTurnY2 : List ℕ := [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0]

/-- Indicator row of `straightTour2`. -/
def rowStraightX2 : List ℕ := [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0]

/-- Indicator row of `straightTour2` (b-indicator). -/
def rowStraightY2 : List ℕ := [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]

/-- Row of `turnTour2` equals the displayed list (pointwise, then ∀ i via
out-of-range zeros). -/
theorem turnTour2_row :
    ∀ i, indA turnTour2 2 i = rowTurnX2.getD i 0 ∧
      indB turnTour2 3 i = rowTurnY2.getD i 0 := by
  intro i
  by_cases hi : i < 15
  · interval_cases i <;> decide
  · constructor
    · unfold indA
      rw [dif_neg (by omega : ¬ i + 2 < 15)]
      exact (getD_of_ge_length (by simp [rowTurnX2]; omega)).symm
    · unfold indB
      rw [dif_neg (by omega : ¬ i + 3 < 15)]
      exact (getD_of_ge_length (by simp [rowTurnY2]; omega)).symm

/-- Row of `straightTour2` equals the displayed list. -/
theorem straightTour2_row :
    ∀ i, indA straightTour2 2 i = rowStraightX2.getD i 0 ∧
      indB straightTour2 3 i = rowStraightY2.getD i 0 := by
  intro i
  by_cases hi : i < 15
  · interval_cases i <;> decide
  · constructor
    · unfold indA
      rw [dif_neg (by omega : ¬ i + 2 < 15)]
      exact (getD_of_ge_length (by simp [rowStraightX2]; omega)).symm
    · unfold indB
      rw [dif_neg (by omega : ¬ i + 3 < 15)]
      exact (getD_of_ge_length (by simp [rowStraightY2]; omega)).symm

/-- Kernel check at `n = 15`: every emitted row either is disconnected
(`reachRow ≠ univ`) or equals one of the two displayed rows. -/
def diag2Check15 : Bool :=
  (sweepFactors 2 15).all (fun r =>
    !(reachRow 2 15 r.1 r.2 == Finset.univ) ||
      ((r.1 == rowTurnX2) && (r.2 == rowTurnY2)) ||
      ((r.1 == rowStraightX2) && (r.2 == rowStraightY2)))

theorem diag2_check15 : diag2Check15 = true := by decide

/-- `a = 2` classification: every tour at `n = 15` is turn or straight.
Via completeness (`mem_sweepFactors_of_factor`), `tour_reachRow`, the
kernel check above, row equality of the exhibited tours, and
`edgeFinset_eq_of_ind`. -/
theorem diag2_tour_eq {E : Finset (Sym2 (Fin 15))}
    (htour : IsTour (piGraph 2 3 15) E) :
    E = turnTour2 ∨ E = straightTour2 := by
  have hdeg := degEqTwo_of_tour htour
  have hsub : E ⊆ (piGraph 2 (2 + 1) 15).edgeFinset := tour_subset_edgeFinset htour
  have hmem := mem_sweepFactors_of_factor hdeg hsub (by omega)
  have hreach : reachRow 2 15 ((List.range 15).map (fun i => indA E 2 i))
      ((List.range 15).map (fun i => indB E 3 i)) = Finset.univ :=
    tour_reachRow (by omega) htour
  have hcheck : diag2Check15 = true := diag2_check15
  rw [diag2Check15, List.all_eq_true] at hcheck
  have h := hcheck _ hmem
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, forall_eq] at h
  have h3eq : (2 + 1 : ℕ) = 3 := rfl
  rw [h3eq] at hmem
  have hfirst : ¬ ((!reachRow 2 15 ((List.range 15).map (fun i => indA E 2 i))
        ((List.range 15).map (fun i => indB E 3 i)) == Finset.univ) = true) := by
    simp only [beq_iff_eq, Bool.not_eq_true, hreach, eq_self_iff_true, not_true_eq_false]
    decide
  have hsubT : turnTour2 ⊆ (piGraph 2 (2 + 1) 15).edgeFinset :=
    tour_subset_edgeFinset turnTour2_isTour
  have hsubS : straightTour2 ⊆ (piGraph 2 (2 + 1) 15).edgeFinset :=
    tour_subset_edgeFinset straightTour2_isTour
  simp only [h3eq] at h
  simp only [hfirst, false_or, Bool.false_eq_true] at h
  rcases h with h | h
  · obtain ⟨ih1, ih2⟩ := h
    left
    apply edgeFinset_eq_of_ind hsub hsubT
    · intro i
      have hrow := turnTour2_row i
      by_cases hi : i < 15
      · rw [hrow.1]
        have e1 : ((List.range 15).map (fun i => indA E 2 i)).getD i 0 = indA E 2 i :=
          getD_map_range _ hi
        rw [← e1, ih1]
      · have e1 : indA E 2 i = 0 := by
          unfold indA; rw [dif_neg (by omega : ¬ i + 2 < 15)]
        have e2 : indA turnTour2 2 i = 0 := by
          unfold indA; rw [dif_neg (by omega : ¬ i + 2 < 15)]
        rw [e1, e2]
    · intro i
      have hrow := turnTour2_row i
      by_cases hi : i < 15
      · rw [hrow.2]
        have e1 : ((List.range 15).map (fun i => indB E 3 i)).getD i 0 = indB E 3 i :=
          getD_map_range _ hi
        rw [← e1, ih2]
      · have e1 : indB E 3 i = 0 := by
          unfold indB; rw [dif_neg (by omega : ¬ i + 3 < 15)]
        have e2 : indB turnTour2 3 i = 0 := by
          unfold indB; rw [dif_neg (by omega : ¬ i + 3 < 15)]
        rw [e1, e2]
  · obtain ⟨h1, h2⟩ := h
    right
    apply edgeFinset_eq_of_ind hsub hsubS
    · intro i
      have hrow := straightTour2_row i
      by_cases hi : i < 15
      · rw [hrow.1]
        have e1 : ((List.range 15).map (fun i => indA E 2 i)).getD i 0 = indA E 2 i :=
          getD_map_range _ hi
        rw [← e1, h1]
      · have e1 : indA E 2 i = 0 := by
          unfold indA; rw [dif_neg (by omega : ¬ i + 2 < 15)]
        have e2 : indA straightTour2 2 i = 0 := by
          unfold indA; rw [dif_neg (by omega : ¬ i + 2 < 15)]
        rw [e1, e2]
    · intro i
      have hrow := straightTour2_row i
      by_cases hi : i < 15
      · rw [hrow.2]
        have e1 : ((List.range 15).map (fun i => indB E 3 i)).getD i 0 = indB E 3 i :=
          getD_map_range _ hi
        rw [← e1, h2]
      · have e1 : indB E 3 i = 0 := by
          unfold indB; rw [dif_neg (by omega : ¬ i + 3 < 15)]
        have e2 : indB straightTour2 3 i = 0 := by
          unfold indB; rw [dif_neg (by omega : ¬ i + 3 < 15)]
        rw [e1, e2]

/-- Exactly two tours at `n = 15`. -/
theorem diag2_exactly_two_tours :
    ∃ E₁ E₂ : Finset (Sym2 (Fin 15)),
      IsTour (piGraph 2 3 15) E₁ ∧ IsTour (piGraph 2 3 15) E₂ ∧
      E₁ ≠ E₂ ∧ ∀ E : Finset (Sym2 (Fin 15)),
        IsTour (piGraph 2 3 15) E → E = E₁ ∨ E = E₂ :=
  ⟨turnTour2, straightTour2, turnTour2_isTour, straightTour2_isTour,
    turnTour2_ne, fun E hE => diag2_tour_eq hE⟩

/-! ## Uniform classification, `a ≥ 2` -/

/-- Casts along the equality `Finset (Sym2 (Fin 15)) =
Finset (Sym2 (Fin (6 * 2 + 3)))` (definitionally equal types) are the
identity, by proof irrelevance. -/
theorem cast_finset15 {h : Finset (Sym2 (Fin 15)) = Finset (Sym2 (Fin (6 * 2 + 3)))}
    (x : Finset (Sym2 (Fin 15))) : cast h x = x := by
  have h' : h = rfl := Subsingleton.elim _ _
  subst h'
  rfl

/-- Two exhibited tours at the threshold for every `a ≥ 2`, as edge sets,
with tour proofs and distinctness. The `a = 2` branch is cast along
`6 * 2 + 3 = 15`. -/
noncomputable def threshTours (a : ℕ) (ha : 2 ≤ a) :
    Finset (Sym2 (Fin (6 * a + 3))) × Finset (Sym2 (Fin (6 * a + 3))) :=
  if h : 3 ≤ a then (turnTour a h, straightTour a h)
  else
    have ha2 : a = 2 := by omega
    have e : 6 * a + 3 = 15 := by omega
    (cast (congrArg (fun n => Finset (Sym2 (Fin n))) e.symm) turnTour2,
      cast (congrArg (fun n => Finset (Sym2 (Fin n))) e.symm) straightTour2)

theorem threshTours_isTour₁ (ha : 2 ≤ a) :
    IsTour (piGraph a (a + 1) (6 * a + 3)) (threshTours a ha).1 := by
  unfold threshTours
  by_cases h : 3 ≤ a
  · rw [dif_pos h]; exact turnTour_isTour h
  · have ha2 : a = 2 := by omega
    subst ha2
    rw [dif_neg h]
    simp only [cast_finset15]
    exact turnTour2_isTour

theorem threshTours_isTour₂ (ha : 2 ≤ a) :
    IsTour (piGraph a (a + 1) (6 * a + 3)) (threshTours a ha).2 := by
  unfold threshTours
  by_cases h : 3 ≤ a
  · rw [dif_pos h]; exact straightTour_isTour h
  · have ha2 : a = 2 := by omega
    subst ha2
    rw [dif_neg h]
    simp only [cast_finset15]
    exact straightTour2_isTour

theorem threshTours_ne (ha : 2 ≤ a) : (threshTours a ha).1 ≠ (threshTours a ha).2 := by
  unfold threshTours
  by_cases h : 3 ≤ a
  · rw [dif_pos h]; exact turnTour_ne_straightTour h
  · have ha2 : a = 2 := by omega
    subst ha2
    rw [dif_neg h]
    simp only [cast_finset15]
    exact turnTour2_ne

/-- Genuine classification at the diagonal threshold, uniform for `a ≥ 2`:
every tour at `n = 6a+3` equals one of the two exhibited tours. -/
theorem diagThresh_tour_eq_all (ha : 2 ≤ a)
    {E : Finset (Sym2 (Fin (6 * a + 3)))}
    (htour : IsTour (piGraph a (a + 1) (6 * a + 3)) E) :
    E = (threshTours a ha).1 ∨ E = (threshTours a ha).2 := by
  by_cases h3 : 3 ≤ a
  · have h := diagThresh_tour_eq h3 htour
    unfold threshTours
    rw [dif_pos h3]
    exact h
  · have ha2 : a = 2 := by omega
    subst ha2
    have h := diag2_tour_eq htour
    unfold threshTours
    rw [dif_neg h3]
    simp only [cast_finset15]
    exact h

/-- Exactly two tours at `n = 6a+3` for every `a ≥ 2`: the two exhibited
tours are distinct tours, and every tour is one of them. In particular the
number of tours at the threshold is exactly two. -/
theorem diagThresh_classify_genuine (ha : 2 ≤ a) :
    ∃ E₁ E₂ : Finset (Sym2 (Fin (6 * a + 3))),
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₁ ∧
      IsTour (piGraph a (a + 1) (6 * a + 3)) E₂ ∧
      E₁ ≠ E₂ ∧ ∀ E : Finset (Sym2 (Fin (6 * a + 3))),
        IsTour (piGraph a (a + 1) (6 * a + 3)) E → E = E₁ ∨ E = E₂ := by
  refine ⟨(threshTours a ha).1, (threshTours a ha).2,
    threshTours_isTour₁ ha, threshTours_isTour₂ ha, threshTours_ne ha, ?_⟩
  intro E hE
  exact diagThresh_tour_eq_all ha hE

end Leaper
