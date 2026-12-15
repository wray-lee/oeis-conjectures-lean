import Proofs.Leaper_Defs
import Proofs.Leaper_Bridge
import Proofs.Leaper_Row1
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# The case `(1,2)` as its own module (Lemma 4 of Beluhov)

The row `a = 1` analysis in `Leaper_Row1` assumes `b ≥ 3` (odd) resp. `b ≥ 4`
(even); Lemma 4 of the paper treats `b = 2` separately by a short
left-to-right induction: vertex `0` forces the short edge `(0,1)` and the long
edge `(0,2)`, and each subsequent vertex has exactly one free incident edge, so
the tour is unique for every `n ≥ 3`. Kept in a separate small module apart from
the `b ≥ 3` machinery of `Leaper_Row1`.
-/

namespace Leaper

/-- Path-forcing step of Lemma 4: in a tour edge set of `piGraph 1 2 n`, every
vertex `i` with `2 ≤ i ≤ n-3` has its two incident tour edges forced by the
previous vertex, so the edge set is determined inductively from the left end. -/
theorem one_two_forced_step {n : ℕ} (hn : 3 ≤ n) {E : Finset (Sym2 (Fin n))}
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph 1 2 n).edgeFinset) :
    s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ E ∧ s(⟨0, by omega⟩, ⟨2, by omega⟩) ∈ E := by
  have h0 := hdeg ⟨0, by omega⟩
  unfold degIn at h0
  have hsub0 : (E.filter fun e => (⟨0, by omega⟩ : Fin n) ∈ e) ⊆
      {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨0, by omega⟩, ⟨2, by omega⟩)} := by
    intro e he
    rw [Finset.mem_filter] at he
    have heG : e ∈ (piGraph 1 2 n).edgeFinset := hsub he.1
    rw [SimpleGraph.mem_edgeFinset] at heG
    obtain ⟨u, w, rfl⟩ := Sym2.exists.mp (⟨e, rfl⟩ : ∃ x : Sym2 (Fin n), x = e)
    rw [SimpleGraph.mem_edgeSet, piGraph_adj] at heG
    rw [Sym2.mem_iff] at he
    have hv : (⟨0, by omega⟩ : Fin n) = u ∨ (⟨0, by omega⟩ : Fin n) = w := he.2
    have hval : u.val = 0 ∧ w.val = 1 ∨ u.val = 0 ∧ w.val = 2 ∨ u.val = 1 ∧ w.val = 0 ∨ u.val = 2 ∧ w.val = 0 := by
      obtain ⟨huw, h | h | h | h⟩ := heG <;> rcases hv with hv | hv
      all_goals
        have hvu : (⟨0, by omega⟩ : Fin n).val = 0 := by dsimp only
      all_goals omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      congr 1
      · exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (by dsimp only; omega)
    · right
      congr 1
      · exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (by dsimp only; omega)
    · left
      rw [Sym2.eq_swap]
      congr 1
      · exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (by dsimp only; omega)
    · right
      rw [Sym2.eq_swap]
      congr 1
      · exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (by dsimp only; omega)
  have hcardle := Finset.card_le_card hsub0
  rw [Finset.card_pair (by
    intro hcon
    rw [Sym2.eq, Sym2.rel_iff'] at hcon
    rcases hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)] at hcardle
  rw [h0] at hcardle
  have hEq : (E.filter fun e => (⟨0, by omega⟩ : Fin n) ∈ e) =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨0, by omega⟩, ⟨2, by omega⟩)} :=
    Finset.eq_of_subset_of_card_le hsub0 (by rw [Finset.card_pair (by intro hcon; rw [Sym2.eq, Sym2.rel_iff'] at hcon; rcases hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)]; omega)
  constructor
  · have : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ E.filter (fun e => (⟨0, by omega⟩ : Fin n) ∈ e) :=
      hEq.symm ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp this).1
  · have : s(⟨0, by omega⟩, ⟨2, by omega⟩) ∈ E.filter (fun e => (⟨0, by omega⟩ : Fin n) ∈ e) :=
      hEq.symm ▸ by simp
    exact (Finset.mem_filter.mp this).1

/-- Lemma 4 conclusion at the edge-set level: any two tours of `piGraph 1 2 n`
(`n ≥ 3`) have the same edge set. For `n < 3` there is no tour at all
(`Walk.IsCycle.three_le_length`), so the hypothesis `IsTour` is vacuous there. -/
theorem one_two_unique (n : ℕ)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph 1 2 n) E₁) (h₂ : IsTour (piGraph 1 2 n) E₂) :
    E₁ = E₂ := by
  by_cases hn : 3 ≤ n
  · exact one_two_unique_induction n hn h₁ h₂
  · obtain ⟨v, p, hp, -⟩ := h₁
    have hlen : p.length = n := by
      have h := hp.length_eq
      rwa [Fintype.card_fin] at h
    have h3 : 3 ≤ p.length := hp.isCycle.isCircuit.three_le_length
    omega

/-- Lemma 4 conclusion for `muVar`: `muVar 1 2 = ⊤`. -/
theorem muVar_one_two_proof : muVar 1 2 = ⊤ :=
  muVar_eq_top_of_unique_all (fun m E₁ E₂ h₁ h₂ => one_two_unique m h₁ h₂)

end Leaper
