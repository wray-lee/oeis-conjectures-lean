import Proofs.OrCount
import Papers.arxiv_2609_22769.CounterexampleFour

/-!
# The orthogonality graphs are not weakly perfect in odd dimension

For k ≥ 2 and n = 2k+1 the graph of nonzero subspaces of F_2^n under orthogonality has clique
number N(k)+1, where N(k) is the number of nonzero subspaces of F_2^k, and its chromatic number
exceeds the clique number by at least 2^k/3. This answers Problem 4.4 of arXiv:2609.22769.

The graphs and the rings R_n are those of the formalization of arXiv:2609.22769 in
google-deepmind/formal-papers-2026.
-/

namespace Orth

open Finset Module Papers.arxiv_2609_22769
open scoped Classical

/-- The number of nonzero subspaces of F_2^k. -/
def N (k : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 k, qBinom 2 k i

/-- Vertices of the graph. -/
abbrev Vert (n : ℕ) := {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}

noncomputable instance (n : ℕ) : Fintype (Vert n) := Fintype.ofFinite _

variable {n : ℕ}

lemma adj_iff {U W : Vert n} : (nonzeroSubspaceOrthogGraph n).Adj U W ↔
    U ≠ W ∧ ∀ u ∈ U.1, ∀ w ∈ W.1, u ⬝ᵥ w = 0 := by
  rw [nonzeroSubspaceOrthogGraph_adj]
  refine and_congr_right' ⟨fun h u hu w hw => ?_, fun h u hu => ?_⟩
  · rw [dotProduct_comm]; exact Submodule.mem_euclideanDual.mp (h hu) w hw
  · rw [Submodule.mem_euclideanDual]; intro w hw; rw [dotProduct_comm]; exact h u hu w hw

lemma mem_span_one {v x : V n} (hx : x ∈ Submodule.span (ZMod 2) {v}) : x = 0 ∨ x = v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  by_cases hc : c = 0
  · left; rw [hc, zero_smul]
  · right; rw [(ne_zero_iff c).mp hc, one_smul]

lemma one_add_dot (hn : Odd n) {p q : V n} (hp : p ⬝ᵥ 1 = 0) (hq : q ⬝ᵥ 1 = 0) :
    (1 + p) ⬝ᵥ (1 + q) = 1 + p ⬝ᵥ q := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, one_dot_one hn, hp, dotProduct_comm 1 q, hq]
  ring

lemma one_add_ne (hn : Odd n) {p : V n} (hp : p ⬝ᵥ 1 = 0) : 1 + p ≠ 0 := by
  intro h
  have := one_add_dot hn hp hp
  rw [h, zero_dotProduct, dot_self, hp] at this
  exact absurd this (by decide)

/-- The line of 1 + p. -/
def line (hn : Odd n) (p : V n) (hp : p ⬝ᵥ 1 = 0) : Vert n :=
  ⟨Submodule.span (ZMod 2) {1 + p}, by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact one_add_ne hn hp⟩

lemma mem_line (hn : Odd n) (p : V n) (hp : p ⬝ᵥ 1 = 0) : 1 + p ∈ (line hn p hp).1 :=
  Submodule.mem_span_singleton_self _

lemma line_adj_line (hn : Odd n) {p q : V n} (hp : p ⬝ᵥ 1 = 0) (hq : q ⬝ᵥ 1 = 0)
    (hpq : p ⬝ᵥ q = 1) : (nonzeroSubspaceOrthogGraph n).Adj (line hn p hp) (line hn q hq) := by
  have h : ∀ u ∈ (line hn p hp).1, ∀ w ∈ (line hn q hq).1, u ⬝ᵥ w = 0 := by
    intro u hu w hw
    rcases mem_span_one hu with rfl | rfl
    · exact zero_dotProduct _
    rcases mem_span_one hw with rfl | rfl
    · exact dotProduct_zero _
    rw [one_add_dot hn hp hq, hpq]; decide
  refine adj_iff.mpr ⟨fun he => ?_, h⟩
  have h1 := h _ (mem_line hn p hp) _ (he ▸ mem_line hn p hp)
  rw [one_add_dot hn hp hp, dot_self, hp] at h1
  exact absurd h1 (by decide)

lemma sub_adj_line {k : ℕ} (hn : Odd n) {M : Submodule (ZMod 2) (V n)} (hM : M ∈ Lag n k)
    {U : Vert n} (hU : U.1 ≤ M) {m : V n} (hm : m ∈ M) :
    (nonzeroSubspaceOrthogGraph n).Adj U (line hn m (even_of_mem hM hm)) := by
  refine adj_iff.mpr ⟨fun he => ?_, ?_⟩
  · have h1 : 1 + m ∈ M := hU (he ▸ mem_line hn m (even_of_mem hM hm))
    have h2 := even_of_mem hM h1
    rw [add_dotProduct, one_dot_one hn, even_of_mem hM hm] at h2
    exact absurd h2 (by decide)
  · intro u hu w hw
    rcases mem_span_one hw with rfl | rfl
    · exact dotProduct_zero _
    rw [dotProduct_add, even_of_mem hM (hU hu),
      Submodule.isSelfOrthogonal_iff.mp (mem_Lag.mp hM).1 u (hU hu) m hm, add_zero]

lemma sub_adj_sub {k : ℕ} {M : Submodule (ZMod 2) (V n)} (hM : M ∈ Lag n k)
    {U W : Vert n} (hU : U.1 ≤ M) (hW : W.1 ≤ M) (h : U ≠ W) :
    (nonzeroSubspaceOrthogGraph n).Adj U W :=
  adj_iff.mpr ⟨h, fun u hu w hw =>
    Submodule.isSelfOrthogonal_iff.mp (mem_Lag.mp hM).1 u (hU hu) w (hW hw)⟩

/-- The number of vertices below a member of Lag n k. -/
lemma card_below {k : ℕ} {M : Submodule (ZMod 2) (V n)} (hM : M ∈ Lag n k) :
    (univ.filter fun U : Vert n => U.1 ≤ M).card = N k := by
  have h := natCard_nonzero_le_f2 M
  rw [(mem_Lag.mp hM).2] at h
  rw [N, ← h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun U : Submodule (ZMod 2) (V n) => U ≠ ⊥) (fun U => U ≤ M))

lemma Lag_nonempty (j : ℕ) : (Lag (2 * j + 3) (j + 1)).Nonempty :=
  ⟨pairedIsotropicSubspace (2 * j + 3), mem_Lag.mpr
    ⟨isSelfOrthogonal_pairedIsotropicSubspace _, by
      rw [finrank_pairedIsotropicSubspace]; omega⟩⟩

/-- Every proper colouring in dimension 2j+3 uses at least N(j+1) + 1 + 2^(j+1)/3 colours. -/
theorem colours_ge (j : ℕ) (hj : 1 ≤ j) {c : ℕ}
    (h : (nonzeroSubspaceOrthogGraph (2 * j + 3)).Colorable c) :
    3 * (N (j + 1) + 1) + 2 ^ (j + 1) ≤ 3 * c := by
  obtain ⟨C⟩ := h
  have hn : Odd (2 * j + 3) := ⟨j + 1, by ring⟩
  let g : V (2 * j + 3) → Fin c := fun p =>
    if hp : p ⬝ᵥ 1 = 0 then C (line hn p hp) else C (line hn 0 (zero_dotProduct _))
  have hg : ∀ p (hp : p ⬝ᵥ 1 = 0), g p = C (line hn p hp) := fun p hp => dite_eq_left hp
  obtain ⟨M, hM, hcard⟩ := exists_many_colours j hj (Lag_nonempty j) g (by
    intro p q hp hq he
    by_contra h0
    rw [hg p hp, hg q hq] at he
    exact C.valid (line_adj_line hn hp hq ((ne_zero_iff _).mp h0)) he)
  set S := (univ.filter fun U : Vert (2 * j + 3) => U.1 ≤ M).image C with hS
  set T := (univ.filter fun x : V (2 * j + 3) => x ∈ M).image g with hT
  have hScard : S.card = N (j + 1) := by
    rw [hS, Finset.card_image_of_injOn, card_below hM]
    intro U hU W hW he
    by_contra hne
    exact C.valid (sub_adj_sub hM (mem_filter.mp hU).2 (mem_filter.mp hW).2 hne) he
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hy
    have hm' := (mem_filter.mp hm).2
    rw [hg m (even_of_mem hM hm')] at he
    exact C.valid (sub_adj_line hn hM (mem_filter.mp hU).2 hm') he.symm
  have hle : S.card + T.card ≤ c := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hcard' : 2 * 2 ^ j + 3 ≤ 3 * T.card := by convert hcard
  omega

lemma sum_Icc_one (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, f i = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma N_succ (k : ℕ) : 3 * N k + 1 ≤ N (k + 1) := by
  have h1 : N (k + 1) = ∑ i ∈ Finset.range (k + 1), qBinom 2 (k + 1) (i + 1) :=
    sum_Icc_one _ _
  have h2 : N k = ∑ i ∈ Finset.range k, qBinom 2 k (i + 1) :=
    sum_Icc_one _ _
  have h3 : ∑ i ∈ Finset.range (k + 1), qBinom 2 k i = N k + 1 := by
    rw [Finset.sum_range_succ', h2, qBinom_zero_right]
  have h4 : N k ≤ ∑ i ∈ Finset.range (k + 1), qBinom 2 k (i + 1) := by
    rw [h2]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  rw [h1]
  calc 3 * N k + 1 ≤ (N k + 1) + 2 * ∑ i ∈ Finset.range (k + 1), qBinom 2 k (i + 1) := by omega
    _ = ∑ i ∈ Finset.range (k + 1), (qBinom 2 k i + 2 * qBinom 2 k (i + 1)) := by
      rw [Finset.sum_add_distrib, h3, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [qBinom_succ_succ]
      have : 2 ≤ 2 ^ (i + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := i); omega
      have := Nat.mul_le_mul_right (qBinom 2 k (i + 1)) this
      omega

lemma N_bound (j : ℕ) (hj : 1 ≤ j) : ∀ t ≤ j + 1, N t + 2 * (j + 1 - t) ≤ N (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h0 : N 0 = 0 := by simp [N]
    have h1 : 3 * N 0 + 1 ≤ N 1 := N_succ 0
    have h2 : 3 * N 1 + 1 ≤ N 2 := N_succ 1
    change ∀ t ≤ 2, N t + 2 * (2 - t) ≤ N 2
    intro t ht
    interval_cases t <;> omega
  | succ j hj ih =>
    intro t ht
    rcases Nat.lt_or_ge t (j + 2) with h | h
    · have h1 := ih t (by omega)
      have h2 := N_succ (j + 1)
      have h3 := ih 0 (by omega)
      omega
    · obtain rfl : t = j + 1 + 1 := by omega
      simp

/-- The clique number in odd dimension at least five. -/
theorem cliqueNum_eq (j : ℕ) (hj : 1 ≤ j) :
    (nonzeroSubspaceOrthogGraph (2 * j + 3)).cliqueNum = N (j + 1) + 1 := by
  have hn : Odd (2 * j + 3) := ⟨j + 1, by ring⟩
  apply le_antisymm
  · obtain ⟨C, hC⟩ := (nonzeroSubspaceOrthogGraph (2 * j + 3)).exists_isNClique_cliqueNum
    obtain ⟨t, ht, hle⟩ :=
      exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph hC.isClique
    rw [hC.card_eq] at hle
    have h1 := N_bound j hj t (by omega)
    change _ ≤ _ + N t at hle
    omega
  · obtain ⟨M, hM⟩ := Lag_nonempty j
    let l := line hn 0 (zero_dotProduct _)
    let S := univ.filter fun U : Vert (2 * j + 3) => U.1 ≤ M
    have hl : ∀ U ∈ S, (nonzeroSubspaceOrthogGraph (2 * j + 3)).Adj U l := fun U hU =>
      sub_adj_line hn hM (mem_filter.mp hU).2 (zero_mem M)
    have hlS : l ∉ S := fun h => (hl l h).ne rfl
    have hc : (nonzeroSubspaceOrthogGraph (2 * j + 3)).IsClique
        ((insert l S : Finset (Vert (2 * j + 3))) : Set (Vert (2 * j + 3))) := by
      intro U hU W hW hne
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hU) with rfl | hU
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hW) with rfl | hW
        · exact absurd rfl hne
        · exact (hl W hW).symm
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hW) with rfl | hW
        · exact hl U hU
        · exact sub_adj_sub hM (mem_filter.mp hU).2 (mem_filter.mp hW).2 hne
    have := hc.card_le_cliqueNum
    rwa [Finset.card_insert_of_notMem hlS, card_below hM] at this

/-- **Main theorem.** For k ≥ 2 the chromatic number in dimension 2k+1 exceeds the clique number
by at least 2^k/3. -/
theorem chromatic_gap (k : ℕ) (hk : 2 ≤ k) :
    (nonzeroSubspaceOrthogGraph (2 * k + 1)).cliqueNum = N k + 1 ∧
      ∀ c : ℕ, (nonzeroSubspaceOrthogGraph (2 * k + 1)).Colorable c →
        ((N k + 1 : ℕ) : ℚ) + 2 ^ k / 3 ≤ c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨cliqueNum_eq j (by omega), fun c hc => ?_⟩
  have h := colours_ge j (by omega) hc
  have h' : (3 : ℚ) * ((N (j + 1) + 1 : ℕ) : ℚ) + 2 ^ (j + 1) ≤ 3 * c := by exact_mod_cast h
  linarith

/-- The gap for the rings: the clique number of AG(R_n) plus 2^k/3 is at most any number of
colours, for n = 2k+1. -/
theorem ring_gap (k : ℕ) (hk : 2 ≤ k) :
    (annihilatingIdealGraph (NikandishRing (2 * k + 1))).cliqueNum = N k + 2 ∧
      ∀ c : ℕ, (annihilatingIdealGraph (NikandishRing (2 * k + 1))).Colorable c →
        ((N k + 2 : ℕ) : ℚ) + 2 ^ k / 3 ≤ c := by
  obtain ⟨h1, h2⟩ := chromatic_gap k hk
  refine ⟨by rw [NikandishRing.cliqueNum_annihilatingIdealGraph, h1], fun c hc => ?_⟩
  have h3 := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc
  rw [NikandishRing.chromaticNumber_annihilatingIdealGraph] at h3
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h3
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have h4 : (nonzeroSubspaceOrthogGraph (2 * k + 1)).chromaticNumber ≤ d := by
    have : (nonzeroSubspaceOrthogGraph (2 * k + 1)).chromaticNumber + 1 ≤ (d : ℕ∞) + 1 := by
      exact_mod_cast h3
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
  have h5 := h2 d (SimpleGraph.chromaticNumber_le_iff_colorable.mp h4)
  push_cast at h5 ⊢
  linarith

/-- For every odd n ≥ 5 the graph AG(R_n) is not weakly perfect. -/
theorem not_weaklyPerfect {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    ¬ IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing n)) := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨h1, h2⟩ := chromatic_gap k (by omega)
  rw [NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_iff, isWeaklyPerfect_iff_eq_cliqueNum]
  intro h
  have h3 := h2 _ (SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le)
  rw [h1] at h3
  have : (0 : ℚ) < 2 ^ k / 3 := by positivity
  linarith

/-- **Problem 4.4 of arXiv:2609.22769.** There are infinitely many n for which the chromatic
number of AG(R_n) exceeds its clique number. -/
theorem infinite_not_weaklyPerfect :
    {n : ℕ | ((annihilatingIdealGraph (NikandishRing n)).cliqueNum : ℕ∞) <
      (annihilatingIdealGraph (NikandishRing n)).chromaticNumber}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * (k + 2) + 1)
    (fun a b h => by simpa using h) fun k => ?_
  rw [Set.mem_ofPred_eq, ← not_le]
  intro h
  obtain ⟨h1, h2⟩ := ring_gap (k + 2) (by omega)
  have h3 := h2 _ (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
  rw [h1] at h3
  have : (0 : ℚ) < 2 ^ (k + 2) / 3 := by positivity
  linarith

end Orth
