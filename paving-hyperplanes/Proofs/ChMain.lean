import Proofs.ChRep
import Proofs.ChMat

/-!
# Paving matroids with few independent hyperplanes

Answers to Problems 1 and 2 of Chidiac and Hochstättler, arXiv:2101.12290, Section 4.
-/

namespace CH

open Finset Papers.arxiv_2101_12290

/-- The construction on an arbitrary finite type; the rank is `q + 3`. -/
theorem exists_paving (α : Type*) [Fintype α] (q : ℕ) (hn : 3 * (q + 3) ^ 2 ≤ Fintype.card α) :
    ∃ M : Matroid α, M.E = Set.univ ∧ M.IsRepresentableOver ℝ ∧ M.IsSparsePaving ∧
      M.rank = q + 3 ∧
      {H : Set α | IsIndepHyperplane M H}.ncard ≤ (Fintype.card α - 1).choose (q + 1) ∧
      ∀ a, {H : Set α | IsSimpleHyperplane M H ∧ a ∈ H}.ncard <
        {H : Set α | IsMultipleHyperplane M H ∧ a ∈ H}.ncard := by
  classical
  have h27 : q + 4 ≤ 3 * (q + 3) ^ 2 := by nlinarith
  haveI : NeZero (Fintype.card α) := ⟨by omega⟩
  have e : α ≃ ZMod (Fintype.card α) := Fintype.equivOfCardEq (by rw [ZMod.card])
  obtain ⟨c, hc⟩ := exists_few e (q + 1)
  obtain ⟨M, hE, hR, hI⟩ := exists_matroid e (q + 2) c
  have h : IsCyc M e c q := ⟨hE, hI, h27.trans hn⟩
  refine ⟨M, hE, hR, h.isSparsePaving, h.rank_eq, by rw [h.ncard_indep]; exact hc, fun a => ?_⟩
  rw [h.ncard_simple]
  exact (closed_lt_blk e c hn a).trans_le (h.le_ncard_multiple a)

/-- **Main theorem.** For `r ≥ 3` and `n ≥ 3 r ^ 2` there is a sparse paving matroid of rank `r` on
`n` elements, representable over the reals and hence orientable, with at most `C(n - 1, r - 2)`
independent hyperplanes, in which every element lies in more multiple than simple hyperplanes. -/
theorem main {r n : ℕ} (hr : 3 ≤ r) (hn : 3 * r ^ 2 ≤ n) :
    ∃ M : Matroid (Fin n), M.E = Set.univ ∧ M.IsRepresentableOver ℝ ∧ M.IsOrientable ∧
      M.IsSparsePaving ∧ M.rank = r ∧
      {H : Set (Fin n) | IsIndepHyperplane M H}.ncard ≤ (n - 1).choose (r - 2) ∧
      ∀ a, {H : Set (Fin n) | IsSimpleHyperplane M H ∧ a ∈ H}.ncard <
        {H : Set (Fin n) | IsMultipleHyperplane M H ∧ a ∈ H}.ncard := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 3 := ⟨r - 3, by omega⟩
  obtain ⟨M, h1, h2, h3, h4, h5, h6⟩ := exists_paving (Fin n) q (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h5
  haveI : M.Finite := ⟨Set.toFinite _⟩
  exact ⟨M, h1, h2, h2.isOrientable, h3, h4, h5, h6⟩

/-- **Problem 1**: there is a class of rank `4` sparse paving matroids with a subcubic number of
independent hyperplanes. -/
theorem problem_one : ProblemOneSubcubicRankFourSparsePaving := by
  refine ⟨fun n => {M | M.E = Set.univ ∧ M.IsSparsePaving ∧ M.rank = 4 ∧
    {H : Set (Fin n) | IsIndepHyperplane M H}.ncard ≤ (n - 1).choose 2},
    fun n M hM => ⟨hM.1, hM.2.1, hM.2.2.1⟩, fun N => ?_, fun ε hε => ?_⟩
  · obtain ⟨M, h1, -, -, h2, h3, h4, -⟩ := main (r := 4) (n := N + 48) (by norm_num) (by omega)
    exact ⟨N + 48, by omega, M, h1, h2, h3, h4⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn M hM => ?_⟩
    have h1 : ((n - 1).choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := (Nat.choose_le_pow (n - 1) 2).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) 2)
      exact_mod_cast this
    have h2 : ({H : Set (Fin n) | IsIndepHyperplane M H}.ncard : ℝ) ≤ ((n - 1).choose 2 : ℝ) := by
      exact_mod_cast hM.2.2.2
    have h3 : 1 ≤ ε * n := by
      have h4 : 1 / ε < n := hN.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hε] at h4
      linarith
    have h5 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    nlinarith

/-- **Problem 2**: in every rank `r ≥ 4` some real representable sparse paving matroid has no element
that lies in at least as many simple as multiple hyperplanes. -/
theorem problem_two.{u} {r : ℕ} (hr : 4 ≤ r) : ∃ (α : Type u) (M : Matroid α), M.Finite ∧
    M.IsRepresentableOver ℝ ∧ M.IsOrientable ∧ M.IsSparsePaving ∧ M.rank = r ∧
      {e ∈ M.E | HasAtLeastSimpleAsMultipleHyperplanes M e} = ∅ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 3 := ⟨r - 3, by omega⟩
  obtain ⟨M, -, h2, h3, h4, -, h6⟩ := exists_paving (ULift.{u} (Fin (3 * (q + 3) ^ 2))) q
    (by rw [Fintype.card_ulift, Fintype.card_fin])
  haveI : M.Finite := ⟨Set.toFinite _⟩
  refine ⟨_, M, inferInstance, h2, h2.isOrientable, h3, h4, ?_⟩
  exact Set.eq_empty_of_forall_notMem fun a ha => not_le.2 (h6 a) ha.2

theorem not_problem_two.{u} : ¬ ProblemTwoSimpleVsMultiplePoints.{u} := by
  intro h
  obtain ⟨α, M, hf, -, -, h3, h4, h5⟩ := problem_two.{u} le_rfl
  have := h M h3.isPaving h4.ge
  rw [h5, Set.ncard_empty, h4] at this
  omega

end CH
