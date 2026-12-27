import Proofs.ChCount
import Papers.arxiv_2101_12290.Discussion

/-!
# Hyperplanes of the matroid of a cyclic group

`IsCyc M e c q` says that `M` has rank `q + 3` and that its dependent `(q + 3)`-subsets are the
subsets with sum `c`. The independent hyperplanes are the closed `(q + 2)`-subsets, they are the
only simple ones, and every block is a multiple hyperplane.
-/

namespace CH

open Finset Papers.arxiv_2101_12290

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]

/-- The independence structure of the construction. -/
structure IsCyc (M : Matroid α) (e : α ≃ ZMod n) (c : ZMod n) (q : ℕ) : Prop where
  ground : M.E = Set.univ
  indep : ∀ I : Finset α, M.Indep (I : Set α) ↔ #I ≤ q + 2 ∨ (#I = q + 3 ∧ ∑ a ∈ I, e a ≠ c)
  card : q + 4 ≤ Fintype.card α

namespace IsCyc

variable {M : Matroid α} {e : α ≃ ZMod n} {c : ZMod n} {q : ℕ}

omit [DecidableEq α] [NeZero n] in
theorem sub (h : IsCyc M e c q) (X : Set α) : X ⊆ M.E := h.ground ▸ Set.subset_univ X

omit [DecidableEq α] [NeZero n] in
theorem finite (h : IsCyc M e c q) : M.Finite := ⟨Set.toFinite _⟩

theorem rank_eq (h : IsCyc M e c q) : M.rank = q + 3 := by
  classical
  have := h.finite
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := q + 2)
    (by rw [card_univ]; have := h.card; omega)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ insert (e.symm (c - ∑ a ∈ S, e a)) S := by
    by_contra hcon
    push Not at hcon
    have h1 : #(univ : Finset α) ≤ #(insert (e.symm (c - ∑ a ∈ S, e a)) S) :=
      card_le_card fun y _ => hcon y
    have h2 := card_insert_le (e.symm (c - ∑ a ∈ S, e a)) S
    rw [card_univ] at h1
    have := h.card
    omega
  rw [mem_insert, not_or] at hx
  have hI : M.Indep ((insert x S : Finset α) : Set α) := by
    rw [h.indep]
    refine Or.inr ⟨by rw [card_insert_of_notMem hx.2, hS], fun hc => hx.1 ?_⟩
    rw [sum_insert hx.2] at hc
    rw [← hc, add_sub_cancel_right, e.symm_apply_apply]
  obtain ⟨B, hB, hsub⟩ := hI.exists_isBase_superset
  rw [← hB.ncard_eq_rank]
  have h3 := (h.indep B.toFinset).1 (by simpa using hB.indep)
  have h4 : #(insert x S) ≤ #B.toFinset := card_le_card fun y hy => by
    rw [Set.mem_toFinset]; exact hsub (by exact_mod_cast hy)
  rw [card_insert_of_notMem hx.2, hS] at h4
  rw [Set.ncard_eq_toFinset_card']
  omega

theorem isPaving (h : IsCyc M e c q) : M.IsPaving := by
  classical
  have := h.finite
  rw [Matroid.isPaving_iff_forall_ncard_ge_rank]
  intro C hC
  by_contra hlt
  rw [h.rank_eq, Set.ncard_eq_toFinset_card'] at hlt
  exact hC.not_indep (by simpa using (h.indep C.toFinset).2 (Or.inl (by omega)))

omit [Fintype α] [NeZero n] in
/-- Two distinct blocks share at most `k - 1` elements. -/
theorem block_inter {k : ℕ} {A B : Finset α} (hA : #A = k + 1) (hB : #B = k + 1)
    (hs : ∑ a ∈ A, e a = ∑ a ∈ B, e a) (hne : A ≠ B) : #(A ∩ B) + 1 ≤ k := by
  by_contra hlt
  have h1 := card_sdiff_add_card_eq_card (inter_subset_left : A ∩ B ⊆ A)
  have h2 := card_sdiff_add_card_eq_card (inter_subset_right : A ∩ B ⊆ B)
  have h3 : #(A ∩ B) ≠ k + 1 := by
    intro h3
    have e1 := eq_of_subset_of_card_le (inter_subset_left : A ∩ B ⊆ A) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right : A ∩ B ⊆ B) (by omega)
    exact hne (e1.symm.trans e2)
  obtain ⟨a, ha⟩ := card_eq_one.1 (show #(A \ (A ∩ B)) = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.1 (show #(B \ (A ∩ B)) = 1 by omega)
  rw [← sum_sdiff (inter_subset_left : A ∩ B ⊆ A), ← sum_sdiff (inter_subset_right : A ∩ B ⊆ B),
    ha, hb, sum_singleton, sum_singleton] at hs
  have hab := e.injective (add_right_cancel hs)
  have ha' : a ∈ A \ (A ∩ B) := by rw [ha]; exact mem_singleton_self a
  have hb' : b ∈ B \ (A ∩ B) := by rw [hb]; exact mem_singleton_self b
  rw [mem_sdiff, mem_inter] at ha' hb'
  exact ha'.2 ⟨ha'.1, hab ▸ hb'.1⟩

theorem sum_of_dep (h : IsCyc M e c q) {A : Finset α} (hA : #A = q + 3)
    (hD : ¬ M.Indep (A : Set α)) : ∑ a ∈ A, e a = c := by
  by_contra hne
  exact hD ((h.indep A).2 (Or.inr ⟨hA, hne⟩))

theorem isSparsePaving (h : IsCyc M e c q) : M.IsSparsePaving := by
  classical
  have := h.finite
  rw [isSparsePaving_iff_circuit_inter h.isPaving, h.rank_eq]
  intro C₁ C₂ h1 h2 hne c1 c2
  rw [← Set.coe_toFinset C₁] at h1 c1 hne ⊢
  rw [← Set.coe_toFinset C₂] at h2 c2 hne ⊢
  rw [Set.ncard_coe_finset] at c1 c2
  rw [← coe_inter, Set.ncard_coe_finset]
  have := block_inter (k := q + 2) (e := e) c1 c2 ((h.sum_of_dep c1 h1.not_indep).trans
    (h.sum_of_dep c2 h2.not_indep).symm) fun h3 => hne (by rw [h3])
  omega

/-- The closure of a `(q + 2)`-subset. -/
theorem mem_closure (h : IsCyc M e c q) {S : Finset α} (hS : #S = q + 2) (x : α) :
    x ∈ M.closure (S : Set α) ↔ x ∈ S ∨ ∑ a ∈ S, e a + e x = c := by
  by_cases hx : x ∈ S
  · exact iff_of_true (M.subset_closure _ (h.sub _) (by exact_mod_cast hx)) (Or.inl hx)
  · have h1 := ((h.indep S).2 (Or.inl hS.le)).notMem_closure_iff_of_notMem
      (e := x) (by exact_mod_cast hx) (h.ground ▸ Set.mem_univ x)
    rw [← not_iff_not, h1, ← coe_insert, h.indep, card_insert_of_notMem hx, hS, sum_insert hx,
      add_comm (e x)]
    constructor
    · rintro (h2 | h2)
      · omega
      · exact not_or.2 ⟨hx, h2.2⟩
    · exact fun h2 => Or.inr ⟨rfl, (not_or.1 h2).2⟩

theorem isFlat_iff (h : IsCyc M e c q) {S : Finset α} (hS : #S = q + 2) :
    M.IsFlat (S : Set α) ↔ Closed e c S := by
  rw [Matroid.isFlat_iff_closure_eq]
  constructor
  · intro hcl
    have h1 : e.symm (c - ∑ a ∈ S, e a) ∈ M.closure (S : Set α) :=
      (h.mem_closure hS _).2 (Or.inr (by rw [e.apply_symm_apply]; abel))
    rw [hcl] at h1
    exact ⟨_, by exact_mod_cast h1, by rw [e.apply_symm_apply]; abel⟩
  · rintro ⟨y, hy, hyc⟩
    refine Set.Subset.antisymm (fun x hx => ?_) (M.subset_closure _ (h.sub _))
    rcases (h.mem_closure hS x).1 hx with h1 | h1
    · exact_mod_cast h1
    · have := e.injective (add_left_cancel (h1.trans hyc.symm))
      rw [this]; exact_mod_cast hy

/-- The independent hyperplanes are the closed `(q + 2)`-subsets. -/
theorem isIndepHyperplane_iff (h : IsCyc M e c q) (S : Finset α) :
    IsIndepHyperplane M (S : Set α) ↔ S ∈ cl e c (q + 2) := by
  have := h.finite
  rw [cl, mem_filter, mem_powersetCard]
  constructor
  · intro hH
    have h1 := (isIndepHyperplane_iff_ncard_eq_rank_sub_one hH.isHyperplane).1 hH
    rw [Set.ncard_coe_finset, h.rank_eq] at h1
    exact ⟨⟨subset_univ S, h1⟩, (h.isFlat_iff h1).1 hH.isHyperplane.isFlat⟩
  · rintro ⟨⟨-, hS⟩, hcl⟩
    have hI : M.Indep (S : Set α) := (h.indep S).2 (Or.inl hS.le)
    refine ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.2 ⟨(h.isFlat_iff hS).2 hcl, ?_⟩, hI⟩
    rw [hI.rk_eq_ncard, Set.ncard_coe_finset, hS, h.rank_eq]

/-- Simple hyperplanes are independent. -/
theorem isSimpleHyperplane_iff (h : IsCyc M e c q) (S : Finset α) :
    IsSimpleHyperplane M (S : Set α) ↔ S ∈ cl e c (q + 2) := by
  have := h.finite
  rw [← h.isIndepHyperplane_iff]
  refine ⟨?_, fun hH => hH.isSimpleHyperplane_of_two_le_rank (by rw [h.rank_eq]; omega)⟩
  rintro ⟨hH, a, ha, hflat⟩
  refine ⟨hH, (h.indep S).2 (Or.inl ?_)⟩
  by_contra hlt
  have haS : a ∈ S := by exact_mod_cast ha
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (s := S.erase a) (n := q + 2)
    (by rw [card_erase_of_mem haS]; omega)
  have haT : a ∉ T := fun h1 => (mem_erase.1 (hTS h1)).1 rfl
  have hins : #(insert a T) = q + 3 := by rw [card_insert_of_notMem haT, hT]
  have hrk := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.1 hH).2
  have hD : ¬ M.Indep ((insert a T : Finset α) : Set α) := by
    intro hI
    have h1 := hI.rk_eq_ncard
    rw [Set.ncard_coe_finset, hins] at h1
    have h2 : M.rk ((insert a T : Finset α) : Set α) ≤ M.rk (S : Set α) :=
      M.rk_mono (by exact_mod_cast insert_subset haS (hTS.trans (erase_subset a S)))
    rw [h.rank_eq] at hrk
    omega
  have hsum := h.sum_of_dep hins hD
  rw [sum_insert haT, add_comm] at hsum
  have h3 : a ∈ M.closure (T : Set α) := (h.mem_closure hT a).2 (Or.inr hsum)
  have h4 : (T : Set α) ⊆ (S : Set α) \ {a} := fun y hy => by
    have := mem_erase.1 (hTS (by exact_mod_cast hy))
    exact ⟨by exact_mod_cast this.2, this.1⟩
  have h5 := M.closure_subset_closure h4 h3
  rw [hflat.closure] at h5
  exact h5.2 rfl

/-- Every block is a multiple hyperplane. -/
theorem isMultipleHyperplane (h : IsCyc M e c q) {A : Finset α} (hA : A ∈ blk e c (q + 3)) :
    IsMultipleHyperplane M (A : Set α) := by
  have := h.finite
  rw [blk, mem_filter, mem_powersetCard] at hA
  obtain ⟨⟨-, hA⟩, hc⟩ := hA
  have hD : M.Dep (A : Set α) := by
    rw [Matroid.dep_iff]
    refine ⟨fun hI => ?_, h.sub _⟩
    rcases (h.indep A).1 hI with h1 | h1
    · omega
    · exact h1.2 hc
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #A by omega)
  have hS : #(A.erase a) = q + 2 := by rw [card_erase_of_mem ha, hA]; rfl
  have hsum : ∑ b ∈ A.erase a, e b + e a = c := by rw [sum_erase_add _ _ ha, hc]
  have hsub : (A : Set α) ⊆ M.closure (A.erase a : Finset α) := fun x hx => by
    rw [h.mem_closure hS]
    by_cases hxa : x = a
    · exact Or.inr (hxa ▸ hsum)
    · exact Or.inl (mem_erase.2 ⟨hxa, by exact_mod_cast hx⟩)
  have hflat : M.IsFlat (A : Set α) := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Set.Subset.antisymm (fun x hx => ?_) (M.subset_closure _ (h.sub _))
    have hx' := M.closure_subset_closure_of_subset_closure hsub hx
    rcases (h.mem_closure hS x).1 hx' with h1 | h1
    · exact_mod_cast mem_of_mem_erase h1
    · rw [e.injective (add_left_cancel (h1.trans hsum.symm))]; exact_mod_cast ha
  have hH := (h.isPaving.isHyperplane_closure_of_dep_finite hD
    (by rw [Set.ncard_coe_finset, hA, h.rank_eq])).1
  rw [hflat.closure] at hH
  refine ⟨hH, fun hs => ?_⟩
  have := (h.isSimpleHyperplane_iff A).1 hs
  rw [cl, mem_filter, mem_powersetCard] at this
  omega

theorem ncard_indep (h : IsCyc M e c q) :
    {H : Set α | IsIndepHyperplane M H}.ncard = #(cl e c (q + 2)) := by
  classical
  have : {H : Set α | IsIndepHyperplane M H} =
      (fun S : Finset α => (S : Set α)) '' (cl e c (q + 2) : Set (Finset α)) := by
    ext H
    rw [Set.mem_image]
    constructor
    · intro hH
      refine ⟨H.toFinset, ?_, Set.coe_toFinset H⟩
      rw [mem_coe, ← h.isIndepHyperplane_iff, Set.coe_toFinset]
      exact hH
    · rintro ⟨S, hS, rfl⟩
      exact (h.isIndepHyperplane_iff S).2 (by exact_mod_cast hS)
  rw [this, Set.ncard_image_of_injective _ coe_injective, Set.ncard_coe_finset]

theorem ncard_simple (h : IsCyc M e c q) (a : α) :
    {H : Set α | IsSimpleHyperplane M H ∧ a ∈ H}.ncard =
      #((cl e c (q + 2)).filter fun S => a ∈ S) := by
  classical
  have : {H : Set α | IsSimpleHyperplane M H ∧ a ∈ H} =
      (fun S : Finset α => (S : Set α)) ''
        (((cl e c (q + 2)).filter fun S => a ∈ S : Finset (Finset α)) : Set (Finset α)) := by
    ext H
    rw [Set.mem_image]
    constructor
    · rintro ⟨hH, ha⟩
      refine ⟨H.toFinset, ?_, Set.coe_toFinset H⟩
      rw [mem_coe, mem_filter, ← h.isSimpleHyperplane_iff, Set.coe_toFinset, Set.mem_toFinset]
      exact ⟨hH, ha⟩
    · rintro ⟨S, hS, rfl⟩
      rw [mem_coe, mem_filter] at hS
      exact ⟨(h.isSimpleHyperplane_iff S).2 hS.1, by exact_mod_cast hS.2⟩
  rw [this, Set.ncard_image_of_injective _ coe_injective, Set.ncard_coe_finset]

theorem le_ncard_multiple (h : IsCyc M e c q) (a : α) :
    #((blk e c (q + 3)).filter fun A => a ∈ A) ≤
      {H : Set α | IsMultipleHyperplane M H ∧ a ∈ H}.ncard := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (coe_injective (α := α))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨A, hA, rfl⟩
  rw [mem_coe, mem_filter] at hA
  exact ⟨h.isMultipleHyperplane hA.1, by exact_mod_cast hA.2⟩

end IsCyc

end CH
