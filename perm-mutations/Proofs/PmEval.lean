import Papers.arxiv_2410_10823.OpenQuestion

/-!
Evaluation of multilinear polynomials in the free special mutation algebra is onto the multilinear
part. The upstream development proves this inside the proof of
`finrank_multilinearPermMutation_le_quotient`; the argument is repeated here as separate statements.
Adapted from google-deepmind/formal-papers-2024, arxiv/2410.10823, OpenQuestion.lean.
-/

namespace Papers.arxiv_2410_10823

open MutationAlg

private noncomputable def mlProj {K : Type*} [Ring K] {n : ℕ}
    (w : FreeNonUnitalNonAssocAlgebra K (Fin n)) : FreeNonUnitalNonAssocAlgebra K (Fin n) := by
  classical
  exact MonoidAlgebra.ofCoeff (w.coeff.filter fun m ↦ m.IsMultilinear)

private lemma freePoly_eq_sum_single {K : Type*} [Semiring K] {X : Type*}
    (w : FreeNonUnitalNonAssocAlgebra K X) :
    w = ∑ m ∈ w.coeff.support, w.coeff m • MonoidAlgebra.single m (1 : K) := by
  classical
  ext u
  rw [MonoidAlgebra.coeff_sum]
  have hsum := map_sum (Finsupp.applyAddHom u)
    (fun m ↦ (w.coeff m • MonoidAlgebra.single m (1 : K)).coeff) w.coeff.support
  simp only [Finsupp.applyAddHom_apply] at hsum
  rw [hsum]
  have hterm : ∀ m : FreeMagma X,
      (w.coeff m • MonoidAlgebra.single m (1 : K)).coeff u =
        if m = u then w.coeff m else 0 := by
    intro m
    rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hu
  · rfl
  · exact Finsupp.notMem_support_iff.mp hu

private lemma ofMutation_sum {A : Type*} [AddCommGroup A] {p q : A} {ι : Type*}
    (s : Finset ι) (f : ι → MutationAlg p q) :
    ofMutation p q (∑ i ∈ s, f i) = ∑ i ∈ s, ofMutation p q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ofMutation_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ofMutation_add, ih]

private lemma hasFixedXDeg_evalSpec_single (K : Type*) [Field K] (n : ℕ) (m : FreeMagma (Fin n)) :
    HasFixedXDeg
      (ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
        (evalSpec K n (MonoidAlgebra.single m (1 : K))).1)
      m.varCount := by
  induction m with
  | ih1 i =>
    have hof : MonoidAlgebra.single (FreeMagma.of i) (1 : K) =
        FreeNonUnitalNonAssocAlgebra.of K i := rfl
    have hdeg : (FreeMagma.of i : FreeMagma (Fin n)).varCount =
        fun j ↦ if i = j then 1 else 0 := funext (FreeMagma.varCount_of i)
    rw [hof, evalSpec, FreeNonUnitalNonAssocAlgebra.lift_of_apply, hdeg]
    exact hasFixedXDeg_permGenX K i
  | ih2 m₁ m₂ ih₁ ih₂ =>
    have hmul : MonoidAlgebra.single (m₁ * m₂) (1 : K) =
        MonoidAlgebra.single m₁ (1 : K) * MonoidAlgebra.single m₂ (1 : K) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    have hvar : (m₁ * m₂).varCount = m₁.varCount + m₂.varCount :=
      funext (FreeMagma.varCount_mul m₁ m₂)
    rw [hmul, map_mul, hvar]
    have hdeg1 : m₁.varCount + (0 : Fin n → ℕ) = m₁.varCount := add_zero _
    have hdeg2 : m₂.varCount + (0 : Fin n → ℕ) = m₂.varCount := add_zero _
    have hp := hdeg1 ▸ hasFixedXDeg_mul ih₁ (hasFixedXDeg_permGenP K n)
    have hq := hdeg2 ▸ hasFixedXDeg_mul ih₂ (hasFixedXDeg_permGenQ K n)
    have hsub1 := hasFixedXDeg_mul hp ih₂
    have hsub2 : HasFixedXDeg
        (ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
            (evalSpec K n (MonoidAlgebra.single m₂ 1)).1 * permGenQ K (Fin n) *
          ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
            (evalSpec K n (MonoidAlgebra.single m₁ 1)).1)
        (m₁.varCount + m₂.varCount) := by
      rw [add_comm m₁.varCount m₂.varCount]
      exact hasFixedXDeg_mul hq ih₁
    exact hasFixedXDeg_sub hsub1 hsub2

private lemma hasFixedXDeg_sum {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → FreePermAlgebra R (Fin n ⊕ Fin 2)) (d : Fin n → ℕ)
    (hf : ∀ i ∈ s, HasFixedXDeg (f i) d) :
    HasFixedXDeg (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasFixedXDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasFixedXDeg_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFixedXDeg_evalSpec_of_multilinear {K : Type*} [Field K] {n : ℕ}
    {w : FreeNonUnitalNonAssocAlgebra K (Fin n)}
    (hw : FreeNonUnitalNonAssocAlgebra.IsMultilinear w) :
    HasFixedXDeg (ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n)) (evalSpec K n w).1)
      (fun _ ↦ 1) := by
  have hsum : ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n)) (evalSpec K n w).1 =
      ∑ m ∈ w.coeff.support, w.coeff m •
        ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
          (evalSpec K n (MonoidAlgebra.single m (1 : K))).1 := by
    have hcoe : ∀ f : FreeMagma (Fin n) → freeSpecialPermMutation K (Fin n),
        (∑ m ∈ w.coeff.support, f m).1 = ∑ m ∈ w.coeff.support, (f m).1 :=
      fun f ↦ map_sum (freeSpecialPermMutation K (Fin n)).subtype f w.coeff.support
    conv_lhs => rw [freePoly_eq_sum_single w, map_sum, hcoe]
    rw [ofMutation_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, NonUnitalSubalgebra.coe_smul, ofMutation_smul]
  rw [hsum]
  refine hasFixedXDeg_sum _ _ _ fun m hm ↦ hasFixedXDeg_smul _ ?_
  have hm_ml : m.IsMultilinear :=
    hw m (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr (Finsupp.mem_support_iff.mp hm))
  have hd : m.varCount = fun _ ↦ 1 := funext (FreeMagma.isMultilinear_iff.mp hm_ml)
  exact hd ▸ hasFixedXDeg_evalSpec_single K n m

theorem evalSpec_mem_multilinear {K : Type*} [Field K] {n : ℕ}
    {w : FreeNonUnitalNonAssocAlgebra K (Fin n)}
    (hw : FreeNonUnitalNonAssocAlgebra.IsMultilinear w) :
    evalSpec K n w ∈ multilinearPermMutation K n :=
  hasFixedXDeg_evalSpec_of_multilinear hw

theorem exists_multilinear_evalSpec_eq {K : Type*} [Field K] {n : ℕ}
    {v : freeSpecialPermMutation K (Fin n)} (hv : v ∈ multilinearPermMutation K n) :
    ∃ w ∈ multilinearFreePolySubmodule K n, evalSpec K n w = v := by
  have hsurj_spec : Function.Surjective (evalSpec K n) := by
    rintro ⟨val, hmem⟩
    induction hmem using NonUnitalAlgebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact ⟨FreeNonUnitalNonAssocAlgebra.of K i, by
        simp [evalSpec, FreeNonUnitalNonAssocAlgebra.lift_of_apply]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ iha ihb =>
      obtain ⟨wa, hwa⟩ := iha
      obtain ⟨wb, hwb⟩ := ihb
      refine ⟨wa + wb, Subtype.ext ?_⟩
      change (evalSpec K n (wa + wb)).1 = a + b
      rw [map_add, hwa, hwb]; rfl
    | smul r a _ iha =>
      obtain ⟨wa, hwa⟩ := iha
      refine ⟨r • wa, Subtype.ext ?_⟩
      change (evalSpec K n (r • wa)).1 = r • a
      rw [map_smul, hwa]; rfl
    | mul a b _ _ iha ihb =>
      obtain ⟨wa, hwa⟩ := iha
      obtain ⟨wb, hwb⟩ := ihb
      refine ⟨wa * wb, Subtype.ext ?_⟩
      change (evalSpec K n (wa * wb)).1 = a * b
      rw [map_mul, hwa, hwb]; rfl
  obtain ⟨w, hw_eq⟩ := hsurj_spec v
  have hml_mem : mlProj w ∈ multilinearFreePolySubmodule K n := by
    intro m hm
    rw [FreeNonUnitalNonAssocAlgebra.mem_support_iff] at hm
    dsimp only [mlProj] at hm
    rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply] at hm
    split_ifs at hm with hp
    · exact hp
    · exact absurd rfl hm
  have hrem_zero : evalSpec K n (w - mlProj w) = 0 := by
    apply Subtype.ext
    apply MutationAlg.ext
    rw [ZeroMemClass.coe_zero, ofMutation_zero]
    ext u
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hu_ne
    have h1 : permWordXDeg u = fun _ ↦ 1 := by
      have hdiff : ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
          (evalSpec K n (w - mlProj w)).1 =
          ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n)) v.1 -
            ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
              (evalSpec K n (mlProj w)).1 := by
        rw [map_sub, hw_eq]
        change ofMutation _ _ (v.1 - (evalSpec K n (mlProj w)).1) = _
        rw [ofMutation_sub]
      have hfx : HasFixedXDeg
          (ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
            (evalSpec K n (w - mlProj w)).1) (fun _ ↦ 1) :=
        hdiff ▸ hasFixedXDeg_sub hv (hasFixedXDeg_evalSpec_of_multilinear hml_mem)
      exact funext (hfx u hu_ne)
    have hrem_sum : ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
        (evalSpec K n (w - mlProj w)).1 =
        ∑ m ∈ (w - mlProj w).coeff.support, (w - mlProj w).coeff m •
          ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
            (evalSpec K n (MonoidAlgebra.single m (1 : K))).1 := by
      have hcoe : ∀ f : FreeMagma (Fin n) → freeSpecialPermMutation K (Fin n),
          (∑ m ∈ (w - mlProj w).coeff.support, f m).1 =
            ∑ m ∈ (w - mlProj w).coeff.support, (f m).1 :=
        fun f ↦ map_sum (freeSpecialPermMutation K (Fin n)).subtype f _
      conv_lhs => rw [freePoly_eq_sum_single (w - mlProj w), map_sum, hcoe]
      rw [ofMutation_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, NonUnitalSubalgebra.coe_smul, ofMutation_smul]
    rw [hrem_sum, MonoidAlgebra.coeff_sum] at hu_ne
    have hsum_u := map_sum (Finsupp.applyAddHom u)
      (fun m ↦ ((w - mlProj w).coeff m •
        ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
          (evalSpec K n (MonoidAlgebra.single m (1 : K))).1).coeff)
      (w - mlProj w).coeff.support
    simp only [Finsupp.applyAddHom_apply] at hsum_u
    rw [hsum_u] at hu_ne
    have hex : ∃ m ∈ (w - mlProj w).coeff.support,
        ((w - mlProj w).coeff m • ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
          (evalSpec K n (MonoidAlgebra.single m (1 : K))).1).coeff u ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hu_ne (Finset.sum_eq_zero fun m hm ↦ hnone m hm)
    obtain ⟨m, hm_supp, hm_ne⟩ := hex
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hm_ne
    have hsingle_ne : (ofMutation (permGenP K (Fin n)) (permGenQ K (Fin n))
        (evalSpec K n (MonoidAlgebra.single m (1 : K))).1).coeff u ≠ 0 :=
      right_ne_zero_of_mul hm_ne
    have hdeg_m := funext (hasFixedXDeg_evalSpec_single K n m u hsingle_ne)
    rw [h1] at hdeg_m
    have hm_coeff : (w - mlProj w).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm_supp
    dsimp only [mlProj] at hm_coeff
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_ofCoeff, Finsupp.sub_apply,
      Finsupp.filter_apply] at hm_coeff
    split_ifs at hm_coeff with hp
    · exact hm_coeff (sub_self _)
    · exact hp (FreeMagma.isMultilinear_iff.mpr fun i ↦ (congrFun hdeg_m i).symm)
  have hproj_eq : evalSpec K n (mlProj w) = v := by
    have hsub : mlProj w = w - (w - mlProj w) := by abel
    rw [hsub, map_sub, hrem_zero, sub_zero, hw_eq]
  exact ⟨mlProj w, hml_mem, hproj_eq⟩

end Papers.arxiv_2410_10823
