import Proofs.LehmerSwapEq
import Proofs.LehmerPi_Count
import Proofs.LehmerPi_Div
import Proofs.LehmerLim_Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension count

Coordinates with respect to the basis `cntVec` of the swap space are filtered by the number of
blocks. The functionals `L r y ξ` read off, on the `r`-th graded piece, the values of a polynomial
that is divisible by `prodU * ePoly`, and such polynomials are counted.
-/

namespace LehmerLim

open Finset MvPolynomial

/-- The parameters of a subset: the `b i` are positive and all labels fit into `m + 1` places. -/
lemma omega_params (m : ℕ) (A : Finset (Fin m)) :
    (∀ i : Fin (LehmerSwap.blockCount m A), 1 ≤ LehmerSwap.omegaB m A i) ∧
      LehmerSwap.blockCount m A +
        ∑ i : Fin (LehmerSwap.blockCount m A), LehmerSwap.omegaA m A i +
        ∑ i : Fin (LehmerSwap.blockCount m A), LehmerSwap.omegaB m A i ≤ m + 1 := by
  have hcfg := LehmerSwap.stdCfg_isCfg (m := m) (A := A)
  rcases hcfg with ⟨hA, hB, hP, _, _, _⟩
  refine ⟨fun i => ?_, ?_⟩
  · have hmem : LehmerSwap.blockStart m A i ∈
        Finset.univ.filter (fun j : Fin m =>
          (LehmerSwap.blockStart m A i).val ≤ j.val ∧ j ∈ A ∧
          (∀ k : Fin (LehmerSwap.blockCount m A), k.val = i.val + 1 →
            (LehmerSwap.blockStart m A k).val > j.val)) := by
      rw [LehmerSwap.mem_omegaB_filter]
      have hmem0 := LehmerSwap.blockStart_mem i
      have hA_mem : LehmerSwap.blockStart m A i ∈ A := by
        unfold LehmerSwap.blockStarts at hmem0
        exact (Finset.mem_filter.mp hmem0).2.1
      refine ⟨le_rfl, hA_mem, ?_⟩
      intro k hk
      have hlt : i < k := Fin.lt_def.mpr (by omega)
      exact Fin.lt_def.mp (LehmerSwap.blockStart_strictMono hlt)
    have hpos : 0 < LehmerSwap.omegaB m A i :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · set r := LehmerSwap.blockCount m A
    let f := LehmerSwap.stdCfg m A
    have hdisjP : Pairwise (fun i j : Fin r =>
        Disjoint (Finset.univ.filter (fun x => f x = LehmerSwap.labP i))
                 (Finset.univ.filter (fun x => f x = LehmerSwap.labP j))) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      exact hij (by simpa [LehmerSwap.labP] using h1.symm.trans h2)
    have hdisjA : Pairwise (fun i j : Fin r =>
        Disjoint (Finset.univ.filter (fun x => f x = LehmerSwap.labA i))
                 (Finset.univ.filter (fun x => f x = LehmerSwap.labA j))) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      exact hij (by simpa [LehmerSwap.labA] using h1.symm.trans h2)
    have hdisjB : Pairwise (fun i j : Fin r =>
        Disjoint (Finset.univ.filter (fun x => f x = LehmerSwap.labB i))
                 (Finset.univ.filter (fun x => f x = LehmerSwap.labB j))) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      exact hij (by simpa [LehmerSwap.labB] using h1.symm.trans h2)
    let SP := Finset.univ.biUnion (fun i : Fin r => Finset.univ.filter (fun x => f x = LehmerSwap.labP i))
    let SA := Finset.univ.biUnion (fun i : Fin r => Finset.univ.filter (fun x => f x = LehmerSwap.labA i))
    let SB := Finset.univ.biUnion (fun i : Fin r => Finset.univ.filter (fun x => f x = LehmerSwap.labB i))
    have hcardP : SP.card = r := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hdisjP hij)]
      have hsum : ∑ i : Fin r, (Finset.univ.filter (fun x => f x = LehmerSwap.labP i)).card = ∑ _ : Fin r, 1 :=
        Finset.sum_congr rfl fun i _ => hP i
      simpa [hsum]
    have hcardA : SA.card = ∑ i : Fin r, LehmerSwap.omegaA m A i := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hdisjA hij)]
      exact Finset.sum_congr rfl fun i _ => hA i
    have hcardB : SB.card = ∑ i : Fin r, LehmerSwap.omegaB m A i := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hdisjB hij)]
      exact Finset.sum_congr rfl fun i _ => hB i
    have hPA : Disjoint SP SA := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
      have h1 := (Finset.mem_filter.mp hxi).2
      have h2 := (Finset.mem_filter.mp hyj).2
      have heq : LehmerSwap.labP i = LehmerSwap.labA j := h1.symm.trans h2
      cases heq
    have hPAB : Disjoint (SP ∪ SA) SB := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
      have h2 := (Finset.mem_filter.mp hyj).2
      rcases Finset.mem_union.mp hx with hxp | hxa
      · rcases Finset.mem_biUnion.mp hxp with ⟨i, _, hxi⟩
        have h1 := (Finset.mem_filter.mp hxi).2
        have heq : LehmerSwap.labP i = LehmerSwap.labB j := h1.symm.trans h2
        cases heq
      · rcases Finset.mem_biUnion.mp hxa with ⟨i, _, hxi⟩
        have h1 := (Finset.mem_filter.mp hxi).2
        have heq : LehmerSwap.labA i = LehmerSwap.labB j := h1.symm.trans h2
        cases heq
    have hsub : (SP ∪ SA) ∪ SB ⊆ (Finset.univ : Finset (Fin (m + 1))) := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hPAB, Finset.card_union_of_disjoint hPA,
      hcardP, hcardA, hcardB, Finset.card_fin] at hle
    omega

variable {m : ℕ}

/-- The polynomial of the parameters `a`, `b` in `2 * r` variables, with its scalar factor. -/
noncomputable def polyQ (m r : ℕ) {ρ : ℕ} (a b : Fin ρ → ℕ) : MvPolynomial (Fin (2 * r)) ℂ :=
  if h : ρ = r then
    C (((m + 1 - (ρ + ∑ i, a i + ∑ i, b i)).factorial : ℂ)⁻¹ *
        ∏ i, (((a i).factorial : ℂ)⁻¹ * ((b i).factorial : ℂ)⁻¹)) *
      LehmerPi.PiOmega (fun i => a (Fin.cast h.symm i)) (fun i => b (Fin.cast h.symm i))
  else 0

lemma eval_fpoly (w : Fin 2 → ℂ) (a b : ℕ) :
    eval w (LehmerPi.fpoly a b) = (1 - w 0) ^ a *
      ∑ j ∈ range b, -((b.factorial : ℂ) / (b - j).factorial) * w 0 ^ (b - (j + 1)) *
        w 1 ^ (j + 1) := by
  simp [LehmerPi.fpoly, LehmerPi.gpoly]

lemma eval_polyQ (r : ℕ) {ρ : ℕ} (a b : Fin ρ → ℕ) (y s : Fin r → ℂ) :
    eval (LehmerPi.evalYU y fun i => y i / s i) (polyQ m r a b) =
      if h : ρ = r then ((m + 1 - (ρ + ∑ i, a i + ∑ i, b i)).factorial : ℂ)⁻¹ *
        ∏ i : Fin ρ, ((1 - y (Fin.cast h i)) ^ a i / (a i).factorial) *
          (y (Fin.cast h i) ^ b i / (b i).factorial *
            -∑ j ∈ range (b i), ((b i).factorial : ℂ) / (b i - j).factorial *
              (s (Fin.cast h i))⁻¹ ^ (j + 1))
      else 0 := by
  by_cases h : ρ = r
  · subst h
    simp only [polyQ, dif_pos, map_mul, eval_C, LehmerPi.PiOmega, map_prod, eval_rename,
      Fin.cast_eq_self, mul_assoc]
    congr 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [eval_fpoly]
    have h0 : (LehmerPi.evalYU y (fun i => y i / s i) ∘ fun c : Fin 2 =>
        if c = 0 then LehmerPi.yIdx i else LehmerPi.uIdx i) 0 = y i := by
      simp [LehmerPi.evalYU_yIdx]
    have h1 : (LehmerPi.evalYU y (fun i => y i / s i) ∘ fun c : Fin 2 =>
        if c = 0 then LehmerPi.yIdx i else LehmerPi.uIdx i) 1 = y i / s i := by
      simp [LehmerPi.evalYU_uIdx]
    rw [h0, h1]
    have hs : ∑ j ∈ range (b i), -(((b i).factorial : ℂ) / (b i - j).factorial) *
        y i ^ (b i - (j + 1)) * (y i / s i) ^ (j + 1) =
        y i ^ b i * -∑ j ∈ range (b i), ((b i).factorial : ℂ) / (b i - j).factorial *
          (s i)⁻¹ ^ (j + 1) := by
      rw [mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj' : b i - (j + 1) + (j + 1) = b i := Nat.sub_add_cancel (mem_range.mp hj)
      have hp : y i ^ b i = y i ^ (b i - (j + 1)) * y i ^ (j + 1) := by rw [← pow_add, hj']
      rw [div_eq_mul_inv (y i), mul_pow, hp]
      ring
    rw [hs]
    ring
  · simp [polyQ, h]

lemma polyQ_dvd (r : ℕ) {ρ : ℕ} (a b : Fin ρ → ℕ) (hb : ∀ i, 1 ≤ b i) :
    LehmerPi.prodU ∣ polyQ m r a b := by
  unfold polyQ
  split_ifs with h
  · exact (LehmerPi.prodU_dvd_PiOmega fun i => hb _).mul_left _
  · exact dvd_zero _

lemma polyQ_degree (r : ℕ) {ρ : ℕ} (a b : Fin ρ → ℕ)
    (hN : ρ + ∑ i, a i + ∑ i, b i ≤ m + 1) : (polyQ m r a b).totalDegree ≤ m + 1 - r := by
  by_cases h : ρ = r
  · subst h
    simp only [polyQ, dif_pos, Fin.cast_eq_self]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (LehmerPi.totalDegree_PiOmega_le _ _).trans (by omega)
  · simp [polyQ, h]

/-- The coordinates that vanish on subsets with at least `r` blocks. -/
def filt (m r : ℕ) : Submodule ℂ (Finset (Fin m) → ℂ) where
  carrier := {x | ∀ A, r ≤ LehmerSwap.blockCount m A → x A = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy A hA => by simp [hx A hA, hy A hA]
  smul_mem' := fun q x hx A hA => by simp [hx A hA]

/-- The polynomial attached to the coordinates on subsets with exactly `r` blocks. -/
noncomputable def polyR (m r : ℕ) : (Finset (Fin m) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (2 * r)) ℂ :=
  Fintype.linearCombination ℂ fun A => polyQ m r (LehmerSwap.omegaA m A) (LehmerSwap.omegaB m A)

lemma cntFun_cast {ρ r : ℕ} (h : ρ = r) (a b : Fin ρ → ℕ) :
    LehmerSwap.cntFun (K := ℂ) (m := m) r (fun i => a (Fin.cast h.symm i))
      (fun i => b (Fin.cast h.symm i)) = LehmerSwap.cntFun ρ a b := by
  subst h; rfl

/-- On the filtration step `r + 1` the kernel of `polyR` is the step `r`. -/
lemma polyR_ker (r : ℕ) {x : Finset (Fin m) → ℂ} (hx : x ∈ filt m (r + 1))
    (h0 : polyR m r x = 0) : x ∈ filt m r := by
  classical
  intro A hA
  by_cases hAr : r + 1 ≤ LehmerSwap.blockCount m A
  · exact hx A hAr
  have hAe : LehmerSwap.blockCount m A = r := by omega
  let g : {A : Finset (Fin m) // LehmerSwap.blockCount m A = r} →
      {p : (Fin r → ℕ) × (Fin r → ℕ) // ∀ i, 1 ≤ p.2 i} := fun B =>
    ⟨(fun i => LehmerSwap.omegaA m B.1 (Fin.cast B.2.symm i),
      fun i => LehmerSwap.omegaB m B.1 (Fin.cast B.2.symm i)), fun i => (omega_params m B.1).1 _⟩
  have hg : Function.Injective g := by
    intro B B' hBB
    have h1 := congrArg (fun p => p.1.1) hBB
    have h2 := congrArg (fun p => p.1.2) hBB
    apply Subtype.ext
    apply (LehmerSwap.linearIndependent_cntVec (K := ℂ) m).injective
    apply Subtype.ext
    show LehmerSwap.cntFun _ _ _ = LehmerSwap.cntFun _ _ _
    rw [← cntFun_cast B.2, ← cntFun_cast B'.2]
    exact congrArg₂ (fun a b => LehmerSwap.cntFun (K := ℂ) (m := m) r a b) h1 h2
  have hli := (LehmerPi.linearIndependent_PiOmega r).comp g hg
  rw [Fintype.linearIndependent_iff] at hli
  let κ : Finset (Fin m) → ℂ := fun B =>
    ((m + 1 - (LehmerSwap.blockCount m B + ∑ i, LehmerSwap.omegaA m B i +
      ∑ i, LehmerSwap.omegaB m B i)).factorial : ℂ)⁻¹ *
      ∏ i, (((LehmerSwap.omegaA m B i).factorial : ℂ)⁻¹ *
        ((LehmerSwap.omegaB m B i).factorial : ℂ)⁻¹)
  have hκ : κ A ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _))
      (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_) <;>
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
  have hsum : ∑ B : {A : Finset (Fin m) // LehmerSwap.blockCount m A = r},
      (x B.1 * κ B.1) • (LehmerPi.PiOmega (g B).1.1 (g B).1.2) = 0 := by
    rw [← h0, polyR, Fintype.linearCombination_apply,
      ← sum_filter_add_sum_filter_not univ (fun A => LehmerSwap.blockCount m A = r)]
    rw [sum_eq_zero (s := univ.filter fun A => ¬ LehmerSwap.blockCount m A = r), add_zero]
    · rw [← sum_subtype_eq_sum_filter, subtype_univ]
      refine sum_congr rfl fun B _ => ?_
      rw [polyQ, dif_pos B.2, mul_smul, C_mul']
    · intro B hB
      rw [polyQ, dif_neg (mem_filter.mp hB).2, smul_zero]
  have := hli _ hsum ⟨A, hAe⟩
  exact (mul_eq_zero.mp this).resolve_right hκ

lemma ePoly_one : (LehmerPi.ePoly (r := 1)) = 1 := by
  simp [LehmerPi.ePoly]

lemma dvd_of_one {P : MvPolynomial (Fin (2 * 1)) ℂ} (h : LehmerPi.prodU (r := 1) ∣ P) :
    LehmerPi.prodU (r := 1) * LehmerPi.ePoly (r := 1) ∣ P := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq, ePoly_one]
  ring

lemma smul_dvd_aux {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} (q : ℂ) (h : P ∣ Q) : P ∣ q • Q := by
  rw [← C_mul']
  exact h.mul_left _

lemma finrank_zero_vars (W : Submodule ℂ (MvPolynomial (Fin (2 * 0)) ℂ)) :
    Module.finrank ℂ W ≤ 1 := by
  haveI : IsEmpty (Fin (2 * 0)) := ⟨fun i => absurd i.2 (by simp)⟩
  let e := (isEmptyAlgEquiv ℂ (Fin (2 * 0))).toLinearEquiv
  haveI : Module.Finite ℂ (MvPolynomial (Fin (2 * 0)) ℂ) := Module.Finite.equiv e.symm
  calc Module.finrank ℂ W ≤ Module.finrank ℂ (MvPolynomial (Fin (2 * 0)) ℂ) :=
        Submodule.finrank_le W
    _ = 1 := by rw [e.finrank_eq, Module.finrank_self]

/-- A subspace of the swap space on which the functionals `L` vanish at all resonances has dimension
at most `∑ r, (k + 1 - r).choose (2 * r)` with `k = k' + 1`. -/
theorem finrank_le_of_values {k' : ℕ}
  (L : (r : ℕ) → (Fin r → ℚ) → (Fin r → ℤ) → ((Equiv.Perm (Fin (k' + 1)) → ℂ) →ₗ[ℂ] ℂ))
  (hval : ∀ (ρ r : ℕ) (a b : Fin ρ → ℕ), (∀ i, 1 ≤ b i) → ρ + ∑ i, a i + ∑ i, b i ≤ k' + 1 → ρ ≤ r →
    ∀ (y : Fin r → ℚ) (ξ : Fin r → ℤ), StrictAnti y → (∀ i, 0 < y i) → (∀ i, y i < 1) → (∀ i, ξ i ≠ 0) →
    L r y ξ (LehmerSwap.cntFun (K := ℂ) (m := k') ρ a b) =
      if h : ρ = r then ((k' + 1 - (ρ + ∑ i, a i + ∑ i, b i)).factorial : ℂ)⁻¹ *
        ∏ i : Fin ρ, ((1 - (y (Fin.cast h i) : ℂ)) ^ a i / (a i).factorial) *
          ((y (Fin.cast h i) : ℂ) ^ b i / (b i).factorial *
            -∑ j ∈ range (b i), ((b i).factorial : ℂ) / (b i - j).factorial * (2 * Real.pi * Complex.I * ξ (Fin.cast h i))⁻¹ ^ (j + 1))
      else 0)
  (V : Submodule ℂ (Equiv.Perm (Fin (k' + 1)) → ℂ)) (hS : V ≤ LehmerSwap.swapSpace ℂ k')
  (hV : ∀ c ∈ V, ∀ r, 2 ≤ r → ∀ (y : Fin r → ℚ) (ξ : Fin r → ℤ), Resonant ξ y → L r y ξ c = 0) :
  Module.finrank ℂ V ≤ ∑ r ∈ range (k' + 2), (k' + 2 - r).choose (2 * r) := by
  classical
  -- coordinates with respect to `cntVec`
  let T : (Finset (Fin k') → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin (k' + 1)) → ℂ) :=
    (LehmerSwap.swapSpace ℂ k').subtype ∘ₗ
      Fintype.linearCombination ℂ (LehmerSwap.cntVec (K := ℂ) k')
  have hTinj : Function.Injective T :=
    (Submodule.injective_subtype _).comp
      (linearIndependent_iff_injective_fintypeLinearCombination.mp (LehmerSwap.linearIndependent_cntVec (K := ℂ) k'))
  have hT : ∀ x, T x = ∑ A, x A • LehmerSwap.cntFun (K := ℂ) (m := k')
      (LehmerSwap.blockCount k' A) (LehmerSwap.omegaA k' A) (LehmerSwap.omegaB k' A) := fun x => by
    simp [T, Fintype.linearCombination_apply, LehmerSwap.cntVec]
  have hrange : LinearMap.range T = LehmerSwap.swapSpace ℂ k' := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      exact Submodule.coe_mem _
    · rw [LinearMap.finrank_range_of_inj hTinj, LehmerSwap.finrank_swapSpace]
      simp
  let U : Submodule ℂ (Finset (Fin k') → ℂ) := V.comap T
  have hUV : Module.finrank ℂ U = Module.finrank ℂ V := by
    have hmap : U.map T = V := by
      rw [Submodule.map_comap_eq, hrange]
      exact inf_eq_right.mpr hS
    rw [← hmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective T hTinj U))
  -- the functionals are values of the polynomials
  have heval : ∀ (r : ℕ) (x : Finset (Fin k') → ℂ), x ∈ filt k' (r + 1) →
      ∀ (y : Fin r → ℚ) (ξ : Fin r → ℤ), StrictAnti y → (∀ i, 0 < y i) → (∀ i, y i < 1) →
      (∀ i, ξ i ≠ 0) → L r y ξ (T x) =
        eval (LehmerPi.evalYU (fun i => (y i : ℂ))
          (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * ξ i))) (polyR k' r x) := by
    intro r x hx y ξ hy h0 h1 hξ
    rw [hT, map_sum, polyR, Fintype.linearCombination_apply, map_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [map_smul, smul_eq_mul, smul_eval]
    by_cases hA : r + 1 ≤ LehmerSwap.blockCount k' A
    · rw [hx A hA, zero_mul, zero_mul]
    · congr 1
      rw [hval _ r _ _ (omega_params k' A).1 (omega_params k' A).2 (by omega) y ξ hy h0 h1 hξ,
        eval_polyQ]
  have hstep : ∀ r, Module.finrank ℂ (U ⊓ filt k' (r + 1) : Submodule ℂ _) ≤
      Module.finrank ℂ (U ⊓ filt k' r : Submodule ℂ _) + (k' + 2 - r).choose (2 * r) := by
    intro r
    let P := (polyR k' r).domRestrict (U ⊓ filt k' (r + 1))
    have hrk := LinearMap.finrank_range_add_finrank_ker P
    have hker : Module.finrank ℂ (LinearMap.ker P) ≤
        Module.finrank ℂ (U ⊓ filt k' r : Submodule ℂ _) := by
      let f : LinearMap.ker P →ₗ[ℂ] (U ⊓ filt k' r : Submodule ℂ _) :=
        LinearMap.codRestrict _
          ((U ⊓ filt k' (r + 1)).subtype ∘ₗ (LinearMap.ker P).subtype) fun z =>
            ⟨z.1.2.1, polyR_ker r z.1.2.2 z.2⟩
      exact LinearMap.finrank_le_finrank_of_injective (f := f) fun z z' h =>
        Subtype.ext (Subtype.ext (congrArg (fun q => q.1) h))
    have himg : Module.finrank ℂ (LinearMap.range P) ≤ (k' + 2 - r).choose (2 * r) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa using finrank_zero_vars (LinearMap.range P)
      · refine LehmerPi.finrank_le_choose (k := k' + 1) hr _ ?_
        rintro _ ⟨⟨x, hxU, hxF⟩, rfl⟩
        have hval' : P ⟨x, hxU, hxF⟩ = ∑ A, x A • polyQ k' r (LehmerSwap.omegaA k' A)
            (LehmerSwap.omegaB k' A) := by
          simp [P, polyR, Fintype.linearCombination_apply]
        have hU : LehmerPi.prodU ∣ P ⟨x, hxU, hxF⟩ := by
          rw [hval']
          exact dvd_sum fun A _ => smul_dvd_aux _ (polyQ_dvd r _ _ (omega_params k' A).1)
        constructor
        · rcases Nat.lt_or_ge r 2 with hr2 | hr2
          · obtain rfl : r = 1 := by omega
            exact dvd_of_one hU
          · refine LehmerPi.prodU_mul_ePoly_dvd hr2 _ hU fun y ξ hy h01 hξ hres => ?_
            have h := heval r x hxF y ξ hy (fun i => (h01 i).1) (fun i => (h01 i).2) hξ
            rw [hV _ hxU r hr2 y ξ ⟨hy, fun i => (h01 i).1, fun i => (h01 i).2, hξ, hres⟩] at h
            exact h.symm
        · rw [hval']
          exact totalDegree_finsetSum_le fun A _ =>
            (totalDegree_smul_le _ _).trans (polyQ_degree r _ _ (omega_params k' A).2)
    omega
  have hall : ∀ n, Module.finrank ℂ (U ⊓ filt k' n : Submodule ℂ _) ≤
      ∑ r ∈ range n, (k' + 2 - r).choose (2 * r) := by
    intro n
    induction n with
    | zero =>
      have : (U ⊓ filt k' 0 : Submodule ℂ _) = ⊥ := by
        rw [eq_bot_iff]
        exact fun x hx => funext fun A => hx.2 A (Nat.zero_le _)
      simp [this]
    | succ n ih =>
      rw [sum_range_succ]
      exact (hstep n).trans (Nat.add_le_add_right ih _)
  have htop : (U ⊓ filt k' (k' + 2) : Submodule ℂ _) = U := by
    refine inf_eq_left.mpr fun x _ A hA => ?_
    have := (omega_params k' A).2
    omega
  rw [← hUV, ← htop]
  exact hall _

end LehmerLim
