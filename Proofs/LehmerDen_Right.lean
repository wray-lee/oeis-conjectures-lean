import Proofs.LehmerDen_Asg
import Proofs.LehmerDen_Lim
import Proofs.LehmerDen_Pair
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The value of a word as a symmetric integral

`dRun k t l F 0 ![]` is a sum over the assignments of the elements to `n` letters, where the letter
with the list of elements `J` has the position function `aR z J` and the density `chiR ξ J`.
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The position function of a letter with the given elements (in decreasing order of position). -/
noncomputable def aR (z : ℕ → ℝ) : List ℕ → ℝ → ℂ
  | [] => fun x => if 0 < x ∧ x < 1 then 1 else 0
  | i :: J => fun x => (z i : ℂ)⁻¹ * (if posz z x < z i then aR z J x else 0) -
      if J = [] ∧ x = lam i then 1 else 0

/-- The density of a letter with the given elements. -/
noncomputable def chiR (ξ : ℕ → ℤ) : List ℕ → ℝ → ℂ
  | [] => fun _ => 1
  | i :: J => opA (ξ i) (chiR ξ J)

lemma BP.sub {a b : ℝ → ℂ} (ha : BP a) (hb : BP b) : BP fun x => a x - b x := by
  obtain ⟨ha, B, hB⟩ := ha
  obtain ⟨hb, C, hC⟩ := hb
  exact ⟨ha.sub hb, B + C, fun x => (norm_sub_le _ _).trans (add_le_add (hB x) (hC x))⟩

lemma BP_aR (z : ℕ → ℝ) : ∀ J : List ℕ, BP (aR z J)
  | [] => (BP_const 1).ite measurableSet_Ioo
  | i :: J => by
    refine BP.sub ((BP_const _).mul ((BP_aR z J).ite
      (measurableSet_lt (measurable_posz z) measurable_const))) ((BP_const 1).ite ?_)
    by_cases h : J = []
    · simp only [h, true_and]; exact measurableSet_singleton _
    · simp [h]

lemma chiR_smooth (ξ : ℕ → ℤ) : ∀ J : List ℕ, ContDiff ℝ (⊤ : ℕ∞) (chiR ξ J)
  | [] => contDiff_const
  | i :: J => opA_smooth (ξ i) (chiR_smooth ξ J)

lemma aR_lam (z : ℕ → ℝ) {i : ℕ} : ∀ J : List ℕ, i ∉ J → aR z J (lam i) = 0
  | [], _ => if_neg (lam_notMem i)
  | j :: J, h => by
    have h1 : i ≠ j := fun he => h (he ▸ List.mem_cons_self)
    have h2 := aR_lam z J fun he => h (List.mem_cons_of_mem _ he)
    simp only [aR, h2, ite_self, mul_zero, zero_sub, neg_eq_zero, ite_eq_right_iff, and_imp]
    exact fun _ h3 => absurd (lam_injective h3) h1

variable {z : ℕ → ℝ} {ξ : ℕ → ℤ} {N : ℕ}

/-- The elements of the list are in decreasing order of position. -/
structure Adm (z : ℕ → ℝ) (ξ : ℕ → ℤ) (N : ℕ) (l : List ℕ) : Prop where
  anti : l.Pairwise fun i j => z j < z i
  lt : ∀ i ∈ l, i < N
  pos : ∀ i ∈ l, 0 < z i
  lt_one : ∀ i ∈ l, z i < 1
  ne : ∀ i ∈ l, ξ i ≠ 0

lemma Adm.tail {i : ℕ} {l : List ℕ} (h : Adm z ξ N (i :: l)) : Adm z ξ N l where
  anti := (List.pairwise_cons.mp h.anti).2
  lt j hj := h.lt j (List.mem_cons_of_mem _ hj)
  pos j hj := h.pos j (List.mem_cons_of_mem _ hj)
  lt_one j hj := h.lt_one j (List.mem_cons_of_mem _ hj)
  ne j hj := h.ne j (List.mem_cons_of_mem _ hj)

lemma Adm.le {i : ℕ} {l : List ℕ} (h : Adm z ξ N (i :: l)) {j : ℕ} (hj : j ∈ i :: l) :
    z j ≤ z i := by
  rcases List.mem_cons.mp hj with rfl | hj
  · exact le_rfl
  · exact ((List.pairwise_cons.mp h.anti).1 j hj).le

lemma Adm.notMem {i : ℕ} {l : List ℕ} (h : Adm z ξ N (i :: l)) : i ∉ l := fun hi =>
  lt_irrefl _ ((List.pairwise_cons.mp h.anti).1 i hi)

/-- Above the head of the list only the letters without elements are present. -/
lemma aR_above {i : ℕ} {l : List ℕ} (h : Adm z ξ N (i :: l)) {J : List ℕ}
    (hJ : J.Sublist (i :: l)) {x : ℝ} (hx : x ∈ Set.Ioo (z i) 1) :
    aR z J x = if J = [] then 1 else 0 := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨(h.pos i List.mem_cons_self).trans hx.1, hx.2⟩
  cases J with
  | nil => simp only [aR, if_true]; exact if_pos hx'
  | cons j J =>
    have hj : z j ≤ z i := h.le (hJ.subset List.mem_cons_self)
    have h1 : ¬ posz z x < z j := by
      rw [posz_of_mem z hx']; exact not_lt.mpr (hj.trans hx.1.le)
    have h2 : ¬ (J = [] ∧ x = lam j) := fun h' => lam_notMem j (h'.2 ▸ hx')
    simp [aR, h1, h2]

/-- The mass at the atom of the head of the list. -/
lemma aR_head {i : ℕ} {l : List ℕ} (h : Adm z ξ N (i :: l)) {J : List ℕ}
    (hJ : J.Sublist (i :: l)) : aR z J (lam i) = if J = [i] then -1 else 0 := by
  cases J with
  | nil =>
    rw [if_neg (show ¬ ([] : List ℕ) = [i] by simp)]
    exact aR_lam z [] (by simp)
  | cons j J =>
    have hj : z j ≤ z i := h.le (hJ.subset List.mem_cons_self)
    have h1 : ¬ posz z (lam i) < z j := by rw [posz_lam]; exact not_lt.mpr hj
    simp only [aR, if_neg h1, mul_zero, zero_sub, List.cons.injEq]
    by_cases h2 : J = [] <;> by_cases h3 : j = i
    · simp [h2, h3]
    · simp [h2, h3, fun he => h3 (lam_injective he).symm, lam_injective.eq_iff, Ne.symm h3]
    · simp [h2, h3]
    · simp [h2, h3]

/-- The symmetric integral. -/
noncomputable def RR (k : ℕ) (z : ℕ → ℝ) (ξ : ℕ → ℤ) (N : ℕ) (t : ℝ) (l : List ℕ) (F : DFun) : ℂ :=
  ∑ n ∈ range (k + 1), ((n.factorial : ℂ))⁻¹ * sumA n l fun J =>
    SS (nu N) (posz z) t F (fun u => aR z (J u)) (fun u => chiR ξ (J u))

lemma RR_lin {ι : Type*} (s : Finset ι) (b : ι → ℂ) (k : ℕ) (t : ℝ) (l : List ℕ) {F : DFun}
    (G : ι → DFun) (h : ∀ j χ, F j χ = ∑ i ∈ s, b i * G i j χ) :
    RR k z ξ N t l F = ∑ i ∈ s, b i * RR k z ξ N t l (G i) := by
  unfold RR
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have h1 : ∀ J : Fin n → List ℕ, SS (nu N) (posz z) t F (fun u => aR z (J u))
      (fun u => chiR ξ (J u)) = ∑ i ∈ s, b i * SS (nu N) (posz z) t (G i) (fun u => aR z (J u))
        (fun u => chiR ξ (J u)) := fun J =>
    SS_functional (nu N) s (measurable_posz z) t G (fun u => BP_aR z _) _ (fun _ => _) b
      fun σ => h n _
  simp only [h1]
  rw [sumA_lin, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma SS_eq_zero {n : ℕ} (t : ℝ) {F : DFun} (h : ∀ χ, F n χ = 0) (a : Fin n → ℝ → ℂ)
    (χ : Fin n → ℝ → ℂ) : SS (nu N) (posz z) t F a χ = 0 := by
  unfold SS ssI
  simp [h]

lemma sumA_zero {n : ℕ} (l : List ℕ) : sumA n l (fun _ => 0) = 0 := by
  simpa using sumA_mul 0 l fun _ : Fin n → List ℕ => 0

lemma sumA_integral {n : ℕ} {s : Set ℝ} : ∀ (l : List ℕ) {g : (Fin n → List ℕ) → ℝ → ℂ},
    (∀ J, IntegrableOn (g J) s) → IntegrableOn (fun x => sumA n l fun J => g J x) s ∧
      sumA n l (fun J => ∫ x in s, g J x) = ∫ x in s, sumA n l fun J => g J x
  | [], _, h => ⟨h _, rfl⟩
  | i :: l, g, h => by
    have IH := fun v : Fin n => sumA_integral l
      (g := fun J => g (Function.update J v (i :: J v))) fun J => h _
    refine ⟨integrable_finsetSum _ fun v _ => (IH v).1, ?_⟩
    simp only [sumA]
    rw [integral_finsetSum _ fun v _ => (IH v).1]
    exact sum_congr rfl fun v _ => (IH v).2

lemma RR_integrable (k : ℕ) (y t : ℝ) (l : List ℕ) (F : DFun) :
    IntegrableOn (fun x => RR k z ξ N x l F) (Set.Ioo y t) :=
  integrable_finsetSum _ fun _ _ => ((sumA_integral l fun _ =>
    integrableOn_SS (nu N) (measurable_posz z) F (fun _ => BP_aR z _) _ y t).1).const_mul _

/-- The motions of all letters. -/
noncomputable def dMot (ξ : ℤ) (y : ℝ) (F : DFun) : DFun := fun j χ =>
  (y : ℂ)⁻¹ * ∑ u : Fin j, F j (Function.update χ u (opA ξ (χ u)))

/-- Joining the element `i` to the letters, below its position. -/
lemma sum_join {n : ℕ} (F : DFun) (i : ℕ) (J : Fin n → List ℕ) :
    ∑ v : Fin n, SS (nu N) (posz z) (z i) F (fun u => aR z (Function.update J v (i :: J v) u))
        (fun u => chiR ξ (Function.update J v (i :: J v) u)) =
      SS (nu N) (posz z) (z i) (dMot (ξ i) (z i) F) (fun u => aR z (J u))
        (fun u => chiR ξ (J u)) := by
  have h1 : ∀ v : Fin n, SS (nu N) (posz z) (z i) F
      (fun u => aR z (Function.update J v (i :: J v) u))
      (fun u => chiR ξ (Function.update J v (i :: J v) u)) =
      (z i : ℂ)⁻¹ * SS (nu N) (posz z) (z i) F (fun u => aR z (J u))
        (Function.update (fun u => chiR ξ (J u)) v (opA (ξ i) (chiR ξ (J v)))) := by
    intro v
    rw [← SS_smul_slot (nu N) (z i) F (fun u => aR z (J u)) _ v]
    have h2 : (fun u => chiR ξ (Function.update J v (i :: J v) u)) =
        Function.update (fun u => chiR ξ (J u)) v (opA (ξ i) (chiR ξ (J v))) := by
      funext u
      rcases eq_or_ne u v with rfl | huv
      · simp [chiR]
      · simp [huv]
    rw [h2]
    refine SS_congr (nu N) (z i) _ fun u x hx => ?_
    rcases eq_or_ne u v with rfl | huv
    · have hne : ¬ (J u = [] ∧ x = lam i) := fun h => by
        rw [h.2, posz_lam] at hx; exact lt_irrefl _ hx
      simp only [Function.update_self, aR, if_pos hx, if_neg hne, sub_zero]
    · simp [huv]
  simp only [h1]
  refine (SS_functional (nu N) univ (measurable_posz z) (z i) (fun _ => F)
    (fun u => BP_aR z (J u)) (fun u => chiR ξ (J u))
    (fun v => Function.update (fun u => chiR ξ (J u)) v (opA (ξ i) (chiR ξ (J v))))
    (fun _ => (z i : ℂ)⁻¹) fun σ => ?_).symm
  unfold dMot
  rw [mul_sum]
  refine Fintype.sum_equiv σ _ _ fun u => ?_
  congr 2
  rw [Function.update_comp_equiv]
  simp

lemma dcons_neg {k : ℕ} {F : DFun} (hF : Good k F) (φ : ℝ → ℂ) (j : ℕ) (χ : Fin j → ℝ → ℂ) :
    dcons (fun x => -φ x) F j χ = -dcons φ F j χ := by
  have := hF.odd (j + 1) (Fin.cons φ χ) 0
  rwa [Fin.cons_zero, Fin.update_cons_zero] at this

lemma chiR_single {i : ℕ} (hi : ξ i ≠ 0) : chiR ξ [i] = fun x => -ch (ξ i) x := by
  funext x
  simp only [chiR, opA, one_mul]
  exact congrArg _ (hasDerivAt_kap hi x).deriv

/-- The strip between the head of the list and the cut `t`. -/
lemma strip_letters {k n i : ℕ} {l : List ℕ} {F : DFun} (hF : Good k F)
    (h : Adm z ξ N (i :: l)) {t : ℝ} (hit : z i < t) (ht : t ≤ 1) (J : Fin (n + 1) → List ℕ)
    (hJ : ∀ u, (J u).Sublist (i :: l)) :
    SS (nu N) (posz z) t F (fun u => aR z (J u)) (fun u => chiR ξ (J u)) =
      SS (nu N) (posz z) (z i) F (fun u => aR z (J u)) (fun u => chiR ξ (J u)) +
      ((∑ u : Fin (n + 1), if J u = [i] then SS (nu N) (posz z) (z i) (dcons (ch (ξ i)) F)
          (fun w => aR z (J (u.succAbove w))) (fun w => chiR ξ (J (u.succAbove w))) else 0) +
      ∑ u : Fin (n + 1), if J u = [] then ∫ x in Set.Ioo (z i) t, SS (nu N) (posz z) x (dI0 F)
          (fun w => aR z (J (u.succAbove w))) (fun w => chiR ξ (J (u.succAbove w))) else 0) := by
  rw [SS_strip z N (h.pos i List.mem_cons_self).le hit.le ht F (fun u => BP_aR z (J u)) _
    (fun u => if J u = [] then 1 else 0) fun u x hx => aR_above h (hJ u) hx, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u _ => congrArg₂ (· + ·) ?_ ?_
  · rw [sum_eq_single_of_mem i (mem_range.mpr (h.lt i List.mem_cons_self)),
      if_pos ⟨le_rfl, hit⟩, aR_head h (hJ u)]
    · split_ifs with hu
      · rw [hu, chiR_single (h.ne i List.mem_cons_self)]
        have := SS_functional (nu N) {()} (measurable_posz z) (z i)
          (F := dcons (fun x => -ch (ξ i) x) F) (fun _ => dcons (ch (ξ i)) F)
          (fun w => BP_aR z (J (u.succAbove w))) (fun w => chiR ξ (J (u.succAbove w)))
          (fun _ => fun w => chiR ξ (J (u.succAbove w))) (fun _ => -1)
          fun σ => by simp [dcons_neg hF]
        rw [this]; simp
      · rw [zero_mul]
    · intro j _ hji
      split_ifs with hz
      · rw [aR_lam z (J u), zero_mul]
        intro hj
        rcases List.mem_cons.mp ((hJ u).subset hj) with rfl | hjl
        · exact hji rfl
        · exact absurd ((List.pairwise_cons.mp h.anti).1 j hjl) (not_lt.mpr hz.1)
      · rfl
  · split_ifs with hu
    · rw [one_mul, hu]; rfl
    · rw [zero_mul]

/-- The letters whose only element is the new head. -/
lemma sumA_head {n i : ℕ} {l : List ℕ} (hi : i ∉ l) (Ψ : (Fin n → List ℕ) → ℂ) :
    sumA (n + 1) (i :: l) (fun J => ∑ u : Fin (n + 1),
      if J u = [i] then Ψ (fun w => J (u.succAbove w)) else 0) = (n + 1) * sumA n l Ψ := by
  rw [← sumA_drop]
  simp only [sumA]
  rw [← sumA_sum]
  refine sumA_congr l fun J hJ => sum_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_succAbove _ v, sum_eq_zero, add_zero]
  · simp only [Function.update_self, List.cons.injEq, true_and]
    split_ifs
    · congr 1
      funext w
      exact Function.update_of_ne (Fin.succAbove_ne v w) _ _
    · rfl
  · intro w _
    rw [Function.update_of_ne (Fin.succAbove_ne v w)]
    refine if_neg fun h => hi ((hJ _).subset (h ▸ List.mem_cons_self))

lemma inv_factorial_succ (n : ℕ) : (((n + 1).factorial : ℕ) : ℂ)⁻¹ * (n + 1) =
    ((n.factorial : ℕ) : ℂ)⁻¹ := by
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-- A functional that vanishes on `k` letters does not contribute to the last summand. -/
lemma RR_range {k : ℕ} (t : ℝ) (l : List ℕ) {F : DFun} (h : ∀ χ, F k χ = 0) :
    RR k z ξ N t l F = ∑ n ∈ range k, ((n.factorial : ℂ))⁻¹ * sumA n l fun J =>
      SS (nu N) (posz z) t F (fun u => aR z (J u)) (fun u => chiR ξ (J u)) := by
  unfold RR
  rw [sum_range_succ]
  simp only [SS_eq_zero t h, sumA_zero, mul_zero, add_zero]

/-- The integral equation for the dependence on the cut. -/
theorem RR_step {k i : ℕ} {l : List ℕ} {F : DFun} (hF : Good k F) (h : Adm z ξ N (i :: l))
    {t : ℝ} (hit : z i < t) (ht : t ≤ 1) :
    RR k z ξ N t (i :: l) F = RR k z ξ N (z i) l (dU (ξ i) (z i) F) +
      ∫ x in Set.Ioo (z i) t, RR k z ξ N x (i :: l) (dI0 F) := by
  have hU : RR k z ξ N (z i) l (dU (ξ i) (z i) F) =
      RR k z ξ N (z i) l (dcons (ch (ξ i)) F) + RR k z ξ N (z i) l (dMot (ξ i) (z i) F) := by
    rw [RR_lin (univ : Finset (Fin 2)) (fun _ => 1) k (z i) l
      ![dcons (ch (ξ i)) F, dMot (ξ i) (z i) F] fun j χ => by
        simp [Fin.sum_univ_two, dU, dcons, dMot]]
    simp [Fin.sum_univ_two]
  have hM : RR k z ξ N (z i) l (dMot (ξ i) (z i) F) = RR k z ξ N (z i) (i :: l) F := by
    unfold RR
    refine sum_congr rfl fun n _ => ?_
    simp only [sumA]
    rw [← sumA_sum]
    simp only [sum_join]
  have h0 : ∀ χ, dcons (ch (ξ i)) F k χ = 0 := fun χ => hF.supp _ _ (Nat.lt_succ_self k)
  have h1 : ∀ χ, dI0 F k χ = 0 := fun χ => hF.supp _ _ (Nat.lt_succ_self k)
  have hS := fun (n : ℕ) (J : Fin n → List ℕ) => integrableOn_SS (nu N) (measurable_posz z) (dI0 F)
    (fun u => BP_aR z (J u)) (fun u => chiR ξ (J u)) (z i) t
  have hB : ∫ x in Set.Ioo (z i) t, RR k z ξ N x (i :: l) (dI0 F) =
      ∑ n ∈ range k, ((n.factorial : ℂ))⁻¹ * sumA n (i :: l) fun J => ∫ x in Set.Ioo (z i) t,
        SS (nu N) (posz z) x (dI0 F) (fun u => aR z (J u)) (fun u => chiR ξ (J u)) := by
    simp only [RR_range _ _ h1]
    rw [integral_finsetSum _ fun n _ => ((sumA_integral (i :: l) (hS n)).1).const_mul _]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, (sumA_integral (i :: l) (hS n)).2]
  rw [hU, hM, hB, RR_range _ _ h0]
  unfold RR
  rw [sum_range_succ', sum_range_succ' _ k]
  have hz : ∀ s : ℝ, sumA 0 (i :: l) (fun J => SS (nu N) (posz z) s F (fun u => aR z (J u))
      (fun u => chiR ξ (J u))) = 0 := fun s => by simp [sumA]
  simp only [hz, mul_zero, add_zero]
  rw [add_comm (∑ n ∈ range k, _) (∑ n ∈ range k, _), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [sumA_congr (i :: l) (strip_letters hF h hit ht), sumA_add, sumA_add,
    sumA_head h.notMem fun J => SS (nu N) (posz z) (z i) (dcons (ch (ξ i)) F)
      (fun w => aR z (J w)) (fun w => chiR ξ (J w)),
    sumA_drop (i :: l) fun J => ∫ x in Set.Ioo (z i) t, SS (nu N) (posz z) x (dI0 F)
      (fun w => aR z (J w)) (fun w => chiR ξ (J w)), mul_add, mul_add, ← mul_assoc, ← mul_assoc, inv_factorial_succ, add_assoc]

/-- The integral equation is solved by the operator `dExp`. -/
lemma solve_step {k : ℕ} {R : ℝ → DFun → ℂ} {C : DFun → ℂ} {y : ℝ}
    (hR : ∀ x F, (∀ j χ, F j χ = 0) → R x F = 0)
    (hstep : ∀ F, Good k F → ∀ t, y < t → t ≤ 1 →
      R t F = C F + ∫ x in Set.Ioo y t, R x (dI0 F)) :
    ∀ m ≤ k, ∀ F, Good m F → ∀ t, y < t → t ≤ 1 →
      R t F = ∑ h ∈ range (m + 1), ((t - y : ℝ) : ℂ) ^ h / (h.factorial : ℂ) * C (dI0^[h] F) := by
  intro m
  induction m with
  | zero =>
    intro _ F hF t hyt ht
    rw [hstep F (hF.mono (Nat.zero_le k)) t hyt ht]
    have : ∀ x, R x (dI0 F) = 0 := fun x => hR x _ fun j χ => hF.supp _ _ (Nat.succ_pos j)
    simp [this]
  | succ m IH =>
    intro hm F hF t hyt ht
    rw [hstep F (hF.mono hm) t hyt ht, sum_range_succ']
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul]
    rw [add_comm]
    congr 1
    have h1 : ∫ x in Set.Ioo y t, R x (dI0 F) = ∫ x in Set.Ioo y t, ∑ h ∈ range (m + 1),
        ((x - y : ℝ) : ℂ) ^ h / (h.factorial : ℂ) * C (dI0^[h] (dI0 F)) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx =>
        IH (by omega) _ hF.dI0 x hx.1 (hx.2.le.trans ht)
    rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hyt.le,
      intervalIntegral.integral_finsetSum fun h _ =>
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      Function.iterate_succ_apply]
    congr 1
    have h2 : ∫ x in y..t, ((x - y : ℝ) : ℂ) ^ h = ((t - y : ℝ) : ℂ) ^ (h + 1) / (h + 1) := by
      have h3 : (fun x : ℝ => ((x - y : ℝ) : ℂ) ^ h) = fun x => (((x - y) ^ h : ℝ) : ℂ) :=
        funext fun x => by push_cast; ring
      rw [h3, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ h) y, integral_pow]
      push_cast
      simp
    rw [h2, div_div, Nat.factorial_succ]
    push_cast
    ring

lemma RR_zero {k : ℕ} (t : ℝ) (l : List ℕ) {F : DFun} (h : ∀ j χ, F j χ = 0) :
    RR k z ξ N t l F = 0 := by
  unfold RR
  exact sum_eq_zero fun n _ => by simp only [SS_eq_zero t (h n), sumA_zero, mul_zero]

/-- The integral equation without elements. -/
lemma RR_step_nil {k : ℕ} {F : DFun} (hF : Good k F) {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) :
    RR k z ξ N t [] F = F 0 ![] + ∫ x in Set.Ioo 0 t, RR k z ξ N x [] (dI0 F) := by
  have h1 : ∀ χ, dI0 F k χ = 0 := fun χ => hF.supp _ _ (Nat.lt_succ_self k)
  simp only [RR_range _ _ h1, sumA]
  rw [integral_finsetSum _ fun n _ => ((integrableOn_SS (nu N) (measurable_posz z) (dI0 F)
    (fun _ : Fin n => BP_aR z []) (fun _ => chiR ξ []) 0 t).const_mul _)]
  unfold RR
  simp only [sumA]
  rw [sum_range_succ', add_comm]
  congr 1
  · rw [SS_zero]; simp
  refine sum_congr rfl fun n _ => ?_
  have hA : ∀ x ∈ Set.Ioo (0 : ℝ) 1, aR z [] x = 1 := fun x hx => if_pos hx
  rw [SS_strip z N le_rfl h0.le ht F (fun _ => BP_aR z []) _ (fun _ => 1) fun _ => hA]
  have h2 : SS (nu N) (posz z) 0 F (fun _ : Fin (n + 1) => aR z []) (fun _ => chiR ξ []) = 0 := by
    rw [SS_congr (nu N) 0 (a' := fun _ _ => 0) _ fun u x hx => ?_]
    · unfold SS ssI; simp
    · refine if_neg fun hx' => ?_
      rw [posz_of_mem z hx'] at hx
      exact lt_asymm hx hx'.1
  rw [h2, zero_add]
  simp only [aR_lam z [] (List.not_mem_nil), zero_mul, ite_self, sum_const_zero, zero_add, one_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_const_mul, ← inv_factorial_succ n]
  push_cast
  rw [mul_assoc]
  rfl

lemma Good.iter {k : ℕ} {F : DFun} (h : Good k F) : ∀ n : ℕ, Good k (LehmerLim.dI0^[n] F)
  | 0 => h
  | n + 1 => by rw [Function.iterate_succ_apply']; exact (h.iter n).dI0'

lemma Good.dExp {k : ℕ} {F : DFun} (h : Good k F) (K : ℕ) (s : ℝ) :
    Good k (LehmerLim.dExp K s F) where
  odd j χ u := by
    unfold LehmerLim.dExp
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun n _ => by rw [(h.iter n).odd, mul_neg]
  supp j χ hj := sum_eq_zero fun n _ => by rw [(h.iter n).supp j χ hj, mul_zero]

/-- The value of a word of operators as a symmetric integral. -/
theorem dRun_eq_RR (k : ℕ) : ∀ (l : List ℕ), Adm z ξ N l → ∀ (t : ℝ) (F : DFun),
    (∀ i ∈ l, z i < t) → 0 < t → t ≤ 1 → Good k F →
      dRun k t (l.map fun i => (ξ i, z i)) F 0 ![] = RR k z ξ N t l F
  | [], _, t, F, _, h0, ht, hF => by
    have := solve_step (k := k) (R := fun x G => RR k z ξ N x [] G) (C := fun G => G 0 ![]) (y := 0)
      (fun x G hG => RR_zero x [] hG) (fun G hG t h0 ht => RR_step_nil hG h0 ht) k le_rfl F hF t h0 ht
    refine Eq.trans ?_ this.symm
    rw [sub_zero]
    rfl
  | i :: l, h, t, F, hz, _, ht, hF => by
    have hi := hz i List.mem_cons_self
    have h1 := solve_step (k := k) (R := fun x G => RR k z ξ N x (i :: l) G)
      (C := fun G => RR k z ξ N (z i) l (dU (ξ i) (z i) G)) (y := z i)
      (fun x G hG => RR_zero x _ hG) (fun G hG t hit ht => RR_step hG h hit ht) k le_rfl F hF t hi ht
    have h2 := dRun_eq_RR k l h.tail (z i) (dU (ξ i) (z i) (dExp k (t - z i) F))
      (fun j hj => (List.pairwise_cons.mp h.anti).1 j hj) (h.pos i List.mem_cons_self)
      (h.lt_one i List.mem_cons_self).le ((hF.dExp k _).dU _ _)
    refine h2.trans (Eq.trans ?_ h1.symm)
    refine RR_lin (range (k + 1)) (fun n => ((t - z i : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) k (z i) l
      (fun n => dU (ξ i) (z i) (dI0^[n] F)) fun j χ => ?_
    have e1 : dU (ξ i) (z i) (dExp k (t - z i) F) j χ =
        (∑ n ∈ range (k + 1), ((t - z i : ℝ) : ℂ) ^ n / (n.factorial : ℂ) *
          (dI0^[n] F) (j + 1) (Fin.cons (ch (ξ i)) χ)) +
        (z i : ℂ)⁻¹ * ∑ u : Fin j, ∑ n ∈ range (k + 1), ((t - z i : ℝ) : ℂ) ^ n /
          (n.factorial : ℂ) * (dI0^[n] F) j (Function.update χ u (opA (ξ i) (χ u))) := rfl
    rw [e1, sum_comm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum]
    unfold dU
    ring

lemma good_dfunOf (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : Good k (dfunOf k c) where
  odd j χ u := by
    unfold dfunOf
    split_ifs with h
    · subst h
      unfold Tc
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only
      rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ (fun i => χ i (w i))
        (mem_univ u), Function.update_self]
      have : ∏ v ∈ univ.erase u, Function.update χ u (fun x => -χ u x) v (w v) =
          ∏ v ∈ univ.erase u, χ v (w v) :=
        prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
      rw [this]
      ring
    · exact neg_zero.symm
  supp j χ hj := dif_neg (by omega)

/-- The limit functional as a symmetric integral over `k` letters. -/
theorem limM_eq_sumA (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) {l : List ℕ} (h : Adm z ξ N l) :
    limM k c (l.map fun i => (ξ i, z i)) = ((k.factorial : ℂ))⁻¹ * sumA k l fun J =>
      SS (nu N) (posz z) 1 (dfunOf k c) (fun u => aR z (J u)) (fun u => chiR ξ (J u)) := by
  rw [limM_eq_dRun k c _ (by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact h.ne i hi),
    dRun_eq_RR k l h 1 _ h.lt_one one_pos le_rfl (good_dfunOf k c)]
  unfold RR
  rw [sum_range_succ, sum_eq_zero, zero_add]
  intro n hn
  have h0 : ∀ χ, dfunOf k c n χ = 0 := fun χ => dif_neg (mem_range.mp hn).ne
  simp only [SS_eq_zero 1 h0, sumA_zero, mul_zero]

end LehmerLim
