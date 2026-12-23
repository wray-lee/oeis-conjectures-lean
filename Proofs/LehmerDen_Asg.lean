import Proofs.LehmerDen_Word

/-!
# Assignments of elements to letters

`sumA n l Φ` is the sum of `Φ` over all ways to distribute the elements of the list `l` over `n`
letters; the argument of `Φ` is the list of elements of every letter, in the order of `l`.
-/

open Finset

namespace LehmerLim

/-- The sum over all assignments of the elements of a list to `n` letters. -/
def sumA (n : ℕ) : List ℕ → ((Fin n → List ℕ) → ℂ) → ℂ
  | [], Φ => Φ fun _ => []
  | i :: l, Φ => ∑ v : Fin n, sumA n l fun J => Φ (Function.update J v (i :: J v))

lemma sumA_congr {n : ℕ} : ∀ (l : List ℕ) {Φ Φ' : (Fin n → List ℕ) → ℂ},
    (∀ J, (∀ u, (J u).Sublist l) → Φ J = Φ' J) → sumA n l Φ = sumA n l Φ'
  | [], _, _, h => h _ fun _ => List.Sublist.refl _
  | i :: l, Φ, Φ', h => by
    refine sum_congr rfl fun v _ => sumA_congr l fun J hJ => h _ fun u => ?_
    rcases eq_or_ne u v with rfl | huv
    · simpa using (hJ u).cons_cons i
    · simpa [huv] using (hJ u).cons i

lemma sumA_lin {ι : Type*} (s : Finset ι) (b : ι → ℂ) {n : ℕ} : ∀ (l : List ℕ)
    (Φ : ι → (Fin n → List ℕ) → ℂ),
    sumA n l (fun J => ∑ j ∈ s, b j * Φ j J) = ∑ j ∈ s, b j * sumA n l (Φ j)
  | [], _ => rfl
  | i :: l, Φ => by
    simp only [sumA, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sumA_lin s b l _

lemma sumA_sum {ι : Type*} (s : Finset ι) {n : ℕ} (l : List ℕ)
    (Φ : ι → (Fin n → List ℕ) → ℂ) :
    sumA n l (fun J => ∑ j ∈ s, Φ j J) = ∑ j ∈ s, sumA n l (Φ j) := by
  simpa using sumA_lin s (fun _ => 1) l Φ

lemma sumA_mul (b : ℂ) {n : ℕ} (l : List ℕ) (Φ : (Fin n → List ℕ) → ℂ) :
    sumA n l (fun J => b * Φ J) = b * sumA n l Φ := by
  simpa using sumA_lin {()} (fun _ : Unit => b) l fun _ => Φ

lemma sumA_add {n : ℕ} (l : List ℕ) (Φ Φ' : (Fin n → List ℕ) → ℂ) :
    sumA n l (fun J => Φ J + Φ' J) = sumA n l Φ + sumA n l Φ' := by
  have := sumA_sum (univ : Finset (Fin 2)) l ![Φ, Φ']
  simpa [Fin.sum_univ_two] using this

/-- Removing a letter without elements. -/
theorem sumA_drop {n : ℕ} : ∀ (l : List ℕ) (Ψ : (Fin n → List ℕ) → ℂ),
    sumA (n + 1) l (fun J => ∑ u : Fin (n + 1),
      if J u = [] then Ψ (fun i => J (u.succAbove i)) else 0) = (n + 1) * sumA n l Ψ
  | [], Ψ => by simp [sumA]
  | i :: l, Ψ => by
    have IH := sumA_drop l fun J => ∑ w : Fin n, Ψ (Function.update J w (i :: J w))
    simp only [sumA]
    rw [← sumA_sum, ← sumA_sum, ← IH]
    refine sumA_congr l fun J _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [Fin.sum_univ_succAbove _ u, Function.update_self, if_neg (List.cons_ne_nil _ _), zero_add]
    have h : ∀ w : Fin n, Function.update J (u.succAbove w) (i :: J (u.succAbove w)) u = J u :=
      fun w => Function.update_of_ne (Fin.succAbove_ne u w).symm _ _
    have h2 : ∀ w : Fin n, (fun a => Function.update J (u.succAbove w) (i :: J (u.succAbove w))
        (u.succAbove a)) = Function.update (fun a => J (u.succAbove a)) w (i :: J (u.succAbove w)) :=
      fun w => Function.update_comp_eq_of_injective J Fin.succAbove_right_injective w _
    simp only [h, h2]
    split_ifs
    · rfl
    · exact sum_const_zero

/-- The sum over the functions from the index set of the list. -/
theorem sumA_eq_sum_fun {n : ℕ} : ∀ (l : List ℕ) (_ : l.Nodup) (Φ : (Fin n → List ℕ) → ℂ),
    sumA n l Φ = ∑ f : Fin l.length → Fin n,
      Φ (fun u => ((List.finRange l.length).filter fun i => f i = u).map l.get)
  | [], _, Φ => by simp [sumA]
  | i :: l, h, Φ => by
    have IH := fun Ψ : (Fin n → List ℕ) → ℂ => sumA_eq_sum_fun l (List.nodup_cons.mp h).2 Ψ
    simp only [sumA, IH]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (l.length + 1) => Fin n) _ _ fun q => ?_
    congr 1
    funext u
    obtain ⟨v, f⟩ := q
    simp only [List.length_cons, List.finRange_succ, List.filter_cons]
    rcases eq_or_ne u v with rfl | huv
    · simp [Fin.consEquiv, List.filter_map, Function.comp_def]
    · simp [Fin.consEquiv, List.filter_map, Function.comp_def, huv, huv.symm]

/-- Functionals that are odd in every slot and vanish on more than `k` letters. -/
structure Good (k : ℕ) (F : DFun) : Prop where
  odd : ∀ (j : ℕ) (χ : Fin j → ℝ → ℂ) (u : Fin j),
    F j (Function.update χ u fun x => -χ u x) = -F j χ
  supp : ∀ (j : ℕ) (χ : Fin j → ℝ → ℂ), k < j → F j χ = 0

lemma Good.dI0 {k : ℕ} {F : DFun} (h : Good (k + 1) F) : Good k (LehmerLim.dI0 F) where
  odd j χ u := by
    have := h.odd (j + 1) (Fin.cons (fun _ => 1) χ) u.succ
    rw [Fin.cons_succ, ← Fin.cons_update] at this
    exact this
  supp j χ hj := h.supp _ _ (by omega)

lemma Good.mono {k k' : ℕ} (hk : k ≤ k') {F : DFun} (h : Good k F) : Good k' F :=
  ⟨h.odd, fun j χ hj => h.supp j χ (by omega)⟩

lemma Good.dI0' {k : ℕ} {F : DFun} (h : Good k F) : Good k (LehmerLim.dI0 F) :=
  (h.mono (Nat.le_succ k)).dI0

lemma opA_neg (ξ : ℤ) (χ : ℝ → ℂ) : opA ξ (fun x => -χ x) = fun x => -opA ξ χ x := by
  funext x
  have h : (fun t => -χ t * kap ξ t) = fun t => -(χ t * kap ξ t) := funext fun t => by ring
  unfold opA
  rw [h, deriv.fun_neg]

lemma Good.dcons {k : ℕ} {F : DFun} (h : Good k F) (φ : ℝ → ℂ) : Good k (LehmerLim.dcons φ F) where
  odd j χ u := by
    have := h.odd (j + 1) (Fin.cons φ χ) u.succ
    rw [Fin.cons_succ, ← Fin.cons_update] at this
    exact this
  supp j χ hj := h.supp _ _ (by omega)

lemma Good.dU {k : ℕ} {F : DFun} (h : Good k F) (ξ : ℤ) (y : ℝ) :
    Good k (LehmerLim.dU ξ y F) where
  odd j χ u := by
    have h1 := (h.dcons (ch ξ)).odd j χ u
    unfold LehmerLim.dcons at h1
    unfold LehmerLim.dU
    rw [h1, neg_add, ← mul_neg, ← sum_neg_distrib]
    congr 2
    refine sum_congr rfl fun v _ => ?_
    rcases eq_or_ne v u with rfl | hvu
    · rw [Function.update_self, opA_neg, Function.update_idem]
      have := h.odd j (Function.update χ v (opA ξ (χ v))) v
      rwa [Function.update_self, Function.update_idem] at this
    · rw [Function.update_of_ne hvu, Function.update_comm hvu.symm]
      have := h.odd j (Function.update χ v (opA ξ (χ v))) u
      rwa [Function.update_of_ne hvu.symm] at this
  supp j χ hj := by
    unfold LehmerLim.dU
    rw [h.supp _ _ (by omega), sum_eq_zero fun v _ => h.supp _ _ hj, mul_zero, add_zero]

end LehmerLim
