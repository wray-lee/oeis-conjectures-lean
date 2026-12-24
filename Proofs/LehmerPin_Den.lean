import Proofs.LehmerPin_Run
import Proofs.LehmerDen_Pair

/-!
# The functional with two fixed letters in density form

`dRunB k b` is the word of operators on functionals of densities that stops at the position `b`. The
limit functional of `pin_first` is its value at the densities `ch f` and `ch g` of the two last
letters.
-/

open Finset

namespace LehmerLim

open private DEq smooth_ch DEq.dExp DEq.dU dfunF_expI0 decF_famOf decF_expI0 decF_opI decF_opD
  decF_add decF_smul dfunF_add dfunF_smul from Proofs.LehmerDen_Pair

/-- The word of operators for the list of pairs (frequency, position), from `y₀` down to `b`. -/
noncomputable def dRunB (k : ℕ) (b : ℝ) : ℝ → List (ℤ × ℝ) → DFun → DFun
  | y₀, [], F => dExp k (y₀ - b) F
  | y₀, (ξ, y) :: l, F => dRunB k b y l (dU ξ y (dExp k (y₀ - y) F))

/-- The functional of `runP` on smooth densities. -/
lemma dfunF_runP (k : ℕ) (b : ℝ) : ∀ (l : List (ℤ × ℝ)) (y₀ : ℝ), (∀ q ∈ l, q.1 ≠ 0) →
    ∀ (Φ : Fam) (F : DFun), DecF Φ → DEq (dfunF Φ) F →
      DecF (runP k b y₀ l Φ) ∧ DEq (dfunF (runP k b y₀ l Φ)) (dRunB k b y₀ l F)
  | [], y₀, _, Φ, F, hΦ, h => ⟨decF_expI0 k _ hΦ, fun j χ hχ =>
    (dfunF_expI0 hΦ k _ j χ hχ).trans (DEq.dExp h k _ j χ hχ)⟩
  | (ξ, y) :: l, y₀, hl, Φ, F, hΦ, h => by
    have hξ : ξ ≠ 0 := hl (ξ, y) List.mem_cons_self
    have hΦ₀ := decF_expI0 k (y₀ - y) hΦ
    refine dfunF_runP k b l y (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _
      (decF_add (decF_opI ξ hΦ₀) (decF_smul (y : ℂ)⁻¹ (decF_opD ξ hΦ₀))) fun j χ hχ => ?_
    have hc := fun i => (hχ i).continuous
    have hE : DEq (dfunF (expI0 k (y₀ - y) Φ)) (dExp k (y₀ - y) F) := fun j χ hχ =>
      (dfunF_expI0 hΦ k _ j χ hχ).trans (DEq.dExp h k _ j χ hχ)
    refine Eq.trans ?_ (DEq.dU hE ξ y j χ hχ)
    rw [opU, dfunF_add (decF_opI ξ hΦ₀) (decF_smul (y : ℂ)⁻¹ (decF_opD ξ hΦ₀)) hc, dfunF_smul,
      dfunF_opI ξ hΦ₀ χ hc, dfunF_opD hξ hΦ₀ χ hχ]
    rfl

/-- The limit functional with two fixed letters: the letter `0` is the left one. -/
theorem valE_runP (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (b : ℝ) (l : List (ℤ × ℝ))
    (hl : ∀ q ∈ l, q.1 ≠ 0) (f g : ℤ) :
    valE (opI g (opI f (runP k b 1 l (famOf k c)))) =
      dRunB k b 1 l (dfunOf k c) 2 ![ch f, ch g] := by
  obtain ⟨h1, h2⟩ := dfunF_runP k b l 1 hl (famOf k c) (dfunOf k c) (decF_famOf k c)
    fun j χ hχ => by
      by_cases hjk : j = k
      · subst hjk
        simp only [dfunOf, dite_eq_left rfl]
        exact dfunF_famOf c χ fun i => (hχ i).continuous
      · simp only [dfunOf, dite_eq_right hjk]
        exact dfunF_famOf_ne hjk c χ
  rw [valE_eq, dfunF_opI g (decF_opI f h1) _ fun i => i.elim0,
    dfunF_opI f h1 _ fun i => by
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact (smooth_ch g).continuous]
  refine h2 2 _ fun i => ?_
  refine Fin.cases (smooth_ch f) (fun i => ?_) i
  exact Fin.cases (smooth_ch g) (fun i => i.elim0) i

end LehmerLim
