import Proofs.ToricPath_Basic
import Mathlib.Tactic.Ring
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Rat.Cast.Defs

/-! Block sums versus orbit averages. No information on the orbit length is needed:
the Birkhoff sum of length `N * L` (`L` the orbit length) is computed in two ways. -/

namespace ToricPromotionPath

variable {α : Type*} {T : α → α} {f : α → ℚ}

theorem birkhoffSum_blocks {N : ℕ} {μ : ℚ} (h : ∀ a, birkhoffSum T f N a = N * μ) (L : ℕ) (a : α) :
    birkhoffSum T f (N * L) a = L * (N * μ) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih, h]; push_cast; ring

theorem birkhoffSum_periodic {L : ℕ} {a : α} (h : T^[L] a = a) (N : ℕ) :
    birkhoffSum T f (L * N) a = N * birkhoffSum T f L a := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : T^[L * N] a = a := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed h N
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih, hN]; push_cast; ring

/-- If every block of `N` consecutive values has sum `N * μ`, then `f` is homomesic with average `μ`. -/
theorem isHomomesic_of_block [Finite α] (hT : Function.Injective T) {N : ℕ} (hN : 0 < N) {μ : ℚ}
    (h : ∀ a, birkhoffSum T f N a = N * μ) : IsHomomesic T f μ := by
  intro a
  refine ⟨Function.minimalPeriod_pos_of_mem_periodicPts (Function.Injective.mem_periodicPts hT a), ?_⟩
  have h1 := birkhoffSum_periodic (f := f) (Function.isPeriodicPt_minimalPeriod T a) N
  rw [Nat.mul_comm, birkhoffSum_blocks h] at h1
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  apply mul_left_cancel₀ hN'
  rw [← h1]; ring

/-- Converse, when `f` is invariant under `T^[N]`. -/
theorem block_of_isHomomesic {N : ℕ} {μ : ℚ} (hf : ∀ a, f (T^[N] a) = f a)
    (h : IsHomomesic T f μ) (a : α) : birkhoffSum T f N a = N * μ := by
  obtain ⟨hL, hs⟩ := h a
  set L := Function.minimalPeriod T a
  have hshift : ∀ b, birkhoffSum T f N (T^[N] b) = birkhoffSum T f N b := fun b =>
    Finset.sum_congr rfl fun i _ => by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hf]
  have hb : ∀ j, birkhoffSum T f N (T^[N * j] a) = birkhoffSum T f N a := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, hshift, ih]
  have h2 : ∀ M : ℕ, birkhoffSum T f (N * M) a = M * birkhoffSum T f N a := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih, hb]; push_cast; ring
  have h1 := birkhoffSum_periodic (f := f) (Function.isPeriodicPt_minimalPeriod T a) N
  rw [Nat.mul_comm, h2, hs] at h1
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  apply mul_left_cancel₀ hL'
  rw [h1]; ring

variable {n : ℕ} [NeZero n]

theorem toggle_involutive (i : Fin n) : Function.Involutive (toggle i) := by
  intro σ
  unfold toggle
  by_cases h : Adj (σ.symm i) (σ.symm (i + 1))
  · rw [if_pos h, if_pos h]
  · have h1 : (Equiv.swap i (i + 1) * σ).symm i = σ.symm (i + 1) := by
      rw [symm_swap_mul, Equiv.swap_apply_left]
    have h2 : (Equiv.swap i (i + 1) * σ).symm (i + 1) = σ.symm i := by
      rw [symm_swap_mul, Equiv.swap_apply_right]
    rw [if_neg h, h1, h2, if_neg (fun h' => h (adj_symm.mp h')), ← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem toric_injective : Function.Injective (toric : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) := by
  have : ∀ (l : List (Fin n)), Function.Injective fun σ => l.foldl (fun s i => toggle i s) σ := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons i l ih => exact ih.comp (toggle_involutive i).injective
  exact this _

end ToricPromotionPath
