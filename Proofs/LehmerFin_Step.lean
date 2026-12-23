import Proofs.LehmerFin_Conv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Exact one-step identities for the finite recursion

The basis functions `EB` are normalized by the ascending factorials of the gap widths.
Evaluation `ev` turns coefficient arrays into functions of the state. The lemmas below
establish the averaging identity over the update of a gap, the splitting identity over the
two parts of a gap, the evaluation of the character coefficients, the product formula, and
the difference formula, and then assemble them into the exact one-step identities.
-/

open Finset

namespace LehmerLim

/-- The function of the state given by a family. -/
noncomputable def evF (Φ : Fam) : FFam := fun j s g => ev (Φ j s) g

/-- The basis function with a prescribed total normalizer. -/
noncomputable def EBm {j : ℕ} (M : ℕ) (b g : Fin (j + 1) → ℕ) : ℂ :=
  ((∏ i, (g i + 1).ascFactorial (b i) : ℕ) : ℂ) / ((M.ascFactorial (∑ i, b i) : ℕ) : ℂ)

/-- A bound with geometric rate `r` for a coefficient array. -/
def DecR {j : ℕ} (r : ℝ) (a : Arr j) : Prop :=
  ∃ K : ℝ, ∀ b, ‖a b‖ ≤ K * r ^ (∑ i, b i)

/-- The denominator of `EBm` is positive when the normalizer is. -/
theorem ascFactorial_pos_of_pos {n k : ℕ} (h : 0 < n) : 0 < n.ascFactorial k := by
  induction k with
  | zero => exact Nat.ascFactorial_zero n ▸ one_pos
  | succ k ih =>
    rw [Nat.ascFactorial_succ]
    exact Nat.mul_pos (by omega) ih

/-- The product of ascending factorials of two parts is bounded by the factorial of the sum. -/
theorem prod_ascFactorial_le (x y b d : ℕ) :
    x.ascFactorial b * y.ascFactorial d ≤ (x + y).ascFactorial (b + d) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.ascFactorial_zero, Nat.mul_one]
    exact Nat.ascFactorial_le _ (by omega)
  | succ d ih =>
    have h2 : (x + y).ascFactorial (b + (d + 1)) = (x + y + (b + d)) * (x + y).ascFactorial (b + d) := by
      rw [show b + (d + 1) = (b + d) + 1 from by omega, Nat.ascFactorial_succ]
    rw [Nat.ascFactorial_succ, h2]
    calc x.ascFactorial b * ((y + d) * y.ascFactorial d)
        = (x.ascFactorial b * y.ascFactorial d) * (y + d) := by ring
    _ ≤ (x + y).ascFactorial (b + d) * (x + y + (b + d)) :=
        Nat.mul_le_mul ih (by omega)
    _ = (x + y + (b + d)) * (x + y).ascFactorial (b + d) := by ring

/-- The product of ascending factorials over all gaps is bounded by the total factorial. -/
theorem prod_ascFactorial_le_sum {j : ℕ} (g b : Fin (j + 1) → ℕ) :
    ∏ i, (g i + 1).ascFactorial (b i) ≤ (∑ i, (g i + 1)).ascFactorial (∑ i, b i) := by
  induction j with
  | zero =>
    simp [Fin.prod_univ_one]
  | succ j ih =>
    rw [Fin.prod_univ_succ]
    have h := ih (g ∘ Fin.succ) (b ∘ Fin.succ)
    simp only [Function.comp_apply] at h
    have e1 : (∑ i, (g i + 1)) = (g 0 + 1) + ∑ i : Fin (j + 1), (g i.succ + 1) :=
      Fin.sum_univ_succ _
    have e2 : (∑ i, b i) = (b 0) + ∑ i : Fin (j + 1), b i.succ := Fin.sum_univ_succ _
    rw [e1, e2]
    calc (g 0 + 1).ascFactorial (b 0) *
          ∏ i : Fin (j + 1), (g i.succ + 1).ascFactorial (b i.succ)
        ≤ (g 0 + 1).ascFactorial (b 0) *
          ((∑ i : Fin (j + 1), (g i.succ + 1)).ascFactorial
            (∑ i : Fin (j + 1), b i.succ)) := Nat.mul_le_mul_left _ h
    _ ≤ ((g 0 + 1) + ∑ i : Fin (j + 1), (g i.succ + 1)).ascFactorial
          ((b 0) + ∑ i : Fin (j + 1), b i.succ) := prod_ascFactorial_le _ _ _ _

/-- The basis functions have norm at most one. -/
theorem norm_EB_le_one {j : ℕ} (b g : Fin (j + 1) → ℕ) : ‖EB b g‖ ≤ 1 := by
  have hpos : 0 < (∑ i, (g i + 1)).ascFactorial (∑ i, b i) := by
    apply ascFactorial_pos_of_pos
    have : ∑ i, (g i + 1) = ∑ i, g i + (j + 1) := by
      simp [Finset.sum_add_distrib]
    omega
  have hle : ∏ i, (g i + 1).ascFactorial (b i) ≤ (∑ i, (g i + 1)).ascFactorial (∑ i, b i) :=
    prod_ascFactorial_le_sum g b
  rw [EB, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [div_le_one (by exact_mod_cast hpos : (0:ℝ) <
      ((∑ i, (g i + 1)).ascFactorial (∑ i, b i) : ℝ))]
  exact_mod_cast hle

/-- A product of summable nonnegative functions over a finite index type is summable. -/
theorem summable_pi_prod {j : ℕ} {f : Fin (j + 1) → ℕ → ℝ} (hf : ∀ i, Summable (f i))
    (hf0 : ∀ i n, 0 ≤ f i n) : Summable (fun b : Fin (j + 1) → ℕ => ∏ i, f i (b i)) := by
  induction j with
  | zero =>
    have h0 := hf 0
    let e1 : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
    have heq : (fun b : Fin 1 → ℕ => ∏ i, f i (b i)) ∘ e1.symm = f 0 := by
      funext n
      have hn : e1.symm n 0 = n := by
        have h2 : e1 (e1.symm n) = e1.symm n 0 := by
          have h3 := Equiv.funUnique_apply (Fin 1) ℕ
          show (Equiv.funUnique (Fin 1) ℕ) (e1.symm n) = e1.symm n 0
          rw [h3]
          have h4 : (default : Fin 1) = 0 := rfl
          rw [h4]
        rw [e1.apply_symm_apply] at h2
        exact h2.symm
      simp only [Function.comp_apply]
      rw [Fin.prod_univ_one]
      rw [hn]
    have hs : Summable ((fun b : Fin 1 → ℕ => ∏ i, f i (b i)) ∘ e1.symm) := by
      rw [heq]; exact h0
    exact e1.symm.summable_iff.1 hs
  | succ j ih =>
    have hih := ih (fun i => hf i.succ) (fun i n => hf0 i.succ n)
    let hequiv : (Fin (j + 2) → ℕ) ≃ ℕ × (Fin (j + 1) → ℕ) := {
      toFun := fun b => (b 0, fun i => b i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun b => Fin.cons_self_tail b
      right_inv := fun p => by
        ext <;> simp }
    have hgoal : Summable ((fun b : Fin (j + 2) → ℕ => ∏ i, f i (b i)) ∘ hequiv.symm) := by
      have heq : (fun b : Fin (j + 2) → ℕ => ∏ i, f i (b i)) ∘ hequiv.symm =
          fun p : ℕ × (Fin (j + 1) → ℕ) => f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
        funext p
        have h1 : hequiv.symm p 0 = p.1 := rfl
        have h2 : ∀ i : Fin (j + 1), hequiv.symm p i.succ = p.2 i := fun i => rfl
        simp only [Function.comp_apply, Fin.prod_univ_succ]
        rw [h1]
        congr 1
      rw [heq]
      have hnonneg : (0 : ℕ × (Fin (j + 1) → ℕ) → ℝ) ≤
          fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
        intro p
        exact mul_nonneg (hf0 0 _) (Finset.prod_nonneg fun i _ => hf0 _ _)
      rw [summable_prod_of_nonneg hnonneg]
      refine ⟨fun x => ?_, ?_⟩
      · have hh := hih.mul_left (f 0 x)
        exact hh
      · have heq2 : (fun x => ∑' (y : Fin (j + 1) → ℕ), f 0 x * ∏ i, f (Fin.succ i) (y i)) =
            fun x => f 0 x * ∑' (y : Fin (j + 1) → ℕ), ∏ i, f (Fin.succ i) (y i) := by
          funext x
          exact tsum_mul_left
        rw [heq2]
        exact (hf 0).mul_right _
    exact hequiv.symm.summable_iff.1 hgoal

/-- A geometric bound in the total degree is summable over the exponent vectors. -/
theorem summable_pi_geometric {j : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun b : Fin (j + 1) → ℕ => r ^ (∑ i, b i)) := by
  have heq : (fun b : Fin (j + 1) → ℕ => r ^ (∑ i, b i)) =
      fun b => ∏ i, (fun n => r ^ n) (b i) := by
    funext b
    rw [Finset.prod_pow_eq_pow_sum]
  rw [heq]
  exact summable_pi_prod (fun i => summable_geometric_of_lt_one hr0 hr1)
    (fun i n => by positivity)

/-- Evaluation of an array with a geometric bound is an absolutely convergent series. -/
theorem summable_ev_of_rate {j : ℕ} {a : Arr j} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * r ^ (∑ i, b i)) (g : Fin (j + 1) → ℕ) :
    Summable (fun b => a b * EB b g) := by
  have hg : Summable (fun b : Fin (j + 1) → ℕ => r ^ (∑ i, b i)) :=
    summable_pi_geometric hr0 hr1
  apply Summable.of_norm_bounded (g := fun b => |K| * r ^ (∑ i, b i))
  · exact hg.mul_left |K|
  · intro b
    rw [norm_mul]
    calc ‖a b‖ * ‖EB b g‖ ≤ ‖a b‖ * 1 := by
          exact mul_le_mul_of_nonneg_left (norm_EB_le_one b g) (norm_nonneg _)
    _ = ‖a b‖ := mul_one _
    _ ≤ K * r ^ (∑ i, b i) := hK b
    _ ≤ |K| * r ^ (∑ i, b i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_abs_self K

/-- Evaluation respects addition for arrays with geometric bounds. -/
theorem ev_add_of_rate {j : ℕ} {a a' : Arr j} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K K' : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * r ^ (∑ i, b i)) (hK' : ∀ b, ‖a' b‖ ≤ K' * r ^ (∑ i, b i))
    (g : Fin (j + 1) → ℕ) : ev (a + a') g = ev a g + ev a' g := by
  have hs1 := summable_ev_of_rate hr0 hr1 K hK g
  have hs2 := summable_ev_of_rate hr0 hr1 K' hK' g
  unfold ev
  simp only [Pi.add_apply, add_mul]
  exact (hs1.hasSum.add hs2.hasSum).tsum_eq

/-- Evaluation respects scalar multiplication for arrays with a geometric bound. -/
theorem ev_smul_of_rate {j : ℕ} {a : Arr j} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * r ^ (∑ i, b i)) (c : ℂ) (g : Fin (j + 1) → ℕ) :
    ev (c • a) g = c * ev a g := by
  have hs := summable_ev_of_rate hr0 hr1 K hK g
  unfold ev
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- Evaluation of a finite sum of arrays with geometric bounds. -/
theorem ev_finset_sum_of_rate {ι : Type*} [DecidableEq ι] {j : ℕ} {A : ι → Arr j} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s : Finset ι) (K : ι → ℝ) (hK : ∀ i b, ‖A i b‖ ≤ K i * r ^ (∑ l, b l))
    (g : Fin (j + 1) → ℕ) : ev (∑ i ∈ s, A i) g = ∑ i ∈ s, ev (A i) g := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hA : ∀ b, ‖A i b‖ ≤ K i * r ^ (∑ l, b l) := fun b => hK i b
    have hsum : ∀ i' b, ‖A i' b‖ ≤ K i' * r ^ (∑ l, b l) := hK
    have hbound : ∀ b, ‖(∑ i' ∈ s, A i') b‖ ≤ (∑ i' ∈ s, |K i'|) * r ^ (∑ l, b l) := by
      intro b
      calc ‖(∑ i' ∈ s, A i') b‖ ≤ ∑ i' ∈ s, ‖A i' b‖ := by
            rw [Finset.sum_apply]
            exact norm_sum_le _ _
      _ ≤ ∑ i' ∈ s, |K i'| * r ^ (∑ l, b l) := by
            apply Finset.sum_le_sum
            intro i' _
            refine le_trans (hsum i' b) ?_
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = (∑ i' ∈ s, |K i'|) * r ^ (∑ l, b l) := by rw [Finset.sum_mul]
    rw [ev_add_of_rate hr0 hr1 (K i) (∑ i' ∈ s, |K i'|) hA hbound g]
    refine congrArg₂ (· + ·) rfl ?_
    exact ih

/-- The update identity for the basis functions: averaging over the updates returns the
original basis function with the total number of gaps. -/
theorem eb_update_mul {j : ℕ} (b g : Fin (j + 1) → ℕ) :
    ((∑ i, (g i + 1) : ℕ) : ℂ) * EB b g =
      ∑ i, ((g i + 1 : ℕ) : ℂ) * EB b (Function.update g i (g i + 1)) := by
  classical
  set m : ℕ := ∑ i, (g i + 1) with hm
  set B : ℕ := ∑ i, b i with hB
  have hmpos : 0 < m := by
    have hs : m = ∑ i, g i + (j + 1) := by simp [hm, Finset.sum_add_distrib]
    omega
  have hden : ((m.ascFactorial B : ℕ) : ℂ) ≠ 0 := by
    have h : 0 < m.ascFactorial B := ascFactorial_pos_of_pos hmpos
    exact_mod_cast (ne_of_gt h)
  have hmC : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  have hfac : ((m.ascFactorial (B + 1) : ℕ) : ℂ) =
      ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ) := by
    rw [Nat.ascFactorial_succ]
    push_cast
    ring
  have hfac2 : (((m + 1).ascFactorial B : ℕ) : ℂ) * (m : ℂ) =
      ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ) := by
    have h1 := Nat.ascFactorial_mul_ascFactorial m 1 B
    have h2 := Nat.ascFactorial_mul_ascFactorial m B 1
    have e1 : m.ascFactorial 1 = m := by
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_zero]; simp
    have e2 : (m + B).ascFactorial 1 = m + B := by
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_zero]; simp
    rw [e1] at h1
    rw [show m + 1 = m + 1 from rfl] at h1
    rw [e2] at h2
    have h3 : m.ascFactorial (1 + B) = m.ascFactorial (B + 1) := by rw [Nat.add_comm 1 B]
    rw [h3] at h1
    have hcast : (((m + 1).ascFactorial B * m : ℕ) : ℂ) =
        ((m.ascFactorial B * (m + B) : ℕ) : ℂ) := by
      have : (m + 1).ascFactorial B * m = m.ascFactorial B * (m + B) := by
        calc (m + 1).ascFactorial B * m = (m.ascFactorial (B + 1)) := by
              rw [← h1]; ring
        _ = m.ascFactorial B * (m + B) := by rw [← h2]
      exact_mod_cast this
    simp only [Nat.cast_mul] at hcast
    exact hcast
  have hterm : ∀ i : Fin (j + 1), ((g i + 1 : ℕ) : ℂ) * EB b (Function.update g i (g i + 1)) =
      ((m : ℕ) : ℂ) * EB b g * (((g i + 1 + b i : ℕ) : ℂ) / (((m + B : ℕ)) : ℂ)) := by
    intro i
    have hgi : ((g i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : g i + 1 ≠ 0)
    have hmB : (((m + B : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + B ≠ 0)
    have hprod1 : (∏ l, ((Function.update g i (g i + 1)) l + 1).ascFactorial (b l) : ℂ) =
        ((g i + 2).ascFactorial (b i) : ℂ) * ∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ) := by
      have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
        (f := fun l => (((Function.update g i (g i + 1)) l + 1).ascFactorial (b l) : ℂ))
      rw [hsplit]
      have hdiff : (∏ l ∈ univ \ {i}, (((Function.update g i (g i + 1)) l + 1).ascFactorial (b l) : ℂ)) =
          ∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hli : l ≠ i := by
          have := Finset.mem_sdiff.1 hl
          simpa using this.2
        rw [Function.update_of_ne hli]
      rw [hdiff]
      simp only [Function.update_self]
    have hprod2 : (∏ l, (g l + 1).ascFactorial (b l) : ℂ) =
        ((g i + 1).ascFactorial (b i) : ℂ) * ∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ) := by
      have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
        (f := fun l => ((g l + 1).ascFactorial (b l) : ℂ))
      exact hsplit
    have hsum1 : (∑ l, ((Function.update g i (g i + 1)) l + 1)) = m + 1 := by
      have hsplit1 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
        (f := fun l => (Function.update g i (g i + 1)) l + 1)
      have hsplit2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
        (f := fun l => g l + 1)
      have hdiff : (∑ l ∈ univ \ {i}, ((Function.update g i (g i + 1)) l + 1)) =
          ∑ l ∈ univ \ {i}, (g l + 1) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hli : l ≠ i := by
          have := Finset.mem_sdiff.1 hl
          simpa using this.2
        rw [Function.update_of_ne hli]
      have hmain : (∑ l, ((Function.update g i (g i + 1)) l + 1)) = (∑ l, (g l + 1)) + 1 := by
        rw [hsplit1, hsplit2, hdiff]
        simp only [Function.update_self]
        omega
      rw [hm]
      exact hmain
    have hasc : ((g i + 2).ascFactorial (b i) : ℂ) * ((g i + 1 : ℕ) : ℂ) =
        ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) := by
      have hkey : (g i + 2).ascFactorial (b i) * (g i + 1) =
          (g i + 1).ascFactorial (b i) * (g i + 1 + b i) := by
        have h := Nat.succ_ascFactorial (g i + 1) (b i)
        have e : (g i + 1).succ = g i + 2 := by omega
        rw [e] at h
        have h' : (g i + 1) * (g i + 2).ascFactorial (b i) =
            (g i + 1 + b i) * (g i + 1).ascFactorial (b i) := h
        have h2 : (g i + 2).ascFactorial (b i) * (g i + 1) =
            (g i + 1 + b i) * (g i + 1).ascFactorial (b i) := by
          rw [mul_comm ((g i + 2).ascFactorial (b i)) (g i + 1)]
          exact h'
        have h3 : (g i + 1 + b i) * (g i + 1).ascFactorial (b i) =
            (g i + 1).ascFactorial (b i) * (g i + 1 + b i) := by ring
        rw [h3] at h2
        exact h2
      have hcast : (((g i + 2).ascFactorial (b i) * (g i + 1) : ℕ) : ℂ) =
          (((g i + 1).ascFactorial (b i) * (g i + 1 + b i) : ℕ) : ℂ) := by exact_mod_cast hkey
      simp only [Nat.cast_mul] at hcast
      exact hcast
    have hEBupd : EB b (Function.update g i (g i + 1)) =
        ((g i + 2).ascFactorial (b i) : ℂ) *
          (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) /
          (((m + 1).ascFactorial B : ℕ) : ℂ) := by
      unfold EB
      simp only [Nat.cast_prod, hm, hB]
      rw [hprod1, hsum1]
    have hEBg : EB b g =
        ((g i + 1).ascFactorial (b i) : ℂ) *
          (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) /
          ((m.ascFactorial B : ℕ) : ℂ) := by
      unfold EB
      simp only [Nat.cast_prod, hm, hB]
      rw [hprod2]
    rw [hEBupd, hEBg]
    have hdiff2 : ((g i + 2).ascFactorial (b i) : ℂ) * ((g i + 1 : ℕ) : ℂ) =
        ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) := hasc
    have hfac2' : (((m + 1).ascFactorial B : ℕ) : ℂ) * (m : ℂ) =
        ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ) := hfac2
    have hden1 : (((m + 1).ascFactorial B : ℕ) : ℂ) ≠ 0 := by
      have h : 0 < (m + 1).ascFactorial B := ascFactorial_pos_of_pos (by omega)
      exact_mod_cast (ne_of_gt h)
    have hdenm : ((m.ascFactorial B : ℕ) : ℂ) ≠ 0 := hden
    have hmB2 : (((m + B : ℕ)) : ℂ) ≠ 0 := hmB
    have hmC2 : ((m : ℕ) : ℂ) ≠ 0 := hmC
    have hgi2 : ((g i + 1 : ℕ) : ℂ) ≠ 0 := hgi
    have step1 : ((g i + 1 : ℕ) : ℂ) * (((g i + 2).ascFactorial (b i) : ℂ) *
          (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) /
          (((m + 1).ascFactorial B : ℕ) : ℂ)) =
        ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
          (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) /
          (((m + 1).ascFactorial B : ℕ) : ℂ) := by
      have h := hdiff2
      field_simp
      linear_combination (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) * h
    have step2 : ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
          (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) /
          (((m + 1).ascFactorial B : ℕ) : ℂ) =
        ((m : ℕ) : ℂ) * (((g i + 1).ascFactorial (b i) : ℂ) *
          (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) /
          ((m.ascFactorial B : ℕ) : ℂ)) *
          (((g i + 1 + b i : ℕ) : ℂ) / (((m + B : ℕ)) : ℂ)) := by
      field_simp
      have h2 : ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
            (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
            ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ) =
          ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
            (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
            (((m + 1).ascFactorial B : ℕ) : ℂ) * (m : ℂ) := by
        have h3 : (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
            (((m + 1).ascFactorial B : ℕ) : ℂ) * (m : ℂ) =
            (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
            ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ) := by
          linear_combination
            (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) * hfac2'
        calc ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
              (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
              ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ)
            = ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
              ((∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
                ((m.ascFactorial B : ℕ) : ℂ) * ((m + B : ℕ) : ℂ)) := by ring
        _ = ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
              ((∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
                (((m + 1).ascFactorial B : ℕ) : ℂ) * (m : ℂ)) := by rw [← h3]
        _ = ((g i + 1).ascFactorial (b i) : ℂ) * ((g i + 1 + b i : ℕ) : ℂ) *
              (∏ l ∈ univ \ {i}, ((g l + 1).ascFactorial (b l) : ℂ)) *
              (((m + 1).ascFactorial B : ℕ) : ℂ) * (m : ℂ) := by ring
      linear_combination (norm := ring_nf) h2
    rw [step1, step2] 
  have hsumfrac : (∑ i, (((g i + 1 + b i : ℕ) : ℂ) / (((m + B : ℕ)) : ℂ))) = 1 := by
    have hmB : (((m + B : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + B ≠ 0)
    rw [← Finset.sum_div]
    have hnum : (∑ i, ((g i + 1 + b i : ℕ) : ℂ)) = ((m + B : ℕ) : ℂ) := by
      have h1 : (∑ i, (g i + 1 + b i)) = m + B := by
        have e1 : (∑ i, (g i + 1 + b i)) = (∑ i, (g i + 1)) + (∑ i, b i) := Finset.sum_add_distrib
        rw [e1]
      have h2 : (((∑ i, (g i + 1 + b i)) : ℕ) : ℂ) = ((m + B : ℕ) : ℂ) := by rw [h1]
      rw [Nat.cast_sum] at h2
      exact h2
    rw [hnum]
    exact div_self hmB
  calc ((∑ i, (g i + 1) : ℕ) : ℂ) * EB b g
      = ((m : ℕ) : ℂ) * EB b g := rfl
  _ = ((m : ℕ) : ℂ) * EB b g * (∑ i, (((g i + 1 + b i : ℕ) : ℂ) / (((m + B : ℕ)) : ℂ))) := by
        rw [hsumfrac]; ring
  _ = ∑ i, ((m : ℕ) : ℂ) * EB b g * (((g i + 1 + b i : ℕ) : ℂ) / (((m + B : ℕ)) : ℂ)) := by
        rw [Finset.mul_sum]
  _ = ∑ i, ((g i + 1 : ℕ) : ℂ) * EB b (Function.update g i (g i + 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hterm i]

/-- The update identity for evaluations. -/
theorem ev_avg_update {j : ℕ} {a : Arr j} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * r ^ (∑ i, b i)) (g : Fin (j + 1) → ℕ) :
    ((∑ i, (g i + 1) : ℕ) : ℂ) * ev a g =
      ∑ i, ((g i + 1 : ℕ) : ℂ) * ev a (Function.update g i (g i + 1)) := by
  have hs : ∀ g' : Fin (j + 1) → ℕ, Summable (fun b => a b * EB b g') :=
    fun g' => summable_ev_of_rate hr0 hr1 K hK g'
  have hfin : ∀ i : Fin (j + 1), Summable (fun b => ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1)))) :=
    fun i => (hs _).mul_left _
  have hsum : HasSum (fun b => ∑ i, ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1))))
      (∑ i, ((g i + 1 : ℕ) : ℂ) * ev a (Function.update g i (g i + 1))) := by
    have h1 : ∀ i : Fin (j + 1), HasSum (fun b => ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1))))
        (((g i + 1 : ℕ) : ℂ) * ev a (Function.update g i (g i + 1))) := by
      intro i
      have h2 := (hs (Function.update g i (g i + 1))).hasSum
      have h3 := h2.mul_left (((g i + 1 : ℕ) : ℂ))
      have heq : (fun b => ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1)))) =
          (fun b => ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1)))) := rfl
      unfold ev at h3 ⊢
      rw [heq] at h3 ⊢
      exact h3
    induction (univ : Finset (Fin (j + 1))) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasSum_zero
    | @insert i s hi ih =>
      have hsi := (h1 i).add ih
      have hfuneq : (fun b => ∑ x ∈ insert i s, ((g x + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g x (g x + 1)))) =
          (fun b => ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1))) +
            ∑ x ∈ s, ((g x + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g x (g x + 1)))) := by
        funext b
        rw [Finset.sum_insert hi]
      rw [hfuneq, Finset.sum_insert hi]
      exact hsi
  have htsum : (∑' b, ∑ i, ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1)))) =
      ∑ i, ((g i + 1 : ℕ) : ℂ) * ev a (Function.update g i (g i + 1)) := hsum.tsum_eq
  have hterm : ∀ b : Fin (j + 1) → ℕ, ((∑ i, (g i + 1) : ℕ) : ℂ) * (a b * EB b g) =
      ∑ i, ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1))) := by
    intro b
    have h := eb_update_mul b g
    calc ((∑ i, (g i + 1) : ℕ) : ℂ) * (a b * EB b g)
        = a b * (((∑ i, (g i + 1) : ℕ) : ℂ) * EB b g) := by ring
    _ = a b * ∑ i, (((g i + 1 : ℕ) : ℂ) * EB b (Function.update g i (g i + 1))) := by rw [h]
    _ = ∑ i, ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hleft : ((∑ i, (g i + 1) : ℕ) : ℂ) * ev a g =
      ∑' b, ∑ i, ((g i + 1 : ℕ) : ℂ) * (a b * EB b (Function.update g i (g i + 1))) := by
    unfold ev
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  rw [hleft, htsum]

private lemma sum_choose_hockey (b g : ℕ) :
    ∑ a ∈ range (g + 1), (a + b).choose b = (g + b + 1).choose (b + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ, ih, show g + 1 + b = g + b + 1 by omega, Nat.add_comm]
    exact (Nat.choose_succ_succ (g + b + 1) b).symm

private lemma sum_choose_mul_choose (b b' g : ℕ) :
    ∑ a ∈ range (g + 1), (a + b).choose b * (g - a + b').choose b' =
      (g + b + b' + 1).choose (b + b' + 1) := by
  induction b' generalizing g with
  | zero =>
    simpa using sum_choose_hockey b g
  | succ b' ihb =>
    induction g with
    | zero => simp
    | succ g ihg =>
      rw [sum_range_succ]
      have hsplit : ∑ a ∈ range (g + 1), (a + b).choose b * (g + 1 - a + (b' + 1)).choose (b' + 1) =
          (∑ a ∈ range (g + 1), (a + b).choose b * (g + 1 - a + b').choose b') +
          ∑ a ∈ range (g + 1), (a + b).choose b * (g - a + (b' + 1)).choose (b' + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a ha => ?_
        have hag : a ≤ g := Nat.lt_succ_iff.mp (mem_range.mp ha)
        have e1 : g + 1 - a + (b' + 1) = (g - a + (b' + 1)) + 1 := by omega
        have e2 : g + 1 - a + b' = g - a + (b' + 1) := by omega
        rw [e1, Nat.choose_succ_succ, e2, mul_add]
      have h1 := ihb (g + 1)
      rw [sum_range_succ] at h1
      simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, mul_one] at h1 ⊢
      rw [hsplit, ihg]
      rw [show g + b + (b' + 1) + 1 = g + 1 + b + b' + 1 by omega,
        show g + 1 + b + (b' + 1) + 1 = (g + 1 + b + b' + 1) + 1 by omega,
        show b + (b' + 1) + 1 = b + b' + 1 + 1 by omega]
      have hre : (∑ a ∈ range (g + 1), (a + b).choose b * (g + 1 - a + b').choose b') +
            (g + 1 + b + b' + 1).choose (b + b' + 1 + 1) + (g + 1 + b).choose b =
          ((∑ a ∈ range (g + 1), (a + b).choose b * (g + 1 - a + b').choose b') +
            (g + 1 + b).choose b) + (g + 1 + b + b' + 1).choose (b + b' + 1 + 1) := by omega
      rw [hre, h1]
      exact (Nat.choose_succ_succ (g + 1 + b + b' + 1) (b + b' + 1)).symm

/-- The convolution identity for ascending factorials over the splits of a gap. -/
theorem sum_ascFactorial_split (b b' g : ℕ) :
    ((∑ a ∈ range (g + 1), (a + 1).ascFactorial b * (g - a + 1).ascFactorial b' : ℕ) : ℂ) =
      ((b.factorial * b'.factorial : ℕ) : ℂ) / ((b + b' + 1).factorial : ℂ) *
        ((g + 1).ascFactorial (b + b' + 1) : ℂ) := by
  have hnat : ∑ a ∈ range (g + 1), (a + 1).ascFactorial b * (g - a + 1).ascFactorial b' =
      b.factorial * b'.factorial * (g + b + b' + 1).choose (b + b' + 1) := by
    rw [← sum_choose_mul_choose b b' g, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]
    ring
  have hrhs : (g + 1).ascFactorial (b + b' + 1) =
      (b + b' + 1).factorial * (g + b + b' + 1).choose (b + b' + 1) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, show g + (b + b' + 1) = g + b + b' + 1 by omega]
  have hpos : ((b + b' + 1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [hnat, hrhs]
  push_cast
  field_simp

private lemma sum_split_eq {j : ℕ} (i : Fin (j + 1)) (x y : ℕ) (e : Fin (j + 1) → ℕ)
    (f : ℕ → ℕ) :
    ∑ l : Fin (j + 2), f (split i x y e l) =
      f x + f y + ∑ k ∈ univ \ {i}, f (e k) := by
  rw [Fin.sum_univ_succAbove _ i.castSucc]
  simp only [split, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i)]
  simp only [Function.update_self]
  have hdiff : ∑ k ∈ univ \ {i}, f (Function.update e i y k) = ∑ k ∈ univ \ {i}, f (e k) := by
    refine sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (by simpa using (mem_sdiff.mp hk).2)]
  rw [hdiff, Nat.add_assoc]

/-- The splitting identity for the basis functions. -/
theorem eb_split_sum {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (c g : Fin (j + 1) → ℕ) :
    ∑ a ∈ range (g i + 1), EB (split i b b' c) (split i a (g i - a) g) =
      ((b.factorial * b'.factorial : ℕ) : ℂ) / ((b + b' + 1).factorial : ℂ) *
        ((∑ l, (g l + 1) : ℕ) : ℂ) * EB (Function.update c i (b + b' + 1)) g := by
  set M : ℕ := ∑ l, (g l + 1) with hM
  set P : ℕ := ∏ k ∈ univ \ {i}, (g k + 1).ascFactorial (c k) with hP
  set Bc : ℕ := ∑ k ∈ univ \ {i}, c k with hBc
  have hMpos : 0 < M := by
    have hs : M = ∑ l, g l + (j + 1) := by simp [hM, Finset.sum_add_distrib]
    omega
  have hBsplit : ∑ l : Fin (j + 2), split i b b' c l = b + b' + Bc := by
    simpa [hBc] using sum_split_eq i b b' c id
  have hBupd : ∑ k : Fin (j + 1), Function.update c i (b + b' + 1) k = (b + b' + 1) + Bc := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i), Function.update_self]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (by simpa using (mem_sdiff.mp hk).2)]
  have hden_rel : M * (M + 1).ascFactorial (b + b' + Bc) =
      M.ascFactorial ((b + b' + 1) + Bc) := by
    have h := Nat.ascFactorial_mul_ascFactorial M 1 (b + b' + Bc)
    rw [show M.ascFactorial 1 = M by simp [Nat.ascFactorial_succ]] at h
    rw [h]; congr 1; omega
  have hnum_upd : ∏ k : Fin (j + 1), (g k + 1).ascFactorial (Function.update c i (b + b' + 1) k) =
      (g i + 1).ascFactorial (b + b' + 1) * P := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), Function.update_self]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (by simpa using (mem_sdiff.mp hk).2)]
  have hterm : ∀ a ∈ range (g i + 1), EB (split i b b' c) (split i a (g i - a) g) =
      (((a + 1).ascFactorial b * (g i - a + 1).ascFactorial b' : ℕ) : ℂ) *
        ((P : ℂ) / (((M + 1).ascFactorial (b + b' + Bc) : ℕ) : ℂ)) := by
    intro a ha
    have hag : a ≤ g i := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hGsum : ∑ l : Fin (j + 2), (split i a (g i - a) g l + 1) = M + 1 := by
      have h1 := sum_split_eq i a (g i - a) g (· + 1)
      have h2 : M = (g i + 1) + ∑ k ∈ univ \ {i}, (g k + 1) := by
        rw [hM, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i)]
      omega
    have hNprod : ∏ l : Fin (j + 2), (split i a (g i - a) g l + 1).ascFactorial (split i b b' c l) =
        (a + 1).ascFactorial b * (g i - a + 1).ascFactorial b' * P := by
      rw [Fin.prod_univ_succAbove _ i.castSucc]
      simp only [split, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
      simp only [Function.update_self]
      have hdiff : ∏ k ∈ univ \ {i},
          (Function.update g i (g i - a) k + 1).ascFactorial (Function.update c i b' k) = P := by
        refine prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := by simpa using (mem_sdiff.mp hk).2
        rw [Function.update_of_ne hki, Function.update_of_ne hki]
      rw [hdiff, mul_assoc]
    unfold EB
    rw [hNprod, hGsum, hBsplit]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← sum_mul, ← Nat.cast_sum, sum_ascFactorial_split]
  unfold EB
  rw [hnum_upd, ← hM, hBupd]
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hD1 : (((M + 1).ascFactorial (b + b' + Bc) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (ascFactorial_pos_of_pos (Nat.succ_pos M)).ne'
  have hD2 : ((M.ascFactorial ((b + b' + 1) + Bc) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (ascFactorial_pos_of_pos hMpos).ne'
  have hF : ((b + b' + 1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hdenC : (M : ℂ) * (((M + 1).ascFactorial (b + b' + Bc) : ℕ) : ℂ) =
      ((M.ascFactorial ((b + b' + 1) + Bc) : ℕ) : ℂ) := by exact_mod_cast hden_rel
  push_cast
  field_simp
  rw [← hdenC]
  ring

private lemma negBinom_sum_range (x d : ℕ) :
    ∑ k ∈ range (d + 1),
        ((x.ascFactorial k : ℕ) : ℂ) / (k.factorial : ℂ) =
      (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ) := by
  cases x with
  | zero =>
    have hd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    rw [Nat.one_ascFactorial, div_self hd]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; cases k with | zero => contradiction | succ k => simp [Nat.zero_ascFactorial]
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos d)) h
  | succ m =>
    have hnat : ∑ k ∈ range (d + 1), (k + m).choose m = (d + m + 1).choose (m + 1) :=
      sum_choose_hockey m d
    have hlhs : ∀ k ∈ range (d + 1),
        (((m + 1).ascFactorial k : ℕ) : ℂ) / (k.factorial : ℂ) = ((k + m).choose m : ℂ) := by
      intro k _
      have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.add_comm m k, Nat.choose_symm_add]
      push_cast; field_simp
    have hrhs : (((m + 2).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ) =
        ((d + m + 1).choose (m + 1) : ℂ) := by
      have hd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.ascFactorial_eq_factorial_mul_choose,
        show m + 1 + d = d + (m + 1) by omega, Nat.choose_symm_add,
        show d + (m + 1) = d + m + 1 by omega]
      push_cast; field_simp
    rw [sum_congr rfl hlhs, ← Nat.cast_sum, hnat, hrhs]

private lemma negBinom_both (v : ℂ) (hv : ‖v‖ < 1) (x : ℕ) :
    HasSum (fun d => v ^ d * ((x.ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ)) ((1 - v)⁻¹ ^ x) ∧
    Summable (fun d => ‖v ^ d * ((x.ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ)‖) := by
  induction x with
  | zero =>
    have hfun : ∀ d : ℕ,
        v ^ d * (((0 : ℕ).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ) =
        if d = 0 then (1 : ℂ) else 0 := by
      intro d; cases d <;> simp [Nat.zero_ascFactorial]
    refine ⟨?_, ?_⟩
    · rw [pow_zero]; exact (hasSum_ite_eq 0 1).congr_fun hfun
    · refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun d => ?_
      rw [hfun d]; split_ifs <;> simp
  | succ x ih =>
    obtain ⟨hsum1, hnorm1⟩ := ih
    have hsumg : HasSum (fun d : ℕ => v ^ d) (1 - v)⁻¹ := hasSum_geometric_of_norm_lt_one hv
    have hnormg : Summable (fun d : ℕ => ‖v ^ d‖) :=
      (summable_geometric_of_lt_one (norm_nonneg v) hv).congr fun d => (norm_pow v d).symm
    let f : ℕ → ℂ := fun d => v ^ d * ((x.ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ)
    let g : ℕ → ℂ := fun d => v ^ d
    have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p.1 * g p.2‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun k => ?_, ?_⟩
      · simp_rw [norm_mul]; exact hnormg.mul_left ‖f k‖
      · have heq : (fun k => ∑' l, ‖f k * g l‖) = fun k => ‖f k‖ * ∑' l, ‖g l‖ := by
          funext k; simp_rw [norm_mul]; exact tsum_mul_left
        rw [heq]; exact hnorm1.mul_right _
    have hconv : ∀ d : ℕ, ∑ kl ∈ antidiagonal d, f kl.1 * g kl.2 =
        v ^ d * (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ) := by
      intro d
      rw [Nat.sum_antidiagonal_eq_sum_range_succ fun k l => f k * g l]
      have hterm : ∀ k ∈ range (d + 1), f k * g (d - k) =
          v ^ d * (((x.ascFactorial k : ℕ) : ℂ) / (k.factorial : ℂ)) := by
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hpow : v ^ k * v ^ (d - k) = v ^ d := by rw [← pow_add, Nat.add_sub_cancel' hkd]
        dsimp only [f, g]
        calc v ^ k * ((x.ascFactorial k : ℕ) : ℂ) / (k.factorial : ℂ) * v ^ (d - k)
            = (v ^ k * v ^ (d - k)) * (((x.ascFactorial k : ℕ) : ℂ) / (k.factorial : ℂ)) := by ring
        _ = v ^ d * (((x.ascFactorial k : ℕ) : ℂ) / (k.factorial : ℂ)) := by rw [hpow]
      rw [sum_congr rfl hterm, ← mul_sum, negBinom_sum_range, mul_div_assoc]
    have htsum : (∑' d, f d) * (∑' d, g d) =
        ∑' d, v ^ d * (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ) := by
      rw [hsum1.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsumg.summable
        hprod_norm.of_norm]
      exact tsum_congr hconv
    have hnsum : Summable (fun d =>
        ‖v ^ d * (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ)‖) := by
      let fn : ℕ → ℝ := fun k => ‖f k‖
      let gn : ℕ → ℝ := fun l => ‖g l‖
      have hpm : Summable (fun p : ℕ × ℕ => fn p.1 * gn p.2) :=
        hprod_norm.congr fun p => norm_mul (f p.1) (g p.2)
      have hs : Summable (fun d => ∑ kl ∈ antidiagonal d, fn kl.1 * gn kl.2) :=
        summable_sum_mul_antidiagonal_of_summable_mul (f := fn) (g := gn) hpm
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hs
      rw [← hconv d]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun kl _ => norm_mul _ _)
    refine ⟨?_, hnsum⟩
    have hsum_val : HasSum (fun d =>
        v ^ d * (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ))
        ((1 - v)⁻¹ ^ (x + 1)) := by
      have hs_all : Summable (fun d =>
          v ^ d * (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ)) := hnsum.of_norm
      have hval : ∑' d, v ^ d * (((x + 1).ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ) =
          (1 - v)⁻¹ ^ (x + 1) := by
        rw [← htsum, hsum1.tsum_eq, hsumg.tsum_eq, pow_succ]
      exact hval ▸ hs_all.hasSum
    exact hsum_val

/-- The negative binomial series. -/
theorem hasSum_negBinom (v : ℂ) (hv : ‖v‖ < 1) (x : ℕ) :
    HasSum (fun d => v ^ d * ((x.ascFactorial d : ℕ) : ℂ) / (d.factorial : ℂ)) ((1 - v)⁻¹ ^ x) :=
  (negBinom_both v hv x).1

/-- The distance from the root of unity to one is at most the angle. -/
theorem norm_one_sub_zeta_inv_le {ξ : ℤ} {m : ℕ} (hm : 0 < m) :
    ‖1 - (zeta ξ m)⁻¹‖ ≤ 2 * Real.pi * ξ.natAbs / m := by
  set θ : ℝ := 2 * Real.pi * (ξ : ℝ) / (m : ℝ) with hθ
  have hzeq : (zeta ξ m)⁻¹ = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [zeta, ← Complex.exp_neg]
    congr 1; simp only [hθ]; push_cast; ring
  rw [hzeq, norm_sub_rev, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1‖ ^ 2 ≤ θ ^ 2 := by
    have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]; ring
    have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      nlinarith
    rw [htrig]
    nlinarith [Real.sin_sq_le_sq (x := θ / 2)]
  have hle : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1‖ ≤ |θ| := by
    nlinarith [norm_nonneg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1),
      abs_nonneg θ, sq_abs θ]
  have habs : |θ| = 2 * Real.pi * ξ.natAbs / m := by
    simp only [hθ, abs_div, abs_mul, abs_of_pos Real.two_pi_pos,
      abs_of_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]
    rw [show |(ξ : ℝ)| = (ξ.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
  exact hle.trans_eq habs

private lemma hasSum_pi_prod {j : ℕ} {f : Fin (j + 1) → ℕ → ℂ} {s : Fin (j + 1) → ℂ}
    (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i, Summable (fun n => ‖f i n‖)) :
    HasSum (fun b : Fin (j + 1) → ℕ => ∏ i, f i (b i)) (∏ i, s i) ∧
    Summable (fun b : Fin (j + 1) → ℕ => ‖∏ i, f i (b i)‖) := by
  induction j with
  | zero =>
    let e1 : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
    have heq : (fun b : Fin 1 → ℕ => ∏ i, f i (b i)) ∘ e1.symm = f 0 := by
      funext n
      have hn0 : e1.symm n 0 = n := by
        have h2 : e1 (e1.symm n) = e1.symm n 0 := by
          show (Equiv.funUnique (Fin 1) ℕ) (e1.symm n) = e1.symm n 0
          rw [Equiv.funUnique_apply]; rfl
        rw [e1.apply_symm_apply] at h2; exact h2.symm
      change ∏ i : Fin 1, f i (e1.symm n i) = f 0 n
      rw [Fin.prod_univ_one, hn0]
    have hprod : ∏ i : Fin 1, s i = s 0 := Fin.prod_univ_one s
    refine ⟨?_, ?_⟩
    · rw [hprod]
      exact e1.symm.hasSum_iff.1 (by rw [heq]; exact hf 0)
    · exact e1.symm.summable_iff.1 (by
        have : (fun b : Fin 1 → ℕ => ‖∏ i, f i (b i)‖) ∘ e1.symm = fun n => ‖f 0 n‖ :=
          funext fun n => congrArg norm (congrFun heq n)
        rw [this]; exact hn 0)
  | succ j ih =>
    obtain ⟨ihs, ihn⟩ := ih (fun i => hf i.succ) (fun i => hn i.succ)
    let hequiv : (Fin (j + 2) → ℕ) ≃ ℕ × (Fin (j + 1) → ℕ) := {
      toFun := fun b => (b 0, fun i => b i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun b => Fin.cons_self_tail b
      right_inv := fun p => by ext <;> simp }
    have heq : (fun b : Fin (j + 2) → ℕ => ∏ i, f i (b i)) ∘ hequiv.symm =
        fun p : ℕ × (Fin (j + 1) → ℕ) => f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      funext p
      simp only [Function.comp_apply, Fin.prod_univ_succ]
      have h1 : hequiv.symm p 0 = p.1 := rfl
      have h2 : ∀ i : Fin (j + 1), hequiv.symm p i.succ = p.2 i := fun _ => rfl
      rw [h1]
      congr 1
    have hnorm_p : Summable (fun p : ℕ × (Fin (j + 1) → ℕ) =>
        ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun x => ?_, ?_⟩
      · simp_rw [norm_mul]; exact ihn.mul_left ‖f 0 x‖
      · have h2 : (fun x => ∑' y : Fin (j + 1) → ℕ, ‖f 0 x * ∏ i, f i.succ (y i)‖) =
            fun x => ‖f 0 x‖ * ∑' y : Fin (j + 1) → ℕ, ‖∏ i, f i.succ (y i)‖ := by
          funext x; simp_rw [norm_mul]; exact tsum_mul_left
        rw [h2]; exact (hn 0).mul_right _
    refine ⟨?_, ?_⟩
    · rw [Fin.prod_univ_succ]
      have hsm : Summable (fun p : ℕ × (Fin (j + 1) → ℕ) =>
          f 0 p.1 * ∏ i, f i.succ (p.2 i)) := hnorm_p.of_norm
      have hkey1 : HasSum (fun x : ℕ => f 0 x * ∏ i : Fin (j + 1), s i.succ)
          (s 0 * ∏ i : Fin (j + 1), s i.succ) := (hf 0).mul_right _
      have hkey2 : HasSum (fun x : ℕ => f 0 x * ∏ i : Fin (j + 1), s i.succ)
          (∑' p : ℕ × (Fin (j + 1) → ℕ), f 0 p.1 * ∏ i, f i.succ (p.2 i)) :=
        hsm.hasSum.prod_fiberwise fun x => ihs.mul_left (f 0 x)
      have hval : (∑' p : ℕ × (Fin (j + 1) → ℕ), f 0 p.1 * ∏ i, f i.succ (p.2 i)) =
          s 0 * ∏ i : Fin (j + 1), s i.succ := hkey2.unique hkey1
      have hp : HasSum (fun p : ℕ × (Fin (j + 1) → ℕ) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
          (s 0 * ∏ i : Fin (j + 1), s i.succ) := hval ▸ hsm.hasSum
      rw [← heq] at hp
      exact hequiv.symm.hasSum_iff.1 hp
    · exact hequiv.symm.summable_iff.1 (by
        have hne : (fun b : Fin (j + 2) → ℕ => ‖∏ i, f i (b i)‖) ∘ hequiv.symm =
            fun p : ℕ × (Fin (j + 1) → ℕ) => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ :=
          funext fun p => congrArg norm (congrFun heq p)
        rw [hne]; exact hnorm_p)

/-- Evaluation of the character coefficients is the character of the widths below the
cutoff. -/
theorem ev_chiF {j : ℕ} {ζ : ℂ} {M t : ℕ} (g : Fin (j + 1) → ℕ) (hM : M = ∑ i, (g i + 1))
    (ht : t ≤ j + 1) (hv : ‖1 - ζ⁻¹‖ < 1) (hζ : ζ ≠ 0) :
    ev (chiF ζ M t) g = ζ ^ (∑ l ∈ univ.filter (fun l : Fin (j + 1) => l.1 < t), (g l + 1)) := by
  have hMpos : 0 < M := by
    have hs : ∑ i : Fin (j + 1), (g i + 1) = ∑ i, g i + (j + 1) := by simp [Finset.sum_add_distrib]
    omega
  set v : ℂ := 1 - ζ⁻¹ with hvdef
  let f : Fin (j + 1) → ℕ → ℂ := fun l n =>
    if l.1 < t then v ^ n * (((g l + 1).ascFactorial n : ℕ) : ℂ) / (n.factorial : ℂ)
    else if n = 0 then 1 else 0
  let s : Fin (j + 1) → ℂ := fun l => if l.1 < t then ζ ^ (g l + 1) else 1
  have hterm : ∀ b : Fin (j + 1) → ℕ, chiF ζ M t b * EB b g = ∏ l, f l (b l) := by
    intro b
    by_cases hb : ∀ l : Fin (j + 1), t ≤ l.1 → b l = 0
    · have hMne : ((M.ascFactorial (∑ i, b i) : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (ascFactorial_pos_of_pos hMpos).ne'
      simp only [chiF, EB, ← hM, ← hvdef]
      rw [if_pos hb]
      have hfac_eq : ∏ l : Fin (j + 1), f l (b l) =
          ∏ l : Fin (j + 1), v ^ b l * (((g l + 1).ascFactorial (b l) : ℕ) : ℂ) /
            ((b l).factorial : ℂ) := by
        refine prod_congr rfl fun l _ => ?_
        dsimp only [f]
        by_cases hlt : l.1 < t
        · simp [hlt]
        · have hb0 : b l = 0 := hb l (Nat.le_of_not_lt hlt)
          simp [hlt, hb0]
      rw [hfac_eq, prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum]
      push_cast; field_simp
    · push Not at hb
      obtain ⟨l0, hl0, hbl0⟩ := hb
      have hlhs : chiF ζ M t b = 0 := by
        simp only [chiF, ite_eq_right_iff]
        intro hall; exact absurd (hall l0 hl0) hbl0
      have hrhs : ∏ l, f l (b l) = 0 := by
        refine prod_eq_zero (mem_univ l0) ?_
        dsimp only [f]; simp [Nat.not_lt.mpr hl0, hbl0]
      rw [hlhs, zero_mul, hrhs]
  have hf : ∀ l, HasSum (f l) (s l) := by
    intro l; dsimp only [f, s]
    by_cases hlt : l.1 < t
    · simp only [hlt, ↓reduceIte]
      have h1 := (negBinom_both v hv (g l + 1)).1
      have heq : (1 - v)⁻¹ = ζ := by simp [hvdef, sub_sub_cancel, inv_inv]
      rwa [heq] at h1
    · simp only [hlt, ↓reduceIte]; exact hasSum_ite_eq 0 1
  have hn : ∀ l, Summable (fun n => ‖f l n‖) := by
    intro l; dsimp only [f]
    by_cases hlt : l.1 < t
    · simp only [hlt, ↓reduceIte]; exact (negBinom_both v hv (g l + 1)).2
    · simp only [hlt, ↓reduceIte]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun n => by split_ifs <;> simp
  have hsum := (hasSum_pi_prod hf hn).1
  unfold ev
  rw [tsum_congr hterm, hsum.tsum_eq]
  dsimp only [s]
  rw [prod_ite, prod_const_one, mul_one, prod_pow_eq_pow_sum]

/-- The product of two ascending factorials at the same base. -/
theorem ascFactorial_mul_ascFactorial (x b d : ℕ) :
    ((x.ascFactorial b * x.ascFactorial d : ℕ) : ℂ) =
      ∑ s ∈ range (min b d + 1), (-1 : ℂ) ^ s *
        ((s.factorial * b.choose s * d.choose s : ℕ) : ℂ) *
        ((x.ascFactorial (b + d - s) : ℕ) : ℂ) := by
  let T : ℕ → ℕ → ℂ := fun n s =>
    (-1 : ℂ) ^ s * ((s.factorial * b.choose s * n.choose s : ℕ) : ℂ) *
      ((x.ascFactorial (b + n - s) : ℕ) : ℂ)
  have hsum_eq : ∀ n, ∑ s ∈ range (min b n + 1), T n s = ∑ s ∈ range (b + 1), T n s := by
    intro n
    refine sum_subset (range_mono (by omega)) fun s hs hns => ?_
    have hgt : n < s := by
      simp only [mem_range] at hs hns; omega
    simp [T, Nat.choose_eq_zero_of_lt hgt]
  have hind : ∀ n, ((x.ascFactorial b * x.ascFactorial n : ℕ) : ℂ) = ∑ s ∈ range (b + 1), T n s := by
    intro n
    induction n with
    | zero =>
      rw [Nat.ascFactorial_zero, Nat.mul_one, sum_eq_single 0]
      · simp [T]
      · intro s _ hs
        have h0 : (0 : ℕ).choose s = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hs)
        simp [T, h0]
      · intro h; exact absurd (mem_range.mpr (Nat.succ_pos b)) h
    | succ n ih =>
      rw [Nat.ascFactorial_succ, show x.ascFactorial b * ((x + n) * x.ascFactorial n) =
          x.ascFactorial b * x.ascFactorial n * (x + n) by ring]
      rw [Nat.cast_mul, ih, sum_mul, Nat.cast_add]
      have hsplit : ∀ s ∈ range (b + 1), T n s * ((x : ℂ) + (n : ℂ)) =
          T n s * ((x : ℂ) + ((b + n - s : ℕ) : ℂ)) -
          T n s * ((b - s : ℕ) : ℂ) := by
        intro s hs
        have hsb : s ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hs)
        have hcast : ((b + n - s : ℕ) : ℂ) - ((b - s : ℕ) : ℂ) = (n : ℂ) := by
          have : (b + n - s : ℕ) = (b - s) + n := by omega
          rw [this]; push_cast; ring
        linear_combination T n s * hcast.symm
      rw [sum_congr rfl hsplit, sum_sub_distrib]
      have hA : ∑ s ∈ range (b + 1), T n s * ((x : ℂ) + ((b + n - s : ℕ) : ℂ)) =
          ∑ s ∈ range (b + 1), (-1 : ℂ) ^ s *
            ((s.factorial * b.choose s * n.choose s : ℕ) : ℂ) *
            ((x.ascFactorial (b + (n + 1) - s) : ℕ) : ℂ) := by
        refine sum_congr rfl fun s hs => ?_
        have hsb : s ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hs)
        have he : b + (n + 1) - s = (b + n - s) + 1 := by omega
        rw [he, Nat.ascFactorial_succ]
        simp only [T]; push_cast; ring
      have hB : ∑ s ∈ range (b + 1), T n s * ((b - s : ℕ) : ℂ) =
          -(∑ s ∈ range b, (-1 : ℂ) ^ (s + 1) *
            (((s + 1).factorial * b.choose (s + 1) * n.choose s : ℕ) : ℂ) *
            ((x.ascFactorial (b + (n + 1) - (s + 1)) : ℕ) : ℂ)) := by
        rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, ← sum_neg_distrib]
        refine sum_congr rfl fun s hs => ?_
        have hsb : s < b := mem_range.mp hs
        have hch : b.choose (s + 1) * (s + 1) = b.choose s * (b - s) :=
          Nat.choose_succ_right_eq b s
        have hfac : (s + 1).factorial * b.choose (s + 1) =
            s.factorial * b.choose s * (b - s) := by
          rw [Nat.factorial_succ]
          calc (s + 1) * s.factorial * b.choose (s + 1)
              = s.factorial * (b.choose (s + 1) * (s + 1)) := by ring
          _ = s.factorial * (b.choose s * (b - s)) := by rw [hch]
          _ = s.factorial * b.choose s * (b - s) := by ring
        have he : b + (n + 1) - (s + 1) = b + n - s := by omega
        simp only [T, he, pow_succ]
        have hfacC : (((s + 1).factorial * b.choose (s + 1) : ℕ) : ℂ) =
            ((s.factorial * b.choose s * (b - s) : ℕ) : ℂ) := by exact_mod_cast hfac
        push_cast at hfacC ⊢
        linear_combination (-( (-1 : ℂ) ^ s * (n.choose s : ℂ) *
          (x.ascFactorial (b + n - s) : ℂ))) * hfacC
      rw [hA, hB, sub_neg_eq_add]
      rw [sum_range_succ' (f := fun s => (-1 : ℂ) ^ s *
            ((s.factorial * b.choose s * n.choose s : ℕ) : ℂ) *
            ((x.ascFactorial (b + (n + 1) - s) : ℕ) : ℂ)),
          sum_range_succ' (f := T (n + 1))]
      have hcomb : (∑ s ∈ range b, (-1 : ℂ) ^ (s + 1) *
            (((s + 1).factorial * b.choose (s + 1) * n.choose (s + 1) : ℕ) : ℂ) *
            ((x.ascFactorial (b + (n + 1) - (s + 1)) : ℕ) : ℂ)) +
          (∑ s ∈ range b, (-1 : ℂ) ^ (s + 1) *
            (((s + 1).factorial * b.choose (s + 1) * n.choose s : ℕ) : ℂ) *
            ((x.ascFactorial (b + (n + 1) - (s + 1)) : ℕ) : ℂ)) =
          ∑ s ∈ range b, T (n + 1) (s + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        simp only [T, Nat.choose_succ_succ]
        push_cast; ring
      have h0 : (-1 : ℂ) ^ 0 * (((0 : ℕ).factorial * b.choose 0 * n.choose 0 : ℕ) : ℂ) *
            ((x.ascFactorial (b + (n + 1) - 0) : ℕ) : ℂ) = T (n + 1) 0 := by simp [T]
      linear_combination hcomb + h0
  exact (hind d).trans (hsum_eq d).symm

private lemma factorial_sum_le_pow_mul_prod {j : ℕ} (d : Fin (j + 1) → ℕ) :
    (∑ i, d i).factorial ≤ (j + 1) ^ (∑ i, d i) * ∏ i, (d i).factorial := by
  have hnat : ∀ (s : Finset (Fin (j + 1))),
      (∑ i ∈ s, d i).factorial ≤ s.card ^ (∑ i ∈ s, d i) * ∏ i ∈ s, (d i).factorial := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi, card_insert_of_notMem hi]
      set S := ∑ k ∈ s, d k
      have hmul : (d i + S).factorial = (d i + S).choose (d i) * (d i).factorial * S.factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : d i ≤ d i + S)
        rw [show d i + S - d i = S by omega] at h; exact h.symm
      have hbin : (d i + S).choose (d i) * s.card ^ S ≤ (s.card + 1) ^ (d i + S) := by
        have h := Finset.single_le_sum
          (f := fun k => 1 ^ k * s.card ^ (d i + S - k) * (d i + S).choose k)
          (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (by omega : d i < d i + S + 1))
        have hpow : (s.card + 1) ^ (d i + S) =
            ∑ m ∈ range (d i + S + 1), 1 ^ m * s.card ^ (d i + S - m) * (d i + S).choose m := by
          rw [Nat.add_comm s.card 1, add_pow]
          simp only [Nat.cast_id]
        rw [← hpow] at h
        simpa [show d i + S - d i = S by omega, Nat.mul_comm] using h
      calc (d i + S).factorial
          = (d i + S).choose (d i) * (d i).factorial * S.factorial := hmul
      _ ≤ (d i + S).choose (d i) * (d i).factorial *
            (s.card ^ S * ∏ k ∈ s, (d k).factorial) := Nat.mul_le_mul_left _ ih
      _ = ((d i + S).choose (d i) * s.card ^ S) *
            ((d i).factorial * ∏ k ∈ s, (d k).factorial) := by ring
      _ ≤ (s.card + 1) ^ (d i + S) * ((d i).factorial * ∏ k ∈ s, (d k).factorial) :=
            Nat.mul_le_mul_right _ hbin
  simpa using hnat univ

/-- A geometric bound for the character coefficients. -/
theorem chiF_bound {j : ℕ} {ζ : ℂ} {M t : ℕ} (hρ : (j + 2 : ℝ) * ‖1 - ζ⁻¹‖ ≤ (8 : ℝ)⁻¹) :
    ∃ K : ℝ, ∀ d : Fin (j + 1) → ℕ, ‖chiF ζ M t d‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, d i) := by
  set θ : ℝ := 8 * (j + 1 : ℝ) * ‖1 - ζ⁻¹‖ with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    have hj : (j + 1 : ℝ) < (j + 2 : ℝ) := by linarith
    by_cases hv : ‖1 - ζ⁻¹‖ = 0
    · simp [hθdef, hv]
    · have hvp : 0 < ‖1 - ζ⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      calc θ = 8 * ((j + 1 : ℝ) * ‖1 - ζ⁻¹‖) := by rw [hθdef]; ring
      _ < 8 * ((j + 2 : ℝ) * ‖1 - ζ⁻¹‖) := by nlinarith
      _ ≤ 8 * (8 : ℝ)⁻¹ := by nlinarith
      _ = 1 := by norm_num
  refine ⟨((1 - θ)⁻¹) ^ M, fun d => ?_⟩
  have hK0 : 0 ≤ ((1 - θ)⁻¹) ^ M := by positivity
  unfold chiF
  split_ifs with hb
  · set C : ℕ := ∑ i, d i
    have hfac : (C.factorial : ℝ) ≤ (j + 1 : ℝ) ^ C * (∏ i, ((d i).factorial : ℝ)) := by
      exact_mod_cast factorial_sum_le_pow_mul_prod d
    have hprod_pos : (0 : ℝ) < ∏ i, ((d i).factorial : ℝ) :=
      prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (d i)
    have hCpos : (0 : ℝ) < (C.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos C
    have hinv_le : (∏ i, ((d i).factorial : ℝ))⁻¹ ≤ (j + 1 : ℝ) ^ C / (C.factorial : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hprod_pos hCpos, one_mul]
      exact hfac
    have hterm_le : θ ^ C * (M.ascFactorial C : ℝ) / (C.factorial : ℝ) ≤ ((1 - θ)⁻¹) ^ M := by
      have hnb := negBinom_both (θ : ℂ) (by simpa [Real.norm_of_nonneg hθ0] using hθ1) M
      have hsumR : HasSum (fun n : ℕ => θ ^ n * (M.ascFactorial n : ℝ) / (n.factorial : ℝ))
          (((1 - θ)⁻¹) ^ M) := by
        have hre := Complex.reCLM.hasSum hnb.1
        have h1 : ∀ n : ℕ, ((θ : ℂ) ^ n * ((M.ascFactorial n : ℕ) : ℂ) / (n.factorial : ℂ)).re =
            θ ^ n * (M.ascFactorial n : ℝ) / (n.factorial : ℝ) := fun n => by
          norm_cast
        have h2 : (((1 - (θ : ℂ))⁻¹) ^ M).re = ((1 - θ)⁻¹) ^ M := by norm_cast
        have hre' : HasSum (fun n : ℕ => ((θ : ℂ) ^ n * ((M.ascFactorial n : ℕ) : ℂ) / (n.factorial : ℂ)).re)
            ((((1 - (θ : ℂ))⁻¹) ^ M).re) := hre
        rw [h2] at hre'
        exact hre'.congr_fun fun n => (h1 n).symm
      exact le_hasSum hsumR C fun n _ => by positivity
    have hnorm : ‖(1 - ζ⁻¹) ^ C * ((M.ascFactorial C : ℕ) : ℂ) /
          ((∏ i, (d i).factorial : ℕ) : ℂ)‖ =
        ‖1 - ζ⁻¹‖ ^ C * (M.ascFactorial C : ℝ) * (∏ i, ((d i).factorial : ℝ))⁻¹ := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
        Nat.cast_prod, div_eq_mul_inv]
    rw [hnorm]
    have hmul : (8 : ℝ) ^ C * (‖1 - ζ⁻¹‖ ^ C * (M.ascFactorial C : ℝ) *
          (∏ i, ((d i).factorial : ℝ))⁻¹) ≤
        θ ^ C * (M.ascFactorial C : ℝ) / (C.factorial : ℝ) := by
      calc (8 : ℝ) ^ C * (‖1 - ζ⁻¹‖ ^ C * (M.ascFactorial C : ℝ) *
            (∏ i, ((d i).factorial : ℝ))⁻¹)
          ≤ (8 : ℝ) ^ C * (‖1 - ζ⁻¹‖ ^ C * (M.ascFactorial C : ℝ) *
            ((j + 1 : ℝ) ^ C / (C.factorial : ℝ))) := by gcongr
      _ = (8 * (j + 1 : ℝ) * ‖1 - ζ⁻¹‖) ^ C * (M.ascFactorial C : ℝ) / (C.factorial : ℝ) := by
            simp_rw [mul_pow]; ring
      _ = θ ^ C * (M.ascFactorial C : ℝ) / (C.factorial : ℝ) := rfl
    calc ‖1 - ζ⁻¹‖ ^ C * (M.ascFactorial C : ℝ) * (∏ i, ((d i).factorial : ℝ))⁻¹
        = ((8 : ℝ) ^ C * (‖1 - ζ⁻¹‖ ^ C * (M.ascFactorial C : ℝ) *
            (∏ i, ((d i).factorial : ℝ))⁻¹)) * ((8 : ℝ)⁻¹) ^ C := by
            rw [inv_pow]; field_simp
    _ ≤ ((1 - θ)⁻¹) ^ M * ((8 : ℝ)⁻¹) ^ C := by
          gcongr; exact hmul.trans hterm_le
  · rw [norm_zero]; positivity

/-- A geometric bound for the gap coefficients. -/
theorem gapF_bound {j : ℕ} {ξ : ℤ} {m : ℕ} (i : Fin (j + 1)) (hm : 0 < m) (hζ1 : zeta ξ m ≠ 1)
    (hρ : (j + 2 : ℝ) * ‖1 - (zeta ξ m)⁻¹‖ ≤ (8 : ℝ)⁻¹) :
    ∃ K : ℝ, ∀ d, ‖gapF ξ m i d‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ l, d l) := by
  obtain ⟨K1, hK1⟩ := chiF_bound (j := j) (ζ := zeta ξ m) (M := m) (t := i.1) hρ
  obtain ⟨K2, hK2⟩ := chiF_bound (j := j) (ζ := zeta ξ m) (M := m) (t := i.1 + 1) hρ
  have hden_pos : 0 < ‖(m : ℂ) * (1 - zeta ξ m)‖ := by
    rw [norm_pos_iff]
    exact mul_ne_zero (by exact_mod_cast hm.ne') (sub_ne_zero.mpr hζ1.symm)
  refine ⟨(max K1 0 + max K2 1) / ‖(m : ℂ) * (1 - zeta ξ m)‖, fun d => ?_⟩
  unfold gapF
  rw [norm_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have h1 : ‖chiF (zeta ξ m) m i.1 d‖ ≤ max K1 0 * ((8 : ℝ)⁻¹) ^ (∑ l, d l) :=
    (hK1 d).trans (by gcongr; exact le_max_left _ _)
  have h2 : ‖if i = Fin.last j then oneA j d else chiF (zeta ξ m) m (i.1 + 1) d‖ ≤
      max K2 1 * ((8 : ℝ)⁻¹) ^ (∑ l, d l) := by
    split_ifs
    · unfold oneA
      split_ifs with hd
      · subst hd; simp [le_max_right]
      · rw [norm_zero]; positivity
    · exact (hK2 d).trans (by gcongr; exact le_max_left _ _)
  calc ‖chiF (zeta ξ m) m i.1 d -
          (if i = Fin.last j then oneA j d else chiF (zeta ξ m) m (i.1 + 1) d)‖
      ≤ ‖chiF (zeta ξ m) m i.1 d‖ +
          ‖if i = Fin.last j then oneA j d else chiF (zeta ξ m) m (i.1 + 1) d‖ := norm_sub_le _ _
  _ ≤ max K1 0 * ((8 : ℝ)⁻¹) ^ (∑ l, d l) + max K2 1 * ((8 : ℝ)⁻¹) ^ (∑ l, d l) :=
        add_le_add h1 h2
  _ = (max K1 0 + max K2 1) * ((8 : ℝ)⁻¹) ^ (∑ l, d l) := by ring

private lemma sum_choose_mul_choose_le_two_pow (b d : ℕ) :
    ∑ s ∈ range (b + 1), b.choose s * d.choose s ≤ 2 ^ (b + d) := by
  have hd : ∀ s, d.choose s ≤ 2 ^ d := fun s => by
    by_cases h : s ≤ d
    · have hs := Finset.single_le_sum (f := fun k => d.choose k)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : s < d + 1))
      rwa [Nat.sum_range_choose] at hs
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  calc ∑ s ∈ range (b + 1), b.choose s * d.choose s
      ≤ ∑ s ∈ range (b + 1), b.choose s * 2 ^ d :=
        sum_le_sum fun s _ => Nat.mul_le_mul_left _ (hd s)
  _ = (∑ s ∈ range (b + 1), b.choose s) * 2 ^ d := (sum_mul _ _ _).symm
  _ = 2 ^ b * 2 ^ d := by rw [Nat.sum_range_choose]
  _ = 2 ^ (b + d) := (pow_add 2 b d).symm

private lemma eb_mul_eb {j : ℕ} {M : ℕ} (b d g : Fin (j + 1) → ℕ) (hM : M = ∑ i, (g i + 1)) :
    EB b g * EB d g =
      ∑ s ∈ Iic b, if s ≤ d then
        (-1 : ℂ) ^ (∑ l, s l) *
          ((∏ l, (s l).factorial * (b l).choose (s l) * (d l).choose (s l) : ℕ) : ℂ) *
          ((M.ascFactorial (∑ l, (b l + d l - s l)) : ℕ) : ℂ) /
            (((M.ascFactorial (∑ l, b l) * M.ascFactorial (∑ l, d l) : ℕ)) : ℂ) *
          EB (b + d - s) g
      else 0 := by
  have hMpos : 0 < M := by
    have hs : ∑ i : Fin (j + 1), (g i + 1) = ∑ i, g i + (j + 1) := by simp [Finset.sum_add_distrib]
    omega
  have hprod : ((∏ l, (g l + 1).ascFactorial (b l) : ℕ) : ℂ) *
        ((∏ l, (g l + 1).ascFactorial (d l) : ℕ) : ℂ) =
      ∑ s ∈ Iic b, if s ≤ d then
        (-1 : ℂ) ^ (∑ l, s l) *
          ((∏ l, (s l).factorial * (b l).choose (s l) * (d l).choose (s l) : ℕ) : ℂ) *
          ((∏ l, (g l + 1).ascFactorial (b l + d l - s l) : ℕ) : ℂ)
      else 0 := by
    rw [← Nat.cast_mul, ← prod_mul_distrib, Nat.cast_prod]
    conv_lhs =>
      arg 2; ext l
      rw [ascFactorial_mul_ascFactorial (g l + 1) (b l) (d l)]
    rw [Finset.prod_univ_sum]
    have hsub : ∑ s ∈ Fintype.piFinset (fun l => range (min (b l) (d l) + 1)),
        ∏ l, (-1 : ℂ) ^ s l * ((s l).factorial * (b l).choose (s l) * (d l).choose (s l) : ℕ) *
          ((g l + 1).ascFactorial (b l + d l - s l) : ℕ) =
      ∑ s ∈ Iic b, if s ≤ d then
        ∏ l, (-1 : ℂ) ^ s l * ((s l).factorial * (b l).choose (s l) * (d l).choose (s l) : ℕ) *
          ((g l + 1).ascFactorial (b l + d l - s l) : ℕ)
      else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext s
      simp only [Fintype.mem_piFinset, mem_range, mem_filter, mem_Iic, Pi.le_def]
      constructor
      · intro hs; exact ⟨fun l => by have := hs l; omega, fun l => by have := hs l; omega⟩
      · rintro ⟨h1, h2⟩ l; have := h1 l; have := h2 l; omega
    rw [hsub]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with hsd
    · rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, Nat.cast_prod, Nat.cast_prod]
    · rfl
  unfold EB
  rw [← hM, div_mul_div_comm, hprod, sum_div]
  refine sum_congr rfl fun s hs => ?_
  split_ifs with hsd
  · have hsb : ∀ l, s l ≤ b l := fun l => mem_Iic.mp hs l
    have hD1 : ((M.ascFactorial (∑ l, b l) : ℕ) : ℂ) ≠ 0 :=
      by exact_mod_cast (ascFactorial_pos_of_pos hMpos).ne'
    have hD2 : ((M.ascFactorial (∑ l, d l) : ℕ) : ℂ) ≠ 0 :=
      by exact_mod_cast (ascFactorial_pos_of_pos hMpos).ne'
    have hD3 : ((M.ascFactorial (∑ l, (b l + d l - s l)) : ℕ) : ℂ) ≠ 0 :=
      by exact_mod_cast (ascFactorial_pos_of_pos hMpos).ne'
    simp only [← hM, Pi.sub_apply, Pi.add_apply]
    push_cast at hD1 hD2 hD3 ⊢
    field_simp
  · simp

/-- Regrouping an absolutely convergent series along finite fibres. -/
private lemma hasSum_fib {E β γ ι : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : β → E} (hf : Summable f) (π : β → γ) (S : γ → Finset ι) (σ : γ → ι → β)
    (hσ : ∀ c, ∀ i ∈ S c, π (σ c i) = c) (hinj : ∀ c, Set.InjOn (σ c) (S c))
    (hsur : ∀ b, ∃ i ∈ S (π b), σ (π b) i = b) :
    HasSum (fun c => ∑ i ∈ S c, f (σ c i)) (∑' b, f b) := by
  classical
  refine (hf.hasSum.tsum_fiberwise π).congr_fun ?_
  intro c
  have h : π ⁻¹' {c} = ((S c).image (σ c) : Set β) := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_coe, mem_image]
    constructor
    · rintro rfl; exact hsur b
    · rintro ⟨i, hi, rfl⟩; exact hσ c i hi
  rw [h, Finset.tsum_subtype', sum_image (hinj c)]

/-- Absolutely summable coefficient arrays. -/
def SA {j : ℕ} (a : Arr j) : Prop := Summable fun b => ‖a b‖

private lemma SA.of_rate {j : ℕ} {a : Arr j} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * r ^ (∑ i, b i)) : SA a :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK ((summable_pi_geometric hr0 hr1).mul_left K)

private lemma SA.summable {j : ℕ} {a : Arr j} (h : SA a) (g : Fin (j + 1) → ℕ) :
    Summable fun b => a b * EB b g :=
  Summable.of_norm_bounded h fun b => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_EB_le_one b g)

private lemma SA.summable_norm {j : ℕ} {a : Arr j} (h : SA a) (g : Fin (j + 1) → ℕ) :
    Summable fun b => ‖a b * EB b g‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_EB_le_one b g)) h

private lemma ev_smul {j : ℕ} (a : Arr j) (c : ℂ) (g : Fin (j + 1) → ℕ) :
    ev (c • a) g = c * ev a g := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private lemma ev_add {j : ℕ} {a a' : Arr j} (h : SA a) (h' : SA a') (g : Fin (j + 1) → ℕ) :
    ev (a + a') g = ev a g + ev a' g := by
  simp only [ev, Pi.add_apply, add_mul]
  exact (h.summable g).tsum_add (h'.summable g)

private lemma ev_sum {ι : Type*} {j : ℕ} (t : Finset ι) {A : ι → Arr j} (h : ∀ i, SA (A i))
    (g : Fin (j + 1) → ℕ) : ev (∑ i ∈ t, A i) g = ∑ i ∈ t, ev (A i) g := by
  simp only [ev, Finset.sum_apply, sum_mul]
  exact Summable.tsum_finsetSum fun i _ => (h i).summable g

private lemma SA.smul {j : ℕ} {a : Arr j} (h : SA a) (c : ℂ) : SA (c • a) := by
  unfold SA at h ⊢
  simpa only [Pi.smul_apply, norm_smul] using h.mul_left ‖c‖

private lemma SA.sum {ι : Type*} {j : ℕ} (t : Finset ι) {A : ι → Arr j} (h : ∀ i, SA (A i)) :
    SA (∑ i ∈ t, A i) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
    (summable_sum fun i _ => h i : Summable fun b => ∑ i ∈ t, ‖A i b‖)
  rw [Finset.sum_apply]; exact norm_sum_le _ _

section Product

variable {j : ℕ}

private instance : OrderedSub (Fin (j + 1) → ℕ) :=
  ⟨fun a b c => by simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply, tsub_le_iff_right]⟩

local notation "V" => (Fin (j + 1) → ℕ)

/-- The terms of a product, indexed by `(u, s, v)` with exponents `u + s`, `s + v`, `u + s + v`. -/
private noncomputable def tau (M : ℕ) (a a' : Arr j) (x : V × V × V) : ℂ :=
  a (x.1 + x.2.1) * a' (x.2.1 + x.2.2) * wt M (x.1 + x.2.1 + x.2.2) x.1 x.2.1

private lemma norm_tau_le {M : ℕ} (hM : 1 ≤ M) {a a' : Arr j} {K1 K2 : ℝ} (hK10 : 0 ≤ K1)
    (hK20 : 0 ≤ K2) (hK1 : ∀ b, ‖a b‖ ≤ K1 * ((8 : ℝ)⁻¹) ^ (∑ i, b i))
    (hK2 : ∀ b, ‖a' b‖ ≤ K2 * ((8 : ℝ)⁻¹) ^ (∑ i, b i)) (u s v : V) :
    ‖tau M a a' (u, s, v)‖ ≤ K1 * K2 * (((2 : ℝ)⁻¹) ^ (∑ i, u i) *
      (((2 : ℝ)⁻¹) ^ (∑ i, s i) * ((2 : ℝ)⁻¹) ^ (∑ i, v i))) := by
  have hw : ‖wt M (u + s + v) u s‖ ≤ 4 ^ (∑ l, (u l + s l) + ∑ l, (s l + v l)) := by
    have hle : u + s ≤ u + s + v := fun l => Nat.le_add_right _ _
    have h := norm_wt_le hM (u + s + v) u s hle
    have he : ∑ l, ((u + s + v) l - u l) = ∑ l, (s l + v l) :=
      sum_congr rfl fun l _ => by simp only [Pi.add_apply]; omega
    rw [he] at h
    refine (le_mul_of_one_le_right (norm_nonneg _) ?_).trans h
    split_ifs
    · exact le_rfl
    · exact_mod_cast hM
  have e1 : ‖a (u + s)‖ ≤ K1 * ((8 : ℝ)⁻¹) ^ (∑ i, (u i + s i)) := hK1 (u + s)
  have e2 : ‖a' (s + v)‖ ≤ K2 * ((8 : ℝ)⁻¹) ^ (∑ i, (s i + v i)) := hK2 (s + v)
  have e0 : ‖tau M a a' (u, s, v)‖ = ‖a (u + s)‖ * ‖a' (s + v)‖ * ‖wt M (u + s + v) u s‖ := by
    simp only [tau, norm_mul]
  rw [e0]
  have hX : ∑ l, (u l + s l) = ∑ l, u l + ∑ l, s l := sum_add_distrib
  have hY : ∑ l, (s l + v l) = ∑ l, s l + ∑ l, v l := sum_add_distrib
  rw [hX] at e1 hw
  rw [hY] at e2 hw
  generalize ∑ l, u l = A at *
  generalize ∑ l, s l = B at *
  generalize ∑ l, v l = D at *
  generalize ‖a (u + s)‖ = x at *
  have hy : 0 ≤ ‖a' (s + v)‖ := norm_nonneg _
  generalize ‖a' (s + v)‖ = y at *
  have hz : 0 ≤ ‖wt M (u + s + v) u s‖ := norm_nonneg _
  generalize ‖wt M (u + s + v) u s‖ = z at *
  calc x * y * z ≤ (K1 * ((8 : ℝ)⁻¹) ^ (A + B)) * (K2 * ((8 : ℝ)⁻¹) ^ (B + D)) *
        4 ^ (A + B + (B + D)) := by
        refine mul_le_mul (mul_le_mul e1 e2 hy ?_) hw hz ?_ <;> positivity
    _ = K1 * K2 * ((2 : ℝ)⁻¹) ^ (A + B + (B + D)) := by
        rw [show (2 : ℝ)⁻¹ = 8⁻¹ * 4 by norm_num, mul_pow, pow_add (8 : ℝ)⁻¹ (A + B)]; ring
    _ ≤ K1 * K2 * ((2 : ℝ)⁻¹) ^ (A + (B + D)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (mul_nonneg hK10 hK20)
    _ = _ := by rw [pow_add, pow_add]

private lemma tau_summable {M : ℕ} (hM : 1 ≤ M) {a a' : Arr j}
    (h1 : ∃ K, ∀ b, ‖a b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i))
    (h2 : ∃ K, ∀ b, ‖a' b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i)) :
    Summable fun x => ‖tau M a a' x‖ := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  have hg : Summable fun b : V => ((2 : ℝ)⁻¹) ^ (∑ i, b i) :=
    summable_pi_geometric (by norm_num) (by norm_num)
  have h0 : ∀ b : V, 0 ≤ ((2 : ℝ)⁻¹) ^ (∑ i, b i) := fun b => by positivity
  have hg2 := hg.mul_of_nonneg hg h0 h0
  have hg3 := hg.mul_of_nonneg hg2 h0 fun x => mul_nonneg (h0 _) (h0 _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    (hg3.mul_left (max K1 0 * max K2 0))
  exact norm_tau_le hM (le_max_right K1 0) (le_max_right K2 0)
    (fun b => (hK1 b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun b => (hK2 b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    x.1 x.2.1 x.2.2

private lemma pair_mem {u s v : V} : (u, s) ∈ (Iic (u + s + v) ×ˢ Iic (u + s + v)).filter
    (fun p : V × V => p.1 + p.2 ≤ u + s + v) := by
  simp only [mem_filter, mem_product, mem_Iic, Pi.le_def, Pi.add_apply]
  exact ⟨⟨fun l => by omega, fun l => by omega⟩, fun l => by omega⟩

private lemma mulF_hasSum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : V × V × V → E} (hf : Summable f) :
    HasSum (fun e : V => ∑ p ∈ (Iic e ×ˢ Iic e).filter (fun p : V × V => p.1 + p.2 ≤ e),
      f (p.1, p.2, e - (p.1 + p.2))) (∑' x, f x) := by
  refine hasSum_fib hf (fun x => x.1 + x.2.1 + x.2.2)
    (fun e => (Iic e ×ˢ Iic e).filter (fun p : V × V => p.1 + p.2 ≤ e))
    (fun e p => (p.1, p.2, e - (p.1 + p.2))) (fun e p hp => ?_) (fun e p _ p' _ h => ?_) fun x => ?_
  · have := (mem_filter.mp hp).2
    exact add_tsub_cancel_of_le this
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · obtain ⟨u, s, v⟩ := x
    exact ⟨(u, s), pair_mem, by simp⟩

private lemma mulF_eq_tau (M : ℕ) (a a' : Arr j) (e : V) :
    mulF M a a' e = ∑ p ∈ (Iic e ×ˢ Iic e).filter (fun p : V × V => p.1 + p.2 ≤ e),
      tau M a a' (p.1, p.2, e - (p.1 + p.2)) := by
  rw [mulF_eq, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with h
  · have h1 : p.1 + p.2 + (e - (p.1 + p.2)) = e := add_tsub_cancel_of_le h
    have h2 : p.2 + (e - (p.1 + p.2)) = e - p.1 := by
      funext l; have := h l; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
    simp only [tau, h1, h2]
  · rfl

private lemma SA_mulF {M : ℕ} (hM : 1 ≤ M) {a a' : Arr j}
    (h1 : ∃ K, ∀ b, ‖a b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i))
    (h2 : ∃ K, ∀ b, ‖a' b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i)) : SA (mulF M a a') := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    (mulF_hasSum (tau_summable hM h1 h2)).summable
  rw [mulF_eq_tau]
  exact norm_sum_le _ _

/-- The terms of a product with the basis functions. -/
private noncomputable def tauE (M : ℕ) (a a' : Arr j) (g : V) (x : V × V × V) : ℂ :=
  tau M a a' x * EB (x.1 + x.2.1 + x.2.2) g

private lemma tauE_fibre {M : ℕ} (a a' : Arr j) (g : V) (hM : M = ∑ i, (g i + 1)) (b d : V) :
    a b * EB b g * (a' d * EB d g) =
      ∑ s ∈ (Iic b).filter (· ≤ d), tauE M a a' g (b - s, s, d - s) := by
  rw [mul_mul_mul_comm, eb_mul_eb b d g hM, ← sum_filter, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hb : s ≤ b := mem_Iic.mp (mem_filter.mp hs).1
  have hd : s ≤ d := (mem_filter.mp hs).2
  have e1 : b - s + s = b := tsub_add_cancel_of_le hb
  have e2 : s + (d - s) = d := add_tsub_cancel_of_le hd
  have e3 : b + (d - s) = b + d - s := (add_tsub_assoc_of_le hd b).symm
  have e4 : ∀ l, (b - s) l + s l = b l := fun l => congrFun e1 l
  have e5 : ∀ l, b l + d l - s l - (b - s) l = d l := fun l => by
    have h1 : s l ≤ b l := hb l
    have h2 : s l ≤ d l := hd l
    simp only [Pi.add_apply, Pi.sub_apply]; omega
  have e6 : ∀ l, (b + d - s) l = b l + d l - s l := fun _ => rfl
  simp only [tauE, tau, e1, e2, e3, wt, e4, e5, e6]
  ring

private lemma tauE_summable {M : ℕ} (hM : 1 ≤ M) {a a' : Arr j}
    (h1 : ∃ K, ∀ b, ‖a b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i))
    (h2 : ∃ K, ∀ b, ‖a' b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i)) (g : V) :
    Summable (tauE M a a' g) :=
  Summable.of_norm_bounded (tau_summable hM h1 h2) fun x => by
    rw [tauE, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_EB_le_one _ g)

private lemma ev_mulF_eq_tsum {M : ℕ} {a a' : Arr j} {g : V} (hfs : Summable (tauE M a a' g)) :
    ev (mulF M a a') g = ∑' x, tauE M a a' g x := by
  rw [← (mulF_hasSum hfs).tsum_eq, ev]
  refine tsum_congr fun e => ?_
  rw [mulF_eq_tau, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have h3 : p.1 + p.2 + (e - (p.1 + p.2)) = e := add_tsub_cancel_of_le (mem_filter.mp hp).2
  simp only [tauE, h3]

private lemma tauE_hasSum {M : ℕ} {a a' : Arr j} {g : V} (hM : M = ∑ i, (g i + 1))
    (hfs : Summable (tauE M a a' g)) :
    HasSum (fun c : V × V => a c.1 * EB c.1 g * (a' c.2 * EB c.2 g)) (∑' x, tauE M a a' g x) := by
  have h := hasSum_fib hfs (fun x => (x.1 + x.2.1, x.2.1 + x.2.2))
    (fun c : V × V => (Iic c.1).filter (· ≤ c.2)) (fun c s => (c.1 - s, s, c.2 - s))
    (fun c s hs => ?_) (fun c s _ s' _ h => ?_) fun x => ?_
  · have he : (fun c : V × V => a c.1 * EB c.1 g * (a' c.2 * EB c.2 g)) =
        fun c : V × V => ∑ s ∈ (Iic c.1).filter (· ≤ c.2), tauE M a a' g (c.1 - s, s, c.2 - s) :=
      funext fun c => tauE_fibre a a' g hM c.1 c.2
    rw [he]; exact h
  · obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact Prod.ext (tsub_add_cancel_of_le (mem_Iic.mp hs1)) (add_tsub_cancel_of_le hs2)
  · simp only [Prod.mk.injEq] at h; exact h.2.1
  · obtain ⟨u, s, v⟩ := x
    refine ⟨s, ?_, by simp⟩
    simp only [mem_filter, mem_Iic, Pi.le_def, Pi.add_apply]
    exact ⟨fun l => by omega, fun l => by omega⟩

/-- Evaluation of the product coefficients is the product of the evaluations. -/
theorem ev_mulF {M : ℕ} {a a' : Arr j}
    (h1 : ∃ K, ∀ b, ‖a b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i))
    (h2 : ∃ K, ∀ b, ‖a' b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i)) (g : V) (hM : M = ∑ i, (g i + 1)) :
    ev (mulF M a a') g = ev a g * ev a' g := by
  have hM1 : 1 ≤ M := by rw [hM, sum_add_distrib]; simp; omega
  have hfs := tauE_summable hM1 h1 h2 g
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  have hs1 := (SA.of_rate (by norm_num) (by norm_num) K1 hK1).summable_norm g
  have hs2 := (SA.of_rate (by norm_num) (by norm_num) K2 hK2).summable_norm g
  rw [ev_mulF_eq_tsum hfs, ev, ev, ← (tauE_hasSum hM hfs).tsum_eq]
  exact (tsum_mul_tsum_of_summable_norm hs1 hs2).symm

end Product

private lemma ascFactorial_succ_eq_sum (x b : ℕ) :
    ((x + 1).ascFactorial b : ℂ) =
      ∑ e ∈ range (b + 1), ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
        ((x.ascFactorial e : ℕ) : ℂ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.ascFactorial_succ, Nat.cast_mul, ih, mul_sum]
    have hsplit : ∀ e ∈ range (b + 1),
        ((x + 1 + b : ℕ) : ℂ) * (((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
          ((x.ascFactorial e : ℕ) : ℂ)) =
        ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) * ((x.ascFactorial (e + 1) : ℕ) : ℂ) +
        ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) * ((b + 1 - e : ℕ) : ℂ) *
          ((x.ascFactorial e : ℕ) : ℂ) := by
      intro e he
      have heb : e ≤ b := Nat.lt_succ_iff.mp (mem_range.mp he)
      rw [Nat.ascFactorial_succ]
      have hc : ((x + 1 + b : ℕ) : ℂ) = ((x + e : ℕ) : ℂ) + ((b + 1 - e : ℕ) : ℂ) := by
        have : x + 1 + b = (x + e) + (b + 1 - e) := by omega
        exact_mod_cast this
      rw [hc]; push_cast; ring
    rw [sum_congr rfl hsplit, sum_add_distrib,
      sum_range_succ (f := fun e => ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
        ((x.ascFactorial (e + 1) : ℕ) : ℂ)),
      sum_range_succ' (f := fun e => ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
        ((b + 1 - e : ℕ) : ℂ) * ((x.ascFactorial e : ℕ) : ℂ)),
      sum_range_succ (f := fun e => (((b + 1).factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
        ((x.ascFactorial e : ℕ) : ℂ)),
      sum_range_succ' (f := fun e => (((b + 1).factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
        ((x.ascFactorial e : ℕ) : ℂ))]
    have hcomb : (∑ e ∈ range b, ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
          ((x.ascFactorial (e + 1) : ℕ) : ℂ)) +
        (∑ e ∈ range b, ((b.factorial : ℕ) : ℂ) / (((e + 1).factorial : ℕ) : ℂ) *
          ((b + 1 - (e + 1) : ℕ) : ℂ) * ((x.ascFactorial (e + 1) : ℕ) : ℂ)) =
        ∑ e ∈ range b, (((b + 1).factorial : ℕ) : ℂ) / (((e + 1).factorial : ℕ) : ℂ) *
          ((x.ascFactorial (e + 1) : ℕ) : ℂ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      have heb : e < b := mem_range.mp he
      have he0 : (e.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e
      have he1 : ((e + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
      have hsub : ((b + 1 - (e + 1) : ℕ) : ℂ) = (b : ℂ) - (e : ℂ) := by
        rw [show b + 1 - (e + 1) = b - e by omega, Nat.cast_sub heb.le]
      rw [Nat.factorial_succ e, Nat.factorial_succ b, hsub]
      push_cast; field_simp; ring
    have htop : ((b.factorial : ℕ) : ℂ) / ((b.factorial : ℕ) : ℂ) =
        (((b + 1).factorial : ℕ) : ℂ) / (((b + 1).factorial : ℕ) : ℂ) := by
      rw [div_self (by exact_mod_cast Nat.factorial_ne_zero b),
        div_self (by exact_mod_cast Nat.factorial_ne_zero (b + 1))]
    have hbot : ((b.factorial : ℕ) : ℂ) / (((0 : ℕ).factorial : ℕ) : ℂ) * ((b + 1 - 0 : ℕ) : ℂ) =
        (((b + 1).factorial : ℕ) : ℂ) / (((0 : ℕ).factorial : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; simp [mul_comm]
    linear_combination hcomb + htop * ((x.ascFactorial (b + 1) : ℕ) : ℂ) +
      hbot * ((x.ascFactorial 0 : ℕ) : ℂ)

/-- The difference of ascending factorials at consecutive bases. -/
theorem ascFactorial_succ_sub (x b : ℕ) :
    ((x + 1).ascFactorial b : ℂ) - (x.ascFactorial b : ℂ) =
      ∑ e ∈ range b, ((b.factorial : ℕ) : ℂ) / ((e.factorial : ℕ) : ℂ) *
        ((x.ascFactorial e : ℕ) : ℂ) := by
  rw [ascFactorial_succ_eq_sum, sum_range_succ,
    div_self (by exact_mod_cast Nat.factorial_ne_zero b), one_mul, add_sub_cancel_right]

private lemma prod_update_sdiff {j : ℕ} (i : Fin (j + 1)) (b : Fin (j + 1) → ℕ) (t : ℕ)
    (F : Fin (j + 1) → ℕ → ℕ) :
    ∏ l, F l (Function.update b i t l) = F i t * ∏ l ∈ univ \ {i}, F l (b l) := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (by simpa using hl)]

private lemma sum_update_sdiff {j : ℕ} (i : Fin (j + 1)) (b : Fin (j + 1) → ℕ) (t : ℕ) :
    ∑ l, Function.update b i t l = t + ∑ l ∈ univ \ {i}, b l := by
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i), Function.update_self]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (by simpa using hl)]

/-- The coefficient of the difference operator. -/
private noncomputable def gam (m ei E t : ℕ) : ℂ :=
  ((m * (ei + 1 + t) * ((ei + t).factorial * m.ascFactorial E) : ℕ) : ℂ) /
    ((ei.factorial * (m + 1).ascFactorial (E + 1 + t) : ℕ) : ℂ)

private lemma derF_term_le {j : ℕ} {m : ℕ} (i : Fin (j + 1)) {a : Arr j} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ b, ‖a b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ l, b l)) (e : Fin (j + 1) → ℕ) (t : ℕ) :
    ‖a (Function.update e i (e i + 1 + t)) * gam m (e i) (∑ l, e l) t‖ ≤
      K * (((128 : ℝ)⁻¹) ^ (∑ l, e l) * ((128 : ℝ)⁻¹) ^ t) := by
  have hle : e i ≤ ∑ l, e l := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h1 : ‖gam m (e i) (∑ l, e l) t‖ ≤ (e i + 1 + t : ℝ) := by
    rw [gam, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact derF_coeff_le m (e i) _ t hle
  have hs : ∑ l, Function.update e i (e i + 1 + t) l = ∑ l, e l + (1 + t) := by
    rw [sum_update_sdiff, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) e]; omega
  have h2 : (e i + 1 + t : ℝ) ≤ 2 ^ (∑ l, e l + (1 + t)) := by
    calc (e i + 1 + t : ℝ) ≤ ((∑ l, e l + (1 + t) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : e i + 1 + t ≤ ∑ l, e l + (1 + t))
      _ ≤ _ := by exact_mod_cast nat_le_two_pow _
  have h3 := hK (Function.update e i (e i + 1 + t))
  rw [hs] at h3
  rw [norm_mul]
  calc _ ≤ (K * ((256 : ℝ)⁻¹) ^ (∑ l, e l + (1 + t))) * 2 ^ (∑ l, e l + (1 + t)) := by
        gcongr; exact h1.trans h2
    _ = K * ((128 : ℝ)⁻¹) ^ (∑ l, e l + (1 + t)) := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ K * ((128 : ℝ)⁻¹) ^ (∑ l, e l + t) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_) hK0
        omega
    _ = _ := by rw [pow_add]

/-- A geometric bound for the difference coefficients. -/
theorem derF_bound {j : ℕ} {m : ℕ} (i : Fin (j + 1)) {a : Arr j} (K : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ l, b l)) :
    ∃ K' : ℝ, ∀ e, ‖derF m i a e‖ ≤ K' * ((8 : ℝ)⁻¹) ^ (∑ l, e l) := by
  have hK' : ∀ b, ‖a b‖ ≤ max K 0 * ((256 : ℝ)⁻¹) ^ (∑ l, b l) := fun b =>
    (hK b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hg : HasSum (fun t : ℕ => ((128 : ℝ)⁻¹) ^ t) (1 - (128 : ℝ)⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨max K 0 * (1 - (128 : ℝ)⁻¹)⁻¹, fun e => ?_⟩
  have h := tsum_of_norm_bounded ((hg.mul_left (((128 : ℝ)⁻¹) ^ (∑ l, e l))).mul_left (max K 0))
    fun t => derF_term_le (m := m) i (le_max_right K 0) hK' e t
  refine h.trans ?_
  have hp : ((128 : ℝ)⁻¹) ^ (∑ l, e l) ≤ ((8 : ℝ)⁻¹) ^ (∑ l, e l) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc _ ≤ max K 0 * (((8 : ℝ)⁻¹) ^ (∑ l, e l) * (1 - (128 : ℝ)⁻¹)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by norm_num)) (le_max_right _ _)
    _ = _ := by ring

private lemma eb_diff {j : ℕ} {m : ℕ} (i : Fin (j + 1)) (b g : Fin (j + 1) → ℕ)
    (hm : m = ∑ l, (g l + 1)) :
    (m : ℂ) * (EBm (m + 1) b (Function.update g i (g i + 1)) - EBm (m + 1) b g) =
      ∑ t ∈ range (b i), gam m t (∑ l, Function.update b i t l) (b i - 1 - t) *
        EB (Function.update b i t) g := by
  have hm1 : 0 < m := by rw [hm, sum_add_distrib]; simp
  set P : ℕ := ∏ l ∈ univ \ {i}, (g l + 1).ascFactorial (b l) with hP
  have hg1 : ∏ l, (Function.update g i (g i + 1) l + 1).ascFactorial (b l) =
      (g i + 1 + 1).ascFactorial (b i) * P := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), Function.update_self]
    congr 1
    refine prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (by simpa using hl)]
  have hg2 : ∏ l, (g l + 1).ascFactorial (b l) = (g i + 1).ascFactorial (b i) * P :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) _
  have hB : ∑ l, b l = b i + ∑ l ∈ univ \ {i}, b l :=
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) b
  have hd0 : (((m + 1).ascFactorial (∑ l, b l) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (ascFactorial_pos_of_pos (Nat.succ_pos m)).ne'
  have hsub := ascFactorial_succ_sub (g i + 1) (b i)
  unfold EBm
  rw [hg1, hg2, div_sub_div_same, Nat.cast_mul, Nat.cast_mul, ← sub_mul, hsub, sum_mul, sum_div,
    mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htb := mem_range.mp ht
  have h1 : t + 1 + (b i - 1 - t) = b i := by omega
  have h2 : (t + (b i - 1 - t)).factorial * b i = (b i).factorial := by
    rw [show t + (b i - 1 - t) = b i - 1 by omega, mul_comm]
    exact Nat.mul_factorial_pred (by omega)
  have h3 : ∑ l, Function.update b i t l + 1 + (b i - 1 - t) = ∑ l, b l := by
    rw [sum_update_sdiff, hB]; omega
  have hd1 : ((m.ascFactorial (∑ l, Function.update b i t l) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (ascFactorial_pos_of_pos hm1).ne'
  have hd2 : ((t.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  rw [gam, EB, prod_update_sdiff i b t fun l x => (g l + 1).ascFactorial x, ← hm, h1, h3, ← h2, ← hP]
  push_cast at hd0 hd1 hd2 ⊢
  field_simp

/-- Evaluation of the difference coefficients. -/
theorem ev_derF {j : ℕ} {m : ℕ} (i : Fin (j + 1)) {a : Arr j} (K : ℝ)
    (hK : ∀ b, ‖a b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ l, b l)) (g : Fin (j + 1) → ℕ)
    (hm : m = ∑ l, (g l + 1)) :
    ev (derF m i a) g = ∑' b, a b * ((m : ℂ) *
      (EBm (m + 1) b (Function.update g i (g i + 1)) - EBm (m + 1) b g)) := by
  have hK' : ∀ b, ‖a b‖ ≤ max K 0 * ((256 : ℝ)⁻¹) ^ (∑ l, b l) := fun b =>
    (hK b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set f : (Fin (j + 1) → ℕ) × ℕ → ℂ := fun x =>
    a (Function.update x.1 i (x.1 i + 1 + x.2)) * gam m (x.1 i) (∑ l, x.1 l) x.2 * EB x.1 g with hf
  have hgs : Summable fun x : (Fin (j + 1) → ℕ) × ℕ =>
      ((128 : ℝ)⁻¹) ^ (∑ l, x.1 l) * ((128 : ℝ)⁻¹) ^ x.2 :=
    (summable_pi_geometric (by norm_num) (by norm_num)).mul_of_nonneg
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun _ => by positivity) fun _ => by positivity
  have hfs : Summable f := by
    refine Summable.of_norm_bounded (hgs.mul_left (max K 0)) fun x => ?_
    rw [hf, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_EB_le_one _ g)).trans
      (derF_term_le i (le_max_right K 0) hK' x.1 x.2)
  have hL : ev (derF m i a) g = ∑' x, f x := by
    rw [hfs.tsum_prod, ev]
    refine tsum_congr fun e => ?_
    simp only [hf]
    rw [tsum_mul_right]; rfl
  rw [hL]
  have h := hasSum_fib hfs (fun x => Function.update x.1 i (x.1 i + 1 + x.2))
    (fun b => range (b i)) (fun b t => (Function.update b i t, b i - 1 - t))
    (fun b t ht => ?_) (fun b t _ t' _ h => ?_) fun x => ?_
  · rw [← h.tsum_eq]
    refine tsum_congr fun b => ?_
    rw [eb_diff i b g hm, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have h1 : t + 1 + (b i - 1 - t) = b i := by have := mem_range.mp ht; omega
    simp only [hf, Function.update_self, Function.update_idem, h1, Function.update_eq_self]
    ring
  · have h1 : t + 1 + (b i - 1 - t) = b i := by have := mem_range.mp ht; omega
    simp only [Function.update_self, Function.update_idem, h1, Function.update_eq_self]
  · simpa using congrFun (Prod.mk.inj h).1 i
  · obtain ⟨e, t⟩ := x
    refine ⟨e i, by simp; omega, ?_⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    exact Prod.ext rfl (by simp only; omega)

private lemma split_apply_same {j : ℕ} (i : Fin (j + 1)) (x y : ℕ) (e : Fin (j + 1) → ℕ) :
    split i x y e i.castSucc = x := by simp [split]

private lemma split_apply_succAbove {j : ℕ} (i : Fin (j + 1)) (x y : ℕ) (e : Fin (j + 1) → ℕ)
    (k : Fin (j + 1)) : split i x y e (i.castSucc.succAbove k) = Function.update e i y k := by
  simp [split]

/-- The merged exponent vector. -/
private def mrg {j : ℕ} (i : Fin (j + 1)) (b : Fin (j + 2) → ℕ) : Fin (j + 1) → ℕ :=
  Function.update (fun k => b (i.castSucc.succAbove k)) i
    (b i.castSucc + b (i.castSucc.succAbove i) + 1)

private lemma split_self {j : ℕ} (i : Fin (j + 1)) (b : Fin (j + 2) → ℕ) (z : ℕ) :
    split i (b i.castSucc) (b (i.castSucc.succAbove i))
      (Function.update (fun k => b (i.castSucc.succAbove k)) i z) = b := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove i.castSucc l with rfl | ⟨k, rfl⟩
  · rw [split_apply_same]
  · rw [split_apply_succAbove, Function.update_idem]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

private lemma insG_hasSum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {j : ℕ}
    (i : Fin (j + 1)) {f : (Fin (j + 2) → ℕ) → E} (hf : Summable f) :
    HasSum (fun e : Fin (j + 1) → ℕ => ∑ p ∈ if e i = 0 then ∅ else antidiagonal (e i - 1),
      f (split i p.1 p.2 e)) (∑' b, f b) := by
  refine hasSum_fib hf (mrg i) (fun e => if e i = 0 then ∅ else antidiagonal (e i - 1))
    (fun e p => split i p.1 p.2 e) (fun e p hp => ?_) (fun e p _ p' _ h => ?_) fun b => ?_
  · split_ifs at hp with h0
    · simp at hp
    · have hp' := mem_antidiagonal.mp hp
      unfold mrg
      simp only [split_apply_same, split_apply_succAbove, Function.update_self]
      funext k
      by_cases hk : k = i
      · subst hk; simp; omega
      · simp [hk]
  · have h1 := congrFun h i.castSucc
    have h2 := congrFun h (i.castSucc.succAbove i)
    simp only [split_apply_same, split_apply_succAbove, Function.update_self] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(b i.castSucc, b (i.castSucc.succAbove i)), ?_, split_self i b _⟩
    simp [mrg]

private lemma SA_insG {j : ℕ} (i : Fin (j + 1)) {a : Arr (j + 1)} (h : SA a) : SA (insG i a) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    (insG_hasSum i h).summable
  unfold insG
  split_ifs with h0
  · simp
  · refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
      div_le_one (by exact_mod_cast Nat.factorial_pos _)]
    have hp' := mem_antidiagonal.mp hp
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add p.1 p.2)).trans
      (Nat.factorial_le (by omega : p.1 + p.2 ≤ e i))

/-- Evaluation of the integrated coefficients is the average over the splits of the gap. -/
theorem ev_insG {j : ℕ} (i : Fin (j + 1)) {a : Arr (j + 1)} (h : SA a) (g : Fin (j + 1) → ℕ) :
    ((∑ l, (g l + 1) : ℕ) : ℂ) * ev (insG i a) g =
      ∑ a₀ ∈ range (g i + 1), ev a (split i a₀ (g i - a₀) g) := by
  have h1 : ∑ a₀ ∈ range (g i + 1), ev a (split i a₀ (g i - a₀) g) =
      ∑' b, ∑ a₀ ∈ range (g i + 1), a b * EB b (split i a₀ (g i - a₀) g) := by
    unfold ev
    exact (Summable.tsum_finsetSum fun a₀ _ => h.summable _).symm
  set f : (Fin (j + 2) → ℕ) → ℂ := fun b =>
    ∑ a₀ ∈ range (g i + 1), a b * EB b (split i a₀ (g i - a₀) g) with hf
  have hfs : Summable f := summable_sum fun a₀ _ => h.summable _
  rw [h1, ← (insG_hasSum i hfs).tsum_eq, ev, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  unfold insG
  split_ifs with h0
  · simp
  · rw [sum_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.mp hp
    have h2 : p.1 + p.2 + 1 = e i := by omega
    simp only [hf]
    rw [← mul_sum, eb_split_sum, h2, Function.update_eq_self]
    ring

/-- The root of unity has order dividing `m`. -/
theorem zeta_pow_self_eq {ξ : ℤ} {m : ℕ} (hm : 0 < m) : (zeta ξ m) ^ m = 1 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [zeta, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (-(2 * Real.pi * Complex.I * ξ) / m) = ((-ξ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- The root of unity is nontrivial when the frequency is smaller than the order. -/
theorem zeta_ne_one {ξ : ℤ} (hξ : ξ ≠ 0) {m : ℕ} (hm : ξ.natAbs < m) : zeta ξ m ≠ 1 := by
  intro h
  rw [zeta, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm0 : 0 < m := by omega
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have heq : (-(ξ : ℂ)) = (n : ℂ) * (m : ℂ) := by
    have h1 : (-(ξ : ℂ) / m) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hn]; ring
    have h2 : -(ξ : ℂ) / m = (n : ℂ) := mul_right_cancel₀ hpi h1
    exact (div_eq_iff hmC).mp h2
  have hint : -ξ = n * m := by exact_mod_cast heq
  have hdvd : (m : ℤ) ∣ ξ := ⟨-n, by linarith⟩
  have hnat : m ∣ ξ.natAbs := Int.natCast_dvd.mp hdvd
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hξ) hnat) (by omega)

/-- The sum of the powers of the root of unity vanishes. -/
theorem sum_zeta_pow_eq_zero {ξ : ℤ} (hξ : ξ ≠ 0) {m : ℕ} (hm0 : 0 < m) (hm : ξ.natAbs < m) :
    ∑ l ∈ range m, (zeta ξ m) ^ l = 0 := by
  rw [geom_sum_eq (zeta_ne_one hξ hm), zeta_pow_self_eq hm0, sub_self, zero_div]

/-- The total width below a cutoff in a split state. -/
theorem belowT_split {j : ℕ} (i : Fin (j + 1)) (a : ℕ) (g : Fin (j + 1) → ℕ) :
    (∑ l ∈ univ.filter (fun l : Fin (j + 2) => l.1 < i.1 + 1), ((split i a (g i - a) g) l + 1)) =
      below g i + (a + 1) := by
  have hpart : univ.filter (fun l : Fin (j + 2) => l.1 < i.1 + 1) =
      insert i.castSucc ((univ.filter (fun k : Fin (j + 1) => k < i)).map
        ⟨i.castSucc.succAbove, i.castSucc.succAbove_right_injective⟩) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hl
      by_cases heq : l = i.castSucc
      · exact Or.inl heq
      · right
        have hlt : l.1 < i.1 := by
          have : l.1 ≠ i.1 := fun h => heq (Fin.ext h)
          omega
        refine ⟨⟨l.1, by omega⟩, by simp [Fin.lt_def, hlt], ?_⟩
        apply Fin.ext
        have hcs : Fin.castSucc (⟨l.1, by omega⟩ : Fin (j + 1)) < i.castSucc := by
          simp [Fin.lt_def, hlt]
        rw [Fin.succAbove_of_castSucc_lt _ _ hcs]; rfl
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · simp
      · have hcs : k.castSucc < i.castSucc := Fin.mk_lt_mk.mpr hk
        rw [Fin.succAbove_of_castSucc_lt _ _ hcs]
        exact Nat.lt_succ_of_lt hk
  have hnotmem : i.castSucc ∉ (univ.filter (fun k : Fin (j + 1) => k < i)).map
      ⟨i.castSucc.succAbove, i.castSucc.succAbove_right_injective⟩ := by
    simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro k _ h; exact i.castSucc.succAbove_ne k h
  rw [hpart, sum_insert hnotmem, sum_map]
  simp only [Function.Embedding.coeFn_mk, split, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  have hrest : ∑ k ∈ univ.filter (fun k : Fin (j + 1) => k < i),
      (Function.update g i (g i - a) k + 1) = below g i := by
    unfold below
    have hf : univ.filter (fun k : Fin (j + 1) => k < i) = Iio i := by ext k; simp
    rw [hf]
    refine sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_lt (mem_Iio.mp hk))]
  rw [hrest, Nat.add_comm]

/-- The total width below a cutoff, as a filter below an index. -/
theorem belowT_eq_below {j : ℕ} (g : Fin (j + 1) → ℕ) (i : Fin (j + 1)) :
    (∑ l ∈ univ.filter (fun l : Fin (j + 1) => l.1 < i.1), (g l + 1)) = below g i := by
  unfold below
  congr 1; ext l; simp only [mem_filter, mem_univ, true_and, mem_Iio]; rfl

/-- The total width below the successor cutoff. -/
theorem belowT_succ {j : ℕ} (g : Fin (j + 1) → ℕ) (i : Fin (j + 1)) :
    (∑ l ∈ univ.filter (fun l : Fin (j + 1) => l.1 < i.1 + 1), (g l + 1)) =
      below g i + (g i + 1) := by
  have hpart : univ.filter (fun l : Fin (j + 1) => l.1 < i.1 + 1) =
      insert i (univ.filter (fun l : Fin (j + 1) => l.1 < i.1)) := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hpart, sum_insert (by simp), belowT_eq_below, Nat.add_comm]

/-- The total width after updating a gap. -/
theorem sum_update_width {j : ℕ} (g : Fin (j + 1) → ℕ) (i : Fin (j + 1)) :
    (∑ l, ((Function.update g i (g i + 1)) l + 1)) = (∑ l, (g l + 1)) + 1 := by
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) (f := fun l => g l + 1),
    Function.update_self]
  have hdiff : ∑ l ∈ univ \ {i}, ((Function.update g i (g i + 1)) l + 1) =
      ∑ l ∈ univ \ {i}, (g l + 1) := by
    refine sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (by simpa using (mem_sdiff.mp hl).2)]
  rw [hdiff]; omega

/-- The total width after splitting a gap. -/
theorem sum_split_width {j : ℕ} (i : Fin (j + 1)) {a : ℕ} (g : Fin (j + 1) → ℕ)
    (ha : a ≤ g i) :
    (∑ l, ((split i a (g i - a) g) l + 1)) = (∑ l, (g l + 1)) + 1 := by
  have h1 := sum_split_eq i a (g i - a) g (· + 1)
  have h2 : ∑ l, (g l + 1) = (g i + 1) + ∑ k ∈ univ \ {i}, (g k + 1) :=
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) (fun l => g l + 1)
  omega

/-- Evaluation of the constant series `1`. -/
theorem ev_oneA {j : ℕ} (g : Fin (j + 1) → ℕ) : ev (oneA j) g = 1 := by
  unfold ev
  rw [tsum_eq_single 0]
  · simp [oneA, EB]
  · intro b hb; simp [oneA, hb]

private lemma below_add_le {j : ℕ} (g : Fin (j + 1) → ℕ) (i : Fin (j + 1)) :
    below g i + (g i + 1) ≤ ∑ l, (g l + 1) := by
  rw [← belowT_succ]
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- Regrouping the average over a new letter by the gap that receives it. -/
private lemma sum_stepOne {j : ℕ} (w : ℕ → ℂ) (Ψ : FFam) (s : Slots j) (g : Fin (j + 1) → ℕ) :
    ∑ l ∈ range (∑ i, (g i + 1)), w l * stepOne l Ψ j s g =
      ∑ i, ∑ x ∈ range (g i + 1), w (below g i + x) *
        (Ψ j s (Function.update g i (g i + 1)) + Ψ (j + 1) (i, s) (split i x (g i - x) g)) := by
  unfold stepOne
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hb := below_add_le g i
  have hset : (range (∑ i, (g i + 1))).filter (fun l => below g i ≤ l ∧ l ≤ below g i + g i) =
      (range (g i + 1)).image (below g i + ·) := by
    ext l
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨l - below g i, by omega, by omega⟩
    · rintro ⟨x, hx, rfl⟩; omega
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, hset, sum_image (fun x _ y _ h => by simpa using h)]
  refine sum_congr rfl fun x hx => ?_
  have := mem_range.mp hx
  rw [show below g i + x - below g i = x by omega,
    show below g i + g i - (below g i + x) = g i - x by omega]

/-- The exact one-step identity without a character. -/
theorem ev_stepC0 (Φ : Fam) (j : ℕ) (s : Slots j) (g : Fin (j + 1) → ℕ)
    (h1 : ∃ K, ∀ b, ‖Φ j s b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i))
    (h2 : ∀ i : Fin (j + 1), ∃ K, ∀ b, ‖Φ (j + 1) (i, s) b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i)) :
    (((∑ i, (g i + 1)) : ℕ) : ℂ)⁻¹ *
        ∑ l ∈ range (∑ i, (g i + 1)), stepOne l (evF Φ) j s g =
      ev (stepC0 Φ j s) g := by
  obtain ⟨K, hK⟩ := h1
  have hM0 : ((∑ i, (g i + 1) : ℕ) : ℂ) ≠ 0 := by
    rw [sum_add_distrib]; exact_mod_cast (by simp : ∑ i, g i + ∑ _i : Fin (j + 1), 1 ≠ 0)
  have hA : SA (Φ j s) := SA.of_rate (by norm_num) (by norm_num) K hK
  have hB : ∀ i, SA (Φ (j + 1) (i, s)) := fun i => by
    obtain ⟨K', hK'⟩ := h2 i; exact SA.of_rate (by norm_num) (by norm_num) K' hK'
  have h := sum_stepOne (fun _ => 1) (evF Φ) s g
  simp only [one_mul] at h
  have h' : ∑ i, ∑ x ∈ range (g i + 1), (evF Φ j s (Function.update g i (g i + 1)) +
      evF Φ (j + 1) (i, s) (split i x (g i - x) g)) =
      ∑ i, ((g i + 1 : ℕ) : ℂ) * ev (Φ j s) (Function.update g i (g i + 1)) +
      ∑ i, ∑ x ∈ range (g i + 1), ev (Φ (j + 1) (i, s)) (split i x (g i - x) g) := by
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, evF]
  rw [inv_mul_eq_iff_eq_mul₀ hM0, h, h']
  have e : stepC0 Φ j s = Φ j s + ∑ i, insG i (Φ (j + 1) (i, s)) := rfl
  rw [e, ev_add hA (SA.sum _ fun i => SA_insG i (hB i)), ev_sum _ fun i => SA_insG i (hB i), mul_add,
    ev_avg_update (by norm_num) (by norm_num) K hK, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => (ev_insG i (hB i) g).symm

/-- The exact one-step identity with a character. -/
theorem ev_stepC (Φ : Fam) {ξ : ℤ} (hξ : ξ ≠ 0) (j : ℕ) (s : Slots j) (g : Fin (j + 1) → ℕ)
    {m : ℕ} (hm : m = ∑ i, (g i + 1)) (hbig : 64 * (j + 3) * ξ.natAbs ≤ m)
    (h1 : ∃ K, ∀ b, ‖Φ j s b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i))
    (h2 : ∀ i : Fin (j + 1), ∃ K, ∀ b, ‖Φ (j + 1) (i, s) b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i)) :
    (m : ℂ)⁻¹ * ∑ l ∈ range m, (zeta ξ m) ^ l * stepOne l (evF Φ) j s g =
      ev (stepC ξ m Φ j s) g := by
  have hξ1 : 1 ≤ ξ.natAbs := Int.natAbs_pos.mpr hξ
  have hξm : ξ.natAbs < m := by nlinarith
  have hm0 : 0 < m := by omega
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set ζ := zeta ξ m with hζdef
  have hζ1 : ζ ≠ 1 := zeta_ne_one hξ hξm
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζm : ζ ^ m = 1 := zeta_pow_self_eq hm0
  have h1ζ : (1 - ζ) ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hv : (j + 3 : ℝ) * ‖1 - ζ⁻¹‖ ≤ (8 : ℝ)⁻¹ := by
    have hnat : ((ξ.natAbs : ℕ) : ℝ) = |(ξ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have h := norm_one_sub_zeta_inv_le (ξ := ξ) hm0
    rw [hnat, ← hζdef] at h
    have hb : (64 * (j + 3) * |(ξ : ℝ)|) ≤ m := by
      rw [← hnat]; exact_mod_cast hbig
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have hpi := Real.pi_le_four
    calc (j + 3 : ℝ) * ‖1 - ζ⁻¹‖ ≤ (j + 3 : ℝ) * (2 * Real.pi * |(ξ : ℝ)| / m) := by gcongr
      _ = (64 * (j + 3) * |(ξ : ℝ)|) / m * (2 * Real.pi / 64) := by field_simp
      _ ≤ 1 * (2 * Real.pi / 64) := by
          gcongr; exact (div_le_one hmR).mpr hb
      _ ≤ _ := by linarith
  have hvj : (j + 2 : ℝ) * ‖1 - ζ⁻¹‖ ≤ (8 : ℝ)⁻¹ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hv
  have hv1 : ‖1 - ζ⁻¹‖ < 1 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [norm_nonneg (1 - ζ⁻¹)]
  obtain ⟨K, hK⟩ := h1
  have up : ∀ {n : ℕ} {a : Arr n}, (∃ K, ∀ b, ‖a b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i)) →
      ∃ K, ∀ b, ‖a b‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, b i) := by
    rintro n a ⟨K, hK⟩
    refine ⟨max K 0, fun b => (hK b).trans ?_⟩
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity) (le_max_right _ _)
  have hA : SA (Φ j s) := SA.of_rate (by norm_num) (by norm_num) K hK
  -- the insertion part
  have hchi : ∀ t, ∃ K : ℝ, ∀ d : Fin (j + 2) → ℕ,
      ‖chiF ζ (m + 1) t d‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ i, d i) := fun t =>
    chiF_bound (j := j + 1) (by push_cast; linarith)
  have hI : ∀ i, SA (ζ⁻¹ • mulF (m + 1) (chiF ζ (m + 1) (i.1 + 1)) (Φ (j + 1) (i, s))) := fun i =>
    (SA_mulF (by omega) (hchi _) (up (h2 i))).smul _
  have hIev : ∀ i : Fin (j + 1), (m : ℂ) *
      ev (insG i (ζ⁻¹ • mulF (m + 1) (chiF ζ (m + 1) (i.1 + 1)) (Φ (j + 1) (i, s)))) g =
      ∑ x ∈ range (g i + 1), ζ ^ (below g i + x) * ev (Φ (j + 1) (i, s)) (split i x (g i - x) g) := by
    intro i
    have h := ev_insG i (hI i) g
    rw [← hm] at h
    rw [h]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x ≤ g i := by have := mem_range.mp hx; omega
    have hsm := sum_split_width i g hx'
    rw [← hm] at hsm
    rw [ev_smul, ev_mulF (hchi _) (up (h2 i)) _ hsm.symm,
      ev_chiF _ hsm.symm (by omega) hv1 hζ0, belowT_split, ← add_assoc, pow_succ]
    field_simp
  -- the motion part
  let Bt : ℕ → ℕ := fun t => ∑ l ∈ univ.filter (fun l : Fin (j + 1) => l.1 < t), (g l + 1)
  have hBl : Bt (j + 1) = m := by
    rw [hm]; exact sum_congr (filter_true_of_mem fun l _ => l.2) fun _ _ => rfl
  let Z : Fin (j + 1) → ℂ := fun i => ∑ x ∈ range (g i + 1), ζ ^ (below g i + x)
  have hZ : ∀ i, Z i * (1 - ζ) = ζ ^ Bt i.1 - ζ ^ Bt (i.1 + 1) := by
    intro i
    have e1 : Bt i.1 = below g i := belowT_eq_below g i
    have e2 : Bt (i.1 + 1) = below g i + (g i + 1) := belowT_succ g i
    simp only [Z, pow_add ζ (below g i), ← mul_sum]
    have h3 := mul_neg_geom_sum ζ (g i + 1)
    rw [e1, e2, pow_add]
    linear_combination ζ ^ below g i * h3
  have hZ0 : ∑ i, Z i = 0 := by
    have : (∑ i, Z i) * (1 - ζ) = 0 := by
      rw [sum_mul]
      simp only [hZ]
      rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ Bt t - ζ ^ Bt (t + 1)), sum_range_sub', hBl, hζm]
      simp [Bt]
    exact (mul_eq_zero.mp this).resolve_right h1ζ
  have hgap : ∀ i : Fin (j + 1), ∃ K : ℝ, ∀ d,
      ‖gapF ξ m i d‖ ≤ K * ((8 : ℝ)⁻¹) ^ (∑ l, d l) := fun i => gapF_bound i hm0 hζ1 hvj
  have hchi' : ∀ t, SA (chiF ζ m t : Arr j) := fun t => by
    obtain ⟨K', hK'⟩ := chiF_bound (j := j) (ζ := ζ) (M := m) (t := t) hvj
    exact SA.of_rate (by norm_num) (by norm_num) K' hK'
  have hgapev : ∀ i : Fin (j + 1), ev (gapF ξ m i) g = Z i / m := by
    intro i
    set X : Arr j := if i = Fin.last j then oneA j else chiF ζ m (i.1 + 1) with hX
    have hXS : SA X := by
      rw [hX]; split_ifs
      · refine summable_of_ne_finset_zero (s := {0}) fun b hb => ?_
        have : b ≠ 0 := by simpa using hb
        simp [oneA, this]
      · exact hchi' _
    have hXev : ev X g = ζ ^ Bt (i.1 + 1) := by
      rw [hX]; split_ifs with hi
      · rw [ev_oneA, hi, Fin.val_last, hBl, hζm]
      · exact ev_chiF g hm (by omega) hv1 hζ0
    have hdec : gapF ξ m i = ((m : ℂ) * (1 - ζ))⁻¹ • (chiF ζ m i.1 + (-1 : ℂ) • X) := by
      funext d
      simp only [gapF, ← hζdef, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hX]
      split_ifs with hi <;> rw [div_eq_inv_mul] <;> congr 1 <;> ring
    rw [hdec, ev_smul, ev_add (hchi' _) (hXS.smul _), ev_smul, hXev,
      ev_chiF g hm (by omega) hv1 hζ0]
    have h3 := hZ i
    have h4 : (∑ l ∈ univ.filter (fun l : Fin (j + 1) => l.1 < i.1), (g l + 1)) = Bt i.1 := rfl
    rw [h4]
    field_simp
    linear_combination -h3
  have hder := fun i => derF_bound (m := m) i K hK
  have hD : ∀ i, SA (mulF m (gapF ξ m i) (derF m i (Φ j s))) := fun i =>
    SA_mulF hm0 (hgap i) (hder i)
  let f0 : ℂ := ∑' b, Φ j s b * EBm (m + 1) b g
  have hsE : ∀ g' : Fin (j + 1) → ℕ, ∑ l, (g' l + 1) ≤ m + 1 →
      Summable fun b => Φ j s b * EBm (m + 1) b g' := by
    intro g' hg'
    refine Summable.of_norm_bounded hA fun b => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [EBm, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      div_le_one (by exact_mod_cast ascFactorial_pos_of_pos (Nat.succ_pos m))]
    exact_mod_cast (prod_ascFactorial_le_sum g' b).trans (Nat.ascFactorial_le _ hg')
  have hderev : ∀ i : Fin (j + 1), ev (derF m i (Φ j s)) g =
      m * (ev (Φ j s) (Function.update g i (g i + 1)) - f0) := by
    intro i
    have hu : ∑ l, (Function.update g i (g i + 1) l + 1) = m + 1 := by
      rw [sum_update_width, hm]
    have e1 : ev (Φ j s) (Function.update g i (g i + 1)) =
        ∑' b, Φ j s b * EBm (m + 1) b (Function.update g i (g i + 1)) := by
      unfold ev EB EBm; rw [hu]
    rw [ev_derF i K hK g hm, e1, ← (hsE _ hu.le).tsum_sub (hsE g (by omega)), ← tsum_mul_left]
    exact tsum_congr fun b => by ring
  -- assembly
  have hstep : stepC ξ m Φ j s =
      (∑ i, insG i (ζ⁻¹ • mulF (m + 1) (chiF ζ (m + 1) (i.1 + 1)) (Φ (j + 1) (i, s)))) +
      (m : ℂ)⁻¹ • ∑ i, mulF m (gapF ξ m i) (derF m i (Φ j s)) := rfl
  have hsum := sum_stepOne (fun l => ζ ^ l) (evF Φ) s g
  rw [← hm] at hsum
  rw [hsum, hstep, ev_add (SA.sum _ fun i => SA_insG i (hI i)) ((SA.sum _ hD).smul _),
    ev_smul, ev_sum _ (fun i => SA_insG i (hI i)), ev_sum _ hD]
  have hins : ∑ i, ev (insG i (ζ⁻¹ • mulF (m + 1) (chiF ζ (m + 1) (i.1 + 1)) (Φ (j + 1) (i, s)))) g =
      (m : ℂ)⁻¹ * ∑ i : Fin (j + 1), ∑ x ∈ range (g i + 1),
        ζ ^ (below g i + x) * ev (Φ (j + 1) (i, s)) (split i x (g i - x) g) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← hIev i, inv_mul_cancel_left₀ hmC]
  have hmot : ∑ i, ev (mulF m (gapF ξ m i) (derF m i (Φ j s))) g =
      ∑ i, Z i * ev (Φ j s) (Function.update g i (g i + 1)) := by
    have : ∀ i, ev (mulF m (gapF ξ m i) (derF m i (Φ j s))) g =
        Z i * ev (Φ j s) (Function.update g i (g i + 1)) - Z i * f0 := by
      intro i
      rw [ev_mulF (hgap i) (hder i) g hm, hgapev, hderev]
      field_simp
    simp only [this, sum_sub_distrib, ← sum_mul, hZ0, zero_mul, sub_zero]
  rw [hins, hmot, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add, sum_add_distrib, evF, Z, sum_mul]
  exact add_comm _ _

end LehmerLim
