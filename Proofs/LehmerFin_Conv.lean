import Proofs.LehmerFin_Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Closure of the convergence class

Arrays converge pointwise with a uniform geometric bound at every rate. This file proves that
the class is closed under the finite operations (insertion, product, character, gap and
derivative), under the family operators, and that evaluation at the empty state is continuous.
-/

open Finset Filter Topology

namespace LehmerLim

theorem conv_insG {j} (i : Fin (j + 1)) {A : ℕ → Arr (j + 1)} {a} (h : Conv A a) :
    Conv (fun n => insG i (A n)) (insG i a) := by
  obtain ⟨htend, hbound⟩ := h
  constructor
  · intro e
    by_cases he : e i = 0
    · have hlim : ∀ n, insG i (A n) e = 0 := by
        intro n; simp [insG, he]
      have h0 : insG i a e = 0 := by simp [insG, he]
      rw [h0]
      simp only [hlim]
      exact tendsto_const_nhds
    · have hepos : 0 < e i := Nat.pos_of_ne_zero he
      simp only [insG, if_neg he]
      refine tendsto_finsetSum _ (fun p hp => ?_)
      have hmem : p ∈ antidiagonal (e i - 1) := hp
      have hlim := htend (split i p.1 p.2 e)
      have hcoeff : Tendsto (fun n => ((p.1.factorial * p.2.factorial : ℕ) : ℂ) /
          ((e i).factorial : ℂ) * A n (split i p.1 p.2 e)) atTop
          (𝓝 (((p.1.factorial * p.2.factorial : ℕ) : ℂ) / ((e i).factorial : ℂ) *
            a (split i p.1 p.2 e))) :=
        Tendsto.const_mul _ hlim
      exact hcoeff
  · intro R hR
    obtain ⟨K, hK⟩ := hbound (4 * R) (by linarith)
    refine ⟨4 * R * max K 0, ?_⟩
    filter_upwards [hK] with n hn e
    by_cases he : e i = 0
    · have hK0 : (0:ℝ) ≤ max K 0 := le_max_right _ _
      have hR0 : (0:ℝ) ≤ R := le_trans zero_le_one hR
      simp only [insG, if_pos he, norm_zero]
      positivity
    · simp only [insG, if_neg he]
      have hposR : (0:ℝ) ≤ R⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hR)
      -- norm ≤ sum of norms
      have hnorm : ‖∑ p ∈ antidiagonal (e i - 1),
            ((p.1.factorial * p.2.factorial : ℕ) : ℂ) / ((e i).factorial : ℂ) *
              A n (split i p.1 p.2 e)‖ ≤
          ∑ p ∈ antidiagonal (e i - 1), ((p.1.factorial * p.2.factorial : ℝ)) /
            ((e i).factorial : ℝ) * ‖A n (split i p.1 p.2 e)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
        simp [norm_div, norm_mul]
      refine hnorm.trans ?_
      -- bound each term
      have hsum_split : ∀ (b b' : ℕ) (f : Fin (j + 1) → ℕ) (hi : b + b' + 1 = f i),
          (∑ l, (split i b b' f) l) = (∑ l, f l) - 1 := by
        intro b b' f hi
        have h1 : (∑ l, (split i b b' f) l) = b + ∑ k : Fin (j + 1),
            (Function.update f i b') k := by
          rw [Fin.sum_univ_succAbove _ i.castSucc]
          simp [split]
        have e1 : (∑ k, (Function.update f i b') k) =
            b' + ∑ k : Fin j, f (i.succAbove k) := by
          rw [Fin.sum_univ_succAbove _ i]
          simp only [Function.update_self]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          simp [Function.update, Fin.succAbove_ne i k]
        have e2 : (∑ l, f l) = f i + ∑ k : Fin j, f (i.succAbove k) :=
          Fin.sum_univ_succAbove f i
        have heq : (∑ l, (split i b b' f) l) = b + (b' + ∑ k : Fin j, f (i.succAbove k)) := by
          rw [h1, e1]
        have hgoal : (∑ l, (split i b b' f) l) = (∑ l, f l) - 1 := by
          have step1 : b + (b' + ∑ k : Fin j, f (i.succAbove k)) + 1 =
              (b + b' + 1) + ∑ k : Fin j, f (i.succAbove k) := by ring
          have step2 : (b + b' + 1) + ∑ k : Fin j, f (i.succAbove k) =
              f i + ∑ k : Fin j, f (i.succAbove k) := by rw [hi]
          have step3 : f i + ∑ k : Fin j, f (i.succAbove k) = (∑ l, f l) := e2.symm
          have hchain : b + (b' + ∑ k : Fin j, f (i.succAbove k)) + 1 = (∑ l, f l) := by
            rw [step1, step2, step3]
          have hpos : 0 < (∑ l, f l) := by
            rw [e2]
            have hfi : 0 < f i := by omega
            omega
          have htmp : b + (b' + ∑ k : Fin j, f (i.succAbove k)) = ((∑ l, f l) - 1) := by
            omega
          calc (∑ l, (split i b b' f) l)
              = b + (b' + ∑ k : Fin j, f (i.succAbove k)) := heq
            _ = ((∑ l, f l) - 1) := htmp
        exact hgoal
      have hterm : ∀ p ∈ antidiagonal (e i - 1),
          ((p.1.factorial * p.2.factorial : ℝ)) / ((e i).factorial : ℝ) *
            ‖A n (split i p.1 p.2 e)‖ ≤ max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) := by
        intro p hp
        have hmem : p.1 + p.2 = e i - 1 := by
          have h := Finset.mem_antidiagonal.mp hp
          exact h
        have hsp : (∑ l, (split i p.1 p.2 e) l) = (∑ l, e l) - 1 := by
          apply hsum_split
          omega
        have hbound_p := hn (split i p.1 p.2 e)
        rw [hsp] at hbound_p
        have hcoeff : ((p.1.factorial * p.2.factorial : ℝ)) / ((e i).factorial : ℝ) ≤ 1 := by
          have h1 : (p.1.factorial * p.2.factorial : ℝ) ≤ ((e i).factorial : ℝ) := by
            have hnat : p.1.factorial * p.2.factorial ≤ (e i).factorial := by
              have hsum : p.1 + p.2 = e i - 1 := hmem
              have hle : p.1 ≤ e i := by omega
              have h := Nat.choose_mul_factorial_mul_factorial hle
              have hpos : 0 < (e i).choose p.1 := Nat.choose_pos hle
              have h2 : e i - p.1 = p.2 + 1 := by omega
              rw [h2] at h
              have hfact : (p.2 + 1).factorial = (p.2 + 1) * p.2.factorial := by
                rw [Nat.factorial_succ]
              rw [hfact] at h
              have hge : p.1.factorial * p.2.factorial ≤
                  (e i).choose p.1 * p.1.factorial * ((p.2 + 1) * p.2.factorial) := by
                have hstep1 : p.1.factorial * p.2.factorial ≤
                    (e i).choose p.1 * (p.1.factorial * p.2.factorial) :=
                  Nat.le_mul_of_pos_left _ hpos
                have hstep2 : (e i).choose p.1 * (p.1.factorial * p.2.factorial) ≤
                    (e i).choose p.1 * p.1.factorial * ((p.2 + 1) * p.2.factorial) := by
                  have hpos1 : 0 < p.1.factorial := Nat.factorial_pos _
                  have hpos2 : 0 < p.2.factorial := Nat.factorial_pos _
                  have hc0 : 0 < (e i).choose p.1 := hpos
                  have hle : p.2.factorial ≤ (p.2 + 1) * p.2.factorial := by
                    calc p.2.factorial = 1 * p.2.factorial := by ring
                      _ ≤ (p.2 + 1) * p.2.factorial := by
                        apply Nat.mul_le_mul_right
                        omega
                  calc (e i).choose p.1 * (p.1.factorial * p.2.factorial)
                      = ((e i).choose p.1 * p.1.factorial) * p.2.factorial := by ring
                    _ ≤ ((e i).choose p.1 * p.1.factorial) * ((p.2 + 1) * p.2.factorial) :=
                        Nat.mul_le_mul_left _ hle
                    _ = (e i).choose p.1 * p.1.factorial * ((p.2 + 1) * p.2.factorial) := by ring
                exact le_trans hstep1 hstep2
              rw [h] at hge
              exact hge
            exact_mod_cast hnat
          have hpos : (0:ℝ) < ((e i).factorial : ℝ) := by positivity
          exact div_le_one_of_le₀ h1 hpos.le
        have hpow : (R⁻¹) ^ (∑ l, e l + 1) = (R⁻¹) ^ (∑ l, e l) * R⁻¹ := by rw [pow_add, pow_one]
        have hle : ‖A n (split i p.1 p.2 e)‖ ≤ max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) := by
          refine hbound_p.trans ?_
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _)
        calc ((p.1.factorial * p.2.factorial : ℝ)) / ((e i).factorial : ℝ) *
                ‖A n (split i p.1 p.2 e)‖
              ≤ 1 * (max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1)) := by
                exact mul_le_mul hcoeff hle (norm_nonneg _) (by norm_num)
          _ = max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) := by ring
      have hK0 : (0:ℝ) ≤ max K 0 := le_max_right _ _
      have hR0 : (0:ℝ) ≤ R := le_trans zero_le_one hR
      have hRinv : (0:ℝ) ≤ R⁻¹ := inv_nonneg.mpr hR0
      have hS : (e i : ℝ) ≤ (∑ l, e l : ℕ) := by
        exact_mod_cast Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
      have hnat : ∀ m : ℕ, m ≤ 2 ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih => calc m + 1 ≤ 2 ^ m + 1 := by omega
            _ ≤ 2 ^ m + 2 ^ m := by
              have h1 : (1:ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
              omega
            _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
      have hle2 : ((∑ l, e l : ℕ) : ℝ) ≤ 2 ^ (∑ l, e l) := by exact_mod_cast hnat _
      have h4R : ((4 * R)⁻¹ : ℝ) = (R⁻¹) / 4 := by
        have hRpos : (0:ℝ) < R := lt_of_lt_of_le one_pos hR
        field_simp
      have habsorb : ((e i : ℝ)) * max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) ≤
          (4 * R * max K 0) * (R⁻¹) ^ (∑ l, e l) := by
        have hS1 : (∑ l, e l) - 1 + 1 = (∑ l, e l) := by
          have hpos : 0 < (∑ l, e l) := by
            have h1 : e i ≤ (∑ l, e l) := Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
            have h2 : 0 < e i := Nat.pos_of_ne_zero he
            omega
          omega
        have hpow_eq : ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) = (R⁻¹) ^ ((∑ l, e l) - 1) *
            ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1)) := by
          rw [h4R]
          have h1 : ((R⁻¹) / 4) = (R⁻¹) * ((1 / 4 : ℝ)) := by ring
          rw [h1, mul_pow]
        rw [hpow_eq]
        have hstep : ((e i : ℝ)) * ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1)) ≤ 4 := by
          have hle : ((e i : ℝ)) ≤ (2 : ℝ) ^ (∑ l, e l) := le_trans hS hle2
          have hpow_eq3 : ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1)) =
              4 * ((1 / 4 : ℝ) ^ (∑ l, e l)) := by
            have htmp : (∑ l, e l) = ((∑ l, e l) - 1) + 1 := hS1.symm
            calc ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1))
                = ((1 / 4 : ℝ) ^ (∑ l, e l)) / ((1 / 4 : ℝ) ^ 1) := by
                  have h1 : ((1 / 4 : ℝ) ^ (∑ l, e l)) =
                      ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1)) * ((1 / 4 : ℝ) ^ 1) := by
                    calc ((1 / 4 : ℝ) ^ (∑ l, e l))
                        = ((1 / 4 : ℝ) ^ (((∑ l, e l) - 1) + 1)) := congrArg _ htmp
                      _ = ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1)) * ((1 / 4 : ℝ) ^ 1) := by rw [pow_add]
                  rw [h1]
                  field_simp
              _ = 4 * ((1 / 4 : ℝ) ^ (∑ l, e l)) := by
                  norm_num
                  ring
          calc ((e i : ℝ)) * ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1))
              = ((e i : ℝ)) * (4 * ((1 / 4 : ℝ) ^ (∑ l, e l))) := by rw [hpow_eq3]
            _ = 4 * (((e i : ℝ)) * ((1 / 4 : ℝ) ^ (∑ l, e l))) := by ring
            _ ≤ 4 * 1 := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                calc ((e i : ℝ)) * ((1 / 4 : ℝ) ^ (∑ l, e l))
                    ≤ (2 : ℝ) ^ (∑ l, e l) * ((1 / 4 : ℝ) ^ (∑ l, e l)) := by
                      exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by norm_num) _)
                  _ = ((1 / 2 : ℝ)) ^ (∑ l, e l) := by
                      rw [← mul_pow]; norm_num
                  _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        calc (e i : ℝ) * max K 0 * ((R⁻¹) ^ ((∑ l, e l) - 1) * ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1)))
            = ((e i : ℝ) * ((1 / 4 : ℝ) ^ ((∑ l, e l) - 1))) * (max K 0) *
              (R⁻¹) ^ ((∑ l, e l) - 1) := by ring
          _ ≤ 4 * (max K 0) * (R⁻¹) ^ ((∑ l, e l) - 1) := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg hRinv _)
              exact mul_le_mul_of_nonneg_right hstep hK0
          _ ≤ (4 * R * max K 0) * (R⁻¹) ^ (∑ l, e l) := by
              have hpow_eq2 : (R⁻¹) ^ (∑ l, e l) = (R⁻¹) ^ ((∑ l, e l) - 1) * R⁻¹ := by
                have htmp : (∑ l, e l) = ((∑ l, e l) - 1) + 1 := hS1.symm
                calc (R⁻¹) ^ (∑ l, e l) = (R⁻¹) ^ (((∑ l, e l) - 1) + 1) := congrArg _ htmp
                  _ = (R⁻¹) ^ ((∑ l, e l) - 1) * (R⁻¹) ^ 1 := by rw [pow_add]
                  _ = (R⁻¹) ^ ((∑ l, e l) - 1) * R⁻¹ := by rw [pow_one]
              rw [hpow_eq2]
              have hRinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
              have hRpos : (0:ℝ) < R := lt_of_lt_of_le one_pos hR
              have hRR : R * R⁻¹ = 1 := mul_inv_cancel₀ hRpos.ne'
              calc 4 * (max K 0) * (R⁻¹) ^ ((∑ l, e l) - 1)
                  = (4 * (max K 0)) * (R⁻¹) ^ ((∑ l, e l) - 1) := by ring
                _ ≤ (4 * R * max K 0) * ((R⁻¹) ^ ((∑ l, e l) - 1) * R⁻¹) := by
                    have hleft : (4:ℝ) * max K 0 ≤ (4 * R * max K 0) * R⁻¹ := by
                      calc (4:ℝ) * max K 0 = (4 * max K 0) * 1 := by ring
                        _ ≤ (4 * R * max K 0) * R⁻¹ := by
                            have htmp : (4 * max K 0) * 1 ≤ (4 * R * max K 0) * R⁻¹ := by
                              rw [show (4 * R * max K 0) * R⁻¹ = 4 * max K 0 * (R * R⁻¹) from by ring, hRR]
                            exact htmp
                    have hpow0 : (0:ℝ) ≤ (R⁻¹) ^ ((∑ l, e l) - 1) := pow_nonneg hRinv _
                    calc (4 * max K 0) * (R⁻¹) ^ ((∑ l, e l) - 1)
                        ≤ ((4 * R * max K 0) * R⁻¹) * (R⁻¹) ^ ((∑ l, e l) - 1) :=
                          mul_le_mul_of_nonneg_right hleft hpow0
                      _ = (4 * R * max K 0) * ((R⁻¹) ^ ((∑ l, e l) - 1) * R⁻¹) := by ring
      calc ∑ p ∈ antidiagonal (e i - 1), _
            ≤ ∑ _p ∈ antidiagonal (e i - 1), max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) :=
          Finset.sum_le_sum hterm
        _ = ((e i : ℝ)) * (max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1)) := by
          rw [Finset.sum_const, Nat.card_antidiagonal]
          simp only [nsmul_eq_mul]
          congr 1
          have hcard : e i - 1 + 1 = e i := by omega
          rw [hcard]
        _ = ((e i : ℝ)) * max K 0 * ((4 * R)⁻¹) ^ ((∑ l, e l) - 1) := by ring
        _ ≤ (4 * R * max K 0) * (R⁻¹) ^ (∑ l, e l) := habsorb

theorem asc_pos {M : ℕ} (hM : 0 < M) (k : ℕ) : 0 < M.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.ascFactorial_succ]; exact Nat.mul_pos (by omega) ih

private theorem asc_shift_le {M : ℕ} (hM : 1 ≤ M) (B D : ℕ) :
    (M + B).ascFactorial D ≤ 2 ^ (B + D) * M.ascFactorial D := by
  have key : ∀ D, (M + B).ascFactorial D * D.factorial ≤
      M.ascFactorial D * (B + 1).ascFactorial D := by
    intro D
    induction D with
    | zero => simp
    | succ D ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.factorial_succ]
      have h : (M + B + D) * (D + 1) ≤ (M + D) * (B + 1 + D) := by nlinarith
      calc (M + B + D) * (M + B).ascFactorial D * ((D + 1) * D.factorial)
          = ((M + B + D) * (D + 1)) * ((M + B).ascFactorial D * D.factorial) := by ring
        _ ≤ ((M + D) * (B + 1 + D)) * (M.ascFactorial D * (B + 1).ascFactorial D) :=
          Nat.mul_le_mul h ih
        _ = _ := by ring
  have h := key D
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  have h2 : (M + B).ascFactorial D ≤ M.ascFactorial D * (B + D).choose D :=
    Nat.le_of_mul_le_mul_right (by calc
      (M + B).ascFactorial D * D.factorial ≤ M.ascFactorial D * (D.factorial * (B + D).choose D) := h
      _ = M.ascFactorial D * (B + D).choose D * D.factorial := by ring) D.factorial_pos
  calc (M + B).ascFactorial D ≤ M.ascFactorial D * (B + D).choose D := h2
    _ ≤ M.ascFactorial D * 2 ^ (B + D) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := Nat.mul_comm _ _

private theorem mul_factorial_le_asc {N S : ℕ} (hN : 1 ≤ N) (hS : 1 ≤ S) :
    N * S.factorial ≤ N.ascFactorial S := by
  induction S, hS using Nat.le_induction with
  | base => simp [Nat.ascFactorial_succ]
  | succ S _ ih =>
    rw [Nat.ascFactorial_succ, Nat.factorial_succ]
    calc N * ((S + 1) * S.factorial) = (S + 1) * (N * S.factorial) := by ring
      _ ≤ (N + S) * N.ascFactorial S := Nat.mul_le_mul (by omega) ih

/-- The factorials in the coefficients of a product are absorbed by the rising factorials. -/
private theorem mulF_weight_nat {n M : ℕ} (hM : 1 ≤ M) (e u s : Fin n → ℕ) (hp : u + s ≤ e) :
    (∏ l, (s l).factorial * (u l + s l).choose (s l) * (e l - u l).choose (s l)) *
        M.ascFactorial (∑ l, e l) * (if ∑ l, s l = 0 then 1 else M) ≤
      4 ^ (∑ l, (u l + s l) + ∑ l, (e l - u l)) *
        (M.ascFactorial (∑ l, (u l + s l)) * M.ascFactorial (∑ l, (e l - u l))) := by
  have hsum : ∑ l, e l + ∑ l, s l = ∑ l, (u l + s l) + ∑ l, (e l - u l) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by have := hp l; simp only [Pi.add_apply] at this; omega
  have h1 : (∏ l, (s l).factorial * (u l + s l).choose (s l) * (e l - u l).choose (s l)) ≤
      (∑ l, s l).factorial * 2 ^ (∑ l, (u l + s l) + ∑ l, (e l - u l)) := by
    rw [prod_mul_distrib, prod_mul_distrib, mul_assoc, pow_add, ← prod_pow_eq_pow_sum,
      ← prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum _ _)) (Nat.mul_le_mul ?_ ?_)
    · exact prod_le_prod' fun l _ => Nat.choose_le_two_pow _ _
    · exact prod_le_prod' fun l _ => Nat.choose_le_two_pow _ _
  generalize ∑ l, (u l + s l) = B at *
  generalize ∑ l, (e l - u l) = D at *
  generalize ∑ l, s l = S at *
  generalize ∑ l, e l = E at *
  have h2 : M.ascFactorial E * (S.factorial * (if S = 0 then 1 else M)) ≤
      M.ascFactorial (E + S) := by
    rw [← Nat.ascFactorial_mul_ascFactorial]
    refine Nat.mul_le_mul_left _ ?_
    split_ifs with hS
    · subst hS; simp
    · calc S.factorial * M ≤ (M + E) * S.factorial := by nlinarith [S.factorial_pos]
        _ ≤ _ := mul_factorial_le_asc (by omega) (Nat.one_le_iff_ne_zero.mpr hS)
  have h3 : M.ascFactorial (B + D) ≤ 2 ^ (B + D) * (M.ascFactorial B * M.ascFactorial D) := by
    rw [← Nat.ascFactorial_mul_ascFactorial]
    calc _ ≤ M.ascFactorial B * (2 ^ (B + D) * M.ascFactorial D) :=
          Nat.mul_le_mul_left _ (asc_shift_le hM B D)
      _ = _ := by ring
  calc _ ≤ S.factorial * 2 ^ (B + D) * M.ascFactorial E * (if S = 0 then 1 else M) := by gcongr
    _ = 2 ^ (B + D) * (M.ascFactorial E * (S.factorial * (if S = 0 then 1 else M))) := by ring
    _ ≤ 2 ^ (B + D) * (2 ^ (B + D) * (M.ascFactorial B * M.ascFactorial D)) :=
      Nat.mul_le_mul_left _ (h2.trans (hsum ▸ h3))
    _ = _ := by rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring

/-- The scalar factor of a term of `mulF`. -/
noncomputable def wt {n : ℕ} (M : ℕ) (e u s : Fin n → ℕ) : ℂ :=
  (-1) ^ (∑ l, s l) *
    ((∏ l, (s l).factorial * (u l + s l).choose (s l) * (e l - u l).choose (s l) : ℕ) : ℂ) *
    ((M.ascFactorial (∑ l, e l) : ℕ) : ℂ) /
      (((M.ascFactorial (∑ l, (u l + s l)) * M.ascFactorial (∑ l, (e l - u l)) : ℕ)) : ℂ)

theorem norm_wt_le {n M : ℕ} (hM : 1 ≤ M) (e u s : Fin n → ℕ) (hp : u + s ≤ e) :
    ‖wt M e u s‖ * (if ∑ l, s l = 0 then 1 else (M : ℝ)) ≤
      4 ^ (∑ l, (u l + s l) + ∑ l, (e l - u l)) := by
  have hd : (0 : ℝ) < ((M.ascFactorial (∑ l, (u l + s l)) *
      M.ascFactorial (∑ l, (e l - u l)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (asc_pos hM _) (asc_pos hM _)
  have h := mulF_weight_nat hM e u s hp
  have h' : ((∏ l, (s l).factorial * (u l + s l).choose (s l) * (e l - u l).choose (s l) : ℕ) : ℝ) *
      ((M.ascFactorial (∑ l, e l) : ℕ) : ℝ) * (if ∑ l, s l = 0 then 1 else (M : ℝ)) ≤
      4 ^ (∑ l, (u l + s l) + ∑ l, (e l - u l)) * ((M.ascFactorial (∑ l, (u l + s l)) *
        M.ascFactorial (∑ l, (e l - u l)) : ℕ) : ℝ) := by
    split_ifs at h ⊢ <;> exact_mod_cast h
  rw [wt, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, div_mul_eq_mul_div,
    div_le_iff₀ hd]
  exact h'

theorem mulF_eq {j : ℕ} (M : ℕ) (a a' : Arr j) (e : Fin (j + 1) → ℕ) :
    mulF M a a' e = ∑ p ∈ Iic e ×ˢ Iic e, if p.1 + p.2 ≤ e then
      a (p.1 + p.2) * a' (e - p.1) * wt M e p.1 p.2 else 0 := by
  unfold mulF wt
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · ring
  · rfl

private theorem card_Iic_le {n : ℕ} (e : Fin n → ℕ) :
    ((Iic e).card : ℝ) ≤ 2 ^ n * 2 ^ (∑ l, e l) := by
  have h : (Iic e).card ≤ 2 ^ (∑ l, (e l + 1)) := by
    rw [Pi.card_Iic, ← prod_pow_eq_pow_sum]
    refine prod_le_prod' fun l _ => ?_
    rw [Nat.card_Iic]
    exact Nat.lt_two_pow_self.le
  have h2 : ∑ l, (e l + 1) = n + ∑ l, e l := by simp [sum_add_distrib, add_comm]
  rw [h2, pow_add] at h
  exact_mod_cast h

private theorem tendsto_ascFactorial_div_pow {C : ℕ} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => ((M n).ascFactorial C : ℂ) / (((M n) ^ C : ℕ) : ℂ)) atTop (𝓝 1) := by
  induction C with
  | zero =>
    simp
  | succ C ih =>
    have hMne : ∀ᶠ n in atTop, M n ≠ 0 := by
      have hpos : ∀ᶠ n in atTop, 0 < M n := hM.eventually_gt_atTop 0
      exact hpos.mono (fun n hn => Nat.pos_iff_ne_zero.mp hn)
    have heq : (fun n => ((M n).ascFactorial (C + 1) : ℂ) / (((M n) ^ (C + 1) : ℕ) : ℂ)) =ᶠ[atTop]
        fun n => (((M n : ℂ) + C) / (M n : ℂ)) *
          (((M n).ascFactorial C : ℂ) / (((M n) ^ C : ℕ) : ℂ)) := by
      filter_upwards [hMne] with n hn
      have hM0 : (M n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [Nat.ascFactorial_succ]
      push_cast
      rw [pow_succ]
      push_cast
      field_simp
    refine Tendsto.congr' heq.symm ?_
    have hfactor : Tendsto (fun n => ((M n : ℂ) + C) / (M n : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => ((M n : ℝ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hM
      have h2 : Tendsto (fun n => ((M n : ℂ) + C) / (M n : ℂ)) atTop (𝓝 1) := by
        have heq2 : (fun n => ((M n : ℂ) + C) / (M n : ℂ)) =ᶠ[atTop]
            fun n => 1 + (C : ℂ) / (M n : ℂ) := by
          filter_upwards [hM.eventually_gt_atTop 0] with n hn
          have hM0 : (M n : ℂ) ≠ 0 := by
            have : M n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
            exact_mod_cast this
          field_simp
        refine Tendsto.congr' heq2.symm ?_
        have h3 : Tendsto (fun n => (C : ℂ) / (M n : ℂ)) atTop (𝓝 0) := by
          have hreal : Tendsto (fun n => (C : ℝ) / ((M n : ℝ))) atTop (𝓝 0) :=
            h1.const_div_atTop (C : ℝ)
          have hcomplex : Tendsto (fun n => ((C : ℝ) / ((M n : ℝ)) : ℂ)) atTop (𝓝 0) := by
            have h := (Complex.continuous_ofReal.tendsto 0).comp hreal
            refine h.congr (fun n => ?_)
            simp [Function.comp_apply]
          refine hcomplex.congr (fun n => ?_)
          push_cast
          ring
        have h4 : Tendsto (fun n => (1 : ℂ) + (C : ℂ) / (M n : ℂ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add h3
        simpa using h4
      exact h2
    have := hfactor.mul ih
    simpa using this

private theorem tendsto_wt_one {n : ℕ} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (e u s : Fin n → ℕ) (hp : u + s ≤ e) (hs : ∑ l, s l = 0) :
    Tendsto (fun N => wt (M N) e u s) atTop (𝓝 1) := by
  have hs0 : ∀ l, s l = 0 := fun l => (sum_eq_zero_iff.mp hs) l (mem_univ l)
  have hsum : ∑ l, (u l + s l) + ∑ l, (e l - u l) = ∑ l, e l := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by
      have := hp l; have := hs0 l; simp only [Pi.add_apply] at *; omega
  have h := (tendsto_ascFactorial_div_pow (C := ∑ l, e l) hM).div
    ((tendsto_ascFactorial_div_pow (C := ∑ l, (u l + s l)) hM).mul
      (tendsto_ascFactorial_div_pow (C := ∑ l, (e l - u l)) hM)) (by norm_num)
  rw [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 0] with N hN
  have hMn : (M N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (((M N).ascFactorial (∑ l, (u l + s l)) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (asc_pos hN _).ne'
  have h2 : (((M N).ascFactorial (∑ l, (e l - u l)) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (asc_pos hN _).ne'
  have hc : (∏ l, (s l).factorial * (u l + s l).choose (s l) * (e l - u l).choose (s l) : ℕ) = 1 := by
    simp [hs0]
  simp only [Pi.div_apply, wt]
  rw [hc, hs, ← hsum]
  push_cast
  rw [pow_add]
  field_simp

theorem conv_mulF {j} {A A' : ℕ → Arr j} {a a'} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (h : Conv A a) (h' : Conv A' a') :
    Conv (fun n => mulF (M n) (A n) (A' n)) (mulA a a') := by
  obtain ⟨htend, hbound⟩ := h
  obtain ⟨htend', hbound'⟩ := h'
  constructor
  · intro e
    have hlim : mulA a a' e = ∑ p ∈ Iic e ×ˢ Iic e, if p.1 + p.2 ≤ e then
        a (p.1 + p.2) * a' (e - p.1) * (if ∑ l, p.2 l = 0 then 1 else 0) else 0 := by
      rw [sum_product, mulA]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_eq_single (0 : Fin (j + 1) → ℕ)]
      · simp [mem_Iic.mp hu]
      · intro s _ hs
        have : ∑ l, s l ≠ 0 := fun h0 => hs (funext fun l => (sum_eq_zero_iff.mp h0) l (mem_univ l))
        simp [this]
      · intro h0
        exact absurd (mem_Iic.mpr (Pi.le_def.mpr fun l => Nat.zero_le _)) h0
    rw [hlim]
    simp only [mulF_eq]
    refine tendsto_finsetSum _ fun p _ => ?_
    by_cases hp : p.1 + p.2 ≤ e
    · simp only [if_pos hp]
      refine ((htend _).mul (htend' _)).mul ?_
      by_cases hs : ∑ l, p.2 l = 0
      · rw [if_pos hs]
        exact tendsto_wt_one hM e p.1 p.2 hp hs
      · rw [if_neg hs]
        have hinv : Tendsto (fun n => (4 : ℝ) ^ (∑ l, (p.1 l + p.2 l) + ∑ l, (e l - p.1 l)) *
            ((M n : ℝ))⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp hM)).const_mul
              ((4 : ℝ) ^ (∑ l, (p.1 l + p.2 l) + ∑ l, (e l - p.1 l)))
        refine squeeze_zero_norm' ?_ hinv
        filter_upwards [hM.eventually_gt_atTop 0] with n hn
        have hb := norm_wt_le hn e p.1 p.2 hp
        rw [if_neg hs] at hb
        rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hn)]
        exact hb
    · simp [hp]
  · intro R hR
    have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR
    obtain ⟨K1, hK1⟩ := hbound (16 * R) (by linarith)
    obtain ⟨K2, hK2⟩ := hbound' (16 * R) (by linarith)
    have hK10 : 0 ≤ max K1 0 := le_max_right _ _
    have hK20 : 0 ≤ max K2 0 := le_max_right _ _
    refine ⟨max K1 0 * max K2 0 * (4 : ℝ) ^ (j + 1), ?_⟩
    filter_upwards [hK1, hK2, hM.eventually_gt_atTop 0] with n hn1 hn2 hn e
    have hq0 : (0 : ℝ) ≤ (4 * R)⁻¹ := by positivity
    have hq1 : (4 * R)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
    have hterm : ∀ p ∈ Iic e ×ˢ Iic e, ‖if p.1 + p.2 ≤ e then
        A n (p.1 + p.2) * A' n (e - p.1) * wt (M n) e p.1 p.2 else 0‖ ≤
        max K1 0 * max K2 0 * ((4 * R)⁻¹) ^ (∑ l, e l) := by
      intro p _
      by_cases hp : p.1 + p.2 ≤ e
      · rw [if_pos hp, norm_mul, norm_mul]
        have h1 : ‖A n (p.1 + p.2)‖ ≤ max K1 0 * ((16 * R)⁻¹) ^ (∑ l, (p.1 l + p.2 l)) :=
          (hn1 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have h2 : ‖A' n (e - p.1)‖ ≤ max K2 0 * ((16 * R)⁻¹) ^ (∑ l, (e l - p.1 l)) :=
          (hn2 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have h3 : ‖wt (M n) e p.1 p.2‖ ≤ 4 ^ (∑ l, (p.1 l + p.2 l) + ∑ l, (e l - p.1 l)) := by
          refine le_trans ?_ (norm_wt_le hn e p.1 p.2 hp)
          refine le_mul_of_one_le_right (norm_nonneg _) ?_
          split_ifs
          · exact le_rfl
          · exact_mod_cast hn
        have hle : ∑ l, e l ≤ ∑ l, (p.1 l + p.2 l) + ∑ l, (e l - p.1 l) := by
          rw [← sum_add_distrib]
          exact sum_le_sum fun l _ => by omega
        have h4 : ((16 * R)⁻¹ : ℝ) * 4 = (4 * R)⁻¹ := by field_simp; norm_num
        calc ‖A n (p.1 + p.2)‖ * ‖A' n (e - p.1)‖ * ‖wt (M n) e p.1 p.2‖
            ≤ (max K1 0 * ((16 * R)⁻¹) ^ (∑ l, (p.1 l + p.2 l))) *
                (max K2 0 * ((16 * R)⁻¹) ^ (∑ l, (e l - p.1 l))) *
                4 ^ (∑ l, (p.1 l + p.2 l) + ∑ l, (e l - p.1 l)) := by gcongr
          _ = max K1 0 * max K2 0 *
                ((4 * R)⁻¹) ^ (∑ l, (p.1 l + p.2 l) + ∑ l, (e l - p.1 l)) := by
              rw [← h4, mul_pow, pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hle)
              (mul_nonneg hK10 hK20)
      · rw [if_neg hp, norm_zero]
        positivity
    show ‖mulF (M n) (A n) (A' n) e‖ ≤ _
    rw [mulF_eq]
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    have hc := card_Iic_le e
    calc ((Iic e).card : ℝ) * (Iic e).card *
          (max K1 0 * max K2 0 * ((4 * R)⁻¹) ^ (∑ l, e l))
        ≤ (2 ^ (j + 1) * 2 ^ (∑ l, e l)) * (2 ^ (j + 1) * 2 ^ (∑ l, e l)) *
          (max K1 0 * max K2 0 * ((4 * R)⁻¹) ^ (∑ l, e l)) := by gcongr
      _ = max K1 0 * max K2 0 * (2 * 2 : ℝ) ^ (j + 1) *
          ((2 * 2) * (4 * R)⁻¹) ^ (∑ l, e l) := by
          simp only [mul_pow]; ring
      _ = _ := by
          rw [show (2 * 2 : ℝ) = 4 by norm_num, show (4 : ℝ) * (4 * R)⁻¹ = R⁻¹ by field_simp]

private theorem tendsto_mul_one_sub_exp_div (c : ℂ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (m n : ℂ) * (1 - Complex.exp (c / m n))) atTop (𝓝 (-c)) := by
  by_cases hc : c = 0
  · simp [hc]
  have hslope : Tendsto (fun t : ℂ => t⁻¹ * (Complex.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (Complex.hasDerivAt_exp 0).tendsto_slope_zero
  have hreal : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hinv : Tendsto (fun n => ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hreal
  have hzero : Tendsto (fun n => c / (m n : ℂ)) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun n => c * (((m n : ℝ))⁻¹ : ℂ)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul <| by
        have h := (Complex.continuous_ofReal.tendsto 0).comp hinv
        simpa [Function.comp_def] using h
    rw [mul_zero] at hc0
    refine hc0.congr fun n => ?_
    simp [div_eq_mul_inv]
  have hne : ∀ᶠ n in atTop, c / (m n : ℂ) ≠ 0 := by
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact div_ne_zero hc (by exact_mod_cast hn.ne')
  have ht : Tendsto (fun n => c / (m n : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hne
  have hcomp : Tendsto (fun n => (-c) * ((c / (m n : ℂ))⁻¹ *
      (Complex.exp (c / (m n : ℂ)) - 1))) atTop (𝓝 ((-c) * 1)) :=
    tendsto_const_nhds.mul (hslope.comp ht)
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have hmn : (m n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hc, hmn]
  ring

private theorem tendsto_zeta_inv {ξ : ℤ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (1 - (zeta ξ (m n))⁻¹) * (m n : ℂ)) atTop
      (𝓝 (-(2 * Real.pi * Complex.I * ξ))) := by
  have h := tendsto_mul_one_sub_exp_div (2 * Real.pi * Complex.I * ξ) hm
  refine h.congr fun n => ?_
  simp only [zeta, ← Complex.exp_neg, neg_div, neg_neg, mul_comm]

private theorem factorial_sum_le_card_pow_mul_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (d : ι → ℕ) :
    (∑ l ∈ s, d l).factorial ≤ s.card ^ (∑ l ∈ s, d l) * ∏ l ∈ s, (d l).factorial := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set a := d x
    set b := ∑ l ∈ s, d l
    have hch : (a + b).choose a * s.card ^ b ≤ (s.card + 1) ^ (a + b) := by
      have hpow : (s.card + 1) ^ (a + b) =
          ∑ k ∈ range (a + b + 1), (a + b).choose k * s.card ^ k := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
      rw [hpow]
      have hmem : b ∈ range (a + b + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun k => (a + b).choose k * s.card ^ k)
        (fun k _ => Nat.zero_le _) hmem
      have hsym : (a + b).choose b = (a + b).choose a := by
        rw [← Nat.choose_symm (Nat.le_add_left b a), Nat.add_sub_cancel]
      rwa [hsym] at hle
    have hmul : (a + b).factorial = (a + b).choose a * a.factorial * b.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at h
      exact h.symm
    calc (a + b).factorial
        = (a + b).choose a * a.factorial * b.factorial := hmul
      _ ≤ (a + b).choose a * a.factorial * (s.card ^ b * ∏ l ∈ s, (d l).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ = ((a + b).choose a * s.card ^ b) * (a.factorial * ∏ l ∈ s, (d l).factorial) := by ring
      _ ≤ (s.card + 1) ^ (a + b) * (a.factorial * ∏ l ∈ s, (d l).factorial) :=
          Nat.mul_le_mul_right _ hch

private theorem norm_one_sub_zeta_inv_le (ξ : ℤ) (m : ℕ) :
    ‖1 - (zeta ξ m)⁻¹‖ ≤ 2 * Real.pi * |(ξ : ℝ)| / (m : ℝ) := by
  by_cases hm : m = 0
  · simp [hm, zeta]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have heq : 1 - (zeta ξ m)⁻¹ = -(Complex.exp (Complex.I * ↑(2 * Real.pi * (ξ : ℝ) / m)) - 1) := by
    simp only [zeta, ← Complex.exp_neg, neg_div, neg_neg]
    push_cast
    ring_nf
  rw [heq, norm_neg]
  calc ‖Complex.exp (Complex.I * ↑(2 * Real.pi * (ξ : ℝ) / m)) - 1‖
      ≤ ‖2 * Real.pi * (ξ : ℝ) / (m : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |(ξ : ℝ)| / (m : ℝ) := by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos hmpos]

private theorem tendsto_ratio_M_m {m M : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hM : ∀ n, M n = m n ∨ M n = m n + 1) :
    Tendsto (fun n => (M n : ℂ) / (m n : ℂ)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hinv : Tendsto (fun n => ((m n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hreal
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hinv
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have hmn : (m n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases hM n with h | h
  · rw [h, div_self hmn, sub_self, norm_zero]
    positivity
  · rw [h]
    have hsub : ((m n + 1 : ℕ) : ℂ) / (m n : ℂ) - 1 = ((m n : ℂ))⁻¹ := by
      push_cast; field_simp; ring
    rw [hsub, norm_inv, Complex.norm_natCast]

theorem conv_chiF {j} (ξ : ℤ) {t : ℕ} (ht : t ≤ j+1) {m M : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hM : ∀ n, M n = m n ∨ M n = m n + 1) :
    Conv (fun n => (chiF (zeta ξ (m n)) (M n) t : Arr j)) (chiA ξ t) := by
  classical
  have hMtop : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n => by rcases hM n with h | h <;> omega) hm
  constructor
  · intro d
    by_cases hd : ∀ l : Fin (j + 1), t ≤ l.1 → d l = 0
    · simp only [chiF, chiA, if_pos hd]
      set C := ∑ l, d l
      have h1 : Tendsto (fun n => (1 - (zeta ξ (m n))⁻¹) * (M n : ℂ)) atTop
          (𝓝 (-(2 * Real.pi * Complex.I * ξ))) := by
        have hz := tendsto_zeta_inv (ξ := ξ) hm
        have hr := tendsto_ratio_M_m hm hM
        have hmul := hz.mul hr
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [hm.eventually_gt_atTop 0] with n hn
        have hmn : (m n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      have h2 := tendsto_ascFactorial_div_pow (C := C) hMtop
      have hlim := ((h1.pow C).mul h2).div_const ((∏ l, (d l).factorial : ℕ) : ℂ)
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hMtop.eventually_gt_atTop 0] with n hn
      have hMn : (M n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [mul_pow]
      push_cast
      field_simp [hMn]
    · simp only [chiF, chiA, if_neg hd]
      exact tendsto_const_nhds
  · intro R hR
    set B : ℝ := max (t : ℝ) 1 * R * (8 * Real.pi * |(ξ : ℝ)|)
    refine ⟨Real.exp B, ?_⟩
    have hsmall : ∀ᶠ n in atTop, 1 ≤ m n ∧
        max (t : ℝ) 1 * R * (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ)) ≤ 1 / 2 := by
      have hreal : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
      have hθ : Tendsto (fun n => max (t : ℝ) 1 * R * (2 * Real.pi * |(ξ : ℝ)|) *
          ((m n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := max (t : ℝ) 1 * R * (2 * Real.pi * |(ξ : ℝ)|))).mul
          (tendsto_inv_atTop_zero.comp hreal)
      filter_upwards [hm.eventually_ge_atTop 1, hθ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hn2
      refine ⟨hn1, ?_⟩
      convert hn2 using 1
      ring
    filter_upwards [hsmall] with n ⟨hm1, hθle⟩ d
    by_cases hd : ∀ l : Fin (j + 1), t ≤ l.1 → d l = 0
    · simp only [chiF, if_pos hd]
      set C := ∑ l, d l
      set θ : ℝ := max (t : ℝ) 1 * R * (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ))
      have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
      have hθ0 : 0 ≤ θ := by positivity
      have hM1 : 1 ≤ M n := by rcases hM n with h | h <;> omega
      have hM2 : (M n : ℝ) ≤ 2 * (m n : ℝ) := by
        have : M n ≤ 2 * m n := by rcases hM n with h | h <;> omega
        exact_mod_cast this
      set s : Finset (Fin (j + 1)) := Finset.univ.filter fun l => l.1 < t
      have hsum_s : ∑ l ∈ s, d l = C := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
        exact hd l hl
      have hprod_s : ∏ l ∈ s, (d l).factorial = ∏ l, (d l).factorial := by
        refine Finset.prod_subset (Finset.filter_subset _ _) fun l _ hl => ?_
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
        simp [hd l hl]
      have hcard_s : s.card ≤ t := by
        have : s.card ≤ (range t).card := by
          refine Finset.card_le_card_of_injOn (fun l => l.1) ?_ ?_
          · intro l hl
            simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact Finset.mem_range.mpr hl
          · intro l₁ _ l₂ _ h; exact Fin.ext h
        simpa using this
      have hmult : (C.factorial : ℝ) ≤ max (t : ℝ) 1 ^ C * (∏ l, (d l).factorial : ℕ) := by
        have hnat := factorial_sum_le_card_pow_mul_prod s d
        rw [hsum_s, hprod_s] at hnat
        have h1 : (C.factorial : ℝ) ≤ (s.card : ℝ) ^ C * (∏ l, (d l).factorial : ℕ) := by
          exact_mod_cast hnat
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hcard_s).trans (le_max_left _ _)) C
      have hgeom : θ ^ C * ((M n + C - 1).choose C : ℝ) ≤ Real.exp B := by
        have hch_eq : (M n + C - 1).choose C = (C + (M n - 1)).choose (M n - 1) := by
          have : M n + C - 1 = C + (M n - 1) := by omega
          rw [this, Nat.choose_symm_add]
        rw [hch_eq]
        have hhs := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (M n - 1) (r := θ)
          (by rw [Real.norm_eq_abs, abs_of_nonneg hθ0]; linarith)
        have hle_sum : ((C + (M n - 1)).choose (M n - 1) : ℝ) * θ ^ C ≤ 1 / (1 - θ) ^ M n := by
          have h1 := hhs.summable.le_tsum C (fun k _ => by positivity)
          rw [hhs.tsum_eq, show M n - 1 + 1 = M n by omega] at h1
          exact h1
        rw [mul_comm] at hle_sum
        refine hle_sum.trans ?_
        have hinv_le : (1 - θ)⁻¹ ≤ Real.exp (2 * θ) := by
          have h1 : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            nlinarith
          exact h1.trans (by linarith [Real.add_one_le_exp (2 * θ)])
        calc 1 / (1 - θ) ^ M n = ((1 - θ)⁻¹) ^ M n := by rw [one_div, inv_pow]
          _ ≤ (Real.exp (2 * θ)) ^ M n :=
              pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv_le _
          _ = Real.exp ((M n : ℝ) * (2 * θ)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp B := by
              apply Real.exp_le_exp.mpr
              have hmpos : (0 : ℝ) < m n := by exact_mod_cast hm1
              have hθM : (M n : ℝ) * (2 * θ) ≤ 2 * (m n : ℝ) * (2 * θ) :=
                mul_le_mul_of_nonneg_right hM2 (by positivity)
              refine hθM.trans_eq ?_
              simp only [θ, B]
              field_simp [hmpos.ne']
              ring
      have hnorm : ‖(1 - (zeta ξ (m n))⁻¹) ^ C * ((M n).ascFactorial C : ℂ) /
            ((∏ l, (d l).factorial : ℕ) : ℂ)‖ ≤
          (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ)) ^ C * ((M n).ascFactorial C : ℝ) /
            ((∏ l, (d l).factorial : ℕ) : ℝ) := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        exact norm_one_sub_zeta_inv_le ξ (m n)
      refine hnorm.trans ?_
      have hasc : ((M n).ascFactorial C : ℝ) = (C.factorial : ℝ) * ((M n + C - 1).choose C : ℝ) := by
        exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' (M n) C
      have hfac_pos : (0 : ℝ) < (∏ l, (d l).factorial : ℕ) := by
        exact_mod_cast Finset.prod_pos fun l _ => Nat.factorial_pos _
      have hdiv : (C.factorial : ℝ) / ((∏ l, (d l).factorial : ℕ) : ℝ) ≤ max (t : ℝ) 1 ^ C :=
        (div_le_iff₀ hfac_pos).mpr hmult
      have hθ_eq : (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ)) ^ C * max (t : ℝ) 1 ^ C =
          θ ^ C * (R⁻¹) ^ C := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        simp only [θ]
        field_simp [hRpos.ne']
      calc (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ)) ^ C * ((M n).ascFactorial C : ℝ) /
              ((∏ l, (d l).factorial : ℕ) : ℝ)
          = (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ)) ^ C *
              ((C.factorial : ℝ) / ((∏ l, (d l).factorial : ℕ) : ℝ)) *
              ((M n + C - 1).choose C : ℝ) := by rw [hasc]; ring
        _ ≤ (2 * Real.pi * |(ξ : ℝ)| / (m n : ℝ)) ^ C * max (t : ℝ) 1 ^ C *
              ((M n + C - 1).choose C : ℝ) := by gcongr
        _ = θ ^ C * ((M n + C - 1).choose C : ℝ) * (R⁻¹) ^ C := by rw [hθ_eq]; ring
        _ ≤ Real.exp B * (R⁻¹) ^ C := by gcongr
    · simp only [chiF, if_neg hd, norm_zero]
      positivity

private theorem conv_smul {j} {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀))
    {A : ℕ → Arr j} {a : Arr j} (h : Conv A a) :
    Conv (fun n => c n • A n) (c₀ • a) := by
  refine ⟨fun b => hc.mul (h.1 b), fun R hR => ?_⟩
  obtain ⟨K, hK⟩ := h.2 R hR
  have hcbound : ∀ᶠ n in atTop, ‖c n‖ ≤ ‖c₀‖ + 1 :=
    (hc.norm.eventually (eventually_lt_nhds (by linarith : ‖c₀‖ < ‖c₀‖ + 1))).mono fun _ hn => hn.le
  refine ⟨(‖c₀‖ + 1) * max K 0, ?_⟩
  filter_upwards [hK, hcbound] with n hn hcn b
  have hpow : (0 : ℝ) ≤ R⁻¹ ^ (∑ i, b i) :=
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) _
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖c n‖ * ‖A n b‖
      ≤ (‖c₀‖ + 1) * (max K 0 * R⁻¹ ^ (∑ i, b i)) :=
        mul_le_mul hcn ((hn b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
          (norm_nonneg _) (by positivity)
    _ = ((‖c₀‖ + 1) * max K 0) * R⁻¹ ^ (∑ i, b i) := by ring

private theorem conv_sub {j} {A A' : ℕ → Arr j} {a a' : Arr j}
    (h : Conv A a) (h' : Conv A' a') :
    Conv (fun n => A n - A' n) (a - a') := by
  refine ⟨fun b => (h.1 b).sub (h'.1 b), fun R hR => ?_⟩
  obtain ⟨K, hK⟩ := h.2 R hR
  obtain ⟨K', hK'⟩ := h'.2 R hR
  refine ⟨K + K', ?_⟩
  filter_upwards [hK, hK'] with n hn hn' b
  calc ‖A n b - A' n b‖ ≤ ‖A n b‖ + ‖A' n b‖ := norm_sub_le _ _
    _ ≤ (K + K') * R⁻¹ ^ (∑ i, b i) := by rw [add_mul]; exact add_le_add (hn b) (hn' b)

private theorem conv_oneA (j : ℕ) : Conv (fun _ => oneA j) (oneA j) := by
  refine ⟨fun _ => tendsto_const_nhds, fun R hR => ⟨1, Eventually.of_forall fun _ d => ?_⟩⟩
  by_cases hd : d = 0
  · simp [oneA, hd]
  · simp only [oneA, if_neg hd, norm_zero, one_mul]
    exact pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) _

theorem conv_gapF {j} {ξ : ℤ} (hξ : ξ ≠ 0) (i : Fin (j + 1)) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) : Conv (fun n => gapF ξ (m n) i) (gapA ξ i) := by
  have hc0 : (2 * Real.pi * Complex.I * ξ : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]
  have hden : Tendsto (fun n => (m n : ℂ) * (1 - zeta ξ (m n))) atTop
      (𝓝 (2 * Real.pi * Complex.I * ξ)) := by
    have h := tendsto_mul_one_sub_exp_div (-(2 * Real.pi * Complex.I * ξ)) hm
    rw [neg_neg] at h
    exact h.congr fun n => by simp [zeta, neg_div]
  have hinv : Tendsto (fun n => ((m n : ℂ) * (1 - zeta ξ (m n)))⁻¹) atTop
      (𝓝 ((2 * Real.pi * Complex.I * ξ)⁻¹)) := hden.inv₀ hc0
  have hc1 : Conv (fun n => (chiF (zeta ξ (m n)) (m n) i.1 : Arr j)) (chiA ξ i.1) :=
    conv_chiF ξ (by omega) hm (fun _ => Or.inl rfl)
  have hc2 : Conv (fun n => if i = Fin.last j then oneA j
      else chiF (zeta ξ (m n)) (m n) (i.1 + 1))
      (if i = Fin.last j then oneA j else chiA ξ (i.1 + 1)) := by
    by_cases hi : i = Fin.last j
    · simp only [hi, ↓reduceIte]; exact conv_oneA j
    · simp only [hi, ↓reduceIte]
      have hlt : i.1 < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun he =>
        hi (Fin.ext he)
      exact conv_chiF ξ (by omega) hm (fun _ => Or.inl rfl)
  have h := conv_smul hinv (conv_sub hc1 hc2)
  have hpt : ∀ n d, gapF ξ (m n) i d =
      ((m n : ℂ) * (1 - zeta ξ (m n)))⁻¹ *
        (chiF (zeta ξ (m n)) (m n) i.1 d -
          (if i = Fin.last j then oneA j else chiF (zeta ξ (m n)) (m n) (i.1 + 1)) d) := by
    intro n d; by_cases hi : i = Fin.last j <;> simp [gapF, hi, div_eq_inv_mul]
  have hpt0 : ∀ d, gapA ξ i d =
      (2 * Real.pi * Complex.I * ξ)⁻¹ *
        (chiA ξ i.1 d - (if i = Fin.last j then oneA j else chiA ξ (i.1 + 1)) d) := by
    intro d; by_cases hi : i = Fin.last j <;> simp [gapA, hi, div_eq_inv_mul]
  refine ⟨fun d => ?_, fun R hR => ?_⟩
  · simpa only [hpt, hpt0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using h.1 d
  · obtain ⟨K, hK⟩ := h.2 R hR
    refine ⟨K, hK.mono fun n hn d => ?_⟩
    simpa only [hpt, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using hn d

theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ]
    omega

private theorem ascFac_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < n.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.ascFactorial_succ]; exact Nat.mul_pos (by omega) ih

private theorem ascFac_one (n : ℕ) : n.ascFactorial 1 = n := by
  simp [Nat.ascFactorial_succ]

theorem derF_coeff_le (m a E t : ℕ) (ha : a ≤ E) :
    ((m * (a + 1 + t) * ((a + t).factorial * m.ascFactorial E) : ℕ) : ℝ) /
      ((a.factorial * (m + 1).ascFactorial (E + 1 + t) : ℕ) : ℝ) ≤ (a + 1 + t : ℝ) := by
  have hden_pos : (0 : ℝ) < (a.factorial * (m + 1).ascFactorial (E + 1 + t) : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (ascFac_pos (Nat.succ_pos m) _)
  rw [div_le_iff₀ hden_pos]
  have hnat : m * ((a + t).factorial * m.ascFactorial E) ≤
      a.factorial * (m + 1).ascFactorial (E + 1 + t) := by
    have hf : (a + t).factorial = a.factorial * (a + 1).ascFactorial t :=
      (Nat.factorial_mul_ascFactorial a t).symm
    have hsplit : (m + 1).ascFactorial (E + 1 + t) =
        (m + 1).ascFactorial E * ((m + 1 + E) * (m + 2 + E).ascFactorial t) := by
      rw [show E + 1 + t = E + (1 + t) by omega, ← Nat.ascFactorial_mul_ascFactorial,
        ← Nat.ascFactorial_mul_ascFactorial, ascFac_one,
        show m + 1 + E + 1 = m + 2 + E by omega]
    rw [hf, hsplit]
    have h1 : m ≤ m + 1 + E := by omega
    have h2 : m.ascFactorial E ≤ (m + 1).ascFactorial E := Nat.ascFactorial_le E (by omega)
    have h3 : (a + 1).ascFactorial t ≤ (m + 2 + E).ascFactorial t :=
      Nat.ascFactorial_le t (by omega)
    calc m * (a.factorial * (a + 1).ascFactorial t * m.ascFactorial E)
        = a.factorial * (m.ascFactorial E * (m * (a + 1).ascFactorial t)) := by ring
      _ ≤ a.factorial * ((m + 1).ascFactorial E * ((m + 1 + E) * (m + 2 + E).ascFactorial t)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.mul_le_mul h1 h3))
  have hcast : ((m * (a + 1 + t) * ((a + t).factorial * m.ascFactorial E) : ℕ) : ℝ) ≤
      ((a + 1 + t) * (a.factorial * (m + 1).ascFactorial (E + 1 + t)) : ℕ) := by
    exact_mod_cast (by
      calc m * (a + 1 + t) * ((a + t).factorial * m.ascFactorial E)
          = (a + 1 + t) * (m * ((a + t).factorial * m.ascFactorial E)) := by ring
        _ ≤ (a + 1 + t) * (a.factorial * (m + 1).ascFactorial (E + 1 + t)) :=
            Nat.mul_le_mul_left _ hnat)
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast

private theorem derF_coeff_le_div (m a E t : ℕ) (ha : a ≤ E) (ht : 1 ≤ t) :
    ((m * (a + 1 + t) * ((a + t).factorial * m.ascFactorial E) : ℕ) : ℝ) /
      ((a.factorial * (m + 1).ascFactorial (E + 1 + t) : ℕ) : ℝ) ≤
      ((a + 1 + t : ℝ) ^ 2) / (m + 1 : ℝ) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hden_pos : (0 : ℝ) < (a.factorial * (m + 1).ascFactorial (E + 1 + (t' + 1)) : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (ascFac_pos (Nat.succ_pos m) _)
  rw [div_le_div_iff₀ hden_pos (by positivity : (0 : ℝ) < m + 1)]
  have hnat : m * (m + 1) * ((a + (t' + 1)).factorial * m.ascFactorial E) ≤
      (a + 1 + (t' + 1)) * (a.factorial * (m + 1).ascFactorial (E + 1 + (t' + 1))) := by
    have hf : (a + (t' + 1)).factorial =
        a.factorial * ((a + 1).ascFactorial t' * (a + 1 + t')) := by
      rw [← Nat.factorial_mul_ascFactorial a (t' + 1), Nat.ascFactorial_succ]
      ring
    have hsplit : (m + 1).ascFactorial (E + 1 + (t' + 1)) =
        (m + 1).ascFactorial E * ((m + 1 + E) * ((m + 2 + E) * (m + 3 + E).ascFactorial t')) := by
      rw [show E + 1 + (t' + 1) = E + (1 + (1 + t')) by omega,
        ← Nat.ascFactorial_mul_ascFactorial, ← Nat.ascFactorial_mul_ascFactorial,
        ← Nat.ascFactorial_mul_ascFactorial, ascFac_one, ascFac_one,
        show m + 1 + E + 1 = m + 2 + E by omega,
        show m + 2 + E + 1 = m + 3 + E by omega]
    rw [hf, hsplit]
    have h1 : m ≤ m + 1 + E := by omega
    have h2 : m + 1 ≤ m + 2 + E := by omega
    have h3 : m.ascFactorial E ≤ (m + 1).ascFactorial E := Nat.ascFactorial_le E (by omega)
    have h4 : (a + 1).ascFactorial t' ≤ (m + 3 + E).ascFactorial t' :=
      Nat.ascFactorial_le t' (by omega)
    have h5 : a + 1 + t' ≤ a + 1 + (t' + 1) := by omega
    calc m * (m + 1) * (a.factorial * ((a + 1).ascFactorial t' * (a + 1 + t')) * m.ascFactorial E)
        = (a + 1 + t') * (a.factorial * (m.ascFactorial E * (m * ((m + 1) * (a + 1).ascFactorial t')))) := by ring
      _ ≤ (a + 1 + (t' + 1)) * (a.factorial * ((m + 1).ascFactorial E *
            ((m + 1 + E) * ((m + 2 + E) * (m + 3 + E).ascFactorial t')))) :=
          Nat.mul_le_mul h5 (Nat.mul_le_mul_left _
            (Nat.mul_le_mul h3 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h4))))
  have hcast : ((m * (a + 1 + (t' + 1)) * ((a + (t' + 1)).factorial * m.ascFactorial E) * (m + 1) : ℕ) : ℝ) ≤
      ((a + 1 + (t' + 1)) ^ 2 * (a.factorial * (m + 1).ascFactorial (E + 1 + (t' + 1))) : ℕ) := by
    exact_mod_cast (by
      calc m * (a + 1 + (t' + 1)) * ((a + (t' + 1)).factorial * m.ascFactorial E) * (m + 1)
          = (a + 1 + (t' + 1)) * (m * (m + 1) * ((a + (t' + 1)).factorial * m.ascFactorial E)) := by ring
        _ ≤ (a + 1 + (t' + 1)) * ((a + 1 + (t' + 1)) *
              (a.factorial * (m + 1).ascFactorial (E + 1 + (t' + 1)))) := Nat.mul_le_mul_left _ hnat
        _ = (a + 1 + (t' + 1)) ^ 2 * (a.factorial * (m + 1).ascFactorial (E + 1 + (t' + 1))) := by ring)
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hcast

private theorem tendsto_derF_coeff_zero {a E : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n =>
      (((m n * (a + 1 + 0) * ((a + 0).factorial * (m n).ascFactorial E) : ℕ) : ℂ) /
        ((a.factorial * (m n + 1).ascFactorial (E + 1 + 0) : ℕ) : ℂ))) atTop (𝓝 ((a : ℂ) + 1)) := by
  have hdiv : ∀ (c : ℕ), Tendsto (fun n => (m n : ℂ) / ((m n : ℂ) + c)) atTop (𝓝 1) := by
    intro c
    have hreal : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
    have hinv : Tendsto (fun n => ((m n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hreal
    have hden : Tendsto (fun n => (1 : ℂ) + (c : ℂ) / (m n : ℂ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (by
        have hc0 : Tendsto (fun n => (c : ℂ) * (((m n : ℝ))⁻¹ : ℂ)) atTop (𝓝 ((c : ℂ) * 0)) :=
          tendsto_const_nhds.mul <| by
            have h := (Complex.continuous_ofReal.tendsto 0).comp hinv
            simpa [Function.comp_def] using h
        rw [mul_zero] at hc0
        exact hc0.congr fun n => by simp [div_eq_mul_inv])
    rw [add_zero] at hden
    have hinvd := hden.inv₀ one_ne_zero
    rw [inv_one] at hinvd
    refine hinvd.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hmn : (m n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmc : (m n : ℂ) + c ≠ 0 := by exact_mod_cast (by omega : 0 < m n + c).ne'
    field_simp [hmn, hmc]
  have hlim : Tendsto (fun n => ((a : ℂ) + 1) *
      (((m n : ℂ) / ((m n : ℂ) + E)) * ((m n : ℂ) / ((m n : ℂ) + (E + 1 : ℕ))))) atTop
      (𝓝 (((a : ℂ) + 1) * (1 * 1))) :=
    tendsto_const_nhds.mul ((hdiv E).mul (hdiv (E + 1)))
  simp only [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have ha_ne : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have h1 : (m n).ascFactorial E * (m n + E) = m n * (m n + 1).ascFactorial E := by
    have ha1 := (Nat.ascFactorial_succ (n := m n) (k := E)).symm
    have ha2 : (m n).ascFactorial (1 + E) = m n * (m n + 1).ascFactorial E := by
      rw [← Nat.ascFactorial_mul_ascFactorial, ascFac_one]
    calc (m n).ascFactorial E * (m n + E)
        = (m n + E) * (m n).ascFactorial E := Nat.mul_comm _ _
      _ = (m n).ascFactorial E.succ := ha1
      _ = (m n).ascFactorial (1 + E) := by congr 1; omega
      _ = m n * (m n + 1).ascFactorial E := ha2
  have h2 : (m n + 1).ascFactorial (E + 1) = (m n + 1).ascFactorial E * (m n + E + 1) := by
    rw [Nat.ascFactorial_succ]; ring
  have hasc_ne : ((m n + 1).ascFactorial E : ℂ) ≠ 0 := by
    exact_mod_cast (ascFac_pos (Nat.succ_pos (m n)) E).ne'
  have hmE_ne : ((m n : ℂ) + E) ≠ 0 := by exact_mod_cast (by omega : 0 < m n + E).ne'
  have hmE1_ne : ((m n : ℂ) + (E + 1 : ℕ)) ≠ 0 := by exact_mod_cast (by omega : 0 < m n + (E + 1)).ne'
  have heq : (m n * (m n).ascFactorial E : ℂ) / ((m n + 1).ascFactorial (E + 1) : ℂ) =
      ((m n : ℂ) / ((m n : ℂ) + E)) * ((m n : ℂ) / ((m n : ℂ) + (E + 1 : ℕ))) := by
    have h1c : ((m n).ascFactorial E : ℂ) * ((m n : ℂ) + E) =
        (m n : ℂ) * ((m n + 1).ascFactorial E : ℂ) := by exact_mod_cast h1
    have h2c : ((m n + 1).ascFactorial (E + 1) : ℂ) =
        ((m n + 1).ascFactorial E : ℂ) * ((m n : ℂ) + (E + 1 : ℕ)) := by
      have : (m n + 1).ascFactorial (E + 1) = (m n + 1).ascFactorial E * (m n + (E + 1)) := by
        rw [h2]; ring
      exact_mod_cast this
    rw [h2c]
    field_simp [hasc_ne, hmE_ne, hmE1_ne]
    calc (m n : ℂ) * ((m n).ascFactorial E : ℂ) * ((m n : ℂ) + E)
        = (m n : ℂ) * (((m n).ascFactorial E : ℂ) * ((m n : ℂ) + E)) := by ring
      _ = (m n : ℂ) * ((m n : ℂ) * ((m n + 1).ascFactorial E : ℂ)) := by rw [h1c]
      _ = (m n : ℂ) ^ 2 * ((m n + 1).ascFactorial E : ℂ) := by ring
  simp only [Nat.add_zero]
  rw [show ((m n * (a + 1) * (a.factorial * (m n).ascFactorial E) : ℕ) : ℂ) =
      (a.factorial : ℂ) * (((a : ℂ) + 1) * ((m n : ℂ) * ((m n).ascFactorial E : ℂ))) by push_cast; ring,
    show ((a.factorial * (m n + 1).ascFactorial (E + 1) : ℕ) : ℂ) =
      (a.factorial : ℂ) * ((m n + 1).ascFactorial (E + 1) : ℂ) by push_cast; ring,
    mul_div_mul_left _ _ ha_ne, mul_div_assoc, heq]

theorem conv_derF {j} (i : Fin (j + 1)) {A : ℕ → Arr j} {a} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (h : Conv A a) :
    Conv (fun n => derF (m n) i (A n)) (derA i a) := by
  have hsum_upd : ∀ (e : Fin (j + 1) → ℕ) (t : ℕ),
      ∑ l, Function.update e i (e i + 1 + t) l = (∑ l, e l) + 1 + t := by
    intro e t
    rw [Fin.sum_univ_succAbove (Function.update e i (e i + 1 + t)) i,
      Fin.sum_univ_succAbove e i, Function.update_self]
    have hcong : ∑ k : Fin j, Function.update e i (e i + 1 + t) (i.succAbove k) =
        ∑ k : Fin j, e (i.succAbove k) :=
      Finset.sum_congr rfl fun k _ => Function.update_of_ne (Fin.succAbove_ne i k) _ _
    rw [hcong]; omega
  have hterm_le : ∀ (K : ℝ) (hK0 : 0 ≤ K) (R : ℝ) (hR : 1 ≤ R) (n : ℕ)
      (hn : ∀ b, ‖A n b‖ ≤ K * R⁻¹ ^ (∑ l, b l)) (e : Fin (j + 1) → ℕ) (t : ℕ),
      ‖A n (Function.update e i (e i + 1 + t)) *
        (((m n * (e i + 1 + t) * ((e i + t).factorial * (m n).ascFactorial (∑ l, e l)) : ℕ) : ℂ) /
          (((e i).factorial * (m n + 1).ascFactorial (∑ l, e l + 1 + t) : ℕ) : ℂ))‖ ≤
        K * (2 * R⁻¹) ^ (∑ l, e l + 1 + t) := by
    intro K hK0 R hR n hn e t
    have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_le_one.trans hR)
    have ha_le : e i ≤ ∑ l, e l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [norm_mul, Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hb1 := hn (Function.update e i (e i + 1 + t))
    rw [hsum_upd e t] at hb1
    have hb2 := derF_coeff_le (m n) (e i) (∑ l, e l) t ha_le
    have hb2' : (e i + 1 + t : ℝ) ≤ (2 : ℝ) ^ (∑ l, e l + 1 + t) := by
      have hnat : e i + 1 + t ≤ 2 ^ (∑ l, e l + 1 + t) :=
        (by omega : e i + 1 + t ≤ ∑ l, e l + 1 + t).trans (nat_le_two_pow _)
      exact_mod_cast hnat
    calc ‖A n (Function.update e i (e i + 1 + t))‖ *
          (((m n * (e i + 1 + t) * ((e i + t).factorial * (m n).ascFactorial (∑ l, e l)) : ℕ) : ℝ) /
            (((e i).factorial * (m n + 1).ascFactorial (∑ l, e l + 1 + t) : ℕ) : ℝ))
        ≤ (K * R⁻¹ ^ (∑ l, e l + 1 + t)) * (2 : ℝ) ^ (∑ l, e l + 1 + t) :=
          mul_le_mul hb1 (hb2.trans hb2') (by positivity) (by positivity)
      _ = K * (2 * R⁻¹) ^ (∑ l, e l + 1 + t) := by rw [mul_pow]; ring
  constructor
  · intro e
    set E : ℕ := ∑ l, e l
    set a0 : ℕ := e i
    set f : ℕ → ℕ → ℂ := fun n t => A n (Function.update e i (a0 + 1 + t)) *
      (((m n * (a0 + 1 + t) * ((a0 + t).factorial * (m n).ascFactorial E) : ℕ) : ℂ) /
        ((a0.factorial * (m n + 1).ascFactorial (E + 1 + t) : ℕ) : ℂ))
    set g : ℕ → ℂ := fun t => if t = 0 then ((a0 : ℂ) + 1) * a (Function.update e i (a0 + 1)) else 0
    obtain ⟨K, hK⟩ := h.2 4 (by norm_num)
    have hK0 : 0 ≤ max K 0 := le_max_right _ _
    have hbound : Summable fun t : ℕ => max K 0 * (2 * (4 : ℝ)⁻¹) ^ (E + 1 + t) := by
      have hg : Summable fun t : ℕ => ((2 : ℝ)⁻¹) ^ t :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (hg.mul_left (max K 0 * ((2 : ℝ)⁻¹) ^ (E + 1))).congr fun t => ?_
      rw [show (2 : ℝ) * (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, pow_add]; ring
    have hlim_t : ∀ t : ℕ, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
      intro t
      cases t with
      | zero =>
        change Tendsto (fun n => A n (Function.update e i (a0 + 1 + 0)) *
          (((m n * (a0 + 1 + 0) * ((a0 + 0).factorial * (m n).ascFactorial E) : ℕ) : ℂ) /
            ((a0.factorial * (m n + 1).ascFactorial (E + 1 + 0) : ℕ) : ℂ))) atTop
          (𝓝 (((a0 : ℂ) + 1) * a (Function.update e i (a0 + 1))))
        have hmul := (h.1 (Function.update e i (a0 + 1))).mul
          (tendsto_derF_coeff_zero (a := a0) (E := E) hm)
        rw [mul_comm] at hmul
        simpa only [Nat.add_zero] using hmul
      | succ t' =>
        change Tendsto (fun n => A n (Function.update e i (a0 + 1 + (t' + 1))) *
          (((m n * (a0 + 1 + (t' + 1)) * ((a0 + (t' + 1)).factorial * (m n).ascFactorial E) : ℕ) : ℂ) /
            ((a0.factorial * (m n + 1).ascFactorial (E + 1 + (t' + 1)) : ℕ) : ℂ))) atTop (𝓝 0)
        have ha_le : a0 ≤ E :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hreal : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hm
        have hzero_c : Tendsto (fun n =>
            (((m n * (a0 + 1 + (t' + 1)) * ((a0 + (t' + 1)).factorial *
                (m n).ascFactorial E) : ℕ) : ℂ) /
              ((a0.factorial * (m n + 1).ascFactorial (E + 1 + (t' + 1)) : ℕ) : ℂ))) atTop
            (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hmaj : Tendsto (fun n => ((a0 + 1 + (t' + 1) : ℕ) : ℝ) ^ 2 / ((m n : ℝ) + 1))
              atTop (𝓝 0) :=
            (hreal.atTop_add tendsto_const_nhds).const_div_atTop _
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hmaj
          rw [Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast]
          refine (derF_coeff_le_div (m n) a0 E (t' + 1) ha_le (Nat.succ_pos _)).trans_eq ?_
          push_cast; rfl
        have hmul := (h.1 (Function.update e i (a0 + 1 + (t' + 1)))).mul hzero_c
        rw [mul_zero] at hmul
        exact hmul
    have hev : ∀ᶠ n in atTop, ∀ t : ℕ, ‖f n t‖ ≤ max K 0 * (2 * (4 : ℝ)⁻¹) ^ (E + 1 + t) := by
      filter_upwards [hK] with n hn t
      exact hterm_le (max K 0) hK0 4 (by norm_num) n (fun b =>
        (hn b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) e t
    have htend : Tendsto (fun n => ∑' t, f n t) atTop (𝓝 (∑' t, g t)) :=
      tendsto_tsum_of_dominated_convergence hbound hlim_t hev
    have hg_eq : ∑' t, g t = derA i a e := by
      simp only [g, tsum_ite_eq, derA, a0]
    rw [← hg_eq]
    exact htend
  · intro R hR
    obtain ⟨K, hK⟩ := h.2 (4 * R) (by linarith)
    have hK0 : 0 ≤ max K 0 := le_max_right _ _
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    refine ⟨max K 0, ?_⟩
    filter_upwards [hK] with n hn e
    have hle_t : ∀ t : ℕ,
        ‖A n (Function.update e i (e i + 1 + t)) *
          (((m n * (e i + 1 + t) * ((e i + t).factorial * (m n).ascFactorial (∑ l, e l)) : ℕ) : ℂ) /
            (((e i).factorial * (m n + 1).ascFactorial (∑ l, e l + 1 + t) : ℕ) : ℂ))‖ ≤
          max K 0 * R⁻¹ ^ (∑ l, e l) * ((2 : ℝ)⁻¹) ^ (t + 1) := by
      intro t
      refine (hterm_le (max K 0) hK0 (4 * R) (by linarith) n (fun b =>
        (hn b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) e t).trans ?_
      have hrate : (2 : ℝ) * (4 * R)⁻¹ = (2 : ℝ)⁻¹ * R⁻¹ := by field_simp; norm_num
      rw [hrate, mul_pow, pow_add (2 : ℝ)⁻¹, pow_add (2 : ℝ)⁻¹, pow_add R⁻¹, pow_add R⁻¹]
      have h1 : ((2 : ℝ)⁻¹) ^ (∑ l, e l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : R⁻¹ ^ (1 + t) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
      calc max K 0 * (((2 : ℝ)⁻¹) ^ (∑ l, e l) * ((2 : ℝ)⁻¹) ^ 1 * ((2 : ℝ)⁻¹) ^ t *
              (R⁻¹ ^ (∑ l, e l) * R⁻¹ ^ 1 * R⁻¹ ^ t))
          = max K 0 * R⁻¹ ^ (∑ l, e l) * ((2 : ℝ)⁻¹) ^ (t + 1) *
              (((2 : ℝ)⁻¹) ^ (∑ l, e l) * R⁻¹ ^ (1 + t)) := by rw [pow_add, pow_succ]; ring
        _ ≤ max K 0 * R⁻¹ ^ (∑ l, e l) * ((2 : ℝ)⁻¹) ^ (t + 1) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
                _ = 1 := one_mul 1
        _ = _ := mul_one _
    have hg : Summable fun t : ℕ => ((2 : ℝ)⁻¹) ^ (t + 1) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    have hbound2 : Summable fun t : ℕ => max K 0 * R⁻¹ ^ (∑ l, e l) * ((2 : ℝ)⁻¹) ^ (t + 1) :=
      hg.mul_left _
    have hsum_norm : Summable fun t : ℕ =>
        ‖A n (Function.update e i (e i + 1 + t)) *
          (((m n * (e i + 1 + t) * ((e i + t).factorial * (m n).ascFactorial (∑ l, e l)) : ℕ) : ℂ) /
            (((e i).factorial * (m n + 1).ascFactorial (∑ l, e l + 1 + t) : ℕ) : ℂ))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_t hbound2
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    calc ∑' t : ℕ, ‖_‖
        ≤ ∑' t : ℕ, max K 0 * R⁻¹ ^ (∑ l, e l) * ((2 : ℝ)⁻¹) ^ (t + 1) :=
          hsum_norm.tsum_le_tsum hle_t hbound2
      _ = max K 0 * R⁻¹ ^ (∑ l, e l) * ∑' t : ℕ, ((2 : ℝ)⁻¹) ^ (t + 1) := tsum_mul_left
      _ = max K 0 * R⁻¹ ^ (∑ l, e l) * 1 := by
          congr 1
          have hgeom := tsum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
          have : (∑' t : ℕ, ((2 : ℝ)⁻¹) ^ (t + 1)) = (2 : ℝ)⁻¹ * ∑' t : ℕ, ((2 : ℝ)⁻¹) ^ t := by
            rw [← tsum_mul_left]; congr 1; ext t; rw [pow_succ']
          rw [this, hgeom]; norm_num
      _ = max K 0 * R⁻¹ ^ (∑ l, e l) := mul_one _

private theorem conv_finsetSum {ι : Type*} {j : ℕ} (s : Finset ι)
    {A : ι → ℕ → Arr j} {a : ι → Arr j} (hA : ∀ i ∈ s, Conv (A i) (a i)) :
    Conv (fun n => ∑ i ∈ s, A i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    constructor
    · intro b
      simp
    · intro R hR
      refine ⟨0, Filter.Eventually.of_forall (fun n b => ?_)⟩
      simp only [Finset.sum_empty, Pi.zero_apply, norm_zero]
      have hpow : (0:ℝ) ≤ (R⁻¹) ^ (∑ l, b l) :=
        pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hR)) _
      simp [hpow]
  | insert i s hi ih =>
    have hconv_i := hA i (Finset.mem_insert_self i s)
    have hconv_s : Conv (fun n => ∑ k ∈ s, A k n) (∑ k ∈ s, a k) :=
      ih (fun k hk => hA k (Finset.mem_insert_of_mem hk))
    constructor
    · intro b
      have h1 : ∀ n, (∑ k ∈ insert i s, A k n) b = A i n b + ∑ k ∈ s, A k n b := by
        intro n
        rw [Finset.sum_insert hi]
        simp [Pi.add_apply, Finset.sum_apply]
      have h2 : (∑ k ∈ insert i s, a k) b = a i b + ∑ k ∈ s, a k b := by
        rw [Finset.sum_insert hi]
        simp [Pi.add_apply, Finset.sum_apply]
      simp only [h1, h2]
      have htmp : Tendsto (fun n => ∑ k ∈ s, A k n b) atTop (𝓝 (∑ k ∈ s, a k b)) := by
        have h := hconv_s.1 b
        simp only [Finset.sum_apply] at h
        exact h
      exact (hconv_i.1 b).add htmp
    · intro R hR
      obtain ⟨K1, hK1⟩ := hconv_i.2 R hR
      obtain ⟨K2, hK2⟩ := hconv_s.2 R hR
      refine ⟨max K1 0 + max K2 0, ?_⟩
      filter_upwards [hK1, hK2] with n hn1 hn2 b
      have h1 : (∑ k ∈ insert i s, A k n) b = A i n b + ∑ k ∈ s, A k n b := by
        rw [Finset.sum_insert hi]
        simp [Pi.add_apply, Finset.sum_apply]
      rw [h1]
      have hnorm1 : ‖A i n b‖ ≤ max K1 0 * (R⁻¹) ^ (∑ l, b l) :=
        (hn1 b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hR)) _))
      have hnorm2 : ‖∑ k ∈ s, A k n b‖ ≤ max K2 0 * (R⁻¹) ^ (∑ l, b l) := by
        have htmp : (∑ k ∈ s, A k n) b = ∑ k ∈ s, A k n b := by
          simp [Finset.sum_apply]
        rw [← htmp]
        exact (hn2 b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hR)) _))
      calc ‖A i n b + ∑ k ∈ s, A k n b‖ ≤ ‖A i n b‖ + ‖∑ k ∈ s, A k n b‖ := norm_add_le _ _
        _ ≤ (max K1 0 + max K2 0) * (R⁻¹) ^ (∑ l, b l) := by
          rw [add_mul]
          exact add_le_add hnorm1 hnorm2

theorem convF_opI0 {Φ : ℕ → Fam} {Ψ : Fam} (h : ConvF Φ Ψ) : ConvF (fun n => opI0 (Φ n)) (opI0 Ψ) := by
  intro j s
  have hsum : Conv (fun n => ∑ i : Fin (j + 1), insG i (Φ n (j + 1) (i, s)))
      (∑ i : Fin (j + 1), insG i (Ψ (j + 1) (i, s))) := by
    refine conv_finsetSum Finset.univ (fun i _ => ?_)
    exact conv_insG i (h (j + 1) (i, s))
  exact hsum

theorem convF_opIF {ξ : ℤ} {Φ : ℕ → Fam} {Ψ : Fam} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : ConvF Φ Ψ) : ConvF (fun n => opIF ξ (m n) (Φ n)) (opI ξ Ψ) := by
  have hM : Tendsto (fun n => m n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hm
  have hzeta : Tendsto (fun n => (zeta ξ (m n))⁻¹) atTop (𝓝 1) := by
    have hreal : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
    have hinv : Tendsto (fun n => ((m n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hreal
    have harg : Tendsto (fun n => (2 * Real.pi * Complex.I * ξ) / (m n : ℂ)) atTop (𝓝 0) := by
      have hc0 : Tendsto (fun n => (2 * Real.pi * Complex.I * ξ) * (((m n : ℝ))⁻¹ : ℂ)) atTop
          (𝓝 ((2 * Real.pi * Complex.I * ξ) * 0)) :=
        tendsto_const_nhds.mul <| by
          have h0 := (Complex.continuous_ofReal.tendsto 0).comp hinv
          simpa [Function.comp_def] using h0
      rw [mul_zero] at hc0
      exact hc0.congr fun n => by simp [div_eq_mul_inv]
    have hexp := (Complex.continuous_exp.tendsto 0).comp harg
    rw [Complex.exp_zero] at hexp
    exact hexp.congr fun n => by simp [Function.comp_def, zeta, ← Complex.exp_neg, neg_div]
  intro j s
  refine conv_finsetSum Finset.univ fun i _ => ?_
  have hchi := conv_chiF (j := j + 1) ξ (t := i.1 + 1) (by omega) hm (fun _ => Or.inr rfl)
  have hmul := conv_mulF hM hchi (h (j + 1) (i, s))
  have hsmul := conv_smul hzeta hmul
  rw [one_smul] at hsmul
  exact conv_insG i hsmul

theorem convF_opDF {ξ : ℤ} (hξ : ξ ≠ 0) {Φ : ℕ → Fam} {Ψ : Fam} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (h : ConvF Φ Ψ) : ConvF (fun n => opDF ξ (m n) (Φ n)) (opD ξ Ψ) := by
  intro j s
  refine conv_finsetSum Finset.univ fun i _ => ?_
  exact conv_mulF hm (conv_gapF hξ i hm) (conv_derF i hm (h j s))

theorem convF_add {Φ Φ' : ℕ → Fam} {Ψ Ψ' : Fam} (h : ConvF Φ Ψ) (h' : ConvF Φ' Ψ') :
    ConvF (fun n => Φ n + Φ' n) (Ψ + Ψ') := by
  intro j s
  obtain ⟨h1, h2⟩ := h j s
  obtain ⟨h1', h2'⟩ := h' j s
  constructor
  · intro b
    simp only [Pi.add_apply, Fam]
    exact (h1 b).add (h1' b)
  · intro R hR
    obtain ⟨K, hK⟩ := h2 R hR
    obtain ⟨K', hK'⟩ := h2' R hR
    refine ⟨K + K', ?_⟩
    filter_upwards [hK, hK'] with n hn hn' b
    simp only [Pi.add_apply]
    calc ‖Φ n j s b + Φ' n j s b‖ ≤ ‖Φ n j s b‖ + ‖Φ' n j s b‖ := norm_add_le _ _
      _ ≤ (K + K') * (R⁻¹) ^ (∑ i, b i) := by
        rw [add_mul]
        exact add_le_add (hn b) (hn' b)

theorem convF_smul {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀)) {Φ : ℕ → Fam} {Ψ : Fam}
    (h : ConvF Φ Ψ) : ConvF (fun n => c n • Φ n) (c₀ • Ψ) := by
  intro j s
  obtain ⟨h1, h2⟩ := h j s
  constructor
  · intro b
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hc.mul (h1 b)
  · intro R hR
    obtain ⟨K, hK⟩ := h2 R hR
    -- eventually ‖c n‖ ≤ ‖c₀‖ + 1
    have hcbound : ∀ᶠ n in atTop, ‖c n‖ ≤ ‖c₀‖ + 1 := by
      have hlim := hc.norm
      have hlt : ‖c₀‖ < ‖c₀‖ + 1 := by linarith
      exact (hlim.eventually (eventually_lt_nhds hlt)).mono (fun n hn => hn.le)
    refine ⟨(‖c₀‖ + 1) * max K 0, ?_⟩
    filter_upwards [hK, hcbound] with n hn hcn b
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖c n‖ * ‖Φ n j s b‖ ≤ (‖c₀‖ + 1) * (max K 0 * (R⁻¹) ^ (∑ i, b i)) := by
          have hpow : (0:ℝ) ≤ (R⁻¹) ^ (∑ i, b i) :=
            pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hR)) _
          have hle2 : ‖Φ n j s b‖ ≤ max K 0 * (R⁻¹) ^ (∑ i, b i) :=
            (hn b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
          exact mul_le_mul hcn hle2 (norm_nonneg _) (by positivity)
      _ = ((‖c₀‖ + 1) * max K 0) * (R⁻¹) ^ (∑ i, b i) := by ring

theorem convF_const {Φ : Fam} (hΦ : ∀ j s, Dec (Φ j s)) :
    ConvF (fun _ => Φ) Φ := by
  intro j s
  refine ⟨fun _ => tendsto_const_nhds, fun R hR => ?_⟩
  obtain ⟨K, hK⟩ := hΦ j s R hR
  exact ⟨K, Filter.Eventually.of_forall fun _ => hK⟩

private theorem summable_prod_mul {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    Summable fun x : ι × κ => f x.1 * g x.2 :=
  hf.mul_of_nonneg hg hf0 hg0

private theorem summable_pow_sum_fin : ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r < 1 →
    Summable fun b : Fin n → ℕ => r ^ (∑ i, b i)
  | 0, _, _, _ => (hasSum_fintype _).summable
  | n + 1, r, hr0, hr1 => by
    have ih := summable_pow_sum_fin (n := n) (r := r) hr0 hr1
    have hgeo : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 hr1
    have hprod := ih.mul_of_nonneg hgeo (fun b => pow_nonneg hr0 _) (fun k => pow_nonneg hr0 _)
    set e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.insertNthEquiv (fun _ => ℕ) 0 with he
    rw [← e.summable_iff]
    refine (hgeo.mul_of_nonneg ih (fun k => pow_nonneg hr0 _) (fun b => pow_nonneg hr0 _)).congr
      (fun p => ?_)
    obtain ⟨k, b⟩ := p
    show r ^ k * r ^ (∑ x, b x) = r ^ (∑ i, (Fin.insertNthEquiv (fun _ => ℕ) 0 (k, b)) i)
    rw [Fin.sum_univ_succ]
    simp [pow_add, mul_comm, Fin.insertNth]

private theorem summable_pow_sum {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun b : ι → ℕ => r ^ (∑ i, b i) := by
  classical
  have e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 : Summable fun b : Fin (Fintype.card ι) → ℕ => r ^ (∑ i, b i) :=
    summable_pow_sum_fin hr0 hr1
  set ee : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.piCongrLeft (fun _ => ℕ) e with hee
  have h3 : Summable fun c : Fin (Fintype.card ι) → ℕ => r ^ (∑ i, c (e i)) := by
    refine h1.congr (fun c => ?_)
    congr 1
    exact (e.sum_comp c).symm
  have h4 := ee.summable_iff.mpr h3
  refine h4.congr (fun b => ?_)
  show r ^ (∑ i, (ee b) (e i)) = r ^ (∑ i, b i)
  have hb : ∀ i, ee b (e i) = b i := by
    intro i
    rw [hee]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℕ) e b i
  rw [Finset.sum_congr rfl (fun i _ => hb i)]

theorem tendsto_valE {Φ : ℕ → Fam} {Ψ : Fam} (h : ConvF Φ Ψ) :
    Tendsto (fun n => valE (Φ n)) atTop (𝓝 (valE Ψ)) := by
  obtain ⟨K, hK⟩ := (h 0 ()).2 2 (by norm_num)
  have hbound : Summable (fun b : Fin (0 + 1) → ℕ => max K 0 * ((2 : ℝ)⁻¹) ^ (∑ i, b i)) := by
    have hs : Summable fun b : Fin (0 + 1) → ℕ => ((2 : ℝ)⁻¹) ^ (∑ i, b i) := by
      apply summable_pow_sum (by norm_num) (by norm_num)
    exact hs.mul_left _
  unfold valE
  refine tendsto_tsum_of_dominated_convergence hbound (fun b => (h 0 ()).1 b) ?_
  filter_upwards [hK] with n hn b
  calc ‖Φ n 0 () b‖ ≤ K * ((2 : ℝ)⁻¹) ^ (∑ i, b i) := hn b
    _ ≤ max K 0 * ((2 : ℝ)⁻¹) ^ (∑ i, b i) := by
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by norm_num) _)

end LehmerLim
