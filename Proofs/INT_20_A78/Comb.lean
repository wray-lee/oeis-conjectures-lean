import Proofs.INT_20_A78.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.SuccPred

/-!
# `P N` is the generating function of 3-distinct, 3-flat partitions

Source (§1): a partition is *m-distinct* if each nonzero part is repeated fewer than `m`
times, and *t-flat* if consecutive parts differ by strictly less than `t`, "including the final
positive difference" (so the smallest part is less than `t`). `P^{3,3;≤N}_{D,F}(q)` counts the
3-distinct, 3-flat partitions with largest part at most `N`.

A partition with parts in `{1, …, N}` is encoded by its multiplicity function
`m : Fin N → Fin 3`, where `m i` is the number of parts equal to `i + 1` (at most 2, which is
3-distinctness). It is 3-flat iff every part `s ≥ 3` has another part `s'` with
`s - 2 ≤ s' < s`. Its size is `∑ (i + 1) m i`.
-/

open Polynomial Finset

namespace INT20A78

/-- 3-flatness of the partition with multiplicities `m` (part `i + 1` occurs `m i` times). -/
def Flat {N : ℕ} (m : Fin N → Fin 3) : Prop :=
  ∀ i : Fin N, m i ≠ 0 → 2 ≤ (i : ℕ) → ∃ j : Fin N, m j ≠ 0 ∧ (i : ℕ) ≤ j + 2 ∧ (j : ℕ) < i

instance {N : ℕ} : DecidablePred (@Flat N) := fun m => by unfold Flat; infer_instance

/-- the number partitioned -/
def weight {N : ℕ} (m : Fin N → Fin 3) : ℕ := ∑ i : Fin N, ((i : ℕ) + 1) * (m i : ℕ)

/-- generating function of 3-distinct, 3-flat partitions with largest part at most `N` -/
noncomputable def gf (N : ℕ) : ℤ[X] := ∑ m ∈ univ.filter (@Flat N), X ^ weight m

lemma gf_eq (N : ℕ) : gf N = ∑ m : Fin N → Fin 3, if Flat m then X ^ weight m else 0 := by
  rw [gf, sum_filter]

lemma weight_snoc {n : ℕ} (m : Fin n → Fin 3) (a : Fin 3) :
    weight (Fin.snoc m a : Fin (n + 1) → Fin 3) = weight m + (n + 1) * (a : ℕ) := by
  simp [weight, Fin.sum_univ_castSucc]

/-- `Cnd n m`: some part of `m` equals `n - 1` or `n`, so a part `n + 1` may be added. -/
def Cnd (n : ℕ) (m : Fin n → Fin 3) : Prop := ∃ j : Fin n, m j ≠ 0 ∧ n ≤ (j : ℕ) + 2

instance (n : ℕ) : DecidablePred (Cnd n) := fun m => by unfold Cnd; infer_instance

lemma flat_snoc {n : ℕ} (m : Fin n → Fin 3) (a : Fin 3) :
    Flat (Fin.snoc m a : Fin (n + 1) → Fin 3) ↔
      Flat m ∧ (a ≠ 0 → 2 ≤ n → Cnd n m) := by
  have hlt : ∀ i : Fin n, ¬ n < (i : ℕ) := fun i => by have := i.isLt; omega
  simp only [Flat, Cnd, Fin.forall_fin_succ', Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, hlt, lt_irrefl, and_false, or_false, Fin.is_lt, and_true]

lemma sum_snoc {n : ℕ} (F : (Fin (n + 1) → Fin 3) → ℤ[X]) :
    ∑ f, F f = ∑ a : Fin 3, ∑ m : Fin n → Fin 3, F (Fin.snoc m a) := by
  rw [← (Fin.snocEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  rfl

lemma gf_succ (n : ℕ) : gf (n + 1) = gf n + (X ^ (n + 1) + X ^ (2 * (n + 1))) *
    ∑ m : Fin n → Fin 3, if Flat m ∧ (2 ≤ n → Cnd n m) then X ^ weight m else 0 := by
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  rw [gf_eq, gf_eq, sum_snoc, Fin.sum_univ_three]
  simp only [flat_snoc, weight_snoc, ne_eq, not_true_eq_false, false_implies, and_true,
    Fin.val_zero, mul_zero, add_zero, h1, h2, not_false_eq_true, true_implies, Fin.val_one,
    Fin.val_two, mul_one, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> first | ring | (exfalso; tauto)

lemma not_cnd_two {k : ℕ} (m : Fin k → Fin 3) (a b : Fin 3) :
    ¬ Cnd (k + 2) (Fin.snoc (Fin.snoc m b : Fin (k + 1) → Fin 3) a : Fin (k + 2) → Fin 3) ↔
      a = 0 ∧ b = 0 := by
  have hlt : ∀ i : Fin k, ¬ k + 2 ≤ (i : ℕ) + 2 := fun i => by have := i.isLt; omega
  simp only [Cnd, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, hlt, and_false, exists_false, false_or, le_refl, and_true]
  tauto

lemma sum_not (k : ℕ) : (∑ m : Fin (k + 2) → Fin 3,
    if Flat m ∧ ¬ Cnd (k + 2) m then X ^ weight m else 0) = gf k := by
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  rw [gf_eq, sum_snoc]
  simp_rw [sum_snoc (n := k), not_cnd_two, flat_snoc, weight_snoc]
  simp [Fin.sum_univ_three, h1, h2]

lemma gf_rec (n : ℕ) : gf (n + 3) = (1 + X ^ (n + 3) + X ^ (2 * (n + 3))) * gf (n + 2)
    - (X ^ (n + 3) + X ^ (2 * (n + 3))) * gf n := by
  have hsplit : gf (n + 2) = (∑ m : Fin (n + 2) → Fin 3,
      if Flat m ∧ (2 ≤ n + 2 → Cnd (n + 2) m) then X ^ weight m else 0) + gf n := by
    rw [← sum_not n, gf_eq, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hF : Flat m <;> by_cases hC : Cnd (n + 2) m <;> simp [hF, hC]
  rw [gf_succ, hsplit]
  ring

lemma gf_zero : gf 0 = 1 := by
  simp [gf_eq, Flat, weight]

theorem gf_eq_P (N : ℕ) : gf N = P N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih with
    | 0, _ => rw [gf_zero, P_zero]
    | 1, _ =>
      rw [gf_succ, gf_zero, P_one]
      simp [Flat, weight]
      ring
    | 2, _ =>
      have h1 : gf 1 = 1 + X + X ^ 2 := by
        rw [gf_succ, gf_zero]; simp [Flat, weight]; ring
      rw [gf_succ, P_two]
      simp only [show ¬ (2 ≤ 1) by omega, false_implies, and_true]
      rw [← gf_eq, h1]
      ring
    | n + 3, ih =>
      rw [gf_rec, P_rec, ih (n + 2) (by omega), ih n (by omega)]

end INT20A78
