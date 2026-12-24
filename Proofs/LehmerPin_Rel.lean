import Proofs.LehmerPin_Tail
import Mathlib.Algebra.Polynomial.Roots

/-!
# Relations between states with different numbers of letters

A linear relation between two states that is respected by insertions and motions is respected by
words of operators (`Resp.wRun`). Two such relations remove the last letter, or the last two letters.
-/

open Finset Module

namespace LehmerLim

/-- A linear relation that is respected by the operators. -/
structure Resp (k k' : ℕ) (R : Submodule ℂ (Wv × Wv)) : Prop where
  ins : ∀ (η : ℤ) (v v' : Wv), (v, v') ∈ R → (insW k η v, insW k' η v') ∈ R
  mot : ∀ ξ : ℤ, ξ ≠ 0 → ∀ v v' : Wv, (v, v') ∈ R → (motW ξ v, motW ξ v') ∈ R

namespace Resp

variable {k k' : ℕ} {R : Submodule ℂ (Wv × Wv)} (h : Resp k k' R)
include h

lemma pow (n : ℕ) {v v' : Wv} (hv : (v, v') ∈ R) :
    ((insW k 0 ^ n : End ℂ Wv) v, (insW k' 0 ^ n : End ℂ Wv) v') ∈ R := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact h.ins 0 _ _ ih

lemma ex (t : ℂ) {v v' : Wv} (hv : (v, v') ∈ R) :
    (LehmerLim.ex (insW k 0) t v, LehmerLim.ex (insW k' 0) t v') ∈ R := by
  have h1 : insW k 0 ^ (k + k' + 1) = 0 := pow_eq_zero_of_le (by omega) (insW_nilpotent k)
  have h2 : insW k' 0 ^ (k + k' + 1) = 0 := pow_eq_zero_of_le (by omega) (insW_nilpotent k')
  rw [ex_eq_sum h1, ex_eq_sum h2, LinearMap.sum_apply, LinearMap.sum_apply]
  have h3 := R.sum_mem (t := range (k + k' + 1)) fun i _ =>
    R.smul_mem (t ^ i / (i.factorial : ℂ)) (h.pow i hv)
  convert h3 using 1
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

lemma wRun (b : ℝ) : ∀ (l : List (ℤ × ℝ)) (y₀ : ℝ), (∀ q ∈ l, q.1 ≠ 0) → ∀ {v v' : Wv},
    (v, v') ∈ R → (LehmerLim.wRun k b y₀ l v, LehmerLim.wRun k' b y₀ l v') ∈ R
  | [], y₀, _, v, v', hv => h.ex _ hv
  | (ξ, y) :: l, y₀, hl, v, v', hv => by
    have h1 := h.ex ((y₀ - y : ℝ) : ℂ) hv
    exact wRun b l y (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (R.add_mem (h.ins ξ _ _ h1)
        (R.smul_mem (y : ℂ)⁻¹ (h.mot ξ (hl (ξ, y) List.mem_cons_self) _ _ h1)))

end Resp

/-! ### The last letter has frequency `0` -/

/-- The first state is the second one with a last letter of frequency `0`. -/
def lastRel : Submodule ℂ (Wv × Wv) where
  carrier := {p | ∀ (j : ℕ) (a : Fin j → ℤ) (b : ℤ),
    p.1 (j + 1) (Fin.snoc (α := fun _ => ℤ) a b) = if b = 0 then p.2 j a else 0}
  zero_mem' := fun j a b => by simp
  add_mem' := fun {p q} hp hq j a b => by
    rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, hp, hq]
    split_ifs <;> simp
  smul_mem' := fun c p hp j a b => by
    rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, hp]
    split_ifs <;> simp

lemma resp_last (m : ℕ) : Resp (m + 1) m lastRel where
  ins η v v' hv j a b := by
    replace hv : ∀ (j : ℕ) (a : Fin j → ℤ) (b : ℤ),
      v (j + 1) (Fin.snoc (α := fun _ => ℤ) a b) = if b = 0 then v' j a else 0 := hv
    change insW (m + 1) η v (j + 1) _ = if b = 0 then insW m η v' j a else 0
    rw [insW_apply, insW_apply, Fin.cons_snoc_eq_snoc_cons, hv (j + 1)]
    by_cases h : j < m
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, ite_self]
  mot ξ hξ v v' hv j a b := by
    replace hv : ∀ (j : ℕ) (a : Fin j → ℤ) (b : ℤ),
      v (j + 1) (Fin.snoc (α := fun _ => ℤ) a b) = if b = 0 then v' j a else 0 := hv
    change motW ξ v (j + 1) _ = if b = 0 then motW ξ v' j a else 0
    rw [motW_apply, Fin.sum_univ_castSucc]
    have h1 : ∀ u : Fin j, (ξ : ℂ)⁻¹ * (((Fin.snoc (α := fun _ => ℤ) a b u.castSucc : ℤ) : ℂ) *
        v (j + 1) (Fin.snoc (α := fun _ => ℤ) a b) -
        ((Fin.snoc (α := fun _ => ℤ) a b u.castSucc + ξ : ℤ) : ℂ) *
          v (j + 1) (Function.update (Fin.snoc (α := fun _ => ℤ) a b) u.castSucc
            (Fin.snoc (α := fun _ => ℤ) a b u.castSucc + ξ))) =
        if b = 0 then (ξ : ℂ)⁻¹ * ((a u : ℂ) * v' j a -
          ((a u + ξ : ℤ) : ℂ) * v' j (Function.update a u (a u + ξ))) else 0 := by
      intro u
      rw [Fin.snoc_castSucc, ← Fin.snoc_update, hv, hv]
      split_ifs <;> ring
    rw [sum_congr rfl fun u _ => h1 u, Fin.snoc_last, Fin.update_snoc_last, hv, hv]
    have h2 : (b : ℂ) * (if b = 0 then v' j a else 0) = 0 := by
      split_ifs with h
      · rw [h]; simp
      · simp
    have h3 : ((b + ξ : ℤ) : ℂ) * (if b + ξ = 0 then v' j a else 0) = 0 := by
      split_ifs with h
      · rw [h]; simp
      · simp
    rw [h2, h3, sub_zero, mul_zero, add_zero]
    split_ifs with h
    · rfl
    · exact sum_const_zero

/-! ### The last two letters -/

/-- At nonzero frequencies `b`, `c` of the last two letters the first state is the second one times
`1 / b` if `b + c = 0`, and `0` otherwise. -/
def pairRel : Submodule ℂ (Wv × Wv) where
  carrier := {p | ∀ (j : ℕ) (a : Fin j → ℤ) (b c : ℤ), b ≠ 0 → c ≠ 0 →
    (b : ℂ) * p.1 (j + 2) (Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) a b) c) =
      if b + c = 0 then p.2 j a else 0}
  zero_mem' := fun j a b c _ _ => by simp
  add_mem' := fun {p q} hp hq j a b c hb hc => by
    rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, mul_add, hp j a b c hb hc,
      hq j a b c hb hc]
    split_ifs <;> simp
  smul_mem' := fun t p hp j a b c hb hc => by
    rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      hp j a b c hb hc]
    split_ifs <;> simp

lemma resp_pair (m : ℕ) : Resp (m + 2) m pairRel where
  ins η v v' hv j a b c hb hc := by
    change (b : ℂ) * insW (m + 2) η v (j + 2) _ = if b + c = 0 then insW m η v' j a else 0
    rw [insW_apply, insW_apply, Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons]
    by_cases h : j < m
    · rw [if_pos (by omega), if_pos h]; exact hv (j + 1) _ b c hb hc
    · rw [if_neg (by omega), if_neg h, ite_self, mul_zero]
  mot ξ hξ v v' hv j a b c hb hc := by
    change (b : ℂ) * motW ξ v (j + 2) _ = if b + c = 0 then motW ξ v' j a else 0
    rw [motW_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Fin.snoc_update, Fin.update_snoc_last]
    set S : ℤ → ℤ → ℂ := fun b c =>
      v (j + 2) (Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) a b) c) with hS
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have h1 : ∀ u : Fin j, (b : ℂ) * ((ξ : ℂ)⁻¹ * ((a u : ℂ) * S b c - ((a u + ξ : ℤ) : ℂ) *
        v (j + 2) (Fin.snoc (α := fun _ => ℤ)
          (Fin.snoc (α := fun _ => ℤ) (Function.update a u (a u + ξ)) b) c))) =
        if b + c = 0 then (ξ : ℂ)⁻¹ * ((a u : ℂ) * v' j a -
          ((a u + ξ : ℤ) : ℂ) * v' j (Function.update a u (a u + ξ))) else 0 := by
      intro u
      have e1 := hv j a b c hb hc
      have e2 := hv j (Function.update a u (a u + ξ)) b c hb hc
      simp only at e1 e2
      split_ifs at e1 e2 ⊢ <;> linear_combination (ξ : ℂ)⁻¹ * (a u : ℂ) * e1 -
        (ξ : ℂ)⁻¹ * ((a u + ξ : ℤ) : ℂ) * e2
    have e0 : (b : ℂ) * S b c = if b + c = 0 then v' j a else 0 := hv j a b c hb hc
    have e1 : (b : ℂ) * (((b + ξ : ℤ) : ℂ) * S (b + ξ) c) =
        b * if b + ξ + c = 0 then v' j a else 0 := by
      by_cases h : b + ξ = 0
      · rw [h, if_neg (by omega)]; simp
      · congr 1; exact hv j a (b + ξ) c h hc
    have e2 : (b : ℂ) * (((c + ξ : ℤ) : ℂ) * S b (c + ξ)) =
        -(b * if b + ξ + c = 0 then v' j a else 0) := by
      by_cases h : c + ξ = 0
      · rw [h, if_neg (by omega)]; simp
      · have h3 := hv j a b (c + ξ) hb h
        change (b : ℂ) * S b (c + ξ) = _ at h3
        rw [mul_left_comm, h3]
        by_cases h4 : b + ξ + c = 0
        · rw [if_pos h4, if_pos (by omega)]
          have : c + ξ = -b := by omega
          rw [this]; push_cast; ring
        · rw [if_neg h4, if_neg (by omega)]; simp
    have e3 : (c : ℂ) * (if b + c = 0 then v' j a else 0) =
        -(b * if b + c = 0 then v' j a else 0) := by
      by_cases h4 : b + c = 0
      · rw [if_pos h4]
        have : c = -b := by omega
        rw [this]; push_cast; ring
      · rw [if_neg h4]; simp
    rw [mul_add, mul_add, mul_sum, sum_congr rfl fun u _ => h1 u]
    have e4 : (b : ℂ) * ((ξ : ℂ)⁻¹ * ((b : ℂ) * S b c - ((b + ξ : ℤ) : ℂ) * S (b + ξ) c)) +
        (b : ℂ) * ((ξ : ℂ)⁻¹ * ((c : ℂ) * S b c - ((c + ξ : ℤ) : ℂ) * S b (c + ξ))) = 0 := by
      linear_combination (ξ : ℂ)⁻¹ * b * e0 - (ξ : ℂ)⁻¹ * e1 + (ξ : ℂ)⁻¹ * c * e0 -
        (ξ : ℂ)⁻¹ * e2 + (ξ : ℂ)⁻¹ * e3
    rw [add_assoc]
    refine (congrArg _ e4).trans ?_
    rw [add_zero]
    split_ifs with h
    · rfl
    · exact sum_const_zero

end LehmerLim
