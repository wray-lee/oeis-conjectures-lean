import Mathlib.Algebra.BigOperators.Fin
import Proofs.Conj3W_Model
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# r93 α=3 chain split (group A)

`w3_bound`, `w3_partition`, `w3_chain_card`, `w3_split`, `w3_count`.
-/

namespace Leaper
open Equiv

/-! ## Bounds and the residue partition -/

theorem w3_add_mul_lt {a b c k : ℕ} (h : a < b) : a + c*k < b + c*(k+1) := by
  rw [Nat.mul_succ]; omega

theorem w3_bound {d r j : ℕ} (hp : 0 < r) (hr : r < d) (hj : j < r) (i : ℕ) :
    (j + r*i < d-r ↔ i < w3Len d r j) ∧ (j + r*i < d ↔ i ≤ w3Len d r j) := by
  have ht : (d-r) % r < r := Nat.mod_lt _ hp
  have hdiv : r*((d-r)/r) + (d-r) % r = d-r := Nat.div_add_mod (d-r) r
  have hd : r*((d-r)/r) + (d-r) % r + r = d := by omega
  set t := (d-r) % r
  set q := (d-r) / r
  have addL : ∀ k, j + r*k < r*q + t ↔ k < q ∨ k = q ∧ j < t := by
    intro k
    constructor
    · intro h
      rcases lt_trichotomy k q with hi | hi | hi
      · exact Or.inl hi
      · right; subst hi; exact ⟨rfl, by omega⟩
      · exfalso
        have he : q + 1 ≤ k := hi
        have a : r*(q+1) ≤ r*k := Nat.mul_le_mul_left r he
        have m : r*(q+1) = t + r*q + (r - t) := by rw [Nat.mul_succ]; omega
        omega
    · rintro (hi | ⟨rfl, hj'⟩)
      · have a : j + r*k < t + r*(k+1) := by rw [Nat.mul_succ]; omega
        have b : r*(k+1) ≤ r*q := Nat.mul_le_mul_left r hi
        omega
      · omega
  have addR : ∀ k, j + r*k < r*q + t + r ↔ k ≤ q ∨ k = q + 1 ∧ j < t := by
    intro k
    constructor
    · intro h
      rcases lt_trichotomy k (q+1) with hi | hi | hi
      · left; omega
      · right; subst hi
        refine ⟨rfl, ?_⟩
        rw [Nat.mul_succ r q] at h
        omega
      · exfalso
        have he : q + 2 ≤ k := by omega
        have a : r*(q+2) ≤ r*k := Nat.mul_le_mul_left r he
        have m1 : r*(q+2) = r*(q+1) + r := Nat.mul_succ r (q+1)
        have m2 : r*(q+1) = r*q + r := Nat.mul_succ r q
        omega
    · rintro (hi | ⟨rfl, hj'⟩)
      · have a : j + r*k < t + r*(k+1) := by rw [Nat.mul_succ]; omega
        have b : r*(k+1) ≤ r*(q+1) := Nat.mul_le_mul_left r (Nat.add_le_add_right hi 1)
        have m : r*(q+1) = r*q + r := Nat.mul_succ r q
        omega
      · rw [Nat.mul_succ r q]
        omega
  have key2 : i ≤ q ∨ i = q + 1 ∧ j < t ↔ i ≤ q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  unfold w3Len
  change (j + r*i < d-r ↔ i < q + (if j < t then 1 else 0)) ∧
    (j + r*i < d ↔ i ≤ q + (if j < t then 1 else 0))
  have ltQ : (i < q ∨ i = q ∧ j < t) ↔ i < q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  exact ⟨by rw [← hdiv, addL i]; exact ltQ, by rw [← hd, addR i]; exact key2⟩

theorem w3_partition {d r : ℕ} (hp : 0 < r) (hr : r < d) (x : ℕ) (hx : x < d) :
    ∃! p : ℕ × ℕ, p.1 < r ∧ p.2 ≤ w3Len d r p.1 ∧ x = p.1 + r*p.2 := by
  refine ⟨(x % r, x / r), ⟨Nat.mod_lt x hp, ?_, (Nat.mod_add_div x r).symm⟩, ?_⟩
  · have h : x % r + r * (x / r) < d := by rw [Nat.mod_add_div]; exact hx
    exact (w3_bound hp hr (Nat.mod_lt x hp) (x / r)).2.mp h
  · rintro ⟨j, i⟩ ⟨hj, hi, rfl⟩
    have e1 : (j + r*i) % r = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have e2 : (j + r*i) / r = i := by
      rw [Nat.add_mul_div_left j i hp, Nat.div_eq_of_lt hj, Nat.zero_add]
    exact Prod.ext (by rw [e1]) (by rw [e2])

private def w3Pos {h : ℕ} (f : Fin h → Fin 10) (i : ℕ) : w3Letter :=
  if hi : i < h then (f ⟨i,hi⟩).castSucc else 10

private def w3Path {h : ℕ} (b : Bool) (f : Fin h → Fin 10) :=
  ∀ i ≤ h, (if i = 0 then b else w3Right (w3Pos f (i-1))) ≠ w3Left (w3Pos f i)

private theorem w3_cons {h : ℕ} (b : Bool) (x : Fin 10) (f : Fin h → Fin 10) :
    w3Path b (Fin.cons x f) ↔ b ≠ w3Left x.castSucc ∧ w3Path (w3Right x.castSucc) f := by
  let g : Fin (h+1) → Fin 10 := Fin.cons x f
  have z : w3Pos g 0 = x.castSucc := by simp [w3Pos,g]
  have s (i : ℕ) : w3Pos g (i+1) = w3Pos f i := by
    by_cases hi : i < h
    · rw [w3Pos, dif_pos (by omega), w3Pos, dif_pos hi]
      exact congrArg Fin.castSucc (Fin.cons_succ (α := fun _ => Fin 10) x f ⟨i,hi⟩)
    · simp [w3Pos,hi]
  have a (i : ℕ) : w3Right (w3Pos g i) =
      (if i = 0 then w3Right x.castSucc else w3Right (w3Pos f (i-1))) := by
    cases i <;> simp [z,s]
  change w3Path b g ↔ _
  constructor
  · intro H
    exact ⟨by simpa [z] using H 0 (by omega), fun i hi => by
      simpa [s,a] using H (i+1) (by omega)⟩
  · rintro ⟨u,v⟩ (_|i) hi
    · simpa [z] using u
    · simpa [s,a] using v i (by omega)

private def w3C (h : ℕ) (b : Bool) := {f : Fin h → Fin 10 // w3Path b f}

private theorem w3_rec (h : ℕ) (b : Bool) :
    Nat.card {f : Fin (h+1) → Fin 10 // w3Path b f} =
    ∑ x : Fin 10, if b = w3Left x.castSucc then 0 else
      Nat.card {f : Fin h → Fin 10 // w3Path (w3Right x.castSucc) f} := by
  let p := fun (x : Fin 10) (f : Fin h → Fin 10) =>
    b ≠ w3Left x.castSucc ∧ w3Path (w3Right x.castSucc) f
  have e : {y : Fin 10 × (Fin h → Fin 10) // p y.1 y.2} ≃
      {f : Fin (h+1) → Fin 10 // w3Path b f} :=
    (Fin.consEquiv (fun _ : Fin (h+1) => Fin 10)).subtypeEquiv fun y => (w3_cons b y.1 y.2).symm
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : b = w3Left x.castSucc <;> simp [p,hx]

private theorem w3_both (h : ℕ) :
    Nat.card {f : Fin h → Fin 10 // w3Path true f} = g3 h ∧
    Nat.card {f : Fin h → Fin 10 // w3Path false f} = w3E h := by
  induction h with
  | zero =>
    have e (f : Fin 0 → Fin 10) (b : Bool) : w3Path b f ↔ b = true := by
      simp [w3Path,w3Pos,w3_B.1]
    simp [e,g3,w3E]
  | succ h ih =>
    have C (b : Bool) : Nat.card {f : Fin h → Fin 10 // w3Path b f} =
        if b then g3 h else w3E h := by cases b; exact ih.2; exact ih.1
    rw [w3_rec,w3_rec,(w3_step h).1,(w3_step h).2]
    simp only [C,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (g3 h + (g3 h + (w3E h + (0 + (g3 h + (w3E h + (w3E h + (0 + (0 + (0 + 0))))))))) = _ ∧
      0 + (0 + (0 + (g3 h + (0 + (0 + (0 + (g3 h + (g3 h + (w3E h + 0))))))))) = _)
    omega

theorem w3_chain_card (h : ℕ) : Nat.card {f : Fin h → Fin 10 // w3Chain h f} = g3 h := by
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) (w3_both h).1
  intro f
  unfold w3Chain w3Path w3Compat w3Pos
  simp only [apply_ite w3Right,w3_B.2]

#print axioms w3_chain_card
end Leaper

namespace Leaper
#print axioms w3_bound
#print axioms w3_partition
end Leaper
