import Proofs.DdSeq
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# Averages over permutations

`Pr n φ` is the average of `φ` over the words of the permutations of `Fin n`.  Order invariant
functions of disjoint blocks are independent (`Pr_mul`).  A pointwise identity for descent patterns
then yields the recurrence for permutations without double descents (`Pr_free`) and a formula for
the permutations with exactly one double descent at a given place (`Pr_single`).
-/

namespace DoubleDescent

open Finset Equiv

/-! ### Independence of blocks -/

/-- The average of `φ` over the words of the permutations of `Fin n`. -/
def Pr (n : ℕ) (φ : (Fin n → ℕ) → ℚ) : ℚ :=
  (∑ σ : Perm (Fin n), φ (fun i => (σ i : ℕ))) / (n.factorial : ℚ)

/-- `φ` depends only on the relative order of the letters. -/
def OInv {n : ℕ} (φ : (Fin n → ℕ) → ℚ) : Prop :=
  ∀ g h : Fin n → ℕ, (∀ i j, g i < g j ↔ h i < h j) → φ g = φ h

theorem sum_comp_perm {n : ℕ} {φ : (Fin n → ℕ) → ℚ} (hφ : OInv φ) (g : Fin n → ℕ)
    (hg : Function.Injective g) :
    ∑ τ : Perm (Fin n), φ (fun i => g (τ i)) = ∑ τ : Perm (Fin n), φ (fun i => (τ i : ℕ)) := by
  have hm : StrictMono (g ∘ Tuple.sort g) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp (Tuple.sort g).injective)
  refine Fintype.sum_equiv (Equiv.mulLeft (Tuple.sort g)⁻¹) _ _ fun τ => hφ _ _ fun i j => ?_
  have h : ∀ x, g x = (g ∘ Tuple.sort g) ((Tuple.sort g)⁻¹ x) := fun x => by simp
  rw [h (τ i), h (τ j), hm.lt_iff_lt]
  rfl

theorem Pr_mul {a b : ℕ} {φ : (Fin a → ℕ) → ℚ} {ψ : (Fin b → ℕ) → ℚ} (hφ : OInv φ)
    (hψ : OInv ψ) : Pr (a + b) (fun W => φ (fun i => W (Fin.castAdd b i)) *
      ψ (fun i => W (Fin.natAdd a i))) = Pr a φ * Pr b ψ := by
  set S := ∑ σ : Perm (Fin (a + b)), φ (fun i => (σ (Fin.castAdd b i) : ℕ)) *
    ψ (fun i => (σ (Fin.natAdd a i) : ℕ)) with hS
  have key : (a.factorial : ℚ) * b.factorial * S = (a + b).factorial *
      ((∑ τ : Perm (Fin a), φ (fun i => (τ i : ℕ))) *
        ∑ ρ : Perm (Fin b), ψ (fun i => (ρ i : ℕ))) := by
    have h1 : ∀ (τ : Perm (Fin a)) (ρ : Perm (Fin b)), S = ∑ σ : Perm (Fin (a + b)),
        φ (fun i => (σ (Fin.castAdd b (τ i)) : ℕ)) *
          ψ (fun i => (σ (Fin.natAdd a (ρ i)) : ℕ)) := by
      intro τ ρ
      refine (Fintype.sum_equiv (Equiv.mulRight (finSumFinEquiv.permCongr (Equiv.sumCongr τ ρ)))
        _ _ fun σ => ?_).symm
      simp [Equiv.permCongr_apply]
    calc _ = ∑ τ : Perm (Fin a), ∑ ρ : Perm (Fin b), S := by
          simp [Fintype.card_perm, mul_assoc]
      _ = ∑ τ : Perm (Fin a), ∑ ρ : Perm (Fin b), ∑ σ : Perm (Fin (a + b)),
          φ (fun i => (σ (Fin.castAdd b (τ i)) : ℕ)) *
            ψ (fun i => (σ (Fin.natAdd a (ρ i)) : ℕ)) :=
          sum_congr rfl fun τ _ => sum_congr rfl fun ρ _ => h1 τ ρ
      _ = ∑ σ : Perm (Fin (a + b)), (∑ τ : Perm (Fin a), φ (fun i => (σ (Fin.castAdd b (τ i)) : ℕ))) *
            ∑ ρ : Perm (Fin b), ψ (fun i => (σ (Fin.natAdd a (ρ i)) : ℕ)) := by
          simp only [sum_mul_sum]
          symm
          rw [sum_comm]
          refine sum_congr rfl fun τ _ => ?_
          rw [sum_comm]
      _ = ∑ σ : Perm (Fin (a + b)), (∑ τ : Perm (Fin a), φ (fun i => (τ i : ℕ))) *
            ∑ ρ : Perm (Fin b), ψ (fun i => (ρ i : ℕ)) := by
          refine sum_congr rfl fun σ _ => ?_
          rw [sum_comp_perm hφ (fun i => (σ (Fin.castAdd b i) : ℕ)), sum_comp_perm hψ
            (fun i => (σ (Fin.natAdd a i) : ℕ))]
          · exact Fin.val_injective.comp (σ.injective.comp (Fin.natAdd_injective _ _))
          · exact Fin.val_injective.comp (σ.injective.comp (Fin.castAdd_injective _ _))
      _ = _ := by simp [Fintype.card_perm]
  unfold Pr
  rw [← hS, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linarith

/-! ### Descent patterns -/

/-- `D i` means that there is a descent from place `i` to place `i + 1`; no double descent inside
the places `a, ..., b - 1`. -/
def Free (D : ℕ → Prop) (a b : ℕ) : Prop := ∀ i, a ≤ i → i + 2 < b → ¬(D i ∧ D (i + 1))

/-- The places `a, ..., b - 1` are decreasing. -/
def Dec (D : ℕ → Prop) (a b : ℕ) : Prop := ∀ i, a ≤ i → i + 1 < b → D i

open Classical in
/-- Indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℚ := if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by unfold ind; exact ite_eq_left h
theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by unfold ind; exact ite_eq_right h
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem c_three (r : ℕ) : c (r + 3) = c r := by unfold c; rw [Nat.add_mod_right]

theorem c_add (r : ℕ) : c r + c (r + 1) + c (r + 2) = 0 := by
  unfold c
  have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with h | h | h
  · rw [show (r + 1) % 3 = 1 by omega, show (r + 2) % 3 = 2 by omega, h]; norm_num
  · rw [show (r + 1) % 3 = 2 by omega, show (r + 2) % 3 = 0 by omega, h]; norm_num
  · rw [show (r + 1) % 3 = 0 by omega, show (r + 2) % 3 = 1 by omega, h]; norm_num

theorem free_succ (D : ℕ → Prop) (a : ℕ) :
    Free D 0 (a + 2) ↔ Free D 0 (a + 1) ∧ ¬(1 ≤ a ∧ D (a - 1) ∧ D a) := by
  constructor
  · intro h
    refine ⟨fun i h0 h1 => h i h0 (by omega), ?_⟩
    rintro ⟨h1, h2, h3⟩
    refine h (a - 1) (by omega) (by omega) ⟨h2, ?_⟩
    rwa [show a - 1 + 1 = a by omega]
  · rintro ⟨h1, h2⟩ i h0 hi h3
    rcases Nat.lt_or_ge (i + 2) (a + 1) with h | h
    · exact h1 i h0 h h3
    · obtain rfl : a = i + 1 := by omega
      exact h2 ⟨by omega, h3⟩

theorem T_eq (D : ℕ → Prop) (a : ℕ) : ∀ r, ∑ j ∈ range (a + 1 + 1), c (r + j) *
    (ind (Free D 0 (a + 1 - j)) * ind (Dec D (a + 1 - j) (a + 1))) =
    -c (r + 2) * ind (Free D 0 (a + 1) ∧ ¬(1 ≤ a ∧ D (a - 1))) := by
  induction a with
  | zero =>
    intro r
    have h := c_add r
    rw [sum_range_succ, sum_range_one, ind_true (P := Free D 0 (0 + 1 - 0) ),
      ind_true (P := Dec D (0 + 1 - 0) (0 + 1)), ind_true (P := Free D 0 (0 + 1 - 1)),
      ind_true (P := Dec D (0 + 1 - 1) (0 + 1)), ind_true, add_zero]
    · linarith
    · exact ⟨fun i _ _ => by omega, by omega⟩
    · intro i _ _; omega
    · intro i _ _; omega
    · intro i _ _; omega
    · intro i _ _; omega
  | succ a ih =>
    intro r
    rw [sum_range_succ', Nat.sub_zero, ind_true (P := Dec D (a + 1 + 1) (a + 1 + 1))
      (fun i _ _ => by omega), mul_one, add_zero]
    by_cases hD : D a
    · have h1 : ∑ j ∈ range (a + 1 + 1), c (r + (j + 1)) * (ind (Free D 0 (a + 1 + 1 - (j + 1))) *
          ind (Dec D (a + 1 + 1 - (j + 1)) (a + 1 + 1))) = -c (r + 1 + 2) *
          ind (Free D 0 (a + 1) ∧ ¬(1 ≤ a ∧ D (a - 1))) := by
        rw [← ih (r + 1)]
        refine sum_congr rfl fun j _ => ?_
        rw [show r + (j + 1) = r + 1 + j by ring, show a + 1 + 1 - (j + 1) = a + 1 - j by omega]
        congr 2
        refine ind_congr ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => ?_⟩
        rcases Nat.lt_or_ge (i + 1) (a + 1) with h3 | h3
        · exact h i h1 h3
        · obtain rfl : i = a := by omega
          exact hD
      rw [h1, show r + 1 + 2 = r + 3 by ring, c_three,
        ind_congr (show Free D 0 (a + 1 + 1) ↔ Free D 0 (a + 1) ∧ ¬(1 ≤ a ∧ D (a - 1)) by
          rw [free_succ]; tauto),
        ind_false (P := Free D 0 (a + 1 + 1) ∧ ¬(1 ≤ a + 1 ∧ D (a + 1 - 1)))]
      · ring
      · rintro ⟨-, h⟩; exact h ⟨by omega, hD⟩
    · have h1 : ∑ j ∈ range (a + 1 + 1), c (r + (j + 1)) * (ind (Free D 0 (a + 1 + 1 - (j + 1))) *
          ind (Dec D (a + 1 + 1 - (j + 1)) (a + 1 + 1))) = c (r + 1) * ind (Free D 0 (a + 1)) := by
        rw [sum_eq_single 0]
        · rw [ind_true (P := Dec D _ _) (fun i _ _ => by omega), mul_one]
          rfl
        · intro j hj h0
          rw [ind_false (P := Dec D _ _) (fun h => hD (h a (by omega) (by omega)))]
          ring
        · intro h; exact absurd (mem_range.2 (by omega)) h
      rw [h1, ind_congr (show Free D 0 (a + 1 + 1) ↔ Free D 0 (a + 1) by
          rw [free_succ]; simp [hD]),
        ind_congr (show Free D 0 (a + 1 + 1) ∧ ¬(1 ≤ a + 1 ∧ D (a + 1 - 1)) ↔ Free D 0 (a + 1) by
          rw [free_succ, Nat.add_sub_cancel]; simp [hD])]
      have := c_add r
      linear_combination ind (Free D 0 (a + 1)) * this

theorem L_eq (D : ℕ → Prop) (a : ℕ) : ∑ j ∈ range (a + 1), c j *
    (ind (Free D 0 (a - j)) * ind (Dec D (a - j) (a + 1))) =
    ind (Free D 0 a ∧ ¬(1 ≤ a ∧ D (a - 1))) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [sum_range_one, ind_true, ind_true, ind_true]
    · simp [c]
    · exact ⟨fun i _ _ => by omega, by omega⟩
    · intro i _ _; omega
    · intro i _ _; omega
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    by_cases hD : D a
    · rw [ind_false]
      · have h := T_eq D a 0
        rw [show c (0 + 2) = 0 by simp [c], neg_zero, zero_mul] at h
        rw [← h]
        refine sum_congr rfl fun j _ => ?_
        rw [zero_add]
        congr 2
        refine ind_congr ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => ?_⟩
        rcases Nat.lt_or_ge (i + 1) (a + 1) with h3 | h3
        · exact h i h1 h3
        · obtain rfl : i = a := by omega
          exact hD
      · rintro ⟨-, h⟩; exact h ⟨by omega, hD⟩
    · rw [sum_eq_single 0]
      · rw [ind_true (P := Dec D _ _) (fun i _ _ => by omega), Nat.sub_zero,
          show c 0 = 1 by simp [c], one_mul, mul_one]
        refine ind_congr ⟨fun h => ⟨h, fun h' => hD h'.2⟩, fun h => h.1⟩
      · intro j hj h0
        rw [ind_false (P := Dec D _ _) (fun h => hD (h a (by omega) (by omega)))]
        ring
      · intro h; exact absurd (mem_range.2 (by omega)) h

theorem R_eq (D : ℕ → Prop) (e q : ℕ) : ∑ k ∈ range (q + 1), c k *
    (ind (Dec D e (e + 1 + k)) * ind (Free D (e + 1 + k) (e + 1 + q))) =
    ind (Free D (e + 1) (e + 1 + q) ∧ ¬(1 ≤ q ∧ D e)) := by
  have h := L_eq (fun i => D (e + q - 1 - i)) q
  have h1 : ∀ k ≤ q, Free (fun i => D (e + q - 1 - i)) 0 (q - k) ↔
      Free D (e + 1 + k) (e + 1 + q) := by
    intro k hk
    constructor
    · intro H i h1 h2 h3
      refine H (e + q - 2 - i) (by omega) (by omega) ⟨?_, ?_⟩
      · change D (e + q - 1 - (e + q - 2 - i))
        rw [show e + q - 1 - (e + q - 2 - i) = i + 1 by omega]; exact h3.2
      · change D (e + q - 1 - (e + q - 2 - i + 1))
        rw [show e + q - 1 - (e + q - 2 - i + 1) = i by omega]; exact h3.1
    · intro H i h1 h2 h3
      refine H (e + q - 1 - (i + 1)) (by omega) (by omega) ⟨h3.2, ?_⟩
      rw [show e + q - 1 - (i + 1) + 1 = e + q - 1 - i by omega]; exact h3.1
  have h2 : ∀ k ≤ q, Dec (fun i => D (e + q - 1 - i)) (q - k) (q + 1) ↔
      Dec D e (e + 1 + k) := by
    intro k hk
    constructor
    · intro H i h1 h2
      have : D (e + q - 1 - (e + q - 1 - i)) := H (e + q - 1 - i) (by omega) (by omega)
      rwa [show e + q - 1 - (e + q - 1 - i) = i by omega] at this
    · intro H i h1 h2
      exact H _ (by omega) (by omega)
  have h3 := h1 0 (by omega)
  rw [Nat.sub_zero] at h3
  calc _ = ∑ j ∈ range (q + 1), c j * (ind (Free (fun i => D (e + q - 1 - i)) 0 (q - j)) *
        ind (Dec (fun i => D (e + q - 1 - i)) (q - j) (q + 1))) := by
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.1 hk
        rw [ind_congr (h1 k (by omega)), ind_congr (h2 k (by omega)), mul_comm (ind _)]
    _ = _ := by
        rw [h]
        refine ind_congr (and_congr h3 (not_congr (and_congr_right fun hq => ?_)))
        rw [show e + q - 1 - (q - 1) = e by omega]

/-- The pointwise expansion for exactly one double descent, at the places `a, a + 1, a + 2`. -/
theorem single_eq (D : ℕ → Prop) (a q : ℕ) :
    ind (D a ∧ D (a + 1) ∧ ∀ i, i + 2 < a + 3 + q → D i → D (i + 1) → i = a) =
    ∑ j ∈ range (a + 1), ∑ k ∈ range (q + 1), c j * c k * (ind (Free D 0 (a - j)) *
      (ind (Dec D (a - j) (a + 3 + k)) * ind (Free D (a + 3 + k) (a + 3 + q)))) := by
  have hL := L_eq D a
  have hR := R_eq D (a + 2) q
  have h1 : ∀ j ≤ a, ∀ k, Dec D (a - j) (a + 3 + k) ↔
      (D a ∧ D (a + 1)) ∧ Dec D (a - j) (a + 1) ∧ Dec D (a + 2) (a + 2 + 1 + k) := by
    intro j hj k
    constructor
    · intro H
      exact ⟨⟨H _ (by omega) (by omega), H _ (by omega) (by omega)⟩,
        fun i h1 h2 => H i h1 (by omega), fun i h1 h2 => H i (by omega) (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩ i h5 h6
      rcases Nat.lt_trichotomy i a with h | rfl | h
      · exact h3 i h5 (by omega)
      · exact h1
      · rcases Nat.eq_or_lt_of_le (show a + 1 ≤ i from h) with rfl | h
        · exact h2
        · exact h4 i h (by omega)
  calc _ = ind (D a ∧ D (a + 1)) * (ind (Free D 0 a ∧ ¬(1 ≤ a ∧ D (a - 1))) *
        ind (Free D (a + 2 + 1) (a + 2 + 1 + q) ∧ ¬(1 ≤ q ∧ D (a + 2)))) := by
        rw [← ind_and, ← ind_and]
        refine ind_congr ⟨?_, ?_⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2⟩, ⟨fun i _ hi h => ?_, fun h => ?_⟩, fun i hi hi' h => ?_, fun h => ?_⟩
          · have := h3 i (by omega) h.1 h.2; omega
          · have := h3 (a - 1) (by omega) h.2 (by rwa [show a - 1 + 1 = a by omega]); omega
          · have := h3 i (by omega) h.1 h.2; omega
          · have := h3 (a + 1) (by omega) h2 h.2; omega
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
          refine ⟨h1, h2, fun i hi h7 h8 => ?_⟩
          by_contra hne
          rcases Nat.lt_or_ge i a with h | h
          · rcases Nat.lt_or_ge (i + 2) a with h' | h'
            · exact h3 i (by omega) h' ⟨h7, h8⟩
            · rcases Nat.eq_or_lt_of_le h' with h'' | h''
              · subst h''
                exact h4 ⟨by omega, h8⟩
              · obtain rfl : a = i + 1 := by omega
                exact h4 ⟨by omega, h7⟩
          · rcases Nat.lt_or_ge i (a + 3) with h' | h'
            · rcases Nat.eq_or_lt_of_le (show a + 1 ≤ i by omega) with rfl | h''
              · exact h6 ⟨by omega, h8⟩
              · obtain rfl : i = a + 2 := by omega
                exact h6 ⟨by omega, h7⟩
            · exact h5 i h' (by omega) ⟨h7, h8⟩
    _ = _ := by
        rw [← hL, ← hR, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [ind_congr (h1 j (by omega) k), ind_and (D a ∧ D (a + 1)), ind_and (Dec D (a - j) (a + 1))]
        ring

/-! ### Block probabilities -/

/-- The letter at place `i`, extended by zero. -/
def ext {n : ℕ} (W : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then W ⟨i, h⟩ else 0

/-- Descent at place `i` (counted from zero). -/
def Ds {n : ℕ} (W : Fin n → ℕ) (i : ℕ) : Prop := ext W (i + 1) < ext W i

theorem ext_of_lt {n : ℕ} (W : Fin n → ℕ) {i : ℕ} (h : i < n) : ext W i = W ⟨i, h⟩ := dite_eq_left h

theorem Ds_inv {n : ℕ} {g h : Fin n → ℕ} (H : ∀ i j, g i < g j ↔ h i < h j) {i : ℕ}
    (hi : i + 1 < n) : Ds g i ↔ Ds h i := by
  unfold Ds
  rw [ext_of_lt _ hi, ext_of_lt _ hi, ext_of_lt _ (show i < n by omega),
    ext_of_lt _ (show i < n by omega)]
  exact H _ _

theorem Ds_left {a b : ℕ} (W : Fin (a + b) → ℕ) {i : ℕ} (hi : i + 1 < a) :
    Ds (fun i => W (Fin.castAdd b i)) i ↔ Ds W i := by
  unfold Ds
  rw [ext_of_lt _ hi, ext_of_lt _ (show i < a by omega), ext_of_lt _ (show i + 1 < a + b by omega),
    ext_of_lt _ (show i < a + b by omega)]
  rfl

theorem Ds_right {a b : ℕ} (W : Fin (a + b) → ℕ) {i : ℕ} (hi : i + 1 < b) :
    Ds (fun i => W (Fin.natAdd a i)) i ↔ Ds W (a + i) := by
  unfold Ds
  rw [ext_of_lt _ hi, ext_of_lt _ (show i < b by omega),
    ext_of_lt _ (show a + i + 1 < a + b by omega), ext_of_lt _ (show a + i < a + b by omega)]
  rfl

theorem free_congr {D D' : ℕ → Prop} {a b a' b' : ℕ} (e : a' + b = a + b')
    (h : ∀ i, a ≤ i → i + 1 < b → (D i ↔ D' (i + a' - a))) (h' : a ≤ b) :
    Free D a b ↔ Free D' a' b' := by
  constructor
  · intro H i h1 h2 h3
    refine H (i + a - a') (by omega) (by omega) ⟨?_, ?_⟩
    · rw [h _ (by omega) (by omega), show i + a - a' + a' - a = i by omega]; exact h3.1
    · rw [h _ (by omega) (by omega), show i + a - a' + 1 + a' - a = i + 1 by omega]; exact h3.2
  · intro H i h1 h2 h3
    refine H (i + a' - a) (by omega) (by omega) ⟨?_, ?_⟩
    · rw [← h _ (by omega) (by omega)]; exact h3.1
    · rw [show i + a' - a + 1 = i + 1 + a' - a by omega, ← h _ (by omega) (by omega)]; exact h3.2

theorem dec_congr {D D' : ℕ → Prop} {a b a' b' : ℕ} (e : a' + b = a + b')
    (h : ∀ i, a ≤ i → i + 1 < b → (D i ↔ D' (i + a' - a))) (h' : a ≤ b) :
    Dec D a b ↔ Dec D' a' b' := by
  constructor
  · intro H i h1 h2
    have := (h (i + a - a') (by omega) (by omega)).1 (H _ (by omega) (by omega))
    rwa [show i + a - a' + a' - a = i by omega] at this
  · intro H i h1 h2
    exact (h i h1 h2).2 (H _ (by omega) (by omega))

/-- The proportion of permutations without double descents. -/
noncomputable def fr (n : ℕ) : ℚ := Pr n fun W => ind (Free (Ds W) 0 n)

theorem Pr_dec (n : ℕ) : Pr n (fun W => ind (Dec (Ds W) 0 n)) = 1 / (n.factorial : ℚ) := by
  unfold Pr
  congr 1
  rw [sum_eq_single (Fin.revPerm : Perm (Fin n))]
  · refine ind_true fun i _ hi => ?_
    unfold Ds
    rw [ext_of_lt _ hi, ext_of_lt _ (show i < n by omega)]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro σ _ hσ
    refine ind_false fun h => hσ ?_
    have h1 : StrictAnti σ := by
      cases n with
      | zero => exact fun i => i.elim0
      | succ n =>
        refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
        have h2 := h i (by omega) (by omega)
        unfold Ds at h2
        rw [ext_of_lt _ (show (i : ℕ) + 1 < n + 1 by omega),
          ext_of_lt _ (show (i : ℕ) < n + 1 by omega)] at h2
        exact h2
    have h3 : StrictMono (fun i => σ (Fin.rev i)) := fun i j hij => h1 (Fin.rev_lt_rev.2 hij)
    have h4 : (fun i => σ (Fin.rev i)) = id := h3.eq_id
    ext i
    have := congrFun h4 (Fin.rev i)
    simp only [Fin.rev_rev, id] at this
    rw [this]; rfl
  · intro h; exact absurd (mem_univ _) h

theorem oinv_free (n a b : ℕ) (hb : b ≤ n) : OInv fun W : Fin n → ℕ => ind (Free (Ds W) a b) := by
  intro g h H
  refine ind_congr ⟨fun K i h1 h2 h3 => K i h1 h2 ?_, fun K i h1 h2 h3 => K i h1 h2 ?_⟩
  · rwa [Ds_inv H (by omega), Ds_inv H (by omega)]
  · rwa [← Ds_inv H (by omega), ← Ds_inv H (by omega)]

theorem oinv_dec (n a b : ℕ) (hb : b ≤ n) : OInv fun W : Fin n → ℕ => ind (Dec (Ds W) a b) := by
  intro g h H
  exact ind_congr ⟨fun K i h1 h2 => (Ds_inv H (by omega)).1 (K i h1 h2),
    fun K i h1 h2 => (Ds_inv H (by omega)).2 (K i h1 h2)⟩

theorem Pr_free_dec (a b : ℕ) : Pr (a + b) (fun W => ind (Free (Ds W) 0 a) *
    ind (Dec (Ds W) a (a + b))) = fr a * (1 / (b.factorial : ℚ)) := by
  rw [← Pr_dec b, fr, ← Pr_mul (oinv_free a 0 a le_rfl) (oinv_dec b 0 b le_rfl)]
  congr 1
  funext W
  congr 1
  · exact (ind_congr (free_congr rfl (fun i _ hi => by simpa using Ds_left W hi) (by omega))).symm
  · refine (ind_congr (dec_congr (by omega) (fun i _ hi => ?_) (by omega))).symm
    rw [Ds_right W hi, show i + a - 0 = a + i by omega]

theorem Pr_free_dec_free (a b e : ℕ) : Pr (a + (b + e)) (fun W => ind (Free (Ds W) 0 a) *
    (ind (Dec (Ds W) a (a + b)) * ind (Free (Ds W) (a + b) (a + (b + e))))) =
    fr a * (1 / (b.factorial : ℚ) * fr e) := by
  have h2 : Pr (b + e) (fun W => ind (Dec (Ds W) 0 b) * ind (Free (Ds W) b (b + e))) =
      1 / (b.factorial : ℚ) * fr e := by
    rw [← Pr_dec b, fr, ← Pr_mul (oinv_dec b 0 b le_rfl) (oinv_free e 0 e le_rfl)]
    congr 1
    funext W
    congr 1
    · exact (ind_congr (dec_congr rfl (fun i _ hi => by simpa using Ds_left W hi) (by omega))).symm
    · refine (ind_congr (free_congr (by omega) (fun i _ hi => ?_) (by omega))).symm
      rw [Ds_right W hi, show i + b - 0 = b + i by omega]
  have hinv : OInv fun W : Fin (b + e) → ℕ =>
      ind (Dec (Ds W) 0 b) * ind (Free (Ds W) b (b + e)) := by
    intro g h H
    have h3 := oinv_dec (b + e) 0 b (by omega) g h H
    have h4 := oinv_free (b + e) b (b + e) le_rfl g h H
    simp only at h3 h4 ⊢
    rw [h3, h4]
  rw [← h2, fr, ← Pr_mul (oinv_free a 0 a le_rfl) hinv]
  congr 1
  funext W
  congr 1
  · exact (ind_congr (free_congr rfl (fun i _ hi => by simpa using Ds_left W hi) (by omega))).symm
  congr 1
  · refine (ind_congr (dec_congr (by omega) (fun i _ hi => ?_) (by omega))).symm
    rw [Ds_right W (by omega), show i + a - 0 = a + i by omega]
  · refine (ind_congr (free_congr (by omega) (fun i _ hi => ?_) (by omega))).symm
    rw [Ds_right W hi, show i + (a + b) - b = a + i by omega]

theorem Pr_sum {ι : Type*} (n : ℕ) (s : Finset ι) (F : ι → (Fin n → ℕ) → ℚ) :
    Pr n (fun W => ∑ i ∈ s, F i W) = ∑ i ∈ s, Pr n (F i) := by
  unfold Pr
  rw [sum_comm]
  exact sum_div _ _ _

theorem Pr_const_mul (n : ℕ) (x : ℚ) (F : (Fin n → ℕ) → ℚ) :
    Pr n (fun W => x * F W) = x * Pr n F := by
  unfold Pr
  rw [← mul_sum, mul_div_assoc]

theorem fr_zero : fr 0 = 1 := by
  have h := Pr_dec 0
  rw [show (fun W : Fin 0 → ℕ => ind (Dec (Ds W) 0 0)) = fun W => ind (Free (Ds W) 0 0) by
    funext W
    rw [ind_true (P := Dec _ _ _) (fun i _ _ => by omega),
      ind_true (P := Free _ _ _) (fun i _ _ => by omega)]] at h
  rw [fr, h]; simp

theorem fr_rec (a : ℕ) : ∑ j ∈ range (a + 1 + 1), v j * fr (a + 1 - j) = 0 := by
  have h : Pr (a + 1) (fun W => ∑ j ∈ range (a + 1 + 1), c (0 + j) *
      (ind (Free (Ds W) 0 (a + 1 - j)) * ind (Dec (Ds W) (a + 1 - j) (a + 1)))) = 0 := by
    simp only [T_eq]
    rw [show c (0 + 2) = 0 by simp [c]]
    simp [Pr]
  rw [Pr_sum] at h
  rw [← h]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [Pr_const_mul, zero_add]
  obtain ⟨b, hb⟩ : ∃ b, a + 1 = b + j := ⟨a + 1 - j, by omega⟩
  rw [hb, Nat.add_sub_cancel, Pr_free_dec, v]
  ring

theorem fr_eq (n : ℕ) : fr n = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [fr_zero, f_zero]
    | succ n =>
      have h1 := fr_rec n
      have h2 := f_rec (n + 1) (by omega)
      rw [sum_range_succ'] at h1 h2
      have h3 : ∑ k ∈ range (n + 1), v (k + 1) * fr (n + 1 - (k + 1)) =
          ∑ k ∈ range (n + 1), v (k + 1) * f (n + 1 - (k + 1)) :=
        sum_congr rfl fun k _ => by rw [ih _ (by omega)]
      rw [h3] at h1
      have h4 : v 0 = 1 := by simp [v, c]
      rw [h4, Nat.sub_zero] at h1 h2
      linarith

/-- The proportion of permutations whose only double descent is at the places
`a, a + 1, a + 2`. -/
theorem Pr_single (a q : ℕ) : Pr (a + 3 + q) (fun W => ind (Ds W a ∧ Ds W (a + 1) ∧
      ∀ i, i + 2 < a + 3 + q → Ds W i → Ds W (i + 1) → i = a)) =
    ∑ j ∈ range (a + 1), ∑ k ∈ range (q + 1),
      c j * c k / ((j + k + 3).factorial : ℚ) * (f (a - j) * f (q - k)) := by
  simp only [single_eq]
  rw [Pr_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Pr_sum]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hj
  have := mem_range.1 hk
  rw [Pr_const_mul]
  obtain ⟨x, hx⟩ : ∃ x, a = x + j := ⟨a - j, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, q = y + k := ⟨q - k, by omega⟩
  have h := Pr_free_dec_free x (j + k + 3) y
  rw [show x + (j + k + 3 + y) = a + 3 + q by omega, show x + (j + k + 3) = a + 3 + k by omega] at h
  rw [show a - j = x by omega, show q - k = y by omega, h, fr_eq, fr_eq]
  ring

end DoubleDescent
