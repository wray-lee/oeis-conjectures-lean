import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Charlier, Cisternino, Massuir, EJC 28(3) (2021) #P3.12, Section 10

Definitions, and two counterexamples to the literal conjecture: one with the digit `c = 0`
(base 2, `m = 1`) and one with base `4 = 2^2` and `m = 2` (so `p = 2 ∤ z = 1`).
The positive theorem `sc_eq` (nonzero digit, `m = k * b^z`, `gcd k b = 1`) is in
`EJC_28_3_P12_General.lean`.
-/

namespace EJC28P12

def val (b : ℕ) (w : List (Fin b)) : ℕ := w.foldl (fun a d => a * b + d) 0

def X (b c M R : ℕ) : Set ℕ := {n | (Nat.digits b n).count c % M = R}

def L (b c M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ X b c M R, val b w = m * n + r}

noncomputable def sc {b : ℕ} (L : Set (List (Fin b))) : ℕ :=
  Nat.card (Set.range fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ L})

lemma monadic_map_eq (b : ℕ) (w : List (Fin b)) :
    (do let a ← w; pure (a : ℕ)) = w.map (fun d : Fin b => d.val) := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
      change d.val :: (do let a ← ds; pure (a : ℕ)) = d.val :: ds.map (fun d : Fin b => d.val)
      rw [ih]

lemma fold_b (b acc : ℕ) (l : List ℕ) :
    l.foldl (fun a d => a * b + d) acc = acc * b ^ l.length + l.foldl (fun a d => a * b + d) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons d ds ih =>
      rw [List.foldl_cons, List.foldl_cons]
      rw [ih]
      rw [show List.foldl (fun a d => a * b + d) (0 * b + d) ds =
          d * b ^ ds.length + ds.foldl (fun a d => a * b + d) 0 by
        rw [ih]
        simp]
      simp [pow_succ]
      ring

lemma val_append (b : ℕ) (u v : List (Fin b)) :
    val b (u ++ v) = val b u * b ^ v.length + val b v := by
  unfold val
  rw [monadic_map_eq, monadic_map_eq, monadic_map_eq]
  rw [List.map_append]
  rw [List.foldl_append]
  rw [fold_b]
  simp

lemma count_digits_mul_add (b c n q : ℕ) (hb : 2 ≤ b) :
    (Nat.digits b (n * b ^ (Nat.digits b q).length + q)).count c % 2 =
      ((Nat.digits b n).count c + (Nat.digits b q).count c) % 2 := by
  rw [Nat.mul_comm n (b ^ (Nat.digits b q).length)]
  rw [Nat.add_comm]
  rw [← (Nat.digits_append_digits (b := b) (n := q) (m := n) (show 0 < b by omega))]
  simp [List.count_append]
  omega

lemma mem_L_iff_bound (b c M R m r : ℕ) (hm : 0 < m) (w : List (Fin b)) :
    w ∈ L b c M R m r ↔ ∃ n ≤ val b w, (Nat.digits b n).count c % M = R ∧ val b w = m * n + r := by
  constructor
  · rintro ⟨n, hn, hval⟩
    have hmul : m * n ≤ val b w := by omega
    have hnle : n ≤ val b w := by nlinarith
    exact ⟨n, hnle, hn, hval⟩
  · rintro ⟨n, hnle, hn, hval⟩
    exact ⟨n, hn, hval⟩

lemma mem_L_state (b c M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ L b c M R m r ↔ val b w % m = r ∧ (Nat.digits b (val b w / m)).count c % M = R := by
  constructor
  · rintro ⟨n, hn, hval⟩
    constructor
    · rw [hval, Nat.add_mod, Nat.mul_mod_right, zero_add]
      rw [Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    · have hvdiv : val b w / m = n := by
        rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
      rw [hvdiv, hn]
  · rintro ⟨hmod, hcnt⟩
    refine ⟨val b w / m, ?_, ?_⟩
    · simpa [hcnt]
    · rw [← hmod]
      conv_lhs => rw [← Nat.mod_add_div (val b w) m]
      omega

lemma val_nil : val 2 ([] : List (Fin 2)) = 0 := rfl
lemma val_one : val 2 ([1] : List (Fin 2)) = 1 := by decide +kernel
lemma val_ten : val 2 ([1, 0] : List (Fin 2)) = 2 := by decide +kernel
lemma val_zero : val 2 ([0] : List (Fin 2)) = 0 := by decide +kernel

lemma cnt0_zero : (Nat.digits 2 0).count 0 % 2 = 0 := by
  rw [Nat.digits_zero]
  simp
lemma cnt0_one : (Nat.digits 2 1).count 0 % 2 = 0 := by
  rw [Nat.digits_of_lt 2 1 (by norm_num) (by norm_num)]
  simp

def testPrefix : Fin 3 → List (Fin 2)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 0]

def testSuffix : Fin 3 → List (Fin 2)
  | 0 => []
  | 1 => [0]
  | 2 => []

lemma quotient_mem_state (w v : List (Fin 2)) :
    w ++ v ∈ L 2 0 2 0 1 0 ↔ val 2 (w ++ v) % 1 = 0 ∧ (Nat.digits 2 (val 2 (w ++ v))).count 0 % 2 = 0 := by
  simpa using mem_L_state 2 0 2 0 1 0 (by norm_num) (by norm_num) (w ++ v)

theorem counterexample_zero_digit : sc (L 2 0 2 0 1 0) ≠ 2 * 1 + 0 := by
  intro hsc
  let f : List (Fin 2) → Set (List (Fin 2)) := fun w => {v | w ++ v ∈ L 2 0 2 0 1 0}
  have hcard : Nat.card (Set.range f) = 2 := by simpa [sc, f] using hsc
  have hfin : (Set.range f).Finite := Nat.finite_of_card_ne_zero (by omega)
  have hthree : 3 ≤ Nat.card (Set.range f) := by
    let g : Fin 3 → Set (List (Fin 2)) := fun i => f (testPrefix i)
    have hg_range : Set.range g ⊆ Set.range f := by
      rintro S ⟨i, rfl⟩
      exact ⟨testPrefix i, rfl⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 2)) => ([0] : List (Fin 2)) ∈ S) hij
        simp [g, f, testPrefix, quotient_mem_state, val_append,
          val_nil, val_one, val_ten, val_zero, cnt0_zero, cnt0_one] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 2)) => ([] : List (Fin 2)) ∈ S) hij
        simp [g, f, testPrefix, quotient_mem_state, val_append,
          val_nil, val_one, val_ten, val_zero, cnt0_zero, cnt0_one] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 2)) => ([0] : List (Fin 2)) ∈ S) hij
        simp [g, f, testPrefix, quotient_mem_state, val_append,
          val_nil, val_one, val_ten, val_zero, cnt0_zero, cnt0_one] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 2)) => ([0] : List (Fin 2)) ∈ S) hij
        simp [g, f, testPrefix, quotient_mem_state, val_append,
          val_nil, val_one, val_ten, val_zero, cnt0_zero, cnt0_one] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 2)) => ([] : List (Fin 2)) ∈ S) hij
        simp [g, f, testPrefix, quotient_mem_state, val_append,
          val_nil, val_one, val_ten, val_zero, cnt0_zero, cnt0_one] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 2)) => ([] : List (Fin 2)) ∈ S) hij
        simp [g, f, testPrefix, quotient_mem_state, val_append,
          val_nil, val_one, val_ten, val_zero, cnt0_zero, cnt0_one] at hmem
    calc
      3 = Nat.card (Fin 3) := by simp
      _ = Nat.card (Set.range g) := Nat.card_congr (Equiv.ofInjective g hg_inj)
      _ ≤ Nat.card (Set.range f) := Nat.card_mono hfin hg_range
  omega



lemma val4_empty : val 4 ([] : List (Fin 4)) = 0 := rfl
lemma val4_one : val 4 ([1] : List (Fin 4)) = 1 := by decide +kernel
lemma val4_two : val 4 ([2] : List (Fin 4)) = 2 := by decide +kernel
lemma val4_three : val 4 ([3] : List (Fin 4)) = 3 := by decide +kernel
lemma val4_zero : val 4 ([0] : List (Fin 4)) = 0 := by decide +kernel
lemma val4_twotwo : val 4 ([2, 2] : List (Fin 4)) = 10 := by decide +kernel

lemma cnt1_zero : (Nat.digits 4 0).count 1 % 2 = 0 := by
  rw [Nat.digits_zero]
  simp
lemma cnt1_one : (Nat.digits 4 1).count 1 % 2 = 1 := by
  rw [Nat.digits_of_lt 4 1 (by norm_num) (by norm_num)]
  simp
lemma cnt1_two : (Nat.digits 4 2).count 1 % 2 = 0 := by
  rw [Nat.digits_of_lt 4 2 (by norm_num) (by norm_num)]
  simp
lemma cnt1_three : (Nat.digits 4 3).count 1 % 2 = 0 := by
  rw [Nat.digits_of_lt 4 3 (by norm_num) (by norm_num)]
  simp
lemma cnt1_five : (Nat.digits 4 5).count 1 % 2 = 0 := by
  have hd : Nat.digits 4 5 = [1, 1] := by decide +kernel
  rw [hd]
  simp
lemma cnt1_six : (Nat.digits 4 6).count 1 % 2 = 1 := by
  have hd : Nat.digits 4 6 = [2, 1] := by decide +kernel
  rw [hd]
  simp
lemma cnt1_seven : (Nat.digits 4 7).count 1 % 2 = 1 := by
  have hd : Nat.digits 4 7 = [3, 1] := by decide +kernel
  rw [hd]
  simp

def prefix4 : Fin 4 → List (Fin 4)
  | 0 => []
  | 1 => [1]
  | 2 => [2]
  | 3 => [3]

lemma quotient_mem_state4 (w v : List (Fin 4)) :
    w ++ v ∈ L 4 1 2 0 2 0 ↔ val 4 (w ++ v) % 2 = 0 ∧
      (Nat.digits 4 (val 4 (w ++ v) / 2)).count 1 % 2 = 0 := by
  simpa using mem_L_state 4 1 2 0 2 0 (by norm_num) (by norm_num) (w ++ v)

theorem counterexample_prime_power : sc (L 4 1 2 0 2 0) ≠ 2 * 1 + 1 := by
  intro hsc
  let f : List (Fin 4) → Set (List (Fin 4)) := fun w => {v | w ++ v ∈ L 4 1 2 0 2 0}
  have hcard : Nat.card (Set.range f) = 3 := by simpa [sc, f] using hsc
  have hfin : (Set.range f).Finite := Nat.finite_of_card_ne_zero (by omega)
  have hfour : 4 ≤ Nat.card (Set.range f) := by
    let g : Fin 4 → Set (List (Fin 4)) := fun i => f (prefix4 i)
    have hg_range : Set.range g ⊆ Set.range f := by
      rintro S ⟨i, rfl⟩
      exact ⟨prefix4 i, rfl⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([] : List (Fin 4)) ∈ S) hij.symm
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([0] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([0] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([0] : List (Fin 4)) ∈ S) hij.symm
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([2] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([] : List (Fin 4)) ∈ S) hij.symm
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([0] : List (Fin 4)) ∈ S) hij
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
      · exfalso
        have hmem := congrArg (fun S : Set (List (Fin 4)) => ([2] : List (Fin 4)) ∈ S) hij.symm
        simp [g, f, prefix4, quotient_mem_state4, val_append, val4_empty, val4_one,
          val4_two, val4_three, val4_zero, val4_twotwo] at hmem
    calc
      4 = Nat.card (Fin 4) := by simp
      _ = Nat.card (Set.range g) := Nat.card_congr (Equiv.ofInjective g hg_inj)
      _ ≤ Nat.card (Set.range f) := Nat.card_mono hfin hg_range
  omega

end EJC28P12
