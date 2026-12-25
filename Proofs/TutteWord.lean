import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# Words that encode the faces of the Tutte polytope

A two-state automaton on the letters `T, N, E, L`; the accepted words of length `k`, weighted by
the number of letters `N, L`, have generating function `∑ j, C(k,2j) (1+X)^(k-j)`.
-/

namespace TutteFaces

open Finset Polynomial

/-- Letters: a tight step, a free step, a step equal to the running minimum, a new minimum. -/
inductive Ltr | T | N | E | L
  deriving DecidableEq

open Ltr

/-- Acceptance from the state `s`; in the state `true` the running minimum must still be used
by a tight step before a new minimum appears. -/
def acc : List Ltr → Bool → Prop
  | [], s => s = false
  | T :: w, _ => acc w false
  | N :: w, s => acc w s
  | E :: w, _ => acc w true
  | L :: w, s => s = false ∧ acc w true

/-- The number of letters `N` and `L`. -/
def wt : List Ltr → ℕ
  | [] => 0
  | T :: w => wt w
  | N :: w => wt w + 1
  | E :: w => wt w
  | L :: w => wt w + 1

theorem acc_false {w : List Ltr} {s : Bool} (h : acc w s) : acc w false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · exact h
    · exact ih h
    · exact h
    · exact ⟨rfl, h.2⟩

/-- The accepted words of length `k`. -/
def W : ℕ → Bool → Finset (List Ltr)
  | 0, s => if s = false then {[]} else ∅
  | k + 1, s => (W k false).image (T :: ·) ∪ ((W k s).image (N :: ·) ∪
      ((W k true).image (E :: ·) ∪ (if s = false then (W k true).image (L :: ·) else ∅)))

theorem mem_W : ∀ {k : ℕ} {s : Bool} {w : List Ltr}, w ∈ W k s ↔ w.length = k ∧ acc w s
  | 0, s, w => by
    cases s <;> cases w <;> simp [W, acc]
  | k + 1, s, [] => by
    cases s <;> simp [W]
  | k + 1, s, x :: w => by
    have h1 := @mem_W k false w
    have h2 := @mem_W k true w
    cases s <;> cases x <;> simp [W, acc, h1, h2]

/-- The generating polynomial of accepted words by weight. -/
noncomputable def gp (k : ℕ) (s : Bool) : ℕ[X] := ∑ w ∈ W k s, X ^ wt w

theorem gp_zero (s : Bool) : gp 0 s = if s = false then 1 else 0 := by
  cases s <;> simp [gp, W, wt]

theorem sum_cons (x : Ltr) (S : Finset (List Ltr)) :
    ∑ w ∈ S.image (x :: ·), (X : ℕ[X]) ^ wt w = ∑ w ∈ S, X ^ wt (x :: w) :=
  sum_image fun _ _ _ _ h => (List.cons.inj h).2

theorem gp_succ (k : ℕ) (s : Bool) : gp (k + 1) s =
    gp k false + (gp k s * X + (gp k true + if s = false then gp k true * X else 0)) := by
  unfold gp
  rw [W, sum_union, sum_union, sum_union]
  · cases s <;> simp [wt, pow_succ, sum_mul]
  all_goals
    cases s <;> simp [Finset.disjoint_left]

/-- The closed forms for the two states. -/
noncomputable def ca (y : ℕ[X]) (k : ℕ) : ℕ[X] :=
  ∑ j ∈ range (k + 1), (k.choose (2 * j) : ℕ[X]) * y ^ (k - j)

/-- See `ca`. -/
noncomputable def cb (y : ℕ[X]) (k : ℕ) : ℕ[X] :=
  ∑ j ∈ range (k + 1), (k.choose (2 * j + 1) : ℕ[X]) * y ^ (k - 1 - j)

theorem y_cb (y : ℕ[X]) (k : ℕ) :
    y * cb y k = ∑ j ∈ range (k + 1), (k.choose (2 * j + 1) : ℕ[X]) * y ^ (k - j) := by
  rw [cb, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_ge j k with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + m + 1 - 1 - j = m by omega, show j + m + 1 - j = m + 1 by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem ca_succ (y : ℕ[X]) (k : ℕ) : ca y (k + 1) = y * (ca y k + cb y k) := by
  have h1 : y * ca y k =
      ∑ j ∈ range (k + 1), (k.choose (2 * j + 2) : ℕ[X]) * y ^ (k - j) + y ^ (k + 1) := by
    have e : ca y k = ∑ j ∈ range (k + 2), (k.choose (2 * j) : ℕ[X]) * y ^ (k - j) := by
      rw [sum_range_succ _ (k + 1), Nat.choose_eq_zero_of_lt (show k < 2 * (k + 1) by omega)]
      simp [ca]
    rw [e, sum_range_succ', mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rcases lt_or_ge j k with h | h
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
        rw [show j + m + 1 - (j + 1) = m by omega, show j + m + 1 - j = m + 1 by omega,
          show 2 * (j + 1) = 2 * j + 2 by ring]
        ring
      · rw [show 2 * (j + 1) = 2 * j + 2 by ring, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · simp [pow_succ, mul_comm]
  rw [mul_add, h1, y_cb, ca, sum_range_succ', add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ,
      show k + 1 - (j + 1) = k - j by omega]
    push_cast
    ring
  · simp

theorem cb_succ (y : ℕ[X]) (k : ℕ) : cb y (k + 1) = ca y k + y * cb y k := by
  rw [y_cb, cb, ca, ← sum_add_distrib, sum_range_succ,
    Nat.choose_eq_zero_of_lt (show k + 1 < 2 * (k + 1) + 1 by omega)]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.choose_succ_succ, show k + 1 - 1 - j = k - j by omega]
  push_cast
  ring

theorem gp_eq : ∀ k : ℕ, gp k false = ca (1 + X) k ∧ gp k true = cb (1 + X) k
  | 0 => by simp [gp_zero, ca, cb]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := gp_eq k
    rw [gp_succ, gp_succ, ca_succ, cb_succ, h1, h2]
    constructor
    · simp only [ite_true]; ring
    · simp only [Bool.true_eq_false, ite_false]; ring

/-- The number of accepted words of length `k` and weight `d`. -/
def al (k d : ℕ) : ℕ := ∑ j ∈ range (k + 1), k.choose (2 * j) * (k - j).choose d

/-- The companion numbers for the state `true`. -/
noncomputable def be (k d : ℕ) : ℕ := (cb (1 + X) k).coeff d

theorem al_eq (k d : ℕ) : al k d = (ca (1 + X) k).coeff d := by
  rw [ca, finsetSum_coeff, al]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_natCast_mul, coeff_one_add_X_pow]
  simp

theorem card_W (k d : ℕ) : ((W k false).filter (fun w => wt w = d)).card = al k d := by
  rw [al_eq, ← (gp_eq k).1, gp, finsetSum_coeff, card_filter]
  exact sum_congr rfl fun w _ => by rw [coeff_X_pow]; simp [eq_comm]

theorem al_succ_zero (k : ℕ) : al (k + 1) 0 = al k 0 + be k 0 := by
  rw [al_eq, ca_succ, al_eq, be]
  simp [add_mul, mul_coeff_zero]

theorem be_succ_zero (k : ℕ) : be (k + 1) 0 = al k 0 + be k 0 := by
  rw [be, cb_succ, al_eq, be]
  simp [add_mul, mul_coeff_zero]

theorem al_succ (k d : ℕ) :
    al (k + 1) (d + 1) = al k (d + 1) + be k (d + 1) + (al k d + be k d) := by
  rw [al_eq, ca_succ, al_eq, al_eq, be, be, add_mul, one_mul, coeff_add, coeff_add, coeff_X_mul,
    coeff_add]

theorem be_succ (k d : ℕ) : be (k + 1) (d + 1) = al k (d + 1) + be k (d + 1) + be k d := by
  rw [be, cb_succ, al_eq, be, be, add_mul, one_mul, coeff_add, coeff_add, coeff_X_mul, add_assoc]

theorem be_zero (d : ℕ) : be 0 d = 0 := by simp [be, cb]

theorem al_be_zero (k : ℕ) : al (k + 1) 0 = 2 ^ k ∧ be (k + 1) 0 = 2 ^ k := by
  induction k with
  | zero => rw [al_succ_zero, be_succ_zero, be_zero]; decide
  | succ k ih => rw [al_succ_zero (k + 1), be_succ_zero (k + 1), ih.1, ih.2]; constructor <;> ring

theorem al_be_one (k : ℕ) :
    8 * al (k + 2) 1 = 2 ^ (k + 2) * (3 * (k + 2)) ∧
      8 * be (k + 2) 1 = 2 ^ (k + 2) * (3 * k + 4) := by
  induction k with
  | zero =>
    have h1 := al_succ 1 0
    have h2 := be_succ 1 0
    have h3 := al_be_zero 0
    have e1 : al 1 1 = 1 := by decide
    have b1 : be 1 1 = 0 := by rw [be_succ, be_zero, be_zero]; decide
    simp only [zero_add, Nat.reduceAdd, pow_zero] at h1 h2 h3 ⊢
    omega
  | succ k ih =>
    have h0 := al_be_zero (k + 1)
    rw [al_succ (k + 2), be_succ (k + 2), h0.1, h0.2]
    constructor
    · linear_combination ih.1 + ih.2
    · linear_combination ih.1 + ih.2

theorem al_be_two (k : ℕ) :
    64 * al (k + 3) 2 = 2 ^ (k + 3) * ((k + 3) * (9 * k + 16)) ∧
      64 * be (k + 3) 2 = 2 ^ (k + 3) * (9 * k ^ 2 + 31 * k + 24) := by
  induction k with
  | zero =>
    have h1 := al_be_one 0
    have h0 := al_be_zero 0
    have e1 : al 1 1 = 1 := by decide
    have e2 : al 1 2 = 0 := by decide
    have b1 : be 1 1 = 0 := by rw [be_succ, be_zero, be_zero]; decide
    have b2 : be 1 2 = 0 := by rw [be_succ, be_zero, be_zero]; decide
    rw [al_succ 2, be_succ 2, al_succ 1, be_succ 1, e1, e2, b1, b2]
    simp only [zero_add] at h1
    constructor <;> omega
  | succ k ih =>
    have h1 := al_be_one (k + 1)
    rw [al_succ (k + 3), be_succ (k + 3)]
    constructor
    · linear_combination ih.1 + ih.2 + 8 * h1.1 + 8 * h1.2
    · linear_combination ih.1 + ih.2 + 8 * h1.2

/-- The face numbers of the Tutte polytope. -/
def fv (n d : ℕ) : ℕ := ∑ k ∈ range (n + 1), al k d

theorem fv_one (n : ℕ) : 4 * fv (n + 1) 1 = 3 * n * 2 ^ (n + 1) + 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (al_be_one n).1
    rw [fv, sum_range_succ, ← fv]
    have e : 4 * al (n + 2) 1 = 2 ^ (n + 1) * (3 * (n + 2)) := by
      rw [pow_succ 2 (n + 1)] at h; linarith
    linear_combination ih + e

theorem fv_two (n : ℕ) :
    32 * (fv (n + 2) 2 + 1) = 2 ^ (n + 2) * (9 * n ^ 2 + 7 * n + 16) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (al_be_two n).1
    rw [fv, sum_range_succ, ← fv]
    have e : 32 * al (n + 3) 2 = 2 ^ (n + 2) * ((n + 3) * (9 * n + 16)) := by
      rw [pow_succ 2 (n + 2)] at h; linarith
    linear_combination ih + e

end TutteFaces
