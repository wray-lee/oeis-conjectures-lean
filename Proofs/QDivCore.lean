import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisibility of sums with Gaussian binomial coefficients: the general argument

`Δ Q n f = ∑ j, (-1)^(n-j) Q^C(n-j,2) [n,j]_Q f j` is the value at `0` of
`(E - Q^(n-1)) ⋯ (E - Q) (E - 1) f`, where `E` is the shift.  Let `Q` have the "order" `e` modulo
`π`.  We study the functions `f` such that `Δ Q k f` is divisible by `π ^ ⌈⌊k/e⌋/2⌉` for all `k`.
They are closed under multiplication, and they contain `j ↦ x^j y^C(j,2)` for suitable `x`, `y`.
-/

namespace QDiv

open Finset

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial coefficient `[n,k]` in the base `Q`. -/
def gb (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gb Q n k + Q ^ (k + 1) * gb Q n (k + 1)

@[simp] lemma gb_zero_right (Q : R) (n : ℕ) : gb Q n 0 = 1 := by cases n <;> rfl
@[simp] lemma gb_zero_succ (Q : R) (k : ℕ) : gb Q 0 (k + 1) = 0 := rfl
lemma gb_succ_succ (Q : R) (n k : ℕ) :
    gb Q (n + 1) (k + 1) = gb Q n k + Q ^ (k + 1) * gb Q n (k + 1) := rfl

lemma gb_of_lt (Q : R) {n k : ℕ} (h : n < k) : gb Q n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'; rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    rw [Nat.succ_eq_add_one, gb_succ_succ, ih (by omega), ih (by omega)]; ring

lemma map_gb {S : Type*} [CommRing S] (φ : R →+* S) (Q : R) (n k : ℕ) :
    φ (gb Q n k) = gb (φ Q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [gb_succ_succ, ih]

/-- `(Q^k - 1) [n,k] = (Q^(n-k+1) - 1) [n,k-1]`. -/
lemma gb_step (Q : R) (l k : ℕ) :
    (Q ^ (k + 1) - 1) * gb Q (k + l) (k + 1) = (Q ^ l - 1) * gb Q (k + l) k := by
  suffices h : ∀ n k l, n = k + l →
      (Q ^ (k + 1) - 1) * gb Q n (k + 1) = (Q ^ l - 1) * gb Q n k from h _ k l rfl
  intro n
  induction n with
  | zero =>
    intro k l h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    simp
  | succ n ih =>
    intro k l h
    rcases l with _ | l
    · rw [gb_of_lt Q (show n + 1 < k + 1 by omega)]; simp
    · have h1 := ih k l (by omega)
      rcases k with _ | k
      · rw [gb_succ_succ]; simp only [gb_zero_right] at h1 ⊢
        linear_combination Q ^ (0 + 1) * h1
      · have h2 := ih k (l + 1) (by omega)
        rw [gb_succ_succ, gb_succ_succ Q n k]
        linear_combination Q ^ (k + 1 + 1) * h1 + h2

/-- `(Q^k - 1) [n,k] = (Q^n - 1) [n-1,k-1]`. -/
lemma gb_absorb (Q : R) (n k : ℕ) :
    (Q ^ (k + 1) - 1) * gb Q (n + 1) (k + 1) = (Q ^ (n + 1) - 1) * gb Q n k := by
  rcases lt_or_ge n k with h | h
  · rw [gb_of_lt Q h, gb_of_lt Q (show n + 1 < k + 1 by omega)]; simp
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [gb_succ_succ]
    linear_combination Q ^ (k + 1) * gb_step Q l k

/-! ### The difference operator -/

/-- The value at `0` of `(E - Q^(n-1)) ⋯ (E - Q) (E - 1) f`. -/
def Δ (Q : R) : ℕ → (ℕ → R) → R
  | 0, f => f 0
  | n + 1, f => Δ Q n (fun j => f (j + 1)) - Q ^ n * Δ Q n f

lemma Δ_zero (Q : R) (f : ℕ → R) : Δ Q 0 f = f 0 := rfl
lemma Δ_succ (Q : R) (n : ℕ) (f : ℕ → R) :
    Δ Q (n + 1) f = Δ Q n (fun j => f (j + 1)) - Q ^ n * Δ Q n f := rfl
lemma Δ_shift (Q : R) (n : ℕ) (f : ℕ → R) :
    Δ Q n (fun j => f (j + 1)) = Δ Q (n + 1) f + Q ^ n * Δ Q n f := by rw [Δ_succ]; ring

lemma Δ_const_mul (Q : R) (n : ℕ) (c : R) (f : ℕ → R) :
    Δ Q n (fun j => c * f j) = c * Δ Q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Δ_succ, Δ_succ, ih f, ih (fun j => f (j + 1))]; ring

lemma Δ_sub (Q : R) (n : ℕ) (f g : ℕ → R) :
    Δ Q n (fun j => f j - g j) = Δ Q n f - Δ Q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Δ_succ, Δ_succ, Δ_succ, ih f g, ih (fun j => f (j + 1)) (fun j => g (j + 1))]; ring

/-- The explicit formula. -/
lemma Δ_eq_sum (Q : R) (n : ℕ) (f : ℕ → R) :
    Δ Q n f = ∑ p ∈ antidiagonal n, (-1) ^ p.2 * Q ^ p.2.choose 2 * gb Q n p.1 * f p.1 := by
  induction n generalizing f with
  | zero => simp [Δ]
  | succ n ih =>
    have h1 : ∑ p ∈ antidiagonal n, (-1) ^ (p.2 + 1) * Q ^ (p.2 + 1).choose 2 *
        (Q ^ p.1 * gb Q n p.1) * f p.1 = -(Q ^ n * Δ Q n f) := by
      rw [ih, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [← mem_antidiagonal.1 hp, Nat.choose_succ_succ' p.2 1, Nat.choose_one_right]
      ring
    have h2 := Nat.sum_antidiagonal_succ (n := n)
      (f := fun p => (-1) ^ p.2 * Q ^ p.2.choose 2 * (Q ^ p.1 * gb Q n p.1) * f p.1)
    have h3 := Nat.sum_antidiagonal_succ' (n := n)
      (f := fun p => (-1) ^ p.2 * Q ^ p.2.choose 2 * (Q ^ p.1 * gb Q n p.1) * f p.1)
    rw [Nat.sum_antidiagonal_succ, Δ_succ, ih, sub_eq_add_neg, ← h1]
    simp only [gb_succ_succ, gb_zero_right] at h2 h3 ⊢
    rw [gb_of_lt Q (Nat.lt_succ_self n)] at h3
    simp only [mul_add, add_mul, sum_add_distrib]
    rw [h2] at h3
    linear_combination -h3

/-- The Leibniz rule. -/
lemma Δ_mul (Q : R) (n : ℕ) (f g : ℕ → R) :
    Δ Q n (fun j => f j * g j) =
      ∑ p ∈ antidiagonal n, gb Q n p.1 * Δ Q p.1 f * Δ Q p.2 (fun j => g (j + p.1)) := by
  induction n generalizing f g with
  | zero => simp [Δ]
  | succ n ih =>
    have h0 : ∑ p ∈ antidiagonal (n + 1), Q ^ p.1 * gb Q n p.1 * Δ Q p.1 f *
          Δ Q p.2 (fun j => g (j + p.1)) =
        ∑ p ∈ antidiagonal n, Q ^ p.1 * gb Q n p.1 * Δ Q p.1 f *
          Δ Q (p.2 + 1) (fun j => g (j + p.1)) := by
      rw [Nat.sum_antidiagonal_succ', gb_of_lt Q (Nat.lt_succ_self n)]; simp
    have h1 : ∑ p ∈ antidiagonal (n + 1), gb Q (n + 1) p.1 * Δ Q p.1 f *
          Δ Q p.2 (fun j => g (j + p.1)) =
        ∑ p ∈ antidiagonal n, gb Q n p.1 * Δ Q (p.1 + 1) f *
          Δ Q p.2 (fun j => g (j + (p.1 + 1))) +
        ∑ p ∈ antidiagonal (n + 1), Q ^ p.1 * gb Q n p.1 * Δ Q p.1 f *
          Δ Q p.2 (fun j => g (j + p.1)) := by
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ (n := n) (f := fun p =>
        Q ^ p.1 * gb Q n p.1 * Δ Q p.1 f * Δ Q p.2 (fun j => g (j + p.1)))]
      simp only [gb_succ_succ, gb_zero_right, add_mul, sum_add_distrib, pow_zero, one_mul]
      ring
    rw [h1, h0, Δ_succ, ih f g, ih (fun j => f (j + 1)) (fun j => g (j + 1)), mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h2 := Δ_shift Q p.1 f
    have h3 := Δ_succ Q p.2 (fun j => g (j + p.1))
    have h4 : (fun j => g (j + 1 + p.1)) = fun j => g (j + (p.1 + 1)) := by
      funext j; congr 1; omega
    simp only [h4] at h3
    have h5 : (fun j => g (j + p.1 + 1)) = fun j => g (j + (p.1 + 1)) := rfl
    rw [h2, h3, ← mem_antidiagonal.1 hp, h5]
    ring

lemma Δ_pow (Q x : R) (n : ℕ) : Δ Q n (fun j => x ^ j) = ∏ i ∈ range n, (x - Q ^ i) := by
  induction n with
  | zero => simp [Δ]
  | succ n ih =>
    have h : (fun j => x ^ (j + 1)) = fun j => x * x ^ j := by funext j; ring
    rw [Δ_succ, h, Δ_const_mul, ih, prod_range_succ]; ring

lemma Δ_Q_mul (Q : R) (n : ℕ) (f : ℕ → R) : Δ Q (n + 1) (fun j => Q ^ j * f j) =
    Q ^ (n + 1) * Δ Q (n + 1) f + Q ^ n * (Q ^ (n + 1) - 1) * Δ Q n f := by
  have h : ∀ (n : ℕ) (f : ℕ → R), Δ Q n (fun j => Q ^ (j + 1) * f (j + 1)) =
      Q * Δ Q n (fun j => Q ^ j * f (j + 1)) := by
    intro n f
    rw [← Δ_const_mul]; congr 1; funext j; ring
  induction n generalizing f with
  | zero => simp [Δ]; ring
  | succ n ih =>
    rw [Δ_succ, h, ih f, ih (fun j => f (j + 1)), Δ_shift, Δ_shift]
    ring

/-- The recursion for `j ↦ A^j Q^C(j,2)`. -/
lemma Δ_base (Q A : R) (n : ℕ) :
    Δ Q (n + 2) (fun j => A ^ j * Q ^ j.choose 2) =
      (A - 1) * Q ^ (n + 1) * Δ Q (n + 1) (fun j => A ^ j * Q ^ j.choose 2) +
      A * Q ^ n * (Q ^ (n + 1) - 1) * Δ Q n (fun j => A ^ j * Q ^ j.choose 2) := by
  have h : (fun j => A ^ (j + 1) * Q ^ (j + 1).choose 2) =
      fun j => A * (Q ^ j * (A ^ j * Q ^ j.choose 2)) := by
    funext j
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]; ring
  rw [Δ_succ Q (n + 1), h, Δ_const_mul, Δ_Q_mul]; ring

/-! ### The class of functions -/

/-- `Q` behaves like an element of order `e` modulo `π`. -/
structure Setup (π Q : R) (e : ℕ) : Prop where
  pos : 0 < e
  dvd : ∀ k, e ∣ k → π ∣ Q ^ k - 1
  carry : ∀ n k, n % e < k % e → π ∣ gb Q n k

/-- `Δ Q k f` is divisible by `π ^ ⌈(⌊k/e⌋ + t)/2⌉` for `k ≤ n`. -/
def Good (π Q : R) (e t n : ℕ) (f : ℕ → R) : Prop :=
  ∀ k ≤ n, π ^ ((k / e + t + 1) / 2) ∣ Δ Q k f

variable {π Q : R} {e : ℕ}

lemma Good.shift {t n : ℕ} {f : ℕ → R} (i : ℕ) (hf : Good π Q e t (n + i) f) :
    Good π Q e t n (fun j => f (j + i)) := by
  induction i generalizing n with
  | zero => exact hf
  | succ i ih =>
    intro k hk
    have h1 := ih (n := n + 1) (by rwa [show n + 1 + i = n + (i + 1) by omega])
    have h2 : (fun j => f (j + (i + 1))) = fun j => (fun j => f (j + i)) (j + 1) := by
      funext j; simp only; congr 1; omega
    rw [h2, Δ_shift Q k (fun j => f (j + i))]
    refine dvd_add ((pow_dvd_pow _ ?_).trans (h1 (k + 1) (by omega)))
      (Dvd.dvd.mul_left (h1 k (by omega)) _)
    have := Nat.div_le_div_right (c := e) (Nat.le_add_right k 1)
    omega

lemma Good.mul (h : Setup π Q e) {s t n : ℕ} {f g : ℕ → R} (hf : Good π Q e s n f)
    (hg : Good π Q e t n g) : Good π Q e (s + t) n (fun j => f j * g j) := by
  intro m hm
  rw [Δ_mul]
  refine dvd_sum fun p hp => ?_
  obtain ⟨k, l⟩ := p
  obtain rfl : k + l = m := mem_antidiagonal.1 hp
  have h1 := hf k (by omega)
  have h2 := Good.shift k (n := l) (f := g) (fun i hi => hg i (by omega)) l le_rfl
  have h3 := Nat.add_div (a := k) (b := l) h.pos
  simp only
  split_ifs at h3 with hc
  · have h4 : π ∣ gb Q (k + l) k := by
      refine h.carry _ _ ?_
      rw [Nat.add_mod, Nat.mod_eq_sub_mod hc]
      have := Nat.mod_lt k h.pos
      have := Nat.mod_lt l h.pos
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have h5 := mul_dvd_mul (mul_dvd_mul h4 h1) h2
    rw [← pow_succ', ← pow_add] at h5
    exact (pow_dvd_pow π (by omega)).trans h5
  · rw [mul_assoc]
    refine Dvd.dvd.mul_left ?_ _
    refine (pow_dvd_pow π ?_).trans ((pow_add π _ _).symm ▸ mul_dvd_mul h1 h2)
    omega

lemma good_one (h : Setup π Q e) (n : ℕ) : Good π Q e 0 n fun _ => 1 := by
  intro k _
  have h1 : Δ Q k (fun _ => 1) = ∏ i ∈ range k, (1 - Q ^ i) := by simpa using Δ_pow Q 1 k
  rw [h1]
  rcases k with _ | k
  · simp
  · rw [prod_range_succ']; simp

lemma div_succ_cases (h : 0 < e) (k : ℕ) :
    (e ∣ k + 1 ∧ (k + 1) / e = k / e + 1) ∨ (¬ e ∣ k + 1 ∧ (k + 1) / e = k / e) := by
  rw [Nat.succ_div]
  by_cases hk : e ∣ k + 1 <;> simp [hk]

/-- Powers `x^j` where `x` is congruent to a power of `Q`. -/
lemma good_pow (h : Setup π Q e) {x : R} {i : ℕ} (hx : π ∣ x - Q ^ i) (n : ℕ) :
    Good π Q e 0 n fun j => x ^ j := by
  have key : ∀ m, π ^ m ∣ ∏ i ∈ range (e * m), (x - Q ^ i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, prod_range_add, pow_succ]
      refine mul_dvd_mul ih ?_
      -- one of `e` consecutive exponents is congruent to `i`
      have h1 : i % e < e := Nat.mod_lt _ h.pos
      refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.2 h1))
      have h2 : ∀ a, π ∣ Q ^ a - Q ^ (a % e) := by
        intro a
        have h3 := h.dvd (e * (a / e)) (dvd_mul_right _ _)
        have h4 : Q ^ a = Q ^ (e * (a / e)) * Q ^ (a % e) := by
          rw [← pow_add, Nat.div_add_mod]
        rw [h4]
        have := h3.mul_right (Q ^ (a % e))
        rwa [sub_mul, one_mul] at this
      have h5 := h2 (e * m + i % e)
      rw [Nat.mul_add_mod, Nat.mod_mod] at h5
      have h6 := dvd_sub (dvd_add hx (h2 i)) h5
      convert h6 using 1; ring
  intro k _
  rw [Δ_pow]
  have h1 : (k / e + 0 + 1) / 2 ≤ k / e := by generalize k / e = d; omega
  refine (pow_dvd_pow π h1).trans ((key _).trans ?_)
  exact prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 (Nat.mul_div_le k e))

/-- `z^j - 1` for `z` congruent to `1`. -/
lemma good_pow_sub (h : Setup π Q e) {z : R} (hz : π ∣ z - 1) (n : ℕ) :
    Good π Q e 1 n fun j => z ^ j - 1 := by
  have key : ∀ k, π ^ (k / e + 1) ∣ ∏ i ∈ range (k + 1), (z - Q ^ i) := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [prod_range_succ]
      rcases div_succ_cases h.pos k with ⟨h1, h2⟩ | ⟨-, h2⟩
      · rw [h2, pow_succ]
        refine mul_dvd_mul ih ?_
        have := dvd_sub hz (h.dvd _ h1)
        convert this using 1; ring
      · rw [h2]; exact ih.mul_right _
  intro k _
  have h1 : Δ Q k (fun _ => (1 : R)) = ∏ i ∈ range k, (1 - Q ^ i) := by simpa using Δ_pow Q 1 k
  rw [Δ_sub Q k (fun j => z ^ j) (fun _ => 1), Δ_pow, h1]
  rcases k with _ | k
  · simp
  · rw [prod_range_succ' (fun i => (1 : R) - Q ^ i)]
    simp only [pow_zero, sub_self, mul_zero, sub_zero]
    refine (pow_dvd_pow π ?_).trans (key k)
    have := div_succ_cases h.pos k
    generalize (k + 1) / e = d at this ⊢
    generalize k / e = d' at this ⊢
    omega

/-- `z^C(j,2)` for `z` congruent to `1`. -/
lemma good_choose (h : Setup π Q e) {z : R} (hz : π ∣ z - 1) (n : ℕ) :
    Good π Q e 0 n fun j => z ^ j.choose 2 := by
  suffices H : ∀ k, π ^ ((k / e + 2) / 2) ∣ Δ Q (k + 1) fun j => z ^ j.choose 2 by
    intro k _
    rcases k with _ | k
    · simp
    · refine (pow_dvd_pow π ?_).trans (H k)
      have := div_succ_cases h.pos k
      omega
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hg : Good π Q e 0 k fun j => z ^ j.choose 2 := by
      intro i hi
      rcases i with _ | i
      · simp
      · refine (pow_dvd_pow π ?_).trans (ih i (by omega))
        have := div_succ_cases h.pos i
        omega
    have h1 := (good_pow_sub h hz k).mul h hg k le_rfl
    have h2 : (fun j => (z ^ j - 1) * z ^ j.choose 2) =
        fun j => z ^ (j + 1).choose 2 - z ^ j.choose 2 := by
      funext j
      rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]; ring
    rw [h2, Δ_sub Q k (fun j => z ^ (j + 1).choose 2) (fun j => z ^ j.choose 2),
      Δ_shift Q k (fun j => z ^ j.choose 2)] at h1
    have h3 : π ^ ((k / e + 2) / 2) ∣ (Q ^ k - 1) * Δ Q k fun j => z ^ j.choose 2 := by
      rcases k with _ | k
      · simp
      · have h4 := ih k (by omega)
        rcases div_succ_cases h.pos k with ⟨h5, h6⟩ | ⟨-, h6⟩
        · rw [h6]
          refine (pow_dvd_pow π (show _ ≤ (k / e + 2) / 2 + 1 by omega)).trans ?_
          rw [pow_succ']
          exact mul_dvd_mul (h.dvd _ h5) h4
        · rw [h6]; exact h4.mul_left _
    have h7 := dvd_sub h1 h3
    convert h7 using 1; ring

/-- The main lemma: `x^j y^C(j,2)` with `x = A^c x'`, `x'` congruent to a power of `Q`,
`y = Q^c z`, and `z` congruent to `1`. -/
theorem good_main (h : Setup π Q e) {A x z : R} {i : ℕ} (c n : ℕ)
    (hA : Good π Q e 0 n fun j => A ^ j * Q ^ j.choose 2) (hx : π ∣ x - Q ^ i)
    (hz : π ∣ z - 1) :
    Good π Q e 0 n fun j => (A ^ c * x) ^ j * (Q ^ c * z) ^ j.choose 2 := by
  have h1 : ∀ c, Good π Q e 0 n fun j => (A ^ j * Q ^ j.choose 2) ^ c := by
    intro c
    induction c with
    | zero => simpa using good_one h n
    | succ c ih => simpa only [pow_succ] using ih.mul h hA
  have h2 := ((h1 c).mul h (good_pow h hx n)).mul h (good_choose h hz n)
  convert h2 using 2 with j
  simp only [mul_pow, ← pow_mul, mul_comm c]
  ring

/-- The base function for `A = 1` and odd `e`. -/
lemma good_base_one (h : Setup π Q e) (he : Odd e) (n : ℕ) :
    Good π Q e 0 n fun j => 1 ^ j * Q ^ j.choose 2 := by
  have H : ∀ l, π ^ ((2 * l / e + 1) / 2) ∣ Δ Q (2 * l) (fun j => 1 ^ j * Q ^ j.choose 2) ∧
      Δ Q (2 * l + 1) (fun j => 1 ^ j * Q ^ j.choose 2) = 0 := by
    intro l
    induction l with
    | zero => simp [Δ]
    | succ l ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := Δ_base Q 1 (2 * l)
      have h4 := Δ_base Q 1 (2 * l + 1)
      rw [h2] at h4
      refine ⟨?_, by rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, h4]; ring⟩
      rw [show 2 * (l + 1) = 2 * l + 2 by ring, h3, sub_self, zero_mul, zero_mul, zero_add,
        one_mul]
      obtain ⟨t, rfl⟩ := he
      rcases div_succ_cases h.pos (2 * l) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
        rcases div_succ_cases h.pos (2 * l + 1) with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · obtain rfl : t = 0 := by
          have := (Nat.dvd_add_right h5).1 h7
          have := Nat.le_of_dvd one_pos this
          omega
        have h9 := mul_dvd_mul (h.dvd _ h5) h1
        rw [← pow_succ'] at h9
        rw [mul_assoc]
        refine ((pow_dvd_pow π ?_).trans h9).mul_left _
        simp; omega
      · have h9 := mul_dvd_mul (h.dvd _ h5) h1
        rw [← pow_succ'] at h9
        rw [mul_assoc]
        refine ((pow_dvd_pow π ?_).trans h9).mul_left _
        rw [show 2 * l + 2 = 2 * l + 1 + 1 by ring, h8, h6]; omega
      · refine ((pow_dvd_pow π ?_).trans h1).mul_left _
        have h9 : Even ((2 * l + 1 + 1) / (2 * t + 1)) := by
          obtain ⟨s, hs⟩ := h7
          rw [hs, Nat.mul_div_cancel_left _ (by omega)]
          have : Even ((2 * t + 1) * s) := ⟨l + 1, by omega⟩
          rcases Nat.even_mul.1 this with h | h
          · exact absurd h (by simp)
          · exact h
        rw [show 2 * l + 2 = 2 * l + 1 + 1 by ring]
        obtain ⟨s, hs⟩ := h9
        omega
      · refine ((pow_dvd_pow π ?_).trans h1).mul_left _
        rw [show 2 * l + 2 = 2 * l + 1 + 1 by ring, h8, h6]
  intro k _
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
  · simpa using (H l).1
  · rw [(H l).2]; exact dvd_zero _

/-- The base function for `Q = b^2` and `A = -b`. -/
lemma Δ_base_neg (b : R) (n : ℕ) :
    Δ (b ^ 2) n (fun j => (-b) ^ j * (b ^ 2) ^ j.choose 2) =
      (-1) ^ n * b ^ n.choose 2 * ∏ j ∈ range n, (1 + b ^ (j + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [Δ]
    · simp [Δ]; ring
    · rw [Δ_base, ih (n + 1) (by omega), ih n (by omega)]
      simp only [prod_range_succ]
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
        Nat.choose_one_right]
      ring

lemma good_base_neg {b : R} (h : Setup π (b ^ 2) e)
    (hb : ∀ k, Odd k → π ∣ 1 + b ^ (e * k)) (n : ℕ) :
    Good π (b ^ 2) e 0 n fun j => (-b) ^ j * (b ^ 2) ^ j.choose 2 := by
  intro k _
  rw [Δ_base_neg]
  refine Dvd.dvd.mul_left ?_ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    rcases div_succ_cases h.pos k with ⟨h1, h2⟩ | ⟨-, h2⟩
    · obtain ⟨s, hs⟩ := h1
      have h3 : s = k / e + 1 := by
        rw [← h2, hs, Nat.mul_div_cancel_left _ h.pos]
      rcases Nat.even_or_odd s with ⟨t, ht⟩ | hs'
      · refine (((pow_dvd_pow π ?_).trans (ih (by omega)))).mul_right _
        omega
      · have h4 := mul_dvd_mul (ih (by omega)) (hb s hs')
        rw [← pow_succ, ← hs] at h4
        exact (pow_dvd_pow π (by omega)).trans h4
    · rw [h2]; exact (ih (by omega)).mul_right _

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; nlinarith

/-- The sum as a value of `Δ`. -/
lemma sum_eq_Δ {Q Q' : R} (hQ : Q * Q' = 1) (x y : R) (n : ℕ) :
    ∑ j ∈ range (n + 1), (-x) ^ j * y ^ j.choose 2 * gb Q n j =
      (-1) ^ n * Q' ^ n.choose 2 *
        Δ Q n fun j => (x * Q ^ n * Q') ^ j * (y * Q') ^ j.choose 2 := by
  rw [Δ_eq_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
  simp only [Nat.add_sub_cancel_left]
  have h2 := two_mul_choose_two j
  have h1 : (j + l).choose 2 = j.choose 2 + l.choose 2 + j * l := by
    have h6 := two_mul_choose_two l
    have h7 := two_mul_choose_two (j + l)
    nlinarith
  have h3 : ∀ a, Q ^ a * Q' ^ a = 1 := fun a => by rw [← mul_pow, hQ, one_pow]
  have h4 : ((-1 : R)) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  have h5 : (Q ^ (j + l)) ^ j = Q ^ (2 * j.choose 2) * Q ^ j * Q ^ (j * l) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; nlinarith
  rw [h1, mul_pow (x * Q ^ (j + l)), mul_pow x, mul_pow y, h5, neg_pow x, pow_add (-1 : R) j l,
    pow_add Q', pow_add Q', two_mul, pow_add Q]
  have h6 : (-1) ^ j * (-1) ^ l * (Q' ^ j.choose 2 * Q' ^ l.choose 2 * Q' ^ (j * l)) *
      ((-1) ^ l * Q ^ l.choose 2 * gb Q (j + l) j *
        (x ^ j * (Q ^ j.choose 2 * Q ^ j.choose 2 * Q ^ j * Q ^ (j * l)) * Q' ^ j *
          (y ^ j.choose 2 * Q' ^ j.choose 2))) =
      (-1) ^ j * x ^ j * y ^ j.choose 2 * gb Q (j + l) j * ((-1) ^ l * (-1) ^ l) *
        (Q ^ l.choose 2 * Q' ^ l.choose 2) * (Q ^ (j * l) * Q' ^ (j * l)) * (Q ^ j * Q' ^ j) *
        (Q ^ j.choose 2 * Q' ^ j.choose 2) ^ 2 := by ring
  rw [h3, h3, h3, h3, h4] at h6
  linear_combination -h6

end QDiv
