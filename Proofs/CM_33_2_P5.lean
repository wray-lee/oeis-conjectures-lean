import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Mol, Rampersad, Shallit, Communications in Mathematics 33(2) (2025) Paper 5
(arXiv:2301.06145), final conjecture

"The paperfolding sequence has a Dyck factor of length `n` iff `n` is of the form
`2^k - 2^i` for `0 ≤ i < k`."

In that paper `0` is the left parenthesis and `1` the right parenthesis.
We take the regular paperfolding sequence in the convention of OEIS A014707
(`pf n = m mod 2` for `n = 2^k (2m+1)`, indexed from `1`). We prove
* `dyck_length_iff`: for `n > 0` there is a Dyck factor of length `n` iff
  `n = 2^k - 2^i` with `1 ≤ i < k`;
* `literal_false`, `literal_false_complement`: with `0 ≤ i < k` as written, the statement fails
  (at `n = 1`) in either convention;
* `complement_ten`: for the complementary convention (OEIS A014577) there is a Dyck factor of
  length `10`, which is not of the form `2^k - 2^i`.
-/

namespace PFDyck

/-- Fuelled evaluation of the regular paperfolding sequence. -/
def go : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => if m % 2 = 0 then go f (m / 2) else m / 2 % 2 == 1

/-- Regular paperfolding sequence, OEIS A014707 (`true` = letter `1`), indexed from `1`. -/
def pf (n : ℕ) : Bool := go n n

/-- The factor of length `n` occupying positions `i+1, …, i+n`. -/
def fac (i n : ℕ) : List Bool := (List.range n).map fun j => pf (i + 1 + j)

/-- Dyck word, with `false` (letter `0`) the left parenthesis. -/
def IsDyck (l : List Bool) : Prop :=
  l.count true = l.count false ∧ ∀ k ≤ l.length, (l.take k).count true ≤ (l.take k).count false

instance (l : List Bool) : Decidable (IsDyck l) := by unfold IsDyck; infer_instance

/-! ### The sequence -/

lemma go_zero (f : ℕ) : go f 0 = false := by
  induction f with
  | zero => rfl
  | succ f ih => simp [go, ih]

lemma go_fuel (n : ℕ) : ∀ f g, n ≤ f → n ≤ g → go f n = go g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f g hf hg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [go_zero, go_zero]
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [go]
    split_ifs
    · exact ih _ (by omega) _ _ (by omega) (by omega)
    · rfl

lemma pf_two_mul (m : ℕ) : pf (2 * m) = pf m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  show go (2 * m) (2 * m) = go m m
  obtain ⟨f, hf⟩ : ∃ f, 2 * m = f + 1 := ⟨2 * m - 1, by omega⟩
  rw [hf]
  simp only [go]
  rw [if_pos (by omega), show (f + 1) / 2 = m by omega]
  exact go_fuel m f m (by omega) le_rfl

lemma pf_odd (u : ℕ) : pf (2 * u + 1) = (u % 2 == 1) := by
  show go (2 * u + 1) (2 * u + 1) = _
  simp only [go]
  rw [if_neg (by omega), show (2 * u + 1) / 2 = u by omega]

/-- Specification: `pf (2^k (2m+1)) = (m mod 2 = 1)`. -/
theorem pf_spec (k m : ℕ) : pf (2 ^ k * (2 * m + 1)) = (m % 2 == 1) := by
  induction k with
  | zero => simpa using pf_odd m
  | succ k ih => rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, pf_two_mul, ih]

/-! ### Balance -/

/-- `+1` for a left parenthesis (`0`), `-1` for a right parenthesis (`1`). -/
def sgn (j : ℕ) : ℤ := if pf j then -1 else 1

/-- Balance of the prefix of length `t`. -/
def bal (t : ℕ) : ℤ := ∑ j ∈ Finset.range t, sgn (j + 1)

lemma bal_succ (t : ℕ) : bal (t + 1) = bal t + sgn (t + 1) := by
  simp [bal, Finset.sum_range_succ]

lemma bal_zero : bal 0 = 0 := rfl

lemma bal_even (u : ℕ) : bal (2 * u) = bal u + if u % 2 = 0 then 0 else 1 := by
  induction u with
  | zero => simp [bal_zero]
  | succ u ih =>
    have h1 : bal (2 * (u + 1)) = bal (2 * u) + sgn (2 * u + 1) + sgn (2 * (u + 1)) := by
      rw [show 2 * (u + 1) = (2 * u + 1) + 1 by ring, bal_succ, bal_succ]
    have h2 : sgn (2 * (u + 1)) = sgn (u + 1) := by simp [sgn, pf_two_mul]
    have h3 : sgn (2 * u + 1) = if u % 2 = 1 then -1 else 1 := by
      simp only [sgn, pf_odd]; split_ifs <;> simp_all
    rw [h1, h2, h3, ih, bal_succ]
    split_ifs <;> omega

lemma bal_odd (u : ℕ) : bal (2 * u + 1) = bal u + if u % 2 = 0 then 1 else 0 := by
  have h3 : sgn (2 * u + 1) = if u % 2 = 1 then -1 else 1 := by
    simp only [sgn, pf_odd]; split_ifs <;> simp_all
  rw [bal_succ, bal_even, h3]
  split_ifs <;> omega

/-- Key recursion: the balance counts the runs of the binary expansion. -/
lemma bal_two_mul_add (u e : ℕ) (he : e < 2) :
    bal (2 * u + e) = bal u + if e = u % 2 then 0 else 1 := by
  interval_cases e
  · rw [add_zero, bal_even]; split_ifs <;> omega
  · rw [bal_odd]; split_ifs <;> omega

lemma bal_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ bal t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have key := bal_two_mul_add (t / 2) (t % 2) (Nat.mod_lt _ (by norm_num))
    rw [show 2 * (t / 2) + t % 2 = t by omega] at key
    rcases Nat.eq_zero_or_pos (t / 2) with h0 | h0
    · rw [key, h0, bal_zero]; split_ifs <;> omega
    · have := ih (t / 2) (by omega) h0
      rw [key]; split_ifs <;> omega

lemma bal_mersenne (a : ℕ) : bal (2 ^ (a + 1) - 1) = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have hp : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    rw [show 2 ^ (a + 1 + 1) - 1 = 2 * (2 ^ (a + 1) - 1) + 1 by rw [pow_succ]; omega,
      bal_odd, ih]
    have : (2 ^ (a + 1) - 1) % 2 = 1 := by
      rw [pow_succ]; omega
    simp [this]

lemma eq_mersenne_of_bal_eq_one (t : ℕ) (ht : 1 ≤ t) (h : bal t = 1) :
    ∃ a, t + 1 = 2 ^ (a + 1) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have key := bal_two_mul_add (t / 2) (t % 2) (Nat.mod_lt _ (by norm_num))
    rw [show 2 * (t / 2) + t % 2 = t by omega] at key
    rcases Nat.eq_zero_or_pos (t / 2) with h0 | h0
    · exact ⟨0, by omega⟩
    · have hp := bal_pos (t / 2) h0
      have hu : bal (t / 2) = 1 ∧ t % 2 = t / 2 % 2 := by
        rw [key] at h; split_ifs at h with he <;> omega
      obtain ⟨a, ha⟩ := ih (t / 2) (by omega) h0 hu.1
      refine ⟨a + 1, ?_⟩
      have : t / 2 % 2 = 1 := by
        have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
        omega
      rw [pow_succ]; omega

/-- Reflection: on `[2^b, 2^(b+1))`, `bal x = 1 + bal (2^(b+1) - 1 - x)`. -/
lemma bal_reflect (b x : ℕ) (h1 : 2 ^ b ≤ x) (h2 : x < 2 ^ (b + 1)) :
    bal x = 1 + bal (2 ^ (b + 1) - 1 - x) := by
  induction b generalizing x with
  | zero =>
    have : x = 1 := by simp at h1 h2; omega
    subst this; rfl
  | succ b ih =>
    have hp : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by rw [pow_succ]; ring
    have hq : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    set y := x / 2
    set e := x % 2
    have hx : x = 2 * y + e := by omega
    have he : e < 2 := Nat.mod_lt _ (by norm_num)
    have hy1 : 2 ^ b ≤ y := by omega
    have hy2 : y < 2 ^ (b + 1) := by omega
    obtain ⟨y', hy'⟩ : ∃ y', y' = 2 ^ (b + 1) - 1 - y := ⟨_, rfl⟩
    have hx' : 2 ^ (b + 1 + 1) - 1 - x = 2 * y' + (1 - e) := by omega
    have hpar : y' % 2 = 1 - y % 2 := by omega
    rw [hx', bal_two_mul_add y' (1 - e) (by omega), hx, bal_two_mul_add y e he, ih y hy1 hy2, ← hy']
    have : (e = y % 2) ↔ (1 - e = y' % 2) := by omega
    by_cases hc : e = y % 2
    · rw [if_pos hc, if_pos (this.mp hc)]; ring
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]; ring

/-! ### Dyck factors and the balance -/

lemma fac_succ (a k : ℕ) : fac a (k + 1) = fac a k ++ [pf (a + 1 + k)] := by
  simp [fac, List.range_succ]

lemma fac_count (a k : ℕ) :
    ((fac a k).count false : ℤ) - (fac a k).count true = bal (a + k) - bal a := by
  induction k with
  | zero => simp [fac]
  | succ k ih =>
    rw [fac_succ, List.count_append, List.count_append, show a + (k + 1) = (a + k) + 1 by ring,
      bal_succ]
    simp only [sgn, show a + k + 1 = a + 1 + k by ring]
    cases pf (a + 1 + k) <;> simp <;> push_cast <;> linarith

lemma fac_length (a n : ℕ) : (fac a n).length = n := by simp [fac]

lemma fac_take (a n k : ℕ) (hk : k ≤ n) : (fac a n).take k = fac a k := by
  rw [fac, fac, ← List.map_take, List.take_range, Nat.min_eq_left hk]

lemma isDyck_fac_iff (a n : ℕ) :
    IsDyck (fac a n) ↔ bal (a + n) = bal a ∧ ∀ k ≤ n, bal a ≤ bal (a + k) := by
  unfold IsDyck
  rw [fac_length]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have := fac_count a n; rw [h1] at this; linarith
    · have := h2 k hk; rw [fac_take a n k hk] at this
      have h3 := fac_count a k
      have : ((fac a k).count true : ℤ) ≤ (fac a k).count false := by exact_mod_cast this
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have := fac_count a n; rw [h1] at this
      have : ((fac a n).count true : ℤ) = (fac a n).count false := by linarith
      exact_mod_cast this
    · rw [fac_take a n k hk]
      have := fac_count a k; have := h2 k hk
      have : ((fac a k).count true : ℤ) ≤ (fac a k).count false := by linarith
      exact_mod_cast this

/-! ### The number theory -/

lemma necessity (h : ℕ) : ∀ a c, a < c → bal a = h → bal c = h →
    (∀ t, a ≤ t → t ≤ c → (h : ℤ) ≤ bal t) → ∃ A B, 1 ≤ B ∧ B < A ∧ c - a = 2 ^ A - 2 ^ B := by
  induction h with
  | zero =>
    intro a c hac _ hc _
    have := bal_pos c (by omega); push_cast at hc; omega
  | succ h ih =>
    intro a c hac ha hc hall
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · rw [bal_zero] at ha; push_cast at ha; omega
      · exact h0
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · -- level one: both ends are Mersenne numbers
      obtain ⟨B, hB⟩ := eq_mersenne_of_bal_eq_one a ha1 (by simpa using ha)
      obtain ⟨A, hA⟩ := eq_mersenne_of_bal_eq_one c (by omega) (by simpa using hc)
      have hlt : B + 1 < A + 1 := by
        by_contra hn
        have : 2 ^ (A + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact ⟨A + 1, B + 1, by omega, hlt, by omega⟩
    · -- level at least two: reflect inside the binary block of `a`
      set b := Nat.log 2 a
      have hb1 : 2 ^ b ≤ a := Nat.pow_log_le_self 2 (by omega)
      have hb2 : a < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have hcb : c < 2 ^ (b + 1) - 1 := by
        by_contra hn
        have := hall (2 ^ (b + 1) - 1) (by omega) (by omega)
        have h1 : bal (2 ^ (b + 1) - 1) = 1 := bal_mersenne b
        push_cast at this; omega
      have ra := bal_reflect b a hb1 hb2
      have rc := bal_reflect b c (by omega) (by omega)
      obtain ⟨A, B, hB, hBA, hn⟩ := ih (2 ^ (b + 1) - 1 - c) (2 ^ (b + 1) - 1 - a) (by omega)
        (by push_cast at hc; linarith) (by push_cast at ha; linarith) (by
          intro t ht1 ht2
          have r := bal_reflect b (2 ^ (b + 1) - 1 - t) (by omega) (by omega)
          rw [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - t) = t by omega] at r
          have := hall (2 ^ (b + 1) - 1 - t) (by omega) (by omega)
          push_cast at this; linarith)
      exact ⟨A, B, hB, hBA, by omega⟩

/-! ### Main theorems -/

/-- **Corrected conjecture** (A014707 convention): for `n > 0`, the paperfolding sequence has a
Dyck factor of length `n` iff `n = 2^k - 2^i` with `1 ≤ i < k`. -/
theorem dyck_length_iff (n : ℕ) (hn : 0 < n) :
    (∃ i, IsDyck (fac i n)) ↔ ∃ k i, 1 ≤ i ∧ i < k ∧ n = 2 ^ k - 2 ^ i := by
  constructor
  · rintro ⟨a, hd⟩
    rw [isDyck_fac_iff] at hd
    obtain ⟨h1, h2⟩ := hd
    have hpos : 0 ≤ bal a := by
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · rw [bal_zero]
      · linarith [bal_pos a h0]
    obtain ⟨A, B, hB, hBA, hc⟩ := necessity (bal a).toNat a (a + n) (by omega)
      (Int.toNat_of_nonneg hpos).symm (by rw [h1]; exact (Int.toNat_of_nonneg hpos).symm)
      (by
        intro t ht1 ht2
        have := h2 (t - a) (by omega)
        rw [show a + (t - a) = t by omega] at this
        rw [Int.toNat_of_nonneg hpos]; exact this)
    exact ⟨A, B, hB, hBA, by omega⟩
  · rintro ⟨k, i, hi, hik, rfl⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp : 2 ^ (i' + 1) < 2 ^ (k' + 1) := Nat.pow_lt_pow_right (by norm_num) hik
    have hp1 : 1 ≤ 2 ^ (i' + 1) := Nat.one_le_two_pow
    refine ⟨2 ^ (i' + 1) - 1, ?_⟩
    rw [isDyck_fac_iff]
    refine ⟨?_, fun t ht => ?_⟩
    · rw [show 2 ^ (i' + 1) - 1 + (2 ^ (k' + 1) - 2 ^ (i' + 1)) = 2 ^ (k' + 1) - 1 by omega,
        bal_mersenne, bal_mersenne]
    · rw [bal_mersenne]; exact bal_pos _ (by omega)

/-- The statement exactly as written (with `0 ≤ i < k`) is false: `n = 1 = 2^1 - 2^0`, but a
factor of odd length is never a Dyck word. -/
theorem literal_false :
    ¬ ∀ n, (∃ i, IsDyck (fac i n)) ↔ ∃ k i, i < k ∧ n = 2 ^ k - 2 ^ i := by
  intro h
  obtain ⟨i, hi⟩ := (h 1).mpr ⟨1, 0, by norm_num, by norm_num⟩
  have h1 := hi.1
  simp only [fac, List.range_one, List.map_cons, List.map_nil] at h1
  generalize pf (i + 1) = x at h1
  cases x <;> simp at h1

/-- The same failure at `n = 1` in the complementary convention (OEIS A014577). -/
theorem literal_false_complement :
    ¬ ∀ n, (∃ i, IsDyck ((fac i n).map not)) ↔ ∃ k i, i < k ∧ n = 2 ^ k - 2 ^ i := by
  intro h
  obtain ⟨i, hi⟩ := (h 1).mpr ⟨1, 0, by norm_num, by norm_num⟩
  have h1 := hi.1
  simp only [fac, List.range_one, List.map_cons, List.map_nil] at h1
  generalize pf (i + 1) = x at h1
  cases x <;> simp at h1

/-- In the complementary convention (OEIS A014577) the word at positions `11..20` is a Dyck
word of length `10`, and `10` is not of the form `2^k - 2^i`. -/
theorem complement_ten :
    IsDyck ((fac 10 10).map not) ∧ ¬ ∃ k i, i < k ∧ 10 = 2 ^ k - 2 ^ i := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨k, i, hik, h⟩
  have hk : k ≤ 4 := by
    by_contra hn
    have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ i ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  interval_cases k <;> interval_cases i <;> simp_all

end PFDyck
