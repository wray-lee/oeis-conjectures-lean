import Proofs.CM_33_2_P5
import Mathlib.Data.Nat.Size

/-!
# Dyck factors of the complementary paperfolding sequence (OEIS A014577)

Mol, Rampersad and Shallit, *Dyck words, pattern avoidance, and automatic sequences*,
Commun. Math. 33(2) (2025), Paper 5, Conjecture 6.5, read for the complementary
regular paperfolding sequence `p̄ = A014577`, where `(fac i n).map not` is the factor of
`p̄` at positions `i + 1, …, i + n` (see `Proofs/CM_33_2_P5.lean`).

`Proofs/CM_33_2_P5.lean` shows that the conjectured set `{2^k - 2^i}` is wrong for `p̄`
(`literal_false_complement`, `complement_ten`). The theorem below gives the correct set: the
lengths of nonempty Dyck factors of `p̄` are exactly the `n` whose binary expansion is
`1^α (01)^j 0^β` with `α, β ≥ 1` and `j ≥ 0`, i.e. `n = 2^β ((2^α - 1) 4^j + (4^j - 1)/3)`.
-/

namespace PFDyck


def runCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => runCount ((n + 1) / 2) + if (n + 1) % 2 = ((n + 1) / 2) % 2 then 0 else 1
termination_by n => n
decreasing_by omega

lemma runCount_rec (u e : ℕ) (he : e < 2) :
    runCount (2 * u + e) = runCount u + if e = u % 2 then 0 else 1 := by
  rcases u with _ | u
  · interval_cases e <;> simp [runCount]
  · have h : 2 * (u + 1) + e = (2 * (u + 1) + e - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [runCount.eq_2]
    have h1 : (2 * (u + 1) + e - 1 + 1) / 2 = u + 1 := by omega
    have h2 : (2 * (u + 1) + e - 1 + 1) % 2 = e := by omega
    rw [h1, h2]

lemma runCount_even (u : ℕ) : runCount (2 * u) = runCount u + if u % 2 = 0 then 0 else 1 := by
  have h := runCount_rec u 0 (by norm_num)
  have h2u : 2 * u + 0 = 2 * u := rfl
  rw [← h2u, h]
  rcases Nat.mod_two_eq_zero_or_one u with h0 | h0 <;> rw [h0] <;> norm_num

lemma runCount_odd (u : ℕ) : runCount (2 * u + 1) = runCount u + if u % 2 = 0 then 1 else 0 := by
  have h := runCount_rec u 1 (by norm_num)
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one u with h0 | h0 <;> rw [h0] <;> norm_num

lemma runCount_cast_bal (t : ℕ) : (runCount t : ℤ) = bal t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | n
    · rw [runCount.eq_1]; rfl
    · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by norm_num)
      have key := bal_two_mul_add ((n + 1) / 2) ((n + 1) % 2) (Nat.mod_lt _ (by norm_num))
      rw [show 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 by omega] at key
      have hrec := runCount_rec ((n + 1) / 2) ((n + 1) % 2) (Nat.mod_lt _ (by norm_num))
      rw [show 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 by omega] at hrec
      have hIH : ((runCount ((n + 1) / 2) : ℕ) : ℤ) = bal ((n + 1) / 2) := ih ((n + 1) / 2) hlt
      rw [hrec, key]
      split_ifs <;> push_cast <;> omega

lemma runCount_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ runCount t := by
  have h := bal_pos t ht
  have h2 := runCount_cast_bal t
  omega

lemma runCount_mersenne (a : ℕ) : runCount (2 ^ (a + 1) - 1) = 1 := by
  have h := bal_mersenne a
  have h2 := runCount_cast_bal (2 ^ (a + 1) - 1)
  omega

lemma runCount_reflect (b x : ℕ) (h1 : 2 ^ b ≤ x) (h2 : x < 2 ^ (b + 1)) :
    runCount x = 1 + runCount (2 ^ (b + 1) - 1 - x) := by
  have h := bal_reflect b x h1 h2
  have hx := runCount_cast_bal x
  have hy := runCount_cast_bal (2 ^ (b + 1) - 1 - x)
  omega

lemma runCount_le_size (t : ℕ) : runCount t ≤ Nat.size t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | n
    · rw [runCount.eq_1]; simp
    · obtain ⟨u, e, he, h⟩ : ∃ u e, e < 2 ∧ n + 1 = 2 * u + e := ⟨(n + 1) / 2, (n + 1) % 2, Nat.mod_lt _ (by norm_num), by omega⟩
      have hh : n + 1 = 2 * u + e := h
      have hn2 : n = 2 * u + e - 1 := by omega
      rw [h, runCount_rec u e he]
      by_cases hu : u = 0
      · subst hu; interval_cases e <;> simp [runCount, Nat.size]
      · have hu1 : 1 ≤ u := by omega
        have hbit : 2 * u + e = Nat.bit (e = 1) u := by
          interval_cases e <;> simp [Nat.bit]
        have hne : Nat.bit (e = 1) u ≠ 0 := by
          interval_cases e <;> simp [Nat.bit] <;> omega
        have hs : Nat.size (2 * u + e) = Nat.size u + 1 := by
          rw [hbit]
          exact Nat.size_bit hne
        rw [hs]
        have hn : n + 1 = 2 * u + e := hh
        have hlt : u < n + 1 := by omega
        have := ih u hlt
        split_ifs <;> omega

/-! ### A and E -/

def A (n : ℕ) : ℕ := 2 ^ (n + 1) / 3

def E (m : ℕ) : ℕ := if m % 2 = 0 then (2 ^ m - 1) / 3 else (2 ^ m + 1) / 3

lemma pow_mod_three (n : ℕ) : 2 ^ (n + 1) % 3 = if n % 2 = 0 then 2 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, pow_succ, mul_comm, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
    · have : (n + 1) % 2 = 1 := by omega
      rw [this]; norm_num
    · have : (n + 1) % 2 = 0 := by omega
      rw [this]; norm_num

lemma two_pow_succ_eq (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [pow_succ]; ring

lemma two_pow_add_two (n : ℕ) : 2 ^ (n + 2) = 4 * 2 ^ n := by
  rw [show n + 2 = n + 1 + 1 by omega, pow_succ, two_pow_succ_eq]
  ring

lemma A_succ (n : ℕ) : A (n + 1) = 2 * A n + (if n % 2 = 0 then 1 else 0) := by
  unfold A
  have h1 : 3 * (2 ^ (n + 1) / 3) + 2 ^ (n + 1) % 3 = 2 ^ (n + 1) := Nat.div_add_mod _ _
  have h2 : 3 * (2 ^ (n + 2) / 3) + 2 ^ (n + 2) % 3 = 2 ^ (n + 2) := Nat.div_add_mod _ _
  have hr : 2 ^ (n + 1) % 3 = if n % 2 = 0 then 2 else 1 := pow_mod_three n
  have hr2 : 2 ^ (n + 2) % 3 = if n % 2 = 0 then 1 else 2 := by
    have hh := pow_mod_three (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at hh
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1' : (n + 1) % 2 = 1 := by omega
      rw [hh, h1']
      rw [h]; rfl
    · have h0' : (n + 1) % 2 = 0 := by omega
      rw [hh, h0']
      rw [h]; rfl
  have h2' : 3 * (2 ^ (n + 2) / 3) + (if n % 2 = 0 then 1 else 2) = 2 ^ (n + 2) := by
    rw [← hr2]; exact Nat.div_add_mod _ _
  rw [hr] at h1
  rw [hr2] at h2
  rw [two_pow_add_two] at h2' ⊢
  rw [two_pow_succ_eq] at h1 ⊢
  split_ifs at h1 h2' ⊢ <;> omega

lemma A_zero : A 0 = 0 := rfl

lemma A_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A n := by
  unfold A
  have h : 3 ≤ 2 ^ (n+1) := by
    rw [show n + 1 = (n - 1) + 1 + 1 by omega, two_pow_add_two]
    have : (0:ℕ) < 2 ^ (n-1) := Nat.pow_pos (by norm_num)
    omega
  omega

lemma A_mono (n : ℕ) : A n < A (n + 1) := by
  have h := A_succ n
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos : 0 < A n := A_pos n (by omega)
    split_ifs at h <;> omega

lemma A_lt_two_pow (n : ℕ) : A n < 2 ^ n := by
  unfold A
  rw [show 2 ^ (n+1) = 2 * 2 ^ n by rw [two_pow_succ_eq]]
  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)]
  have : 0 < 2 ^ n := by positivity
  omega

/-- Binary digit of `A p`: it is the alternating string, ending in `1` iff `p` is odd. -/
lemma A_mod_two (p : ℕ) : A p % 2 = if p % 2 = 1 then 1 else 0 := by
  rcases p with _ | p
  · rfl
  · rw [A_succ]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [if_pos h]
      have hp : (p + 1) % 2 = 1 := by omega
      rw [hp]
      norm_num
    · rw [if_neg (by omega)]
      have hp : (p + 1) % 2 = 0 := by omega
      rw [hp]
      norm_num


/-! ### Dyck criterion for the complementary sequence -/

lemma map_not_count_true (l : List Bool) : (l.map not).count true = l.count false := by
  have h := List.count_map_of_injective (f := not) (l := l) (x := false)
    (fun a b h => by cases a <;> cases b <;> simp_all)
  simpa using h

lemma map_not_count_false (l : List Bool) : (l.map not).count false = l.count true := by
  have h := List.count_map_of_injective (f := not) (l := l) (x := true)
    (fun a b h => by cases a <;> cases b <;> simp_all)
  simpa using h

lemma map_not_take (l : List Bool) (k : ℕ) : (l.map not).take k = (l.take k).map not := by
  rw [List.map_take]

lemma fac_count_not (a k : ℕ) :
    (((fac a k).map not).count true : ℤ) - ((fac a k).map not).count false = bal (a + k) - bal a := by
  rw [map_not_count_true, map_not_count_false]
  have := fac_count a k
  linarith

/-- A factor of the complementary sequence is a Dyck word iff the balance at the two ends
agree and the balance never rises above the starting value in between. -/
theorem isDyck_fac_iff_not (a n : ℕ) :
    IsDyck ((fac a n).map not) ↔ bal (a + n) = bal a ∧ ∀ k ≤ n, bal (a + k) ≤ bal a := by
  unfold IsDyck
  simp only [fac_length, List.length_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have := fac_count_not a n
      rw [h1] at this; linarith
    · have := h2 k (by simpa using hk)
      rw [map_not_take, fac_take a n k hk] at this
      have h3 := fac_count_not a k
      have h4 : ((fac a k).map not).count true ≤ ((fac a k).map not).count false := by exact_mod_cast this
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have := fac_count_not a n; rw [h1] at this
      have : ((fac a n).map not).count true = ((fac a n).map not).count false := by linarith
      exact_mod_cast this
    · rw [map_not_take, fac_take a n k hk]
      have h1' := fac_count_not a k
      have h2' := h2 k hk
      have h5 : ((fac a k).map not).count true ≤ ((fac a k).map not).count false := by linarith
      exact_mod_cast h5

/-! ### Records and the closed form of the record set -/

/-- `Rec u`: every `v ≤ u` has at most as many binary runs as `u`. -/
def Rec (u : ℕ) : Prop := ∀ v ≤ u, runCount v ≤ runCount u

/-- The fixed set of lengths, in the `A`/`E` parametrization. -/
def Good (u : ℕ) : Prop :=
  u = 0 ∨ (∃ p, 1 ≤ p ∧ u = A p) ∨
    (∃ p m, 1 ≤ p ∧ 1 ≤ m ∧ m ≤ p - 2 ∧ m % 2 = p % 2 ∧ u = A p - E m)

lemma rec_zero : Rec 0 := by
  intro v hv
  have : v = 0 := by omega
  subst this
  exact le_rfl

lemma rec_mono {u v : ℕ} (hu : Rec u) (hv : v ≤ u) (hr : runCount v = runCount u) : Rec v := by
  intro w hw
  have := hu w (le_trans hw hv)
  omega

/-- `A p` has exactly `p` runs. -/
lemma runCount_A (p : ℕ) : runCount (A p) = p := by
  induction p with
  | zero => rw [A_zero, runCount.eq_1]
  | succ p ih =>
    rw [A_succ]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have hlow : A p % 2 = 0 := by rw [A_mod_two, h]; rfl
      rw [if_pos h, runCount_rec (A p) 1 (by norm_num), hlow, if_neg (by norm_num), ih]
    · have hlow : A p % 2 = 1 := by rw [A_mod_two, h]; rfl
      rw [if_neg (by omega), runCount_rec (A p) 0 (by norm_num), hlow, if_neg (by norm_num), ih]

/-- The minimum `n`-run number. -/
lemma A_min : ∀ n u : ℕ, u < A n → runCount u ≤ n - 1 := by
  intro n
  induction n with
  | zero =>
    intro u h
    rw [A_zero] at h
    omega
  | succ n ih =>
    intro u h
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have h1 : A (0 + 1) = 1 := rfl
      rw [h1] at h
      have hu : u = 0 := by omega
      subst hu
      show runCount 0 ≤ 1 - 1
      rw [runCount.eq_1]
    · set b := if n % 2 = 0 then 1 else 0 with hb
      have hA : A (n + 1) = 2 * A n + b := A_succ n
      have hb2 : b < 2 := by rw [hb]; split_ifs <;> omega
      have hApos : 0 < A n := A_pos n hn
      have hnpos : 0 < n := hn
      rcases lt_or_ge u (2 * A n) with hlt | hge
      · have hu : u / 2 < A n := by omega
        have h1 := ih (u / 2) hu
        have h2 := runCount_rec (u / 2) (u % 2) (Nat.mod_lt _ (by norm_num))
        rw [show 2 * (u / 2) + u % 2 = u by omega] at h2
        rw [h2]
        split_ifs <;> omega
      · have hb1 : b = 1 := by omega
        have hu : u = 2 * A n := by omega
        subst hu
        have hn2 : n % 2 = 0 := by
          rw [hb] at hb1
          split_ifs at hb1 <;> omega
        have hlow : A n % 2 = 0 := by
          rw [A_mod_two, hn2]
          rfl
        have h2 := runCount_rec (A n) 0 (by norm_num)
        rw [show 2 * A n + 0 = 2 * A n from rfl] at h2
        rw [h2, hlow]
        rw [if_pos rfl, Nat.add_zero, runCount_A]
        omega

/-- Record criterion. -/
lemma rec_iff (u : ℕ) : Rec u ↔ u < A (runCount u + 1) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h1 := h _ hc
    have h2 : runCount (A (runCount u + 1)) = runCount u + 1 := by
      rw [runCount_A]
    omega
  · intro h v hv
    have hle : v < A (runCount u + 1) := lt_of_le_of_lt hv h
    have := A_min (runCount u + 1) v hle
    omega



/-! ### Arithmetic of `E` -/

lemma pow_mod_three' (k : ℕ) (hk : 1 ≤ k) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  rcases k with _ | k
  · omega
  · rw [pow_mod_three k]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h2 : (k+1) % 2 = 1 := by omega
      rw [h, h2]; rfl
    · have h2 : (k+1) % 2 = 0 := by omega
      rw [h, h2]; rfl

lemma two_pow_even {k : ℕ} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  omega

lemma three_dvd_sub_one {k : ℕ} (hk : 1 ≤ k) (h : k % 2 = 0) : 3 * ((2 ^ k - 1) / 3) = 2 ^ k - 1 := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  have hmod := pow_mod_three' k hk
  rw [if_pos h] at hmod
  have := Nat.div_add_mod (2 ^ k - 1) 3
  omega

lemma E_even {m : ℕ} (h : m % 2 = 0) : E m = (2 ^ m - 1) / 3 := by
  unfold E; rw [if_pos h]

lemma E_odd_form {m : ℕ} (h : m % 2 = 1) : E m = (2 ^ m + 1) / 3 := by
  unfold E; rw [if_neg (by omega)]

lemma three_mul_E_even {m : ℕ} (h : m % 2 = 0) : 3 * E m = 2 ^ m - 1 := by
  rcases m with _ | m
  · rfl
  · rw [E_even h]
    exact three_dvd_sub_one (by omega) h

lemma three_mul_E_odd {m : ℕ} (h : m % 2 = 1) : 3 * E m = 2 ^ m + 1 := by
  rw [E_odd_form h]
  have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have hmod := pow_mod_three' m (by omega)
  rw [if_neg (by omega)] at hmod
  have := Nat.div_add_mod (2 ^ m + 1) 3
  omega

lemma E_zero : E 0 = 0 := rfl

lemma four_le_two_pow {m : ℕ} (hm : 2 ≤ m) : 4 ≤ 2 ^ m := by
  have h2 : (2:ℕ) ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  norm_num at h2
  exact h2

lemma E_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ E m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have hm2 : 2 ≤ m := by omega
    have h4 := four_le_two_pow hm2
    have h3 := three_mul_E_even h
    omega
  · have h3 := three_mul_E_odd h
    have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    omega

lemma E_odd {m : ℕ} (hm : 1 ≤ m) : E m % 2 = 1 := by
  have he := two_pow_even hm
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have hm2 : 2 ≤ m := by omega
    have h4 := four_le_two_pow hm2
    have h3 := three_mul_E_even h
    omega
  · have h3 := three_mul_E_odd h
    omega

lemma E_succ {m : ℕ} :
    E (m + 1) = 2 * E m + (if m % 2 = 0 then 1 else 0) - (if m % 2 = 0 then 0 else 1) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 := three_mul_E_even h
    have hm1 : (m+1) % 2 = 1 := by omega
    have h2 := three_mul_E_odd hm1
    rw [if_pos h, if_pos h, Nat.sub_zero]
    have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    have hp2 := two_pow_succ_eq m
    omega
  · have h1 := three_mul_E_odd h
    have hm1 : (m+1) % 2 = 0 := by omega
    have h2 := three_mul_E_even hm1
    rw [if_neg (by omega), if_neg (by omega), Nat.add_zero]
    have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    have hp2 := two_pow_succ_eq m
    omega

/-! ### Bounds and bit recursion for `A p - E m` -/

lemma E_le_two_pow {m : ℕ} (hm : 1 ≤ m) : E m ≤ 2 ^ m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h3 := three_mul_E_even h
    have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    omega
  · have h3 := three_mul_E_odd h
    have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    omega

lemma two_pow_eq_eight_mul {p : ℕ} (hp : 2 ≤ p) : (2:ℕ) ^ (p + 1) = 8 * 2 ^ (p - 2) := by
  rcases p with _ | _ | q
  · omega
  · omega
  · show (2:ℕ) ^ (q + 1 + 1 + 1) = 8 * 2 ^ (q + 1 + 1 - 2)
    rw [show q + 1 + 1 - 2 = q by omega]
    ring

lemma E_lt_A {p m : ℕ} (hm : 1 ≤ m) (hle : m ≤ p - 2) : E m < A p := by
  have hp2' : 2 ≤ p := by omega
  have hp : 1 ≤ p := by omega
  have h6 := two_pow_eq_eight_mul hp2'
  have h2 : 2 ^ m ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by norm_num) (show m ≤ p - 2 from hle)
  have h4 : 2 ^ (p - 2) < A p := by
    have h7 := Nat.div_add_mod (2 ^ (p+1)) 3
    have h8 : 2 ^ (p+1) % 3 = if p % 2 = 0 then 2 else 1 := pow_mod_three p
    show 2 ^ (p - 2) < 2 ^ (p + 1) / 3
    rw [h8, h6] at h7
    split_ifs at h7 <;> omega
  rcases m with _ | m
  · rw [E_zero]; exact A_pos p hp
  · have h1 : E (m+1) ≤ 2 ^ (m+1) := E_le_two_pow (by omega)
    exact lt_of_le_of_lt (le_trans h1 h2) h4

lemma A_sub_E_pos {p m : ℕ} (hm : 1 ≤ m) (hle : m ≤ p - 2) : 0 < A p - E m := by
  have := E_lt_A hm hle
  omega

lemma A_sub_E_lt_two_pow {p m : ℕ} (hp : 1 ≤ p) (hle : m ≤ p - 1) : A p - E m < 2 ^ p := by
  have h1 : A p < 2 ^ p := A_lt_two_pow p
  omega


/-! ### Bit recursion for the parametrized record elements -/

lemma two_pow_eq_eight_mul' {p : ℕ} (hp : 2 ≤ p) : (2:ℕ) ^ (p + 1) = 8 * 2 ^ (p - 2) :=
  two_pow_eq_eight_mul hp

lemma E_step_even {m : ℕ} (hm : 2 ≤ m) (h : m % 2 = 0) : E m + 1 = 2 * E (m - 1) := by
  have h1 : 3 * E m = 2 ^ m - 1 := three_mul_E_even h
  have h2 : 3 * E (m - 1) = 2 ^ (m - 1) + 1 := three_mul_E_odd (by omega)
  have hmm : m - 1 + 1 = m := by omega
  have ht : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← hmm]
    rw [pow_succ]
    ring
  have h3 : 3 * (E m + 1) = 3 * (2 * E (m - 1)) := by omega
  exact Nat.mul_left_cancel (by norm_num : 0 < 3) h3

lemma E_step_odd {m : ℕ} (hm : 1 ≤ m) (h : m % 2 = 1) : E m = 2 * E (m - 1) + 1 := by
  have h1 : 3 * E m = 2 ^ m + 1 := three_mul_E_odd h
  have h2 : 3 * E (m - 1) = 2 ^ (m - 1) - 1 := three_mul_E_even (by omega)
  have hmm : m - 1 + 1 = m := by omega
  have ht : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← hmm]
    rw [pow_succ]
    ring
  have h3 : 3 * E m = 3 * (2 * E (m - 1) + 1) := by omega
  exact Nat.mul_left_cancel (by norm_num : 0 < 3) h3

lemma A_sub_E_step {p m : ℕ} (hm : 1 ≤ m) (hpar : m % 2 = p % 2)
    (hle : m ≤ p - 2) :
    A p - E m = 2 * (A (p - 1) - E (m - 1)) + (if p % 2 = 0 then 1 else 0) := by
  have hp : 2 ≤ p := by omega
  have hX : E m ≤ A p := le_of_lt (E_lt_A (m := m) hm hle)
  have hY : E (m - 1) ≤ A (p - 1) := by
    rcases Nat.eq_or_lt_of_le hm with he | hgt
    · have : m - 1 = 0 := by omega
      rw [this, E_zero]
      exact Nat.zero_le _
    · have hlt : m ≥ 2 := by omega
      have h1 : E (m - 1) < A (p - 1) := by
        have := E_lt_A (m := m - 1) (by omega) (show m - 1 ≤ (p - 1) - 2 by omega)
        exact this
      omega
  have hA := A_succ (p - 1)
  have hpp : p - 1 + 1 = p := by omega
  rw [hpp] at hA
  rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
  · have hm2 : m % 2 = 0 := by omega
    have hE := E_step_even (by omega : 2 ≤ m) hm2
    have hq : (p - 1) % 2 = 1 := by omega
    rw [hq] at hA
    rw [if_neg (by omega)] at hA
    rw [if_pos hp2]
    omega
  · have hm2 : m % 2 = 1 := by omega
    have hE := E_step_odd (by omega : 1 ≤ m) hm2
    have hq : (p - 1) % 2 = 0 := by omega
    rw [hq] at hA
    rw [if_pos rfl] at hA
    rw [if_neg (by omega)]
    omega


/-! ### Plan of the main proof

Necessity: `pair_of_dyck` (reflect an upper-bound interval until its ends have different bit
lengths, giving two records whose run counts differ by one), then `shape_of_pair` (the
four-case algebra of M1 §5). Sufficiency: `pair_of_shape` (the explicit construction of
M1 §7), then `dyck_of_pair`.
-/

/-! ### `Rec` and `Good` agree -/

lemma pow_half_le_A {p : ℕ} (hp : 1 ≤ p) : 2 ^ (p - 1) ≤ A p := by
  have h4 : (2:ℕ) ^ (p + 1) = 4 * 2 ^ (p - 1) := by
    rw [show p + 1 = p - 1 + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  rw [A, h4, Nat.le_div_iff_mul_le (by norm_num)]
  have hpos : 0 < 2 ^ (p - 1) := pow_pos (by norm_num) _
  omega

lemma two_E_le_A {p m : ℕ} (hm : 1 ≤ m) (hle : m ≤ p - 2) : 2 * E m ≤ A p := by
  have hp : 1 ≤ p := by omega
  have h1 : E m ≤ 2 ^ m := E_le_two_pow hm
  have h2 : 2 ^ (m + 1) ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [two_pow_succ_eq] at h2
  have h3 := pow_half_le_A hp
  have h4 : 2 * E m ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
  omega

lemma A_sub_E_mod_two {p m : ℕ} (hm : 1 ≤ m) (hle : m ≤ p - 2) :
    (A p - E m) % 2 = if p % 2 = 0 then 1 else 0 := by
  have hX : E m ≤ A p := le_of_lt (E_lt_A hm hle)
  have h2 : E m % 2 = 1 := E_odd hm
  have h1 : A p % 2 = if p % 2 = 1 then 1 else 0 := A_mod_two p
  obtain ⟨a2, ha2⟩ : ∃ a2, A p = 2 * a2 + A p % 2 := ⟨A p / 2, by omega⟩
  obtain ⟨e2, he2⟩ : ∃ e2, E m = 2 * e2 + 1 := ⟨E m / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have hr : A p % 2 = 0 := by rw [h1, if_neg (by omega)]
    rw [if_pos hp]
    omega
  · have hr : A p % 2 = 1 := by rw [h1, if_pos hp]
    rw [if_neg (by omega)]
    omega

/-- `A p - 1` has `p - 1` runs. -/
lemma runCount_pred_A (p : ℕ) : runCount (A p - 1) = p - 1 := by
  induction p with
  | zero => rw [A_zero, Nat.zero_sub, runCount.eq_1]
  | succ p ih =>
    have hA := A_succ p
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · rw [hA, if_pos hp]
      have hq : 2 * A p + 1 - 1 = 2 * A p := by omega
      rw [hq]
      have hlow : A p % 2 = 0 := by rw [A_mod_two, hp]; rfl
      have hr := runCount_rec (A p) 0 (by norm_num)
      rw [show 2 * A p + 0 = 2 * A p from rfl] at hr
      rw [hr, hlow, if_pos rfl, Nat.add_zero, runCount_A]
      omega
    · rw [hA, if_neg (by omega), Nat.add_zero]
      have hq : 2 * A p - 1 = 2 * (A p - 1) + 1 := by
        have := A_pos p (by omega : 1 ≤ p); omega
      rw [hq]
      have hlow : (A p - 1) % 2 = 0 := by
        have h1 : A p % 2 = 1 := by rw [A_mod_two, hp]; rfl
        have := A_pos p (by omega : 1 ≤ p); omega
      have hr := runCount_rec (A p - 1) 1 (by norm_num)
      rw [hr, hlow, if_neg (by norm_num), ih]
      omega

/-- `A p - E m` has `p - 1` runs. -/
lemma runCount_A_sub_E : ∀ (m p : ℕ), 1 ≤ p → 1 ≤ m → m ≤ p - 2 → m % 2 = p % 2 →
    runCount (A p - E m) = p - 1 := by
  intro m
  induction m with
  | zero => intro p hp hm; omega
  | succ m ih =>
    intro p hp hm hmle hpar
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have hE1 : E 1 = 1 := by decide
      show runCount (A p - E 1) = p - 1
      rw [hE1]
      exact runCount_pred_A p
    · have hstep := A_sub_E_step (p := p) (m := m + 1) (by omega) hpar (by omega)
      rw [show m + 1 - 1 = m by omega] at hstep
      have hih := ih (p - 1) (by omega) (by omega) (by omega) (by omega)
      rw [hstep]
      have he2 : (if p % 2 = 0 then 1 else 0) < 2 := by split_ifs <;> norm_num
      rw [runCount_rec (A (p - 1) - E m) (if p % 2 = 0 then 1 else 0) he2, hih]
      have hmod := A_sub_E_mod_two (p := p - 1) (m := m) (by omega) (by omega)
      have hne : (if p % 2 = 0 then 1 else 0) ≠ (A (p - 1) - E m) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one p with h | h
        · have h0 : (p - 1) % 2 = 1 := by omega
          rw [h0] at hmod
          rw [if_neg (by norm_num : ¬((1:ℕ) = 0))] at hmod
          rw [if_pos h]
          omega
        · have h0 : (p - 1) % 2 = 0 := by omega
          rw [h0] at hmod
          rw [if_pos rfl] at hmod
          rw [if_neg (by omega)]
          omega
      rw [if_neg hne]
      omega

/-- `Good` implies `Rec`. -/
lemma rec_of_good (u : ℕ) (h : Good u) : Rec u := by
  rcases h with rfl | ⟨p, hp, rfl⟩ | ⟨p, m, hp, hm, hmle, hpar, rfl⟩
  · exact rec_zero
  · rw [rec_iff, runCount_A]
    exact A_mono p
  · rw [rec_iff, runCount_A_sub_E m p hp hm hmle hpar, show p - 1 + 1 = p by omega]
    exact Nat.sub_lt (A_pos p hp) (E_pos hm)

/-- One binary step of the `Good` induction. -/
lemma good_step {w e : ℕ} (he : e < 2) (hu : Rec (2 * w + e)) (hw : Good w) :
    Good (2 * w + e) := by
  have hR := runCount_rec w e he
  rcases hw with rfl | ⟨p, hp1, rfl⟩ | ⟨p, m, hp1, hm1, hmle, hpar, rfl⟩
  · interval_cases e
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨1, by norm_num, rfl⟩)
  · rcases Nat.mod_two_eq_zero_or_one p with hpe | hpo
    · have hw2 : A p % 2 = 0 := by rw [A_mod_two, hpe]; rfl
      have hAs : A (p + 1) = 2 * A p + 1 := by rw [A_succ, if_pos hpe]
      interval_cases e
      · refine Or.inr (Or.inr ⟨p + 1, 1, by omega, by omega, by omega, by omega, ?_⟩)
        have hE1 : E 1 = 1 := by decide
        rw [hE1, hAs]
        omega
      · refine Or.inr (Or.inl ⟨p + 1, by omega, ?_⟩)
        rw [← hAs]
    · have hw2 : A p % 2 = 1 := by rw [A_mod_two, hpo]; rfl
      have hAs : A (p + 1) = 2 * A p := by rw [A_succ, if_neg (by omega), Nat.add_zero]
      interval_cases e
      · have h2Ap : 2 * A p + 0 = 2 * A p := by omega
        rw [h2Ap]
        refine Or.inr (Or.inl ⟨p + 1, by omega, ?_⟩)
        rw [← hAs]
      · exfalso
        have hRu : runCount (2 * A p + 1) = p := by
          rw [runCount_rec (A p) 1 (by norm_num), hw2, if_pos rfl, Nat.add_zero, runCount_A]
        have hc := (rec_iff (2 * A p + 1)).mp hu
        rw [hRu, ← hAs] at hc
        omega
  · have hRw : runCount (A p - E m) = p - 1 := runCount_A_sub_E m p hp1 hm1 hmle hpar
    have hw2 : (A p - E m) % 2 = if p % 2 = 0 then 1 else 0 := A_sub_E_mod_two hm1 hmle
    have hX : E m ≤ A p := le_of_lt (E_lt_A hm1 hmle)
    have h2E := two_E_le_A hm1 hmle
    have hstep := A_sub_E_step (p := p + 1) (m := m + 1) (by omega) (by omega) (by omega)
    rw [show p + 1 - 1 = p by omega, show m + 1 - 1 = m by omega] at hstep
    have hgood : Good (A (p + 1) - E (m + 1)) :=
      Or.inr (Or.inr ⟨p + 1, m + 1, by omega, by omega, by omega, by omega, rfl⟩)
    rcases Nat.mod_two_eq_zero_or_one p with hpe | hpo
    · have hp1' : (p + 1) % 2 = 1 := by omega
      rw [hp1', if_neg (by norm_num : ¬((1:ℕ) = 0))] at hstep
      rw [hpe, if_pos rfl] at hw2
      interval_cases e
      · rw [show 2 * (A p - E m) + 0 = A (p + 1) - E (m + 1) from by rw [hstep]]
        exact hgood
      · exfalso
        have hRu : runCount (2 * (A p - E m) + 1) = p - 1 := by
          rw [runCount_rec (A p - E m) 1 (by norm_num), hw2, if_pos rfl, Nat.add_zero, hRw]
        have hc := (rec_iff (2 * (A p - E m) + 1)).mp hu
        rw [hRu, show p - 1 + 1 = p by omega] at hc
        omega
    · have hp1' : (p + 1) % 2 = 0 := by omega
      rw [hp1', if_pos rfl] at hstep
      rw [hpo, if_neg (by norm_num : ¬((1:ℕ) = 0))] at hw2
      interval_cases e
      · exfalso
        have hRu : runCount (2 * (A p - E m) + 0) = p - 1 := by
          rw [runCount_rec (A p - E m) 0 (by norm_num), hw2, if_pos rfl, Nat.add_zero, hRw]
        have hc := (rec_iff (2 * (A p - E m) + 0)).mp hu
        rw [hRu, show p - 1 + 1 = p by omega] at hc
        omega
      · rw [show 2 * (A p - E m) + 1 = A (p + 1) - E (m + 1) from by rw [hstep]]
        exact hgood

/-- Halving a record gives a record. -/
lemma rec_div_two {u : ℕ} (hu : 0 < u) (h : Rec u) : Rec (u / 2) := by
  intro w' hw'
  have hu2 : 2 * (u / 2) + u % 2 = u := by omega
  rcases Nat.lt_or_ge w' (u / 2) with hlt | hge
  · have h1 : runCount (2 * w') ≤ runCount u := h _ (by omega)
    have h2 : runCount (2 * w' + 1) ≤ runCount u := h _ (by omega)
    have hr1 := runCount_rec w' 0 (by norm_num)
    have hr2 := runCount_rec w' 1 (by norm_num)
    rw [show 2 * w' + 0 = 2 * w' from rfl] at hr1
    have hkey := runCount_rec (u / 2) (u % 2) (Nat.mod_lt _ (by norm_num))
    rw [hu2] at hkey
    have hupper : runCount u ≤ runCount (u / 2) + 1 := by
      rw [hkey]; split_ifs <;> omega
    rcases Nat.mod_two_eq_zero_or_one w' with hw | hw
    · rw [hw] at hr1 hr2
      rw [if_pos rfl] at hr1
      rw [if_neg (by norm_num : ¬((1:ℕ) = 0))] at hr2
      omega
    · rw [hw] at hr1 hr2
      rw [if_neg (by omega)] at hr1
      rw [if_pos rfl] at hr2
      omega
  · have : w' = u / 2 := by omega
    subst this
    exact le_rfl

/-- `Rec` implies `Good`. -/
lemma good_of_rec : ∀ u : ℕ, Rec u → Good u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · exact Or.inl rfl
    · have hw : Rec (u / 2) := rec_div_two hpos h
      have hgood : Good (u / 2) := ih (u / 2) (by omega) hw
      have hrw : u = 2 * (u / 2) + u % 2 := by omega
      have hstep := good_step (w := u / 2) (e := u % 2) (Nat.mod_lt _ (by norm_num))
        (by rwa [← hrw]) hgood
      rwa [hrw]

/-- The fixed set of lengths, in the `A`/`E` parametrization, is exactly the record set. -/
theorem rec_iff_good (u : ℕ) : Rec u ↔ Good u :=
  ⟨good_of_rec u, rec_of_good u⟩

/-! ### From a pair of records to a Dyck factor, and back -/

/-- `v ≤ u` whenever `u` is a record and `runCount u = runCount v + 1`. -/
lemma le_of_rec_runCount {u v : ℕ} (hv : Rec v) (hr : runCount u = runCount v + 1) : v ≤ u := by
  rcases le_or_gt v u with h | h
  · exact h
  · have h2 : runCount u ≤ runCount v := hv u (le_of_lt h)
    omega

/-- **Construction.** Records `u, v` with run counts one apart give a Dyck factor of length
`u + v + 1`, essentially the mirror image of the interval `[u, v]`. -/
lemma dyck_of_pair {u v : ℕ} (hu : Rec u) (hv : Rec v) (hr : runCount u = runCount v + 1) :
    ∃ i, IsDyck ((fac i (u + v + 1)).map not) := by
  -- work in a block `[2^b, 2^(b+1))` containing both `u` and `v`
  obtain ⟨b, hb⟩ : ∃ b, 1 ≤ b ∧ u < 2 ^ b ∧ v < 2 ^ b := by
    refine ⟨Nat.size u + Nat.size v + 1, by omega, ?_, ?_⟩
    · have h1 : u < 2 ^ Nat.size u := Nat.lt_size_self u
      have h2 : Nat.size u < Nat.size u + Nat.size v + 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have h1 : v < 2 ^ Nat.size v := Nat.lt_size_self v
      have h2 : Nat.size v ≤ Nat.size u + Nat.size v + 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbal : bal u = bal v + 1 := by
    have h1 := runCount_cast_bal u
    have h2 := runCount_cast_bal v
    omega
  set a := 2 ^ (b + 1) - 1 - u with ha
  have ha1 : 2 ^ b ≤ a := by
    have := Nat.one_le_two_pow (n := b)
    simp only [ha]; omega
  have ha2 : a < 2 ^ (b + 1) := by simp only [ha]; omega
  refine ⟨a, ?_⟩
  rw [isDyck_fac_iff_not]
  have key : ∀ k, k ≤ u + v + 1 → bal (a + k) ≤ bal a := by
    intro k hk
    rcases lt_or_ge k (u + 1) with hku | hku
    · -- `k ≤ u`: reflect inside the block of `a`
      have hk' : k ≤ u := by omega
      have hz : a + k = 2 ^ (b + 1) - 1 - (u - k) := by simp only [ha]; omega
      have hz1 : 2 ^ b ≤ 2 ^ (b + 1) - 1 - (u - k) := by
        have := Nat.one_le_two_pow (n := b); omega
      have hz2 : 2 ^ (b + 1) - 1 - (u - k) < 2 ^ (b + 1) := by omega
      have h1 := bal_reflect b (2 ^ (b + 1) - 1 - (u - k)) hz1 hz2
      have h2 : bal (a + k) = 1 + bal (u - k) := by
        rw [hz]
        rw [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - (u - k)) = u - k by omega] at h1
        exact h1
      have h3 : bal (u - k) ≤ bal u := by
        have h4 := hu (u - k) (by omega)
        have h5 := runCount_cast_bal (u - k)
        have h6 := runCount_cast_bal u
        omega
      have h7 : bal a = 1 + bal u := by
        have h8 := bal_reflect b a ha1 ha2
        rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
        exact h8
      rw [h7, h2]; linarith
    · -- `k ≥ u + 1`: reflect inside the block above `2^(b+1)`, then inside the block of `v`
      have hk2 : k ≤ u + v + 1 := hk
      set s := k - u - 1 with hs
      have hs1 : s ≤ v := by omega
      have hz : a + k = 2 ^ (b + 1) + s := by simp only [ha]; omega
      have hz1 : 2 ^ (b + 1) ≤ 2 ^ (b + 1) + s := by omega
      have hz2 : 2 ^ (b + 1) + s < 2 ^ (b + 1 + 1) := by
        have := Nat.one_le_two_pow (n := b); omega
      have h1 := bal_reflect (b + 1) (2 ^ (b + 1) + s) hz1 hz2
      have h2 : bal (a + k) = 1 + bal (2 ^ (b + 1) - 1 - s) := by
        rw [hz]
        have h3 : 2 ^ (b + 1 + 1) - 1 - (2 ^ (b + 1) + s) = 2 ^ (b + 1) - 1 - s := by
          have := Nat.one_le_two_pow (n := b); omega
        rw [h3] at h1; exact h1
      have h5 : bal (2 ^ (b + 1) - 1 - s) = 1 + bal s := by
        have hz1' : 2 ^ b ≤ 2 ^ (b + 1) - 1 - s := by
          have := Nat.one_le_two_pow (n := b); omega
        have hz2' : 2 ^ (b + 1) - 1 - s < 2 ^ (b + 1) := by omega
        have h := bal_reflect b (2 ^ (b + 1) - 1 - s) hz1' hz2'
        rwa [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - s) = s by omega] at h
      have h6 : bal s ≤ bal v := by
        have h7 := hv s (by omega)
        have h8 := runCount_cast_bal s
        have h9 := runCount_cast_bal v
        omega
      have h7 : bal a = 1 + bal u := by
        have h8 := bal_reflect b a ha1 ha2
        rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
        exact h8
      have hbv : bal v = bal u - 1 := by
        have h8 := runCount_cast_bal u
        have h9 := runCount_cast_bal v
        omega
      rw [h7, h2, h5]; linarith
  refine ⟨?_, key⟩
  -- the two ends balance: `bal (2^(b+1) + v) = 2 + bal v = 1 + bal u`
  have hend : a + (u + v + 1) = 2 ^ (b + 1) + v := by simp only [ha]; omega
  have hz1 : 2 ^ (b + 1) ≤ 2 ^ (b + 1) + v := by omega
  have hz2 : 2 ^ (b + 1) + v < 2 ^ (b + 1 + 1) := by
    have := Nat.one_le_two_pow (n := b); omega
  have h1 := bal_reflect (b + 1) (2 ^ (b + 1) + v) hz1 hz2
  have h2 : bal (2 ^ (b + 1) + v) = 1 + bal (2 ^ (b + 1) - 1 - v) := by
    have h3 : 2 ^ (b + 1 + 1) - 1 - (2 ^ (b + 1) + v) = 2 ^ (b + 1) - 1 - v := by
      have := Nat.one_le_two_pow (n := b); omega
    rw [h3] at h1; exact h1
  have h3 : bal (2 ^ (b + 1) - 1 - v) = 1 + bal v := by
    have hz1' : 2 ^ b ≤ 2 ^ (b + 1) - 1 - v := by
      have := Nat.one_le_two_pow (n := b); omega
    have hz2' : 2 ^ (b + 1) - 1 - v < 2 ^ (b + 1) := by omega
    have h := bal_reflect b (2 ^ (b + 1) - 1 - v) hz1' hz2'
    rwa [show 2 ^ (b + 1) - 1 - (2 ^ (b + 1) - 1 - v) = v by omega] at h
  have h4 : bal a = 1 + bal u := by
    have h8 := bal_reflect b a ha1 ha2
    rw [show 2 ^ (b + 1) - 1 - a = u by simp only [ha]; omega] at h8
    exact h8
  rw [hend, h2, h3, h4]; linarith

lemma bal_two_pow : ∀ m : ℕ, 1 ≤ m → bal (2 ^ m) = 2 := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    have h2 : (2:ℕ) ^ (m + 1) = 2 * 2 ^ m := two_pow_succ_eq m
    rw [h2]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; decide
    · have he : (2:ℕ) ^ m % 2 = 0 := two_pow_even h0
      have h := bal_two_mul_add (2^m) 0 (by norm_num)
      rw [show 2 * 2 ^ m + 0 = 2 * 2^m from rfl] at h
      rw [h, he, if_pos rfl, ih h0]
      norm_num

/-- Bit-length of a number in the block `[2^(k-1), 2^k)`. -/
lemma size_of_block {x k : ℕ} (hk : 1 ≤ k) (h1 : 2 ^ (k - 1) ≤ x) (h2 : x < 2 ^ k) :
    Nat.size x = k := by
  refine le_antisymm (Nat.size_le.mpr h2) ?_
  have h := Nat.lt_size.mpr h1
  omega

/-- Reflection, stated with `Nat.size`. -/
lemma runCount_reflect' {x : ℕ} (hx : x ≠ 0) :
    runCount x = 1 + runCount (2 ^ Nat.size x - 1 - x) := by
  have hpos : 0 < Nat.size x := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
  have hb1 : 2 ^ (Nat.size x - 1) ≤ x := Nat.lt_size.mp (by omega)
  have hb2 : x < 2 ^ (Nat.size x - 1 + 1) := by
    rw [show Nat.size x - 1 + 1 = Nat.size x by omega]
    exact Nat.lt_size_self x
  have h := runCount_reflect (Nat.size x - 1) x hb1 hb2
  rwa [show Nat.size x - 1 + 1 = Nat.size x by omega] at h

lemma bal_reflect' {x : ℕ} (hx : x ≠ 0) :
    bal x = 1 + bal (2 ^ Nat.size x - 1 - x) := by
  have hpos : 0 < Nat.size x := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
  have hb1 : 2 ^ (Nat.size x - 1) ≤ x := Nat.lt_size.mp (by omega)
  have hb2 : x < 2 ^ (Nat.size x - 1 + 1) := by
    rw [show Nat.size x - 1 + 1 = Nat.size x by omega]
    exact Nat.lt_size_self x
  have h := bal_reflect (Nat.size x - 1) x hb1 hb2
  rwa [show Nat.size x - 1 + 1 = Nat.size x by omega] at h



/-- One reflection step: an upper-bound interval whose ends have equal bit length reflects
inside its block to another upper-bound interval of the same length, with a shorter top end. -/
lemma UB_reflect_step {a n : ℕ} (hn : 0 < n) (hsame : Nat.size a = Nat.size (a + n))
    (hb : bal (a + n) = bal a) (hu : ∀ k ≤ n, bal (a + k) ≤ bal a) :
    let b := Nat.size a - 1
    let a' := 2 ^ (b + 1) - 1 - (a + n)
    bal (a' + n) = bal a' ∧ (∀ k ≤ n, bal (a' + k) ≤ bal a') ∧
      Nat.size (a' + n) < Nat.size (a + n) := by
  intro b a'
  have hcpos : 0 < a + n := by omega
  have hapos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h
    · exfalso
      rw [h0, Nat.zero_add, bal_zero] at hb
      have := bal_pos n hn
      linarith
    · exact h
  have hsapos : 1 ≤ Nat.size a := Nat.size_pos.mpr hapos
  have hsa : Nat.size a = b + 1 := by omega
  have hsc : Nat.size (a + n) = b + 1 := by omega
  have ha1 : 2 ^ b ≤ a := Nat.lt_size.mp (by omega)
  have ha2 : a < 2 ^ (b + 1) := Nat.size_le.mp (by omega)
  have hc1 : 2 ^ b ≤ a + n := Nat.lt_size.mp (by omega)
  have hc2 : a + n < 2 ^ (b + 1) := Nat.size_le.mp (by omega)
  have han : a' + n = 2 ^ (b + 1) - 1 - a := by
    show 2 ^ (b+1) - 1 - (a+n) + n = 2 ^ (b+1) - 1 - a
    omega
  have hbala' : bal a' = bal (a + n) - 1 := by
    show bal (2 ^ (b+1) - 1 - (a+n)) = bal (a+n) - 1
    have := bal_reflect b (a+n) hc1 hc2
    linarith
  have hbalan : bal (a' + n) = bal a - 1 := by
    rw [han]
    have := bal_reflect b a ha1 ha2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hbalan, hbala', hb]
  · intro k hk
    have hx1 : a ≤ a + n - k := by omega
    have hx2 : a + n - k < 2 ^ (b + 1) := by omega
    have hx1' : 2 ^ b ≤ a + n - k := le_trans ha1 hx1
    have hk' : a' + k = 2 ^ (b + 1) - 1 - (a + n - k) := by
      show 2 ^ (b+1) - 1 - (a+n) + k = 2 ^ (b+1) - 1 - (a+n-k)
      omega
    have hrec := hu (a + n - k - a) (by omega)
    rw [show a + (a + n - k - a) = a + n - k by omega] at hrec
    have hy : bal (2 ^ (b+1) - 1 - (a+n-k)) = bal (a+n-k) - 1 := by
      have := bal_reflect b (a + n - k) hx1' hx2
      linarith
    rw [hk', hy, hbala']
    linarith
  · have hlt : a' + n < 2 ^ b := by
      rw [han]
      have := Nat.one_le_two_pow (n := b)
      omega
    have := Nat.size_le.mpr hlt
    omega

/-- Iterating the reflection step until the two ends have different bit lengths. -/
lemma exists_terminal {n : ℕ} (hn : 0 < n) :
    ∀ s, ∀ a, Nat.size (a + n) = s → bal (a + n) = bal a →
      (∀ k ≤ n, bal (a + k) ≤ bal a) →
      ∃ a', bal (a' + n) = bal a' ∧ (∀ k ≤ n, bal (a' + k) ≤ bal a') ∧
        Nat.size a' < Nat.size (a' + n) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a hsz hb hu
    rcases lt_or_ge (Nat.size a) (Nat.size (a + n)) with hlt | hge
    · exact ⟨a, hb, hu, hlt⟩
    · have hsame : Nat.size a = Nat.size (a + n) := by
        have h := Nat.size_le_size (show a ≤ a + n by omega)
        omega
      obtain ⟨hb', hu', hsize'⟩ := UB_reflect_step hn hsame hb hu
      refine ih (Nat.size (2 ^ (Nat.size a - 1 + 1) - 1 - (a + n) + n)) ?_ _ rfl hb' hu'
      omega

/-- At the terminal stage the right end is not a Mersenne number. -/
lemma terminal_ne_mersenne {a n k : ℕ} (hn : 0 < n) (hk : Nat.size (a + n) = k)
    (ha : Nat.size a < k) (hb : bal (a + n) = bal a)
    (hu : ∀ j ≤ n, bal (a + j) ≤ bal a) : a + n < 2 ^ k - 1 := by
  have hlt : a < 2 ^ (k - 1) := Nat.size_le.mp (by omega)
  by_contra hcon
  push_neg at hcon
  have hc : a + n = 2 ^ k - 1 := by
    have h := Nat.size_le.mp (show Nat.size (a + n) ≤ k by omega)
    omega
  have hbal1 : bal a = 1 := by
    rw [← hb, hc]
    rw [show 2 ^ k - 1 = 2 ^ ((k-1) + 1) - 1 by rw [show k - 1 + 1 = k by omega]]
    exact bal_mersenne (k-1)
  have hapos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h
    · rw [h0, bal_zero] at hbal1; omega
    · exact h
  have hk2 : 2 ≤ k := by
    have h2 : 2 ≤ a + n := by omega
    have h3 := Nat.size_le_size h2
    have h4 : Nat.size 2 = 2 := rfl
    omega
  rcases Nat.eq_or_lt_of_le hk2 with hk2' | hk3
  · have ha1 : a = 1 := by
      have h2 : a < 2 ^ (k - 1) := hlt
      rw [show k - 1 = 1 by omega] at h2
      norm_num at h2
      omega
    have h2a : a + 1 = 2 := by omega
    have hle := hu 1 (by omega)
    rw [h2a] at hle
    have hbal2 : bal 2 = 2 := by decide
    rw [hbal2, hbal1] at hle
    norm_num at hle
  · have ht3 : 2 ^ (k-1) + 1 ≤ a + n := by
      rw [hc]
      have h1 : 2 ^ (k-1) = 2 * 2 ^ (k-2) := by
        rw [show k - 1 = (k-2) + 1 by omega]
        exact two_pow_succ_eq (k-2)
      have h2 : 1 ≤ 2 ^ (k-2) := Nat.one_le_two_pow
      have h3 : 2 ^ k = 2 * 2 ^ (k-1) := by
        rw [show k = (k-1) + 1 by omega]
        exact two_pow_succ_eq (k-1)
      omega
    have hle := hu (2 ^ (k-1) + 1 - a) (by omega)
    rw [show a + (2 ^ (k-1) + 1 - a) = 2 ^ (k-1) + 1 by omega] at hle
    have hge1 : 1 ≤ k - 2 := by omega
    have hval : bal (2 ^ (k-1) + 1) = 3 := by
      have h2 : (2:ℕ) ^ (k-1) = 2 * 2 ^ (k-2) := by
        rw [show k - 1 = (k-2) + 1 by omega]
        exact two_pow_succ_eq (k-2)
      have he : (2:ℕ) ^ (k-2) % 2 = 0 := two_pow_even hge1
      have hb2 := bal_two_pow (m := k-2) hge1
      rw [h2, bal_odd, he, if_pos rfl, hb2]
      norm_num
    rw [hval] at hle
    omega

/-- A suffix-dominating `x` below `2^(k-1)` must lie in the upper half `[2^(k-2), 2^(k-1))`. -/
lemma half_le_of_suffix {k x : ℕ} (hk : 2 ≤ k)
    (h : ∀ z, x ≤ z → z < 2 ^ (k - 1) → runCount z ≤ runCount x) : 2 ^ (k - 2) ≤ x := by
  by_contra hcon
  push_neg at hcon
  have hx2 : x < 2 ^ (k - 2) := hcon
  have hsize : Nat.size x ≤ k - 2 := Nat.size_le.mpr hx2
  have hRx : runCount x ≤ k - 2 := le_trans (runCount_le_size x) hsize
  have hA : 2 ^ (k - 2) ≤ A (k - 1) := by
    have := pow_half_le_A (p := k - 1) (by omega)
    rwa [show k - 1 - 1 = k - 2 by omega] at this
  have hA2 : A (k - 1) < 2 ^ (k - 1) := A_lt_two_pow (k - 1)
  have h1 : x ≤ A (k - 1) := by omega
  have h2 := h (A (k-1)) h1 hA2
  rw [runCount_A] at h2
  omega



/-- **Necessity, steps 1–4 of M1** (terminal form): an upper-bound interval with distinct end
bit lengths yields a pair of records one run apart whose sum is `n - 1`. -/
lemma pair_of_dyck_aux {a n : ℕ} (hn : 0 < n) (ha1 : 1 ≤ a) (hb : bal (a + n) = bal a)
    (hu : ∀ j ≤ n, bal (a + j) ≤ bal a) (hsize : Nat.size a < Nat.size (a + n)) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧ u + v + 1 = n := by
  set k := Nat.size (a + n) with hk
  have hk' : Nat.size (a + n) = k := hk
  have hk2 : 2 ≤ k := by
    have h2 : 2 ≤ a + n := by omega
    have h3 := Nat.size_le_size h2
    have h4 : Nat.size 2 = 2 := rfl
    omega
  have ha_lt : a < 2 ^ (k - 1) := Nat.size_le.mp (by omega)
  have hac : 2 ^ (k - 1) ≤ a + n := Nat.lt_size.mp (by omega)
  have hc_ne : a + n < 2 ^ k - 1 := terminal_ne_mersenne hn hk' hsize hb hu
  set y := 2 ^ k - 1 - (a + n) with hy_def
  have h2k : 2 ^ k = 2 * 2 ^ (k-1) := by
    rw [show k = (k-1) + 1 by omega]
    exact two_pow_succ_eq (k-1)
  have hy1 : 1 ≤ y := by omega
  have hy_lt : y < 2 ^ (k - 1) := by omega
  -- suffix dominance for `a`
  have hL_a : ∀ z, a ≤ z → z < 2 ^ (k - 1) → runCount z ≤ runCount a := by
    intro z hz1 hz2
    have h := hu (z - a) (by omega)
    rw [show a + (z - a) = z by omega] at h
    have h1 := runCount_cast_bal z
    have h2 := runCount_cast_bal a
    omega
  -- `runCount y + 1 = runCount a`
  have hlt_c : a + n < 2 ^ (k - 1 + 1) := by
    rw [show k - 1 + 1 = k by omega]
    exact Nat.lt_size_self _
  have hya : runCount y + 1 = runCount a := by
    have h1 := runCount_reflect (k - 1) (a + n) hac hlt_c
    rw [show k - 1 + 1 = k by omega] at h1
    rw [show 2 ^ k - 1 - (a + n) = y by omega] at h1
    have h2 := runCount_cast_bal (a + n)
    have h3 := runCount_cast_bal a
    omega
  -- suffix dominance for `y`
  have hL_y : ∀ z, y ≤ z → z < 2 ^ (k - 1) → runCount z ≤ runCount y := by
    intro z hz1 hz2
    set t := 2 ^ k - 1 - z with ht_def
    have ht3 : t ≤ a + n := by omega
    have ht1 : 2 ^ (k - 1) ≤ t := by omega
    have ht2 : t < 2 ^ (k - 1 + 1) := by
      rw [show k - 1 + 1 = k by omega]
      omega
    have h1 : runCount t = 1 + runCount z := by
      have h := runCount_reflect (k - 1) t ht1 ht2
      rw [show k - 1 + 1 = k by omega] at h
      rw [show 2 ^ k - 1 - t = z by omega] at h
      exact h
    have h2 : runCount t ≤ runCount a := by
      have h := hu (t - a) (by omega)
      rw [show a + (t - a) = t by omega] at h
      have h3 := runCount_cast_bal t
      have h4 := runCount_cast_bal a
      omega
    omega
  have ha_half : 2 ^ (k - 2) ≤ a := half_le_of_suffix hk2 hL_a
  have hy_half : 2 ^ (k - 2) ≤ y := half_le_of_suffix hk2 hL_y
  set u := 2 ^ (k - 1) - 1 - a with hu_def
  set v := 2 ^ (k - 1) - 1 - y with hv_def
  have hua : a + u = 2 ^ (k - 1) - 1 := by omega
  have hvy : y + v = 2 ^ (k - 1) - 1 := by omega
  have hsum : u + v + 1 = n := by omega
  have hauto : a + u + 1 = 2 ^ (k - 1) := by omega
  have hyvto : y + v + 1 = 2 ^ (k - 1) := by omega
  have hlt_a : a < 2 ^ (k - 2 + 1) := by
    rw [show k - 2 + 1 = k - 1 by omega]; exact ha_lt
  have hlt_y : y < 2 ^ (k - 2 + 1) := by
    rw [show k - 2 + 1 = k - 1 by omega]; exact hy_lt
  have hkp : k - 2 + 1 = k - 1 := by omega
  have hRa : runCount a = 1 + runCount u := by
    have h := runCount_reflect (k - 2) a (by omega) hlt_a
    rw [hkp] at h
    rw [show 2 ^ (k - 1) - 1 - a = u by omega] at h
    exact h
  have hRy : runCount y = 1 + runCount v := by
    have h := runCount_reflect (k - 2) y (by omega) hlt_y
    rw [hkp] at h
    rw [show 2 ^ (k - 1) - 1 - y = v by omega] at h
    exact h
  have hRec_u : Rec u := by
    intro w hw
    set z := 2 ^ (k - 1) - 1 - w with hz_def
    have hz1 : a ≤ z := by omega
    have hz2 : z < 2 ^ (k - 1) := by omega
    have h1 := hL_a z hz1 hz2
    have hzw : z + w = 2 ^ (k - 1) - 1 := by omega
    have h2 : runCount z = 1 + runCount w := by
      have hltz : z < 2 ^ (k - 2 + 1) := by rw [hkp]; exact hz2
      have h := runCount_reflect (k - 2) z (by omega) hltz
      rw [hkp] at h
      rw [show 2 ^ (k - 1) - 1 - z = w by omega] at h
      exact h
    omega
  have hRec_v : Rec v := by
    intro w hw
    set z := 2 ^ (k - 1) - 1 - w with hz_def
    have hz1 : y ≤ z := by omega
    have hz2 : z < 2 ^ (k - 1) := by omega
    have h1 := hL_y z hz1 hz2
    have hzw : z + w = 2 ^ (k - 1) - 1 := by omega
    have h2 : runCount z = 1 + runCount w := by
      have hltz : z < 2 ^ (k - 2 + 1) := by rw [hkp]; exact hz2
      have h := runCount_reflect (k - 2) z (by omega) hltz
      rw [hkp] at h
      rw [show 2 ^ (k - 1) - 1 - z = w by omega] at h
      exact h
    omega
  exact ⟨u, v, hRec_u, hRec_v, by omega, hsum⟩

def S (α β j : ℕ) : ℕ := 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3)

/-- `n` is a shape value `2^β ((2^α-1) 4^j + (4^j-1)/3)`. -/
def Shape (n : ℕ) : Prop := ∃ α β j, 1 ≤ α ∧ 1 ≤ β ∧ n = S α β j

lemma three_mul_A (n : ℕ) : 3 * A n = 2 ^ (n + 1) - (if n % 2 = 0 then 2 else 1) := by
  unfold A
  have h := Nat.div_add_mod (2 ^ (n + 1)) 3
  have hr := pow_mod_three n
  split_ifs at hr ⊢ <;> omega

lemma four_pow_eq_two (j : ℕ) : (4:ℕ) ^ j = 2 ^ (2 * j) := by
  rw [show (4:ℕ) = 2 ^ 2 by norm_num, pow_mul]

lemma three_mul_four_pow_sub_one (j : ℕ) : 3 * ((4 ^ j - 1) / 3) = 4 ^ j - 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  · rw [four_pow_eq_two]
    exact three_dvd_sub_one (by omega) (by omega)

lemma two_le_two_pow {α : ℕ} (hα : 1 ≤ α) : 2 ≤ 2 ^ α := by
  have h1 : (2:ℕ) ^ 1 ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hα
  simpa using h1

lemma three_mul_shape_target {α j : ℕ} (hα : 1 ≤ α) :
    3 * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) = (3 * 2 ^ α - 2) * 4 ^ j - 1 := by
  have hk := three_mul_four_pow_sub_one j
  have h2α : 2 ≤ 2 ^ α := two_le_two_pow hα
  have hA : 1 ≤ (2 ^ α - 1) * 4 ^ j := by
    have h1 : 1 ≤ 2 ^ α - 1 := by omega
    have h2 : 0 < 4 ^ j := Nat.pow_pos (by norm_num)
    exact Nat.one_le_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_mul_of_pos_left _ h1))
  have e1 : 3 * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3)
      = 3 * ((2 ^ α - 1) * 4 ^ j) + (4 ^ j - 1) := by
    rw [Nat.mul_add, hk]
  have hc : 3 * 2 ^ α - 2 = 3 * (2 ^ α - 1) + 1 := by omega
  have e3 : (3 * (2 ^ α - 1) + 1) * 4 ^ j = 3 * ((2 ^ α - 1) * 4 ^ j) + 4 ^ j := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [e1, hc, e3]
  have hD1 : 1 ≤ 4 ^ j := by rw [four_pow_eq_two]; exact Nat.one_le_two_pow (n := 2*j)
  omega

/-- `3 S(α,β,j)` in expanded powers. -/
lemma three_mul_S {α β j : ℕ} (hα : 1 ≤ α) :
    3 * S α β j = 2 ^ β * ((3 * 2 ^ α - 2) * 4 ^ j - 1) := by
  have hkey := three_mul_shape_target (α := α) (j := j) hα
  have e : 3 * S α β j = 2 ^ β * (3 * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3)) := by
    unfold S; ring
  rw [e, hkey]

/-- `3 S(1,β,j) = 2^(β+2j+2) - 2^β`. -/
lemma three_mul_S_one {β j : ℕ} :
    3 * S 1 β j = 2 ^ (β + 2 * j + 2) - 2 ^ β := by
  have h := three_mul_S (α := 1) (β := β) (j := j) le_rfl
  have h4 : (4:ℕ) ^ j = 2 ^ (2 * j) := four_pow_eq_two j
  rw [h, h4]
  have e1 : (3 * 2 ^ 1 - 2) = 4 := by norm_num
  rw [e1]
  have hX : 2 ^ β * (4 * 2 ^ (2*j) - 1) = 2 ^ β * (4 * 2 ^ (2*j)) - 2 ^ β := by
    rw [Nat.mul_sub, Nat.mul_one]
  rw [hX]
  have hY : 2 ^ β * (4 * 2 ^ (2*j)) = 4 * (2 ^ β * 2 ^ (2*j)) := by ring
  rw [hY]
  have hZ : 2 ^ β * 2 ^ (2*j) = 2 ^ (β + 2*j) := by rw [← pow_add]
  rw [hZ]
  have h4' : (4:ℕ) = 2 ^ 2 := by norm_num
  rw [h4']
  rw [show (2:ℕ) ^ 2 * 2 ^ (β + 2*j) = 2 ^ (2 + (β + 2*j)) by rw [← pow_add]]
  rw [show 2 + (β + 2*j) = β + 2*j + 2 by ring]



lemma three_mul_E_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a % 2 ≠ b % 2) :
    3 * (E a + E b) = 2 ^ a + 2 ^ b := by
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
  have hpos2 : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h0' | h1'
  · omega
  · have hA := three_mul_E_even h0
    have hB := three_mul_E_odd h1'
    omega
  · have hA := three_mul_E_odd h1
    have hB := three_mul_E_even h0'
    omega
  · omega


lemma three_mul_AD0 {p m : ℕ} (hm : 1 ≤ m) (hpar : m % 2 = p % 2) (hmle : m ≤ p - 2) :
    3 * (2 * A p + 1 - E m) = 2 ^ (p + 2) - 2 ^ m := by
  have hp : 1 ≤ p := by omega
  have hE : E m ≤ A p := le_of_lt (E_lt_A hm hmle)
  have hA := three_mul_A p
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have h2p : 2 ^ (p + 2) = 4 * 2 ^ p := two_pow_add_two p
  have h2p1 : 2 ^ (p + 1) = 2 * 2 ^ p := two_pow_succ_eq p
  have hmle' : 2 ^ m + 2 ≤ 2 ^ p := by
    have h1 : 2 ^ m ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by norm_num) hmle
    have h2 : 2 ^ (p - 2) + 2 ≤ 2 ^ p := by
      have h3 : 2 ^ p = 4 * 2 ^ (p - 2) := by
        rw [show p = (p - 2) + 2 by omega]
        exact two_pow_add_two (p - 2)
      rw [h3]
      have h4 : 1 ≤ 2 ^ (p - 2) := Nat.one_le_two_pow
      omega
    omega
  rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
  · have hm2 : m % 2 = 0 := by omega
    have hEm := three_mul_E_even hm2
    rw [if_pos hp2] at hA
    omega
  · have hm2 : m % 2 = 1 := by omega
    have hEm := three_mul_E_odd hm2
    rw [if_neg (by omega)] at hA
    omega

/-- With `X = 2^(p-2)`: `3 A p = 8X - 2` when `p` is even. -/
lemma even_case_arith {X Y : ℕ} (h : Y ≤ X) (hY : 1 ≤ Y) :
    (8*X - 2) - (Y - 1) + (2*X - 2) + 3 = 10*X - Y := by omega

lemma odd_case_arith {X Y : ℕ} (h : Y ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (8*X - 1) - (Y + 1) + (2*X - 1) + 3 = 10*X - Y := by omega

lemma three_mul_AD2 {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hpar : m % 2 = p % 2)
    (hmle : m ≤ p - 2) :
    3 * (A p - E m + A (p - 2) + 1) = 10 * 2 ^ (p - 2) - 2 ^ m := by
  have hE : E m ≤ A p := le_of_lt (E_lt_A hm hmle)
  set X := 2 ^ (p - 2) with hX
  have h16 : 2 ^ (p + 1) = 8 * X := by
    rw [hX, show p + 1 = (p - 2) + 3 by omega, pow_add]; ring
  have h4 : 2 ^ (p - 1) = 2 * X := by
    rw [hX, show p - 1 = (p - 2) + 1 by omega]
    exact two_pow_succ_eq (p - 2)
  have hA := three_mul_A p
  have hA2 := three_mul_A (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega] at hA2
  rw [h16] at hA
  rw [h4] at hA2
  have hL : 3 * (A p - E m + A (p - 2) + 1) = (3 * A p - 3 * E m) + 3 * A (p - 2) + 3 := by
    have h1 : 3 * (A p - E m + A (p - 2) + 1) = 3 * (A p - E m) + 3 * A (p - 2) + 3 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [h1, Nat.mul_sub]
  rw [hL]
  have hlt : 2 ^ m ≤ X := Nat.pow_le_pow_right (by norm_num) hmle
  rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
  · have hq : (p - 2) % 2 = 0 := by omega
    have hm2 : m % 2 = 0 := by omega
    have hEm := three_mul_E_even hm2
    have key := even_case_arith (X := X) (Y := 2 ^ m) hlt (Nat.one_le_two_pow)
    rw [if_pos hp2] at hA
    rw [if_pos hq] at hA2
    rw [hA, hA2, hEm]
    exact key
  · have hq : (p - 2) % 2 = 1 := by omega
    have hm2 : m % 2 = 1 := by omega
    have hEm := three_mul_E_odd hm2
    have key := odd_case_arith (X := X) (Y := 2 ^ m) hlt (Nat.one_le_two_pow) (Nat.one_le_two_pow)
    rw [if_neg (by omega)] at hA
    rw [if_neg (by omega)] at hA2
    rw [hA, hA2, hEm]
    exact key

/-- `2^lo * ((3*2^α - 2) * 4^j)` minus `2^lo`, expanded. -/
lemma DD_key {α lo j : ℕ} (hα : 1 ≤ α) :
    2 ^ lo * ((3 * 2 ^ α - 2) * 4 ^ j) = 3 * 2 ^ (α + lo + 2 * j) - 2 ^ (lo + 2 * j + 1) := by
  have h4 : (4:ℕ) ^ j = 2 ^ (2 * j) := four_pow_eq_two j
  have h3 : 2 ≤ 3 * 2 ^ α := by
    have h1 : 1 ≤ 2 ^ α := Nat.one_le_two_pow (n := α)
    nlinarith
  have hX : (3 * 2 ^ α - 2) * 4 ^ j = 3 * 2 ^ (α + 2 * j) - 2 ^ (2 * j + 1) := by
    rw [h4]
    have hc : 3 * 2 ^ α - 2 = 3 * 2 ^ α - 2 := rfl
    rw [Nat.sub_mul]
    have h1 : 3 * 2 ^ α * 2 ^ (2*j) = 3 * 2 ^ (α + 2*j) := by
      rw [mul_assoc, ← pow_add]
    have h2 : 2 * 2 ^ (2*j) = 2 ^ (2*j + 1) := by
      rw [pow_succ]
      ring
    rw [h1, h2]
  rw [hX]
  -- multiply by `2^lo`
  have hY : 2 ^ lo * (3 * 2 ^ (α + 2 * j)) = 3 * 2 ^ (α + 2*j + lo) := by
    rw [mul_comm 3 (2 ^ (α + 2 * j)), ← mul_assoc, mul_comm (2 ^ lo) (2 ^ (α + 2*j)), ← pow_add]
    ring
  have hZ : 2 ^ lo * 2 ^ (2 * j + 1) = 2 ^ (lo + (2*j + 1)) := by
    rw [← pow_add]
  rw [Nat.mul_sub, hY, hZ]
  have e1 : α + 2*j + lo = α + lo + 2*j := by ring
  have e2 : lo + (2*j + 1) = lo + 2*j + 1 := by ring
  rw [e1, e2]

/-- **DD closed form**: `2^(p+1) - E_a - E_b = S(p+2-hi, lo, (hi-lo-1)/2)`. -/
lemma DD_shape {p a b : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hap : a % 2 = p % 2) (hbq : b % 2 = (p + 1) % 2)
    (hae : a ≤ p - 2) (hbe : b ≤ p - 1) (hne : a ≠ b) :
    Shape (2 ^ (p + 1) - E a - E b) := by
  set lo := min a b with hlo
  set hi := max a b with hhi
  have hne' : a % 2 ≠ b % 2 := by omega
  have hlohi : lo < hi := lt_of_le_of_ne (min_le_max) (by
    intro h; apply hne; omega)
  have hpar : (hi - lo) % 2 = 1 := by omega
  have hEsum := three_mul_E_add ha hb hne'
  have hEsum' : 3 * (E a + E b) = 2 ^ hi + 2 ^ lo := by
    rw [hEsum]
    rcases le_total a b with h | h
    · rw [show lo = a from min_eq_left h, show hi = b from max_eq_right h]
      ring
    · rw [show lo = b from min_eq_right h, show hi = a from max_eq_left h]
  set α := p + 2 - hi with hα_def
  set j := (hi - lo - 1) / 2 with hj_def
  have hα1 : 1 ≤ α := by omega
  have hβ1 : 1 ≤ lo := by omega
  have hjeq : hi = lo + 2 * j + 1 := by
    have h : (hi - lo) % 2 = 1 := hpar
    omega
  have hαeq : α + lo + 2 * j = p + 1 := by omega
  refine ⟨α, lo, j, hα1, hβ1, ?_⟩
  have hS := three_mul_S (α := α) (β := lo) (j := j) hα1
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) ?_
  rw [hS]
  -- `E_a + E_b ≤ 2^(p+1)`
  have hleE : E a + E b ≤ 2 ^ (p + 1) := by
    have h1 : E a < A p := E_lt_A ha hae
    have h2 : E b < A (p + 1) := E_lt_A (by omega) (by omega)
    have hA3 := three_mul_A p
    have hB3 := three_mul_A (p + 1)
    have h2p : 2 ^ (p + 2) = 2 * 2 ^ (p + 1) := by
      rw [show p + 2 = p + 1 + 1 by omega, pow_succ]; ring
    have hp1' : p + 1 + 1 = p + 2 := by omega
    rw [hp1'] at hB3
    have h3 : 3 * (A p + A (p + 1) + 1) = 3 * 2 ^ (p + 1) := by
      have h : (p + 1) % 2 = 1 - p % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
      · rw [if_pos hp2] at hA3
        rw [show (p+1) % 2 = 1 by omega] at hB3
        rw [if_neg (by omega)] at hB3
        omega
      · rw [if_neg (by omega)] at hA3
        rw [show (p+1) % 2 = 0 by omega] at hB3
        rw [if_pos (by omega)] at hB3
        omega
    have h4 : 3 * A p ≤ 3 * (A p + A (p+1) + 1) := by omega
    have h5 : 3 * A (p+1) ≤ 3 * (A p + A (p+1) + 1) := by omega
    -- `3*(E_a+E_b) < 3*2^(p+1)`
    have h6 : 3 * E a < 3 * A p := by omega
    have h7 : 3 * E b < 3 * A (p+1) := by omega
    omega
  -- three times the left side
  have hL : 3 * (2 ^ (p + 1) - E a - E b) = 3 * 2 ^ (p + 1) - (E a + E b) * 3 := by
    omega
  rw [hL]
  have hEE : (E a + E b) * 3 = 2 ^ hi + 2 ^ lo := by rw [mul_comm]; exact hEsum'
  rw [hEE]
  have hmul : 2 ^ lo * ((3 * 2 ^ α - 2) * 4 ^ j - 1)
      = 2 ^ lo * ((3 * 2 ^ α - 2) * 4 ^ j) - 2 ^ lo := by
    rw [Nat.mul_sub, Nat.mul_one]
  rw [hmul, DD_key hα1]
  have hA' : 2 ^ (α + lo + 2 * j) = 2 ^ (p + 1) := by rw [hαeq]
  rw [hA']
  have hsub : 2 ^ (lo + 2 * j + 1) = 2 ^ hi := by rw [hjeq]
  rw [hsub]
  omega


/-- `3 * S(2,β,j) = 10 * 2^(β+2j) - 2^β`. -/
lemma three_mul_S_two {β j : ℕ} : 3 * S 2 β j = 10 * 2 ^ (β + 2 * j) - 2 ^ β := by
  have h := three_mul_S (α := 2) (β := β) (j := j) (by norm_num)
  have h4 : (4:ℕ) ^ j = 2 ^ (2 * j) := four_pow_eq_two j
  rw [h, h4]
  have e1 : (3 * 2 ^ 2 - 2) = 10 := by norm_num
  rw [e1]
  have hmul : 2 ^ β * (10 * 2 ^ (2*j) - 1) = 2 ^ β * (10 * 2 ^ (2*j)) - 2 ^ β := by
    rw [Nat.mul_sub, Nat.mul_one]
  rw [hmul]
  have hZ : 2 ^ β * 2 ^ (2*j) = 2 ^ (β + 2*j) := by rw [← pow_add]
  rw [show 2 ^ β * (10 * 2 ^ (2*j)) = 10 * (2 ^ β * 2 ^ (2*j)) by ring, hZ]

/-- **Necessity, steps 1–4 of M1.** A Dyck factor of length `n > 0` reflects down to a pair of
records whose run counts differ by one and whose sum is `n - 1`. -/
lemma pair_of_dyck {i n : ℕ} (hn : 0 < n) (h : IsDyck ((fac i n).map not)) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧ u + v + 1 = n := by
  rw [isDyck_fac_iff_not] at h
  obtain ⟨hb, hu⟩ := h
  have hapos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h
    · exfalso
      rw [h0, Nat.zero_add, bal_zero] at hb
      have := bal_pos n hn
      linarith
    · exact h
  obtain ⟨a, hb', hu', hsize⟩ := exists_terminal hn (Nat.size (i + n)) i rfl hb hu
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h
    · exfalso
      rw [h0, Nat.zero_add, bal_zero] at hb'
      have := bal_pos n hn
      linarith
    · exact h
  exact pair_of_dyck_aux hn ha1 hb' hu' hsize

/-- `A p + A (p+1) + 1 = 2^(p+1)`. -/
lemma A_pair' (p : ℕ) : A p + A (p + 1) + 1 = 2 ^ (p + 1) := by
  have hs := A_succ p
  have h3 := three_mul_A p
  have hp : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
  split_ifs at hs h3 <;> omega

/-- AA case: `A p + A (p-1) + 1 = 2^p`. -/
lemma shape_AA {p : ℕ} (hp : 1 ≤ p) : Shape (A p + A (p - 1) + 1) := by
  refine ⟨1, p, 0, le_rfl, hp, ?_⟩
  have h := A_pair' (p - 1)
  rw [show p - 1 + 1 = p by omega] at h
  simp only [S]
  rw [show (4:ℕ) ^ 0 = 1 by norm_num, Nat.sub_self, Nat.zero_div, Nat.add_zero, Nat.mul_one]
  omega

/-- AD₀ case: `2 A p + 1 - E m = S(1, m, (p-m)/2)`. -/
lemma shape_AD0 {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hpar : m % 2 = p % 2)
    (hmle : m ≤ p - 2) : Shape (2 * A p + 1 - E m) := by
  set j := (p - m) / 2 with hj
  have hp_eq : p = m + 2 * j := by omega
  refine ⟨1, m, j, le_rfl, hm, ?_⟩
  have h3 := three_mul_AD0 hm hpar hmle
  have hS := three_mul_S_one (β := m) (j := j)
  have e2 : m + 2*j + 2 = p + 2 := by omega
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) ?_
  rw [hS, e2, ← h3]

/-- AD₂ case: `A p - E m + A (p-2) + 1 = S(2, m, (p-2-m)/2)`. -/
lemma shape_AD2 {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hpar : m % 2 = p % 2)
    (hmle : m ≤ p - 2) : Shape (A p - E m + A (p - 2) + 1) := by
  set j := (p - 2 - m) / 2 with hj
  have hp_eq : p - 2 = m + 2 * j := by
    have h2 : (p - 2 - m) % 2 = 0 := by omega
    omega
  refine ⟨2, m, j, by norm_num, hm, ?_⟩
  have h3 := three_mul_AD2 hp hm hpar hmle
  have hS := three_mul_S_two (β := m) (j := j)
  have e2 : m + 2*j = p - 2 := by omega
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) ?_
  rw [hS, e2, ← h3]


/-- **Four-case algebra of M1 §5**, `Good` form. -/
lemma shape_of_good {u v : ℕ} (hu : Good u) (hv : Good v)
    (hr : runCount u = runCount v + 1) : Shape (u + v + 1) := by
  -- split `v` into `A q` (including `v = 0 = A 0`) or `A q - E b`
  have hv' : (∃ q, v = A q ∧ runCount v = q) ∨
      (∃ q b, 1 ≤ b ∧ b ≤ q - 2 ∧ b % 2 = q % 2 ∧ v = A q - E b ∧ runCount v = q - 1) := by
    rcases hv with h0 | ⟨q, hq, hvq⟩ | ⟨q, b, hq, hb, hble, hbq, hvq⟩
    · exact Or.inl ⟨0, by rw [h0, A_zero], by rw [h0, runCount.eq_1]⟩
    · exact Or.inl ⟨q, hvq, by rw [hvq, runCount_A]⟩
    · exact Or.inr ⟨q, b, hb, hble, hbq, hvq, by rw [hvq, runCount_A_sub_E b q hq hb hble hbq]⟩
  rcases hu with h0 | ⟨p, hp, hup⟩ | ⟨p, m, hp, hm, hmle, hpar, hup⟩
  · rw [h0, runCount.eq_1] at hr
    omega
  · rcases hv' with ⟨q, hvq, hrv⟩ | ⟨q, b, hb, hble, hbq, hvq, hrv⟩
    · -- `A p` vs `A q`, `q = p - 1`
      have hq1 : q = p - 1 := by
        have hr' := hr
        rw [hup] at hr'
        rw [runCount_A] at hr'
        omega
      rw [hup, hvq, hq1]
      exact shape_AA hp
    · -- `A p` vs `A q - E b`, `q = p`
      have hq1 : q = p := by
        have hr' := hr
        rw [hup] at hr'
        rw [runCount_A] at hr'
        omega
      have hble' : b ≤ p - 2 := by omega
      rw [hup, hvq, hq1]
      have hEq : A p + (A p - E b) + 1 = 2 * A p + 1 - E b := by
        have hEb : E b ≤ A p := le_of_lt (E_lt_A hb hble')
        omega
      rw [hEq]
      exact shape_AD0 hp hb (by omega) hble'
  · have hp2 : 2 ≤ p := by omega
    rcases hv' with ⟨q, hvq, hrv⟩ | ⟨q, b, hb, hble, hbq, hvq, hrv⟩
    · have hq1 : q = p - 2 := by
        have hr' := hr
        rw [hup] at hr'
        rw [runCount_A_sub_E m p hp hm hmle hpar] at hr'
        omega
      rw [hup, hvq, hq1]
      exact shape_AD2 hp2 hm hpar hmle
    · have hq1 : q = p - 1 := by
        have hr' := hr
        rw [hup] at hr'
        rw [runCount_A_sub_E m p hp hm hmle hpar] at hr'
        omega
      have hble' : b ≤ p - 2 := by omega
      rw [hup, hvq, hq1]
      have hne : b ≠ m := by omega
      have hEq : A p - E m + (A (p - 1) - E b) + 1 = 2 ^ p - E b - E m := by
        have h1 : E m ≤ A p := le_of_lt (E_lt_A hm hmle)
        have h2 : E b ≤ A (p - 1) := le_of_lt (E_lt_A hb (by omega))
        have h3 : A p + A (p - 1) + 1 = 2 ^ p := by
          have hap := A_pair' (p - 1)
          rw [show p - 1 + 1 = p by omega] at hap
          omega
        omega
      rw [hEq]
      have hP : 2 ^ p = 2 ^ (p - 1 + 1) := by rw [show p - 1 + 1 = p by omega]
      rw [hP]
      exact DD_shape (p := p - 1) (a := b) (b := m) (by omega) hb hm (by omega) (by omega)
        (by omega) hmle hne

/-- **Four-case algebra of M1 §5**: records one run apart sum to a shape value. -/
lemma shape_of_pair {u v : ℕ} (hu : Rec u) (hv : Rec v) (hr : runCount u = runCount v + 1) :
    ∃ α β j, 1 ≤ α ∧ 1 ≤ β ∧ u + v + 1 = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) :=
  shape_of_good ((rec_iff_good u).mp hu) ((rec_iff_good v).mp hv) hr


lemma S_one_zero' (β : ℕ) :
    2 ^ β * ((2 ^ 1 - 1) * 4 ^ 0 + (4 ^ 0 - 1) / 3) = 2 ^ β := by
  norm_num

lemma AA_pair {β : ℕ} (hβ : 1 ≤ β) : A β + A (β - 1) + 1 = 2 ^ β := by
  have h := A_pair' (β - 1)
  rw [show β - 1 + 1 = β by omega] at h
  omega

/-- Sufficiency row 1: `α = 1`, `j = 0`. -/
lemma pair_row1 {β : ℕ} (hβ : 1 ≤ β) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧
      u + v + 1 = 2 ^ β * ((2 ^ 1 - 1) * 4 ^ 0 + (4 ^ 0 - 1) / 3) := by
  refine ⟨A β, A (β - 1), rec_of_good _ (Or.inr (Or.inl ⟨β, hβ, rfl⟩)), ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (β - 1) with h | h
    · rw [h, A_zero]; exact rec_zero
    · exact rec_of_good _ (Or.inr (Or.inl ⟨β - 1, h, rfl⟩))
  · rw [runCount_A, runCount_A]; omega
  · rw [AA_pair hβ, S_one_zero']

/-- Sufficiency row 2: `α = 1`, `j ≥ 1`. -/
lemma pair_row2 {β j : ℕ} (hβ : 1 ≤ β) (hj : 1 ≤ j) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧
      u + v + 1 = 2 ^ β * ((2 ^ 1 - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
  refine ⟨A (2 * j + β), A (2 * j + β) - E β,
    rec_of_good _ (Or.inr (Or.inl ⟨2 * j + β, by omega, rfl⟩)), ?_, ?_, ?_⟩
  · refine rec_of_good _ (Or.inr (Or.inr ⟨2 * j + β, β, by omega, hβ, by omega, ?_, rfl⟩))
    omega
  · rw [runCount_A, runCount_A_sub_E β (2 * j + β) (by omega) hβ (by omega) (by omega : β % 2 = (2*j+β) % 2)]
    omega
  · have hE : E β ≤ A (2 * j + β) := le_of_lt (E_lt_A hβ (by omega))
    have hEq : A (2*j+β) + (A (2*j+β) - E β) + 1 = 2 * A (2*j+β) + 1 - E β := by omega
    rw [hEq]
    have h3 := three_mul_AD0 (p := 2 * j + β) (m := β) hβ (by omega) (by omega)
    have hS := three_mul_S_one (β := β) (j := j)
    rw [show (2:ℕ) ^ 1 = 2 by norm_num]
    have e2 : β + 2 * j + 2 = 2 * j + β + 2 := by omega
    have hgoal : 3 * (2 ^ β * ((2 - 1) * 4 ^ j + (4 ^ j - 1) / 3)) = 2 ^ (2*j+β+2) - 2 ^ β := by
      rw [← e2, ← hS]
      simp [S]
    refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) ?_
    rw [hgoal, ← h3]



/-- Sufficiency row 3: `α = 2`. -/
lemma pair_row3 {β j : ℕ} (hβ : 1 ≤ β) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧
      u + v + 1 = 2 ^ β * ((2 ^ 2 - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
  refine ⟨A (2 * j + β + 2) - E β, A (2 * j + β), ?_, ?_, ?_, ?_⟩
  · refine rec_of_good _ (Or.inr (Or.inr ⟨2 * j + β + 2, β, by omega, hβ, by omega, ?_, rfl⟩))
    exact (by omega : β % 2 = (2 * j + β + 2) % 2)
  · exact rec_of_good _ (Or.inr (Or.inl ⟨2 * j + β, by omega, rfl⟩))
  · rw [runCount_A_sub_E β (2 * j + β + 2) (by omega) hβ (by omega)
      (by omega : β % 2 = (2*j+β+2) % 2), runCount_A]
    omega
  · have hEq : A (2*j+β+2) - E β + A (2*j+β) + 1
        = A (2*j+β+2) - E β + A (2*j+β) + 1 := rfl
    rw [hEq]
    have h3 := three_mul_AD2 (p := 2 * j + β + 2) (m := β) (by omega) hβ (by omega)
      (by omega : β ≤ 2 * j + β + 2 - 2)
    rw [show 2 * j + β + 2 - 2 = 2 * j + β by omega] at h3
    have hS := three_mul_S_two (β := β) (j := j)
    have hgoal : 3 * (2 ^ β * ((2 ^ 2 - 1) * 4 ^ j + (4 ^ j - 1) / 3))
        = 10 * 2 ^ (β + 2*j) - 2 ^ β := by
      rw [← hS]
      simp [S]
    refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) ?_
    rw [hgoal]
    have e : 2 ^ (β + 2*j) = 2 ^ (2*j+β) := by
      rw [show β + 2*j = 2*j+β by omega]
    rw [e, ← h3]

/-- The main DD identity: `2^(α+β+2j) - E(β+2j+1) - E β = S α β j`, for `α ≥ 3`. -/
lemma DD_explicit {α β j : ℕ} (hα : 3 ≤ α) (hβ : 1 ≤ β) :
    2 ^ (α + β + 2 * j) - E (β + 2 * j + 1) - E β
      = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
  have hES : 3 * (E (β + 2*j + 1) + E β) = 2 ^ (β + 2*j + 1) + 2 ^ β :=
    three_mul_E_add (by omega) hβ (by omega : (β + 2*j + 1) % 2 ≠ β % 2)
  have hS := three_mul_S (α := α) (β := β) (j := j) (by omega : 1 ≤ α)
  have hpow : 2 ^ (β + 2*j + 1) + 2 ^ β ≤ 2 ^ (α + β + 2*j) := by
    have h6 : 2 ^ (β + 2*j + 1) + 2 ^ β ≤ 2 ^ (β + 2*j + 1) + 2 ^ (β + 2*j + 1) := by
      have : 2 ^ β ≤ 2 ^ (β + 2*j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h7 : 2 ^ (β + 2*j + 1) + 2 ^ (β + 2*j + 1) = 2 ^ (β + 2*j + 2) := by
      rw [show β + 2*j + 2 = (β + 2*j + 1) + 1 by omega, pow_succ]; ring
    have h8 : 2 ^ (β + 2*j + 2) ≤ 2 ^ (α + β + 2*j) := by
      have hb : β + 2*j + 2 ≤ α + β + 2*j := by
        have h1 : 2 ≤ α := by omega
        have h2 : β + 2*j + 2 ≤ β + 2*j + α := Nat.add_le_add_left h1 (β + 2*j)
        calc β + 2*j + 2 ≤ β + 2*j + α := h2
          _ = α + β + 2*j := by ring
      exact Nat.pow_le_pow_right (by norm_num) hb
    omega
  have hmain : 3 * (2 ^ (α + β + 2*j) - E (β + 2*j + 1) - E β)
      = 2 ^ β * ((3 * 2 ^ α - 2) * 4 ^ j - 1) := by
    have h1 : 2 ^ (α + β + 2*j) - E (β + 2*j + 1) - E β
        = 2 ^ (α + β + 2*j) - (E (β + 2*j + 1) + E β) := by
      have := hES
      omega
    rw [h1, Nat.mul_sub]
    have h2 : 3 * 2 ^ (α + β + 2*j) - 3 * (E (β + 2*j + 1) + E β)
        = 3 * 2 ^ (α + β + 2*j) - (2 ^ (β + 2*j + 1) + 2 ^ β) := by rw [hES]
    rw [h2]
    have h5 : 3 * 2 ^ (α + β + 2*j) - (2 ^ (β + 2*j + 1) + 2 ^ β)
        = 3 * 2 ^ (α + β + 2*j) - 2 ^ (β + 2*j + 1) - 2 ^ β := by omega
    rw [h5]
    have h6 : 3 * 2 ^ (α + β + 2*j) = 2 ^ β * (3 * 2 ^ (α + 2*j)) := by
      rw [show α + β + 2*j = β + (α + 2*j) by omega, pow_add]
      ring
    have h7 : 2 ^ (β + 2*j + 1) = 2 ^ β * 2 ^ (2*j + 1) := by
      rw [show β + 2*j + 1 = β + (2*j + 1) by omega, pow_add]
    have h8 : (4:ℕ) ^ j = 2 ^ (2*j) := four_pow_eq_two j
    rw [h6, h7, h8]
    have h9 : 3 * 2 ^ (α + 2*j) - 2 ^ (2*j + 1) = (3 * 2 ^ α - 2) * 2 ^ (2*j) := by
      have h10 : 2 ^ (α + 2*j) = 2 ^ α * 2 ^ (2*j) := by rw [← pow_add]
      have h11 : 2 ^ (2*j + 1) = 2 * 2 ^ (2*j) := by rw [pow_succ]; ring
      rw [h10, h11]
      have h12 : 2 ≤ 3 * 2 ^ α := by
        have h1 : 1 ≤ 2 ^ α := Nat.one_le_two_pow
        nlinarith
      have h13 : 3 * (2 ^ α * 2 ^ (2*j)) - 2 * 2 ^ (2*j)
          = 3 * 2 ^ α * 2 ^ (2*j) - 2 * 2 ^ (2*j) := by rw [Nat.mul_assoc]
      rw [h13, ← Nat.sub_mul]
    have hA : 2 ^ β * (3 * 2 ^ (α + 2*j)) - 2 ^ β * 2 ^ (2*j + 1)
        = 2 ^ β * (3 * 2 ^ (α + 2*j) - 2 ^ (2*j + 1)) := (Nat.mul_sub ..).symm
    rw [hA, h9]
    rw [show (2:ℕ) ^ β * ((3 * 2 ^ α - 2) * 2 ^ (2*j)) - 2 ^ β
        = 2 ^ β * ((3 * 2 ^ α - 2) * 2 ^ (2*j) - 1) from by
      rw [Nat.mul_sub, Nat.mul_one]]
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) ?_
  rw [hmain, ← hS]
  unfold S
  ring

/-- Sufficiency rows 4/5: `α ≥ 3`, DD case (parity of `α` decides the order of `a, b`). -/
lemma pair_row45 {α β j : ℕ} (hα : 3 ≤ α) (hβ : 1 ≤ β) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧
      u + v + 1 = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
  set p := α + β + 2 * j - 1 with hp
  have hp1 : 1 ≤ p := by omega
  have hbig : 1 ≤ β + 2 * j + 1 := by omega
  have hsum : 2 ^ (p + 1) - E (β + 2*j + 1) - E β
      = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
    rw [show p + 1 = α + β + 2 * j by omega]
    exact DD_explicit hα hβ
  rcases Nat.mod_two_eq_zero_or_one α with hαe | hαo
  · refine ⟨A (p+1) - E β, A p - E (β + 2*j + 1), ?_, ?_, ?_, ?_⟩
    · refine rec_of_good _ (Or.inr (Or.inr ⟨p + 1, β, by omega, hβ, by omega, ?_, rfl⟩))
      show β % 2 = (p + 1) % 2
      omega
    · refine rec_of_good _ (Or.inr (Or.inr ⟨p, β + 2*j + 1, hp1, hbig, by omega, ?_, rfl⟩))
      show (β + 2*j + 1) % 2 = p % 2
      omega
    · rw [runCount_A_sub_E β (p+1) (by omega) hβ (by omega)
          (by omega : β % 2 = (p+1) % 2),
          runCount_A_sub_E (β + 2*j + 1) p hp1 hbig (by omega)
          (by omega : (β + 2*j + 1) % 2 = p % 2)]
      omega
    · have h1 : E β ≤ A (p+1) := le_of_lt (E_lt_A hβ (by omega))
      have h2 : E (β + 2*j + 1) ≤ A p := le_of_lt (E_lt_A hbig (by omega))
      have hEq : A (p+1) - E β + (A p - E (β + 2*j + 1)) + 1
          = 2 ^ (p+1) - E (β + 2*j + 1) - E β := by
        have h3 : A p + A (p+1) + 1 = 2 ^ (p+1) := A_pair' p
        omega
      rw [hEq, hsum]
  · refine ⟨A (p+1) - E (β + 2*j + 1), A p - E β, ?_, ?_, ?_, ?_⟩
    · refine rec_of_good _ (Or.inr (Or.inr ⟨p + 1, β + 2*j + 1, by omega, hbig, by omega, ?_, rfl⟩))
      show (β + 2*j + 1) % 2 = (p + 1) % 2
      omega
    · refine rec_of_good _ (Or.inr (Or.inr ⟨p, β, hp1, hβ, by omega, ?_, rfl⟩))
      show β % 2 = p % 2
      omega
    · rw [runCount_A_sub_E (β + 2*j + 1) (p+1) (by omega) hbig (by omega)
          (by omega : (β + 2*j + 1) % 2 = (p+1) % 2),
          runCount_A_sub_E β p hp1 hβ (by omega)
          (by omega : β % 2 = p % 2)]
      omega
    · have h1 : E (β + 2*j + 1) ≤ A (p+1) := le_of_lt (E_lt_A hbig (by omega))
      have h2 : E β ≤ A p := le_of_lt (E_lt_A hβ (by omega))
      have hEq : A (p+1) - E (β + 2*j + 1) + (A p - E β) + 1
          = 2 ^ (p+1) - E (β + 2*j + 1) - E β := by
        have h3 : A p + A (p+1) + 1 = 2 ^ (p+1) := A_pair' p
        omega
      rw [hEq, hsum]

/-- **Sufficiency, explicit construction of M1 §7.** -/
lemma pair_of_shape {α β j : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    ∃ u v, Rec u ∧ Rec v ∧ runCount u = runCount v + 1 ∧
      u + v + 1 = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
  rcases Nat.eq_or_lt_of_le hα with hα1 | hα2
  · subst hα1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact pair_row1 hβ
    · exact pair_row2 hβ hj
  · rcases Nat.eq_or_lt_of_le (show 2 ≤ α by omega) with hα2' | hα3
    · subst hα2'
      exact pair_row3 hβ
    · exact pair_row45 hα3 hβ


/-- Main theorem. The lengths of nonempty Dyck factors of the complementary paperfolding
sequence are exactly the `n = 2^β ((2^α - 1) 4^j + (4^j - 1)/3)` with `α, β ≥ 1`, `j ≥ 0`. -/
theorem complement_length_iff (n : ℕ) (hn : 0 < n) :
    (∃ i, IsDyck ((fac i n).map not)) ↔
      ∃ α β j, 1 ≤ α ∧ 1 ≤ β ∧ n = 2 ^ β * ((2 ^ α - 1) * 4 ^ j + (4 ^ j - 1) / 3) := by
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨u, v, hu, hv, hr, hn'⟩ := pair_of_dyck hn h
    obtain ⟨α, β, j, hα, hβ, he⟩ := shape_of_pair hu hv hr
    exact ⟨α, β, j, hα, hβ, by omega⟩
  · rintro ⟨α, β, j, hα, hβ, rfl⟩
    obtain ⟨u, v, hu, hv, hr, he⟩ := pair_of_shape hα hβ
    obtain ⟨i, h⟩ := dyck_of_pair hu hv hr
    exact ⟨i, by rwa [← he]⟩

end PFDyck

#print axioms PFDyck.complement_length_iff
