/-
# OEIS A262999: `a(7872413) = 1`, refuting the uniqueness clause of Sun's conjecture

Source (https://oeis.org/A262999, Zhi-Wei Sun, Oct 07 2015, revision #18):
"Number of ordered pairs (k, m) with k > 0 and m > 0 such that n = pi(k*(k+1)/2) + pi(m^2),
where pi(x) denotes the number of primes not exceeding x."
"Conjecture: a(n) > 0 for all n > 1, and a(n) = 1 only for n = 3, 5, 7, 35, 37, 217, 7439, 10381."

The entry's own example line also gives `a(590) = 1`, so the printed list omits 590.
This module proves `a(7872413) = 1`, which refutes the clause both as printed and with 590 added.

Method: prime counts at all points `T_k + 1` (`k ≤ 16689`) and `m^2 + 1` (`m ≤ 11801`) are certified
by a windowed bitmask sieve checked with `decide +kernel` (275 windows of at most 524288 bits).
The sieve, popcount and their soundness lemmas are copied from Neal Patel's
`A262995Refutation.lean` (https://github.com/thatnealpatel/proofs, MIT licence).
No `native_decide`, no axioms beyond the standard three.
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.longLine false
set_option linter.style.header false
set_option autoImplicit false
set_option Elab.async false

namespace A262999

/-! ## Definitions -/

/-- Pairs `(k, m)`, `k, m > 0`, with `n = π(k(k+1)/2) + π(m^2)`. -/
def pairSet (n : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧
    n = Nat.primeCounting (p.1 * (p.1 + 1) / 2) + Nat.primeCounting (p.2 ^ 2)}

/-- OEIS A262999. -/
noncomputable def a (n : ℕ) : ℕ := (pairSet n).ncard

/-- Sun's conjecture as printed on the OEIS page. -/
def Conjecture : Prop :=
  (∀ n, 1 < n → 0 < a n) ∧
    ∀ n, a n = 1 → n ∈ ({3, 5, 7, 35, 37, 217, 7439, 10381} : Finset ℕ)

/-- The same conjecture with the typo fixed: `590` added to the list. -/
def ConjectureWith590 : Prop :=
  (∀ n, 1 < n → 0 < a n) ∧
    ∀ n, a n = 1 → n ∈ ({3, 5, 7, 35, 37, 217, 590, 7439, 10381} : Finset ℕ)

/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`: the bitmask `m` together with its copy shifted by `s`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

/-- Bit `i` of `multMask d t` is set iff `d ∣ i` and `i < d * 2 ^ t`. -/
theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- `clear B M`: the bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

/-- Bit `i` of `clear B M` is bit `i` of `B` and not bit `i` of `M`. -/
theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

/-- `S < d * 2 ^ tB S d` for `0 < d`. -/
theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

/-- `firstMult lo d` is a multiple of `d`. -/
theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

/-- `firstMult lo d` is at least `max lo (2 * d)`. -/
theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

/-- `firstMult lo d` is at most every multiple of `d` that is at least
`max lo (2 * d)`. -/
theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d`
with `2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

/-- Bit `i < S` survives `stepW lo S d` iff it was set and `lo + i` is not a
multiple `x` of `d` with `2 * d ≤ x`. -/
theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

/-- Bit `i < S` of `initW lo S` is set iff `2 ≤ lo + i`. -/
theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for
`lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

/-- Folding sieve steps over a list. -/
theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

/-- Bit `i < S` of `sieveW lo S ds` is set iff `2 ≤ lo + i` and no `d ∈ ds`
has `2 * d ≤ lo + i` and `d ∣ lo + i`. -/
theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

/-- If `ds` contains every prime `p` with `p * p < N` and consists of integers
`≥ 2`, then below `N` the sieve condition characterizes the primes. -/
theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit
fields. -/
def evenMask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1)

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

/-- Peeling one field off `x &&& evenMask w (L + 1)`. -/
theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

/-- Peeling one field off a SWAR step. -/
theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

/-- A SWAR step preserves digit sums: the base-`2 ^ (2 * w)` digit sum of
`swar w L x` is the base-`2 ^ w` digit sum of the low `2 * L` fields of `x`. -/
theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

/-- `dsum_swar` with the widths named, for rewriting at numerals. -/
theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `4096` bits, by twelve SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 2048 1 (swar 1024 2 (swar 512 4 (swar 256 8 (swar 128 16 (swar 64 32 (swar 32 64
    (swar 16 128 (swar 8 256 (swar 4 512 (swar 2 1024 (swar 1 2048 x))))))))))) % 2 ^ 4096

/-- `pc x` is the binary digit sum of the low `4096` bits of `x`. -/
theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 4096 x := by
  have h : pc x = dsum 4096 1 (swar 2048 1 (swar 1024 2 (swar 512 4 (swar 256 8 (swar 128 16
      (swar 64 32 (swar 32 64 (swar 16 128 (swar 8 256 (swar 4 512 (swar 2 1024
        (swar 1 2048 x)))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 2048) (w2 := 4096) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl]

/-- The binary digit sum of the low `L` bits counts the set bits below `L`. -/
theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

/-- Counting a predicate cut off at `len` over a longer range. -/
theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, …, a + len - 1`, for
`len ≤ 4096`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

/-- `segCount B a len` counts the `i < len` with bit `a + i` of `B` set. -/
theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 4096) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

/-- Two counting predicates agreeing below `n` have the same count below `n`. -/
theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-! ## Certified point lists -/

/-- Every listed pair `(x, v)` has exactly `v` primes below `x`. -/
def GoodL (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, Nat.count Nat.Prime p.1 = p.2

theorem GoodL.append {l₁ l₂ : List (ℕ × ℕ)} (h₁ : GoodL l₁) (h₂ : GoodL l₂) : GoodL (l₁ ++ l₂) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h₁ p hp
  · exact h₂ p hp

/-- Walk the points of `l` from `x` (`c` primes below `x`) through the window bitmask `B`. -/
def chkL (B lo S : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | x, c, (y, v) :: l =>
      (lo ≤ x && x ≤ y && y - x ≤ 4096 && y ≤ lo + S &&
        v == c + segCount B (x - lo) (y - x)) && chkL B lo S y v l

theorem chkL_sound (B lo S : ℕ) (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime)
    (l : List (ℕ × ℕ)) :
    ∀ x c : ℕ, chkL B lo S x c l = true → Nat.count Nat.Prime x = c → GoodL l := by
  induction l with
  | nil => intro _ _ _ _ p hp; simp at hp
  | cons yv l ih =>
    obtain ⟨y, v⟩ := yv
    intro x c hchk hc
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime y = v := by
      have hsplit : y = x + (y - x) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (x - lo + i) = x + i by omega]
    have hgood := ih y v hrest hcount
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hcount
    · exact hgood p hp

/-! ## The sieving primes -/

/-- The prime bitmask of `[0, 11802)`, sieved by `2, …, 109`. -/
def smallSieve : ℕ := sieveW 0 11802 (List.range' 2 108)

/-- The primes below `11802`. -/
def ds : List ℕ := (List.range 11802).filter (fun p => smallSieve.testBit p)

theorem testBit_smallSieve {i : ℕ} (hi : i < 11802) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 108, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 11802 → p ∈ List.range' 2 108 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 108, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 11802) _ hall h2, zero_add]

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 11802 ∧ p.Prime := by
  rw [ds, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `11802^2`. -/
def NMax : ℕ := 11802 * 11802

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]



/-! ## Indexed point lists -/

/-- The point whose prime count is `π(k(k+1)/2)`. -/
def fA (k : ℕ) : ℕ := k * (k + 1) / 2 + 1

/-- The point whose prime count is `π(m^2)`. -/
def fB (m : ℕ) : ℕ := m ^ 2 + 1

/-- `(f (a + i), s[i])` for `i < s.length`. -/
def ptsOf (f : ℕ → ℕ) (a : ℕ) (s : List ℕ) : List (ℕ × ℕ) :=
  List.zipWith (fun k v => (f k, v)) (List.range' a s.length) s

theorem ptsOf_append (f : ℕ → ℕ) (a : ℕ) (s t : List ℕ) :
    ptsOf f a (s ++ t) = ptsOf f a s ++ ptsOf f (a + s.length) t := by
  unfold ptsOf
  rw [List.length_append, ← List.range'_append_1, List.zipWith_append (by simp)]

theorem mem_ptsOf (f : ℕ → ℕ) (s : List ℕ) {k : ℕ} (hk : k < s.length) :
    (f k, s.getD k 0) ∈ ptsOf f 0 s := by
  rw [List.mem_iff_getElem]
  refine ⟨k, by simp [ptsOf, hk], ?_⟩
  simp [ptsOf, List.getElem_zipWith, List.getElem_range', List.getElem?_eq_getElem hk]

theorem GoodL.of_sub {l l' : List (ℕ × ℕ)} (h : GoodL l') (hs : l.isSublist l' = true) :
    GoodL l :=
  fun p hp => h p ((List.isSublist_iff_sublist.1 hs).subset hp)

end A262999
