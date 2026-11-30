import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option maxRecDepth 100000

/-!
# Pongsriiam, *Relatively Prime Sets, Divisor Sums, and Partial Sums*,
J. Integer Seq. 16 (2013), Article 13.9.1

Source: Prapanpong Pongsriiam, "Relatively Prime Sets, Divisor Sums,
and Partial Sums", J. Integer Seq. 16 (2013), Article 13.9.1.

Definitions (source, Introduction):
a set `A` is relatively prime if `gcd(A) = 1` and relatively prime to
`n` if `gcd(A ∪ {n}) = 1`. `f(n)` is the number of relatively prime
subsets of `{1, …, n}`, `Φ(n)` is the number of nonempty subsets of
`{1, …, n}` relatively prime to `n`, and `D(n) = ∑_{d ∣ n} f(d)`.

Open Question 3.1 (source, Comments and Open Questions, item 3.1):
for all `n ≥ 4`, the sign of `D(n) - Φ(n)` is alternating, i.e.
`n` even implies `D(n) > Φ(n)` and `n` odd implies `D(n) < Φ(n)`.

We prove this (`conjecture`). Idea: write both counts as sums over
the value of `gcd A`. If `Nₙ(g)` is the number of nonempty
`A ⊆ {1, …, n}` with `gcd A = g`, then `A ↦ A / g` is a bijection,
so `Nₙ(g) = f(⌊n / g⌋)`. Since `gcd(insert n A) = gcd(gcd A, n)`,
`Φ(n) = ∑_{gcd(g,n)=1} f(⌊n/g⌋)`, while `D(n) = ∑_{g ∣ n} f(n/g)`.
Both sums share the `g = 1` term `f(n)`. For odd `n ≥ 11` the
`Φ`-sum contains the `g = 2` term `f(⌊n/2⌋) ≥ 2^{⌊n/2⌋-1}`, while the
other `D`-terms are `f(n/g)` for distinct divisors `g ≥ 3`, at most
`∑_{k ≤ ⌊n/3⌋} (2^k - 1) < 2^{⌊n/3⌋+1}`; this gives `D(n) < Φ(n)`.
For even `n ≥ 10` the `D`-sum contains the `g = 2` term
`≥ 2^{n/2 - 1}`, while the coprime `g ≥ 2` are odd, so `g ∈ {3, 5}`
or `g ≥ 7`; with `f(m) + 1 ≤ 2^m` the `Φ`-terms are at most
`2^{⌊n/3⌋} + 2^{⌊n/5⌋} + (n - 6)(2^{⌊n/7⌋} - 1) - 2`, which is
`< 2^{n/2-1}` (`key_ineq`), giving `D(n) > Φ(n)`. The cases
`4 ≤ n ≤ 9` are computed from the recursion
`f(m) = 2^m - 1 - ∑_{g=2}^{m} f(⌊m/g⌋)` (`f_rec`) and the two sum
formulas; no power set is enumerated beyond `f 1`, `f 2`.
-/

namespace JIS1391

open Finset

/-- `f(n)`: the number of relatively prime subsets of `{1, …, n}`. -/
def f (n : ℕ) : ℕ := ((Finset.Icc 1 n).powerset.filter (fun A => A.gcd id = 1)).card

/-- `Φ(n)`: the number of nonempty subsets of `{1, …, n}` relatively
prime to `n`. -/
def Φ (n : ℕ) : ℕ := ((Finset.Icc 1 n).powerset.filter
  (fun A => A.Nonempty ∧ (insert n A).gcd id = 1)).card

/-- `D(n) = ∑_{d ∣ n} f(d)`: the divisor sum of `f`. -/
def D (n : ℕ) : ℕ := ∑ d ∈ n.divisors, f d

/-
## 辅助引理：gcd 的桥接

`Finset.gcd id` 用的是 `GCDMonoid.gcd`，而 `ℕ` 的这个由定义是
`Nat.gcd`，故下述等式为 `rfl`。但 normalize 归一化会出现在
`gcd_mul_left` 的右端；`ℕ` 上的归一化是恒等，这由 `rfl` 保证，
无需另行证明。
-/

lemma gcd_eq_nat_gcd (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := rfl

lemma gcd_pos_nat {n : ℕ} {A : Finset ℕ} (hA : A.Nonempty)
    (hsub : A ⊆ Finset.Icc 1 n) : 1 ≤ A.gcd id := by
  obtain ⟨a, ha⟩ := hA
  have ha1 : a ∈ Finset.Icc 1 n := hsub ha
  rw [Finset.mem_Icc] at ha1
  have hdiv : A.gcd id ∣ a := Finset.gcd_dvd ha
  have hpos : 0 < A.gcd id := Nat.pos_of_dvd_of_pos hdiv (by omega)
  omega

lemma gcd_mul_left_nat {s : Finset ℕ} {a : ℕ} (_ha : a ≠ 0) :
    (s.gcd fun x => a * x) = a * s.gcd id := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    change GCDMonoid.gcd (a * b) (a * s.gcd id) = a * GCDMonoid.gcd b (s.gcd id)
    rw [gcd_eq_nat_gcd, gcd_eq_nat_gcd, Nat.gcd_mul_left]

lemma gcd_insert_nat {s : Finset ℕ} {b : ℕ} :
    (insert b s).gcd id = Nat.gcd b (s.gcd id) := by
  rw [Finset.gcd_insert, gcd_eq_nat_gcd]
  rfl

/-
## 基本界：`2^(m-1) ≤ f(m) ≤ 2^m - 1`
-/

lemma pow_two_sub_one_lt {m : ℕ} : (2 : ℕ) ^ m - 1 < 2 ^ m := by
  cases m with
  | zero => simp
  | succ m' =>
    have h2 : (2 : ℕ) ^ (m' + 1) = 2 * 2 ^ m' := by
      rw [pow_succ, mul_comm]
    have h3 : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
    have h4 : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_two_pow
    omega

lemma f_le (m : ℕ) : f m ≤ 2 ^ m - 1 := by
  classical
  have h : f m ≤ ((Finset.Icc 1 m).powerset.card) := Finset.card_filter_le _ _
  have hc : (Finset.Icc 1 m).card = m := by
    conv_lhs => rw [Nat.card_Icc]
    omega
  have hp : ((Finset.Icc 1 m).powerset.card) = 2 ^ m := by
    rw [Finset.card_powerset, hc]
  rw [hp] at h
  have hle : f m ≤ (2 : ℕ) ^ m := h
  have hss : ((Finset.Icc 1 m).powerset.filter (fun A => A.gcd id = 1))
      ⊂ (Finset.Icc 1 m).powerset := by
    rw [Finset.filter_ssubset]
    refine ⟨∅, Finset.empty_mem_powerset _, ?_⟩
    simp
  have hlt1 : f m < 2 ^ m := by
    have hcard := Finset.card_lt_card hss
    rw [hp] at hcard
    have hfeq : f m = ((Finset.Icc 1 m).powerset.filter (fun A => A.gcd id = 1)).card := rfl
    rw [hfeq]
    exact hcard
  have hlt : (2 : ℕ) ^ m - 1 < 2 ^ m := pow_two_sub_one_lt (m := m)
  have hdir : f m ≤ (2 : ℕ) ^ m - 1 := by
    by_contra hgt
    have h1 : 2 ^ m - 1 < f m := Nat.lt_of_not_ge hgt
    have h2 : 2 ^ m ≤ f m := by
      by_contra hc1
      push_neg at hc1
      have h20 : f m ≤ 2 ^ m - 1 := by omega
      omega
    have h3 : f m ≤ (2 : ℕ) ^ m := hle
    have h4 : 2 ^ m - 1 < 2 ^ m := hlt
    have h5 : 2 ^ m ≤ f m := h2
    have h6 : f m ≤ 2 ^ m - 1 := by
      have h7 : 2 ^ m - 1 ≥ 2 ^ m := by
        have h80 : f m ≥ 2 ^ m := h2
        have h90 : f m ≤ 2 ^ m := hle
        have h100 : 2 ^ m - 1 < 2 ^ m := hlt
        omega
      have h11 : False := by omega
      omega
    omega
  exact hdir

lemma f_le_pow (m : ℕ) : f m ≤ 2 ^ m := by
  exact le_trans (f_le m) (Nat.sub_le _ _)

lemma two_pow_le_f (m : ℕ) (hm : 1 ≤ m) : 2 ^ (m - 1) ≤ f m := by
  have hsub1 : ∀ A : Finset ℕ, (1 : ℕ) ∈ A → A.gcd id = 1 := by
    intro A h1
    exact Nat.eq_one_of_dvd_one (Finset.gcd_dvd h1)
  have ht : (((Finset.Icc 1 m).powerset.filter (fun A : Finset ℕ => (1 : ℕ) ∈ A))).card
      = 2 ^ (m - 1) := by
    have h1m : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    have hcard : (Finset.Icc 1 m \ {1}).card = m - 1 := by
      have h2 : ({1} : Finset ℕ) ⊆ Finset.Icc 1 m := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
      rw [Finset.card_sdiff_of_subset h2, Nat.card_Icc, Finset.card_singleton]
      omega
    have hnot : ∀ (B : Finset ℕ), B ⊆ Finset.Icc 1 m \ {1} → (1 : ℕ) ∉ B := by
      intro B hB h1
      have h1B : (1 : ℕ) ∈ Finset.Icc 1 m \ {1} := hB h1
      rw [Finset.mem_sdiff] at h1B
      exact h1B.2 (Finset.mem_singleton_self 1)
    -- 双射：A ↦ A.erase 1，B ↦ insert 1 B
    have ht2 :
        ((Finset.Icc 1 m).powerset.filter (fun A : Finset ℕ => (1 : ℕ) ∈ A)).card
        = (Finset.powerset (Finset.Icc 1 m \ {1})).card := by
      apply Finset.card_bij (fun A _ => A.erase 1)
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA
        rw [Finset.mem_powerset]
        intro x hx
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        have hxI := hA.1 hxA
        rw [Finset.mem_sdiff]
        exact ⟨hxI, by
          rw [Finset.mem_singleton]
          intro h1
          exact (Finset.mem_erase.mp hx).1 h1⟩
      · intro A1 hA1 A2 hA2 h
        simp only [Finset.mem_filter] at hA1 hA2
        have e1 : A1 = insert 1 (A1.erase 1) := (Finset.insert_erase hA1.2).symm
        have e2 : A2 = insert 1 (A2.erase 1) := (Finset.insert_erase hA2.2).symm
        rw [e1, e2, h]
      · intro B hB0
        rw [Finset.mem_powerset] at hB0
        have hB : ∀ x : ℕ, x ∈ B → x ∈ Finset.Icc 1 m \ {1} := fun x hx => hB0 hx
        refine ⟨insert 1 B, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, Finset.mem_insert_self 1 B⟩
          intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact h1m
          · exact (Finset.mem_sdiff.mp (hB x hx)).1
        · rw [Finset.erase_insert (hnot B hB)]
    rw [ht2, Finset.card_powerset, hcard]
  unfold f
  have hle : ((Finset.Icc 1 m).powerset.filter (fun A : Finset ℕ => (1 : ℕ) ∈ A)).card
      ≤ ((Finset.Icc 1 m).powerset.filter (fun A => A.gcd id = 1)).card := by
    apply Finset.card_le_card
    intro A hA
    simp only [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, hsub1 A hA.2⟩
  rw [ht] at hle
  exact hle

/-
## 核心重索引：N_n(g) = f(⌊n/g⌋)

先定义 fiber 计数：`N n g = #{A ⊆ Icc 1 n 非空 | gcd A = g}`。
关键事实链：
- `f n = #{A ⊆ Icc 1 n | gcd A = 1}`（空集 gcd = 0 自动排除）；
- `2^n - 1 = ∑_{g=1}^n N_n(g)`（非空子集按 gcd 分组）；
- `N_n(g) = f(⌊n/g⌋)`：因 `A ↦ A/g` 是双射（需引理 `gcd_mul_left_nat`
  的逆向：若全部元素被 g 整除，则 gcd 乘以 g）。
-/

lemma mem_N {n g : ℕ} {A : Finset ℕ} :
    A ∈ (((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).filter
      (fun A => A.gcd id = g)) ↔
    A ⊆ Finset.Icc 1 n ∧ A.Nonempty ∧ A.gcd id = g := by
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hsub, hne⟩, hgcd⟩
    exact ⟨hsub, hne, hgcd⟩
  · rintro ⟨hsub, hne, hgcd⟩
    exact ⟨⟨hsub, hne⟩, hgcd⟩

/-- `N` 的 card 定义展开。 -/
def N (n g : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).filter
    (fun A => A.gcd id = g)).card

/-! ### `A ↦ A / g` 的双射 -/

lemma dvd_all_of_gcd_eq {g : ℕ} {A : Finset ℕ} (h : A.gcd id = g) :
    ∀ a ∈ A, g ∣ a := by
  intro a ha
  have h1 : A.gcd id ∣ a := Finset.gcd_dvd ha
  rw [h] at h1
  exact h1

lemma gcd_image_div {n g : ℕ} {A : Finset ℕ} (hg : 0 < g)
    (hdiv : ∀ a ∈ A, g ∣ a) :
    A.gcd id = g * (A.image (fun x => x / g)).gcd id := by
  classical
  have himg : (A.image (fun x => x / g)).image (fun x => g * x) = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, hxy⟩
      have hdvd : g ∣ a := hdiv a ha
      rw [Nat.mul_div_cancel' hdvd] at hxy
      rw [← hxy]
      exact ha
    · intro hx
      exact ⟨x / g, ⟨x, hx, rfl⟩, by rw [Nat.mul_div_cancel' (hdiv x hx)]⟩
  have h1 : A.gcd id = ((A.image (fun x => x / g)).image (fun x => g * x)).gcd id := by
    rw [himg]
  rw [h1, Finset.gcd_image]
  have hcomp : (id ∘ fun x => g * x) = (fun x => g * x) := rfl
  rw [hcomp]
  rw [gcd_mul_left_nat (by omega)]

lemma gcd_image_div_eq_one {g : ℕ} {A : Finset ℕ} (hg : 0 < g)
    (h : A.gcd id = g) : (A.image (fun x => x / g)).gcd id = 1 := by
  have hdiv : ∀ a ∈ A, g ∣ a := dvd_all_of_gcd_eq h
  have h1 := gcd_image_div (n := 0) hg hdiv
  rw [h] at h1
  have h2 : g * (A.image (fun x => x / g)).gcd id = g * 1 := by
    rw [← h1, mul_one]
  have h3 : (A.image (fun x => x / g)).gcd id = 1 := by
    exact Nat.eq_of_mul_eq_mul_left hg h2
  exact h3

lemma image_div_subset {n g : ℕ} {A : Finset ℕ} (hg : 0 < g)
    (hsub : A ⊆ Finset.Icc 1 n) (hdiv : ∀ a ∈ A, g ∣ a) :
    A.image (fun x => x / g) ⊆ Finset.Icc 1 (n / g) := by
  intro y hy
  simp only [Finset.mem_image] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  have ha1 := hsub ha
  rw [Finset.mem_Icc] at ha1
  rw [Finset.mem_Icc]
  constructor
  · have hga : g ≤ a := Nat.le_of_dvd (by omega) (hdiv a ha)
    exact Nat.div_pos hga hg
  · exact Nat.div_le_div_right ha1.2

lemma image_mul_subset {n g : ℕ} {B : Finset ℕ} (hg : 0 < g)
    (hsub : B ⊆ Finset.Icc 1 (n / g)) :
    B.image (fun x => g * x) ⊆ Finset.Icc 1 n := by
  intro y hy
  simp only [Finset.mem_image] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  have hb1 := hsub hb
  rw [Finset.mem_Icc] at hb1
  rw [Finset.mem_Icc]
  constructor
  · exact Nat.mul_pos hg (by omega)
  · calc g * b ≤ g * (n / g) := Nat.mul_le_mul_left g hb1.2
      _ ≤ n := Nat.mul_div_le n g

lemma gcd_image_mul {g : ℕ} {B : Finset ℕ} (hg : 0 < g)
    (h : B.gcd id = 1) : (B.image (fun x => g * x)).gcd id = g := by
  rw [Finset.gcd_image]
  have hcomp : (id ∘ fun x => g * x) = (fun x => g * x) := rfl
  rw [hcomp, gcd_mul_left_nat (by omega), h, mul_one]

lemma card_N_eq_f {n g : ℕ} (hg : 0 < g) : N n g = f (n / g) := by
  classical
  unfold N f
  apply Finset.card_nbij' (fun A => A.image (fun x => x / g))
    (fun B => B.image (fun x => g * x))
  · -- MapsTo i
    intro A hA
    have hA2 : A ∈ ((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).filter
        (fun A => A.gcd id = g) := by
      exact_mod_cast hA
    rw [mem_N] at hA2
    obtain ⟨hsub, hne, hgcd⟩ := hA2
    have himg : A.image (fun x => x / g) ∈
        (Finset.Icc 1 (n / g)).powerset.filter (fun A => A.gcd id = 1) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨image_div_subset hg hsub (dvd_all_of_gcd_eq hgcd),
        gcd_image_div_eq_one hg hgcd⟩
    exact_mod_cast himg
  · -- MapsTo j
    intro B hB
    have hB2 : B ∈ (Finset.Icc 1 (n / g)).powerset.filter (fun A => A.gcd id = 1) := by
      exact_mod_cast hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB2
    obtain ⟨hsub, h1⟩ := hB2
    have hne : B.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at h1
      simp at h1
    have himg : B.image (fun x => g * x) ∈
        (((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).filter
          (fun A => A.gcd id = g)) := by
      rw [mem_N]
      refine ⟨image_mul_subset hg hsub, ?_, gcd_image_mul hg h1⟩
      rw [Finset.Nonempty]
      obtain ⟨b, hb⟩ := hne
      exact ⟨g * b, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    exact_mod_cast himg
  · -- LeftInvOn
    intro A hA
    have hA2 : A ∈ ((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).filter
        (fun A => A.gcd id = g) := by
      exact_mod_cast hA
    rw [mem_N] at hA2
    obtain ⟨hsub, hne, hgcd⟩ := hA2
    have hdiv := dvd_all_of_gcd_eq hgcd
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, hxy⟩
      rw [Nat.mul_div_cancel' (hdiv a ha)] at hxy
      rw [← hxy]
      exact ha
    · intro hx
      exact ⟨x / g, ⟨x, hx, rfl⟩, by rw [Nat.mul_div_cancel' (hdiv x hx)]⟩
  · -- RightInvOn
    intro B hB
    have hB2 : B ∈ (Finset.Icc 1 (n / g)).powerset.filter (fun A => A.gcd id = 1) := by
      exact_mod_cast hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB2
    obtain ⟨hsub, h1⟩ := hB2
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨b, hb, rfl⟩, hxy⟩
      have hex : b = x := by
        have hcan : (g * b) / g = b := Nat.mul_div_cancel_left b hg
        rw [hcan] at hxy
        exact hxy
      rw [← hex]
      exact hb
    · intro hx
      exact ⟨g * x, ⟨x, hx, rfl⟩, by rw [Nat.mul_div_cancel_left x hg]⟩

/-! ### Φ、D 的 g-和公式 -/

lemma sum_N_eq_two_pow_sub_one (n : ℕ) :
    ∑ g ∈ Finset.Icc 1 n, N n g = 2 ^ n - 1 := by
  classical
  have h1 : (((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty))).card = 2 ^ n - 1 := by
    have h2 : (Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)
        = (Finset.Icc 1 n).powerset \ {∅} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hne⟩
        exact ⟨hsub, by
          intro h1
          rw [h1] at hne
          simp at hne⟩
      · rintro ⟨hsub, hne⟩
        refine ⟨hsub, ?_⟩
        rw [Finset.Nonempty]
        by_contra hc
        push_neg at hc
        have he : A = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          exact hc
        rw [he] at hne
        exact hne rfl
    rw [h2, Finset.card_sdiff_of_subset (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.empty_mem_powerset _), Finset.card_powerset]
    have hc : (Finset.Icc 1 n).card = n := by
      conv_lhs => rw [Nat.card_Icc]
      omega
    rw [hc, Finset.card_singleton]
  have h2 : ((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).card
      = ∑ g ∈ Finset.Icc 1 n, N n g := by
    unfold N
    rw [Finset.card_eq_sum_card_fiberwise (s := (Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty))
      (t := Finset.Icc 1 n)
      (f := fun A => A.gcd id) (by
        intro A hA
        have hA2 : A ∈ (Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty) := by
          exact_mod_cast hA
        rw [Finset.mem_filter, Finset.mem_powerset] at hA2
        obtain ⟨hsub, hne⟩ := hA2
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hgcd : 1 ≤ A.gcd id := gcd_pos_nat hne hsub
        have hle : A.gcd id ≤ n := by
          obtain ⟨a, ha⟩ := hne
          have hdvd : A.gcd id ∣ a := Finset.gcd_dvd ha
          have ha1 : a ∈ Finset.Icc 1 n := hsub ha
          rw [Finset.mem_Icc] at ha1
          have hle1 : A.gcd id ≤ a := Nat.le_of_dvd (by omega) hdvd
          omega
        have hpos : (1 : ℕ) ≤ (2 : ℕ) ^ n := Nat.one_le_two_pow
        exact ⟨hgcd, hle⟩)]
  have h3 : (2 : ℕ) ^ n - 1 = ∑ g ∈ Finset.Icc 1 n, N n g := by
    rw [← h1, h2]
  omega

/-! ### `Φ(n)` 的 g-和公式 -/

lemma mem_phi {n : ℕ} {A : Finset ℕ} :
    A ∈ ((Finset.Icc 1 n).powerset.filter
      (fun A => A.Nonempty ∧ (insert n A).gcd id = 1)) ↔
    A ⊆ Finset.Icc 1 n ∧ A.Nonempty ∧ Nat.gcd n (A.gcd id) = 1 := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hne, hgcd⟩
    have h1 : (insert n A).gcd id = Nat.gcd n (A.gcd id) := gcd_insert_nat
    exact ⟨hsub, hne, by rw [← hgcd]; exact h1.symm⟩
  · rintro ⟨hsub, hne, hgcd⟩
    refine ⟨hsub, hne, ?_⟩
    have h1 : (insert n A).gcd id = Nat.gcd n (A.gcd id) := gcd_insert_nat
    rw [h1, hgcd]

lemma phi_eq_sum {n : ℕ} (hn : 0 < n) :
    Φ n = ∑ g ∈ Finset.Icc 1 n, (if Nat.gcd g n = 1 then f (n / g) else 0) := by
  classical
  unfold Φ
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (Finset.Icc 1 n).powerset.filter
      (fun A => A.Nonempty ∧ (insert n A).gcd id = 1))
    (t := Finset.Icc 1 n)
    (f := fun A => A.gcd id) (by
      intro A hA
      have hA2 : A ∈ (Finset.Icc 1 n).powerset.filter
          (fun A => A.Nonempty ∧ (insert n A).gcd id = 1) := by
        exact_mod_cast hA
      rw [mem_phi] at hA2
      obtain ⟨hsub, hne, hgcd⟩ := hA2
      have hgcdpos : 1 ≤ A.gcd id := gcd_pos_nat hne hsub
      have hle : A.gcd id ≤ n := by
        obtain ⟨a, ha⟩ := hne
        have hdvd : A.gcd id ∣ a := Finset.gcd_dvd ha
        have ha1 : a ∈ Finset.Icc 1 n := hsub ha
        rw [Finset.mem_Icc] at ha1
        have hle1 : A.gcd id ≤ a := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hgcdpos, hle⟩)]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases hgc : Nat.gcd g n = 1
  · rw [ite_eq_left (by simpa using hgc)]
    have hfilter_eq : (((Finset.Icc 1 n).powerset.filter
        (fun A => A.Nonempty ∧ (insert n A).gcd id = 1)).filter
        (fun A => A.gcd id = g))
        = (((Finset.Icc 1 n).powerset.filter (fun A => A.Nonempty)).filter
          (fun A => A.gcd id = g)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsub, hne, hgcd1⟩, hgcd2⟩
        exact ⟨⟨hsub, hne⟩, hgcd2⟩
      · rintro ⟨⟨hsub, hne⟩, hgcd2⟩
        refine ⟨⟨hsub, hne, ?_⟩, hgcd2⟩
        have h1 : (insert n A).gcd id = Nat.gcd n (A.gcd id) := gcd_insert_nat
        rw [h1, hgcd2, Nat.gcd_comm]
        exact hgc
    rw [hfilter_eq]
    have hg0 : 0 < g := by
      rw [Finset.mem_Icc] at hg
      omega
    have hN : N n g = f (n / g) := card_N_eq_f hg0
    unfold N at hN
    exact hN
  · rw [ite_eq_right (by simpa using hgc)]
    have hcard2 : (((Finset.Icc 1 n).powerset.filter
        (fun A => A.Nonempty ∧ (insert n A).gcd id = 1)).filter
        (fun A => A.gcd id = g)) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨hsub, hne, hgcd1⟩, hgcd2⟩
      have h1 : (insert n A).gcd id = Nat.gcd n (A.gcd id) := gcd_insert_nat
      rw [h1, hgcd2] at hgcd1
      exact hgc (by simp [Nat.gcd_comm]; exact hgcd1)
    rw [hcard2, Finset.card_empty]

/-! ### `D(n)` 的 g-和公式 -/

lemma D_eq_sum {n : ℕ} (hn : 0 < n) :
    D n = ∑ g ∈ Finset.Icc 1 n, (if g ∣ n then f (n / g) else 0) := by
  unfold D
  rw [← Nat.sum_div_divisors]
  symm
  rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g hg
  have hdiv : g ∣ n := by
    have hd : g ∈ n.divisors := by
      rw [Finset.mem_filter] at hg
      rw [Nat.mem_divisors]
      exact ⟨hg.2, by omega⟩
    exact (Nat.mem_divisors.mp hd).1
  simp [hdiv]

lemma two_pow_le (a b : ℕ) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

lemma sum_Icc_one_eq_add_Icc_two (m : ℕ) (hm : 1 ≤ m) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 m, g k = g 1 + ∑ k ∈ Finset.Icc 2 m, g k := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  rw [← Finset.add_sum_erase _ _ h1]
  refine congrArg (g 1 + ·) ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_erase, Finset.mem_Icc]
  omega

lemma f_rec (m : ℕ) (hm : 2 ≤ m) :
    f m = 2 ^ m - 1 - ∑ g ∈ Finset.Icc 2 m, f (m / g) := by
  have h1 : ∑ g ∈ Finset.Icc 1 m, f (m / g) = 2 ^ m - 1 := by
    have h := sum_N_eq_two_pow_sub_one m
    rw [← h]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mem_Icc] at hg
    have hgpos : 0 < g := by omega
    exact (card_N_eq_f hgpos).symm
  have hsplit := sum_Icc_one_eq_add_Icc_two m (by omega) (fun g => f (m / g))
  rw [hsplit, Nat.div_one] at h1
  have hform : f m + ∑ g ∈ Finset.Icc 2 m, f (m / g) = 2 ^ m - 1 := by
    omega
  exact Nat.eq_sub_of_add_eq hform

/-!
主定理的拆分策略：
由于 Φ 与 D 都含 g=1 项 f(n)，奇偶符号由余项决定。
- 奇数 n：Φ 的余项含 g=2 的 f(⌊n/2⌋)，而 D 的余项仅在 g|n, g≥3 处有值，
  这些 g 的 f(n/g) ≤ 2^{n/3}-1，用几何级数上界比较。
- 偶数 n：D 的余项含 g=2 的 f(n/2)，而 Φ 的余项 g 为奇数 ≥3，同样放缩。
小 n（奇 ≤ 9、偶 ≤ 8）由 `f_rec` 与两个 g-和公式算出，只有 `f 1`、`f 2` 用 `decide`。
-/
lemma f_1 : f 1 = 1 := by decide
lemma f_2 : f 2 = 2 := by decide
lemma f_3 : f 3 = 5 := by
  rw [f_rec 3 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1]
lemma f_4 : f 4 = 11 := by
  rw [f_rec 4 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2]
lemma f_5 : f 5 = 26 := by
  rw [f_rec 5 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2]
lemma f_6 : f 6 = 53 := by
  rw [f_rec 6 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3]
lemma f_7 : f 7 = 116 := by
  rw [f_rec 7 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3]
lemma f_8 : f 8 = 236 := by
  rw [f_rec 8 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_4]
lemma f_9 : f 9 = 488 := by
  rw [f_rec 9 (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_4]
lemma phi_4 : Φ 4 = 12 := by
  rw [phi_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_4]
lemma phi_5 : Φ 5 = 30 := by
  rw [phi_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_5]
lemma phi_6 : Φ 6 = 54 := by
  rw [phi_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_6]
lemma phi_7 : Φ 7 = 126 := by
  rw [phi_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_4, f_7]
lemma phi_8 : Φ 8 = 240 := by
  rw [phi_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_4, f_8]
lemma phi_9 : Φ 9 = 504 := by
  rw [phi_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_4, f_9]
lemma D_4 : D 4 = 14 := by
  rw [D_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_4]
lemma D_5 : D 5 = 27 := by
  rw [D_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_5]
lemma D_6 : D 6 = 61 := by
  rw [D_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_3, f_6]
lemma D_7 : D 7 = 117 := by
  rw [D_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_7]
lemma D_8 : D 8 = 250 := by
  rw [D_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_2, f_4, f_8]
lemma D_9 : D 9 = 494 := by
  rw [D_eq_sum (by omega)]
  norm_num [Finset.sum_Icc_succ_top, Nat.card_Icc, f_1, f_3, f_9]
lemma odd_small (n : ℕ) (hn : 5 ≤ n) (hn9 : n ≤ 9) (ho : Odd n) : D n < Φ n := by
  have hn_cases : n = 5 ∨ n = 7 ∨ n = 9 := by
    rcases ho with ⟨k, hk⟩
    omega
  rcases hn_cases with rfl | rfl | rfl <;>
    norm_num [D_5, phi_5, D_7, phi_7, D_9, phi_9]

lemma even_small (n : ℕ) (hn : 4 ≤ n) (hn8 : n ≤ 8) (he : Even n) : Φ n < D n := by
  have hn_cases : n = 4 ∨ n = 6 ∨ n = 8 := by
    rcases he with ⟨k, hk⟩
    omega
  rcases hn_cases with rfl | rfl | rfl <;>
    norm_num [phi_4, D_4, phi_6, D_6, phi_8, D_8]

/-- 几何级数和：∑_{k=1}^{m} (2^k - 1) = 2^{m+1} - 2 - m。 -/
lemma sum_two_pow_sub_one (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (2 ^ k - 1)) = 2 ^ (m + 1) - 2 - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_two]
    have hbig : m + 2 ≤ 2 ^ (m + 1) := by
      have h : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      omega
    omega

/-- 奇数 n ≥ 11：D(n) < Φ(n)。 -/
lemma odd_large {n : ℕ} (hn : 11 ≤ n) (ho : Odd n) : D n < Φ n := by
  have hn0 : 0 < n := by omega
  rw [phi_eq_sum hn0, D_eq_sum hn0]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have haddΦ : (∑ g ∈ Finset.Icc 1 n,
        (if Nat.gcd g n = 1 then f (n / g) else 0))
      = f n + ∑ g ∈ (Finset.Icc 1 n).erase 1,
        (if Nat.gcd g n = 1 then f (n / g) else 0) := by
    rw [← Finset.sum_erase_add _ _ h1]
    simp [Nat.gcd_comm]
    ac_rfl
  have haddD : (∑ g ∈ Finset.Icc 1 n,
        (if g ∣ n then f (n / g) else 0))
      = f n + ∑ g ∈ (Finset.Icc 1 n).erase 1,
        (if g ∣ n then f (n / g) else 0) := by
    rw [← Finset.sum_erase_add _ _ h1]
    simp
    ac_rfl
  rw [haddΦ, haddD]
  have h2mem : 2 ∈ (Finset.Icc 1 n).erase 1 := by simp [Finset.mem_Icc]; omega
  have hf2 : 2 ^ (n / 2 - 1) ≤ f (n / 2) := by
    have hm : 1 ≤ n / 2 := by omega
    exact two_pow_le_f (n / 2) hm
  have hg2 : Nat.gcd 2 n = 1 := by
    rcases ho with ⟨k, hk⟩
    rw [hk]
    simp
  have hphi2 : 2 ^ (n / 2 - 1) ≤
      (∑ g ∈ (Finset.Icc 1 n).erase 1,
        if Nat.gcd g n = 1 then f (n / g) else 0) := by
    have hs := Finset.single_le_sum (s := (Finset.Icc 1 n).erase 1)
      (f := fun g => if Nat.gcd g n = 1 then f (n / g) else 0)
      (fun g hg => by split_ifs <;> omega) h2mem
    rw [if_pos hg2] at hs
    exact le_trans hf2 hs
  let T : Finset ℕ := ((Finset.Icc 1 n).erase 1).filter (fun g => g ∣ n)
  have hDsum_eq : (∑ g ∈ (Finset.Icc 1 n).erase 1,
      (if g ∣ n then f (n / g) else 0))
      = ∑ g ∈ T, f (n / g) := by
    unfold T
    rw [Finset.sum_filter]
  have hTimg : T.image (fun g => n / g) ⊆ Finset.Icc 1 (n / 3) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨g, hg, rfl⟩ := hk
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hg
    obtain ⟨⟨_, hg1⟩, hg2', hgdvd⟩ := hg
    have hgne0 : g ≠ 0 := by omega
    have hgne1 : g ≠ 1 := by omega
    have hgne2 : g ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ n := by
        rw [← h2]
        exact ⟨hg2', hgdvd⟩
      obtain ⟨c, hc⟩ := h2dvd
      obtain ⟨l, hl⟩ := ho
      rw [hl] at hc
      omega
    have hg3 : 3 ≤ g := by omega
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.div_pos (by omega) (by omega)
    · exact Nat.div_le_div_left hg3 (by omega)
  have hTinj : Set.InjOn (fun g : ℕ => n / g) T := by
    intro a ha b hb hab
    have hadvd : a ∣ n := (Finset.mem_filter.mp ha).2
    have hbdvd : b ∣ n := (Finset.mem_filter.mp hb).2
    obtain ⟨ca, hca⟩ := hadvd
    obtain ⟨cb, hcb⟩ := hbdvd
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ⟨ca, hca⟩ hn0
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos ⟨cb, hcb⟩ hn0
    have haquot : n / a = ca := by rw [hca, Nat.mul_div_cancel_left ca ha0]
    have hbquot : n / b = cb := by rw [hcb, Nat.mul_div_cancel_left cb hb0]
    have hcc : ca = cb := by
      rw [← haquot]
      exact hab.trans hbquot
    have hmul : a * ca = b * ca := by rw [← hca, hcb, hcc]
    have hcapos : 0 < ca := by
      have : 0 < a * ca := by rw [← hca]; exact hn0
      exact Nat.pos_of_mul_pos_left this
    exact Nat.eq_of_mul_eq_mul_right hcapos hmul
  have hDsum_le : (∑ g ∈ T, f (n / g))
      ≤ ∑ k ∈ Finset.Icc 1 (n / 3), (2 ^ k - 1) := by
    rw [← Finset.sum_image hTinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hTimg ?_) ?_
    · intro k hk hnot
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    · apply Finset.sum_le_sum
      intro k hk
      exact f_le k
  have hDsmall : (∑ g ∈ (Finset.Icc 1 n).erase 1,
      (if g ∣ n then f (n / g) else 0)) ≤ 2 ^ (n / 3 + 1) - 2 - n / 3 := by
    rw [hDsum_eq]
    exact le_trans hDsum_le (le_of_eq (sum_two_pow_sub_one (n / 3)))
  have hexp : n / 3 + 1 ≤ n / 2 - 1 := by
    rcases ho with ⟨k, hk⟩
    omega
  have hpowmono : 2 ^ (n / 3 + 1) ≤ 2 ^ (n / 2 - 1) := two_pow_le _ _ hexp
  have hge2 : 2 ≤ 2 ^ (n / 3 + 1) := by
    have := Nat.one_le_two_pow (n := n / 3)
    rw [pow_succ]
    omega
  omega

lemma seven_mul_le_two_pow (q : ℕ) (hq : 5 ≤ q) : 7 * (q + 1) ≤ 2 ^ (q + 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- 偶数情形用到的数值不等式（n ≥ 10 且 n 为偶数）。 -/
lemma key_ineq (n : ℕ) (hn : 10 ≤ n) (he : n % 2 = 0) :
    2 ^ (n / 3) + 2 ^ (n / 5) + (n - 6) * 2 ^ (n / 7) < 2 ^ (n / 2 - 1) + 2 + (n - 6) := by
  by_cases hsmall : n < 48
  · interval_cases n <;> first | omega | norm_num
  · have hq : 7 * (n / 7 + 1) ≤ 2 ^ (n / 7 + 1) := seven_mul_le_two_pow (n / 7) (by omega)
    have hn7 : n < 2 ^ (n / 7 + 1) := by omega
    have hA : n * 2 ^ (n / 7) < 2 ^ (n / 7 + 1) * 2 ^ (n / 7) :=
      mul_lt_mul_of_pos_right hn7 (Nat.two_pow_pos _)
    rw [← pow_add] at hA
    have hB : (n - 6) * 2 ^ (n / 7) ≤ n * 2 ^ (n / 7) :=
      Nat.mul_le_mul_right _ (Nat.sub_le n 6)
    have p1 := two_pow_le (n / 3) (n / 2 - 3) (by omega)
    have p2 := two_pow_le (n / 5) (n / 2 - 3) (by omega)
    have p3 := two_pow_le (n / 7 + 1 + n / 7) (n / 2 - 3) (by omega)
    have p4 : 2 ^ (n / 2 - 1) = 2 ^ (n / 2 - 3) * 4 := by
      rw [show n / 2 - 1 = (n / 2 - 3) + 2 by omega, pow_add]
      norm_num
    have p5 : 0 < 2 ^ (n / 2 - 3) := Nat.two_pow_pos _
    omega

/-- 偶数 n ≥ 10：Φ(n) < D(n)。 -/
lemma even_large {n : ℕ} (hn : 10 ≤ n) (he : Even n) : Φ n < D n := by
  have hn0 : 0 < n := by omega
  rw [phi_eq_sum hn0, D_eq_sum hn0]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ h1]
  have hc1 : (if Nat.gcd 1 n = 1 then f (n / 1) else 0) = f n := by simp
  have hd1 : (if (1 : ℕ) ∣ n then f (n / 1) else 0) = f n := by simp
  rw [hc1, hd1]
  apply Nat.add_lt_add_right
  set S := (Finset.Icc 1 n).erase 1 with hS
  have h2n : 2 ∣ n := even_iff_two_dvd.mp he
  -- D 侧：g = 2 一项 f(n/2) ≥ 2^(n/2-1)
  have h2mem : 2 ∈ S := by rw [hS]; simp [Finset.mem_Icc]; omega
  have hD2 : 2 ^ (n / 2 - 1) ≤ ∑ g ∈ S, (if g ∣ n then f (n / g) else 0) := by
    have hs := Finset.single_le_sum (s := S)
      (f := fun g => if g ∣ n then f (n / g) else 0)
      (fun g _ => Nat.zero_le _) h2mem
    simp only [if_pos h2n] at hs
    exact le_trans (two_pow_le_f (n / 2) (by omega)) hs
  -- Φ 侧：与偶数 n 互素的 g ≥ 2 都是奇数，即 g = 3、5 或 g ≥ 7；
  -- 逐项用 f(m) + 1 ≤ 2^m 放缩
  have hterm : ∀ g ∈ S, (if Nat.gcd g n = 1 then f (n / g) else 0) +
      ((if g = 3 then 1 else 0) + (if g = 5 then 1 else 0) + (if 7 ≤ g then 1 else 0)) ≤
      (if g = 3 then 2 ^ (n / 3) else 0) + (if g = 5 then 2 ^ (n / 5) else 0) +
        (if 7 ≤ g then 2 ^ (n / 7) else 0) := by
    intro g hg
    rw [hS, Finset.mem_erase, Finset.mem_Icc] at hg
    have q3 := Nat.one_le_two_pow (n := n / 3)
    have q5 := Nat.one_le_two_pow (n := n / 5)
    have q7 := Nat.one_le_two_pow (n := n / 7)
    by_cases hc : Nat.gcd g n = 1
    · rw [if_pos hc]
      have hodd : ¬ 2 ∣ g := by
        intro h2g
        have h := Nat.dvd_gcd h2g h2n
        rw [hc] at h
        omega
      by_cases h3 : g = 3
      · subst h3
        have := f_le (n / 3)
        simp only [if_true, show ¬ (3 : ℕ) = 5 by norm_num, show ¬ 7 ≤ (3 : ℕ) by norm_num,
          if_false]
        omega
      by_cases h5 : g = 5
      · subst h5
        have := f_le (n / 5)
        simp only [if_true, show ¬ (5 : ℕ) = 3 by norm_num, show ¬ 7 ≤ (5 : ℕ) by norm_num,
          if_false]
        omega
      have hg7 : 7 ≤ g := by omega
      simp only [if_neg h3, if_neg h5, if_pos hg7]
      have hdiv : n / g ≤ n / 7 := Nat.div_le_div_left hg7 (by omega)
      have := f_le (n / g)
      have := Nat.one_le_two_pow (n := n / g)
      have := two_pow_le _ _ hdiv
      omega
    · rw [if_neg hc]
      split_ifs <;> omega
  have h3mem : 3 ∈ S := by rw [hS]; simp [Finset.mem_Icc]; omega
  have h5mem : 5 ∈ S := by rw [hS]; simp [Finset.mem_Icc]; omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos h3mem, if_pos h5mem, if_pos h3mem,
    if_pos h5mem] at hsum
  have e7a : ∑ g ∈ S, (if 7 ≤ g then 1 else 0) = (S.filter (fun g => 7 ≤ g)).card := by
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
  have e7b : ∑ g ∈ S, (if 7 ≤ g then 2 ^ (n / 7) else 0)
      = (S.filter (fun g => 7 ≤ g)).card * 2 ^ (n / 7) := by
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)]
  have hcard : (S.filter (fun g => 7 ≤ g)).card ≤ n - 6 := by
    have hsub : S.filter (fun g => 7 ≤ g) ⊆ Finset.Icc 7 n := by
      intro g hg
      rw [Finset.mem_filter, hS, Finset.mem_erase, Finset.mem_Icc] at hg
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hmul := Nat.mul_le_mul_right (2 ^ (n / 7)) hcard
  have q7 := Nat.one_le_two_pow (n := n / 7)
  have hk := key_ineq n hn (Nat.even_iff.mp he)
  -- 记 c = #{g ∈ S : g ≥ 7}，X = 2^(n/7)：ΣΦ + 2 + c ≤ 2^(n/3) + 2^(n/5) + c·X
  have hcX : (S.filter (fun g => 7 ≤ g)).card * 2 ^ (n / 7) - (S.filter (fun g => 7 ≤ g)).card
      ≤ (n - 6) * 2 ^ (n / 7) - (n - 6) := by
    have e1 : (S.filter (fun g => 7 ≤ g)).card * 2 ^ (n / 7) - (S.filter (fun g => 7 ≤ g)).card
        = (S.filter (fun g => 7 ≤ g)).card * (2 ^ (n / 7) - 1) := by
      rw [Nat.mul_sub, mul_one]
    have e2 : (n - 6) * 2 ^ (n / 7) - (n - 6) = (n - 6) * (2 ^ (n / 7) - 1) := by
      rw [Nat.mul_sub, mul_one]
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ hcard
  have hc_le : (S.filter (fun g => 7 ≤ g)).card ≤ (S.filter (fun g => 7 ≤ g)).card * 2 ^ (n / 7) :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hn6 : n - 6 ≤ (n - 6) * 2 ^ (n / 7) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

/-- Open Question 3.1 of Pongsriiam (2013)：对 `n ≥ 4`，`D(n) - Φ(n)` 的符号交替，
偶数 `n` 时 `Φ(n) < D(n)`，奇数 `n` 时 `D(n) < Φ(n)`。 -/
theorem conjecture (n : ℕ) (hn : 4 ≤ n) :
    (Even n → Φ n < D n) ∧ (Odd n → D n < Φ n) := by
  constructor
  · intro he
    by_cases hsmall : n ≤ 8
    · exact even_small n hn hsmall he
    · have h10 : 10 ≤ n := by
        rcases he with ⟨k, hk⟩
        omega
      exact even_large h10 he
  · intro ho
    by_cases hsmall : n ≤ 9
    · have h5 : 5 ≤ n := by
        rcases ho with ⟨k, hk⟩
        omega
      exact odd_small n h5 hsmall ho
    · have h11 : 11 ≤ n := by
        rcases ho with ⟨k, hk⟩
        omega
      exact odd_large h11 ho

/-- Open Question 3.2 of Pongsriiam (2013)：`D(n) - Φ(n)` 无穷多次变号
（由 `conjecture` 直接推出）。 -/
theorem sign_changes (N : ℕ) : ∃ n, N ≤ n ∧ Φ n < D n ∧ D (n + 1) < Φ (n + 1) := by
  refine ⟨2 * N + 4, by omega, ?_, ?_⟩
  · exact (conjecture _ (by omega)).1 ⟨N + 2, by omega⟩
  · exact (conjecture _ (by omega)).2 ⟨N + 2, by omega⟩

/-! ## Open Question 3.3

`2^n - D(n)` 与 `2^n - Φ(n)` 都是"补集"计数：`D(n) + #{A : gcd A ∤ n} = 2^n - 1`，
`Φ(n) + #{A : gcd(gcd A, n) ≠ 1} = 2^n - 1`。对偶数 `n`，`g = 2` 的纤维落在 `Φ` 的补集里，
而 `D` 的补集只含 `g ≥ 3`；对奇数 `n` 恰好相反。由此偶数 `n` 上比值
`(2^n - D(n)) / (2^n - Φ(n))` 趋于 `0`，奇数 `n` 上趋于 `∞`，即原文所问的
liminf 为 `0`、limsup 为 `∞`。下面用自然数写出等价的定量形式。 -/

lemma total_sum (n : ℕ) : ∑ g ∈ Finset.Icc 1 n, f (n / g) = 2 ^ n - 1 := by
  rw [← sum_N_eq_two_pow_sub_one n]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.mem_Icc] at hg
  exact (card_N_eq_f (by omega)).symm

lemma D_add {n : ℕ} (hn : 0 < n) :
    D n + ∑ g ∈ Finset.Icc 1 n, (if g ∣ n then 0 else f (n / g)) = 2 ^ n - 1 := by
  rw [D_eq_sum hn, ← Finset.sum_add_distrib, ← total_sum n]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs <;> simp

lemma phi_add {n : ℕ} (hn : 0 < n) :
    Φ n + ∑ g ∈ Finset.Icc 1 n, (if Nat.gcd g n = 1 then 0 else f (n / g)) = 2 ^ n - 1 := by
  rw [phi_eq_sum hn, ← Finset.sum_add_distrib, ← total_sum n]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs <;> simp

/-- 补集和中若只剩 `g ≥ 3` 的项，则它不超过 `n · 2^⌊n/3⌋`。 -/
lemma cpl_le {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ g ∈ Finset.Icc 1 n, ¬ P g → 3 ≤ g) :
    ∑ g ∈ Finset.Icc 1 n, (if P g then 0 else f (n / g)) ≤ n * 2 ^ (n / 3) := by
  calc ∑ g ∈ Finset.Icc 1 n, (if P g then 0 else f (n / g))
      ≤ ∑ g ∈ Finset.Icc 1 n, 2 ^ (n / 3) := by
        apply Finset.sum_le_sum
        intro g hg
        split_ifs with hp
        · exact Nat.zero_le _
        · exact le_trans (f_le_pow _)
            (two_pow_le _ _ (Nat.div_le_div_left (h g hg hp) (by norm_num)))
    _ = n * 2 ^ (n / 3) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Icc, Nat.add_sub_cancel]

/-- 补集和中若含 `g = 2` 的项，则它至少是 `2^(⌊n/2⌋ - 1)`。 -/
lemma cpl_ge {n : ℕ} (P : ℕ → Prop) [DecidablePred P] (hn : 2 ≤ n) (h2 : ¬ P 2) :
    2 ^ (n / 2 - 1) ≤ ∑ g ∈ Finset.Icc 1 n, (if P g then 0 else f (n / g)) := by
  have h2mem : 2 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have hs := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun g => if P g then 0 else f (n / g)) (fun g _ => Nat.zero_le _) h2mem
  simp only [if_neg h2] at hs
  exact le_trans (two_pow_le_f (n / 2) (by omega)) hs

lemma growth (M n : ℕ) (hn : 12 * M + 84 ≤ n) :
    M * (n * 2 ^ (n / 3) + 1) < 2 ^ (n / 2 - 1) := by
  have h1 : n + 1 ≤ 12 * 2 ^ (n / 12) := by
    have := Nat.lt_two_pow_self (n := n / 12)
    omega
  have h2 : M < 2 ^ M := Nat.lt_two_pow_self
  have hX : 1 ≤ 2 ^ (n / 3) := Nat.one_le_two_pow
  have hY : 0 < 2 ^ (n / 12) := Nat.two_pow_pos _
  have e1 : n * 2 ^ (n / 3) + 1 ≤ (n + 1) * 2 ^ (n / 3) := by
    rw [Nat.add_mul, one_mul]
    omega
  have e2 : (n + 1) * 2 ^ (n / 3) ≤ 12 * 2 ^ (n / 12) * 2 ^ (n / 3) :=
    Nat.mul_le_mul_right _ h1
  have e3 : M * (n * 2 ^ (n / 3) + 1) ≤ M * (12 * 2 ^ (n / 12) * 2 ^ (n / 3)) :=
    Nat.mul_le_mul_left M (e1.trans e2)
  have hpos : 0 < 12 * 2 ^ (n / 12) * 2 ^ (n / 3) := by positivity
  have e4 : M * (12 * 2 ^ (n / 12) * 2 ^ (n / 3)) < 2 ^ M * (12 * 2 ^ (n / 12) * 2 ^ (n / 3)) :=
    mul_lt_mul_of_pos_right h2 hpos
  have e5 : 2 ^ M * (12 * 2 ^ (n / 12) * 2 ^ (n / 3))
      = 12 * (2 ^ M * 2 ^ (n / 12) * 2 ^ (n / 3)) := by ring
  have e6 : 2 ^ (M + n / 12 + n / 3 + 4) = 16 * (2 ^ M * 2 ^ (n / 12) * 2 ^ (n / 3)) := by
    rw [pow_add, pow_add, pow_add]
    ring
  have e7 := two_pow_le (M + n / 12 + n / 3 + 4) (n / 2 - 1) (by omega)
  have hW : 0 < 2 ^ M * 2 ^ (n / 12) * 2 ^ (n / 3) := by positivity
  omega

/-- Open Question 3.3（liminf 部分）：对任意 `M`，所有充分大的偶数 `n` 满足
`M · (2^n - D(n)) < 2^n - Φ(n)`，即偶数上 `(2^n - D(n))/(2^n - Φ(n)) → 0`，
故 liminf 为 `0`（比值恒为正）。 -/
theorem ratio_even (M : ℕ) :
    ∃ N, ∀ n ≥ N, Even n → M * (2 ^ n - D n) < 2 ^ n - Φ n := by
  refine ⟨12 * M + 84, fun n hn he => ?_⟩
  have hn0 : 0 < n := by omega
  have h2n : 2 ∣ n := even_iff_two_dvd.mp he
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hD := D_add hn0
  have hP := phi_add hn0
  have hcD := cpl_le (n := n) (fun g => g ∣ n) (by
    intro g hg hnd
    rw [Finset.mem_Icc] at hg
    have h1 : g ≠ 1 := by rintro rfl; exact hnd (one_dvd n)
    have h2 : g ≠ 2 := by rintro rfl; exact hnd h2n
    omega)
  have hcP := cpl_ge (n := n) (fun g => Nat.gcd g n = 1) (by omega) (by
    show ¬ Nat.gcd 2 n = 1
    rw [Nat.gcd_eq_left h2n]
    norm_num)
  have hg := growth M n hn
  have hmul := Nat.mul_le_mul_left M (Nat.add_le_add_right hcD 1)
  rw [show 2 ^ n - D n = (∑ g ∈ Finset.Icc 1 n, (if g ∣ n then 0 else f (n / g))) + 1 by omega,
    show 2 ^ n - Φ n = (∑ g ∈ Finset.Icc 1 n,
      (if Nat.gcd g n = 1 then 0 else f (n / g))) + 1 by omega]
  omega

/-- Open Question 3.3（limsup 部分）：对任意 `M`，所有充分大的奇数 `n` 满足
`M · (2^n - Φ(n)) < 2^n - D(n)`，即奇数上 `(2^n - D(n))/(2^n - Φ(n)) → ∞`，
故 limsup 为 `∞`。 -/
theorem ratio_odd (M : ℕ) :
    ∃ N, ∀ n ≥ N, Odd n → M * (2 ^ n - Φ n) < 2 ^ n - D n := by
  refine ⟨12 * M + 84, fun n hn ho => ?_⟩
  have hn0 : 0 < n := by omega
  have h2n : ¬ 2 ∣ n := by
    rintro ⟨c, hc⟩
    rcases ho with ⟨k, hk⟩
    omega
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hD := D_add hn0
  have hP := phi_add hn0
  have hcP := cpl_le (n := n) (fun g => Nat.gcd g n = 1) (by
    intro g hg hnc
    rw [Finset.mem_Icc] at hg
    have h1 : g ≠ 1 := by rintro rfl; exact hnc (Nat.gcd_one_left n)
    have h2 : g ≠ 2 := by
      rintro rfl
      apply hnc
      rcases ho with ⟨k, hk⟩
      rw [hk]
      simp
    omega)
  have hcD := cpl_ge (n := n) (fun g => g ∣ n) (by omega) h2n
  have hg := growth M n hn
  have hmul := Nat.mul_le_mul_left M (Nat.add_le_add_right hcP 1)
  rw [show 2 ^ n - Φ n = (∑ g ∈ Finset.Icc 1 n,
      (if Nat.gcd g n = 1 then 0 else f (n / g))) + 1 by omega,
    show 2 ^ n - D n = (∑ g ∈ Finset.Icc 1 n, (if g ∣ n then 0 else f (n / g))) + 1 by omega]
  omega

end JIS1391
