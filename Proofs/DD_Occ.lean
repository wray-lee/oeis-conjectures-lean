import Proofs.DD_Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# r40 DD：`occDD` 的递推、块拼接、可达族与 X 自动机状态（paper Lemma 1、Lemma 3）

照 `TD_Occ` 参数化移植（块数字从 `b-1` 改为一般 `d`，`1 ≤ d < b`）：
`occDD_mul_add` 为 LSD 递推；`occDD_block` 为块拼接；
可达族 `Ffam/Gfam/Hfam` 对应 paper Lemma 3 的 `F_n/G_n/H_{n,ℓ0}`
（单块 `(db+d)·b^(4j+1)`，数字对 `dd` 在位置 `4j+2, 4j+1`）。
`xsOf/feedDigit` 为 `q` 的 X 状态 `(started, lastIsD, cnt)`。
本模块无 sorry。
-/

namespace DD

open EJC28P12
open Finset

lemma digits_mul_add (b n e : ℕ) (hb : 1 < b) (he : e < b) (hn : 0 < n) :
    Nat.digits b (n * b + e) = e :: Nat.digits b n := by
  have hpos : 0 < n * b + e := by
    have h1 : 0 < n * b := Nat.mul_pos hn (by omega)
    omega
  rw [Nat.digits_def' hb hpos]
  have hdiv : (n * b + e) / b = n := by
    rw [show n * b + e = b * n + e by ring, Nat.mul_add_div (by omega : (0:ℕ) < b),
      Nat.div_eq_of_lt he, add_zero]
  have hmod : (n * b + e) % b = e := by
    rw [show n * b + e = e + b * n by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt he]
  rw [hdiv, hmod]

lemma occDD_zero (b d : ℕ) : occDD b d 0 = 0 := by simp [occDD, TD.occTDList]

lemma occDD_of_lt (b d u : ℕ) (hb : 1 < b) (hu : u < b) : occDD b d u = 0 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · exact occDD_zero b d
  · rw [occDD, Nat.digits_of_lt b u (Nat.ne_of_gt hu0) hu]
    rfl

/-- LSD 递推：`occDD b d (n*b+e) = occDD b d n + [e=d ∧ n%b=d]`。
`n=0` 支用 `d ≥ 1`（`0 ≠ d`）。 -/
lemma occDD_mul_add (b d n e : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (he : e < b) :
    occDD b d (n * b + e) = occDD b d n + (if e = d ∧ n % b = d then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnb : ¬((0:ℕ) = d) := by omega
    simp [occDD_zero, occDD_of_lt b d e hb he, hnb]
  · unfold occDD
    rw [digits_mul_add b n e hb he hn]
    cases hnd : Nat.digits b n with
    | nil =>
      have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
      exact absurd hnd hne
    | cons a as =>
      have hlast : a = n % b := by
        have e2 := Nat.digits_def' (b := b) (n := n) hb hn
        rw [hnd] at e2
        have e3 := congrArg List.head! e2
        simpa using e3
      rw [hlast]
      show TD.occTDList d (e :: (n % b) :: as) =
        TD.occTDList d ((n % b) :: as) + (if e = d ∧ n % b = d then 1 else 0)
      simp only [TD.occTDList]
      exact Nat.add_comm _ _

lemma occDD_mul (b d y : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) : occDD b d (y * b) = occDD b d y := by
  have h := occDD_mul_add b d y 0 hb hd1 (by omega)
  simp only [Nat.mul_zero, add_zero] at h
  rw [if_neg (by omega : ¬((0:ℕ) = d ∧ y % b = d))] at h
  simpa using h

/-- `occDD b d (A*b^s) = occDD b d A`（反复 `occDD_mul`）。 -/
lemma occDD_mul_pow (b d A s : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) :
    occDD b d (A * b ^ s) = occDD b d A := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, show A * (b ^ s * b) = (A * b ^ s) * b by ring, occDD_mul b d _ hb hd1, ih]

/-- 块拼接（paper Lemma 3）：`A≥1`、`u<b^s`、`s≥1` 时
`occDD b d (A*b^s+u) = occDD b d u + occDD b d A + [第 (s-1) 位为 d ∧ A 末位为 d]`。 -/
lemma occDD_block (b d A u s : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hA : 0 < A) (hu : u < b ^ s)
    (hs : 0 < s) :
    occDD b d (A * b ^ s + u) = occDD b d u + occDD b d A +
      (if (u / b ^ (s - 1)) % b = d ∧ A % b = d then 1 else 0) := by
  induction s generalizing u with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have hu1 : u < b := by simpa using hu
      rw [pow_one, occDD_mul_add b d A u hb hd1 hu1, occDD_of_lt b d u hb hu1]
      have hdig : (u / b ^ (0 + 1 - 1)) % b = u := by
        simp [Nat.div_one, Nat.mod_eq_of_lt hu1]
      rw [hdig]
      omega
    · set u0 := u / b with hu0def
      set e0 := u % b with he0def
      have he0 : e0 < b := Nat.mod_lt _ (by omega)
      have hu_eq : u = u0 * b + e0 := by
        rw [hu0def, he0def]
        have hdm := Nat.div_add_mod u b
        rw [Nat.mul_comm] at hdm
        exact hdm.symm
      have hu0 : u0 < b ^ s := by
        rw [hu0def, Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)]
        rw [pow_succ] at hu
        exact hu
      have hdecomp : A * b ^ (s + 1) + u = (A * b ^ s + u0) * b + e0 := by
        rw [hu_eq, pow_succ]; ring
      have hbpow_mod : (A * b ^ s + u0) % b = u0 % b := by
        have h1 : (A * b ^ s) % b = 0 := by
          have h2 : A * b ^ s = b * (A * b ^ (s - 1)) := by
            conv_lhs => rw [show s = (s - 1) + 1 from by omega]
            rw [pow_succ]; ring
          rw [h2, Nat.mul_mod_right]
        rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
      have hdig_u : (u / b ^ (s + 1 - 1)) % b = (u0 / b ^ (s - 1)) % b := by
        have h1 : s + 1 - 1 = s := by omega
        rw [h1]
        have h2 : u / b ^ s = u0 / b ^ (s - 1) := by
          rw [hu0def]
          have h3 : b ^ s = b ^ (s - 1) * b := by
            conv_lhs => rw [show s = (s - 1) + 1 from by omega]
            rw [pow_succ]
          rw [h3, Nat.mul_comm (b ^ (s - 1)) b, Nat.div_div_eq_div_mul]
        rw [h2]
      have hou : occDD b d u = occDD b d u0 + (if e0 = d ∧ u0 % b = d then 1 else 0) := by
        conv_lhs => rw [hu_eq]
        exact occDD_mul_add b d u0 e0 hb hd1 he0
      rw [hdecomp, occDD_mul_add b d (A * b ^ s + u0) e0 hb hd1 he0,
        ih u0 hu0 hs0, hbpow_mod, hou, hdig_u]
      by_cases hbd : (u0 / b ^ (s - 1)) % b = d ∧ A % b = d
      · rw [if_pos hbd]
        by_cases hdodd : e0 = d ∧ u0 % b = d
        · rw [if_pos hdodd]; omega
        · rw [if_neg hdodd]; omega
      · rw [if_neg hbd]
        by_cases hdodd : e0 = d ∧ u0 % b = d
        · rw [if_pos hdodd]; omega
        · rw [if_neg hdodd]; omega

/-- `Ffam b d n = ∑_{j<n} (d*b+d) * b^(4j+1)`（paper `F_n`）。 -/
def Ffam (b d n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (d * b + d) * b ^ (4 * j + 1)

lemma Ffam_succ (b d n : ℕ) : Ffam b d (n + 1) = Ffam b d n + (d * b + d) * b ^ (4 * n + 1) := by
  simp [Ffam, Finset.sum_range_succ]

lemma Ffam_lt (b d n : ℕ) (hb : 1 < b) (hd : d < b) : Ffam b d n < b ^ (4 * n) := by
  induction n with
  | zero => simp [Ffam]
  | succ n ih =>
    rw [Ffam_succ]
    have hdb : d * b + d < b ^ 2 := by
      have h2 : d * b + d ≤ d * b + (b - 1) := by omega
      have h3 : d * b ≤ (b - 1) * b := Nat.mul_le_mul_right b (by omega)
      have h4 : (b - 1) * b + (b - 1) < b * b := by
        have hb1 : b - 1 + 1 = b := by omega
        have heq : b * b = (b - 1) * b + b := by
          nth_rewrite 2 [show b = (b - 1) + 1 from by omega]
          ring
        omega
      rw [pow_two]; omega
    have hterm : (d * b + d) * b ^ (4 * n + 1) < b ^ (4 * n + 3) := by
      have h2 : (d * b + d) * b ^ (4 * n + 1) < b ^ 2 * b ^ (4 * n + 1) :=
        Nat.mul_lt_mul_of_pos_right hdb (by positivity)
      have h3 : b ^ 2 * b ^ (4 * n + 1) = b ^ (4 * n + 3) := by
        calc b ^ 2 * b ^ (4 * n + 1) = b ^ (2 + (4 * n + 1)) := (pow_add b 2 (4 * n + 1)).symm
          _ = b ^ (4 * n + 3) := by
            have hexp : (2:ℕ) + (4 * n + 1) = 4 * n + 3 := by omega
            rw [hexp]
      exact lt_of_lt_of_eq h2 h3
    have hkey : b ^ (4 * n) + b ^ (4 * n + 3) ≤ b ^ (4 * (n + 1)) := by
      have e1 : b ^ (4 * (n + 1)) = b ^ (4 * n) * b ^ 4 := by
        rw [show 4 * (n + 1) = 4 * n + 4 by ring, pow_add]
      have e2 : b ^ (4 * n + 3) = b ^ (4 * n) * b ^ 3 := by
        rw [pow_add]
      rw [e2, e1]
      have hle : 1 + b ^ 3 ≤ b ^ 4 := by
        have hb3 : 1 < b ^ 3 := Nat.one_lt_pow (by norm_num) hb
        have hstar : b ^ 4 = b ^ 3 * b := by
          calc b ^ 4 = b ^ (3 + 1) := by norm_num
            _ = b ^ 3 * b ^ 1 := pow_add b 3 1
            _ = b ^ 3 * b := by rw [pow_one]
        rw [hstar]
        nlinarith
      calc b ^ (4 * n) + b ^ (4 * n) * b ^ 3
          = b ^ (4 * n) * (1 + b ^ 3) := by ring
        _ ≤ b ^ (4 * n) * b ^ 4 := Nat.mul_le_mul_left _ hle
    omega

lemma Ffam_le_bound (b d n : ℕ) (hb : 1 < b) (hd : d < b) : Ffam b d n + 1 ≤ b ^ (4 * n) := by
  have h := Ffam_lt b d n hb hd
  omega

lemma occ_d_block (b d : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) :
    occDD b d (d * b + d) = 1 := by
  rw [occDD_mul_add b d d d hb hd1 hd, occDD_of_lt b d d hb hd]
  have hmod : d % b = d := Nat.mod_eq_of_lt hd
  rw [hmod]
  simp

/-- `occDD b d (Ffam b d n) = n`。 -/
lemma occDD_Ffam (b d n : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) :
    occDD b d (Ffam b d n) = n := by
  induction n with
  | zero => simp [Ffam, occDD_zero]
  | succ n ih =>
    rw [Ffam_succ]
    have hdecomp : Ffam b d n + (d * b + d) * b ^ (4 * n + 1) =
        (d * b + d) * b ^ (4 * n + 1) + Ffam b d n := by ring
    rw [hdecomp]
    have hlt : Ffam b d n < b ^ (4 * n + 1) := lt_of_lt_of_le (Ffam_lt b d n hb hd)
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hA : 0 < d * b + d := by positivity
    rw [occDD_block b d (d * b + d) (Ffam b d n) (4 * n + 1) hb hd1 hA hlt (by omega),
      ih, occ_d_block b d hb hd1 hd]
    have htop : (Ffam b d n / b ^ (4 * n + 1 - 1)) % b = 0 := by
      have hlt2 : Ffam b d n < b ^ (4 * n) := Ffam_lt b d n hb hd
      have h1 : Ffam b d n / b ^ (4 * n) = 0 := Nat.div_eq_of_lt hlt2
      have h2 : 4 * n + 1 - 1 = 4 * n := by omega
      rw [h2, h1]; simp
    rw [htop]
    have hneg : ¬((0:ℕ) = d ∧ (d * b + d) % b = d) := by omega
    rw [if_neg hneg]

lemma Ffam_mod (b d n : ℕ) (hb : 1 < b) : Ffam b d n % b = 0 := by
  induction n with
  | zero => simp [Ffam]
  | succ n ih =>
    rw [Ffam_succ, Nat.add_mod, ih]
    have h1 : ((d * b + d) * b ^ (4 * n + 1)) % b = 0 := by
      have h2 : (d * b + d) * b ^ (4 * n + 1) = b * ((d * b + d) * b ^ (4 * n)) := by
        rw [pow_succ]; ring
      rw [h2, Nat.mul_mod_right]
    rw [h1]; simp

lemma Ffam_mul_b_lt (b d n : ℕ) (hb : 1 < b) (hd : d < b) :
    Ffam b d n * b + d < b ^ (4 * n + 1) := by
  have hle : (Ffam b d n + 1) * b ≤ b ^ (4 * n) * b :=
    Nat.mul_le_mul_right b (Ffam_le_bound b d n hb hd)
  rw [Nat.add_mul, Nat.one_mul] at hle
  have h2 : b ^ (4 * n + 1) = b ^ (4 * n) * b := pow_succ b (4 * n)
  rw [h2]
  omega

/-- `Gfam b d n = Ffam b d n * b + d`（paper `G_n`）。 -/
def Gfam (b d n : ℕ) : ℕ := Ffam b d n * b + d

lemma occDD_Gfam (b d n : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) :
    occDD b d (Gfam b d n) = n := by
  unfold Gfam
  rw [occDD_mul_add b d (Ffam b d n) d hb hd1 hd, occDD_Ffam b d n hb hd1 hd]
  have hmod : Ffam b d n % b = 0 := Ffam_mod b d n hb
  rw [if_neg (by rw [hmod]; omega)]
  simp

lemma Gfam_mod (b d n : ℕ) (hb : 1 < b) (hd : d < b) : Gfam b d n % b = d := by
  unfold Gfam
  have h1 : Ffam b d n * b % b = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]

lemma Gfam_lt (b d n : ℕ) (hb : 1 < b) (hd : d < b) : Gfam b d n < b ^ (4 * n + 1) :=
  Ffam_mul_b_lt b d n hb hd

/-- `Hfam b d n ℓ0 = Ffam b d n * b + ℓ0`（paper `H_{n,ℓ0}`）。 -/
def Hfam (b d n ℓ0 : ℕ) : ℕ := Ffam b d n * b + ℓ0

lemma occDD_Hfam (b d n ℓ0 : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) (hℓ : ℓ0 < b) :
    occDD b d (Hfam b d n ℓ0) =
      n + (if ℓ0 = d ∧ Ffam b d n % b = d then 1 else 0) := by
  unfold Hfam
  rw [occDD_mul_add b d (Ffam b d n) ℓ0 hb hd1 hℓ, occDD_Ffam b d n hb hd1 hd]

lemma Hfam_mod (b d n ℓ0 : ℕ) (hb : 1 < b) (hℓ : ℓ0 < b) :
    Hfam b d n ℓ0 % b = ℓ0 := by
  unfold Hfam
  have h1 : Ffam b d n * b % b = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hℓ]

lemma occDD_Hfam_of (b d n ℓ0 : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b)
    (hℓ : ℓ0 < b) (hℓc : ℓ0 ≠ d) :
    occDD b d (Hfam b d n ℓ0) = n := by
  rw [occDD_Hfam b d n ℓ0 hb hd1 hd hℓ, if_neg (by rintro ⟨h1, -⟩; exact hℓc h1)]
  simp

lemma Hfam_lt (b d n ℓ0 : ℕ) (hb : 1 < b) (hd : d < b) (hℓ : ℓ0 < b) :
    Hfam b d n ℓ0 < b ^ (4 * n + 1) := by
  have hle : (Ffam b d n + 1) * b ≤ b ^ (4 * n) * b :=
    Nat.mul_le_mul_right b (Ffam_le_bound b d n hb hd)
  rw [Nat.add_mul, Nat.one_mul] at hle
  have h2 : b ^ (4 * n + 1) = b ^ (4 * n) * b := pow_succ b (4 * n)
  rw [h2]
  unfold Hfam
  omega

/-- X 自动机状态：`(started, lastIsD, cnt)`，`started=0` iff q=0。
`lastIsD=1` iff q 的末位为 d（即 `q % b = d`）。 -/
def xsOf (b d M q : ℕ) : ℕ × ℕ × ℕ :=
  if q = 0 then (0, 0, 0) else (1, if q % b = d then 1 else 0, occDD b d q % M)

/-- 喂一位数 e（MSD 追加）后的状态。 -/
def feedDigit (b d M : ℕ) (xs : ℕ × ℕ × ℕ) (e : ℕ) : ℕ × ℕ × ℕ :=
  if xs.1 = 0 then (if e = 0 then (0, 0, 0) else (1, if e = d then 1 else 0, 0))
  else (1, if e = d then 1 else 0, (xs.2.2 + (if e = d then xs.2.1 else 0)) % M)

lemma xsOf_zero (b d M : ℕ) : xsOf b d M 0 = (0, 0, 0) := rfl

lemma feedDigit_xsOf (b d M q e : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (he : e < b) :
    feedDigit b d M (xsOf b d M q) e = xsOf b d M (q * b + e) := by
  by_cases hq : q = 0
  · subst hq
    by_cases he0 : e = 0
    · simp [he0, xsOf, feedDigit, occDD_zero]
    · have hne : (0 : ℕ) * b + e ≠ 0 := by simp [he0]
      have hmode : e % b = e := Nat.mod_eq_of_lt he
      simp [xsOf, feedDigit, he0, hne, occDD_of_lt b d e hb he, hmode]
  · have hne : q * b + e ≠ 0 := by
      have h1 : 0 < q * b := Nat.mul_pos (Nat.pos_of_ne_zero hq) (by omega)
      omega
    simp only [xsOf, feedDigit, if_neg hq, if_neg hne,
      show ¬((1 : ℕ) = 0) by norm_num]
    have hmod : (q * b + e) % b = e := by
      rw [show q * b + e = e + b * q by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt he]
    rw [hmod, occDD_mul_add b d q e hb hd1 he, Nat.add_mod]
    by_cases hq1 : q % b = d
    · by_cases he1 : e = d
      · simp [hq1, he1, Nat.add_mod]
      · simp [hq1, he1, Nat.add_mod]
    · simp [hq1, Nat.add_mod]

lemma Ffam_pos_of_succ (b d n : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) :
    0 < Ffam b d (n + 1) := by
  rw [Ffam_succ]
  have hterm : 0 < (d * b + d) * b ^ (4 * n + 1) :=
    Nat.mul_pos (by positivity) (by positivity)
  omega

/-- 可达性（paper Lemma 3）：每个 `(started=1, lastIsD, cnt<M)` 由某个 q≥1 到达。 -/
theorem exists_q_state (b d M : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hM : 0 < M)
    (ℓ cnt : ℕ) (hℓ : ℓ < 2) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ xsOf b d M q = (1, ℓ, cnt) := by
  set c' := if cnt = 0 then M else cnt with hc'def
  have hb1 : 1 < b := by omega
  have hc'pos : 0 < c' := by
    by_cases h0 : cnt = 0
    · simp [hc'def, h0, hM]
    · have : 0 < cnt := Nat.pos_of_ne_zero h0
      simp [hc'def, h0, this]
  have hc'mod : c' % M = cnt := by
    by_cases h0 : cnt = 0
    · simp [hc'def, h0]
    · simp [hc'def, h0, Nat.mod_eq_of_lt hcnt]
  obtain ⟨c0, hc'eq⟩ : ∃ c0, c' = c0 + 1 := ⟨c' - 1, by omega⟩
  rw [hc'eq] at hc'mod
  have hFpos : 0 < Ffam b d (c0 + 1) := Ffam_pos_of_succ b d c0 hb1 hd1
  rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
  · refine ⟨Ffam b d (c0 + 1), hFpos, ?_⟩
    have hne : Ffam b d (c0 + 1) ≠ 0 := Nat.ne_of_gt hFpos
    have hmod0 : ¬(Ffam b d (c0 + 1) % b = d) := by
      rw [Ffam_mod b d (c0 + 1) hb1]; omega
    simp [xsOf, hne, hmod0, occDD_Ffam b d (c0 + 1) hb1 hd1 hd, hc'mod]
  · refine ⟨Gfam b d (c0 + 1), by unfold Gfam; omega, ?_⟩
    have hne : Gfam b d (c0 + 1) ≠ 0 := by unfold Gfam; omega
    simp [xsOf, hne, Gfam_mod b d (c0 + 1) hb1 hd,
      occDD_Gfam b d (c0 + 1) hb1 hd1 hd, hc'mod]

/-- 任意 prescribed 末位的可达（paper Lemma 3 的 H 族）：给定 ℓ0<b、
cnt<M，存在 q≥1 使 `q%b=ℓ0`、`occDD b d q % M = cnt`。 -/
theorem exists_q_lastdigit (b d M ℓ0 cnt : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 0 < M) (hℓ : ℓ0 < b) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ q % b = ℓ0 ∧ occDD b d q % M = cnt := by
  set c' := if cnt = 0 then M else cnt with hc'def
  have hb1 : 1 < b := by omega
  have hc'pos : 0 < c' := by
    by_cases h0 : cnt = 0
    · simp [hc'def, h0, hM]
    · have : 0 < cnt := Nat.pos_of_ne_zero h0
      simp [hc'def, h0, this]
  have hc'mod : c' % M = cnt := by
    by_cases h0 : cnt = 0
    · simp [hc'def, h0]
    · simp [hc'def, h0, Nat.mod_eq_of_lt hcnt]
  obtain ⟨c0, hc'eq⟩ : ∃ c0, c' = c0 + 1 := ⟨c' - 1, by omega⟩
  rw [hc'eq] at hc'mod
  have hFpos : 0 < Ffam b d (c0 + 1) := Ffam_pos_of_succ b d c0 hb1 hd1
  by_cases hℓd : ℓ0 = d
  · have hmodG : Gfam b d (c0 + 1) % b = ℓ0 := hℓd ▸ Gfam_mod b d (c0 + 1) hb1 hd
    refine ⟨Gfam b d (c0 + 1), by unfold Gfam; omega, hmodG, ?_⟩
    rw [occDD_Gfam b d (c0 + 1) hb1 hd1 hd]; exact hc'mod
  · by_cases hℓ0 : ℓ0 = 0
    · have hmodF : Ffam b d (c0 + 1) % b = ℓ0 := hℓ0 ▸ Ffam_mod b d (c0 + 1) hb1
      refine ⟨Ffam b d (c0 + 1), hFpos, hmodF, ?_⟩
      rw [occDD_Ffam b d (c0 + 1) hb1 hd1 hd]; exact hc'mod
    · refine ⟨Hfam b d (c0 + 1) ℓ0, by unfold Hfam; omega,
        Hfam_mod b d (c0 + 1) ℓ0 hb1 hℓ, ?_⟩
      rw [occDD_Hfam_of b d (c0 + 1) ℓ0 hb1 hd1 hd hℓ hℓd]; exact hc'mod

end DD
