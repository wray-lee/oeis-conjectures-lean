import Proofs.TD_Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# r38 TD：`occTD` 的递推、块拼接、可达族与 X 自动机状态（paper Lemma 1、Lemma 3）

`occTD_mul_add` 为 LSD 递推；`occTD_block` 为块拼接（对块长归纳，仿
RS `occ11_block`）：`A≥1`、`u<b^s`、`s≥1` 时
`occTD b (A*b^s+u) = occTD b u + occTD b A + [u 的第 (s-1) 位为 c ∧ A 末位为 c]`。
可达族 `Ffam/Gfam/Hfam` 对应 paper Lemma 3 的 `F_n/G_n/H_{n,ℓ0}`。
`xsOf/feedDigit` 为 `q` 的 X 自动机状态 `(started, kmp, cnt)`，
`kmp=1` iff `q % b = b-1`，`cnt=occTD b q % M`。本模块无 sorry。
-/

namespace TD

open EJC28P12
open Finset

lemma digits_mul_add (b n d : ℕ) (hb : 1 < b) (hd : d < b) (hn : 0 < n) :
    Nat.digits b (n * b + d) = d :: Nat.digits b n := by
  have hpos : 0 < n * b + d := by
    have h1 : 0 < n * b := Nat.mul_pos hn (by omega)
    omega
  rw [Nat.digits_def' hb hpos]
  have hdiv : (n * b + d) / b = n := by
    rw [show n * b + d = b * n + d by ring, Nat.mul_add_div (by omega : (0:ℕ) < b),
      Nat.div_eq_of_lt hd, add_zero]
  have hmod : (n * b + d) % b = d := by
    rw [show n * b + d = d + b * n by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd]
  rw [hdiv, hmod]

lemma occTD_zero (b : ℕ) : occTD b 0 = 0 := by simp [occTD, occTDList]

lemma occTD_of_lt (b u : ℕ) (hb : 1 < b) (hu : u < b) : occTD b u = 0 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · exact occTD_zero b
  · rw [occTD, Nat.digits_of_lt b u (Nat.ne_of_gt hu0) hu]
    rfl

/-- LSD 递推：`occTD b (n*b+d)`。 -/
lemma occTD_mul_add (b n d : ℕ) (hb : 1 < b) (hd : d < b) :
    occTD b (n * b + d) = occTD b n + (if d = b - 1 ∧ n % b = b - 1 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnb : ¬((0:ℕ) = b - 1) := by omega
    simp [occTD_zero, occTD_of_lt b d hb hd, hnb]
  · unfold occTD
    rw [digits_mul_add b n d hb hd hn]
    cases hnd : Nat.digits b n with
    | nil =>
      have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
      exact absurd hnd hne
    | cons a as =>
      have hlast : a = n % b := by
        have e := Nat.digits_def' (b := b) (n := n) hb hn
        rw [hnd] at e
        have e2 := congrArg List.head! e
        simpa using e2
      rw [hlast]
      show occTDList (b - 1) (d :: (n % b) :: as) =
        occTDList (b - 1) ((n % b) :: as) + (if d = b - 1 ∧ n % b = b - 1 then 1 else 0)
      simp only [occTDList]
      exact Nat.add_comm _ _

lemma occTD_mul (b y : ℕ) (hb : 1 < b) : occTD b (y * b) = occTD b y := by
  have h := occTD_mul_add b y 0 hb (by omega)
  simp only [Nat.mul_zero, add_zero] at h
  rw [if_neg (by omega : ¬((0:ℕ) = b - 1 ∧ y % b = b - 1))] at h
  simpa using h

/-- `occTD b (A*b^s) = occTD b A`（反复 `occTD_mul`）。 -/
lemma occTD_mul_pow (b A s : ℕ) (hb : 1 < b) : occTD b (A * b ^ s) = occTD b A := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, show A * (b ^ s * b) = (A * b ^ s) * b by ring, occTD_mul b _ hb, ih]

/-- 块拼接（paper Lemma 3）：`A≥1`、`u<b^s`、`s≥1` 时
`occTD b (A*b^s+u) = occTD b u + occTD b A + [第 (s-1) 位为 c ∧ A 末位为 c]`。 -/
lemma occTD_block (b A u s : ℕ) (hb : 1 < b) (hA : 0 < A) (hu : u < b ^ s) (hs : 0 < s) :
    occTD b (A * b ^ s + u) = occTD b u + occTD b A +
      (if (u / b ^ (s - 1)) % b = b - 1 ∧ A % b = b - 1 then 1 else 0) := by
  induction s generalizing u with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have hu1 : u < b := by simpa using hu
      rw [pow_one, occTD_mul_add b A u hb hu1, occTD_of_lt b u hb hu1]
      have hdig : (u / b ^ (0 + 1 - 1)) % b = u := by
        simp [Nat.div_one, Nat.mod_eq_of_lt hu1]
      rw [hdig]
      omega
    · set u0 := u / b with hu0def
      set d0 := u % b with hd0def
      have hd0 : d0 < b := Nat.mod_lt _ (by omega)
      have hu_eq : u = u0 * b + d0 := by
        rw [hu0def, hd0def]
        have hdm := Nat.div_add_mod u b
        rw [Nat.mul_comm] at hdm
        exact hdm.symm
      have hu0 : u0 < b ^ s := by
        rw [hu0def, Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)]
        rw [pow_succ] at hu
        exact hu
      have hdecomp : A * b ^ (s + 1) + u = (A * b ^ s + u0) * b + d0 := by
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
      have hou : occTD b u = occTD b u0 + (if d0 = b - 1 ∧ u0 % b = b - 1 then 1 else 0) := by
        conv_lhs => rw [hu_eq]
        exact occTD_mul_add b u0 d0 hb hd0
      rw [hdecomp, occTD_mul_add b (A * b ^ s + u0) d0 hb hd0,
        ih u0 hu0 hs0, hbpow_mod, hou, hdig_u]
      by_cases hbd : (u0 / b ^ (s - 1)) % b = b - 1 ∧ A % b = b - 1
      · rw [if_pos hbd]
        by_cases hdodd : d0 = b - 1 ∧ u0 % b = b - 1
        · rw [if_pos hdodd]; omega
        · rw [if_neg hdodd]; omega
      · rw [if_neg hbd]
        by_cases hdodd : d0 = b - 1 ∧ u0 % b = b - 1
        · rw [if_pos hdodd]; omega
        · rw [if_neg hdodd]; omega

/-- `Ffam b n = ∑_{j<n} (b^2-1) * b^(4j+1)`（paper `F_n`）。 -/
def Ffam (b n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (b ^ 2 - 1) * b ^ (4 * j + 1)

lemma Ffam_succ (b n : ℕ) : Ffam b (n + 1) = Ffam b n + (b ^ 2 - 1) * b ^ (4 * n + 1) := by
  simp [Ffam, Finset.sum_range_succ]

lemma Ffam_lt (b n : ℕ) (hb : 1 < b) : Ffam b n < b ^ (4 * n) := by
  induction n with
  | zero => simp [Ffam]
  | succ n ih =>
    rw [Ffam_succ]
    have hterm : (b ^ 2 - 1) * b ^ (4 * n + 1) < b ^ (4 * n + 3) := by
      have h1 : b ^ 2 - 1 < b ^ 2 := Nat.sub_lt (by positivity) (by norm_num)
      have h2 : (b ^ 2 - 1) * b ^ (4 * n + 1) < b ^ 2 * b ^ (4 * n + 1) :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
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

lemma Ffam_le_bound (b n : ℕ) (hb : 1 < b) : Ffam b n + 1 ≤ b ^ (4 * n) := by
  have h := Ffam_lt b n hb
  omega

lemma occ_b_sq_sub_one (b : ℕ) (hb : 1 < b) : occTD b (b ^ 2 - 1) = 1 := by
  have hdecomp : b ^ 2 - 1 = (b - 1) * b + (b - 1) := by
    have hb1 : b - 1 + 1 = b := by omega
    have hsum : (b - 1) * b + (b - 1) + 1 = b ^ 2 := by
      calc (b - 1) * b + (b - 1) + 1 = (b - 1) * b + ((b - 1) + 1) := by ring
        _ = (b - 1) * b + b := by rw [hb1]
        _ = b * ((b - 1) + 1) := by ring
        _ = b * b := by rw [hb1]
        _ = b ^ 2 := (pow_two b).symm
    omega
  rw [hdecomp, occTD_mul_add b (b - 1) (b - 1) hb (by omega),
    occTD_of_lt b (b - 1) hb (by omega)]
  have hmod : (b - 1) % b = b - 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp

/-- `occTD b (Ffam b n) = n`。 -/
lemma occTD_Ffam (b n : ℕ) (hb : 1 < b) : occTD b (Ffam b n) = n := by
  induction n with
  | zero => simp [Ffam, occTD_zero]
  | succ n ih =>
    rw [Ffam_succ]
    have hdecomp : Ffam b n + (b ^ 2 - 1) * b ^ (4 * n + 1) =
        (b ^ 2 - 1) * b ^ (4 * n + 1) + Ffam b n := by ring
    rw [hdecomp]
    have hlt : Ffam b n < b ^ (4 * n + 1) := lt_of_lt_of_le (Ffam_lt b n hb)
      (Nat.pow_le_pow_right (by omega) (by omega))
    rw [occTD_block b (b ^ 2 - 1) (Ffam b n) (4 * n + 1) hb (by
      have h2 : 1 < b ^ 2 := Nat.one_lt_pow (by norm_num) hb
      omega) hlt (by omega), ih, occ_b_sq_sub_one b hb]
    have htop : (Ffam b n / b ^ (4 * n + 1 - 1)) % b = 0 := by
      have hlt2 : Ffam b n < b ^ (4 * n) := Ffam_lt b n hb
      have h1 : Ffam b n / b ^ (4 * n) = 0 := Nat.div_eq_of_lt hlt2
      have h2 : 4 * n + 1 - 1 = 4 * n := by omega
      rw [h2, h1]; simp
    rw [htop]
    have hneg : ¬((0:ℕ) = b - 1 ∧ (b ^ 2 - 1) % b = b - 1) := by omega
    rw [if_neg hneg]

lemma Ffam_mod (b n : ℕ) (hb : 1 < b) : Ffam b n % b = 0 := by
  induction n with
  | zero => simp [Ffam]
  | succ n ih =>
    rw [Ffam_succ, Nat.add_mod, ih]
    have h1 : ((b ^ 2 - 1) * b ^ (4 * n + 1)) % b = 0 := by
      have h2 : (b ^ 2 - 1) * b ^ (4 * n + 1) = b * ((b ^ 2 - 1) * b ^ (4 * n)) := by
        rw [pow_succ]; ring
      rw [h2, Nat.mul_mod_right]
    rw [h1]; simp

lemma Ffam_mul_b_lt (b n : ℕ) (hb : 1 < b) : Ffam b n * b + (b - 1) < b ^ (4 * n + 1) := by
  have hle : (Ffam b n + 1) * b ≤ b ^ (4 * n) * b :=
    Nat.mul_le_mul_right b (Ffam_le_bound b n hb)
  rw [Nat.add_mul, Nat.one_mul] at hle
  have h2 : b ^ (4 * n + 1) = b ^ (4 * n) * b := pow_succ b (4 * n)
  rw [h2]
  omega

/-- `Gfam b n = Ffam b n * b + (b-1)`（paper `G_n`）。 -/
def Gfam (b n : ℕ) : ℕ := Ffam b n * b + (b - 1)

lemma occTD_Gfam (b n : ℕ) (hb : 1 < b) : occTD b (Gfam b n) = n := by
  unfold Gfam
  rw [occTD_mul_add b (Ffam b n) (b - 1) hb (by omega), occTD_Ffam b n hb]
  have hmod : Ffam b n % b = 0 := Ffam_mod b n hb
  rw [if_neg (by rw [hmod]; omega)]
  simp

lemma Gfam_mod (b n : ℕ) (hb : 1 < b) : Gfam b n % b = b - 1 := by
  unfold Gfam
  have h1 : Ffam b n * b % b = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : b - 1 < b)]

lemma Gfam_lt (b n : ℕ) (hb : 1 < b) : Gfam b n < b ^ (4 * n + 1) :=
  Ffam_mul_b_lt b n hb

/-- `Hfam b n ℓ0 = Ffam b n * b + ℓ0`（paper `H_{n,ℓ0}`）。 -/
def Hfam (b n ℓ0 : ℕ) : ℕ := Ffam b n * b + ℓ0

lemma occTD_Hfam (b n ℓ0 : ℕ) (hb : 1 < b) (hℓ : ℓ0 < b) :
    occTD b (Hfam b n ℓ0) = n + (if ℓ0 = b - 1 ∧ Ffam b n % b = b - 1 then 1 else 0) := by
  unfold Hfam
  rw [occTD_mul_add b (Ffam b n) ℓ0 hb hℓ, occTD_Ffam b n hb]

lemma Hfam_mod (b n ℓ0 : ℕ) (hb : 1 < b) (hℓ : ℓ0 < b) :
    Hfam b n ℓ0 % b = ℓ0 := by
  unfold Hfam
  have h1 : Ffam b n * b % b = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hℓ]

lemma occTD_Hfam_of (b n ℓ0 : ℕ) (hb : 1 < b) (hℓ : ℓ0 < b) (hℓc : ℓ0 < b - 1) :
    occTD b (Hfam b n ℓ0) = n := by
  rw [occTD_Hfam b n ℓ0 hb hℓ, if_neg (by rintro ⟨h1, -⟩; omega)]
  simp

lemma Hfam_lt (b n ℓ0 : ℕ) (hb : 1 < b) (hℓ : ℓ0 < b) : Hfam b n ℓ0 < b ^ (4 * n + 1) := by
  have hle : (Ffam b n + 1) * b ≤ b ^ (4 * n) * b :=
    Nat.mul_le_mul_right b (Ffam_le_bound b n hb)
  rw [Nat.add_mul, Nat.one_mul] at hle
  have h2 : b ^ (4 * n + 1) = b ^ (4 * n) * b := pow_succ b (4 * n)
  rw [h2]
  unfold Hfam
  omega

/-- X 自动机状态：`(started, kmp, cnt)`，`started=0` iff q=0。
`kmp=1` iff q 的末位为 c（即 `q % b = c`）。 -/
def xsOf (b M q : ℕ) : ℕ × ℕ × ℕ :=
  if q = 0 then (0, 0, 0) else (1, if q % b = b - 1 then 1 else 0, occTD b q % M)

/-- 喂一位数 d（MSD 追加）后的状态。 -/
def feedDigit (b M : ℕ) (xs : ℕ × ℕ × ℕ) (d : ℕ) : ℕ × ℕ × ℕ :=
  if xs.1 = 0 then (if d = 0 then (0, 0, 0) else (1, if d = b - 1 then 1 else 0, 0))
  else (1, if d = b - 1 then 1 else 0, (xs.2.2 + (if d = b - 1 then xs.2.1 else 0)) % M)

lemma xsOf_zero (b M : ℕ) : xsOf b M 0 = (0, 0, 0) := rfl

lemma feedDigit_xsOf (b M q d : ℕ) (hb : 1 < b) (hd : d < b) :
    feedDigit b M (xsOf b M q) d = xsOf b M (q * b + d) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hd0 : d = 0
    · simp [hd0, xsOf, feedDigit, occTD_zero]
    · have hne : (0 : ℕ) * b + d ≠ 0 := by simp [hd0]
      have hmodd : d % b = d := Nat.mod_eq_of_lt hd
      simp [xsOf, feedDigit, hd0, hne, occTD_of_lt b d hb hd, hmodd]
  · have hne : q * b + d ≠ 0 := by
      have h1 : 0 < q * b := Nat.mul_pos (Nat.pos_of_ne_zero hq) (by omega)
      omega
    simp only [xsOf, feedDigit, if_neg hq, if_neg hne,
      show ¬((1 : ℕ) = 0) by norm_num]
    have hmod : (q * b + d) % b = d := by
      rw [show q * b + d = d + b * q by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hd]
    rw [hmod, occTD_mul_add b q d hb hd, Nat.add_mod]
    by_cases hq1 : q % b = b - 1
    · by_cases hd1 : d = b - 1
      · simp [hq1, hd1, Nat.add_mod]
      · simp [hq1, hd1, Nat.add_mod]
    · simp [hq1, Nat.add_mod]

lemma Ffam_pos_of_succ (b n : ℕ) (hb : 1 < b) : 0 < Ffam b (n + 1) := by
  rw [Ffam_succ]
  have h2 : 1 < b ^ 2 := Nat.one_lt_pow (by norm_num) hb
  have hterm : 0 < (b ^ 2 - 1) * b ^ (4 * n + 1) :=
    Nat.mul_pos (by omega) (by positivity)
  omega

/-- 可达性（paper Lemma 3）：每个 `(started=1, kmp, cnt<M)` 由某个 q≥1 到达。 -/
theorem exists_q_state (b M : ℕ) (hb : 3 ≤ b) (hM : 0 < M) (ℓ cnt : ℕ)
    (hℓ : ℓ < 2) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ xsOf b M q = (1, ℓ, cnt) := by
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
  have hFpos : 0 < Ffam b (c0 + 1) := Ffam_pos_of_succ b c0 hb1
  rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
  · refine ⟨Ffam b (c0 + 1), hFpos, ?_⟩
    have hne : Ffam b (c0 + 1) ≠ 0 := Nat.ne_of_gt hFpos
    have hmod0 : ¬(Ffam b (c0 + 1) % b = b - 1) := by
      rw [Ffam_mod b (c0 + 1) hb1]; omega
    simp [xsOf, hne, hmod0, occTD_Ffam b (c0 + 1) hb1, hc'mod]
  · refine ⟨Gfam b (c0 + 1), by unfold Gfam; omega, ?_⟩
    have hne : Gfam b (c0 + 1) ≠ 0 := by unfold Gfam; omega
    simp [xsOf, hne, Gfam_mod b (c0 + 1) hb1, occTD_Gfam b (c0 + 1) hb1, hc'mod]

/-- 任意 prescribed 末位的可达（paper Lemma 3 的 H 族）：给定 ℓ0<b、
cnt<M，存在 q≥1 使 `q%b=ℓ0`、`occTD b q % M = cnt`。 -/
theorem exists_q_lastdigit (b M ℓ0 cnt : ℕ) (hb : 3 ≤ b) (hM : 0 < M)
    (hℓ : ℓ0 < b) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ q % b = ℓ0 ∧ occTD b q % M = cnt := by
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
  have hFpos : 0 < Ffam b (c0 + 1) := Ffam_pos_of_succ b c0 hb1
  by_cases hℓc : ℓ0 = b - 1
  · have hmodG : Gfam b (c0 + 1) % b = ℓ0 := hℓc ▸ Gfam_mod b (c0 + 1) hb1
    refine ⟨Gfam b (c0 + 1), by unfold Gfam; omega, hmodG, ?_⟩
    rw [occTD_Gfam b (c0 + 1) hb1]; exact hc'mod
  · by_cases hℓ0 : ℓ0 = 0
    · have hmodF : Ffam b (c0 + 1) % b = ℓ0 := hℓ0 ▸ Ffam_mod b (c0 + 1) hb1
      refine ⟨Ffam b (c0 + 1), hFpos, hmodF, ?_⟩
      rw [occTD_Ffam b (c0 + 1) hb1]; exact hc'mod
    · refine ⟨Hfam b (c0 + 1) ℓ0, by unfold Hfam; omega, Hfam_mod b (c0 + 1) ℓ0 hb1 hℓ, ?_⟩
      have hℓlt : ℓ0 < b - 1 := by omega
      rw [occTD_Hfam_of b (c0 + 1) ℓ0 hb1 hℓ hℓlt]; exact hc'mod

end TD
