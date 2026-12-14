import Proofs.DE_Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Theorem DE: recursions for `occDE`, block concatenation, attainability families, and the X-automaton state (Lemmas 1 and 3)

`occDE_mul_add` is the LSD recursion (the last-digit flag is counted only when the appended
digit is `e`); `occDE_block` is block concatenation (boundary term
`[(A % b = d) ∧ (first padded digit = e)]`); the attainability families
`FfamDE/GfamDE/HfamDE` are the families `F_n/G_n/H_{n,ℓ0}` of Lemma 3 (single block
`(d*b+e)*b^(4j+1)`, with the digit pair `de` at positions `4j+2, 4j+1`).
`xsOfDE/feedDigitDE` give the X-state `(started, lastIsD, cnt)` of `q`, with successor
rule `μ += ℓ·[c=e]`, `ℓ' = [c=d]` (Lemma 1).
Everything in this module is proved, with no `sorry`. The statement `occDE_mul`
(`occDE (y*b) = occDE y` for `e ≥ 1`) is false for `e = 0`, so it is stated only for
`e ≥ 1`; the `e = 0` trailing formula is `occDE_mul_add` with `c = 0 = e`.
-/

namespace DE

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

lemma occDE_zero (b d e : ℕ) : occDE b d e 0 = 0 := by simp [occDE, occDEList]

lemma occDE_of_lt (b d e u : ℕ) (hb : 1 < b) (hu : u < b) : occDE b d e u = 0 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · exact occDE_zero b d e
  · rw [occDE, Nat.digits_of_lt b u (Nat.ne_of_gt hu0) hu]
    rfl

/-- LSD recursion (Lemma 3, trailing form): `occDE b d e (n*b+c) = occDE b d e n + [c=e ∧ n%b=d]`.
The `n=0` case uses `d ≥ 1` (so `0 ≠ d`). -/
lemma occDE_mul_add (b d e n c : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hc : c < b) :
    occDE b d e (n * b + c) = occDE b d e n + (if c = e ∧ n % b = d then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnb : ¬((0:ℕ) = d) := by omega
    simp [occDE_zero, occDE_of_lt b d e c hb hc, hnb]
  · unfold occDE
    rw [digits_mul_add b n c hb hc hn]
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
      show occDEList d e (c :: (n % b) :: as) =
        occDEList d e ((n % b) :: as) + (if c = e ∧ n % b = d then 1 else 0)
      simp only [occDEList]
      exact Nat.add_comm _ _

/-- For `e ≥ 1`, multiplication by `b` does not change the count (false for `e=0`; see `occDE_mul_add`). -/
lemma occDE_mul (b d e y : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (he1 : 1 ≤ e) :
    occDE b d e (y * b) = occDE b d e y := by
  have h := occDE_mul_add b d e y 0 hb hd1 (by omega)
  simp only [Nat.mul_zero, add_zero] at h
  rw [if_neg (by omega : ¬((0:ℕ) = e ∧ y % b = d))] at h
  simpa using h

/-- `occDE b d e (A*b^s) = occDE b d e A` (for `e ≥ 1`, by iterating `occDE_mul`). -/
lemma occDE_mul_pow (b d e A s : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (he1 : 1 ≤ e) :
    occDE b d e (A * b ^ s) = occDE b d e A := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, show A * (b ^ s * b) = (A * b ^ s) * b by ring, occDE_mul b d e _ hb hd1 he1, ih]

/-- Block concatenation (Lemma 3): for `A≥1`, `u<b^s`, `s≥1`,
`occDE b d e (A*b^s+u) = occDE b d e u + occDE b d e A + [digit s-1 is e ∧ last digit of A is d]`. -/
lemma occDE_block (b d e A u s : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hA : 0 < A) (hu : u < b ^ s)
    (hs : 0 < s) :
    occDE b d e (A * b ^ s + u) = occDE b d e u + occDE b d e A +
      (if (u / b ^ (s - 1)) % b = e ∧ A % b = d then 1 else 0) := by
  induction s generalizing u with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have hu1 : u < b := by simpa using hu
      rw [pow_one, occDE_mul_add b d e A u hb hd1 hu1, occDE_of_lt b d e u hb hu1]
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
      have hou : occDE b d e u = occDE b d e u0 + (if e0 = e ∧ u0 % b = d then 1 else 0) := by
        conv_lhs => rw [hu_eq]
        exact occDE_mul_add b d e u0 e0 hb hd1 he0
      rw [hdecomp, occDE_mul_add b d e (A * b ^ s + u0) e0 hb hd1 he0,
        ih u0 hu0 hs0, hbpow_mod, hou, hdig_u]
      by_cases hbd : (u0 / b ^ (s - 1)) % b = e ∧ A % b = d
      · rw [if_pos hbd]
        by_cases hdodd : e0 = e ∧ u0 % b = d
        · rw [if_pos hdodd]; omega
        · rw [if_neg hdodd]; omega
      · rw [if_neg hbd]
        by_cases hdodd : e0 = e ∧ u0 % b = d
        · rw [if_pos hdodd]; omega
        · rw [if_neg hdodd]; omega

/-- `FfamDE b d e n = ∑_{j<n} (d*b+e) * b^(4j+1)`. -/
def FfamDE (b d e n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (d * b + e) * b ^ (4 * j + 1)

lemma FfamDE_succ (b d e n : ℕ) :
    FfamDE b d e (n + 1) = FfamDE b d e n + (d * b + e) * b ^ (4 * n + 1) := by
  simp [FfamDE, Finset.sum_range_succ]

lemma FfamDE_lt (b d e n : ℕ) (hb : 1 < b) (hd : d < b) (he : e < b) :
    FfamDE b d e n < b ^ (4 * n) := by
  induction n with
  | zero => simp [FfamDE]
  | succ n ih =>
    rw [FfamDE_succ]
    have hdb : d * b + e < b ^ 2 := by
      have h2 : d * b + e ≤ d * b + (b - 1) := by omega
      have h3 : d * b ≤ (b - 1) * b := Nat.mul_le_mul_right b (by omega)
      have h4 : (b - 1) * b + (b - 1) < b * b := by
        have hb1 : b - 1 + 1 = b := by omega
        have heq : b * b = (b - 1) * b + b := by
          nth_rewrite 2 [show b = (b - 1) + 1 from by omega]
          ring
        omega
      rw [pow_two]; omega
    have hterm : (d * b + e) * b ^ (4 * n + 1) < b ^ (4 * n + 3) := by
      have h2 : (d * b + e) * b ^ (4 * n + 1) < b ^ 2 * b ^ (4 * n + 1) :=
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

lemma FfamDE_le_bound (b d e n : ℕ) (hb : 1 < b) (hd : d < b) (he : e < b) :
    FfamDE b d e n + 1 ≤ b ^ (4 * n) := by
  have h := FfamDE_lt b d e n hb hd he
  omega

lemma occ_de_block (b d e : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) :
    occDE b d e (d * b + e) = 1 := by
  rw [occDE_mul_add b d e d e hb hd1 he, occDE_of_lt b d e d hb hd]
  have hmod : d % b = d := Nat.mod_eq_of_lt hd
  rw [hmod]
  have hpos : e = e ∧ d = d := ⟨rfl, rfl⟩
  rw [if_pos hpos]

lemma occDE_FfamDE (b d e n : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) :
    occDE b d e (FfamDE b d e n) = n := by
  induction n with
  | zero => simp [FfamDE, occDE_zero]
  | succ n ih =>
    rw [FfamDE_succ]
    have hdecomp : FfamDE b d e n + (d * b + e) * b ^ (4 * n + 1) =
        (d * b + e) * b ^ (4 * n + 1) + FfamDE b d e n := by ring
    rw [hdecomp]
    have hlt : FfamDE b d e n < b ^ (4 * n + 1) := lt_of_lt_of_le (FfamDE_lt b d e n hb hd he)
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hA : 0 < d * b + e := by
      have h1 : 1 ≤ d * b := Nat.mul_le_mul hd1 (by omega : 1 ≤ b)
      omega
    rw [occDE_block b d e (d * b + e) (FfamDE b d e n) (4 * n + 1) hb hd1 hA hlt (by omega),
      ih, occ_de_block b d e hb hd1 hd he]
    have htop : (FfamDE b d e n / b ^ (4 * n + 1 - 1)) % b = 0 := by
      have hlt2 : FfamDE b d e n < b ^ (4 * n) := FfamDE_lt b d e n hb hd he
      have h1 : FfamDE b d e n / b ^ (4 * n) = 0 := Nat.div_eq_of_lt hlt2
      have h2 : 4 * n + 1 - 1 = 4 * n := by omega
      rw [h2, h1]; simp
    rw [htop]
    have hblkmod : (d * b + e) % b = e := by
      have h1 : (d * b + e) % b = (e + b * d) % b := by rw [Nat.add_comm (d * b) e, Nat.mul_comm b d]
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
    have hneg : ¬((0:ℕ) = e ∧ (d * b + e) % b = d) := by
      rw [hblkmod]
      rintro ⟨-, h2⟩
      exact hde h2.symm
    rw [if_neg hneg]

lemma FfamDE_mod (b d e n : ℕ) (hb : 1 < b) : FfamDE b d e n % b = 0 := by
  induction n with
  | zero => simp [FfamDE]
  | succ n ih =>
    rw [FfamDE_succ, Nat.add_mod, ih]
    have h1 : ((d * b + e) * b ^ (4 * n + 1)) % b = 0 := by
      have h2 : (d * b + e) * b ^ (4 * n + 1) = b * ((d * b + e) * b ^ (4 * n)) := by
        rw [pow_succ]; ring
      rw [h2, Nat.mul_mod_right]
    rw [h1]; simp

lemma FfamDE_mul_b_lt (b d e n : ℕ) (hb : 1 < b) (hd : d < b) (he : e < b) :
    FfamDE b d e n * b + d < b ^ (4 * n + 1) := by
  have hle : (FfamDE b d e n + 1) * b ≤ b ^ (4 * n) * b :=
    Nat.mul_le_mul_right b (FfamDE_le_bound b d e n hb hd he)
  rw [Nat.add_mul, Nat.one_mul] at hle
  have h2 : b ^ (4 * n + 1) = b ^ (4 * n) * b := pow_succ b (4 * n)
  rw [h2]
  omega

/-- `GfamDE b d e n = FfamDE b d e n * b + d`. -/
def GfamDE (b d e n : ℕ) : ℕ := FfamDE b d e n * b + d

lemma occDE_GfamDE (b d e n : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) :
    occDE b d e (GfamDE b d e n) = n := by
  unfold GfamDE
  rw [occDE_mul_add b d e (FfamDE b d e n) d hb hd1 hd, occDE_FfamDE b d e n hb hd1 hd he hde]
  have hmod : FfamDE b d e n % b = 0 := FfamDE_mod b d e n hb
  rw [if_neg (by rw [hmod]; rintro ⟨-, h2⟩; omega)]
  simp

lemma GfamDE_mod (b d e n : ℕ) (hb : 1 < b) (hd : d < b) : GfamDE b d e n % b = d := by
  unfold GfamDE
  have h1 : FfamDE b d e n * b % b = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]

lemma GfamDE_lt (b d e n : ℕ) (hb : 1 < b) (hd : d < b) (he : e < b) :
    GfamDE b d e n < b ^ (4 * n + 1) := FfamDE_mul_b_lt b d e n hb hd he

/-- `HfamDE b d e n ℓ0 = FfamDE b d e n * b + ℓ0`. -/
def HfamDE (b d e n ℓ0 : ℕ) : ℕ := FfamDE b d e n * b + ℓ0

lemma occDE_HfamDE (b d e n ℓ0 : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e) (hℓ : ℓ0 < b) :
    occDE b d e (HfamDE b d e n ℓ0) =
      n + (if ℓ0 = e ∧ FfamDE b d e n % b = d then 1 else 0) := by
  unfold HfamDE
  rw [occDE_mul_add b d e (FfamDE b d e n) ℓ0 hb hd1 hℓ, occDE_FfamDE b d e n hb hd1 hd he hde]

lemma HfamDE_mod (b d e n ℓ0 : ℕ) (hb : 1 < b) (hℓ : ℓ0 < b) :
    HfamDE b d e n ℓ0 % b = ℓ0 := by
  unfold HfamDE
  have h1 : FfamDE b d e n * b % b = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hℓ]

lemma occDE_HfamDE_of (b d e n ℓ0 : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e) (hℓ : ℓ0 < b) :
    occDE b d e (HfamDE b d e n ℓ0) = n := by
  rw [occDE_HfamDE b d e n ℓ0 hb hd1 hd he hde hℓ,
    if_neg (by rw [FfamDE_mod b d e n hb]; rintro ⟨-, h2⟩; omega)]
  simp

lemma HfamDE_lt (b d e n ℓ0 : ℕ) (hb : 1 < b) (hd : d < b) (he : e < b) (hℓ : ℓ0 < b) :
    HfamDE b d e n ℓ0 < b ^ (4 * n + 1) := by
  have hle : (FfamDE b d e n + 1) * b ≤ b ^ (4 * n) * b :=
    Nat.mul_le_mul_right b (FfamDE_le_bound b d e n hb hd he)
  rw [Nat.add_mul, Nat.one_mul] at hle
  have h2 : b ^ (4 * n + 1) = b ^ (4 * n) * b := pow_succ b (4 * n)
  rw [h2]
  unfold HfamDE
  omega

/-- X-automaton state `(started, lastIsD, cnt)`: `started=0` iff `q=0`.
`lastIsD=1` iff the last digit of `q` is `d` (that is, `q % b = d`). -/
def xsOfDE (b d e M q : ℕ) : ℕ × ℕ × ℕ :=
  if q = 0 then (0, 0, 0) else (1, if q % b = d then 1 else 0, occDE b d e q % M)

/-- State after feeding one digit `c` (MSD append): `ℓ'=[c=d]`, `μ' = μ+ℓ·[c=e]`. -/
def feedDigitDE (b d e M : ℕ) (xs : ℕ × ℕ × ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
  if xs.1 = 0 then (if c = 0 then (0, 0, 0) else (1, if c = d then 1 else 0, 0))
  else (1, if c = d then 1 else 0, (xs.2.2 + (if c = e then xs.2.1 else 0)) % M)

lemma xsOfDE_zero (b d e M : ℕ) : xsOfDE b d e M 0 = (0, 0, 0) := rfl

lemma feedDigitDE_xsOfDE (b d e M q c : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hc : c < b) :
    feedDigitDE b d e M (xsOfDE b d e M q) c = xsOfDE b d e M (q * b + c) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hc0 : c = 0
    · simp [hc0, xsOfDE, feedDigitDE, occDE_zero]
    · have hne : (0 : ℕ) * b + c ≠ 0 := by simp [hc0]
      have hmode : c % b = c := Nat.mod_eq_of_lt hc
      simp [xsOfDE, feedDigitDE, hc0, hne, occDE_of_lt b d e c hb hc, hmode]
  · have hne : q * b + c ≠ 0 := by
      have h1 : 0 < q * b := Nat.mul_pos (Nat.pos_of_ne_zero hq) (by omega)
      omega
    simp only [xsOfDE, feedDigitDE, if_neg hq, if_neg hne,
      show ¬((1 : ℕ) = 0) by norm_num]
    have hmod : (q * b + c) % b = c := by
      rw [show q * b + c = c + b * q by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    rw [hmod, occDE_mul_add b d e q c hb hd1 hc, Nat.add_mod]
    by_cases hq1 : q % b = d
    · by_cases hc1 : c = e
      · simp [hq1, hc1, Nat.add_mod]
      · simp [hq1, hc1, Nat.add_mod]
    · simp [hq1, Nat.add_mod]

lemma FfamDE_pos_of_succ (b d e n : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) :
    0 < FfamDE b d e (n + 1) := by
  rw [FfamDE_succ]
  have hterm : 0 < (d * b + e) * b ^ (4 * n + 1) :=
    Nat.mul_pos (by
      have h1 : 1 ≤ d * b := Nat.mul_le_mul hd1 (by omega : 1 ≤ b)
      omega) (by positivity)
  omega

/-- Attainability (Lemma 3): every `(started=1, lastIsD, cnt<M)` is reached by some `q≥1`. -/
theorem exists_q_stateDE (b d e M : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) (hM : 0 < M)
    (ℓ cnt : ℕ) (hℓ : ℓ < 2) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ xsOfDE b d e M q = (1, ℓ, cnt) := by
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
  have hFpos : 0 < FfamDE b d e (c0 + 1) := FfamDE_pos_of_succ b d e c0 hb1 hd1
  rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
  · refine ⟨FfamDE b d e (c0 + 1), hFpos, ?_⟩
    have hne : FfamDE b d e (c0 + 1) ≠ 0 := Nat.ne_of_gt hFpos
    have hmod0 : ¬(FfamDE b d e (c0 + 1) % b = d) := by
      rw [FfamDE_mod b d e (c0 + 1) hb1]; omega
    simp [xsOfDE, hne, hmod0, occDE_FfamDE b d e (c0 + 1) hb1 hd1 hd he hde, hc'mod]
  · refine ⟨GfamDE b d e (c0 + 1), by unfold GfamDE; omega, ?_⟩
    have hne : GfamDE b d e (c0 + 1) ≠ 0 := by unfold GfamDE; omega
    simp [xsOfDE, hne, GfamDE_mod b d e (c0 + 1) hb1 hd,
      occDE_GfamDE b d e (c0 + 1) hb1 hd1 hd he hde, hc'mod]

/-- Attainability with prescribed last digit (Lemma 3, H family): given `ℓ0<b`,
`cnt<M`, there is `q≥1` with `q%b=ℓ0` and `occDE b d e q % M = cnt`. -/
theorem exists_q_lastdigitDE (b d e M ℓ0 cnt : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hde : d ≠ e)
    (hM : 0 < M) (hℓ : ℓ0 < b) (hcnt : cnt < M) :
    ∃ q, 0 < q ∧ q % b = ℓ0 ∧ occDE b d e q % M = cnt := by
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
  have hFpos : 0 < FfamDE b d e (c0 + 1) := FfamDE_pos_of_succ b d e c0 hb1 hd1
  by_cases hℓd : ℓ0 = d
  · have hmodG : GfamDE b d e (c0 + 1) % b = ℓ0 := hℓd ▸ GfamDE_mod b d e (c0 + 1) hb1 hd
    refine ⟨GfamDE b d e (c0 + 1), by unfold GfamDE; omega, hmodG, ?_⟩
    rw [occDE_GfamDE b d e (c0 + 1) hb1 hd1 hd he hde]; exact hc'mod
  · by_cases hℓ0 : ℓ0 = 0
    · have hmodF : FfamDE b d e (c0 + 1) % b = ℓ0 := hℓ0 ▸ FfamDE_mod b d e (c0 + 1) hb1
      refine ⟨FfamDE b d e (c0 + 1), hFpos, hmodF, ?_⟩
      rw [occDE_FfamDE b d e (c0 + 1) hb1 hd1 hd he hde]; exact hc'mod
    · refine ⟨HfamDE b d e (c0 + 1) ℓ0, by unfold HfamDE; omega,
        HfamDE_mod b d e (c0 + 1) ℓ0 hb1 hℓ, ?_⟩
      rw [occDE_HfamDE_of b d e (c0 + 1) ℓ0 hb1 hd1 hd he hde hℓ]; exact hc'mod

end DE
