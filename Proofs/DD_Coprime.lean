import Proofs.DD_Coord
import Mathlib.Data.Set.Card

/-!
# r40 DD：互素模数分类（paper Theorem 4，双阈值 t1、t2）

键：全层 `β=t1` 或（`t2<k` 时）`β=t2` 含 `(cnt,last)` 全量；
accbit 层 `β=r` 且 `t1<r<t2` 含 `(eff,accbit)`；其余含 `eff`。
`effCnt` 的有效区间是开区间 `(t1,t2)`（TD 的单阈值 `(t,∞)` 之推广）。
`suff/necc/reachable/card/sc_coprime` 已证。
已证地基：`carry_eq_d_iff`、`t1t2_bounds`、`δ1/δ2` 正性、`effCnt_xsOf` 等。
数值探针：`.scratch/r40-dd/lean/bp/numeric.py`（key vs Moore 全等）。
-/

namespace DD

open EJC28P12

/-- 第一阈值 `t1 = ⌊k·d/b⌋`。 -/
def t1Of (b d k : ℕ) : ℕ := k * d / b

/-- 第二阈值 `t2 = ⌊k·(d+1)/b⌋`。 -/
def t2Of (b d k : ℕ) : ℕ := k * (d + 1) / b

lemma t1Of_eq (b d k : ℕ) : t1Of b d k = k * d / b := rfl
lemma t2Of_eq (b d k : ℕ) : t2Of b d k = k * (d + 1) / b := rfl

/-- 有效计数：`eff = cnt + last·[t1<β<t2] (mod M)`，U 时 cnt=last=0。 -/
def effCnt (b d M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let t1 := t1Of b d k
  let t2 := t2Of b d k
  let δ : ℕ := if t1 < β ∧ β < t2 then 1 else 0
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let last : ℕ := if xs.1 = 0 then 0 else xs.2.1
  (cnt + last * δ) % M

/-- 接受位：`[β=r ∧ cnt=R]`（U 的 cnt=0）。 -/
def accBit (R r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  if β = r ∧ cnt = R then 1 else 0

/-- 全层判定：`β=t1` 或（`t2<k` 时）`β=t2`。 -/
def isFull (b d k β : ℕ) : Prop :=
  β = t1Of b d k ∨ (t2Of b d k < k ∧ β = t2Of b d k)

/-- 层键：全层 `(β,cnt,last,0)`；accbit 层 `(β,eff,accbit,0)`；其余 `(β,eff,0,0)`。 -/
def copKey (b d M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let t1 := t1Of b d k
  let t2 := t2Of b d k
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let last : ℕ := if xs.1 = 0 then 0 else xs.2.1
  if β = t1 then (β, cnt, last, 0)
  else if t2 < k ∧ β = t2 then (β, cnt, last, 0)
  else if β = r ∧ t1 < r ∧ r < t2 then (β, effCnt b d M k β xs, accBit R r β xs, 0)
  else (β, effCnt b d M k β xs, 0, 0)

/-- 进位判据（paper (carry)）：`κ_e=d ⇔ k·d ≤ bβ+e < k·(d+1)`。 -/
lemma carry_eq_d_iff (b d k β e : ℕ) (hβ : β < k) (he : e < b) (hk0 : 0 < k) :
    (b * β + e) / k = d ↔ k * d ≤ b * β + e ∧ b * β + e < k * (d + 1) := by
  constructor
  · intro h
    have hdm := Nat.div_add_mod (b * β + e) k
    have hmodlt : (b * β + e) % k < k := Nat.mod_lt _ hk0
    rw [h] at hdm
    have e3 : k * (d + 1) = k * d + k := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have hdm := Nat.div_add_mod (b * β + e) k
    have hmodlt : (b * β + e) % k < k := Nat.mod_lt _ hk0
    have hup : b * β + e < k * ((b * β + e) / k + 1) := by
      have e3 : k * ((b * β + e) / k + 1) = k * ((b * β + e) / k) + k := by ring
      rw [e3]
      omega
    have hlow : k * ((b * β + e) / k) ≤ b * β + e := Nat.mul_div_le _ _
    have hq1 : (b * β + e) / k ≤ d := by
      by_contra hgt
      have hge : d + 1 ≤ (b * β + e) / k := by omega
      have hmul : k * (d + 1) ≤ k * ((b * β + e) / k) :=
        Nat.mul_le_mul_left k hge
      omega
    have hq2 : d ≤ (b * β + e) / k := by
      by_contra hgt
      have hge : (b * β + e) / k + 1 ≤ d := by omega
      have hmul : k * ((b * β + e) / k + 1) ≤ k * d :=
        Nat.mul_le_mul_left k hge
      have e3 : k * ((b * β + e) / k + 1) = k * ((b * β + e) / k) + k := by ring
      omega
    omega

lemma t1t2_bounds (b d k : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) :
    b * t1Of b d k ≤ k * d ∧ k * d < b * (t1Of b d k + 1) ∧
      b * t2Of b d k ≤ k * (d + 1) ∧ k * (d + 1) < b * (t2Of b d k + 1) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have aux : ∀ a : ℕ, b * (a / b) ≤ a ∧ a < b * (a / b + 1) := by
    intro a
    have h1 : b * (a / b) ≤ a := by
      have h := Nat.div_mul_le_self a b
      have hc : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
      omega
    have h2 : a < b * (a / b + 1) := by
      have hdm := Nat.div_add_mod a b
      have hmodlt : a % b < b := Nat.mod_lt _ (by omega)
      have e3 : b * (a / b + 1) = b * (a / b) + b := by ring
      have hc : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
      omega
    exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := aux (k * d)
  obtain ⟨h3, h4⟩ := aux (k * (d + 1))
  exact ⟨h1, h2, h3, h4⟩

/-- `δ1 = k·d − b·t1 ∈ [1, b−1]`（`b ∤ k·d` 当 `gcd(k,b)=1`、`1≤d<b`）。 -/
lemma delta1_pos (b d k : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) :
    1 ≤ k * d - b * t1Of b d k ∧ k * d - b * t1Of b d k < b := by
  obtain ⟨h1, h2, -, -⟩ := t1t2_bounds b d k hb hd1 hd hk
  have hne : k * d % b ≠ 0 := by
    intro h0
    have hdiv : b ∣ k * d := Nat.dvd_of_mod_eq_zero h0
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
        omega
      · exact hpos
    have hbd : Nat.gcd b k = 1 := by rw [Nat.gcd_comm]; exact hk
    have hdvd : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_right hbd (show b ∣ d * k from by rw [Nat.mul_comm]; exact hdiv)
    have hle := Nat.le_of_dvd (show 0 < d from by omega) hdvd
    omega
  have hdm := Nat.div_add_mod (k * d) b
  have ht : t1Of b d k = k * d / b := rfl
  rw [ht]
  have hdm2 : b * (k * d / b) + k * d % b = k * d := hdm
  have hmodlt : k * d % b < b := Nat.mod_lt _ (by omega)
  constructor <;> omega

/-- `δ2 = k·(d+1) − b·t2 ∈ [0, b−1]`，且 `t2<k` 时 `δ2 ≥ 1`。 -/
lemma delta2_bounds (b d k : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) :
    0 ≤ k * (d + 1) - b * t2Of b d k ∧ k * (d + 1) - b * t2Of b d k < b ∧
      (t2Of b d k < k → 1 ≤ k * (d + 1) - b * t2Of b d k) := by
  obtain ⟨-, -, h1, h2⟩ := t1t2_bounds b d k hb hd1 hd hk
  have ht : t2Of b d k = k * (d + 1) / b := rfl
  have hdm := Nat.div_add_mod (k * (d + 1)) b
  have hmodlt : k * (d + 1) % b < b := Nat.mod_lt _ (by omega)
  refine ⟨by omega, by rw [ht]; omega, ?_⟩
  intro ht2k
  have hne : k * (d + 1) % b ≠ 0 := by
    intro h0
    have hdiv : b ∣ k * (d + 1) := Nat.dvd_of_mod_eq_zero h0
    have hbd : Nat.gcd b k = 1 := by rw [Nat.gcd_comm]; exact hk
    have hd1dvd : b ∣ d + 1 := Nat.Coprime.dvd_of_dvd_mul_right hbd (show b ∣ (d + 1) * k from by rw [Nat.mul_comm]; exact hdiv)
    have hle : d + 1 = b ∨ b ≤ d + 1 := by
      obtain ⟨c, hc⟩ := hd1dvd
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hh
        · simp at hc
        · exact hh
      have hge : b * 1 ≤ b * c := Nat.mul_le_mul_left b hcpos
      omega
    have hdk : t2Of b d k = k := by
      rw [ht]
      have h1 : k * (d + 1) = k * b := by
        have hb1 : d + 1 = b := by
          rcases hle with hh | hh <;> omega
        rw [hb1]
      rw [h1, Nat.mul_comm k b]
      exact Nat.mul_div_cancel_left k (by omega : 0 < b)
    omega
  rw [ht]
  have hdm2 : b * (k * (d + 1) / b) + k * (d + 1) % b = k * (d + 1) := hdm
  omega

lemma t1_le_t2 (b d k : ℕ) : t1Of b d k ≤ t2Of b d k := by
  unfold t1Of t2Of
  exact Nat.div_le_div_right (by
    have h : k * d ≤ k * (d + 1) := Nat.mul_le_mul_left k (by omega)
    exact h)

lemma t2_le_k (b d k : ℕ) (hd : d < b) (hk0 : 0 < k) : t2Of b d k ≤ k := by
  unfold t2Of
  have h : k * (d + 1) ≤ k * b := Nat.mul_le_mul_left k (by omega)
  have h2 : k * (d + 1) / b ≤ (k * b) / b := Nat.div_le_div_right h
  rwa [show k * b = b * k from Nat.mul_comm k b, Nat.mul_div_right k (by omega : (0:ℕ) < b)] at h2

lemma t2_eq_k_iff (b d k : ℕ) (hd : d < b) (hk0 : 0 < k) :
    t2Of b d k = k ↔ d = b - 1 := by
  unfold t2Of
  constructor
  · intro h
    have hle : k * (d + 1) / b ≤ k := by
      have hh : k * (d + 1) ≤ k * b := Nat.mul_le_mul_left k (by omega)
      have h2 : k * (d + 1) / b ≤ (k * b) / b := Nat.div_le_div_right hh
      rwa [show k * b = b * k from Nat.mul_comm k b, Nat.mul_div_right k (by omega : (0:ℕ) < b)] at h2
    have hge : b * k ≤ k * (d + 1) := by
      have hh : b * (k * (d + 1) / b) ≤ k * (d + 1) := by
        have h2 := Nat.div_mul_le_self (k * (d + 1)) b
        have hc : b * (k * (d + 1) / b) = (k * (d + 1) / b) * b := Nat.mul_comm _ _
        omega
      rw [h] at hh
      exact hh
    have hcommk : k * b = b * k := Nat.mul_comm k b
    have h1 : k * b ≤ k * (d + 1) := by omega
    have h2 : b ≤ d + 1 := Nat.le_of_mul_le_mul_left h1 hk0
    omega
  · intro h
    have h1 : d + 1 = b := by omega
    rw [h1]
    rw [Nat.mul_comm k b]
    exact Nat.mul_div_right k (by omega)

lemma t1_lt_k (b d k : ℕ) (hd1 : 1 ≤ d) (hd : d < b) (hk : Nat.Coprime k b)
    (hb : 3 ≤ b) : t1Of b d k < k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  unfold t1Of
  rw [Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)]
  have h : k * d < k * b := Nat.mul_lt_mul_of_pos_left hd hkpos
  calc k * d < k * b := h
    _ = k * b := rfl

lemma xsOf_cnt_eq (b d M q : ℕ) :
    (if (xsOf b d M q).1 = 0 then 0 else (xsOf b d M q).2.2) = (xsOf b d M q).2.2 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOf]
  · have h1 : (xsOf b d M q).1 ≠ 0 := by simp [xsOf, hq]
    simp [h1]

lemma xsOf_last_eq (b d M q : ℕ) :
    (if (xsOf b d M q).1 = 0 then 0 else (xsOf b d M q).2.1) = (xsOf b d M q).2.1 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOf]
  · have h1 : (xsOf b d M q).1 ≠ 0 := by simp [xsOf, hq]
    simp [h1]

lemma xsOf_last_lt (b d M q : ℕ) : (xsOf b d M q).2.1 < 2 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOf]
  · simp only [xsOf, if_neg hq]
    by_cases h : q % b = d <;> simp [h]

lemma xsOf_cnt_lt (b d M q : ℕ) (hM : 0 < M) : (xsOf b d M q).2.2 < M := by
  by_cases hq : q = 0
  · subst hq; rw [xsOf_zero]; exact hM
  · have h2 : (xsOf b d M q).2.2 = occDD b d q % M := by simp [xsOf, hq]
    rw [h2]; exact Nat.mod_lt _ hM

lemma effCnt_xsOf (b d M k β q : ℕ) :
    effCnt b d M k β (xsOf b d M q) =
      ((xsOf b d M q).2.2 +
        (xsOf b d M q).2.1 * (if t1Of b d k < β ∧ β < t2Of b d k then 1 else 0)) % M := by
  by_cases hq : q = 0
  · subst hq; simp [effCnt, xsOf]
  · simp [effCnt, xsOf, hq]

lemma accBit_xsOf (b d M R r β q : ℕ) :
    accBit R r β (xsOf b d M q) =
      (if β = r ∧ (xsOf b d M q).2.2 = R then 1 else 0) := by
  by_cases hq : q = 0
  · subst hq; simp [accBit, xsOf]
  · simp [accBit, xsOf, hq]

/-- 首位为 d 的二值判据（β 非全层时，paper Theorem 4 hitting (i)–(iii)）：
`((β·b^s+e)/k / b^(s-1)) % b = d ↔ t1<β<t2`。骨架：先证非全层充分性方向之一，
完整版填充轮证（TD `digit_eq_c_iff` 的双阈值推广）。 -/
lemma digit_eq_d_iff (b d k β s e : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hβ : β < k) (hs : 0 < s) (he : e < b ^ s)
    (hne : ¬isFull b d k β) :
    ((β * b ^ s + e) / k / b ^ (s - 1)) % b = d ↔ t1Of b d k < β ∧ β < t2Of b d k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := t1t2_bounds b d k hb hd1 hd hk
  set u := (β * b ^ s + e) / k with hudef
  have hpow : b ^ s = b ^ (s - 1) * b := by
    conv_lhs => rw [show s = (s - 1) + 1 from by omega]
    rw [pow_succ]
  have hult : u < b ^ s := by
    rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
    have h2 : (β + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hdiglt : u / b ^ (s - 1) < b := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1)),
      Nat.mul_comm b (b ^ (s - 1)), ← hpow]
    exact hult
  have hdigmod : (u / b ^ (s - 1)) % b = u / b ^ (s - 1) := Nat.mod_eq_of_lt hdiglt
  have hP : 0 < b ^ (s - 1) := by positivity
  constructor
  · intro hdig
    rw [hdigmod] at hdig
    have hge : d * b ^ (s - 1) ≤ u := by
      have h := Nat.div_mul_le_self u (b ^ (s - 1))
      rw [hdig] at h
      exact h
    have hlt2 : u < (d + 1) * b ^ (s - 1) := by
      rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
      have hswap : (d + 1) * b ^ (s - 1) * k = k * (d + 1) * b ^ (s - 1) := by ring
      rw [hswap]
      have h5 : β * b ^ s + e < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      by_cases hgt2 : β < t2Of b d k
      · have h1 : (β + 1) * b ^ s ≤ t2Of b d k * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
        have h2 : t2Of b d k * b ^ s ≤ k * (d + 1) * b ^ (s - 1) := by
          calc t2Of b d k * b ^ s = (b * t2Of b d k) * b ^ (s - 1) := by rw [h4]; ring
            _ ≤ (k * (d + 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ hb3
            _ = k * (d + 1) * b ^ (s - 1) := by ring
        exact lt_of_lt_of_le h5 (le_trans h1 h2)
      · -- β ≥ t2。当 t2=k 时 β<k 蕴 β>t2 亦不可能（β=t2=k 与 β<k 矛盾，靠 hβt2 分支收口）；
        -- 当 t2<k 时 β=t2 为全层，与 hne 矛盾；故 β>t2 与 hdig 一起由下方严格界排除。
        have hβt2 : β = t2Of b d k := by
          have hle2k : t2Of b d k ≤ k := t2_le_k b d k hd hkpos
          have hnotlt : ¬ β < t2Of b d k := hgt2
          by_cases hfull2eq : β = t2Of b d k
          · exact hfull2eq
          · have hgt : t2Of b d k < β := by omega
            have hgeu : (d + 1) * b ^ (s - 1) ≤ u := by
              rw [hudef, Nat.le_div_iff_mul_le hkpos]
              have h1 : (t2Of b d k + 1) * b ^ s ≤ β * b ^ s :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (d + 1) * b ^ (s - 1) * k < (t2Of b d k + 1) * b ^ s := by
                have h4 : (d + 1) * b ^ (s - 1) * k = (k * (d + 1)) * b ^ (s - 1) := by ring
                have h5' : (t2Of b d k + 1) * b ^ s = (b * (t2Of b d k + 1)) * b ^ (s - 1) := by
                  rw [hpow]; ring
                rw [h4, h5']
                exact Nat.mul_lt_mul_of_pos_right hb4 hP
              omega
            have hlt3 : u < (d + 1) * b ^ (s - 1) := by
              have hdm := Nat.div_add_mod u (b ^ (s - 1))
              have hmodlt : u % b ^ (s - 1) < b ^ (s - 1) := Nat.mod_lt _ hP
              rw [hdig] at hdm
              have heq : (d + 1) * b ^ (s - 1) = d * b ^ (s - 1) + b ^ (s - 1) := by ring
              have hcomm : b ^ (s - 1) * d = d * b ^ (s - 1) := by ring
              omega
            omega
        have hfull2 : t2Of b d k < k ∧ β = t2Of b d k := by
          have hle2k : t2Of b d k ≤ k := t2_le_k b d k hd hkpos
          by_cases hlt2k : t2Of b d k < k
          · exact ⟨hlt2k, hβt2⟩
          · have ht2k : t2Of b d k = k := by omega
            have hd1eq : d + 1 = b := by
              have hd1b : d = b - 1 := (t2_eq_k_iff b d k hd hkpos).1 ht2k
              omega
            have h1 : (β + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ (by omega)
            have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
            have h2 : k * b ^ s ≤ k * (d + 1) * b ^ (s - 1) := by
              have he : k * b ^ s = k * (d + 1) * b ^ (s - 1) := by
                rw [h4, hd1eq]; ring
              exact le_of_eq he
            have hltle : β * b ^ s + e ≤ k * (d + 1) * b ^ (s - 1) :=
              le_trans (le_of_lt h5) (le_trans h1 h2)
            have hsw : (d + 1) * b ^ (s - 1) * k = k * (d + 1) * b ^ (s - 1) := by ring
            omega
        exact absurd hfull2 (fun hh => hne (Or.inr hh))
    constructor
    · by_contra hle
      push_neg at hle
      have hβt1 : β ≤ t1Of b d k := hle
      have hβne : β ≠ t1Of b d k := by
        intro hh
        exact hne (Or.inl hh)
      have hβlt1 : β < t1Of b d k := by omega
      have hlt : u < d * b ^ (s - 1) := by
        rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
        have hswap2 : d * b ^ (s - 1) * k = k * d * b ^ (s - 1) := by ring
        rw [hswap2]
        have h1 : (β + 1) * b ^ s ≤ t1Of b d k * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
        have h2 : t1Of b d k * b ^ s ≤ k * d * b ^ (s - 1) := by
          calc t1Of b d k * b ^ s = (b * t1Of b d k) * b ^ (s - 1) := by rw [h4]; ring
            _ ≤ (k * d) * b ^ (s - 1) := Nat.mul_le_mul_right _ hb1
            _ = k * d * b ^ (s - 1) := by ring
        have h5 : β * b ^ s + e < (β + 1) * b ^ s := by
          have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
          omega
        exact lt_of_lt_of_le h5 (le_trans h1 h2)
      omega
    · by_contra hge
      push_neg at hge
      have hβt2 : t2Of b d k ≤ β := hge
      have hβne2 : β ≠ t2Of b d k ∨ ¬ (t2Of b d k < k) := by
        by_contra hc
        push_neg at hc
        exact hne (Or.inr ⟨hc.2, hc.1⟩)
      have hβgt2 : t2Of b d k < β := by
        rcases hβne2 with hne2 | hnotlt
        · omega
        · have hle2k : t2Of b d k ≤ k := t2_le_k b d k hd hkpos
          have ht2k : t2Of b d k = k := by omega
          have h1 : (t2Of b d k + 1) * b ^ s ≤ β * b ^ s :=
            Nat.mul_le_mul_right _ (by omega)
          have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
          have h2 : (d + 1) * b ^ (s - 1) * k ≤ (t2Of b d k + 1) * b ^ s := by
            have hd1eq : d + 1 = b := by
              have hd1b : d = b - 1 := (t2_eq_k_iff b d k hd hkpos).1 ht2k
              omega
            have h5 : (t2Of b d k + 1) * b ^ s = (b * (t2Of b d k + 1)) * b ^ (s - 1) := by
              rw [hpow]; ring
            have h4' : (d + 1) * b ^ (s - 1) * k = (k * (d + 1)) * b ^ (s - 1) := by ring
            rw [h4', h5, hd1eq, ht2k]
            have hge : b * (k + 1) ≥ k * b := by
              have hbk : b * k ≤ b * (k + 1) := Nat.mul_le_mul_left b (by omega)
              omega
            exact Nat.mul_le_mul_right _ hge
          have hgeu : (d + 1) * b ^ (s - 1) ≤ u := by
            rw [hudef, Nat.le_div_iff_mul_le hkpos]
            omega
          omega
      have hlt : (d + 1) * b ^ (s - 1) ≤ u := by
        rw [hudef, Nat.le_div_iff_mul_le hkpos]
        have h1 : (t2Of b d k + 1) * b ^ s ≤ β * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (d + 1) * b ^ (s - 1) * k < (t2Of b d k + 1) * b ^ s := by
          have h4 : (d + 1) * b ^ (s - 1) * k = (k * (d + 1)) * b ^ (s - 1) := by ring
          have h5 : (t2Of b d k + 1) * b ^ s = (b * (t2Of b d k + 1)) * b ^ (s - 1) := by
            rw [hpow]; ring
          rw [h4, h5]
          exact Nat.mul_lt_mul_of_pos_right hb4 hP
        omega
      omega
  · rintro ⟨hgt1, hlt2⟩
    rw [hdigmod]
    have hge : d * b ^ (s - 1) ≤ u := by
      rw [hudef, Nat.le_div_iff_mul_le hkpos]
      have h1 : (t1Of b d k + 1) * b ^ s ≤ β * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : d * b ^ (s - 1) * k < (t1Of b d k + 1) * b ^ s := by
        have h4 : d * b ^ (s - 1) * k = (k * d) * b ^ (s - 1) := by ring
        have h5 : (t1Of b d k + 1) * b ^ s = (b * (t1Of b d k + 1)) * b ^ (s - 1) := by
          rw [hpow]; ring
        rw [h4, h5]
        exact Nat.mul_lt_mul_of_pos_right hb2 hP
      omega
    have hlt : u < (d + 1) * b ^ (s - 1) := by
      rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
      have hswap : (d + 1) * b ^ (s - 1) * k = k * (d + 1) * b ^ (s - 1) := by ring
      rw [hswap]
      have h1 : (β + 1) * b ^ s ≤ t2Of b d k * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
      have h2 : t2Of b d k * b ^ s ≤ k * (d + 1) * b ^ (s - 1) := by
        calc t2Of b d k * b ^ s = (b * t2Of b d k) * b ^ (s - 1) := by rw [h4]; ring
          _ ≤ (k * (d + 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ hb3
          _ = k * (d + 1) * b ^ (s - 1) := by ring
      have h5 : β * b ^ s + e < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      exact lt_of_lt_of_le h5 (le_trans h1 h2)
    have hge2 : d ≤ u / b ^ (s - 1) := (Nat.le_div_iff_mul_le hP).2 hge
    have hlt2' : u / b ^ (s - 1) < d + 1 := (Nat.div_lt_iff_lt_mul hP).2 (by
      have hcomm : (d + 1) * b ^ (s - 1) = b ^ (s - 1) * (d + 1) := by ring
      rw [hcomm] at hlt ⊢
      exact hlt)
    omega

/-- 充分性：同键 ⟹ 同商（paper Theorem 4 sufficiency，行 349–393）。 -/
theorem copKey_suff (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (h : copKey b d M R k r (N % k) (xsOf b d M (N / k)) =
      copKey b d M R k r (N' % k) (xsOf b d M (N' / k))) :
    qDD b d M R k r N = qDD b d M R k r N' := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have key : ∀ (A B : ℕ), copKey b d M R k r (A % k) (xsOf b d M (A / k)) =
      copKey b d M R k r (B % k) (xsOf b d M (B / k)) → ∀ w, w ∈ qDD b d M R k r A → w ∈ qDD b d M R k r B := by
    intro A B h w hw
    have hβ : (A % k) = (B % k) := by
      have e := congrArg Prod.fst h
      simp only [copKey] at e
      split_ifs at e
      all_goals simp only [] at e
      all_goals exact e
    have hβlt : A % k < k := Nat.mod_lt _ hkpos
    rw [accept_of_coord b d M R k r A (by omega) hd1 hkpos w] at hw
    rw [hβ] at hw
    rw [accept_of_coord b d M R k r B (by omega) hd1 hkpos w]
    obtain ⟨h1, h2⟩ := hw
    refine ⟨h1, ?_⟩
    have hacc := h2
    by_cases hfull : isFull b d k (A % k)
    · rcases hfull with ht1 | ⟨ht2k, ht2⟩
      · have hcnt : (xsOf b d M (A / k)).2.2 = (xsOf b d M (B / k)).2.2 := by
          have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
          have ht' : (B % k) = t1Of b d k := by rw [← hβ]; exact ht1
          simp only [copKey, ht1, ht', ↓reduceIte] at e1
          simp [xsOf_cnt_eq, xsOf_last_eq] at e1 ⊢
          exact e1
        have hlast : (xsOf b d M (A / k)).2.1 = (xsOf b d M (B / k)).2.1 := by
          have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have ht' : (B % k) = t1Of b d k := by rw [← hβ]; exact ht1
          simp only [copKey, ht1, ht', ↓reduceIte] at e2
          simp [xsOf_cnt_eq, xsOf_last_eq] at e2 ⊢
          exact e2
        rw [hcnt, hlast] at hacc
        exact hacc
      · have hcnt : (xsOf b d M (A / k)).2.2 = (xsOf b d M (B / k)).2.2 := by
          have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
          have ht' : (B % k) = t2Of b d k := by rw [← hβ]; exact ht2
          by_cases h1eq : (A % k) = t1Of b d k
          · have h1eq' : (B % k) = t1Of b d k := by rw [← hβ]; exact h1eq
            simp only [copKey, h1eq, h1eq', ↓reduceIte] at e1
            simp [xsOf_cnt_eq, xsOf_last_eq] at e1 ⊢
            exact e1
          · have h1eq' : ¬ ((B % k) = t1Of b d k) := by rw [← hβ]; exact h1eq
            have ht2' : (B % k) = t2Of b d k := ht'
            simp only [copKey, h1eq, h1eq', ht2, ht2', ht2k, ↓reduceIte, and_true] at e1
            simp [xsOf_cnt_eq, xsOf_last_eq] at e1 ⊢
            exact e1
        have hlast : (xsOf b d M (A / k)).2.1 = (xsOf b d M (B / k)).2.1 := by
          have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have ht' : (B % k) = t2Of b d k := by rw [← hβ]; exact ht2
          by_cases h1eq : (A % k) = t1Of b d k
          · have h1eq' : (B % k) = t1Of b d k := by rw [← hβ]; exact h1eq
            simp only [copKey, h1eq, h1eq', ↓reduceIte] at e2
            simp [xsOf_cnt_eq, xsOf_last_eq] at e2 ⊢
            exact e2
          · have h1eq' : ¬ ((B % k) = t1Of b d k) := by rw [← hβ]; exact h1eq
            have ht2' : (B % k) = t2Of b d k := ht'
            simp only [copKey, h1eq, h1eq', ht2, ht2', ht2k, ↓reduceIte, and_true] at e2
            simp [xsOf_cnt_eq, xsOf_last_eq] at e2 ⊢
            exact e2
        rw [hcnt, hlast] at hacc
        exact hacc
    · have heff : effCnt b d M k (A % k) (xsOf b d M (A / k)) =
          effCnt b d M k (B % k) (xsOf b d M (B / k)) := by
        have e := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        by_cases hcond : (A % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k
        · have hcond' : (B % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k := by rw [← hβ]; exact hcond
          have hnot1 : ¬ ((A % k) = t1Of b d k) := fun hh => hfull (Or.inl hh)
          have hnot1' : ¬ ((B % k) = t1Of b d k) := fun hh => hfull (Or.inl (by rw [← hβ] at hh; exact hh))
          have hnot2 : ¬ (t2Of b d k < k ∧ (A % k) = t2Of b d k) := fun hh => hfull (Or.inr hh)
          have hnot2' : ¬ (t2Of b d k < k ∧ (B % k) = t2Of b d k) := fun hh => hfull (Or.inr ⟨hh.1, by exact hβ.trans hh.2⟩)
          simp only [copKey, hnot1, hnot2, hnot1', hnot2', hcond, hcond', ↓reduceIte] at e
          rw [hcond.1, hcond'.1]
          have hrn1 : ¬ (r = t1Of b d k) := by omega
          have hrn2 : ¬ (t2Of b d k < k ∧ r = t2Of b d k) := by omega
          simp only [hrn1, hrn2, ↓reduceIte, and_true] at e
          exact e
        · have hcond' : ¬ ((B % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k) := by
            rw [← hβ]; exact hcond
          have hnot1 : ¬ ((A % k) = t1Of b d k) := fun hh => hfull (Or.inl hh)
          have hnot1' : ¬ ((B % k) = t1Of b d k) := fun hh => hfull (Or.inl (by rw [← hβ] at hh; exact hh))
          have hnot2 : ¬ (t2Of b d k < k ∧ (A % k) = t2Of b d k) := fun hh => hfull (Or.inr hh)
          have hnot2' : ¬ (t2Of b d k < k ∧ (B % k) = t2Of b d k) := fun hh => hfull (Or.inr ⟨hh.1, by exact hβ.trans hh.2⟩)
          simp only [copKey, hnot1, hnot2, hnot1', hnot2', hcond, hcond', ↓reduceIte] at e
          rw [hβ] at e ⊢
          exact e
      have haccbit : accBit R r (A % k) (xsOf b d M (A / k)) =
          accBit R r (B % k) (xsOf b d M (B / k)) := by
        by_cases hcond : (A % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k
        · have e := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have hcond' : (B % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k := by rw [← hβ]; exact hcond
          have hnot1 : ¬ ((A % k) = t1Of b d k) := fun hh => hfull (Or.inl hh)
          have hnot1' : ¬ ((B % k) = t1Of b d k) := fun hh => hfull (Or.inl (by rw [← hβ] at hh; exact hh))
          have hnot2 : ¬ (t2Of b d k < k ∧ (A % k) = t2Of b d k) := fun hh => hfull (Or.inr hh)
          have hnot2' : ¬ (t2Of b d k < k ∧ (B % k) = t2Of b d k) := fun hh => hfull (Or.inr ⟨hh.1, by exact hβ.trans hh.2⟩)
          simp only [copKey, hnot1, hnot2, hnot1', hnot2', hcond, hcond', ↓reduceIte] at e
          rw [hcond.1, hcond'.1]
          have hrn1 : ¬ (r = t1Of b d k) := by omega
          have hrn2 : ¬ (t2Of b d k < k ∧ r = t2Of b d k) := by omega
          simp only [hrn1, hrn2, ↓reduceIte, and_true] at e
          exact e
        · by_cases hβr : (A % k) = r
          · have hδ : ¬ (t1Of b d k < (A % k) ∧ (A % k) < t2Of b d k) := by
              intro hh
              exact hcond ⟨hβr, by rw [hβr] at hh; exact hh.1, by rw [hβr] at hh; exact hh.2⟩
            have hcnt : (xsOf b d M (A / k)).2.2 = (xsOf b d M (B / k)).2.2 := by
              have e := heff
              have hδ' : ¬ (t1Of b d k < (B % k) ∧ (B % k) < t2Of b d k) := by rw [← hβ]; exact hδ
              rw [effCnt_xsOf, effCnt_xsOf, if_neg hδ, if_neg hδ'] at e
              simp only [Nat.mul_zero, Nat.add_zero] at e
              rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b d M _ hM0),
                Nat.mod_eq_of_lt (xsOf_cnt_lt b d M _ hM0)] at e
              exact e
            rw [accBit_xsOf, accBit_xsOf]
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            simp [hβr, hβ'r, hcnt]
          · have hβ'r : (B % k) ≠ r := by rw [← hβ]; exact hβr
            rw [accBit_xsOf, accBit_xsOf]
            simp [hβr, hβ'r]
      by_cases hl0 : w.length = 0
      · have hval0 : val b w = 0 := by
          have hlt : val b w < b ^ w.length := val_lt_base_pow_length (by omega) w
          rw [hl0] at hlt
          simp at hlt
          omega
        rw [hl0, hval0] at hacc ⊢
        simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_div] at hacc ⊢
        have hdiv0 : (B % k) / k = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ hkpos)
        have hdig0 : (B % k / k / b ^ (0 - 1)) % b = 0 := by simp [hdiv0]
        have hneA : ¬ ((B % k / k / b ^ (0 - 1)) % b = d ∧
            (xsOf b d M (A / k)).2.1 = 1) := by
          intro hc
          have h1c := hc.1
          rw [hdig0] at h1c
          omega
        have hneB : ¬ ((B % k / k / b ^ (0 - 1)) % b = d ∧
            (xsOf b d M (B / k)).2.1 = 1) := by
          intro hc
          have h1c := hc.1
          rw [hdig0] at h1c
          omega
        rw [if_neg hneA] at hacc
        rw [if_neg hneB]
        rw [hdiv0] at hacc ⊢
        simp only [occDD_zero, Nat.add_zero] at hacc ⊢
        by_cases hmid : t1Of b d k < (A % k) ∧ (A % k) < t2Of b d k
        · by_cases hβr : (A % k) = r
          · have hcond : (A % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k :=
              ⟨hβr, by rw [← hβr]; exact hmid.1, by rw [← hβr]; exact hmid.2⟩
            have eacc := haccbit
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            rw [accBit_xsOf, accBit_xsOf, hβr, hβ'r] at eacc
            simp only [true_and] at eacc
            by_cases hc1 : (xsOf b d M (A / k)).2.2 = R
            · have hc2 : (xsOf b d M (B / k)).2.2 = R := by
                by_contra hc2
                rw [if_pos hc1, if_neg hc2] at eacc
                norm_num at eacc
              rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b d M _ hM0), hc2]
            · exfalso
              apply hc1
              have hccA : (xsOf b d M (A / k)).2.2 % M = R := hacc
              rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b d M _ hM0)] at hccA
              exact hccA
          · exfalso
            rw [hl0, hval0] at h1
            simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.mod_mod] at h1
            exact hβr (hβ.trans h1)
        · have eeff := heff
          have hmid' : ¬ (t1Of b d k < (B % k) ∧ (B % k) < t2Of b d k) := by rw [← hβ]; exact hmid
          rw [effCnt_xsOf, effCnt_xsOf, if_neg hmid, if_neg hmid'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff ⊢
          rw [eeff] at hacc
          exact hacc
      · have hspos : 0 < w.length := Nat.pos_of_ne_zero hl0
        have he : val b w < b ^ w.length := val_lt_base_pow_length (by omega) w
        have hdigit := digit_eq_d_iff b d k (B % k) w.length (val b w) hb hd1 hd hk
          (hβ ▸ hβlt) hspos he (by rw [← hβ]; exact hfull)
        have hdigiff : (((B % k) * b ^ w.length + val b w) / k /
            b ^ (w.length - 1)) % b = d ↔
            t1Of b d k < (B % k) ∧ (B % k) < t2Of b d k := hdigit
        by_cases hmid : t1Of b d k < (A % k) ∧ (A % k) < t2Of b d k
        · have hmid' : t1Of b d k < (B % k) ∧ (B % k) < t2Of b d k := hβ ▸ hmid
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = d := hdigiff.2 hmid'
          have hdigA : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = d := hdig
          have hbnd : ∀ q : ℕ,
              (if (((B % k) * b ^ w.length + val b w) / k / b ^ (w.length - 1)) % b = d ∧
                  (xsOf b d M q).2.1 = 1 then 1 else 0) =
                (xsOf b d M q).2.1 := by
            intro q
            have hlt2 : (xsOf b d M q).2.1 < 2 := xsOf_last_lt b d M q
            by_cases hk1 : (xsOf b d M q).2.1 = 1
            · rw [if_pos ⟨hdigA, hk1⟩, hk1]
            · have h0 : (xsOf b d M q).2.1 = 0 := by omega
              rw [if_neg (by simp [h0]), h0]
          rw [hbnd (A / k)] at hacc
          rw [hbnd (B / k)]
          have eeff := heff
          rw [effCnt_xsOf, effCnt_xsOf, if_pos hmid, if_pos hmid'] at eeff
          simp only [Nat.mul_one] at eeff
          have hswap1 : ((xsOf b d M (A / k)).2.2 +
              occDD b d (((B % k) * b ^ w.length + val b w) / k) + (xsOf b d M (A / k)).2.1) =
              ((xsOf b d M (A / k)).2.2 + (xsOf b d M (A / k)).2.1) +
                occDD b d (((B % k) * b ^ w.length + val b w) / k) := by ring
          have hswap2 : ((xsOf b d M (B / k)).2.2 +
              occDD b d (((B % k) * b ^ w.length + val b w) / k) + (xsOf b d M (B / k)).2.1) =
              ((xsOf b d M (B / k)).2.2 + (xsOf b d M (B / k)).2.1) +
                occDD b d (((B % k) * b ^ w.length + val b w) / k) := by ring
          rw [hswap1] at hacc
          rw [hswap2]
          have hmodeq : ((xsOf b d M (A / k)).2.2 + (xsOf b d M (A / k)).2.1) ≡
              ((xsOf b d M (B / k)).2.2 + (xsOf b d M (B / k)).2.1) [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occDD b d (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
        · have hmid' : ¬ (t1Of b d k < (B % k) ∧ (B % k) < t2Of b d k) := by rw [← hβ]; exact hmid
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b ≠ d := fun hc => hmid' (hdigiff.1 hc)
          have hneA : ¬ ((((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = d ∧ (xsOf b d M (A / k)).2.1 = 1) :=
            fun hc => hdig hc.1
          have hneB : ¬ ((((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = d ∧ (xsOf b d M (B / k)).2.1 = 1) :=
            fun hc => hdig hc.1
          rw [if_neg hneA] at hacc
          rw [if_neg hneB]
          simp only [Nat.add_zero] at hacc ⊢
          have eeff := heff
          rw [effCnt_xsOf, effCnt_xsOf, if_neg hmid, if_neg hmid'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff
          have hmodeq : (xsOf b d M (A / k)).2.2 ≡ (xsOf b d M (B / k)).2.2 [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occDD b d (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
  ext w
  constructor
  · intro hw
    exact key N N' h w hw
  · intro hw
    exact key N' N h.symm w hw

/-- 对齐块拼接（paper Lemma 3 的对齐块形）：`w < b^(P-1)` 时第 `P-1` 位数位为 0，
边界项消失（`d ≥ 1`），`occDD b d (A*b^P+w) = occDD b d A + occDD b d w`。 -/
lemma occDD_aligned (b d A w P : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hA : 0 < A)
    (hw : w < b ^ (P - 1)) (hP : 0 < P) :
    occDD b d (A * b ^ P + w) = occDD b d A + occDD b d w := by
  have hwP : w < b ^ P := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))
  have hdig : (w / b ^ (P - 1)) % b = 0 := by
    have h1 : w / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hw
    rw [h1]; simp
  have h := occDD_block b d A w P hb hd1 hA hwP hP
  rw [hdig] at h
  have hneg : ¬((0:ℕ) = d ∧ A % b = d) := by omega
  rw [if_neg hneg] at h
  omega

lemma window_occDD (b d M lo y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hM : 0 < M) (hy : y < M) :
    ∃ w, lo ≤ w ∧ w < lo + 2 * b ^ (4 * M + 4) ∧ occDD b d w % M = y := by
  set P := 4 * M + 4 with hPdef
  have hP : 0 < P := by omega
  obtain ⟨A, hA1, hA2⟩ := exists_block lo (b ^ P) (pow_pos (by omega) P)
  have hA1' : lo ≤ A * b ^ P := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * b ^ P < lo + b ^ P := by rw [Nat.mul_comm]; exact hA2
  by_cases hA0 : A = 0
  · obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (t) % M = y := ⟨y, hy, Nat.mod_eq_of_lt hy⟩
    have hBlt : Ffam b d t < b ^ P := by
      have h1 := Ffam_lt b d t (by omega) hd
      have h2 : 4 * t ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hBlt2 : Ffam b d t < b ^ (P - 1) := by
      have h1 := Ffam_lt b d t (by omega) hd
      have h2 : 4 * t ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hlo : lo < b ^ P := by
      have h2 : b ^ P * A < lo + b ^ P := hA2
      subst hA0
      simp only [mul_zero] at h2
      omega
    refine ⟨b ^ P + Ffam b d t, by omega, ?_, ?_⟩
    · have h3 : b ^ P + Ffam b d t < lo + 2 * b ^ P := by omega
      exact h3
    · have hblock : occDD b d (1 * b ^ P + Ffam b d t) =
          occDD b d (Ffam b d t) + occDD b d 1 +
            (if (Ffam b d t / b ^ (P - 1)) % b = d ∧ (1 : ℕ) % b = d then 1 else 0) :=
        occDD_block b d 1 (Ffam b d t) P (by omega) hd1 (by norm_num) hBlt hP
      have htop : (Ffam b d t / b ^ (P - 1)) % b = 0 := by
        have h1 : Ffam b d t / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hBlt2
        rw [h1]; simp
      have hneg : ¬ ((Ffam b d t / b ^ (P - 1)) % b = d ∧ (1 : ℕ) % b = d) := by
        rw [htop]; omega
      rw [show (b : ℕ) ^ P + Ffam b d t = 1 * b ^ P + Ffam b d t by ring, hblock,
        if_neg hneg, occDD_Ffam b d t (by omega) hd1 hd]
      have h1occ : occDD b d 1 = 0 := occDD_of_lt b d 1 (by omega) (by omega)
      rw [h1occ]
      simp [htEq]
  · have hApos : 0 < A := Nat.pos_of_ne_zero hA0
    obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (occDD b d A + t) % M = y := by
      by_cases hle : occDD b d A % M ≤ y
      · refine ⟨y - occDD b d A % M, by omega, ?_⟩
        have h1 : (occDD b d A + (y - occDD b d A % M)) % M = y := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - occDD b d A % M < M)]
          have h2 : occDD b d A % M + (y - occDD b d A % M) = y := by omega
          rw [h2]; exact Nat.mod_eq_of_lt hy
        exact h1
      · refine ⟨y + M - occDD b d A % M, by omega, ?_⟩
        have h1 : (occDD b d A + (y + M - occDD b d A % M)) % M = y := by
          have h2 : (occDD b d A + (y + M - occDD b d A % M)) % M = (y + M) % M := by
            have h3 : occDD b d A + (y + M - occDD b d A % M) =
                (occDD b d A % M + (y + M - occDD b d A % M)) + M * (occDD b d A / M) := by
              have hdm := Nat.div_add_mod (occDD b d A) M
              omega
            rw [h3]
            have hmodlt : occDD b d A % M < M := Nat.mod_lt _ hM
            have h4 : occDD b d A % M + (y + M - occDD b d A % M) = y + M := by omega
            rw [h4, Nat.add_mul_mod_self_left]
          rw [h2, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hy
        exact h1
    have hBlt : Ffam b d t < b ^ P := by
      have h1 := Ffam_lt b d t (by omega) hd
      have h2 : 4 * t ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hBlt2 : Ffam b d t < b ^ (P - 1) := by
      have h1 := Ffam_lt b d t (by omega) hd
      have h2 : 4 * t ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    refine ⟨A * b ^ P + Ffam b d t, by omega, ?_, ?_⟩
    · have h3 : A * b ^ P + Ffam b d t < lo + b ^ P + b ^ P := by omega
      have h4 : lo + 2 * b ^ P = lo + b ^ P + b ^ P := by ring
      rw [h4]; exact h3
    · rw [occDD_block b d A (Ffam b d t) P (by omega) hd1 hApos hBlt hP]
      have htop : (Ffam b d t / b ^ (P - 1)) % b = 0 := by
        have h1 : Ffam b d t / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hBlt2
        rw [h1]; simp
      rw [if_neg (by rw [htop]; omega), occDD_Ffam b d t (by omega) hd1 hd]
      simp only [add_zero]
      rw [Nat.add_comm]
      exact htEq

lemma hitting_coreDD (b d k r β y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hkpos : 0 < k) (hβ : β < k)
    (hr : r < k) (M : ℕ) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDD b d ((β * b ^ s + u) / k) % M = y ∧
      k + 1 ≤ s := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * (k * b ^ P) + 2 * k with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ s := ⟨_, rfl⟩
  have hsB : s < B := by
    rw [hB]
    exact Nat.lt_pow_self (by omega)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * B) k hkpos
  obtain ⟨w, hw1, hw2, hwchi⟩ := window_occDD b d M lo y hb hd1 hd hM0 hy
  have hkd : k * lo ≤ k * w := Nat.mul_le_mul_left k hw1
  have hkd1 : k * (w + 1) ≤ k * lo + 2 * (k * b ^ P) := by
    have hw2' : w < lo + 2 * b ^ P := hw2
    have hw1' : w + 1 ≤ lo + 2 * b ^ P := by omega
    have h := Nat.mul_le_mul_left k hw1'
    have e : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
    rw [e] at h
    exact h
  have hkd2 : k * (w + 1) = k * w + k := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = k * w + r - β * B := ⟨_, rfl⟩
  have hβB : β * B ≤ k * w + r := by omega
  have hsum : β * B + u = k * w + r := by omega
  have hu' : u < B := by omega
  refine ⟨s, u, by rw [← hB]; exact hu', ?_, ?_, by omega⟩
  · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
    exact hwchi

lemma mem_cons_bDD (b d M R m r N e : ℕ) (hb : 3 ≤ b) (hm : 0 < m) (he : e < b)
    (w : List (Fin b)) :
    (⟨e, he⟩ : Fin b) :: w ∈ qDD b d M R m r N ↔ w ∈ qDD b d M R m r (N * b + e) := by
  have hlen : ((⟨e, he⟩ : Fin b) :: w).length = w.length + 1 := by simp
  have hval : val b ((⟨e, he⟩ : Fin b) :: w) = e * b ^ w.length + val b w := by
    have h := val_append b [(⟨e, he⟩ : Fin b)] w
    have hval1 : val b [(⟨e, he⟩ : Fin b)] = e := by simp [val]
    rw [hval1] at h
    simpa [List.cons_append] using h
  rw [mem_qDD_iff, mem_qDD_iff, hlen, hval]
  have heq : N * b ^ (w.length + 1) + (e * b ^ w.length + val b w) =
      (N * b + e) * b ^ w.length + val b w := by
    rw [pow_succ]; ring
  rw [heq]

lemma eq_of_mod_eq_kDD (b k u j j' r : ℕ) (hkpos : 0 < k) (hk : Nat.Coprime k b)
    (hj : j < k) (hj' : j' < k) (s : ℕ)
    (h1 : (j * b ^ s + u) % k = r) (h2 : (j' * b ^ s + u) % k = r) : j = j' := by
  have h3 : j * b ^ s + u ≡ j' * b ^ s + u [MOD k] := h1.trans h2.symm
  have h4 : j * b ^ s ≡ j' * b ^ s [MOD k] := Nat.ModEq.add_right_cancel' u h3
  have h5 : b ^ s * j ≡ b ^ s * j' [MOD k] := by
    rw [Nat.mul_comm (b ^ s) j, Nat.mul_comm (b ^ s) j']; exact h4
  have hcop : Nat.Coprime k (b ^ s) := hk.pow_right s
  have h6 : j ≡ j' [MOD k] := Nat.ModEq.cancel_left_of_coprime hcop h5
  unfold Nat.ModEq at h6
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h6

lemma exists_yv_addDD (c R M : ℕ) (hM : 0 < M) (hR : R < M) :
    ∃ yv, yv < M ∧ (c + yv) % M = R := by
  have hcm : c % M < M := Nat.mod_lt _ hM
  by_cases hle : c % M ≤ R
  · refine ⟨R - c % M, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : R - c % M < M)]
    have h2 : c % M + (R - c % M) = R := by omega
    rw [h2]; exact Nat.mod_eq_of_lt hR
  · refine ⟨R + M - c % M, by omega, ?_⟩
    have h1 : (c + (R + M - c % M)) % M = R := by
      have hdm := Nat.div_add_mod c M
      rw [show c + (R + M - c % M) = (c % M + (R + M - c % M)) + M * (c / M) by omega]
      rw [Nat.add_mul_mod_self_left]
      have h2 : (c % M + (R + M - c % M)) % M = R := by
        rw [show c % M + (R + M - c % M) = R + M by omega,
          Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hR
      exact h2
    exact h1

/-- 全层 t1 支的一个 `κ=d` 数字：`e0=δ1`（paper 行 471）。 -/
lemma exists_carry_d_t1 (b d k : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) :
    ∃ e0, e0 < b ∧ (b * t1Of b d k + e0) / k = d ∧
      b * t1Of b d k + e0 = k * d := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, -, -⟩ := t1t2_bounds b d k hb hd1 hd hk
  obtain ⟨-, hδ2⟩ := delta1_pos b d k hb hd1 hd hk
  have ht1k : t1Of b d k < k := t1_lt_k b d k hd1 hd hk hb
  refine ⟨k * d - b * t1Of b d k, hδ2, ?_, by omega⟩
  rw [carry_eq_d_iff b d k (t1Of b d k) _ ht1k hδ2 hkpos]
  have hkk : k * (d + 1) = k * d + k := by ring
  constructor <;> omega

/-- 全层 t2 支（`t1<t2<k`）的一个 `κ=d` 数字：`e0=0`（paper 行 471–480）。 -/
lemma carry_d_t2_zero (b d k : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (h12 : t1Of b d k < t2Of b d k) (h2k : t2Of b d k < k) :
    (b * t2Of b d k + 0) / k = d := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := t1t2_bounds b d k hb hd1 hd hk
  obtain ⟨-, -, hδ2ge⟩ := delta2_bounds b d k hb hd1 hd hk
  have hδ2 : 1 ≤ k * (d + 1) - b * t2Of b d k := hδ2ge h2k
  rw [carry_eq_d_iff b d k (t2Of b d k) 0 h2k (by omega) hkpos]
  have hlow : k * d ≤ b * t2Of b d k := by
    have h10 : t1Of b d k + 1 ≤ t2Of b d k := by omega
    have h11 : b * (t1Of b d k + 1) ≤ b * t2Of b d k :=
      Nat.mul_le_mul_left b h10
    omega
  constructor <;> omega

/-- 全层 ε=0 区 hitting（paper hitting (iv)(v)(vi) 的 ε=0 部）：
对 `β=t1` 取首位 `<d` 的 u，对 `β=t2`（第二全层）取首位 `>d` 的 u，
仍可达任意 occ 余数（对齐块取在该区内，`s` 充分大）。 -/
lemma hitting_fullDD (b d k r β y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hβ : β < k) (hr : r < k) (M : ℕ) (hM : 2 ≤ M) (hy : y < M)
    (hfull : β = t1Of b d k ∨ (t2Of b d k < k ∧ β = t2Of b d k)) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDD b d ((β * b ^ s + u) / k) % M = y ∧
      k + 1 ≤ s ∧
      (((β * b ^ s + u) / k / b ^ (s - 1)) % b ≠ d) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := t1t2_bounds b d k hb hd1 hd hk
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * (k * b ^ P) + k + r + 2 with hsdef
  have hsge : k + 1 ≤ s := by omega
  have hBpos : 0 < b ^ (s - 1) := by positivity
  have hBbig : k + r + 2 * (k * b ^ P) + 1 ≤ b ^ (s - 1) := by
    have h1 : k + r + 2 * (k * b ^ P) + 1 < b ^ (k + r + 2 * (k * b ^ P) + 1) :=
      Nat.lt_pow_self (by omega)
    have h2 : b ^ (k + r + 2 * (k * b ^ P) + 1) ≤ b ^ (s - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow : b ^ s = b * b ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hβs : β * b ^ s = (b * β) * b ^ (s - 1) := by rw [hpow]; ring
  have hβ1s : (β + 1) * b ^ s = (b * (β + 1)) * b ^ (s - 1) := by rw [hpow]; ring
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * b ^ s) k hkpos
  -- 公共装配：窗口下界 L 满足三条件时，窗口点 w 给出所需 u。
  have hconstruct : ∀ (L : ℕ) (hL1 : β * b ^ s ≤ k * L + r)
      (hL2 : k * (L + 2 * b ^ P) ≤ (β + 1) * b ^ s)
      (hL3 : ∀ w : ℕ, L ≤ w → w < L + 2 * b ^ P → (w / b ^ (s - 1)) % b ≠ d),
      ∃ u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDD b d ((β * b ^ s + u) / k) % M = y ∧
        (((β * b ^ s + u) / k / b ^ (s - 1)) % b ≠ d) := by
    intro L hL1 hL2 hL3
    obtain ⟨w, hw1, hw2, hwchi⟩ := window_occDD b d M L y hb hd1 hd hM0 hy
    have hkd : k * L ≤ k * w := Nat.mul_le_mul_left k hw1
    have hkd1 : k * (w + 1) ≤ k * (L + 2 * b ^ P) := by
      have h1 : w + 1 ≤ L + 2 * b ^ P := Nat.succ_le_of_lt hw2
      exact Nat.mul_le_mul_left k h1
    obtain ⟨u, hu⟩ : ∃ u, u = k * w + r - β * b ^ s := ⟨_, rfl⟩
    have hβB : β * b ^ s ≤ k * w + r := by omega
    have hsum : β * b ^ s + u = k * w + r := by omega
    have hu' : u < b ^ s := by
      have h1 : k * w + r < k * (w + 1) := by
        have e : k * (w + 1) = k * w + k := by ring
        omega
      have h3 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
      omega
    refine ⟨u, hu', ?_, ?_, ?_⟩
    · rw [hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
      exact hwchi
    · rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
      exact hL3 w hw1 hw2
  rcases hfull with hβ1 | ⟨ht2k, hβ2⟩
  · -- t1 支：L = lo，窗口整段在 d·b^(s-1) 之下（δ1 ≥ 1 给出一段 slack）。
    have hδ1 : 1 ≤ k * d - b * β := by
      rw [hβ1]; exact (delta1_pos b d k hb hd1 hd hk).1
    have hL1 : β * b ^ s ≤ k * lo + r := by omega
    have hL2 : k * (lo + 2 * b ^ P) ≤ (β + 1) * b ^ s := by
      have e : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
      have hle : b ^ (s - 1) ≤ b ^ s := Nat.pow_le_pow_right (by omega) (by omega)
      have hβ1eq : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
      omega
    have hup : k * (lo + 2 * b ^ P) < k * d * b ^ (s - 1) := by
      have e : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
      have h1 : (b * β + 1) * b ^ (s - 1) ≤ (k * d) * b ^ (s - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have e2 : (k * d) * b ^ (s - 1) = k * d * b ^ (s - 1) := by ring
      have e3 : (b * β + 1) * b ^ (s - 1) = (b * β) * b ^ (s - 1) + b ^ (s - 1) := by ring
      omega
    have hL3 : ∀ w : ℕ, lo ≤ w → w < lo + 2 * b ^ P → (w / b ^ (s - 1)) % b ≠ d := by
      intro w hw1 hw2
      have hwlt : w < d * b ^ (s - 1) := by
        by_contra hcon
        push_neg at hcon
        have h1 : k * (d * b ^ (s - 1)) ≤ k * w := Nat.mul_le_mul_left k hcon
        have h2 : k * w < k * (lo + 2 * b ^ P) := (Nat.mul_lt_mul_left hkpos).2 hw2
        have e : k * (d * b ^ (s - 1)) = k * d * b ^ (s - 1) := by ring
        omega
      have hdivlt : w / b ^ (s - 1) < d := by
        rw [Nat.div_lt_iff_lt_mul hBpos]
        have e : b ^ (s - 1) * d = d * b ^ (s - 1) := by ring
        omega
      rw [Nat.mod_eq_of_lt (by omega : w / b ^ (s - 1) < b)]
      omega
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hconstruct lo hL1 hL2 hL3
    exact ⟨s, u, hu1, hu2, hu3, hsge, hu4⟩
  · -- t2 支：L = (d+1)·b^(s-1)，窗口首位恰 d+1（δ2 ∈ [1,b) 保证上下界）。
    have hδ2ge : 1 ≤ k * (d + 1) - b * β := by
      rw [hβ2]; exact (delta2_bounds b d k hb hd1 hd hk).2.2 ht2k
    have hδ2lt : k * (d + 1) - b * β < b := by
      rw [hβ2]; exact (delta2_bounds b d k hb hd1 hd hk).2.1
    set L := (d + 1) * b ^ (s - 1) with hLdef
    have hL1 : β * b ^ s ≤ k * L + r := by
      have h1 : (b * β + 1) * b ^ (s - 1) ≤ (k * (d + 1)) * b ^ (s - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have e1 : k * L = (k * (d + 1)) * b ^ (s - 1) := by rw [hLdef]; ring
      have e2 : (b * β + 1) * b ^ (s - 1) = β * b ^ s + b ^ (s - 1) := by
        rw [hβs]; ring
      omega
    have hL2 : k * (L + 2 * b ^ P) ≤ (β + 1) * b ^ s := by
      have hle0 : k * (d + 1) + 1 ≤ b * (β + 1) := by
        have h1 : b * β + 1 ≤ k * (d + 1) := by omega
        have e : b * (β + 1) = b * β + b := by ring
        have h2 : b * β + b ≤ b * (β + 1) := by omega
        have h3 : 1 ≤ b := by omega
        omega
      have h1 : (k * (d + 1) + 1) * b ^ (s - 1) ≤ (b * (β + 1)) * b ^ (s - 1) :=
        Nat.mul_le_mul_right _ hle0
      have e1 : k * (L + 2 * b ^ P) = (k * (d + 1)) * b ^ (s - 1) + 2 * (k * b ^ P) := by
        rw [hLdef]; ring
      have e2 : (k * (d + 1) + 1) * b ^ (s - 1) =
          (k * (d + 1)) * b ^ (s - 1) + b ^ (s - 1) := by ring
      have h3 : 2 * (k * b ^ P) < b ^ (s - 1) := by omega
      omega
    have hL3 : ∀ w : ℕ, L ≤ w → w < L + 2 * b ^ P → (w / b ^ (s - 1)) % b ≠ d := by
      intro w hw1 hw2
      have hge : (d + 1) * b ^ (s - 1) ≤ w := by rw [hLdef] at hw1; exact hw1
      have hlt : w < (d + 2) * b ^ (s - 1) := by
        have hB2 : 2 * b ^ P ≤ b ^ (s - 1) := by
          have hle : 2 * (k * b ^ P) ≤ b ^ (s - 1) := by omega
          have h1 : 2 * b ^ P ≤ 2 * (k * b ^ P) := by
            have h2 : b ^ P ≤ k * b ^ P := Nat.le_mul_of_pos_left _ hkpos
            have h3 : 2 * b ^ P ≤ 2 * (k * b ^ P) := Nat.mul_le_mul_left 2 h2
            exact h3
          omega
        have hw2l : w < (d + 1) * b ^ (s - 1) + 2 * b ^ P := by
          rw [hLdef] at hw2; omega
        have e : (d + 2) * b ^ (s - 1) = (d + 1) * b ^ (s - 1) + b ^ (s - 1) := by ring
        omega
      have hdiv : w / b ^ (s - 1) = d + 1 := by
        have h1 : d + 1 ≤ w / b ^ (s - 1) := (Nat.le_div_iff_mul_le hBpos).2 hge
        have h2 : w / b ^ (s - 1) < d + 2 := by
          rw [Nat.div_lt_iff_lt_mul hBpos]
          have e : b ^ (s - 1) * (d + 2) = (d + 2) * b ^ (s - 1) := by ring
          omega
        omega
      rw [hdiv]
      by_cases hdb : d + 1 < b
      · rw [Nat.mod_eq_of_lt hdb]; omega
      · have hd1b : d + 1 = b := by omega
        rw [hd1b, Nat.mod_self]; omega
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hconstruct L hL1 hL2 hL3
    exact ⟨s, u, hu1, hu2, hu3, hsge, hu4⟩

lemma necc_same_layer_neDD (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (hβh : ¬isFull b d k (N % k))
    (h : qDD b d M R k r N = qDD b d M R k r N') :
    N % k = N' % k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDD
    ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1 *
      (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreDD b d k r (N % k) yv hb hd1 hd hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hPN : v ∈ qDD b d M R k r N := by
    rw [accept_of_coord b d M R k r N (by omega) hd1 hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hdig := digit_eq_d_iff b d k (N % k) s u hb hd1 hd hk (Nat.mod_lt _ hkpos) (by omega) hu hβh
    have hbnd : (if ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = d ∧
        (xsOf b d M (N / k)).2.1 = 1 then 1 else 0) =
        (xsOf b d M (N / k)).2.1 * (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0) := by
      by_cases hmid : t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k
      · have hdigc : ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = d := hdig.2 hmid
        rw [if_pos hmid]
        by_cases hk1 : (xsOf b d M (N / k)).2.1 = 1
        · rw [if_pos ⟨hdigc, hk1⟩, hk1]
        · have hk0 : (xsOf b d M (N / k)).2.1 = 0 := by
            have hlt : (xsOf b d M (N / k)).2.1 < 2 := xsOf_last_lt b d M _
            omega
          rw [if_neg (by simp [hk0]), hk0]
      · have hdigc : ¬ ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = d :=
          fun hc => hmid (hdig.1 hc)
        rw [if_neg hmid]
        simp [hdigc]
    rw [hbnd]
    have heq : occDD b d (((N % k) * b ^ s + u) / k) =
        M * (occDD b d (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDD b d (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOf b d M (N / k)).2.2 +
        (M * (occDD b d (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOf b d M (N / k)).2.1 * (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0) =
        (((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1 *
          (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) + yv) +
        M * (occDD b d (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  have hPN' : v ∈ qDD b d M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b d M R k r N' (by omega) hd1 hkpos v, hvlen, hvval] at hPN'
  obtain ⟨hmodP, -⟩ := hPN'
  exact eq_of_mod_eq_kDD b k u (N % k) (N' % k) r hkpos hk
    (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) s hmod hmodP

lemma necc_eff_eqDD (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ) (hβh : ¬isFull b d k (N % k))
    (h : qDD b d M R k r N = qDD b d M R k r N') :
    effCnt b d M k (N % k) (xsOf b d M (N / k)) =
      effCnt b d M k (N' % k) (xsOf b d M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hlayer : N % k = N' % k := necc_same_layer_neDD b d M R k r hb hd1 hd hM hR hk hr N N' hβh h
  have hβh' : ¬isFull b d k (N' % k) := by rw [← hlayer]; exact hβh
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDD
    (effCnt b d M k (N % k) (xsOf b d M (N / k))) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreDD b d k r (N % k) yv hb hd1 hd hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hbnd : ∀ (X : ℕ) (hX : ¬isFull b d k (X % k)),
      (if ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = d ∧
          (xsOf b d M (X / k)).2.1 = 1 then 1 else 0) =
        (xsOf b d M (X / k)).2.1 * (if t1Of b d k < (X % k) ∧ (X % k) < t2Of b d k then 1 else 0) := by
    intro X hX
    have hdig := digit_eq_d_iff b d k (X % k) s u hb hd1 hd hk (Nat.mod_lt _ hkpos) (by omega) hu hX
    by_cases hmid : t1Of b d k < (X % k) ∧ (X % k) < t2Of b d k
    · have hdigc : ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = d := hdig.2 hmid
      rw [if_pos hmid]
      by_cases hk1 : (xsOf b d M (X / k)).2.1 = 1
      · rw [if_pos ⟨hdigc, hk1⟩, hk1]
      · have hk0 : (xsOf b d M (X / k)).2.1 = 0 := by
          have hlt : (xsOf b d M (X / k)).2.1 < 2 := xsOf_last_lt b d M _
          omega
        rw [if_neg (by simp [hk0]), hk0]
    · have hdigc : ¬ ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = d :=
        fun hc => hmid (hdig.1 hc)
      rw [if_neg hmid]
      simp [hdigc]
  have hPN : v ∈ qDD b d M R k r N := by
    rw [accept_of_coord b d M R k r N (by omega) hd1 hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    rw [hbnd N hβh]
    have heffN : effCnt b d M k (N % k) (xsOf b d M (N / k)) =
        ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1 *
          (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) % M := effCnt_xsOf b d M k _ _
    have heq : occDD b d (((N % k) * b ^ s + u) / k) =
        M * (occDD b d (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDD b d (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOf b d M (N / k)).2.2 +
        (M * (occDD b d (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOf b d M (N / k)).2.1 * (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0) =
        (((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1 *
          (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) + yv) +
        M * (occDD b d (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    have hmod_eq : (((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1 *
        (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) + yv) % M =
        (((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1 *
        (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) % M + yv) % M := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM]
    rw [hmod_eq, ← heffN]
    exact hyvEq
  have hPN' : v ∈ qDD b d M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b d M R k r N' (by omega) hd1 hkpos v, hvlen, hvval] at hPN'
  obtain ⟨-, h2'⟩ := hPN'
  rw [hbnd N' hβh'] at h2'
  rw [← hlayer] at h2'
  have heffN' : effCnt b d M k (N' % k) (xsOf b d M (N' / k)) =
      ((xsOf b d M (N' / k)).2.2 + (xsOf b d M (N' / k)).2.1 *
        (if t1Of b d k < (N' % k) ∧ (N' % k) < t2Of b d k then 1 else 0)) % M := effCnt_xsOf b d M k _ _
  have heq : occDD b d (((N % k) * b ^ s + u) / k) =
      M * (occDD b d (((N % k) * b ^ s + u) / k) / M) + yv := by
    have hdm := Nat.div_add_mod (occDD b d (((N % k) * b ^ s + u) / k)) M
    rw [hocc] at hdm; omega
  rw [heq] at h2'
  have hδeq : (if t1Of b d k < (N' % k) ∧ (N' % k) < t2Of b d k then 1 else 0) =
      (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0) := by rw [hlayer]
  rw [hδeq] at heffN'
  have hswap : (xsOf b d M (N' / k)).2.2 +
      (M * (occDD b d (((N % k) * b ^ s + u) / k) / M) + yv) +
      (xsOf b d M (N' / k)).2.1 * (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0) =
      (((xsOf b d M (N' / k)).2.2 + (xsOf b d M (N' / k)).2.1 *
        (if t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k then 1 else 0)) + yv) +
      M * (occDD b d (((N % k) * b ^ s + u) / k) / M) := by ring
  rw [hswap, Nat.add_mul_mod_self_left] at h2'
  rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM, ← heffN'] at h2'
  have hA : (effCnt b d M k (N % k) (xsOf b d M (N / k)) + yv) % M = R := hyvEq
  have hB : (effCnt b d M k (N' % k) (xsOf b d M (N' / k)) + yv) % M = R := h2'
  have hmodeq : (effCnt b d M k (N % k) (xsOf b d M (N / k)) + yv) ≡
      (effCnt b d M k (N' % k) (xsOf b d M (N' / k)) + yv) [MOD M] := by
    unfold Nat.ModEq
    rw [hA, hB]
  have hcancel := Nat.ModEq.add_right_cancel' yv hmodeq
  have h1 : (effCnt b d M k (N % k) (xsOf b d M (N / k))) % M =
      (effCnt b d M k (N' % k) (xsOf b d M (N' / k))) % M := hcancel
  have hlt1 : effCnt b d M k (N % k) (xsOf b d M (N / k)) < M := Nat.mod_lt _ hM0
  have hlt2 : effCnt b d M k (N' % k) (xsOf b d M (N' / k)) < M := Nat.mod_lt _ hM0
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1

lemma eq_of_hitting_fullDD (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (A B : ℕ)
    (hAfull : isFull b d k (A % k)) (hAB : qDD b d M R k r A = qDD b d M R k r B) :
    A % k = B % k ∧ (xsOf b d M (A / k)).2.2 = (xsOf b d M (B / k)).2.2 := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hAβ : A % k < k := Nat.mod_lt _ hkpos
  have hBβ : B % k < k := Nat.mod_lt _ hkpos
  -- 边界项恒 0：全层 hitting 首位 ≠ d
  have hstep : ∀ (X : ℕ) (yv : ℕ) (hyvM : yv < M) (hyvEq : ((xsOf b d M (X / k)).2.2 + yv) % M = R) (s u : ℕ)
      (hu : u < b ^ s) (hmod : ((X % k) * b ^ s + u) % k = r)
      (hocc : occDD b d (((X % k) * b ^ s + u) / k) % M = yv)
      (hdig : (((X % k) * b ^ s + u) / k / b ^ (s - 1)) % b ≠ d),
      (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDD b d M R k r X := by
    intro X yv hyvM hyvEq s u hu hmod hocc hdig
    have hvval : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s u) = u :=
      val_wordOfLen (by omega) s u
    have hvlen : (wordOfLen (by omega : (2:ℕ) ≤ b) s u).length = s :=
      wordOfLen_length (by omega) hu
    rw [accept_of_coord b d M R k r X (by omega) hd1 hkpos _]
    rw [hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hne : ¬ ((((X % k) * b ^ s + u) / k / b ^ (s - 1)) % b = d ∧
        (xsOf b d M (X / k)).2.1 = 1) := fun hc => hdig hc.1
    rw [if_neg hne]
    have heq : occDD b d (((X % k) * b ^ s + u) / k) =
        M * (occDD b d (((X % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDD b d (((X % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOf b d M (X / k)).2.2 +
        (M * (occDD b d (((X % k) * b ^ s + u) / k) / M) + yv) + 0 =
        (((xsOf b d M (X / k)).2.2 + yv) +
          M * (occDD b d (((X % k) * b ^ s + u) / k) / M)) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  -- 由 hstep 对 A、B 分别取 hitting 余数，再经 eq_of_mod_eq_kDD 与 ModEq 消去得同层同 cnt。
  -- 取 y 满足 cnt_A + y ≡ R (mod M) 的 hitting 点，A 接受、B 须同余数；再交换 A、B 得同 cnt。
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDD (xsOf b d M (A / k)).2.2 R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge, hdig⟩ := hitting_fullDD b d k r (A % k) yv hb hd1 hd hk
    hAβ hr M hM hyvM hAfull
  have hmem : (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDD b d M R k r A := by
    have h := hstep A yv hyvM hyvEq s u hu hmod hocc hdig
    exact h
  have hmemB : (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDD b d M R k r B := by
    rw [← hAB]; exact hmem
  rw [accept_of_coord b d M R k r B (by omega) hd1 hkpos _] at hmemB
  have hvval : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s u) = u :=
    val_wordOfLen (by omega) s u
  have hvlen : (wordOfLen (by omega : (2:ℕ) ≤ b) s u).length = s :=
    wordOfLen_length (by omega) hu
  rw [hvlen, hvval] at hmemB
  obtain ⟨hmodB, -⟩ := hmemB
  have hlayer : A % k = B % k :=
    eq_of_mod_eq_kDD b k u (A % k) (B % k) r hkpos hk hAβ hBβ s hmod hmodB
  refine ⟨hlayer, ?_⟩
  have hfullB : isFull b d k (B % k) := hlayer ▸ hAfull
  obtain ⟨yv2, hyv2M, hyv2Eq⟩ := exists_yv_addDD (xsOf b d M (B / k)).2.2 R M hM0 hR
  obtain ⟨s2, u2, hu2, hmod2, hocc2, -, hdig2⟩ := hitting_fullDD b d k r (B % k) yv2 hb hd1 hd hk
    hBβ hr M hM hyv2M hfullB
  have hmem2 : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) ∈ qDD b d M R k r B := by
    have h := hstep B yv2 hyv2M hyv2Eq s2 u2 hu2 hmod2 hocc2 hdig2
    exact h
  have hmem2A : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) ∈ qDD b d M R k r A := by
    rw [hAB]; exact hmem2
  rw [accept_of_coord b d M R k r A (by omega) hd1 hkpos _] at hmem2A
  have hvval2 : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) = u2 :=
    val_wordOfLen (by omega) s2 u2
  have hvlen2 : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2).length = s2 :=
    wordOfLen_length (by omega) hu2
  rw [hvlen2, hvval2] at hmem2A
  obtain ⟨hmod2A, haccA⟩ := hmem2A
  have hneA : ¬ ((((A % k) * b ^ s2 + u2) / k / b ^ (s2 - 1)) % b = d ∧
      (xsOf b d M (A / k)).2.1 = 1) := by
    intro hc
    have h3 : (B % k) = A % k := hlayer.symm
    rw [h3] at hdig2
    exact hdig2 hc.1
  rw [if_neg hneA] at haccA
  have heq2 : occDD b d (((A % k) * b ^ s2 + u2) / k) =
      M * (occDD b d (((A % k) * b ^ s2 + u2) / k) / M) + yv2 := by
    have hdm := Nat.div_add_mod (occDD b d (((A % k) * b ^ s2 + u2) / k)) M
    have hocc2A : occDD b d (((A % k) * b ^ s2 + u2) / k) % M = yv2 := by
      have h3 : (A % k) = (B % k) := hlayer
      rw [h3]
      exact hocc2
    rw [hocc2A] at hdm; omega
  rw [heq2] at haccA
  have h3 : (xsOf b d M (A / k)).2.2 +
      (M * (occDD b d (((A % k) * b ^ s2 + u2) / k) / M) + yv2) + 0 =
      ((xsOf b d M (A / k)).2.2 + yv2) +
        M * (occDD b d (((A % k) * b ^ s2 + u2) / k) / M) := by ring
  rw [h3, Nat.add_mul_mod_self_left] at haccA
  have hmodeq : ((xsOf b d M (A / k)).2.2 + yv2) ≡ ((xsOf b d M (B / k)).2.2 + yv2) [MOD M] := by
    unfold Nat.ModEq
    rw [hyv2Eq, haccA]
  have hcancel := Nat.ModEq.add_right_cancel' yv2 hmodeq
  have hlt1 : (xsOf b d M (A / k)).2.2 < M := xsOf_cnt_lt b d M _ hM0
  have hlt2 : (xsOf b d M (B / k)).2.2 < M := xsOf_cnt_lt b d M _ hM0
  have h1 : (xsOf b d M (A / k)).2.2 % M = (xsOf b d M (B / k)).2.2 % M := hcancel
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1

lemma succ_cnt_eq_of_carry (b d M k X e0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hM : 0 < M)
    (hkpos : 0 < k) (he0 : e0 < b)
    (hcarry : (b * (X % k) + e0) / k = d) :
    (xsOf b d M ((X * b + e0) / k)).2.2 =
      ((xsOf b d M (X / k)).2.2 + (xsOf b d M (X / k)).2.1) % M := by
  have hdiv1 : (X * b + e0) / k = (X / k) * b + d := by
    have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
    have e : X * b + e0 = k * ((X / k) * b) + (b * (X % k) + e0) := by
      have h2 : X * b + e0 = (k * (X / k) + X % k) * b + e0 :=
        congrArg (fun x : ℕ => x * b + e0) hdm.symm
      rw [h2]; ring
    rw [e, Nat.mul_add_div hkpos, hcarry]
  have hstate : xsOf b d M ((X * b + e0) / k) =
      feedDigit b d M (xsOf b d M (X / k)) d := by
    rw [hdiv1]
    exact (feedDigit_xsOf b d M (X / k) d (by omega) hd1 hd).symm
  rw [hstate]
  by_cases hst : (xsOf b d M (X / k)).1 = 0
  · have hx : xsOf b d M (X / k) = (0, 0, 0) := by
      by_cases hq0 : X / k = 0
      · rw [hq0]; exact xsOf_zero b d M
      · simp [xsOf, hq0] at hst
    rw [hx]
    have hd0 : d ≠ 0 := by omega
    simp [feedDigit, hd0]
  · have h1 : (feedDigit b d M (xsOf b d M (X / k)) d) =
        (1, 1, ((xsOf b d M (X / k)).2.2 + (xsOf b d M (X / k)).2.1) % M) := by
      simp [feedDigit, hst]
    rw [h1]

lemma succ_layer_of_carry (b d k X e0 : ℕ) (hkpos : 0 < k)
    (hcarry : (b * (X % k) + e0) / k = d) (hβe : b * (X % k) + e0 = k * d) :
    (X * b + e0) % k = 0 := by
  have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
  have e : X * b + e0 = (b * (X % k) + e0) + k * ((X / k) * b) := by
    have h2 : X * b + e0 = (k * (X / k) + X % k) * b + e0 :=
      congrArg (fun x : ℕ => x * b + e0) hdm.symm
    rw [h2]; ring
  rw [e, hβe]
  have hsum : k * d + k * ((X / k) * b) = k * (d + (X / k) * b) := by ring
  rw [hsum]
  exact Nat.mul_mod_right _ _

/-- 必要性：同商 ⟹ 同键（paper Theorem 4 necessity，行 395–482）。
非全层支与全层支均已装配（全层经 `hitting_fullDD` 与后继数字分离）。 -/
theorem copKey_necc (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (h : qDD b d M R k r N = qDD b d M R k r N') :
    copKey b d M R k r (N % k) (xsOf b d M (N / k)) =
      copKey b d M R k r (N' % k) (xsOf b d M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  by_cases hfullN : isFull b d k (N % k)
  · obtain ⟨hlayer, hcnt⟩ := eq_of_hitting_fullDD b d M R k r hb hd1 hd hM hR hk hr N N' hfullN h
    have hfullN' : isFull b d k (N' % k) := hlayer ▸ hfullN
    have hM0 : 0 < M := by omega
    -- 后继数字 e0 使 carry=d、落层 0；cnt'=(cnt+last)%M；新层同商 ⟹ eff 或 cnt 相等。
    have hlast : (xsOf b d M (N / k)).2.1 = (xsOf b d M (N' / k)).2.1 := by
      obtain ⟨e0, he0b, hcarryN⟩ : ∃ e0, e0 < b ∧ (b * (N % k) + e0) / k = d := by
        rcases hfullN with h1 | ⟨h2k, h2⟩
        · have hβ1 : (N % k) = t1Of b d k := h1
          obtain ⟨e0, he0b, hcarry, -⟩ := exists_carry_d_t1 b d k hb hd1 hd hk
          exact ⟨e0, he0b, by rw [hβ1]; exact hcarry⟩
        · have hβ2 : (N % k) = t2Of b d k := h2
          by_cases hteq : t1Of b d k = t2Of b d k
          · have hβ1 : (N % k) = t1Of b d k := by rw [hβ2, ← hteq]
            obtain ⟨e0, he0b, hcarry, -⟩ := exists_carry_d_t1 b d k hb hd1 hd hk
            exact ⟨e0, he0b, by rw [hβ1]; exact hcarry⟩
          · have hht : t1Of b d k < t2Of b d k := by
              have ht1 : t1Of b d k ≤ t2Of b d k := t1_le_t2 b d k
              omega
            exact ⟨0, by omega, by rw [hβ2]; exact carry_d_t2_zero b d k hb hd1 hd hk hht h2k⟩
      have hcarryN' : (b * (N' % k) + e0) / k = d := by rw [← hlayer]; exact hcarryN
      have hlayerNew : (N * b + e0) % k = (N' * b + e0) % k := by
        have hmodX : ∀ X : ℕ, (X * b + e0) % k = (b * (X % k) + e0) % k := by
          intro X
          have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
          have e : X * b + e0 = (b * (X % k) + e0) + k * ((X / k) * b) := by
            have h2 : X * b + e0 = (k * (X / k) + X % k) * b + e0 :=
              congrArg (fun x : ℕ => x * b + e0) hdm.symm
            rw [h2]; ring
          rw [e]
          have hsum : (b * (X % k) + e0) + k * ((X / k) * b) =
              k * ((X / k) * b) + (b * (X % k) + e0) := by ring
          rw [hsum]
          exact Nat.mul_add_mod k ((X / k) * b) (b * (X % k) + e0)
        rw [hmodX N, hmodX N', hlayer]
      have hABsucc : qDD b d M R k r (N * b + e0) = qDD b d M R k r (N' * b + e0) := by
        ext w
        rw [← mem_cons_bDD b d M R k r N e0 hb hkpos he0b w,
          ← mem_cons_bDD b d M R k r N' e0 hb hkpos he0b w, h]
      have hcntN : (xsOf b d M ((N * b + e0) / k)).2.2 =
          ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1) % M :=
        succ_cnt_eq_of_carry b d M k N e0 hb hd1 hd hM0 hkpos he0b hcarryN
      have hcntN' : (xsOf b d M ((N' * b + e0) / k)).2.2 =
          ((xsOf b d M (N' / k)).2.2 + (xsOf b d M (N' / k)).2.1) % M :=
        succ_cnt_eq_of_carry b d M k N' e0 hb hd1 hd hM0 hkpos he0b hcarryN'
      have hlastN1 : (xsOf b d M ((N * b + e0) / k)).2.1 = 1 := by
        have hstate : xsOf b d M ((N * b + e0) / k) =
            feedDigit b d M (xsOf b d M (N / k)) d := by
          have h := coord_step b d M k N e0 (by omega) hd1 hkpos he0b
          have h2 := congrArg Prod.snd h
          simp only [coord] at h2
          rw [hcarryN] at h2
          exact h2
        rw [hstate]
        by_cases hst : (xsOf b d M (N / k)).1 = 0
        · have hx : xsOf b d M (N / k) = (0, 0, 0) := by
            by_cases hq0 : N / k = 0
            · rw [hq0]; exact xsOf_zero b d M
            · simp [xsOf, hq0] at hst
          rw [hx]
          have hd0 : d ≠ 0 := by omega
          simp [feedDigit, hd0]
        · simp [feedDigit, hst]
      have hlastN1' : (xsOf b d M ((N' * b + e0) / k)).2.1 = 1 := by
        have hstate : xsOf b d M ((N' * b + e0) / k) =
            feedDigit b d M (xsOf b d M (N' / k)) d := by
          have h := coord_step b d M k N' e0 (by omega) hd1 hkpos he0b
          have h2 := congrArg Prod.snd h
          simp only [coord] at h2
          rw [hcarryN'] at h2
          exact h2
        rw [hstate]
        by_cases hst : (xsOf b d M (N' / k)).1 = 0
        · have hx : xsOf b d M (N' / k) = (0, 0, 0) := by
            by_cases hq0 : N' / k = 0
            · rw [hq0]; exact xsOf_zero b d M
            · simp [xsOf, hq0] at hst
          rw [hx]
          have hd0 : d ≠ 0 := by omega
          simp [feedDigit, hd0]
        · simp [feedDigit, hst]
      by_cases hnewfull : isFull b d k ((N * b + e0) % k)
      · obtain ⟨-, hcnt2⟩ := eq_of_hitting_fullDD b d M R k r hb hd1 hd hM hR hk hr
          (N * b + e0) (N' * b + e0) hnewfull hABsucc
        rw [hcntN, hcntN'] at hcnt2
        have hkmodeq : ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1) ≡
            ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [← hcnt] at hcnt2
          exact hcnt2
        have hcancel := Nat.ModEq.add_left_cancel' ((xsOf b d M (N / k)).2.2) hkmodeq
        have h1 : (xsOf b d M (N / k)).2.1 % M = (xsOf b d M (N' / k)).2.1 % M := hcancel
        have hlt1' : (xsOf b d M (N / k)).2.1 < M := by
          have h1lt : (xsOf b d M (N / k)).2.1 < 2 := xsOf_last_lt b d M _
          omega
        have hlt2' : (xsOf b d M (N' / k)).2.1 < M := by
          have h2lt : (xsOf b d M (N' / k)).2.1 < 2 := xsOf_last_lt b d M _
          omega
        rw [Nat.mod_eq_of_lt hlt1', Nat.mod_eq_of_lt hlt2'] at h1
        exact h1
      · have heff0 := necc_eff_eqDD b d M R k r hb hd1 hd hM hR hk hr
          (N * b + e0) (N' * b + e0) hnewfull hABsucc
        rw [hlayerNew] at heff0
        rw [effCnt_xsOf, effCnt_xsOf, hcntN, hcntN', hlastN1, hlastN1'] at heff0
        have hkmodeq : ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N / k)).2.1) ≡
            ((xsOf b d M (N / k)).2.2 + (xsOf b d M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [hcnt] at heff0 ⊢
          have hmodeq2 : (((xsOf b d M (N' / k)).2.2 + (xsOf b d M (N / k)).2.1) % M +
              1 * (if t1Of b d k < (N' * b + e0) % k ∧ (N' * b + e0) % k < t2Of b d k then 1 else 0)) ≡
              (((xsOf b d M (N' / k)).2.2 + (xsOf b d M (N' / k)).2.1) % M +
              1 * (if t1Of b d k < (N' * b + e0) % k ∧ (N' * b + e0) % k < t2Of b d k then 1 else 0)) [MOD M] := heff0
          have h2 := Nat.ModEq.add_right_cancel' _ hmodeq2
          unfold Nat.ModEq at h2
          rw [Nat.mod_mod, Nat.mod_mod] at h2
          exact h2
        have hcancel := Nat.ModEq.add_left_cancel' ((xsOf b d M (N / k)).2.2) hkmodeq
        have h1 : (xsOf b d M (N / k)).2.1 % M = (xsOf b d M (N' / k)).2.1 % M := hcancel
        have hlt1' : (xsOf b d M (N / k)).2.1 < M := by
          have h1lt : (xsOf b d M (N / k)).2.1 < 2 := xsOf_last_lt b d M _
          omega
        have hlt2' : (xsOf b d M (N' / k)).2.1 < M := by
          have h2lt : (xsOf b d M (N' / k)).2.1 < 2 := xsOf_last_lt b d M _
          omega
        rw [Nat.mod_eq_of_lt hlt1', Nat.mod_eq_of_lt hlt2'] at h1
        exact h1
    -- 全层键只看 (cnt,last)；同层后键相等。
    unfold copKey
    rcases hfullN with h1 | h2
    · have h1' : (N' % k) = t1Of b d k := by rw [← hlayer]; exact h1
      simp only [h1, h1', ↓reduceIte, xsOf_cnt_eq, xsOf_last_eq]
      rw [hcnt, hlast]
    · have h1b : (N % k) = t2Of b d k := h2.2
      have h1'b : (N' % k) = t2Of b d k := by rw [← hlayer]; exact h1b
      by_cases hteq : t1Of b d k = t2Of b d k
      · have h1t1 : (N % k) = t1Of b d k := by rw [h1b, ← hteq]
        have h1't1 : (N' % k) = t1Of b d k := by rw [h1'b, ← hteq]
        simp only [h1t1, h1't1, ↓reduceIte, xsOf_cnt_eq, xsOf_last_eq]
        rw [hcnt, hlast]
      · have hnot1 : ¬ ((N % k) = t1Of b d k) := by
          intro hh
          rw [h1b] at hh
          exact hteq hh.symm
        have hnot1' : ¬ ((N' % k) = t1Of b d k) := by
          rw [← hlayer]; exact hnot1
        simp only [hnot1, hnot1', ↓reduceIte, xsOf_cnt_eq, xsOf_last_eq]
        rw [if_pos h2, if_pos ⟨h2.1, h1'b⟩, hcnt, hlast, hlayer]
  · have hlayer : N % k = N' % k :=
      necc_same_layer_neDD b d M R k r hb hd1 hd hM hR hk hr N N' hfullN h
    have hfullN' : ¬isFull b d k (N' % k) := by rw [← hlayer]; exact hfullN
    have heffEq : effCnt b d M k (N % k) (xsOf b d M (N / k)) =
        effCnt b d M k (N' % k) (xsOf b d M (N' / k)) :=
      necc_eff_eqDD b d M R k r hb hd1 hd hM hR hk hr N N' hfullN h
    by_cases hcond : (N % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k
    · have hcond' : (N' % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k := by
        rw [← hlayer]; exact hcond
      have hcntN : ∀ q : ℕ, (xsOf b d M q).2.2 = occDD b d q % M := by
        intro q
        by_cases hq : q = 0
        · subst hq
          simp [xsOf_zero, occDD_zero]
        · simp [xsOf, hq]
      have haccEq : accBit R r (N % k) (xsOf b d M (N / k)) =
          accBit R r (N' % k) (xsOf b d M (N' / k)) := by
        rw [accBit_xsOf, accBit_xsOf, hcond.1, hcond'.1]
        by_cases hc1 : (xsOf b d M (N / k)).2.2 = R
        · have hc2 : (xsOf b d M (N' / k)).2.2 = R := by
            have hmem : ([] : List (Fin b)) ∈ qDD b d M R k r N := by
              rw [qDD_nil_mem]
              exact ⟨hcond.1, by rw [← hcntN (N / k)]; exact hc1⟩
            have hmem' : ([] : List (Fin b)) ∈ qDD b d M R k r N' := by rw [← h]; exact hmem
            rw [qDD_nil_mem] at hmem'
            rw [hcntN (N' / k)]
            exact hmem'.2
          rw [if_pos ⟨rfl, hc1⟩, if_pos ⟨rfl, hc2⟩]
        · have hc2 : (xsOf b d M (N' / k)).2.2 ≠ R := by
            intro hc2
            apply hc1
            have hmem' : ([] : List (Fin b)) ∈ qDD b d M R k r N' := by
              rw [qDD_nil_mem]
              exact ⟨hcond'.1, by rw [← hcntN (N' / k)]; exact hc2⟩
            have hmem : ([] : List (Fin b)) ∈ qDD b d M R k r N := by rw [h]; exact hmem'
            rw [qDD_nil_mem] at hmem
            rw [hcntN (N / k)]
            exact hmem.2
          rw [if_neg (fun hh => hc1 hh.2), if_neg (fun hh => hc2 hh.2)]
      have hfull1 : ¬ ((N % k) = t1Of b d k) := by
        intro hh
        exact hfullN (Or.inl hh)
      have hfull1' : ¬ ((N' % k) = t1Of b d k) := by
        intro hh
        exact hfullN' (Or.inl hh)
      have hfull2 : ¬ (t2Of b d k < k ∧ (N % k) = t2Of b d k) := by
        rintro ⟨-, hh⟩
        exact hfullN (Or.inr ⟨by omega, hh⟩)
      have hfull2' : ¬ (t2Of b d k < k ∧ (N' % k) = t2Of b d k) := by
        rintro ⟨-, hh⟩
        exact hfullN' (Or.inr ⟨by omega, hh⟩)
      simp only [copKey, hfull1, hfull1', hfull2, hfull2', ↓reduceIte]
      rw [if_pos hcond, if_pos hcond', heffEq, haccEq, hlayer]
    · have hcond' : ¬ ((N' % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k) := by
        rw [← hlayer]; exact hcond
      have hfull1 : ¬ ((N % k) = t1Of b d k) := by
        intro hh
        exact hfullN (Or.inl hh)
      have hfull1' : ¬ ((N' % k) = t1Of b d k) := by
        intro hh
        exact hfullN' (Or.inl hh)
      have hfull2 : ¬ (t2Of b d k < k ∧ (N % k) = t2Of b d k) := by
        rintro ⟨h1, hh⟩
        exact hfullN (Or.inr ⟨h1, hh⟩)
      have hfull2' : ¬ (t2Of b d k < k ∧ (N' % k) = t2Of b d k) := by
        rintro ⟨h1, hh⟩
        exact hfullN' (Or.inr ⟨h1, hh⟩)
      simp only [copKey, hfull1, hfull1', hfull2, hfull2', ↓reduceIte]
      rw [if_neg hcond, if_neg hcond', heffEq, hlayer]

/-- 可达性：每个键由合法坐标达到（paper Theorem 4 reachability，行 310–316）。 -/
theorem copKey_reachable (b d M R k r β : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hβ : β < k)
    (xs : ℕ × ℕ × ℕ)
    (hxs : xs = (0, 0, 0) ∨ (xs.1 = 1 ∧ xs.2.1 < 2 ∧ xs.2.2 < M)) :
    ∃ N, copKey b d M R k r (N % k) (xsOf b d M (N / k)) = copKey b d M R k r β xs := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨a, b0, c0⟩ := xs
  rcases hxs with h0 | ⟨ha, hb2, hc⟩
  · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b0 = 0 ∧ c0 = 0 := by
      exact ⟨congrArg Prod.fst h0, congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h0,
        congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h0⟩
    refine ⟨β, ?_⟩
    rw [Nat.mod_eq_of_lt hβ, Nat.div_eq_of_lt hβ, xsOf_zero]
  · have ha' : a = 1 := ha
    subst ha'
    obtain ⟨q, hqpos, hq⟩ := exists_q_state b d M hb hd1 hd (by omega) b0 c0 hb2 hc
    refine ⟨β + k * q, ?_⟩
    have hmod : (β + k * q) % k = β := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
    have hdiv : (β + k * q) / k = q := by
      rw [Nat.add_mul_div_left β q hkpos, Nat.div_eq_of_lt hβ, zero_add]
    rw [hmod, hdiv, hq]

/-- 合法坐标集到键的映射。 -/
def copKeyOf (b d M R k r N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  copKey b d M R k r (N % k) (xsOf b d M (N / k))

/-- 层 β 的键 Finset（与 `copKey` 的值集一致，分层定义）。 -/
def layerKeys (b d M R k r β : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if β = t1Of b d k then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if t2Of b d k < k ∧ β = t2Of b d k then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k then
    (Finset.range M).image (fun e : ℕ => (β, e, 0, 0)) ∪
      {(β, R, 1, 0), (β, (R + 1) % M, 1, 0)}
  else
    (Finset.range M).image (fun e : ℕ => (β, e, 0, 0))

lemma layerKeys_card (b d M R k r β : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) :
    (layerKeys b d M R k r β).card =
      if β = t1Of b d k then 2 * M
      else if t2Of b d k < k ∧ β = t2Of b d k then 2 * M
      else if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k then M + 2
      else M := by
  have hM0 : 0 < M := by omega
  have hfullcard : ∀ γ : ℕ, ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      S = (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (γ, p.1, p.2, 0)) →
      S.card = 2 * M := by
    intro γ S hS
    rw [hS, Finset.card_image_of_injective]
    · simp [Finset.card_product]
      ring
    · intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.2.1 hpq.2.2.1
  have haccbcard : ∀ γ : ℕ, ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      S = (Finset.range M).image (fun e : ℕ => (γ, e, 0, 0)) ∪
          {(γ, R, 1, 0), (γ, (R + 1) % M, 1, 0)} →
      S.card = M + 2 := by
    intro γ S hS
    rw [hS]
    have hdisj : Disjoint ((Finset.range M).image (fun e : ℕ => (γ, e, 0, 0)))
        ({(γ, R, 1, 0), (γ, (R + 1) % M, 1, 0)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_image, Finset.mem_range] at hy1
      obtain ⟨e, -, rfl⟩ := hy1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
      rcases hy2 with h | h
      · simp at h
      · simp at h
    rw [Finset.card_union_of_disjoint hdisj]
    have h1 : ((Finset.range M).image (fun e : ℕ => (γ, e, 0, 0))).card = M := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact hab.2.1
    have h2 : ({(γ, R, 1, 0), (γ, (R + 1) % M, 1, 0)} :
        Finset (ℕ × ℕ × ℕ × ℕ)).card = 2 := by
      rw [Finset.card_pair]
      intro hcon
      have h2' : R = (R + 1) % M := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) hcon
      by_cases hR1 : R + 1 < M
      · rw [Nat.mod_eq_of_lt hR1] at h2'
        omega
      · have hRM : R + 1 = M := by omega
        rw [hRM, Nat.mod_self] at h2'
        omega
    rw [h1, h2]
  unfold layerKeys
  by_cases hβt : β = t1Of b d k
  · rw [if_pos hβt, if_pos hβt]
    exact hfullcard _ _ rfl
  · by_cases hfull2 : t2Of b d k < k ∧ β = t2Of b d k
    · rw [if_neg hβt, if_pos hfull2, if_neg hβt, if_pos hfull2]
      exact hfullcard _ _ rfl
    · by_cases hcond : β = r ∧ t1Of b d k < r ∧ r < t2Of b d k
      · rw [if_neg hβt, if_neg hfull2, if_pos hcond,
          if_neg hβt, if_neg hfull2, if_pos hcond]
        exact haccbcard _ _ rfl
      · rw [if_neg hβt, if_neg hfull2, if_neg hcond,
          if_neg hβt, if_neg hfull2, if_neg hcond]
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.2.1

lemma mem_layerKeys_full {b d M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hh : isFull b d k β) :
    y ∈ layerKeys b d M R k r β ↔ y.1 = β ∧ y.2.2.2 = 0 ∧ y.2.1 < M ∧ y.2.2.1 < 2 := by
  unfold layerKeys
  rcases hh with h1 | ⟨h2k, h2⟩
  · rw [if_pos h1]
    constructor
    · intro hy
      obtain ⟨⟨a, b⟩, hmem, hEq⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_product, Finset.mem_range] at hmem
      rw [← hEq]
      exact ⟨rfl, rfl, hmem.1, hmem.2⟩
    · rintro ⟨hy1, h0, h1, h2⟩
      apply Finset.mem_image.2
      refine ⟨(y.2.1, y.2.2.1), ?_, ?_⟩
      · simp [Finset.mem_product, h1, h2]
      · obtain ⟨a, b, c, dd⟩ := y
        simp only [Prod.fst, Prod.snd] at h0 h1 hy1 ⊢
        rw [h0, hy1]
  · by_cases h1eq : β = t1Of b d k
    · rw [if_pos h1eq]
      constructor
      · intro hy
        obtain ⟨⟨a, b⟩, hmem, hEq⟩ := Finset.mem_image.1 hy
        simp only [Finset.mem_product, Finset.mem_range] at hmem
        rw [← hEq]
        exact ⟨rfl, rfl, hmem.1, hmem.2⟩
      · rintro ⟨hy1, h0, h1, h2⟩
        apply Finset.mem_image.2
        refine ⟨(y.2.1, y.2.2.1), ?_, ?_⟩
        · simp [Finset.mem_product, h1, h2]
        · obtain ⟨a, b, c, dd⟩ := y
          simp only [Prod.fst, Prod.snd] at h0 h1 hy1 ⊢
          rw [h0, hy1]
    · rw [if_neg h1eq, if_pos ⟨h2k, h2⟩]
      constructor
      · intro hy
        obtain ⟨⟨a, b⟩, hmem, hEq⟩ := Finset.mem_image.1 hy
        simp only [Finset.mem_product, Finset.mem_range] at hmem
        rw [← hEq]
        exact ⟨rfl, rfl, hmem.1, hmem.2⟩
      · rintro ⟨hy1, h0, h1, h2⟩
        apply Finset.mem_image.2
        refine ⟨(y.2.1, y.2.2.1), ?_, ?_⟩
        · simp [Finset.mem_product, h1, h2]
        · obtain ⟨a, b, c, dd⟩ := y
          simp only [Prod.fst, Prod.snd] at h0 h1 hy1 ⊢
          rw [h0, hy1]

lemma mem_layerKeys_acc {b d M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hnot : ¬isFull b d k β) (hc : β = r ∧ t1Of b d k < r ∧ r < t2Of b d k) :
    y ∈ layerKeys b d M R k r β ↔
      y.1 = β ∧ ((y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0) ∨
      (y.2.2.1 = 1 ∧ (y.2.1 = R ∨ y.2.1 = (R + 1) % M) ∧ y.2.2.2 = 0)) := by
  unfold layerKeys
  have hnot1 : ¬ (β = t1Of b d k) := fun hh => hnot (Or.inl hh)
  have hnot2 : ¬ (t2Of b d k < k ∧ β = t2Of b d k) := fun hh => hnot (Or.inr hh)
  rw [if_neg hnot1, if_neg hnot2, if_pos hc]
  constructor
  · intro hy
    rcases Finset.mem_union.1 hy with hmem | hmem
    · obtain ⟨e, he, hEq⟩ := Finset.mem_image.1 hmem
      have hlt : e < M := Finset.mem_range.1 he
      rw [← hEq]
      exact ⟨rfl, Or.inl ⟨rfl, hlt, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rw [h]
        exact ⟨rfl, Or.inr ⟨rfl, Or.inl rfl, rfl⟩⟩
      · rw [h]
        exact ⟨rfl, Or.inr ⟨rfl, Or.inr rfl, rfl⟩⟩
  · rintro ⟨hy1, (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)⟩
    · apply Finset.mem_union_left
      apply Finset.mem_image.2
      exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, dd⟩ := y; simp_all⟩
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h
      · left
        obtain ⟨a, b, c, dd⟩ := y
        simp_all
      · right
        obtain ⟨a, b, c, dd⟩ := y
        simp_all

lemma mem_layerKeys_else {b d M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hnot : ¬isFull b d k β) (hc : ¬ (β = r ∧ t1Of b d k < r ∧ r < t2Of b d k)) :
    y ∈ layerKeys b d M R k r β ↔ y.1 = β ∧ y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0 := by
  unfold layerKeys
  have hnot1 : ¬ (β = t1Of b d k) := fun hh => hnot (Or.inl hh)
  have hnot2 : ¬ (t2Of b d k < k ∧ β = t2Of b d k) := fun hh => hnot (Or.inr hh)
  rw [if_neg hnot1, if_neg hnot2, if_neg hc]
  constructor
  · intro hy
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.1 hy
    have hlt : e < M := Finset.mem_range.1 he
    rw [← hEq]
    exact ⟨rfl, rfl, hlt, rfl⟩
  · rintro ⟨hy1, h0, h1, h2⟩
    apply Finset.mem_image.2
    exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, dd⟩ := y; simp_all⟩

theorem copKey_card (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) :
    Nat.card (Set.range (copKeyOf b d M R k r)) =
      M * (k + 1) + (if t1Of b d k < t2Of b d k ∧ t2Of b d k < k then M else 0) +
        (if t1Of b d k < r ∧ r < t2Of b d k then 2 else 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have ht1lt : t1Of b d k < k := t1_lt_k b d k hd1 hd hk hb
  have hset : Set.range (copKeyOf b d M R k r) =
      ⋃ β < k, ↑(layerKeys b d M R k r β) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨N, rfl⟩
      refine ⟨N % k, Nat.mod_lt _ hkpos, ?_⟩
      have hxs : xsOf b d M (N / k) = (0, 0, 0) ∨
          ((xsOf b d M (N / k)).1 = 1 ∧ (xsOf b d M (N / k)).2.1 < 2 ∧ (xsOf b d M (N / k)).2.2 < M) := by
        by_cases hq0 : N / k = 0
        · left
          rw [hq0]
          exact xsOf_zero b d M
        · right
          refine ⟨by simp [xsOf, hq0], ?_, ?_⟩
          · have h2 : (xsOf b d M (N / k)).2.1 =
                (if (N / k) % b = d then 1 else 0) := by simp [xsOf, hq0]
            rw [h2]
            by_cases h3 : (N / k) % b = d <;> simp [h3]
          · have h2 : (xsOf b d M (N / k)).2.2 = occDD b d (N / k) % M := by simp [xsOf, hq0]
            rw [h2]
            exact Nat.mod_lt _ hM0
      by_cases hh : isFull b d k (N % k)
      · rw [mem_layerKeys_full hh]
        rcases hh with h1 | ⟨h2k, h2⟩
        · simp only [copKeyOf, copKey, h1, ↓reduceIte]
          rcases hxs with hx | ⟨hs, hk2, hcM⟩
          · rw [hx]
            simp
            exact hM0
          · simp [hs, hcM, hk2]
        · by_cases h1eq : (N % k) = t1Of b d k
          · simp only [copKeyOf, copKey, h1eq, ↓reduceIte]
            rcases hxs with hx | ⟨hs, hk2, hcM⟩
            · rw [hx]
              simp
              exact hM0
            · simp [hs, hcM, hk2]
          · simp only [copKeyOf, copKey, h1eq, h2, h2k, ↓reduceIte, and_true]
            rcases hxs with hx | ⟨hs, hk2, hcM⟩
            · rw [hx]
              simp
              exact hM0
            · simp [hs, hcM, hk2]
      · by_cases hcond : (N % k) = r ∧ t1Of b d k < r ∧ r < t2Of b d k
        · rw [mem_layerKeys_acc hh hcond]
          have hnot1 : ¬ ((N % k) = t1Of b d k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (t2Of b d k < k ∧ (N % k) = t2Of b d k) := fun h1 => hh (Or.inr h1)
          have hrn1 : ¬ (r = t1Of b d k) := by omega
          have hrn2 : ¬ (t2Of b d k < k ∧ r = t2Of b d k) := by omega
          simp [copKeyOf, copKey, hnot1, hnot2, hcond, hrn1, hrn2]
          by_cases hacc : accBit R r (N % k) (xsOf b d M (N / k)) = 1
          · right
            have hcntR : (if (xsOf b d M (N / k)).1 = 0 then 0 else (xsOf b d M (N / k)).2.2) = R := by
              by_contra hc
              simp [accBit, hc] at hacc
            have hmid : t1Of b d k < (N % k) ∧ (N % k) < t2Of b d k := by
              rw [hcond.1]; exact ⟨hcond.2.1, hcond.2.2⟩
            have hkmp2 : (if (xsOf b d M (N / k)).1 = 0 then 0 else (xsOf b d M (N / k)).2.1) < 2 := by
              rcases hxs with hx | ⟨hs1, hk2, -⟩
              · rw [hx]; norm_num
              · have hne : ¬ (xsOf b d M (N / k)).1 = 0 := by omega
                simp only [hne, ↓reduceIte]
                exact hk2
            have heff : effCnt b d M k (N % k) (xsOf b d M (N / k)) =
                (R + (if (xsOf b d M (N / k)).1 = 0 then 0 else (xsOf b d M (N / k)).2.1)) % M := by
              have hcntR' : (xsOf b d M (N / k)).2.2 = R := by
                rw [← xsOf_cnt_eq]; exact hcntR
              simp [effCnt_xsOf, hmid, hcntR', xsOf_last_eq]
            have heffr : effCnt b d M k r (xsOf b d M (N / k)) =
                (R + (if (xsOf b d M (N / k)).1 = 0 then 0 else (xsOf b d M (N / k)).2.1)) % M :=
              hcond.1 ▸ heff
            have haccr : accBit R r r (xsOf b d M (N / k)) = 1 := hcond.1 ▸ hacc
            by_cases hk0 : (if (xsOf b d M (N / k)).1 = 0 then 0 else (xsOf b d M (N / k)).2.1) = 0
            · refine ⟨haccr, Or.inl ?_⟩
              rw [heffr, hk0]
              simp [hR, Nat.mod_eq_of_lt hR]
            · have hk1 : (if (xsOf b d M (N / k)).1 = 0 then 0 else (xsOf b d M (N / k)).2.1) = 1 := by omega
              refine ⟨haccr, Or.inr ?_⟩
              rw [heffr, hk1]
          · left
            have hacc0 : accBit R r (N % k) (xsOf b d M (N / k)) = 0 := by
              rcases Nat.eq_zero_or_pos (accBit R r (N % k) (xsOf b d M (N / k))) with h | h
              · exact h
              · by_cases h1 : accBit R r (N % k) (xsOf b d M (N / k)) = 1
                · exact absurd h1 hacc
                · have hle : accBit R r (N % k) (xsOf b d M (N / k)) ≤ 1 := by
                    simp [accBit]
                    split_ifs <;> omega
                  omega
            exact ⟨hcond.1 ▸ hacc0, Nat.mod_lt _ hM0⟩
        · rw [mem_layerKeys_else hh hcond]
          have hnot1 : ¬ ((N % k) = t1Of b d k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (t2Of b d k < k ∧ (N % k) = t2Of b d k) := fun h1 => hh (Or.inr h1)
          simp [copKeyOf, copKey, hnot1, hnot2, hcond, Nat.mod_lt _ hM0]
          exact Nat.mod_lt _ hM0
    · rintro ⟨β, hβ, hy⟩
      by_cases hh : isFull b d k β
      · rw [mem_layerKeys_full hh] at hy
        obtain ⟨hy1, h0, h1, h2⟩ := hy
        obtain ⟨N, hN⟩ := copKey_reachable b d M R k r β hb hd1 hd hM hR hk hr hβ (1, y.2.2.1, y.2.1)
          (Or.inr ⟨rfl, h2, h1⟩)
        refine ⟨N, ?_⟩
        simp only [copKeyOf]
        rw [hN]
        obtain ⟨y1, y2, y3, y4⟩ := y
        simp only [Prod.fst, Prod.snd] at h0 h1 h2 hy1 ⊢
        rcases hh with h1c | ⟨h2k, h2c⟩
        · simp [copKey, h1c, h0, hy1]
        · by_cases h1eq : β = t1Of b d k
          · simp [copKey, h1eq, h0, hy1]
          · simp [copKey, h1eq, h2c, h2k, h0, hy1]
      · by_cases hcond : β = r ∧ t1Of b d k < r ∧ r < t2Of b d k
        · rw [mem_layerKeys_acc hh hcond] at hy
          have hnot1 : ¬ (β = t1Of b d k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (t2Of b d k < k ∧ β = t2Of b d k) := fun h1 => hh (Or.inr h1)
          have hrn1 : ¬ (r = t1Of b d k) := by omega
          have hrn2 : ¬ (t2Of b d k < k ∧ r = t2Of b d k) := by omega
          have hmid : t1Of b d k < β ∧ β < t2Of b d k := by
            rw [hcond.1]; exact ⟨hcond.2.1, hcond.2.2⟩
          rcases hy with ⟨hy1, ⟨hc0, heM, hd0⟩ | ⟨hc1, heq, hd0⟩⟩
          · by_cases heR : y.2.1 = R
            · obtain ⟨N, hN⟩ := copKey_reachable b d M R k r β hb hd1 hd hM hR hk hr hβ
                (1, 1, (R + M - 1) % M)
                (Or.inr ⟨rfl, by norm_num, Nat.mod_lt _ hM0⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              have hcnt : (R + M - 1) % M ≠ R := by
                have hlt : (R + M - 1) % M < M := Nat.mod_lt _ hM0
                by_contra hcon
                by_cases hR0 : R = 0
                · subst hR0
                  have h1 : (0 + M - 1) % M = M - 1 := by
                    have h2 : (0 : ℕ) + M - 1 = M - 1 := by omega
                    rw [h2]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [h1] at hcon
                  omega
                · by_cases hR1 : R + 1 < M
                  · have hRM : R + M - 1 = (R - 1) + M := by omega
                    rw [hRM] at hcon
                    simp [Nat.add_mod_right] at hcon
                    have h3 : (R - 1) % M = R - 1 := Nat.mod_eq_of_lt (by omega)
                    rw [h3] at hcon
                    omega
                  · have hRM : R + 1 = M := by omega
                    have h1 : (R + M - 1) % M = M - 2 := by
                      have hR' : R = M - 1 := by omega
                      have h2 : R + M - 1 = (M - 2) + M := by
                        rw [hR']
                        by_cases hM2 : M = 2
                        · subst hM2; norm_num
                        · omega
                      rw [h2, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
                    rw [h1] at hcon
                    omega
              simp [copKey, hnot1, hnot2, hcond, hrn1, hrn2, effCnt, accBit, hmid, hcnt, heR]
              have heff2 : (R + M - 1 + 1) % M = R := by
                by_cases hR0 : R = 0
                · subst hR0
                  have h2 : (0 : ℕ) + M - 1 + 1 = M := by omega
                  rw [h2, Nat.mod_self]
                · have h2 : R + M - 1 + 1 = R + M := by omega
                  rw [h2, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt hR
              rw [heff2]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 heR ⊢
              rw [hd0, hc0, hy1, heR, hcond.1]
            · obtain ⟨N, hN⟩ := copKey_reachable b d M R k r β hb hd1 hd hM hR hk hr hβ (1, 0, y.2.1)
                (Or.inr ⟨rfl, by norm_num, heM⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              simp [copKey, hnot1, hnot2, hcond, hrn1, hrn2, effCnt, accBit, hmid, heR]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
              rw [hd0, hc0, hy1, hcond.1]
              simp [effCnt, hmid, Nat.mod_eq_of_lt heM]
          · obtain ⟨N, hN⟩ := copKey_reachable b d M R k r β hb hd1 hd hM hR hk hr hβ (1, 0, R)
              (Or.inr ⟨rfl, by norm_num, hR⟩)
            rcases heq with heq | heq
            · refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              simp [copKey, hnot1, hnot2, hcond, hrn1, hrn2, effCnt, accBit, hmid, heq]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
              simp [effCnt, hmid, Nat.mod_eq_of_lt hR]
            · obtain ⟨N2, hN2⟩ := copKey_reachable b d M R k r β hb hd1 hd hM hR hk hr hβ (1, 1, R)
                (Or.inr ⟨rfl, by norm_num, hR⟩)
              refine ⟨N2, ?_⟩
              simp only [copKeyOf]
              rw [hN2]
              simp [copKey, hnot1, hnot2, hcond, hrn1, hrn2, effCnt, accBit, hmid, heq]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
        · rw [mem_layerKeys_else hh hcond] at hy
          obtain ⟨hy1, hc0, heM, hd0⟩ := hy
          obtain ⟨N, hN⟩ := copKey_reachable b d M R k r β hb hd1 hd hM hR hk hr hβ (1, 0, y.2.1)
            (Or.inr ⟨rfl, by norm_num, heM⟩)
          refine ⟨N, ?_⟩
          simp only [copKeyOf]
          rw [hN]
          have hnot1 : ¬ (β = t1Of b d k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (t2Of b d k < k ∧ β = t2Of b d k) := fun h1 => hh (Or.inr h1)
          simp [copKey, hnot1, hnot2, hcond, effCnt]
          obtain ⟨a, b, c, dd⟩ := y
          simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
          rw [hd0, hc0, hy1]
          simp [effCnt, Nat.mod_eq_of_lt heM]
  rw [hset]
  have hU : (⋃ β < k, (layerKeys b d M R k r β : Set (ℕ × ℕ × ℕ × ℕ))) =
      (((Finset.range k).biUnion (layerKeys b d M R k r)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext y
    simp [Finset.mem_biUnion]
  rw [hU]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : ∀ β ∈ Finset.range k, ∀ β' ∈ Finset.range k, β ≠ β' →
      Disjoint (layerKeys b d M R k r β) (layerKeys b d M R k r β') := by
    intro β _ β' _ hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1y : y.1 = β := by
      by_cases hh : isFull b d k β
      · exact ((mem_layerKeys_full hh).1 hy).1
      · by_cases hcond : β = r ∧ t1Of b d k < r ∧ r < t2Of b d k
        · exact ((mem_layerKeys_acc hh hcond).1 hy).1
        · exact ((mem_layerKeys_else hh hcond).1 hy).1
    have h2y : y.1 = β' := by
      by_cases hh : isFull b d k β'
      · exact ((mem_layerKeys_full hh).1 hy').1
      · by_cases hcond : β' = r ∧ t1Of b d k < r ∧ r < t2Of b d k
        · exact ((mem_layerKeys_acc hh hcond).1 hy').1
        · exact ((mem_layerKeys_else hh hcond).1 hy').1
    exact hne (h1y.symm.trans h2y)
  rw [Finset.card_biUnion hdisj]
  have hsum : ∑ β ∈ Finset.range k, (layerKeys b d M R k r β).card =
      ∑ β ∈ Finset.range k, (if β = t1Of b d k then 2 * M
        else if t2Of b d k < k ∧ β = t2Of b d k then 2 * M
        else if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k then M + 2 else M) :=
    Finset.sum_congr rfl fun β _ => layerKeys_card b d M R k r β hb hd1 hd hM hR hk hr
  rw [hsum]
  -- 全层 β 的贡献恒为 2M，其余非 acc 层为 M，acc 层（若有）为 M+2
  classical
  have hcardβ : ∀ β : ℕ, (if β = t1Of b d k then 2 * M
      else if t2Of b d k < k ∧ β = t2Of b d k then 2 * M
      else if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k then M + 2 else M) =
      M + (if isFull b d k β then M else 0) +
        (if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β then 2 else 0) := by
    intro β
    by_cases hfull : isFull b d k β
    · rw [if_pos hfull]
      have haccneg : ¬ (β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β) :=
        fun h => h.2.2.2 hfull
      rw [if_neg haccneg]
      rcases hfull with h1 | ⟨h2k, h2⟩
      · rw [if_pos h1]; ring
      · by_cases h1eq : β = t1Of b d k
        · rw [if_pos h1eq]; ring
        · rw [if_neg h1eq, if_pos ⟨h2k, h2⟩]; ring
    · rw [if_neg hfull]
      have hnot1 : ¬ (β = t1Of b d k) := fun h1 => hfull (Or.inl h1)
      have hnot2 : ¬ (t2Of b d k < k ∧ β = t2Of b d k) := fun h1 => hfull (Or.inr h1)
      rw [if_neg hnot1, if_neg hnot2]
      by_cases hcond : β = r ∧ t1Of b d k < r ∧ r < t2Of b d k
      · rw [if_pos hcond]
        have haccpos : β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β :=
          ⟨hcond.1, hcond.2.1, hcond.2.2, hfull⟩
        rw [if_pos haccpos]
      · rw [if_neg hcond]
        have haccneg : ¬ (β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β) :=
          fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
        rw [if_neg haccneg]; ring
  rw [Finset.sum_congr rfl (fun β _ => hcardβ β), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfullsum : ∑ β ∈ Finset.range k, (if isFull b d k β then M else 0) =
      M + (if t1Of b d k < t2Of b d k ∧ t2Of b d k < k then M else 0) := by
    have ht1mem : t1Of b d k ∈ Finset.range k := Finset.mem_range.2 ht1lt
    by_cases h2cond : t1Of b d k < t2Of b d k ∧ t2Of b d k < k
    · rw [if_pos h2cond]
      obtain ⟨hlt, ht2k⟩ := h2cond
      have ht2mem : t2Of b d k ∈ Finset.range k := Finset.mem_range.2 ht2k
      have hne : t1Of b d k ≠ t2Of b d k := by omega
      have hsplit : ∀ β ∈ ((Finset.range k).erase (t2Of b d k)).erase (t1Of b d k),
          (if isFull b d k β then M else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        obtain ⟨hβ1, hβ2, -⟩ := hβ
        rw [if_neg]
        rintro (h1 | ⟨-, h2⟩)
        · exact hβ1 h1
        · exact hβ2 h2
      have h1mem : t1Of b d k ∈ (Finset.range k).erase (t2Of b d k) :=
        Finset.mem_erase.2 ⟨hne, ht1mem⟩
      rw [← Finset.add_sum_erase _ _ ht2mem, ← Finset.add_sum_erase _ _ h1mem]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have hf1 : (if isFull b d k (t1Of b d k) then M else 0) = M := if_pos (Or.inl rfl)
      have hf2 : (if isFull b d k (t2Of b d k) then M else 0) = M := if_pos (Or.inr ⟨ht2k, rfl⟩)
      rw [hf1, hf2]
    · rw [if_neg h2cond]
      have hsplit : ∀ β ∈ (Finset.range k).erase (t1Of b d k),
          (if isFull b d k β then M else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        obtain ⟨hβ1, -⟩ := hβ
        rw [if_neg]
        rintro (h1 | ⟨h2k, h2⟩)
        · exact hβ1 h1
        · have hle : t1Of b d k ≤ t2Of b d k := t1_le_t2 b d k
          have heq : β = t2Of b d k := h2
          have : t1Of b d k < t2Of b d k ∧ t2Of b d k < k := by omega
          exact h2cond this
      rw [← Finset.add_sum_erase _ _ ht1mem]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have hf1 : (if isFull b d k (t1Of b d k) then M else 0) = M := if_pos (Or.inl rfl)
      rw [hf1]
  have haccsum : ∑ β ∈ Finset.range k,
      (if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β then 2 else 0) =
      (if t1Of b d k < r ∧ r < t2Of b d k then 2 else 0) := by
    by_cases hmid : t1Of b d k < r ∧ r < t2Of b d k
    · rw [if_pos hmid]
      have hrmem : r ∈ Finset.range k := Finset.mem_range.2 hr
      have hnotfullr : ¬isFull b d k r := by
        rintro (h1 | ⟨-, h2⟩)
        · omega
        · omega
      rw [← Finset.add_sum_erase _ _ hrmem]
      have hsplit : ∀ β ∈ (Finset.range k).erase r,
          (if β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β then 2 else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        rw [if_neg (by omega : ¬ (β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β))]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp [hmid, hnotfullr]
    · rw [if_neg hmid]
      apply Finset.sum_eq_zero
      intro β _
      rw [if_neg (by omega : ¬ (β = r ∧ t1Of b d k < r ∧ r < t2Of b d k ∧ ¬isFull b d k β))]
  rw [hfullsum, haccsum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- Theorem 4 本体（z=0）：`sc(LDD …) = M(k+1) + M[t1<t2<k] + 2[t1<r<t2]`。 -/
theorem sc_coprime (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) :
    sc (LDD b d M R k r) = M * (k + 1) +
      (if t1Of b d k < t2Of b d k ∧ t2Of b d k < k then M else 0) +
      (if t1Of b d k < r ∧ r < t2Of b d k then 2 else 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [sc_eq_card_qDD b d M R k r (by omega) hkpos hr]
  rw [← copKey_card b d M R k r hb hd1 hd hM hR hk hr]
  have hbij : Function.Bijective (fun S : Set.range (qDD b d M R k r) =>
      (⟨copKeyOf b d M R k r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ :
        Set.range (copKeyOf b d M R k r))) := by
    constructor
    · intro S₁ S₂ hEq
      have hEq1 : copKeyOf b d M R k r (Classical.choose S₁.2) =
          copKeyOf b d M R k r (Classical.choose S₂.2) := by
        have h1 := congrArg Subtype.val hEq
        exact h1
      have hsuff := copKey_suff b d M R k r hb hd1 hd hM hR hk hr (Classical.choose S₁.2)
        (Classical.choose S₂.2) hEq1
      have hspec₁ := Classical.choose_spec S₁.2
      have hspec₂ := Classical.choose_spec S₂.2
      apply Subtype.ext
      rw [← hspec₁, ← hspec₂]
      exact hsuff
    · intro T
      obtain ⟨y, hy⟩ := T
      obtain ⟨N, hN⟩ := hy
      have hmemN : qDD b d M R k r N ∈ Set.range (qDD b d M R k r) := ⟨N, rfl⟩
      refine ⟨⟨qDD b d M R k r N, hmemN⟩, ?_⟩
      apply Subtype.ext
      have hspec := Classical.choose_spec hmemN
      have hEq : qDD b d M R k r N = qDD b d M R k r (Classical.choose hmemN) := hspec.symm
      have hnecc := copKey_necc b d M R k r hb hd1 hd hM hR hk hr N (Classical.choose hmemN) hEq
      have hgoal : copKeyOf b d M R k r (Classical.choose hmemN) = y := by
        rw [← hN]
        exact hnecc.symm
      exact hgoal
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

end DD
