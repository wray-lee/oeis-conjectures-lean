import Proofs.DD_Step
import Proofs.TD_Main

/-!
# r40 DD：迭代组装（paper Theorem 6）与 `d = b-1` 化归（paper 第 7 节）

`sc_dd` 陈述与冻结件逐字相同（compare.py 核对）。证明体由 `sc_coprime`
（z=0）与 `sc_step` 步进归纳组装（组装与算术步已证）。
路线 (a)：统一证明覆盖 `1 ≤ d ≤ b-1`（见 blueprint.md）；
`occDD_b_sub_one`/`LDD_b_sub_one`/`scDD_b_sub_one` 为化归引理（均已证）。
`#print axioms DD.sc_dd` 见 `Proofs/Check/DD.lean`。
-/

namespace DD

open EJC28P12

lemma scDD_zero (b d M k r : ℕ) :
    scDD b d M k 0 r = M * (k + 1) +
      (if t1Of b d k < t2Of b d k ∧ t2Of b d k < k then M else 0) +
      (if t1Of b d k < r ∧ r < t2Of b d k then 2 else 0) := by
  unfold scDD t1Of t2Of
  dsimp only []
  rw [if_pos rfl]

lemma scDD_succ (b d M k z r : ℕ) (hz : 1 ≤ z) :
    scDD b d M k z r = M * (k + 1) +
      (if t1Of b d k < t2Of b d k ∧ t2Of b d k < k then M else 0) +
      (if t1Of b d k < r / b ^ z ∧ r / b ^ z < t2Of b d k then 2 else 0) +
      z * (1 + (if k * d ≤ r / b ^ (z - 1) ∧ r / b ^ (z - 1) < k * (d + 1) then 1 else 0)) := by
  unfold scDD t1Of t2Of
  rw [if_neg (by omega : z ≠ 0)]

/-- 算术步（z=0）：`scDD 1 r = scDD 0 (r/b) + (1 + [r/k=d])`（`r < k*b`）。 -/
lemma arith_step_zero (b d M k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hr : r < k * b) :
    scDD b d M k 1 r = scDD b d M k 0 (r / b) +
      (1 + (if r / k = d then 1 else 0)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [scDD_succ b d M k 1 r (by norm_num), scDD_zero]
  have ha : r / b ^ (1 - 1) = r := by simp
  rw [ha, pow_one]
  have hq_iff : (r / k = d) ↔ (k * d ≤ r ∧ r < k * (d + 1)) := by
    constructor
    · intro hq
      have hle : k * (r / k) ≤ r := Nat.mul_div_le r k
      rw [hq] at hle
      have hdm := Nat.div_add_mod r k
      rw [hq] at hdm
      have hmodlt : r % k < k := Nat.mod_lt _ hk0
      have e : k * (d + 1) = k * d + k := by ring
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      have hle1 : d ≤ r / k := (Nat.le_div_iff_mul_le hk0).2 (by
        rw [Nat.mul_comm]; exact h1)
      have hle2 : r / k ≤ d := by
        by_contra hgt
        have hge : d + 1 ≤ r / k := by omega
        have hmul : k * (d + 1) ≤ k * (r / k) := Nat.mul_le_mul_left k hge
        have hle : k * (r / k) ≤ r := Nat.mul_div_le r k
        omega
      omega
  by_cases h1 : r / k = d
  · rw [if_pos (hq_iff.1 h1), if_pos h1]
  · rw [if_neg h1, if_neg (fun hh => h1 (hq_iff.2 hh))]

/-- 算术步（z≥1）：`scDD (z+1) r = scDD z (r/b) + (1 + [kd ≤ a < k(d+1)])`，
`a = r / b^z`。 -/
lemma arith_step_succ (b d M k z r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hz : 1 ≤ z) (hr : r < k * b ^ (z + 1)) :
    scDD b d M k (z + 1) r = scDD b d M k z (r / b) +
      (1 + (if k * d ≤ r / b ^ z ∧ r / b ^ z < k * (d + 1) then 1 else 0)) := by
  rw [scDD_succ b d M k (z + 1) r (by omega), scDD_succ b d M k z (r / b) hz]
  have hexp1 : (z + 1) - 1 = z := by omega
  rw [hexp1]
  have ha : (r / b) / b ^ (z - 1) = r / b ^ z := by
    have hze : z - 1 + 1 = z := by omega
    have hpow : b ^ z = b ^ (z - 1) * b := by
      conv_lhs => rw [← hze]
      rw [pow_succ]
    rw [hpow, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [ha]
  have hb1 : (r / b) / b ^ z = r / b ^ (z + 1) := by
    rw [pow_succ', Nat.div_div_eq_div_mul]
  rw [hb1]
  by_cases h1 : k * d ≤ r / b ^ z ∧ r / b ^ z < k * (d + 1)
  · rw [if_pos h1]; omega
  · rw [if_neg h1]; omega

/-- `d = b-1` 化归：`occDD b (b-1) = TD.occTD b`（定义展开，rfl）。 -/
theorem occDD_b_sub_one (b n : ℕ) : occDD b (b - 1) n = TD.occTD b n := rfl

/-- `d = b-1` 化归：`LDD b (b-1) M R m r = TD.LTD b M R m r`。 -/
theorem LDD_b_sub_one (b M R m r : ℕ) :
    LDD b (b - 1) M R m r = TD.LTD b M R m r := rfl

/-- `d = b-1` 化归：`scDD b (b-1) = TD.scTD b`（paper 第 7 节逐项核对；
`3 ≤ b`、`r < k*b^z` 前提。已逐支证）。 -/
theorem scDD_b_sub_one (b M k z r : ℕ) (hb : 3 ≤ b) (hr : r < k * b ^ z) :
    scDD b (b - 1) M k z r = TD.scTD b M k z r := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [Nat.zero_mul] at hr
      omega
    · exact hpos
  have ht2k : t2Of b (b - 1) k = k := by
    have h := t2_eq_k_iff b (b - 1) k (by omega) hk0
    exact h.2 (by omega)
  have ht1 : t1Of b (b - 1) k = TD.thresh b k := rfl
  rcases Nat.eq_zero_or_pos z with rfl | hzpos
  · rw [scDD_zero, TD.scTD_zero, ht1, ht2k]
    rw [if_neg (by omega : ¬ (TD.thresh b k < k ∧ k < k))]
    simp only [pow_zero, Nat.mul_one] at hr
    by_cases hh : TD.thresh b k < r
    · rw [if_pos ⟨hh, hr⟩, if_pos hh]
    · rw [if_neg hh, if_neg (fun h => hh h.1)]
  · have hz1 : 1 ≤ z := hzpos
    rw [scDD_succ b (b - 1) M k z r hz1, TD.scTD_succ b M k z r hz1, ht1, ht2k]
    rw [if_neg (by omega : ¬ (TD.thresh b k < k ∧ k < k))]
    have hzexp : z = (z - 1) + 1 := by omega
    have hpow : b ^ z = b ^ (z - 1) * b := by
      conv_lhs => rw [hzexp]
      exact pow_succ b (z - 1)
    have halt : r / b ^ (z - 1) < k * b := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < b ^ (z - 1))]
      have e : k * b * b ^ (z - 1) = k * b ^ z := by rw [hpow]; ring
      rw [e]; exact hr
    have hstep_if : (if k * (b - 1) ≤ r / b ^ (z - 1) ∧
        r / b ^ (z - 1) < k * ((b - 1) + 1) then (1:ℕ) else 0) =
        (if k * (b - 1) ≤ r / b ^ (z - 1) then (1:ℕ) else 0) := by
      have hd1' : (b - 1) + 1 = b := by omega
      rw [hd1']
      by_cases hh : k * (b - 1) ≤ r / b ^ (z - 1)
      · rw [if_pos ⟨hh, halt⟩, if_pos hh]
      · rw [if_neg hh, if_neg (fun h => hh h.1)]
    rw [hstep_if]
    have ha_eq : r / b ^ (z - 1) = b * (r / b ^ z) + (r / b ^ (z - 1)) % b := by
      have hdiv2 : (r / b ^ (z - 1)) / b = r / b ^ z := by
        rw [hpow, Nat.div_div_eq_div_mul, Nat.mul_comm]
      have hdm2 := Nat.div_add_mod (r / b ^ (z - 1)) b
      rw [hdiv2] at hdm2
      have e : b * (r / b ^ z) = (r / b ^ z) * b := Nat.mul_comm _ _
      omega
    have hr0lt : r / b ^ z < k := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < b ^ z)]
      have e : k * b ^ z = (b ^ z) * k := Nat.mul_comm _ _
      omega
    have hmid_iff : (TD.thresh b k < r / b ^ z ∧ r / b ^ z < k) ↔
        b * (TD.thresh b k + 1) ≤ r / b ^ (z - 1) := by
      have hmod : (r / b ^ (z - 1)) % b < b := Nat.mod_lt _ (by omega : (0:ℕ) < b)
      constructor
      · rintro ⟨h1, -⟩
        have hb2 : b * (TD.thresh b k + 1) ≤ b * (r / b ^ z) := by
          apply Nat.mul_le_mul_left
          omega
        have hexp : b * (TD.thresh b k + 1) = b * TD.thresh b k + b := by ring
        omega
      · intro hge
        have hineq : TD.thresh b k + 1 ≤ r / b ^ z := by
          by_contra hlt
          have hlt' : r / b ^ z < TD.thresh b k + 1 := by omega
          have hle : b * (r / b ^ z) ≤ b * (TD.thresh b k) := Nat.mul_le_mul_left b (by omega)
          have hexp : b * (TD.thresh b k + 1) = b * TD.thresh b k + b := by ring
          omega
        exact ⟨by omega, hr0lt⟩
    by_cases hmid : TD.thresh b k < r / b ^ z ∧ r / b ^ z < k
    · rw [if_pos hmid, if_pos (hmid_iff.1 hmid)]
      omega
    · rw [if_neg hmid, if_neg (fun hh => hmid (hmid_iff.2 hh))]
      omega

/-- 定理 DD（`TASK-proof.md`）：`3 ≤ b`、`1 ≤ d < b`、`2 ≤ M`、`R < M`、
`Nat.Coprime k b`、`r < k * b ^ z` 时，
`sc (LDD b d M R (k * b ^ z) r) = scDD b d M k z r`（特别地与 `R` 无关）。 -/
theorem sc_dd (b d M R k z r : ℕ)
    (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd2 : d < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (LDD b d M R (k * b ^ z) r) = scDD b d M k z r := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  induction z generalizing r with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hr ⊢
    rw [sc_coprime b d M R k r hb hd1 hd2 hM hR hk hr]
    rw [scDD_zero]
  | succ z ih =>
    have hmpos : 0 < k * b ^ z := Nat.mul_pos hkpos (by positivity)
    have hr0 : r / b < k * b ^ z := by
      have h1 : k * b ^ (z + 1) = (k * b ^ z) * b := by rw [pow_succ]; ring
      rw [h1] at hr
      exact (Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)).2 (by omega)
    have hstep := sc_step b d M R (k * b ^ z) (r / b) (r % b) hb hd1 hd2 hM hR hmpos hr0
      (Nat.mod_lt _ (by omega : (0:ℕ) < b))
    have hdecomp : b * (r / b) + r % b = r := Nat.div_add_mod r b
    have hm2 : b * (k * b ^ z) = k * b ^ (z + 1) := by rw [pow_succ]; ring
    rw [hdecomp, hm2] at hstep
    rw [hstep, ih (r / b) hr0]
    rcases Nat.eq_zero_or_pos z with rfl | hzpos
    · have hkm : k * b ^ 0 = k := by simp
      rw [hkm]
      have hr1 : r < k * b := by
        have h1 : b ^ (0 + 1) = b := by simp
        rw [h1] at hr
        exact hr
      exact (arith_step_zero b d M k r hb hd1 hd2 hk hr1).symm
    · have hiff : (r / (k * b ^ z) = d) ↔ (k * d ≤ r / b ^ z ∧ r / b ^ z < k * (d + 1)) := by
        constructor
        · intro hq
          have hle : (k * b ^ z) * (r / (k * b ^ z)) ≤ r := Nat.mul_div_le r _
          rw [hq] at hle
          have h1 : (k * b ^ z) * d = (k * d) * b ^ z := by ring
          rw [h1] at hle
          have h2 : (k * d) * b ^ z ≤ r := hle
          have hge : k * d ≤ r / b ^ z :=
            (Nat.le_div_iff_mul_le (by positivity)).2 (by
              calc k * d * b ^ z ≤ r := h2
                _ = r := rfl)
          have hdm := Nat.div_add_mod r (k * b ^ z)
          rw [hq] at hdm
          have hmodlt : r % (k * b ^ z) < k * b ^ z := Nat.mod_lt _ hmpos
          have hlt2 : r / b ^ z < k * (d + 1) := by
            have h3 : (k * b ^ z) * (d + 1) = (k * (d + 1)) * b ^ z := by ring
            rw [Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < b ^ z)]
            have h4 : (k * (d + 1)) * b ^ z = (k * b ^ z) * (d + 1) := by ring
            have h5 : k * (d + 1) * b ^ z = (k * b ^ z) * (d + 1) := by ring
            have hdm' : (k * b ^ z) * d + r % (k * b ^ z) = r := hdm
            have e1 : (k * b ^ z) * d = (k * d) * b ^ z := by ring
            have e2 : (k * d) * b ^ z = k * d * b ^ z := by ring
            have e3 : (k * b ^ z) * (d + 1) = (k * b ^ z) * d + k * b ^ z := by ring
            omega
          exact ⟨hge, hlt2⟩
        · rintro ⟨hlo, hhi⟩
          have hge1 : d ≤ r / (k * b ^ z) := by
            by_contra hlt
            push Not at hlt
            have hlt1 : r / (k * b ^ z) + 1 ≤ d := by omega
            have hmul : (k * b ^ z) * (r / (k * b ^ z) + 1) ≤ (k * b ^ z) * d :=
              Nat.mul_le_mul_left _ hlt1
            have e : (k * b ^ z) * (r / (k * b ^ z) + 1) =
                (k * b ^ z) * (r / (k * b ^ z)) + (k * b ^ z) := by ring
            rw [e] at hmul
            have h2 : (k * d) * b ^ z ≤ r := by
              have h3 := (Nat.le_div_iff_mul_le (by positivity : (0:ℕ) < b ^ z)).1 hlo
              calc (k * d) * b ^ z = k * d * b ^ z := rfl
                _ ≤ r := h3
            have e2 : (k * b ^ z) * d = (k * d) * b ^ z := by ring
            rw [e2] at hmul
            have e3 : (k * d) * b ^ z = k * d * b ^ z := by ring
            have e4 : (k * b ^ z) * (r / (k * b ^ z)) ≤ r := Nat.mul_div_le r _
            have e5 : (k * b ^ z) * d = k * d * b ^ z := by ring
            have e6 : (k * b ^ z) * d = (k * d) * b ^ z := by ring
            have e7 : (k * b ^ z) * (r / (k * b ^ z)) + k * b ^ z ≤ (k * d) * b ^ z := hmul
            have e8 : k * d * b ^ z = (k * d) * b ^ z := by ring
            have e9 : (r / b ^ z) / k = r / (k * b ^ z) := by
              rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
            have e10 : k * d ≤ r / b ^ z := hlo
            have e11 : r / b ^ z = k * (r / (k * b ^ z)) + (r / b ^ z) % k := by
              have hdm3 := Nat.div_add_mod (r / b ^ z) k
              rw [e9] at hdm3
              have ec : k * (r / (k * b ^ z)) = (r / (k * b ^ z)) * k := Nat.mul_comm _ _
              omega
            have e12 : (r / b ^ z) % k < k := Nat.mod_lt _ hkpos
            have e13 : k * (r / (k * b ^ z) + 1) ≤ k * d := Nat.mul_le_mul_left k hlt1
            have e14 : k * (r / (k * b ^ z) + 1) = k * (r / (k * b ^ z)) + k := by ring
            omega
          have hle1 : r / (k * b ^ z) ≤ d := by
            by_contra hgt
            push Not at hgt
            have hge2 : d + 1 ≤ r / (k * b ^ z) := by omega
            have hmul2 : (k * b ^ z) * (d + 1) ≤ (k * b ^ z) * (r / (k * b ^ z)) :=
              Nat.mul_le_mul_left _ hge2
            have hle2 : (k * b ^ z) * (r / (k * b ^ z)) ≤ r := Nat.mul_div_le r _
            have h3 : (k * b ^ z) * (d + 1) = (k * (d + 1)) * b ^ z := by ring
            rw [h3] at hmul2
            have h4 : r < (k * (d + 1)) * b ^ z := by
              have h5 : r < k * (d + 1) * b ^ z :=
                (Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < b ^ z)).1 hhi
              have h7 : (k * (d + 1)) * b ^ z = k * (d + 1) * b ^ z := by ring
              omega
            omega
          omega
      have harith := arith_step_succ b d M k z r hb hd1 hd2 hk hzpos hr
      by_cases hq1 : r / (k * b ^ z) = d
      · rw [if_pos hq1]
        rw [if_pos (hiff.1 hq1)] at harith
        exact harith.symm
      · rw [if_neg hq1]
        rw [if_neg (fun hh => hq1 (hiff.2 hh))] at harith
        exact harith.symm

end DD
