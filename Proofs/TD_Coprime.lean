import Proofs.TD_Coord
import Mathlib.Data.Set.Card

/-!
# r38 TD：互素模数分类（paper Theorem 4）

键定义见 `effCnt`/`accBit`/`copKey`。分类引理
`copKey_suff`/`copKey_necc`/`copKey_reachable`/`copKey_card`/`sc_coprime`
均已证（无 sorry）；填充记录见 `.scratch/r38-td/lean/fill-log.md`。
数值探针：
`lean/bp/numeric.py`（run-numeric.log）。
-/

namespace TD

open EJC28P12

/-- 阈值 `t = ⌊k(b-1)/b⌋`。 -/
def thresh (b k : ℕ) : ℕ := k * (b - 1) / b

/-- 有效计数：`eff = cnt + kmp·[β>t] (mod M)`，U 时 cnt=kmp=0。 -/
def effCnt (b M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let t := thresh b k
  let δ : ℕ := if t < β then 1 else 0
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let kmp : ℕ := if xs.1 = 0 then 0 else xs.2.1
  (cnt + kmp * δ) % M

/-- 接受位：`[β=r ∧ cnt=R]`（U 的 cnt=0）。 -/
def accBit (R r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  if β = r ∧ cnt = R then 1 else 0

/-- 层键：t 层 `(β,cnt,kmp,0)`；r>t 层 `(β,eff,accbit,0)`；其余 `(β,eff,0,0)`。 -/
def copKey (b M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let t := thresh b k
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let kmp : ℕ := if xs.1 = 0 then 0 else xs.2.1
  if β = t then (β, cnt, kmp, 0)
  else if β = r ∧ t < r then (β, effCnt b M k β xs, accBit R r β xs, 0)
  else (β, effCnt b M k β xs, 0, 0)

/-- 进位判据（paper (carry)，TD_Coprime 的算术核）：`κ_d=c ⇔ kc ≤ bβ+d < kb`。 -/
lemma carry_eq_c_iff (b k β d : ℕ) (hβ : β < k) (hd : d < b) :
    (b * β + d) / k = b - 1 ↔ k * (b - 1) ≤ b * β + d ∧ b * β + d < k * b := by
  have hk0 : 0 < k := by omega
  have hbpos : 0 < b := by omega
  have hkb : k * (b - 1) + k = k * b := by
    have hb1 : b - 1 + 1 = b := by omega
    calc k * (b - 1) + k = k * ((b - 1) + 1) := by ring
      _ = k * b := by rw [hb1]
  constructor
  · intro h
    have hdm := Nat.div_add_mod (b * β + d) k
    have hmodlt : (b * β + d) % k < k := Nat.mod_lt _ hk0
    refine ⟨?_, ?_⟩
    · rw [h] at hdm
      omega
    · rw [h] at hdm
      have h2 : b * β + d < k * (b - 1) + k := by omega
      omega
  · rintro ⟨h1, h2⟩
    have hdm := Nat.div_add_mod (b * β + d) k
    have hmodlt : (b * β + d) % k < k := Nat.mod_lt _ hk0
    have hup : b * β + d < k * ((b * β + d) / k + 1) := by
      have e : k * ((b * β + d) / k + 1) = k * ((b * β + d) / k) + k := by ring
      rw [e]
      omega
    have hlow : k * ((b * β + d) / k) ≤ b * β + d := Nat.mul_div_le _ _
    apply Nat.le_antisymm
    · by_contra hgt
      have hge : b - 1 + 1 ≤ (b * β + d) / k := by omega
      have hmul : k * (b - 1 + 1) ≤ k * ((b * β + d) / k) :=
        Nat.mul_le_mul_left k hge
      have e1 : k * (b - 1 + 1) = k * b := by
        have hb1 : b - 1 + 1 = b := by omega
        rw [hb1]
      rw [e1] at hmul
      omega
    · by_contra hgt
      have hge : (b * β + d) / k + 1 ≤ b - 1 := by omega
      have hmul : k * ((b * β + d) / k + 1) ≤ k * (b - 1) :=
        Nat.mul_le_mul_left k hge
      have h3 : b * β + d < k * (b - 1) + k := by omega
      omega

lemma thresh_bounds (b k : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b) :
    b * thresh b k ≤ k * (b - 1) ∧ k * (b - 1) < b * (thresh b k + 1) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hdm := Nat.div_add_mod (k * (b - 1)) b
  have hmodlt : k * (b - 1) % b < b := Nat.mod_lt _ (by omega)
  have ht : thresh b k = k * (b - 1) / b := rfl
  rw [ht]
  have hmul : b * (k * (b - 1) / b) ≤ k * (b - 1) := by
    have h : (k * (b - 1) / b) * b ≤ k * (b - 1) := Nat.div_mul_le_self _ _
    omega
  have hlt : k * (b - 1) < b * (k * (b - 1) / b + 1) := by
    have h3 : k * (b - 1) % b < b := hmodlt
    have e : b * (k * (b - 1) / b + 1) = (k * (b - 1) / b) * b + b := by ring
    rw [e]
    have hdm' : b * (k * (b - 1) / b) + k * (b - 1) % b = k * (b - 1) := hdm
    have hcomm : (k * (b - 1) / b) * b = b * (k * (b - 1) / b) := Nat.mul_comm _ _
    omega
  exact ⟨hmul, hlt⟩

lemma thresh_pos_iff (b k : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b) :
    0 < thresh b k ↔ 1 < k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have ht : thresh b k = k * (b - 1) / b := rfl
  constructor
  · intro hpos
    by_contra hle
    have hk1 : k = 1 := by omega
    subst hk1
    rw [ht] at hpos
    simp only [one_mul] at hpos
    have hlt : (b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    rw [hlt] at hpos
    exact absurd hpos (by norm_num)
  · intro hk1
    rw [ht]
    have h1 : b ≤ k * (b - 1) := by
      have h2 : 2 * (b - 1) ≤ k * (b - 1) :=
        Nat.mul_le_mul_right _ (by omega : 2 ≤ k)
      omega
    exact Nat.div_pos h1 (by omega)

lemma xsOf_cnt_eq (b M q : ℕ) :
    (if (xsOf b M q).1 = 0 then 0 else (xsOf b M q).2.2) = (xsOf b M q).2.2 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOf]
  · have h1 : (xsOf b M q).1 ≠ 0 := by simp [xsOf, hq]
    simp [h1]

lemma xsOf_kmp_eq (b M q : ℕ) :
    (if (xsOf b M q).1 = 0 then 0 else (xsOf b M q).2.1) = (xsOf b M q).2.1 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOf]
  · have h1 : (xsOf b M q).1 ≠ 0 := by simp [xsOf, hq]
    simp [h1]

lemma xsOf_kmp_lt (b M q : ℕ) : (xsOf b M q).2.1 < 2 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOf]
  · simp only [xsOf, if_neg hq]
    by_cases h : q % b = b - 1 <;> simp [h]

lemma xsOf_cnt_lt (b M q : ℕ) (hM : 0 < M) : (xsOf b M q).2.2 < M := by
  by_cases hq : q = 0
  · subst hq; rw [xsOf_zero]; exact hM
  · have h2 : (xsOf b M q).2.2 = occTD b q % M := by simp [xsOf, hq]
    rw [h2]; exact Nat.mod_lt _ hM

lemma effCnt_xsOf (b M k β q : ℕ) :
    effCnt b M k β (xsOf b M q) =
      ((xsOf b M q).2.2 + (xsOf b M q).2.1 * (if thresh b k < β then 1 else 0)) % M := by
  by_cases hq : q = 0
  · subst hq; simp [effCnt, xsOf]
  · simp [effCnt, xsOf, hq]

lemma accBit_xsOf (b M R r β q : ℕ) :
    accBit R r β (xsOf b M q) =
      (if β = r ∧ (xsOf b M q).2.2 = R then 1 else 0) := by
  by_cases hq : q = 0
  · subst hq; simp [accBit, xsOf]
  · simp [accBit, xsOf, hq]

/-- β≠t 时 u 的首位为 c 当且仅当 t<β（RS `bit_u_eq_delta` 的 TD 版，
只取「=c 与否」二值，不需首位精确值）。 -/
lemma digit_eq_c_iff (b k β s e : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b)
    (hβ : β < k) (hs : 0 < s) (he : e < b ^ s) (hne : β ≠ thresh b k) :
    ((β * b ^ s + e) / k / b ^ (s - 1)) % b = b - 1 ↔ thresh b k < β := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨ht1, ht2⟩ := thresh_bounds b k hb hk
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
  constructor
  · intro hdig
    rw [hdigmod] at hdig
    by_contra hlt
    push_neg at hlt
    have hβt : β < thresh b k := by omega
    have hge : (b - 1) * b ^ (s - 1) ≤ u := by
      have h := Nat.div_mul_le_self u (b ^ (s - 1))
      rw [hdig] at h
      exact h
    have hlt2 : u < (b - 1) * b ^ (s - 1) := by
      rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
      have h1 : (β + 1) * b ^ s ≤ thresh b k * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
      have h2 : thresh b k * b ^ s ≤ k * (b - 1) * b ^ (s - 1) := by
        calc thresh b k * b ^ s = (b * thresh b k) * b ^ (s - 1) := by rw [h4]; ring
          _ ≤ (k * (b - 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ ht1
          _ = k * (b - 1) * b ^ (s - 1) := by ring
      have h5 : β * b ^ s + e < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      have hswap : (b - 1) * b ^ (s - 1) * k = k * (b - 1) * b ^ (s - 1) := by ring
      rw [hswap]
      omega
    omega
  · intro hgt
    rw [hdigmod]
    have hge : (b - 1) * b ^ (s - 1) ≤ u := by
      rw [hudef, Nat.le_div_iff_mul_le hkpos]
      have h1 : (thresh b k + 1) * b ^ s ≤ β * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (b - 1) * b ^ (s - 1) * k < (thresh b k + 1) * b ^ s := by
        have hP : 0 < b ^ (s - 1) := by positivity
        have h4 : (b - 1) * b ^ (s - 1) * k = (k * (b - 1)) * b ^ (s - 1) := by ring
        have h5 : (thresh b k + 1) * b ^ s = (b * (thresh b k + 1)) * b ^ (s - 1) := by
          rw [hpow]; ring
        rw [h4, h5]
        exact Nat.mul_lt_mul_of_pos_right ht2 hP
      omega
    have hge2 : b - 1 ≤ u / b ^ (s - 1) := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < b ^ (s - 1))]
      exact hge
    omega

/-- 充分性：同键 ⟹ 同商。用 `accept_of_coord` + `digit_eq_c_iff`：
t 层键含 (cnt,kmp) 全量；β≠t 时首位二值由层定，接受式只依赖 eff
（及 r>t 层的 accbit）；空词支由 eff/accbit 决定 cnt%M。 -/
theorem copKey_suff (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (h : copKey b M R k r (N % k) (xsOf b M (N / k)) =
      copKey b M R k r (N' % k) (xsOf b M (N' / k))) :
    qTD b M R k r N = qTD b M R k r N' := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have htlt : thresh b k < k := by
    unfold thresh
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hkpos
  have key : ∀ (A B : ℕ), copKey b M R k r (A % k) (xsOf b M (A / k)) =
      copKey b M R k r (B % k) (xsOf b M (B / k)) → ∀ w, w ∈ qTD b M R k r A → w ∈ qTD b M R k r B := by
    intro A B h w hw
    have hβ : (A % k) = (B % k) := by
      have e := congrArg Prod.fst h
      simp only [copKey] at e
      split_ifs at e
      all_goals simp only [] at e
      all_goals exact e
    have hβlt : A % k < k := Nat.mod_lt _ hkpos
    rw [accept_of_coord b M R k r A (by omega) hkpos w] at hw
    rw [hβ] at hw
    rw [accept_of_coord b M R k r B (by omega) hkpos w]
    obtain ⟨h1, h2⟩ := hw
    refine ⟨h1, ?_⟩
    have hacc := h2
    by_cases ht : (A % k) = thresh b k
    · have hcnt : (xsOf b M (A / k)).2.2 = (xsOf b M (B / k)).2.2 := by
        have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        have ht' : (B % k) = thresh b k := by rw [← hβ]; exact ht
        simp only [copKey, ht, ht', ↓reduceIte] at e1
        simp [xsOf_cnt_eq, xsOf_kmp_eq] at e1 ⊢
        exact e1
      have hkmp : (xsOf b M (A / k)).2.1 = (xsOf b M (B / k)).2.1 := by
        have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
        have ht' : (B % k) = thresh b k := by rw [← hβ]; exact ht
        simp only [copKey, ht, ht', ↓reduceIte] at e2
        simp [xsOf_cnt_eq, xsOf_kmp_eq] at e2 ⊢
        exact e2
      rw [hcnt, hkmp] at hacc
      exact hacc
    · have heff : effCnt b M k (A % k) (xsOf b M (A / k)) =
          effCnt b M k (B % k) (xsOf b M (B / k)) := by
        have e := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        by_cases hcond : (A % k) = r ∧ thresh b k < r
        · have hcond' : (B % k) = r ∧ thresh b k < r := by rw [← hβ]; exact hcond
          have ht' : ¬ ((B % k) = thresh b k) := by rw [← hβ]; exact ht
          have hrne : ¬ (r = thresh b k) := by omega
          simp only [copKey, ht, ht', hcond, hcond', hrne, ↓reduceIte, and_true, and_self] at e
          rw [hcond.1, hcond'.1]
          exact e
        · have hcond' : ¬ ((B % k) = r ∧ thresh b k < r) := by
            rw [← hβ]; exact hcond
          have ht' : ¬ ((B % k) = thresh b k) := by rw [← hβ]; exact ht
          simp only [copKey, ht, ht', hcond, hcond', ↓reduceIte] at e
          rw [hβ] at e ⊢
          exact e
      have haccbit : accBit R r (A % k) (xsOf b M (A / k)) =
          accBit R r (B % k) (xsOf b M (B / k)) := by
        by_cases hcond : (A % k) = r ∧ thresh b k < r
        · have e := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have hcond' : (B % k) = r ∧ thresh b k < r := by rw [← hβ]; exact hcond
          have ht' : ¬ ((B % k) = thresh b k) := by rw [← hβ]; exact ht
          have hrne : ¬ (r = thresh b k) := by omega
          simp only [copKey, ht, ht', hcond, hcond', hrne, ↓reduceIte, and_true, and_self] at e
          rw [hcond.1, hcond'.1]
          exact e
        · by_cases hβr : (A % k) = r
          · have hδ : ¬ (thresh b k < (A % k)) := by
              have h1 : ¬ (thresh b k < r) := fun hlt => hcond ⟨hβr, hlt⟩
              rw [hβr]; exact h1
            have hcnt : (xsOf b M (A / k)).2.2 = (xsOf b M (B / k)).2.2 := by
              have e := heff
              rw [effCnt_xsOf, effCnt_xsOf, if_neg hδ,
                if_neg (show ¬ thresh b k < (B % k) by rw [← hβ]; exact hδ)] at e
              simp only [Nat.mul_zero, Nat.add_zero] at e
              rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0),
                Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)] at e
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
        have hneA : ¬ ((B % k / k / b ^ (0 - 1)) % b = b - 1 ∧
            (xsOf b M (A / k)).2.1 = 1) := by
          intro hc
          have h1c := hc.1
          rw [hdig0] at h1c
          omega
        have hneB : ¬ ((B % k / k / b ^ (0 - 1)) % b = b - 1 ∧
            (xsOf b M (B / k)).2.1 = 1) := by
          intro hc
          have h1c := hc.1
          rw [hdig0] at h1c
          omega
        rw [if_neg hneA] at hacc
        rw [if_neg hneB]
        rw [hdiv0] at hacc ⊢
        simp only [occTD_zero, Nat.add_zero] at hacc ⊢
        by_cases hgt : thresh b k < (A % k)
        · by_cases hβr : (A % k) = r
          · have hcond : (A % k) = r ∧ thresh b k < r := ⟨hβr, hβr.symm ▸ hgt⟩
            have eacc := haccbit
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            rw [accBit_xsOf, accBit_xsOf, hβr, hβ'r] at eacc
            simp only [true_and] at eacc
            by_cases hc1 : (xsOf b M (A / k)).2.2 = R
            · have hc2 : (xsOf b M (B / k)).2.2 = R := by
                by_contra hc2
                rw [if_pos hc1, if_neg hc2] at eacc
                norm_num at eacc
              rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0), hc2]
            · exfalso
              apply hc1
              have hccA : (xsOf b M (A / k)).2.2 % M = R := hacc
              rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)] at hccA
              exact hccA
          · exfalso
            rw [hl0, hval0] at h1
            simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.mod_mod] at h1
            exact hβr (hβ.trans h1)
        · have eeff := heff
          rw [effCnt_xsOf, effCnt_xsOf, if_neg hgt,
            if_neg (show ¬ thresh b k < (B % k) by rw [← hβ]; exact hgt)] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff ⊢
          rw [eeff] at hacc
          exact hacc
      · have hspos : 0 < w.length := Nat.pos_of_ne_zero hl0
        have he : val b w < b ^ w.length := val_lt_base_pow_length (by omega) w
        have hdigit := digit_eq_c_iff b k (B % k) w.length (val b w) hb hk
          (hβ ▸ hβlt) hspos he (by rw [← hβ]; exact ht)
        have hdigiff : (((B % k) * b ^ w.length + val b w) / k /
            b ^ (w.length - 1)) % b = b - 1 ↔ thresh b k < (B % k) := hdigit
        by_cases hgt : thresh b k < (A % k)
        · have hgt' : thresh b k < (B % k) := hβ ▸ hgt
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = b - 1 := hdigiff.2 hgt'
          have hdigA : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = b - 1 := hdig
          -- bnd = kmp（kmp<2）
          have hbnd : ∀ q : ℕ,
              (if (((B % k) * b ^ w.length + val b w) / k / b ^ (w.length - 1)) % b = b - 1 ∧
                  (xsOf b M q).2.1 = 1 then 1 else 0) =
                (xsOf b M q).2.1 := by
            intro q
            have hlt2 : (xsOf b M q).2.1 < 2 := xsOf_kmp_lt b M q
            by_cases hk1 : (xsOf b M q).2.1 = 1
            · rw [if_pos ⟨hdigA, hk1⟩, hk1]
            · have h0 : (xsOf b M q).2.1 = 0 := by omega
              rw [if_neg (by simp [h0]), h0]
          rw [hbnd (A / k)] at hacc
          rw [hbnd (B / k)]
          have eeff := heff
          rw [effCnt_xsOf, effCnt_xsOf, if_pos hgt,
            if_pos (show thresh b k < (B % k) from hgt')] at eeff
          simp only [Nat.mul_one] at eeff
          have hswap1 : ((xsOf b M (A / k)).2.2 +
              occTD b (((B % k) * b ^ w.length + val b w) / k) + (xsOf b M (A / k)).2.1) =
              ((xsOf b M (A / k)).2.2 + (xsOf b M (A / k)).2.1) +
                occTD b (((B % k) * b ^ w.length + val b w) / k) := by ring
          have hswap2 : ((xsOf b M (B / k)).2.2 +
              occTD b (((B % k) * b ^ w.length + val b w) / k) + (xsOf b M (B / k)).2.1) =
              ((xsOf b M (B / k)).2.2 + (xsOf b M (B / k)).2.1) +
                occTD b (((B % k) * b ^ w.length + val b w) / k) := by ring
          rw [hswap1] at hacc
          rw [hswap2]
          have hmodeq : ((xsOf b M (A / k)).2.2 + (xsOf b M (A / k)).2.1) ≡
              ((xsOf b M (B / k)).2.2 + (xsOf b M (B / k)).2.1) [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occTD b (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
        · have hgt' : ¬ thresh b k < (B % k) := by rw [← hβ]; exact hgt
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b ≠ b - 1 := fun hc => hgt' (hdigiff.1 hc)
          have hneA : ¬ ((((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = b - 1 ∧ (xsOf b M (A / k)).2.1 = 1) :=
            fun hc => hdig hc.1
          have hneB : ¬ ((((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = b - 1 ∧ (xsOf b M (B / k)).2.1 = 1) :=
            fun hc => hdig hc.1
          rw [if_neg hneA] at hacc
          rw [if_neg hneB]
          simp only [Nat.add_zero] at hacc ⊢
          have eeff := heff
          rw [effCnt_xsOf, effCnt_xsOf, if_neg hgt, if_neg hgt'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff
          have hmodeq : (xsOf b M (A / k)).2.2 ≡ (xsOf b M (B / k)).2.2 [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occTD b (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
  ext w
  constructor
  · intro hw
    exact key N N' h w hw
  · intro hw
    exact key N' N h.symm w hw

lemma window_occTD (b M lo y : ℕ) (hb : 3 ≤ b) (hM : 0 < M) (hy : y < M) :
    ∃ d, lo ≤ d ∧ d < lo + 2 * b ^ (4 * M + 4) ∧ occTD b d % M = y := by
  set P := 4 * M + 4 with hPdef
  have hP : 0 < P := by omega
  obtain ⟨A, hA1, hA2⟩ := exists_block lo (b ^ P) (pow_pos (by omega) P)
  have hA1' : lo ≤ A * b ^ P := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * b ^ P < lo + b ^ P := by rw [Nat.mul_comm]; exact hA2
  by_cases hA0 : A = 0
  · obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (t) % M = y := ⟨y, hy, Nat.mod_eq_of_lt hy⟩
    have hBlt : Ffam b t < b ^ P := by
      have h1 := Ffam_lt b t (by omega)
      have h2 : 4 * t ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hBlt2 : Ffam b t < b ^ (P - 1) := by
      have h1 := Ffam_lt b t (by omega)
      have h2 : 4 * t ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hlo : lo < b ^ P := by
      have h2 : b ^ P * A < lo + b ^ P := hA2
      subst hA0
      simp only [mul_zero] at h2
      omega
    refine ⟨b ^ P + Ffam b t, by omega, ?_, ?_⟩
    · have h3 : b ^ P + Ffam b t < lo + 2 * b ^ P := by omega
      exact h3
    · have hblock : occTD b (1 * b ^ P + Ffam b t) =
          occTD b (Ffam b t) + occTD b 1 +
            (if (Ffam b t / b ^ (P - 1)) % b = b - 1 ∧ (1 : ℕ) % b = b - 1 then 1 else 0) :=
        occTD_block b 1 (Ffam b t) P (by omega) (by norm_num) hBlt hP
      have htop : (Ffam b t / b ^ (P - 1)) % b = 0 := by
        have h1 : Ffam b t / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hBlt2
        rw [h1]; simp
      have hneg : ¬ ((Ffam b t / b ^ (P - 1)) % b = b - 1 ∧ (1 : ℕ) % b = b - 1) := by
        rw [htop]; omega
      rw [show (b : ℕ) ^ P + Ffam b t = 1 * b ^ P + Ffam b t by ring, hblock,
        if_neg hneg, occTD_Ffam b t (by omega)]
      have h1occ : occTD b 1 = 0 := occTD_of_lt b 1 (by omega) (by omega)
      rw [h1occ]
      simp [htEq]
  · have hApos : 0 < A := Nat.pos_of_ne_zero hA0
    obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (occTD b A + t) % M = y := by
      by_cases hle : occTD b A % M ≤ y
      · refine ⟨y - occTD b A % M, by omega, ?_⟩
        have h1 : (occTD b A + (y - occTD b A % M)) % M = y := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - occTD b A % M < M)]
          have h2 : occTD b A % M + (y - occTD b A % M) = y := by omega
          rw [h2]; exact Nat.mod_eq_of_lt hy
        exact h1
      · refine ⟨y + M - occTD b A % M, by omega, ?_⟩
        have h1 : (occTD b A + (y + M - occTD b A % M)) % M = y := by
          have h2 : (occTD b A + (y + M - occTD b A % M)) % M = (y + M) % M := by
            have h3 : occTD b A + (y + M - occTD b A % M) =
                (occTD b A % M + (y + M - occTD b A % M)) + M * (occTD b A / M) := by
              have hdm := Nat.div_add_mod (occTD b A) M
              omega
            rw [h3]
            have hmodlt : occTD b A % M < M := Nat.mod_lt _ hM
            have h4 : occTD b A % M + (y + M - occTD b A % M) = y + M := by omega
            rw [h4, Nat.add_mul_mod_self_left]
          rw [h2, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hy
        exact h1
    have hBlt : Ffam b t < b ^ P := by
      have h1 := Ffam_lt b t (by omega)
      have h2 : 4 * t ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hBlt2 : Ffam b t < b ^ (P - 1) := by
      have h1 := Ffam_lt b t (by omega)
      have h2 : 4 * t ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    refine ⟨A * b ^ P + Ffam b t, by omega, ?_, ?_⟩
    · have h3 : A * b ^ P + Ffam b t < lo + b ^ P + b ^ P := by omega
      have h4 : lo + 2 * b ^ P = lo + b ^ P + b ^ P := by ring
      rw [h4]; exact h3
    · rw [occTD_block b A (Ffam b t) P (by omega) hApos hBlt hP]
      have htop : (Ffam b t / b ^ (P - 1)) % b = 0 := by
        have h1 : Ffam b t / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hBlt2
        rw [h1]; simp
      rw [if_neg (by rw [htop]; omega), occTD_Ffam b t (by omega)]
      simp only [add_zero]
      rw [Nat.add_comm]
      exact htEq

lemma hitting_coreTD (b k r β y : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k) (hβ : β < k)
    (hr : r < k) (M : ℕ) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occTD b ((β * b ^ s + u) / k) % M = y ∧
      k + 1 ≤ s := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * (k * b ^ P) + 2 * k with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ s := ⟨_, rfl⟩
  have hsB : s < B := by
    rw [hB]
    exact Nat.lt_pow_self (by omega)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * B) k hkpos
  obtain ⟨d, hd1, hd2, hdchi⟩ := window_occTD b M lo y hb hM0 hy
  have hkd : k * lo ≤ k * d := Nat.mul_le_mul_left k hd1
  have hkd1 : k * (d + 1) ≤ k * lo + 2 * (k * b ^ P) := by
    have hd2' : d < lo + 2 * b ^ P := hd2
    have hd1' : d + 1 ≤ lo + 2 * b ^ P := by omega
    have h := Nat.mul_le_mul_left k hd1'
    have e : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
    rw [e] at h
    exact h
  have hkd2 : k * (d + 1) = k * d + k := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = k * d + r - β * B := ⟨_, rfl⟩
  have hβB : β * B ≤ k * d + r := by omega
  have hsum : β * B + u = k * d + r := by omega
  have hu' : u < B := by omega
  refine ⟨s, u, by rw [← hB]; exact hu', ?_, ?_, by omega⟩
  · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
    exact hdchi

lemma mem_cons_b (b M R m r N d : ℕ) (hb : 3 ≤ b) (hm : 0 < m) (hd : d < b)
    (w : List (Fin b)) :
    (⟨d, hd⟩ : Fin b) :: w ∈ qTD b M R m r N ↔ w ∈ qTD b M R m r (N * b + d) := by
  have hlen : ((⟨d, hd⟩ : Fin b) :: w).length = w.length + 1 := by simp
  have hval : val b ((⟨d, hd⟩ : Fin b) :: w) = d * b ^ w.length + val b w := by
    have h := val_append b [(⟨d, hd⟩ : Fin b)] w
    have hval1 : val b [(⟨d, hd⟩ : Fin b)] = d := by simp [val]
    rw [hval1] at h
    simpa [List.cons_append] using h
  rw [mem_qTD_iff, mem_qTD_iff, hlen, hval]
  have heq : N * b ^ (w.length + 1) + (d * b ^ w.length + val b w) =
      (N * b + d) * b ^ w.length + val b w := by
    rw [pow_succ]; ring
  rw [heq]

lemma eq_of_mod_eq_k (b k u j j' r : ℕ) (hkpos : 0 < k) (hk : Nat.Coprime k b)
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

lemma exists_yv_add (c R M : ℕ) (hM : 0 < M) (hR : R < M) :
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

lemma delta_pos (b k : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b) :
    1 ≤ k * (b - 1) - b * thresh b k ∧ k * (b - 1) - b * thresh b k < b := by
  obtain ⟨h1, h2⟩ := thresh_bounds b k hb hk
  have hne : b * thresh b k ≠ k * (b - 1) := by
    intro heq
    have hdvd1 : b ∣ k * (b - 1) := ⟨thresh b k, heq.symm⟩
    have hcop : Nat.Coprime b k := hk.symm
    have hdvd2 : b ∣ b - 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd1
    have hpos : 0 < b - 1 := by omega
    have hlt : b ≤ b - 1 := Nat.le_of_dvd hpos hdvd2
    omega
  have h2' : b * (thresh b k + 1) = b * thresh b k + b := by ring
  constructor <;> omega

lemma carry_at_thresh (b k d : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b)
    (hd : d < b) (hkpos : 0 < k) :
    (b * thresh b k + d) / k = b - 1 ↔ k * (b - 1) - b * thresh b k ≤ d := by
  have htlt : thresh b k < k := by
    unfold thresh
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hkpos
  rw [carry_eq_c_iff b k (thresh b k) d htlt hd]
  obtain ⟨h1, h2⟩ := thresh_bounds b k hb hk
  have h2' : b * (thresh b k + 1) = b * thresh b k + b := by ring
  have hub : b * thresh b k + d < k * b := by
    have h3 : b * thresh b k + b ≤ k * b := by
      have h4 : thresh b k + 1 ≤ k := by omega
      calc b * (thresh b k + 1) ≤ b * k := Nat.mul_le_mul_left b h4
        _ = k * b := by ring
    omega
  constructor
  · rintro ⟨hlo, -⟩
    omega
  · intro hge
    constructor
    · omega
    · exact hub

lemma necc_same_layer_ne (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (hβh : (N % k) ≠ thresh b k)
    (h : qTD b M R k r N = qTD b M R k r N') :
    N % k = N' % k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_add
    ((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1 *
      (if thresh b k < (N % k) then 1 else 0)) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreTD b k r (N % k) yv hb hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hPN : v ∈ qTD b M R k r N := by
    rw [accept_of_coord b M R k r N (by omega) hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hdig := digit_eq_c_iff b k (N % k) s u hb hk (Nat.mod_lt _ hkpos) (by omega) hu hβh
    have hbnd : (if ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = b - 1 ∧
        (xsOf b M (N / k)).2.1 = 1 then 1 else 0) =
        (xsOf b M (N / k)).2.1 * (if thresh b k < (N % k) then 1 else 0) := by
      by_cases hgt : thresh b k < (N % k)
      · have hdigc : ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = b - 1 := hdig.2 hgt
        rw [if_pos hgt]
        by_cases hk1 : (xsOf b M (N / k)).2.1 = 1
        · rw [if_pos ⟨hdigc, hk1⟩, hk1]
        · have hk0 : (xsOf b M (N / k)).2.1 = 0 := by
            have hlt : (xsOf b M (N / k)).2.1 < 2 := xsOf_kmp_lt b M _
            omega
          rw [if_neg (by simp [hk0]), hk0]
      · have hdigc : ¬ ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = b - 1 :=
          fun hc => hgt (hdig.1 hc)
        rw [if_neg hgt]
        simp [hdigc]
    rw [hbnd]
    have heq : occTD b (((N % k) * b ^ s + u) / k) =
        M * (occTD b (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occTD b (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOf b M (N / k)).2.2 +
        (M * (occTD b (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOf b M (N / k)).2.1 * (if thresh b k < (N % k) then 1 else 0) =
        (((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1 *
          (if thresh b k < (N % k) then 1 else 0)) + yv) +
        M * (occTD b (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  have hPN' : v ∈ qTD b M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b M R k r N' (by omega) hkpos v, hvlen, hvval] at hPN'
  obtain ⟨hmodP, -⟩ := hPN'
  exact eq_of_mod_eq_k b k u (N % k) (N' % k) r hkpos hk
    (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) s hmod hmodP

lemma necc_eff_eq (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ) (hβh : (N % k) ≠ thresh b k)
    (h : qTD b M R k r N = qTD b M R k r N') :
    effCnt b M k (N % k) (xsOf b M (N / k)) =
      effCnt b M k (N' % k) (xsOf b M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hlayer : N % k = N' % k := necc_same_layer_ne b M R k r hb hM hR hk hr N N' hβh h
  have hβh' : (N' % k) ≠ thresh b k := by rw [← hlayer]; exact hβh
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_add
    (effCnt b M k (N % k) (xsOf b M (N / k))) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreTD b k r (N % k) yv hb hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hbnd : ∀ (X : ℕ) (hX : (X % k) ≠ thresh b k),
      (if ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = b - 1 ∧
          (xsOf b M (X / k)).2.1 = 1 then 1 else 0) =
        (xsOf b M (X / k)).2.1 * (if thresh b k < (X % k) then 1 else 0) := by
    intro X hX
    have hdig := digit_eq_c_iff b k (X % k) s u hb hk (Nat.mod_lt _ hkpos) (by omega) hu hX
    by_cases hgt : thresh b k < (X % k)
    · have hdigc : ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = b - 1 := hdig.2 hgt
      rw [if_pos hgt]
      by_cases hk1 : (xsOf b M (X / k)).2.1 = 1
      · rw [if_pos ⟨hdigc, hk1⟩, hk1]
      · have hk0 : (xsOf b M (X / k)).2.1 = 0 := by
          have hlt : (xsOf b M (X / k)).2.1 < 2 := xsOf_kmp_lt b M _
          omega
        rw [if_neg (by simp [hk0]), hk0]
    · have hdigc : ¬ ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = b - 1 :=
        fun hc => hgt (hdig.1 hc)
      rw [if_neg hgt]
      simp [hdigc]
  have hPN : v ∈ qTD b M R k r N := by
    rw [accept_of_coord b M R k r N (by omega) hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    rw [hbnd N hβh]
    have heffN : effCnt b M k (N % k) (xsOf b M (N / k)) =
        ((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1 *
          (if thresh b k < (N % k) then 1 else 0)) % M := effCnt_xsOf b M k _ _
    have heq : occTD b (((N % k) * b ^ s + u) / k) =
        M * (occTD b (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occTD b (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOf b M (N / k)).2.2 +
        (M * (occTD b (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOf b M (N / k)).2.1 * (if thresh b k < (N % k) then 1 else 0) =
        (((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1 *
          (if thresh b k < (N % k) then 1 else 0)) + yv) +
        M * (occTD b (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    have hmod_eq : (((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1 *
        (if thresh b k < (N % k) then 1 else 0)) + yv) % M =
        (((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1 *
        (if thresh b k < (N % k) then 1 else 0)) % M + yv) % M := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM]
    rw [hmod_eq, ← heffN]
    exact hyvEq
  have hPN' : v ∈ qTD b M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b M R k r N' (by omega) hkpos v, hvlen, hvval] at hPN'
  obtain ⟨-, h2'⟩ := hPN'
  rw [hbnd N' hβh'] at h2'
  rw [← hlayer] at h2'
  have heffN' : effCnt b M k (N' % k) (xsOf b M (N' / k)) =
      ((xsOf b M (N' / k)).2.2 + (xsOf b M (N' / k)).2.1 *
        (if thresh b k < (N' % k) then 1 else 0)) % M := effCnt_xsOf b M k _ _
  have heq : occTD b (((N % k) * b ^ s + u) / k) =
      M * (occTD b (((N % k) * b ^ s + u) / k) / M) + yv := by
    have hdm := Nat.div_add_mod (occTD b (((N % k) * b ^ s + u) / k)) M
    rw [hocc] at hdm; omega
  rw [heq] at h2'
  have hδeq : (if thresh b k < (N' % k) then 1 else 0) =
      (if thresh b k < (N % k) then 1 else 0) := by rw [hlayer]
  rw [hδeq] at heffN'
  have hswap : (xsOf b M (N' / k)).2.2 +
      (M * (occTD b (((N % k) * b ^ s + u) / k) / M) + yv) +
      (xsOf b M (N' / k)).2.1 * (if thresh b k < (N % k) then 1 else 0) =
      (((xsOf b M (N' / k)).2.2 + (xsOf b M (N' / k)).2.1 *
        (if thresh b k < (N % k) then 1 else 0)) + yv) +
      M * (occTD b (((N % k) * b ^ s + u) / k) / M) := by ring
  rw [hswap, Nat.add_mul_mod_self_left] at h2'
  rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM, ← heffN'] at h2'
  have hA : (effCnt b M k (N % k) (xsOf b M (N / k)) + yv) % M = R := hyvEq
  have hB : (effCnt b M k (N' % k) (xsOf b M (N' / k)) + yv) % M = R := h2'
  have hmodeq : (effCnt b M k (N % k) (xsOf b M (N / k)) + yv) ≡
      (effCnt b M k (N' % k) (xsOf b M (N' / k)) + yv) [MOD M] := by
    unfold Nat.ModEq
    rw [hA, hB]
  have hcancel := Nat.ModEq.add_right_cancel' yv hmodeq
  have h1 : (effCnt b M k (N % k) (xsOf b M (N / k))) % M =
      (effCnt b M k (N' % k) (xsOf b M (N' / k))) % M := hcancel
  have hlt1 : effCnt b M k (N % k) (xsOf b M (N / k)) < M := Nat.mod_lt _ hM0
  have hlt2 : effCnt b M k (N' % k) (xsOf b M (N' / k)) < M := Nat.mod_lt _ hM0
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1

lemma cnt_eq_of_t (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hkcop : Nat.Coprime k b) (hr : r < k) :
    ∀ A B : ℕ, (A % k) = thresh b k → (B % k) = thresh b k →
      qTD b M R k r A = qTD b M R k r B →
      (xsOf b M (A / k)).2.2 = (xsOf b M (B / k)).2.2 := by
  intro A B hAβ hBβ hAB
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hkcop
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hsucc0 : ∀ (X : ℕ) (w : List (Fin b)),
      w ∈ qTD b M R k r (X * b) ↔ (⟨0, by omega⟩ : Fin b) :: w ∈ qTD b M R k r X := by
    intro X w
    have h := mem_cons_b b M R k r X 0 (by omega) hkpos (by omega) w
    simpa using h.symm
  have hAB0 : qTD b M R k r (A * b) = qTD b M R k r (B * b) := by
    ext w
    rw [hsucc0, hsucc0, hAB]
  by_cases hk1 : k = 1
  · subst hk1
    have hb2 : (2 : ℕ) ≤ b := by omega
    have ht0 : thresh b 1 = 0 := by
      unfold thresh
      simp only [Nat.one_mul]
      exact Nat.div_eq_of_lt (by omega)
    rw [ht0] at hAβ hBβ
    obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_add ((xsOf b M A).2.2) R M hM0 hR
    obtain ⟨d0, hd0lo, hd0hi, hd0occ⟩ := window_occTD b M 0 yv hb hM0 hyvM
    -- k=1, r=0 (hr : r < 1), β=0: u = d0, s = P+1 with P = 4M+4
    have hr0 : r = 0 := by omega
    set s : ℕ := (4 * M + 4) + 1 with hsdef
    set u : ℕ := d0 with hudef
    have hu : u < b ^ s := by
      have h1 : d0 < 2 * b ^ (4 * M + 4) := by simpa using hd0hi
      have h2 : (2 : ℕ) * b ^ (4 * M + 4) ≤ b ^ ((4 * M + 4) + 1) := by
        have e : b ^ ((4 * M + 4) + 1) = b ^ (4 * M + 4) * b := pow_succ _ _
        rw [e]
        calc (2 : ℕ) * b ^ (4 * M + 4) ≤ b * b ^ (4 * M + 4) :=
              Nat.mul_le_mul_right _ (by omega : (2:ℕ) ≤ b)
          _ = b ^ (4 * M + 4) * b := by ring
      rw [hsdef]
      omega
    have hmod : (0 * b ^ s + u) % 1 = r := by rw [hr0]; exact Nat.mod_one _
    have hocc : occTD b ((0 * b ^ s + u) / 1) % M = yv := by
      simp only [Nat.zero_mul, Nat.zero_add, Nat.div_one]
      exact hd0occ
    have hsge : 1 + 1 ≤ s := by omega
    obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
    have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
    have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
    have hdigA : ¬ ((A % 1) * b ^ s + u) / 1 / b ^ (s - 1) % b = b - 1 := by
      simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
      have hs1 : s - 1 = 4 * M + 4 := by omega
      rw [hs1]
      have hlt2 : u / b ^ (4 * M + 4) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (4 * M + 4)),
          Nat.mul_comm 2 (b ^ (4 * M + 4))]
        rw [hudef]
        have h1 : d0 < 2 * b ^ (4 * M + 4) := by simpa using hd0hi
        calc d0 < 2 * b ^ (4 * M + 4) := h1
          _ = b ^ (4 * M + 4) * 2 := by ring
      have hmod2 : (u / b ^ (4 * M + 4)) % b = u / b ^ (4 * M + 4) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod2]
      omega
    have haccA : v ∈ qTD b M R 1 r A := by
      rw [accept_of_coord b M R 1 r A (by omega) (by norm_num) v, hvlen, hvval]
      refine ⟨by rw [hr0]; exact Nat.mod_one _, ?_⟩
      have hne : ¬ (((A % 1) * b ^ s + u) / 1 / b ^ (s - 1) % b = b - 1 ∧
          (xsOf b M (A / 1)).2.1 = 1) := fun hc => hdigA hc.1
      rw [if_neg hne]
      have heq : occTD b (((A % 1) * b ^ s + u) / 1) =
          M * (occTD b (((A % 1) * b ^ s + u) / 1) / M) + yv := by
        have hdm := Nat.div_add_mod (occTD b (((A % 1) * b ^ s + u) / 1)) M
        have hocc' : occTD b (((A % 1) * b ^ s + u) / 1) % M = yv := by
          simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
          simpa using hocc
        rw [hocc'] at hdm; omega
      rw [heq]
      have h3 : (xsOf b M (A / 1)).2.2 +
          (M * (occTD b (((A % 1) * b ^ s + u) / 1) / M) + yv) + 0 =
          ((xsOf b M (A / 1)).2.2 + yv) + M * (occTD b (((A % 1) * b ^ s + u) / 1) / M) := by ring
      rw [h3, Nat.add_mul_mod_self_left]
      have hdivA : (A / 1) = A := Nat.div_one A
      rw [hdivA]
      exact hyvEq
    have haccB : v ∈ qTD b M R 1 r B := by rw [← hAB]; exact haccA
    rw [accept_of_coord b M R 1 r B (by omega) (by norm_num) v, hvlen, hvval] at haccB
    obtain ⟨-, h2'⟩ := haccB
    have hdigB : ¬ ((B % 1) * b ^ s + u) / 1 / b ^ (s - 1) % b = b - 1 := by
      simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add] at hdigA ⊢
      exact hdigA
    have hneB : ¬ (((B % 1) * b ^ s + u) / 1 / b ^ (s - 1) % b = b - 1 ∧
        (xsOf b M (B / 1)).2.1 = 1) := fun hc => hdigB hc.1
    rw [if_neg hneB] at h2'
    have heqB : occTD b (((B % 1) * b ^ s + u) / 1) =
        M * (occTD b (((B % 1) * b ^ s + u) / 1) / M) + yv := by
      have hdm := Nat.div_add_mod (occTD b (((B % 1) * b ^ s + u) / 1)) M
      have hocc' : occTD b (((B % 1) * b ^ s + u) / 1) % M = yv := by
        simp only [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
        simpa using hocc
      rw [hocc'] at hdm; omega
    rw [heqB] at h2'
    have h3B : (xsOf b M (B / 1)).2.2 +
        (M * (occTD b (((B % 1) * b ^ s + u) / 1) / M) + yv) + 0 =
        ((xsOf b M (B / 1)).2.2 + yv) + M * (occTD b (((B % 1) * b ^ s + u) / 1) / M) := by ring
    rw [h3B, Nat.add_mul_mod_self_left] at h2'
    have hdivB : (B / 1) = B := Nat.div_one B
    rw [hdivB] at h2'
    have hdivA : (A / 1) = A := Nat.div_one A
    rw [hdivA]
    have hltA : (xsOf b M A).2.2 < M := xsOf_cnt_lt b M A hM0
    have hltB : (xsOf b M B).2.2 < M := xsOf_cnt_lt b M B hM0
    have hmodeq : (xsOf b M A).2.2 ≡ (xsOf b M B).2.2 [MOD M] := by
      have h1 : ((xsOf b M A).2.2 + yv) ≡ ((xsOf b M B).2.2 + yv) [MOD M] := by
        unfold Nat.ModEq
        rw [hyvEq, h2']
      exact Nat.ModEq.add_right_cancel' yv h1
    have e1 : (xsOf b M A).2.2 % M = (xsOf b M B).2.2 % M := hmodeq
    rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at e1
    rw [Nat.div_one]
    exact e1
  · -- k≥2：t≥1。喂 0：新层 β₁=(b*t)%k。t≥1 且 t<k ⟹ β₁≠t（b*t 必严格小于 k*t，
    -- 且 (b*t)%k=t 只可能当 k ∣ b*t-t=(b-1)t；由 coprime 与 thresh_lt 排除；
    -- 直接由 b*t ≤ k*(b-1) < k*b 且 β₁∈[0,k)，若 β₁=t 则 b*t≡t (mod k)，
    -- 即 k ∣ (b-1)t；因 gcd(k,b)=1 且 t=k*(b-1)/b<k，有 k∤(b-1) 且… 用数值界：
    -- (b*t)%k = t ⟺ k ∣ (b-1)*t；又 0<(b-1)*t<k*(b-1)，可能整除。改走：
    -- 新层 β₁=(b*t)%k 与 t 的关系由 carry 数字 0<c 决定 kmp'=0，
    -- 新 eff 在 β₁≠t 时展开为 cnt；若 β₁=t 则新层仍是 t、kmp'=0，
    -- 此时 cnt 由 hitting 的 β₁=t 支同样给出（digit 分支由 β₁=t 的
    -- u 首位二分：取非 c 侧）。为统一处理：新层同商后若 β₁≠t 用
    -- necc_eff_eq；若 β₁=t（只在 k=1 出现，已单独处理 k≥2 时
    -- (b*t)%k=t 蕴含 k∣(b-1)t 且 t≥1、t<k、gcd((b-1),k)=1 蕴含 k∣t，矛盾）
    -- 故 k≥2 时 β₁≠t。
    have htpos : 0 < thresh b k := (thresh_pos_iff b k hb hkcop).2 (by omega)
    have htlt : thresh b k < k := by
      unfold thresh
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hkpos
    have hsucc_digit : ∀ (X : ℕ) (d : ℕ) (hd : d < b) (w : List (Fin b)),
        w ∈ qTD b M R k r (X * b + d) ↔ (⟨d, hd⟩ : Fin b) :: w ∈ qTD b M R k r X := by
      intro X d hd w
      exact (mem_cons_b b M R k r X d (by omega) hkpos hd w).symm
    -- 新 eff 展开引理：任意 X，层 β₁=(b*(X%k))%k、carry κ=0 时新 eff = cnt(X)
    obtain ⟨hδlo, hδhi⟩ := delta_pos b k hb hkcop
    set δ0 : ℕ := k * (b - 1) - b * thresh b k with hδ0def
    have hδ0ge1 : 1 ≤ δ0 := hδlo
    have hδ0ltb : δ0 < b := hδhi
    -- 通用 digit 后继：d<δ0 时 carry≠c，kmp'=0、cnt'=cnt，新 eff=cnt
    have hstepEff : ∀ (X d : ℕ), (X % k) = thresh b k → d < δ0 → d < b →
        effCnt b M k ((X * b + d) % k) (xsOf b M ((X * b + d) / k)) =
          (xsOf b M (X / k)).2.2 := by
      intro X d hXβ hdδ hdb
      have hk0 : 0 < k := hkpos
      have hcarry_lt : (b * (X % k) + d) / k < b := by
        rw [Nat.div_lt_iff_lt_mul hk0]
        have h2 : X % k < k := Nat.mod_lt _ hk0
        nlinarith
      have hcarry_ne : (b * (X % k) + d) / k ≠ b - 1 := by
        rw [hXβ]
        intro hc
        have hle := (carry_at_thresh b k d hb hkcop hdb hk0).1 hc
        omega
      have hdiv1 : (X * b + d) / k = (X / k) * b + (b * (X % k) + d) / k := by
        have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
        have e : X * b + d = k * ((X / k) * b) + (b * (X % k) + d) := by
          have h2 : X * b + d = (k * (X / k) + X % k) * b + d :=
            congrArg (fun x : ℕ => x * b + d) hdm.symm
          rw [h2]; ring
        rw [e, Nat.mul_add_div hk0]
      have hstate : xsOf b M ((X * b + d) / k) =
          feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k) := by
        have h := coord_step b M k X d (by omega) hk0 hdb
        have h2 := congrArg Prod.snd h
        simp only [coord] at h2
        exact h2
      have hkmp0 : (feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k)).2.1 = 0 := by
        by_cases hst : (xsOf b M (X / k)).1 = 0
        · simp only [feedDigit, hst, ↓reduceIte]
          by_cases hd0 : (b * (X % k) + d) / k = 0
          · rw [if_pos hd0]
          · rw [if_neg hd0, if_neg hcarry_ne]
        · simp only [feedDigit, if_neg hst, if_neg hcarry_ne]
      have hcnt0 : (feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k)).2.2 =
          (xsOf b M (X / k)).2.2 := by
        by_cases hst : (xsOf b M (X / k)).1 = 0
        · have hx : xsOf b M (X / k) = (0, 0, 0) := by
            by_cases hq0 : X / k = 0
            · rw [hq0]; exact xsOf_zero b M
            · simp [xsOf, hq0] at hst
          rw [hx]
          simp only [feedDigit]
          split_ifs <;> simp
        · have hne : ¬ ((b * (X % k) + d) / k = b - 1) := hcarry_ne
          have h1 : (feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k)) =
              (1, 0, ((xsOf b M (X / k)).2.2) % M) := by
            simp [feedDigit, hst, hne]
          rw [h1]
          simp only [Prod.snd]
          exact Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)
      rw [hstate]
      rw [show feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k) =
            xsOf b M ((X / k) * b + (b * (X % k) + d) / k) from
        feedDigit_xsOf b M (X / k) _ (by omega) hcarry_lt]
      rw [effCnt_xsOf]
      have hkmp0' : (feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k)).2.1 = 0 := hkmp0
      have hcnt0' : (feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + d) / k)).2.2 =
          (xsOf b M (X / k)).2.2 := hcnt0
      rw [← hstate] at hkmp0' hcnt0'
      rw [hdiv1] at hkmp0' hcnt0'
      rw [hkmp0', hcnt0']
      simp [Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)]
    -- 选 digit：δ0≥2 时 d∈{0,1} 必有一落点≠t；δ0=1 时 d=0 落点≠t 或两步
    have hlayer_d : ∀ (X d : ℕ), (X % k) = thresh b k → (X * b + d) % k = (b * thresh b k + d) % k := by
      intro X d hXβ
      have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
      have e : X * b + d = (b * (X % k) + d) + k * ((X / k) * b) := by
        have h2 : X * b + d = (k * (X / k) + X % k) * b + d :=
          congrArg (fun x : ℕ => x * b + d) hdm.symm
        rw [h2]; ring
      rw [e, hXβ]
      rw [show (b * thresh b k + d) + k * (X / k * b) = k * (X / k * b) + (b * thresh b k + d) from
        Nat.add_comm _ _]
      exact Nat.mul_add_mod k (X / k * b) (b * thresh b k + d)
    have hsucc_d : ∀ (X d : ℕ) (hd : d < b) (w : List (Fin b)),
        w ∈ qTD b M R k r (X * b + d) ↔ (⟨d, hd⟩ : Fin b) :: w ∈ qTD b M R k r X := by
      intro X d hd w
      exact (mem_cons_b b M R k r X d (by omega) hkpos hd w).symm
    by_cases hδ1 : δ0 = 1
    · -- δ0=1：d 只能 0。落点 (b*t)%k；若 ≠t 一步解决；若 =t 则 b=k+1（数值核对），
      -- 两步 [0,1]：再喂 δ0=1（carry=c）落层 0，cnt 不变（kmp'=0）。
      by_cases hland : (b * thresh b k + 0) % k = thresh b k
      · -- 两步 [0,1]：中间坐标 Y=X*b（层 t、cnt 不变、kmp'=0），
        -- 再喂数字 1=δ0（carry=c）落层 0，新 cnt = cnt + kmp' = cnt，
        -- eff 在层 0 为 cnt（δ=0）。
        have htwo : ∀ X : ℕ, (X % k) = thresh b k →
            effCnt b M k (((X * b) * b + 1) % k) (xsOf b M (((X * b) * b + 1) / k)) =
              (xsOf b M (X / k)).2.2 ∧ ((X * b) * b + 1) % k ≠ thresh b k := by
          intro X hXβ
          have hstep1 := hstepEff X 0 hXβ (by omega) (by omega)
          -- 中间坐标 Y = X*b：层 t、cnt 不变、kmp'=0
          have hYlayer : (X * b) % k = thresh b k := by
            have hld := hlayer_d X 0 hXβ
            simp only [Nat.add_zero] at hld
            rw [hld]; simpa using hland
          have hYcnt : (xsOf b M ((X * b) / k)).2.2 = (xsOf b M (X / k)).2.2 := by
            have e := hstep1
            rw [effCnt_xsOf] at e
            have hYkmp : (xsOf b M ((X * b) / k)).2.1 = 0 := by
              have hcarry_ne : (b * (X % k) + 0) / k ≠ b - 1 := by
                rw [hXβ]
                intro hc
                have hδ := (carry_at_thresh b k 0 hb hkcop (by omega) hkpos).1 hc
                simp [hδ1] at hδ
                omega
              have hstate : xsOf b M ((X * b) / k) =
                  feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + 0) / k) := by
                have h := coord_step b M k X 0 (by omega) hkpos (by omega)
                have h2 := congrArg Prod.snd h
                simp only [coord] at h2
                exact h2
              rw [hstate]
              by_cases hst : (xsOf b M (X / k)).1 = 0
              · simp only [feedDigit, hst, ↓reduceIte]
                by_cases hd0 : (b * (X % k) + 0) / k = 0
                · rw [if_pos hd0]
                · rw [if_neg hd0, if_neg (by simpa using hcarry_ne)]
              · simp only [feedDigit, if_neg hst]
                rw [if_neg hcarry_ne]
            have hld : (X * b + 0) % k = thresh b k := by
              have htmp := hlayer_d X 0 hXβ
              rwa [hland] at htmp
            rw [hld] at e
            simp only [if_neg (lt_irrefl _), Nat.mul_zero, Nat.add_zero] at e
            rw [Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)] at e
            exact e
          -- 第二步：Y*b+1，数字 1=δ0，carry=c（carry_at_thresh），落层 0
          have hY1layer : (((X * b) * b + 1) % k) = 0 := by
            have hdm : k * (((X * b) / k)) + (X * b) % k = X * b := Nat.div_add_mod (X * b) k
            have e : (X * b) * b + 1 = (b * ((X * b) % k) + 1) + k * (((X * b) / k) * b) := by
              have h2 : (X * b) * b + 1 = (k * (((X * b) / k)) + (X * b) % k) * b + 1 :=
                congrArg (fun x : ℕ => x * b + 1) hdm.symm
              rw [h2]; ring
            rw [e, hYlayer]
            have hkc : b * thresh b k + 1 = k * (b - 1) := by
              have hδ1' : δ0 = 1 := hδ1
              rw [hδ0def] at hδ1'
              have hle : b * thresh b k ≤ k * (b - 1) := (thresh_bounds b k hb hkcop).1
              omega
            rw [hkc]
            have hsum : k * (b - 1) + k * (((X * b) / k) * b) =
                k * ((b - 1) + ((X * b) / k) * b) := by ring
            rw [hsum]
            exact Nat.mul_mod_right _ _
          have htpos2 : 0 < thresh b k := (thresh_pos_iff b k hb hkcop).2 (by omega)
          have hne0 : ((X * b) * b + 1) % k ≠ thresh b k := by
            rw [hY1layer]; omega
          refine ⟨?_, hne0⟩
          -- eff 在层 0：δ=0（t≥1>0），eff = cnt(Y*b+1)；cnt(Y*b+1) = cnt(Y)+kmp'(Y)（carry c）
          have hcarry2 : (b * ((X * b) % k) + 1) / k = b - 1 := by
            rw [hYlayer]
            exact (carry_at_thresh b k 1 hb hkcop (by omega) hkpos).2 (by
              have h1 : δ0 = 1 := hδ1
              rw [hδ0def] at h1
              have hle : b * thresh b k ≤ k * (b - 1) := (thresh_bounds b k hb hkcop).1
              omega)
          have hstate2 : xsOf b M (((X * b) * b + 1) / k) =
              feedDigit b M (xsOf b M ((X * b) / k)) (b - 1) := by
            have h := coord_step b M k (X * b) 1 (by omega) hkpos (by omega)
            have h2 := congrArg Prod.snd h
            simp only [coord] at h2
            rw [hcarry2] at h2
            exact h2
          have hYkmp : (xsOf b M ((X * b) / k)).2.1 = 0 := by
            have hcarry_ne : (b * (X % k) + 0) / k ≠ b - 1 := by
              rw [hXβ]
              intro hc
              have hδ := (carry_at_thresh b k 0 hb hkcop (by omega) hkpos).1 hc
              simp [hδ1] at hδ
              omega
            have hstate : xsOf b M ((X * b) / k) =
                feedDigit b M (xsOf b M (X / k)) ((b * (X % k) + 0) / k) := by
              have h := coord_step b M k X 0 (by omega) hkpos (by omega)
              have h2 := congrArg Prod.snd h
              simp only [coord] at h2
              exact h2
            rw [hstate]
            by_cases hst : (xsOf b M (X / k)).1 = 0
            · simp only [feedDigit, hst, ↓reduceIte]
              by_cases hd0 : (b * (X % k) + 0) / k = 0
              · rw [if_pos hd0]
              · rw [if_neg hd0, if_neg (by simpa using hcarry_ne)]
            · simp only [feedDigit, if_neg hst]
              rw [if_neg hcarry_ne]
          have hcnt2 : (xsOf b M (((X * b) * b + 1) / k)).2.2 =
              (xsOf b M (X / k)).2.2 := by
            rw [hstate2]
            by_cases hst : (xsOf b M ((X * b) / k)).1 = 0
            · have hx : xsOf b M ((X * b) / k) = (0, 0, 0) := by
                by_cases hq0 : (X * b) / k = 0
                · rw [hq0]; exact xsOf_zero b M
                · simp [xsOf, hq0] at hst
              rw [hx]
              have hb1' : b - 1 ≠ 0 := by omega
              simp only [feedDigit, ↓reduceIte, hb1']
              rw [← hYcnt, hx]
            · have h1' : (feedDigit b M (xsOf b M ((X * b) / k)) (b - 1)) =
                  (1, 1, ((xsOf b M ((X * b) / k)).2.2 +
                    (xsOf b M ((X * b) / k)).2.1) % M) := by
                simp [feedDigit, hst]
              rw [h1', hYkmp, hYcnt]
              simp [Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)]
          rw [effCnt_xsOf, hY1layer]
          simp [hcnt2, Nat.mod_eq_of_lt (xsOf_cnt_lt b M _ hM0)]
        have hAB2 : qTD b M R k r ((A * b) * b + 1) = qTD b M R k r ((B * b) * b + 1) := by
          ext w
          rw [hsucc_d ((A * b)) 1 (by omega), hsucc_d ((B * b)) 1 (by omega)]
          rw [show (A * b : ℕ) = A * b + 0 by rw [Nat.add_zero],
              show (B * b : ℕ) = B * b + 0 by rw [Nat.add_zero]]
          rw [hsucc_d A 0 (by omega), hsucc_d B 0 (by omega), hAB]
        have heff0 := necc_eff_eq b M R k r hb hM hR hkcop hr ((A * b) * b + 1) ((B * b) * b + 1)
          (htwo A hAβ).2 hAB2
        rw [(htwo A hAβ).1, (htwo B hBβ).1] at heff0
        exact heff0
      · -- 一步 d=0
        have hne1 : ((A * b) % k) ≠ thresh b k := by
          have hld := hlayer_d A 0 hAβ
          simp only [Nat.add_zero] at hld
          rw [hld]
          simpa using hland
        have hABd : qTD b M R k r (A * b + 0) = qTD b M R k r (B * b + 0) := by
          ext w
          rw [hsucc_d A 0 (by omega), hsucc_d B 0 (by omega), hAB]
        have heff0 := necc_eff_eq b M R k r hb hM hR hkcop hr (A * b + 0) (B * b + 0)
          (by simpa using hne1) hABd
        rw [hstepEff A 0 hAβ (by omega) (by omega),
          hstepEff B 0 hBβ (by omega) (by omega)] at heff0
        exact heff0
    · -- δ0≥2：d∈{0,1} 选落点≠t
      have hδge2 : 2 ≤ δ0 := by omega
      obtain ⟨d, hdδ, hdb, hland⟩ : ∃ d, d < δ0 ∧ d < b ∧ (b * thresh b k + d) % k ≠ thresh b k := by
        by_cases h0 : (b * thresh b k + 0) % k ≠ thresh b k
        · exact ⟨0, by omega, by omega, h0⟩
        · refine ⟨1, by omega, by omega, ?_⟩
          intro h1bad
          have h0eq : (b * thresh b k + 0) % k = thresh b k := by
            push_neg at h0; exact h0
          have hsucc1 : (b * thresh b k + 1) % k = ((b * thresh b k + 0) % k + 1) % k := by
            have hk2 : 2 ≤ k := by omega
            rw [show b * thresh b k + 1 = (b * thresh b k + 0) + 1 from by ring,
              Nat.add_mod, Nat.mod_eq_of_lt (by omega : (1:ℕ) < k)]
          rw [h0eq] at hsucc1
          rw [hsucc1] at h1bad
          have htlt2 : thresh b k < k := by
            unfold thresh
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
            exact Nat.mul_lt_mul_of_pos_left (by omega) hkpos
          have hmod1 : (thresh b k + 1) % k = thresh b k + 1 ∨ thresh b k + 1 = k := by
            by_cases hc : thresh b k + 1 < k
            · left; exact Nat.mod_eq_of_lt hc
            · right; omega
          rcases hmod1 with hm | hm
          · rw [hm] at h1bad; omega
          · rw [hm, Nat.mod_self] at h1bad
            have htpos2 : 0 < thresh b k := (thresh_pos_iff b k hb hkcop).2 (by omega)
            omega
      have hne1 : ((A * b + d) % k) ≠ thresh b k := by
        rw [hlayer_d A d hAβ]
        exact hland
      have hABd : qTD b M R k r (A * b + d) = qTD b M R k r (B * b + d) := by
        ext w
        rw [hsucc_d A d hdb, hsucc_d B d hdb, hAB]
      have heff0 := necc_eff_eq b M R k r hb hM hR hkcop hr (A * b + d) (B * b + d) hne1 hABd
      rw [hstepEff A d hAβ hdδ hdb, hstepEff B d hBβ hdδ hdb] at heff0
      exact heff0

/-- 必要性：同商 ⟹ 同键。路线：β≠t 支由 `necc_same_layer_ne`/`necc_eff_eq`
与空词 accbit；t 层由 `cnt_eq_of_t` 与数字 δ0 后继（δ0=kc−bt∈[1,b−1]，
carry=c、落层 0≠t（k≥2）时用 `necc_eff_eq`，k=1 时 t=0 自引用）分离 kmp。 -/
theorem copKey_necc (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (h : qTD b M R k r N = qTD b M R k r N') :
    copKey b M R k r (N % k) (xsOf b M (N / k)) =
      copKey b M R k r (N' % k) (xsOf b M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨hδlo, hδhi⟩ := delta_pos b k hb hk
  set δ0 : ℕ := k * (b - 1) - b * thresh b k with hδ0def
  have hδ0lt : δ0 < b := hδhi
  have hδ0pos : 1 ≤ δ0 := hδlo
  by_cases ht : (N % k) = thresh b k
  · -- t 层
    have hlayer : (N' % k) = thresh b k := by
      -- 同层性：数字 δ0 的后继层为 0；若 N' 层 ≠ t，先由 eff 分离得矛盾
      -- （下证：N' 层 β' 与 t 的后继 eff 对比）。直接由假设 h 与
      -- `necc_same_layer_ne` 的 contrapositive：若 N'%k≠t，则 N%k≠t（同层
      -- 引理对称）矛盾。故先证 N'%k=t：假设 ≠t，由 necc_eff_eq 于 (N',N)
      -- 得层相等，N%k=N'%k≠t 矛盾。
      by_contra hne
      have h1 : N' % k = N % k := necc_same_layer_ne b M R k r hb hM hR hk hr N' N hne h.symm
      exact hne (h1.trans ht)
    have hcnt : (xsOf b M (N / k)).2.2 = (xsOf b M (N' / k)).2.2 :=
      cnt_eq_of_t b M R k r hb hM hR hk hr N N' ht hlayer h
    -- kmp 分离：喂数字 δ0，后继层 0、carry=c，新 cnt'=(cnt+kmp)%M
    have hsuccδ : ∀ (X : ℕ) (w : List (Fin b)),
        w ∈ qTD b M R k r (X * b + δ0) ↔
        (⟨δ0, hδ0lt⟩ : Fin b) :: w ∈ qTD b M R k r X := by
      intro X w
      exact (mem_cons_b b M R k r X δ0 (by omega) hkpos hδ0lt w).symm
    have hABδ : qTD b M R k r (N * b + δ0) = qTD b M R k r (N' * b + δ0) := by
      ext w
      rw [hsuccδ, hsuccδ, h]
    have hnewlayer : ∀ X : ℕ, (X % k) = thresh b k → (X * b + δ0) % k = 0 := by
      intro X hXβ
      have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
      have h1 : X * b + δ0 = (b * (X % k) + δ0) + k * ((X / k) * b) := by
        have h2 : X * b + δ0 = (k * (X / k) + X % k) * b + δ0 :=
          congrArg (fun x : ℕ => x * b + δ0) hdm.symm
        rw [h2]; ring
      rw [h1, hXβ]
      have hkc : b * thresh b k + δ0 = k * (b - 1) := by
        rw [hδ0def]
        have hle : b * thresh b k ≤ k * (b - 1) := (thresh_bounds b k hb hk).1
        omega
      rw [hkc]
      have hsum : k * (b - 1) + k * (X / k * b) = k * ((b - 1) + (X / k) * b) := by ring
      rw [hsum]
      exact Nat.mul_mod_right _ _
    have hnewcnt : ∀ X : ℕ, (X % k) = thresh b k →
        (xsOf b M ((X * b + δ0) / k)).2.2 =
          ((xsOf b M (X / k)).2.2 + (xsOf b M (X / k)).2.1) % M := by
      intro X hXβ
      have hcarry : (b * (X % k) + δ0) / k = b - 1 := by
        rw [hXβ]
        exact (carry_at_thresh b k δ0 hb hk hδ0lt hkpos).2 (by omega)
      have hdiv1 : (X * b + δ0) / k = (X / k) * b + (b - 1) := by
        have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
        have h1 : X * b + δ0 = k * ((X / k) * b + (b - 1)) + (b * (X % k) + δ0 - k * (b - 1)) := by
          have h2 : X * b + δ0 = (k * (X / k) + X % k) * b + δ0 :=
            congrArg (fun x : ℕ => x * b + δ0) hdm.symm
          rw [h2, hXβ]
          have hkc : b * thresh b k + δ0 = k * (b - 1) := by
            rw [hδ0def]
            have hle : b * thresh b k ≤ k * (b - 1) := (thresh_bounds b k hb hk).1
            omega
          ring_nf
          have hkc2 : thresh b k * b + δ0 = k * (b - 1) := by
            rw [Nat.mul_comm]; exact hkc
          omega
        rw [h1]
        have hrem : b * (X % k) + δ0 - k * (b - 1) < k := by
          rw [hXβ]
          have hkc : b * thresh b k + δ0 = k * (b - 1) := by
            rw [hδ0def]
            have hle : b * thresh b k ≤ k * (b - 1) := (thresh_bounds b k hb hk).1
            omega
          rw [hkc, Nat.sub_self]
          exact hkpos
        rw [Nat.mul_add_div hkpos, Nat.div_eq_of_lt hrem, add_zero]
      have hstate : xsOf b M ((X * b + δ0) / k) =
          feedDigit b M (xsOf b M (X / k)) (b - 1) := by
        rw [hdiv1]
        exact (feedDigit_xsOf b M (X / k) (b - 1) (by omega) (by omega)).symm
      rw [hstate]
      by_cases hst : (xsOf b M (X / k)).1 = 0
      · have hx : xsOf b M (X / k) = (0, 0, 0) := by
          by_cases hq0 : X / k = 0
          · rw [hq0]; exact xsOf_zero b M
          · simp [xsOf, hq0] at hst
        rw [hx]
        have hb1 : b - 1 ≠ 0 := by omega
        simp [feedDigit, hb1]
      · have h1 : (feedDigit b M (xsOf b M (X / k)) (b - 1)) =
            (1, 1, ((xsOf b M (X / k)).2.2 + (xsOf b M (X / k)).2.1) % M) := by
          simp [feedDigit, hst]
        rw [h1]
    have hsum : ((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1) % M =
        ((xsOf b M (N' / k)).2.2 + (xsOf b M (N' / k)).2.1) % M := by
      by_cases hk1 : k = 1
      · subst hk1
        have ht0 : thresh b 1 = 0 := by
          unfold thresh
          simp only [Nat.one_mul]
          exact Nat.div_eq_of_lt (by omega)
        have h1 : (xsOf b M ((N * b + δ0) / 1)).2.2 =
            (xsOf b M ((N' * b + δ0) / 1)).2.2 :=
          cnt_eq_of_t b M R 1 r hb hM hR hk hr (N * b + δ0) (N' * b + δ0)
            (by rw [hnewlayer N ht]; simp [ht0]) (by rw [hnewlayer N' hlayer]; simp [ht0]) hABδ
        rw [hnewcnt N ht, hnewcnt N' hlayer] at h1
        exact h1
      · have htpos : 0 < thresh b k := (thresh_pos_iff b k hb hk).2 (by omega)
        have hne0 : ((N * b + δ0) % k) ≠ thresh b k := by
          rw [hnewlayer N ht]
          omega
        have heff1 := necc_eff_eq b M R k r hb hM hR hk hr (N * b + δ0) (N' * b + δ0) hne0 hABδ
        rw [hnewlayer N ht, hnewlayer N' hlayer] at heff1
        have hEff0 : ∀ q : ℕ, effCnt b M k 0 (xsOf b M q) = (xsOf b M q).2.2 := by
          intro q
          rw [effCnt_xsOf]
          simp [Nat.mod_eq_of_lt (xsOf_cnt_lt b M q hM0)]
        rw [hEff0, hEff0, hnewcnt N ht, hnewcnt N' hlayer] at heff1
        exact heff1
    have hkmp : (xsOf b M (N / k)).2.1 = (xsOf b M (N' / k)).2.1 := by
      have hlt1 : (xsOf b M (N / k)).2.1 < 2 := xsOf_kmp_lt b M _
      have hlt2 : (xsOf b M (N' / k)).2.1 < 2 := xsOf_kmp_lt b M _
      have hmodeq : (xsOf b M (N / k)).2.1 ≡ (xsOf b M (N' / k)).2.1 [MOD M] := by
        have h1 : ((xsOf b M (N / k)).2.2 + (xsOf b M (N / k)).2.1) ≡
            ((xsOf b M (N / k)).2.2 + (xsOf b M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [← hcnt] at hsum
          exact hsum
        exact Nat.ModEq.add_left_cancel' _ h1
      have e1 : (xsOf b M (N / k)).2.1 % M = (xsOf b M (N' / k)).2.1 % M := hmodeq
      have hk1ltM : (xsOf b M (N / k)).2.1 < M := lt_of_lt_of_le hlt1 (by omega)
      have hk2ltM : (xsOf b M (N' / k)).2.1 < M := lt_of_lt_of_le hlt2 (by omega)
      rw [Nat.mod_eq_of_lt hk1ltM, Nat.mod_eq_of_lt hk2ltM] at e1
      exact e1
    simp only [copKey, ht, hlayer, ↓reduceIte, xsOf_cnt_eq, xsOf_kmp_eq]
    rw [hcnt, hkmp]
  · -- β≠t 支
    have hlayer : N % k = N' % k := necc_same_layer_ne b M R k r hb hM hR hk hr N N' ht h
    have hβh' : (N' % k) ≠ thresh b k := by rw [← hlayer]; exact ht
    have heffEq : effCnt b M k (N % k) (xsOf b M (N / k)) =
        effCnt b M k (N' % k) (xsOf b M (N' / k)) :=
      necc_eff_eq b M R k r hb hM hR hk hr N N' ht h
    by_cases hcond : (N % k) = r ∧ thresh b k < r
    · have hcond' : (N' % k) = r ∧ thresh b k < r := by rw [← hlayer]; exact hcond
      have haccEq : accBit R r (N % k) (xsOf b M (N / k)) =
          accBit R r (N' % k) (xsOf b M (N' / k)) := by
        rw [accBit_xsOf, accBit_xsOf, hcond.1, hcond'.1]
        simp only [true_and]
        by_cases hc1 : (xsOf b M (N / k)).2.2 = R
        · have hc2 : (xsOf b M (N' / k)).2.2 = R := by
            have hcntN : ∀ q : ℕ, (xsOf b M q).2.2 = occTD b q % M := by
              intro q
              by_cases hq0 : q = 0
              · rw [hq0]; simp [xsOf, occTD_zero]
              · simp [xsOf, hq0]
            have hmem : ([] : List (Fin b)) ∈ qTD b M R k r N := by
              rw [qTD_nil_mem]
              exact ⟨hcond.1, by rw [← hcntN (N / k)]; exact hc1⟩
            have hmem' : ([] : List (Fin b)) ∈ qTD b M R k r N' := by rw [← h]; exact hmem
            rw [qTD_nil_mem] at hmem'
            rw [hcntN (N' / k)]
            exact hmem'.2
          rw [if_pos hc1, if_pos hc2]
        · have hc2 : (xsOf b M (N' / k)).2.2 ≠ R := by
            intro hc2
            apply hc1
            have hcntN : ∀ q : ℕ, (xsOf b M q).2.2 = occTD b q % M := by
              intro q
              by_cases hq0 : q = 0
              · rw [hq0]; simp [xsOf, occTD_zero]
              · simp [xsOf, hq0]
            have hmem' : ([] : List (Fin b)) ∈ qTD b M R k r N' := by
              rw [qTD_nil_mem]
              exact ⟨hcond'.1, by rw [← hcntN (N' / k)]; exact hc2⟩
            have hmem : ([] : List (Fin b)) ∈ qTD b M R k r N := by rw [h]; exact hmem'
            rw [qTD_nil_mem] at hmem
            rw [hcntN (N / k)]
            exact hmem.2
          rw [if_neg hc1, if_neg hc2]
      simp only [copKey, ht, hβh', ↓reduceIte]
      rw [if_pos hcond, if_pos hcond']
      rw [heffEq, haccEq, hlayer]
    · have hcond' : ¬ ((N' % k) = r ∧ thresh b k < r) := by
        rw [← hlayer]; exact hcond
      simp only [copKey, ht, hβh', ↓reduceIte]
      rw [if_neg hcond, if_neg hcond']
      rw [heffEq, hlayer]

/-- 可达性：每个合法键由某个 N 到达。路线见 blueprint。 -/
theorem copKey_reachable (b M R k r β : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (hβ : β < k) (xs : ℕ × ℕ × ℕ)
    (hxs : xs = (0, 0, 0) ∨ (xs.1 = 1 ∧ xs.2.1 < 2 ∧ xs.2.2 < M)) :
    ∃ N, copKey b M R k r (N % k) (xsOf b M (N / k)) = copKey b M R k r β xs := by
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
    obtain ⟨q, hqpos, hq⟩ := exists_q_state b M hb (by omega) b0 c0 hb2 hc
    refine ⟨β + k * q, ?_⟩
    have hmod : (β + k * q) % k = β := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
    have hdiv : (β + k * q) / k = q := by
      rw [Nat.add_mul_div_left β q hkpos, Nat.div_eq_of_lt hβ, zero_add]
    rw [hmod, hdiv, hq]

/-- 合法坐标集到键的映射。 -/
def copKeyOf (b M R k r N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  copKey b M R k r (N % k) (xsOf b M (N / k))

/-- 层 β 的键 Finset（与 `copKey` 的值集一致，分层定义）。 -/
def layerKeys (b M R k r β : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let t := thresh b k
  if β = t then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if β = r ∧ t < r then
    (Finset.range M).image (fun e : ℕ => (β, e, 0, 0)) ∪
      {(β, R, 1, 0), (β, (R + 1) % M, 1, 0)}
  else
    (Finset.range M).image (fun e : ℕ => (β, e, 0, 0))

lemma mem_layerKeys_t {b M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (hh : β = thresh b k) :
    y ∈ layerKeys b M R k r β ↔ y.1 = β ∧ y.2.2.2 = 0 ∧ y.2.1 < M ∧ y.2.2.1 < 2 := by
  unfold layerKeys
  rw [if_pos hh]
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
    · obtain ⟨a, b, c, d⟩ := y
      simp only [Prod.fst, Prod.snd] at h0 hh hy1 ⊢
      rw [h0, hy1]

lemma mem_layerKeys_rt {b M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hynot : β ≠ thresh b k) (hc : β = r ∧ thresh b k < r) :
    y ∈ layerKeys b M R k r β ↔
      y.1 = β ∧ ((y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0) ∨
      (y.2.2.1 = 1 ∧ (y.2.1 = R ∨ y.2.1 = (R + 1) % M) ∧ y.2.2.2 = 0)) := by
  unfold layerKeys
  rw [if_neg hynot, if_pos hc]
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
      exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, d⟩ := y; simp_all⟩
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h
      · left
        obtain ⟨a, b, c, d⟩ := y
        simp_all
      · right
        obtain ⟨a, b, c, d⟩ := y
        simp_all

lemma mem_layerKeys_else {b M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hynot : β ≠ thresh b k) (hc : ¬ (β = r ∧ thresh b k < r)) :
    y ∈ layerKeys b M R k r β ↔ y.1 = β ∧ y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0 := by
  unfold layerKeys
  rw [if_neg hynot, if_neg hc]
  constructor
  · intro hy
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.1 hy
    have hlt : e < M := Finset.mem_range.1 he
    rw [← hEq]
    exact ⟨rfl, rfl, hlt, rfl⟩
  · rintro ⟨hy1, h0, h1, h2⟩
    apply Finset.mem_image.2
    exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, d⟩ := y; simp_all⟩

lemma layerKeys_card (b M R k r β : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) :
    (layerKeys b M R k r β).card =
      if β = thresh b k then 2 * M
      else if β = r ∧ thresh b k < r then M + 2
      else M := by
  have hM0 : 0 < M := by omega
  unfold layerKeys
  by_cases hβt : β = thresh b k
  · simp only [hβt, ↓reduceIte]
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_product]
      ring
    · intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.2.1 hpq.2.2.1
  · simp only [hβt, ↓reduceIte]
    by_cases hcond : β = r ∧ thresh b k < r
    · obtain ⟨hβr, hrt⟩ := hcond
      subst hβr
      rw [if_pos ⟨rfl, hrt⟩, if_pos ⟨rfl, hrt⟩]
      have hdisj : Disjoint ((Finset.range M).image (fun e : ℕ => (β, e, 0, 0)))
          ({(β, R, 1, 0), (β, (R + 1) % M, 1, 0)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Finset.mem_image, Finset.mem_range] at hy1
        obtain ⟨e, -, rfl⟩ := hy1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with h | h
        · simp at h
        · simp at h
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 : ((Finset.range M).image (fun e : ℕ => (β, e, 0, 0))).card = M := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.2.1
      have h2 : ({(β, R, 1, 0), (β, (R + 1) % M, 1, 0)} :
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
    · simp only [hcond, ↓reduceIte]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact hab.2.1

lemma thresh_lt_k (b k : ℕ) (hb : 3 ≤ b) (hk0 : 0 < k) : thresh b k < k := by
  unfold thresh
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hk0

/-- 键集基数：可达键共 `M(k+1) + 2[r>t]`。仿 RS `oddKey_card`。 -/
theorem copKey_card (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) :
    Nat.card (Set.range (copKeyOf b M R k r)) =
      M * (k + 1) + (if thresh b k < r then 2 else 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have htlt : thresh b k < k := thresh_lt_k b k hb hkpos
  -- range = ∪ layerKeys β<k 的集合形
  have hset : Set.range (copKeyOf b M R k r) =
      ⋃ β < k, ↑(layerKeys b M R k r β) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨N, rfl⟩
      refine ⟨N % k, Nat.mod_lt _ hkpos, ?_⟩
      have hxs : xsOf b M (N / k) = (0, 0, 0) ∨
          ((xsOf b M (N / k)).1 = 1 ∧ (xsOf b M (N / k)).2.1 < 2 ∧ (xsOf b M (N / k)).2.2 < M) := by
        by_cases hq0 : N / k = 0
        · left
          rw [hq0]
          exact xsOf_zero b M
        · right
          refine ⟨by simp [xsOf, hq0], ?_, ?_⟩
          · have h2 : (xsOf b M (N / k)).2.1 =
                (if (N / k) % b = b - 1 then 1 else 0) := by simp [xsOf, hq0]
            rw [h2]
            by_cases h3 : (N / k) % b = b - 1 <;> simp [h3]
          · have h2 : (xsOf b M (N / k)).2.2 = occTD b (N / k) % M := by simp [xsOf, hq0]
            rw [h2]
            exact Nat.mod_lt _ hM0
      by_cases hh : (N % k) = thresh b k
      · rw [mem_layerKeys_t hh]
        simp only [copKeyOf, copKey, hh, ↓reduceIte]
        rcases hxs with hx | ⟨hs, hk2, hcM⟩
        · rw [hx]
          simp
          exact hM0
        · simp [hs, hcM, hk2]
      · by_cases hcond : (N % k) = r ∧ thresh b k < r
        · rw [mem_layerKeys_rt hh hcond]
          have hrh : ¬ (r = thresh b k) := by omega
          simp [copKeyOf, copKey, hh, hcond, hrh]
          by_cases hacc : accBit R r (N % k) (xsOf b M (N / k)) = 1
          · right
            have hcntR : (if (xsOf b M (N / k)).1 = 0 then 0 else (xsOf b M (N / k)).2.2) = R := by
              by_contra hc
              simp [accBit, hc] at hacc
            have hefflt : effCnt b M k (N % k) (xsOf b M (N / k)) < M := Nat.mod_lt _ hM0
            have hgt : thresh b k < (N % k) := by rw [hcond.1]; exact hcond.2
            have hkmp2 : (if (xsOf b M (N / k)).1 = 0 then 0 else (xsOf b M (N / k)).2.1) < 2 := by
              rcases hxs with hx | ⟨hs1, hk2, -⟩
              · rw [hx]; norm_num
              · have hne : ¬ (xsOf b M (N / k)).1 = 0 := by omega
                simp only [hne, ↓reduceIte]
                exact hk2
            have heff : effCnt b M k (N % k) (xsOf b M (N / k)) =
                (R + (if (xsOf b M (N / k)).1 = 0 then 0 else (xsOf b M (N / k)).2.1)) % M := by
              simp [effCnt, hgt, hcntR]
            have heffr : effCnt b M k r (xsOf b M (N / k)) =
                (R + (if (xsOf b M (N / k)).1 = 0 then 0 else (xsOf b M (N / k)).2.1)) % M :=
              hcond.1 ▸ heff
            have haccr : accBit R r r (xsOf b M (N / k)) = 1 := hcond.1 ▸ hacc
            by_cases hk0 : (if (xsOf b M (N / k)).1 = 0 then 0 else (xsOf b M (N / k)).2.1) = 0
            · refine ⟨haccr, Or.inl ?_⟩
              rw [heffr, hk0]
              simp [hR, Nat.mod_eq_of_lt hR]
            · have hk1 : (if (xsOf b M (N / k)).1 = 0 then 0 else (xsOf b M (N / k)).2.1) = 1 := by omega
              refine ⟨haccr, Or.inr ?_⟩
              rw [heffr, hk1]
          · left
            have hacc0 : accBit R r (N % k) (xsOf b M (N / k)) = 0 := by
              rcases Nat.eq_zero_or_pos (accBit R r (N % k) (xsOf b M (N / k))) with h | h
              · exact h
              · by_cases h1 : accBit R r (N % k) (xsOf b M (N / k)) = 1
                · exact absurd h1 hacc
                · have hle : accBit R r (N % k) (xsOf b M (N / k)) ≤ 1 := by
                    simp [accBit]
                    split_ifs <;> omega
                  omega
            exact ⟨hcond.1 ▸ hacc0, Nat.mod_lt _ hM0⟩
        · rw [mem_layerKeys_else hh hcond]
          simp [copKeyOf, copKey, hh, hcond, Nat.mod_lt _ hM0]
          exact Nat.mod_lt _ hM0
    · rintro ⟨β, hβ, hy⟩
      by_cases hh : β = thresh b k
      · rw [mem_layerKeys_t hh] at hy
        obtain ⟨hy1, h0, h1, h2⟩ := hy
        obtain ⟨N, hN⟩ := copKey_reachable b M R k r β hb hM hR hk hr hβ (1, y.2.2.1, y.2.1)
          (Or.inr ⟨rfl, h2, h1⟩)
        refine ⟨N, ?_⟩
        simp only [copKeyOf]
        rw [hN]
        simp [copKey, hh]
        obtain ⟨a, b, c, d⟩ := y
        simp only [Prod.fst, Prod.snd] at h0 h1 h2 hy1 ⊢
        rw [h0, hy1, hh]
      · by_cases hcond : β = r ∧ thresh b k < r
        · rw [mem_layerKeys_rt hh hcond] at hy
          rcases hy with ⟨hy1, ⟨hc0, heM, hd0⟩ | ⟨hc1, heq, hd0⟩⟩
          · by_cases heR : y.2.1 = R
            · obtain ⟨N, hN⟩ := copKey_reachable b M R k r β hb hM hR hk hr hβ
                (1, 1, (R + M - 1) % M)
                (Or.inr ⟨rfl, by norm_num, Nat.mod_lt _ hM0⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              have hgt : thresh b k < β := hcond.1 ▸ hcond.2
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
              have hrh : ¬ (r = thresh b k) := by omega
              simp [copKey, hh, hcond, hrh, effCnt, accBit, hgt, hcnt, heR]
              have heff2 : (R + M - 1 + 1) % M = R := by
                by_cases hR0 : R = 0
                · subst hR0
                  have h2 : (0 : ℕ) + M - 1 + 1 = M := by omega
                  rw [h2, Nat.mod_self]
                · have h2 : R + M - 1 + 1 = R + M := by omega
                  rw [h2, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt hR
              rw [heff2]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 heR ⊢
              rw [hd0, hc0, hy1, heR, hcond.1]
            · obtain ⟨N, hN⟩ := copKey_reachable b M R k r β hb hM hR hk hr hβ (1, 0, y.2.1)
                (Or.inr ⟨rfl, by norm_num, heM⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              have hgt : thresh b k < β := hcond.1 ▸ hcond.2
              simp [copKey, hh, hcond, effCnt, accBit, hgt, heR]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
              rw [hd0, hc0, hy1, hcond.1]
              simp [effCnt, hgt, Nat.mod_eq_of_lt heM]
          · obtain ⟨N, hN⟩ := copKey_reachable b M R k r β hb hM hR hk hr hβ (1, 0, R)
              (Or.inr ⟨rfl, by norm_num, hR⟩)
            have hgt : thresh b k < β := hcond.1 ▸ hcond.2
            have hrh : ¬ (r = thresh b k) := by omega
            rcases heq with heq | heq
            · refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              simp [copKey, hh, hcond, hrh, effCnt, accBit, hgt, heq]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
              simp [effCnt, hgt, Nat.mod_eq_of_lt hR]
            · obtain ⟨N2, hN2⟩ := copKey_reachable b M R k r β hb hM hR hk hr hβ (1, 1, R)
                (Or.inr ⟨rfl, by norm_num, hR⟩)
              refine ⟨N2, ?_⟩
              simp only [copKeyOf]
              rw [hN2]
              simp [copKey, hh, hcond, hrh, effCnt, accBit, hgt, heq]
              obtain ⟨a, b, c, d⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
        · rw [mem_layerKeys_else hh hcond] at hy
          obtain ⟨hy1, hc0, heM, hd0⟩ := hy
          obtain ⟨N, hN⟩ := copKey_reachable b M R k r β hb hM hR hk hr hβ (1, 0, y.2.1)
            (Or.inr ⟨rfl, by norm_num, heM⟩)
          refine ⟨N, ?_⟩
          simp only [copKeyOf]
          rw [hN]
          simp [copKey, hh, hcond, effCnt]
          obtain ⟨a, b, c, d⟩ := y
          simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
          rw [hd0, hc0, hy1]
          simp [effCnt, Nat.mod_eq_of_lt heM]
  rw [hset]
  have hU : (⋃ β < k, (layerKeys b M R k r β : Set (ℕ × ℕ × ℕ × ℕ))) =
      (((Finset.range k).biUnion (layerKeys b M R k r)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext y
    simp [Finset.mem_biUnion]
  rw [hU]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : ∀ β ∈ Finset.range k, ∀ β' ∈ Finset.range k, β ≠ β' →
      Disjoint (layerKeys b M R k r β) (layerKeys b M R k r β') := by
    intro β _ β' _ hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1y : y.1 = β := by
      by_cases hh : β = thresh b k
      · have hmem := (mem_layerKeys_t hh).1 hy
        exact hmem.1
      · by_cases hcond : β = r ∧ thresh b k < r
        · exact ((mem_layerKeys_rt hh hcond).1 hy).1
        · exact ((mem_layerKeys_else hh hcond).1 hy).1
    have h2y : y.1 = β' := by
      by_cases hh : β' = thresh b k
      · have hmem := (mem_layerKeys_t hh).1 hy'
        exact hmem.1
      · by_cases hcond : β' = r ∧ thresh b k < r
        · exact ((mem_layerKeys_rt hh hcond).1 hy').1
        · exact ((mem_layerKeys_else hh hcond).1 hy').1
    exact hne (h1y.symm.trans h2y)
  rw [Finset.card_biUnion hdisj]
  have hsum : ∑ β ∈ Finset.range k, (layerKeys b M R k r β).card =
      ∑ β ∈ Finset.range k, (if β = thresh b k then 2 * M
        else if β = r ∧ thresh b k < r then M + 2 else M) :=
    Finset.sum_congr rfl fun β _ => layerKeys_card b M R k r β hb hM hR hk hr
  rw [hsum]
  by_cases hrh : thresh b k < r
  · rw [if_pos hrh]
    have hmem_h : thresh b k ∈ Finset.range k := Finset.mem_range.2 htlt
    have hmem_r : r ∈ Finset.range k := Finset.mem_range.2 hr
    have hne : thresh b k ≠ r := by omega
    have hmem_r_erase : r ∈ (Finset.range k).erase (thresh b k) :=
      Finset.mem_erase.2 ⟨Ne.symm hne, hmem_r⟩
    rw [← Finset.add_sum_erase _ _ hmem_h, ← Finset.add_sum_erase _ _ hmem_r_erase]
    have hcard1 : (((Finset.range k).erase (thresh b k)).erase r).card = k - 2 := by
      rw [Finset.card_erase_of_mem hmem_r_erase, Finset.card_erase_of_mem hmem_h,
        Finset.card_range]
      omega
    have hsplit : ∀ β ∈ ((Finset.range k).erase (thresh b k)).erase r,
        (if β = thresh b k then 2 * M else if β = r ∧ thresh b k < r then M + 2 else M) = M := by
      intro β hβ
      simp only [Finset.mem_erase] at hβ
      obtain ⟨hβ1, hβ2, -⟩ := hβ
      rw [if_neg (by omega : ¬ β = thresh b k), if_neg (by omega : ¬ (β = r ∧ thresh b k < r))]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const, hcard1]
    have h2M : (if thresh b k = thresh b k then 2 * M
        else if thresh b k = r ∧ thresh b k < r then M + 2 else M) = 2 * M := if_pos rfl
    have hM2 : (if r = thresh b k then 2 * M else if r = r ∧ thresh b k < r then M + 2 else M) = M + 2 := by
      rw [if_neg (by omega : ¬ r = thresh b k), if_pos ⟨rfl, hrh⟩]
    rw [h2M, hM2]
    have hk2 : 2 ≤ k := by omega
    simp only [nsmul_eq_mul]
    have h1 : (k - 2) * M + 2 * M = k * M := by
      rw [← add_mul, Nat.sub_add_cancel hk2, Nat.mul_comm]
    have h1' : (k - 2) * M = k * M - 2 * M := by
      have hkk : (k - 2) * M + 2 * M = k * M := h1
      omega
    have h3 : (2 * M) + ((M + 2) + (k - 2) * M) = M * (k + 1) + 2 := by
      rw [h1']
      have hMk : M * (k + 1) = k * M + M := by ring
      rw [hMk]
      omega
    exact h3
  · rw [if_neg hrh]
    have hmem_h : thresh b k ∈ Finset.range k := Finset.mem_range.2 htlt
    rw [← Finset.add_sum_erase _ _ hmem_h]
    have hsplit : ∀ β ∈ (Finset.range k).erase (thresh b k),
        (if β = thresh b k then 2 * M else if β = r ∧ thresh b k < r then M + 2 else M) = M := by
      intro β hβ
      simp only [Finset.mem_erase] at hβ
      rw [if_neg (by omega : ¬ β = thresh b k),
        if_neg (by intro hc; exact hrh hc.2)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
    have hcard1 : ((Finset.range k).erase (thresh b k)).card = k - 1 := by
      rw [Finset.card_erase_of_mem hmem_h, Finset.card_range]
    rw [hcard1]
    have h2M : (if thresh b k = thresh b k then 2 * M
        else if thresh b k = r ∧ thresh b k < r then M + 2 else M) = 2 * M := if_pos rfl
    rw [h2M]
    simp only [nsmul_eq_mul]
    have h1 : (k - 1) * M + M = k * M := by
      have h2 : k - 1 + 1 = k := by omega
      nth_rewrite 2 [← one_mul M]
      rw [← add_mul, h2]
    have h1' : (k - 1) * M = k * M - M := by omega
    have h3 : (2 * M) + (k - 1) * M = M * (k + 1) := by
      rw [h1']
      have hMk : M * (k + 1) = k * M + M := by ring
      rw [hMk]
      omega
    exact h3

/-- Theorem 4 本体：互素模数计数。由上四条 + `sc_eq_card_qTD` 组装。 -/
theorem sc_coprime (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) :
    sc (LTD b M R k r) = M * (k + 1) + (if thresh b k < r then 2 else 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [sc_eq_card_qTD b M R k r (by omega) hkpos hr]
  rw [← copKey_card b M R k r hb hM hR hk hr]
  -- card(range qTD) = card(range copKeyOf)：两 range 间双射
  have hbij : Function.Bijective (fun S : Set.range (qTD b M R k r) =>
      (⟨copKeyOf b M R k r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ :
        Set.range (copKeyOf b M R k r))) := by
    constructor
    · -- 单射：同键 ⟹ suff ⟹ 同商
      intro S₁ S₂ hEq
      have hEq1 : copKeyOf b M R k r (Classical.choose S₁.2) =
          copKeyOf b M R k r (Classical.choose S₂.2) := by
        have := congrArg Subtype.val hEq
        exact this
      have hsuff := copKey_suff b M R k r hb hM hR hk hr (Classical.choose S₁.2)
        (Classical.choose S₂.2) hEq1
      have hspec₁ := Classical.choose_spec S₁.2
      have hspec₂ := Classical.choose_spec S₂.2
      apply Subtype.ext
      rw [← hspec₁, ← hspec₂]
      exact hsuff
    · -- 满射：任一键 y 由 suff/necc 对应 qTD
      intro T
      obtain ⟨y, hy⟩ := T
      obtain ⟨N, hN⟩ := hy
      have hmemN : qTD b M R k r N ∈ Set.range (qTD b M R k r) := ⟨N, rfl⟩
      refine ⟨⟨qTD b M R k r N, hmemN⟩, ?_⟩
      apply Subtype.ext
      have hspec := Classical.choose_spec hmemN
      have hEq : qTD b M R k r N = qTD b M R k r (Classical.choose hmemN) := hspec.symm
      have hnecc := copKey_necc b M R k r hb hM hR hk hr N (Classical.choose hmemN) hEq
      have hgoal : copKeyOf b M R k r (Classical.choose hmemN) = y := by
        rw [← hN]
        exact hnecc.symm
      exact hgoal
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

end TD
