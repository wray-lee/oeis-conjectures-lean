import Proofs.DE_Coord
import Mathlib.Data.Set.Card

/-!
# Theorem DE: classification for a modulus coprime to b (Theorems 4 and 4')

The key definitions, `copKey_suff`/`copKey_necc`/`copKey_reachable`/`copKey_card`,
`sc_coprime` (case `e ≥ 1`) and `sc_coprime0` (case `e = 0`) are all proved;
the arithmetic foundations `carry_eq_e_iff`, `u1u2_bounds`, `delta1_pos` and
`delta2_bounds` are proved. The threshold digit is `e`; the flag still reads `d`.
The classification is complete: every statement in this module is proved, with no `sorry`.
-/

namespace DE

open EJC28P12

/-- First threshold `u1 = ⌊k·e/b⌋`. -/
def u1Of (b e k : ℕ) : ℕ := k * e / b

/-- Second threshold `u2 = ⌊k·(e+1)/b⌋`. -/
def u2Of (b e k : ℕ) : ℕ := k * (e + 1) / b

/-- Single threshold for the `e = 0` case: `s = ⌊k/b⌋`. -/
def sOf (b k : ℕ) : ℕ := k / b

lemma u1Of_eq (b e k : ℕ) : u1Of b e k = k * e / b := rfl
lemma u2Of_eq (b e k : ℕ) : u2Of b e k = k * (e + 1) / b := rfl
lemma sOf_eq (b k : ℕ) : sOf b k = k / b := rfl

/-- Effective count (`e ≥ 1` case): `eff = cnt + last·[u1<β<u2] (mod M)`; for `U`, `cnt=last=0`. -/
def effCnt (b e M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let u1 := u1Of b e k
  let u2 := u2Of b e k
  let δ : ℕ := if u1 < β ∧ β < u2 then 1 else 0
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let last : ℕ := if xs.1 = 0 then 0 else xs.2.1
  (cnt + last * δ) % M

/-- Effective count (`e = 0` case): `eff = cnt + last·[β<s] (mod M)`; for `U`, `cnt=last=0`. -/
def effCnt0 (b M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let s := sOf b k
  let δ : ℕ := if β < s then 1 else 0
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let last : ℕ := if xs.1 = 0 then 0 else xs.2.1
  (cnt + last * δ) % M

/-- Acceptance bit: `[β=r ∧ cnt=R]` (for `U` the count is 0). -/
def accBit (R r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  if β = r ∧ cnt = R then 1 else 0

/-- Full-layer test (`e ≥ 1` case): `β=u1`, or `β=u2` when `u2<k`. -/
def isFull (b e k β : ℕ) : Prop :=
  β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k)

/-- Full-layer test (`e = 0` case): `β=s`. -/
def isFull0 (b k β : ℕ) : Prop :=
  β = sOf b k

/-- Layer key (`e ≥ 1` case): full layer `(β,cnt,last,0)`; accbit layer `(β,eff,accbit,0)`; otherwise `(β,eff,0,0)`. -/
def copKey (b e M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let u1 := u1Of b e k
  let u2 := u2Of b e k
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let last : ℕ := if xs.1 = 0 then 0 else xs.2.1
  if β = u1 then (β, cnt, last, 0)
  else if u2 < k ∧ β = u2 then (β, cnt, last, 0)
  else if β = r ∧ u1 < r ∧ r < u2 then (β, effCnt b e M k β xs, accBit R r β xs, 0)
  else (β, effCnt b e M k β xs, 0, 0)

/-- Layer key (`e = 0` case): full layer `(β,cnt,last,0)`; accbit layer `(β,eff,accbit,0)`; otherwise `(β,eff,0,0)`. -/
def copKey0 (b M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let s := sOf b k
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let last : ℕ := if xs.1 = 0 then 0 else xs.2.1
  if β = s then (β, cnt, last, 0)
  else if β = r ∧ r < s then (β, effCnt0 b M k β xs, accBit R r β xs, 0)
  else (β, effCnt0 b M k β xs, 0, 0)

/-- Carry criterion (carry): `κ_c=e ⇔ k·e ≤ bβ+c < k·(e+1)`. -/
lemma carry_eq_e_iff (b e k β c : ℕ) (hβ : β < k) (hc : c < b) (hk0 : 0 < k) :
    (b * β + c) / k = e ↔ k * e ≤ b * β + c ∧ b * β + c < k * (e + 1) := by
  constructor
  · intro h
    have hdm := Nat.div_add_mod (b * β + c) k
    have hmodlt : (b * β + c) % k < k := Nat.mod_lt _ hk0
    rw [h] at hdm
    have e3 : k * (e + 1) = k * e + k := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have hdm := Nat.div_add_mod (b * β + c) k
    have hmodlt : (b * β + c) % k < k := Nat.mod_lt _ hk0
    have hup : b * β + c < k * ((b * β + c) / k + 1) := by
      have e3 : k * ((b * β + c) / k + 1) = k * ((b * β + c) / k) + k := by ring
      rw [e3]
      omega
    have hlow : k * ((b * β + c) / k) ≤ b * β + c := Nat.mul_div_le _ _
    have hq1 : (b * β + c) / k ≤ e := by
      by_contra hgt
      have hge : e + 1 ≤ (b * β + c) / k := by omega
      have hmul : k * (e + 1) ≤ k * ((b * β + c) / k) :=
        Nat.mul_le_mul_left k hge
      omega
    have hq2 : e ≤ (b * β + c) / k := by
      by_contra hgt
      have hge : (b * β + c) / k + 1 ≤ e := by omega
      have hmul : k * ((b * β + c) / k + 1) ≤ k * e :=
        Nat.mul_le_mul_left k hge
      have e3 : k * ((b * β + c) / k + 1) = k * ((b * β + c) / k) + k := by ring
      omega
    omega

lemma u1u2_bounds (b e k : ℕ) (hb : 3 ≤ b) (he : e < b)
    (hk : Nat.Coprime k b) :
    b * u1Of b e k ≤ k * e ∧ k * e < b * (u1Of b e k + 1) ∧
      b * u2Of b e k ≤ k * (e + 1) ∧ k * (e + 1) < b * (u2Of b e k + 1) := by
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
  obtain ⟨h1, h2⟩ := aux (k * e)
  obtain ⟨h3, h4⟩ := aux (k * (e + 1))
  exact ⟨h1, h2, h3, h4⟩

/-- `δ1 = k·e − b·u1 ∈ [1, b−1]` (`e ≥ 1` case; `b ∤ k·e` when `gcd(k,b)=1` and `1≤e<b`). -/
lemma delta1_pos (b e k : ℕ) (hb : 3 ≤ b) (he1 : 1 ≤ e) (he : e < b)
    (hk : Nat.Coprime k b) :
    1 ≤ k * e - b * u1Of b e k ∧ k * e - b * u1Of b e k < b := by
  obtain ⟨h1, h2, -, -⟩ := u1u2_bounds b e k hb he hk
  have hne : k * e % b ≠ 0 := by
    intro h0
    have hdiv : b ∣ k * e := Nat.dvd_of_mod_eq_zero h0
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
        omega
      · exact hpos
    have hbd : Nat.gcd b k = 1 := by rw [Nat.gcd_comm]; exact hk
    have hdvd : b ∣ e := Nat.Coprime.dvd_of_dvd_mul_right hbd (show b ∣ e * k from by rw [Nat.mul_comm]; exact hdiv)
    have hle := Nat.le_of_dvd (show 0 < e from by omega) hdvd
    omega
  have hdm := Nat.div_add_mod (k * e) b
  have ht : u1Of b e k = k * e / b := rfl
  rw [ht]
  have hdm2 : b * (k * e / b) + k * e % b = k * e := hdm
  have hmodlt : k * e % b < b := Nat.mod_lt _ (by omega)
  constructor <;> omega

/-- `δ2 = k·(e+1) − b·u2 ∈ [0, b−1]`, and `δ2 ≥ 1` when `u2<k`. -/
lemma delta2_bounds (b e k : ℕ) (hb : 3 ≤ b) (he : e < b)
    (hk : Nat.Coprime k b) :
    0 ≤ k * (e + 1) - b * u2Of b e k ∧ k * (e + 1) - b * u2Of b e k < b ∧
      (u2Of b e k < k → 1 ≤ k * (e + 1) - b * u2Of b e k) := by
  obtain ⟨-, -, h1, h2⟩ := u1u2_bounds b e k hb he hk
  have ht : u2Of b e k = k * (e + 1) / b := rfl
  have hdm := Nat.div_add_mod (k * (e + 1)) b
  have hmodlt : k * (e + 1) % b < b := Nat.mod_lt _ (by omega)
  refine ⟨by omega, by rw [ht]; omega, ?_⟩
  intro ht2k
  have hne : k * (e + 1) % b ≠ 0 := by
    intro h0
    have hdiv : b ∣ k * (e + 1) := Nat.dvd_of_mod_eq_zero h0
    have hbd : Nat.gcd b k = 1 := by rw [Nat.gcd_comm]; exact hk
    have hd1dvd : b ∣ e + 1 := Nat.Coprime.dvd_of_dvd_mul_right hbd (show b ∣ (e + 1) * k from by rw [Nat.mul_comm]; exact hdiv)
    have hle : e + 1 = b ∨ b ≤ e + 1 := by
      obtain ⟨c, hc⟩ := hd1dvd
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hh
        · simp at hc
        · exact hh
      have hge : b * 1 ≤ b * c := Nat.mul_le_mul_left b hcpos
      omega
    have hdk : u2Of b e k = k := by
      rw [ht]
      have h1 : k * (e + 1) = k * b := by
        have hb1 : e + 1 = b := by
          rcases hle with hh | hh <;> omega
        rw [hb1]
      rw [h1, Nat.mul_comm k b]
      exact Nat.mul_div_cancel_left k (by omega : 0 < b)
    omega
  rw [ht]
  have hdm2 : b * (k * (e + 1) / b) + k * (e + 1) % b = k * (e + 1) := hdm
  omega

lemma u1_le_u2 (b e k : ℕ) : u1Of b e k ≤ u2Of b e k := by
  unfold u1Of u2Of
  exact Nat.div_le_div_right (by
    have h : k * e ≤ k * (e + 1) := Nat.mul_le_mul_left k (by omega)
    exact h)

lemma u2_le_k (b e k : ℕ) (he : e < b) (hk0 : 0 < k) : u2Of b e k ≤ k := by
  unfold u2Of
  have h : k * (e + 1) ≤ k * b := Nat.mul_le_mul_left k (by omega)
  have h2 : k * (e + 1) / b ≤ (k * b) / b := Nat.div_le_div_right h
  rwa [show k * b = b * k from Nat.mul_comm k b, Nat.mul_div_right k (by omega : (0:ℕ) < b)] at h2

lemma u2_eq_k_iff (b e k : ℕ) (he : e < b) (hk0 : 0 < k) :
    u2Of b e k = k ↔ e = b - 1 := by
  unfold u2Of
  constructor
  · intro h
    have hle : k * (e + 1) / b ≤ k := by
      have hh : k * (e + 1) ≤ k * b := Nat.mul_le_mul_left k (by omega)
      have h2 : k * (e + 1) / b ≤ (k * b) / b := Nat.div_le_div_right hh
      rwa [show k * b = b * k from Nat.mul_comm k b, Nat.mul_div_right k (by omega : (0:ℕ) < b)] at h2
    have hge : b * k ≤ k * (e + 1) := by
      have hh : b * (k * (e + 1) / b) ≤ k * (e + 1) := by
        have h2 := Nat.div_mul_le_self (k * (e + 1)) b
        have hc : b * (k * (e + 1) / b) = (k * (e + 1) / b) * b := Nat.mul_comm _ _
        omega
      rw [h] at hh
      exact hh
    have hcommk : k * b = b * k := Nat.mul_comm k b
    have h1 : k * b ≤ k * (e + 1) := by omega
    have h2 : b ≤ e + 1 := Nat.le_of_mul_le_mul_left h1 hk0
    omega
  · intro h
    have h1 : e + 1 = b := by omega
    rw [h1]
    rw [Nat.mul_comm k b]
    exact Nat.mul_div_right k (by omega)

lemma u1_lt_k (b e k : ℕ) (he1 : 1 ≤ e) (he : e < b) (hk : Nat.Coprime k b)
    (hb : 3 ≤ b) : u1Of b e k < k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  unfold u1Of
  rw [Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)]
  have h : k * e < k * b := Nat.mul_lt_mul_of_pos_left he hkpos
  calc k * e < k * b := h
    _ = k * b := rfl

lemma xsOfDE_cnt_eq (b d e M q : ℕ) :
    (if (xsOfDE b d e M q).1 = 0 then 0 else (xsOfDE b d e M q).2.2) = (xsOfDE b d e M q).2.2 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOfDE]
  · have h1 : (xsOfDE b d e M q).1 ≠ 0 := by simp [xsOfDE, hq]
    simp [h1]

lemma xsOfDE_last_eq (b d e M q : ℕ) :
    (if (xsOfDE b d e M q).1 = 0 then 0 else (xsOfDE b d e M q).2.1) = (xsOfDE b d e M q).2.1 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOfDE]
  · have h1 : (xsOfDE b d e M q).1 ≠ 0 := by simp [xsOfDE, hq]
    simp [h1]

lemma xsOfDE_last_lt (b d e M q : ℕ) : (xsOfDE b d e M q).2.1 < 2 := by
  by_cases hq : q = 0
  · subst hq; simp [xsOfDE]
  · simp only [xsOfDE, if_neg hq]
    by_cases h : q % b = d <;> simp [h]

lemma xsOfDE_cnt_lt (b d e M q : ℕ) (hM : 0 < M) : (xsOfDE b d e M q).2.2 < M := by
  by_cases hq : q = 0
  · subst hq; rw [xsOfDE_zero]; exact hM
  · have h2 : (xsOfDE b d e M q).2.2 = occDE b d e q % M := by simp [xsOfDE, hq]
    rw [h2]; exact Nat.mod_lt _ hM

lemma effCnt_xsOfDE (b d e M k β q : ℕ) :
    effCnt b e M k β (xsOfDE b d e M q) =
      ((xsOfDE b d e M q).2.2 +
        (xsOfDE b d e M q).2.1 * (if u1Of b e k < β ∧ β < u2Of b e k then 1 else 0)) % M := by
  by_cases hq : q = 0
  · subst hq; simp [effCnt, xsOfDE]
  · simp [effCnt, xsOfDE, hq]

lemma effCnt0_xsOfDE (b d e M k β q : ℕ) :
    effCnt0 b M k β (xsOfDE b d e M q) =
      ((xsOfDE b d e M q).2.2 +
        (xsOfDE b d e M q).2.1 * (if β < sOf b k then 1 else 0)) % M := by
  by_cases hq : q = 0
  · subst hq; simp [effCnt0, xsOfDE]
  · simp [effCnt0, xsOfDE, hq]

lemma accBit_xsOfDE (b d e M R r β q : ℕ) :
    accBit R r β (xsOfDE b d e M q) =
      (if β = r ∧ (xsOfDE b d e M q).2.2 = R then 1 else 0) := by
  by_cases hq : q = 0
  · subst hq; simp [accBit, xsOfDE]
  · simp [accBit, xsOfDE, hq]

/-- Map from legal coordinates to keys (compare `DD.copKeyOf`). -/
def copKeyOf (b d e M R k r N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  copKey b e M R k r (N % k) (xsOfDE b d e M (N / k))

/-- Map from legal coordinates to keys for the `e=0` case. -/
def copKeyOf0 (b d M R k r N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  copKey0 b M R k r (N % k) (xsOfDE b d 0 M (N / k))

/-- Finset of keys in layer `β` (`e ≥ 1` case; compare `DD.layerKeys`). -/
def layerKeys (b e M R k r β : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if β = u1Of b e k then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if u2Of b e k < k ∧ β = u2Of b e k then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if β = r ∧ u1Of b e k < r ∧ r < u2Of b e k then
    (Finset.range M).image (fun ev : ℕ => (β, ev, 0, 0)) ∪
      {(β, R, 1, 0), (β, (R + 1) % M, 1, 0)}
  else
    (Finset.range M).image (fun ev : ℕ => (β, ev, 0, 0))

/-- Finset of layer keys for the `e=0` case (the single-threshold version of `layerKeys`). -/
def layerKeys0 (b M R k r β : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if β = sOf b k then
    (Finset.range M ×ˢ Finset.range 2).image (fun p : ℕ × ℕ => (β, p.1, p.2, 0))
  else if β = r ∧ r < sOf b k then
    (Finset.range M).image (fun ev : ℕ => (β, ev, 0, 0)) ∪
      {(β, R, 1, 0), (β, (R + 1) % M, 1, 0)}
  else
    (Finset.range M).image (fun ev : ℕ => (β, ev, 0, 0))

/-- Cardinality of the layer-key Finset for the `e≥1` case (the DE analogue of `DD.layerKeys_card`). -/
lemma layerKeys_card (b e M R k r β : ℕ) (hb : 3 ≤ b) (he : e < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (he1 : 1 ≤ e)
    (hβ : β < k) :
    (layerKeys b e M R k r β).card =
      (if β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k) then 2 * M
       else if u1Of b e k < β ∧ β < u2Of b e k ∧ β = r then M + 2 else M) := by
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
  by_cases hfull : β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k)
  · rw [if_pos hfull]
    rcases hfull with h1 | ⟨h2k, h2⟩
    · rw [if_pos h1]
      exact hfullcard _ _ rfl
    · by_cases h1eq : β = u1Of b e k
      · rw [if_pos h1eq]
        exact hfullcard _ _ rfl
      · rw [if_neg h1eq, if_pos ⟨h2k, h2⟩]
        exact hfullcard _ _ rfl
  · rw [if_neg hfull]
    have hnot1 : ¬ (β = u1Of b e k) := fun hh => hfull (Or.inl hh)
    have hnot2 : ¬ (u2Of b e k < k ∧ β = u2Of b e k) := fun hh => hfull (Or.inr hh)
    by_cases hcond : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k
    · have hcond' : u1Of b e k < β ∧ β < u2Of b e k ∧ β = r := ⟨hcond.1 ▸ hcond.2.1, hcond.1 ▸ hcond.2.2, hcond.1⟩
      rw [if_pos hcond']
      rw [if_neg hnot1, if_neg hnot2, if_pos hcond]
      exact haccbcard _ _ rfl
    · have hcond' : ¬ (u1Of b e k < β ∧ β < u2Of b e k ∧ β = r) := by
        rintro ⟨h4, h5, h3⟩
        exact hcond ⟨h3, h3 ▸ h4, h3 ▸ h5⟩
      rw [if_neg hcond']
      rw [if_neg hnot1, if_neg hnot2, if_neg hcond]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact hab.2.1

/-! ## Coprime-modulus lemmas -/

/-- Two-valued criterion for first digit `e` (non-full layers): `((β·b^s+u)/k / b^(s-1)) % b = e ↔ u1<β<u2`. -/
lemma digit_eq_e_iff (b d e k β s u : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hk : Nat.Coprime k b) (hβ : β < k) (hs : 0 < s) (hu : u < b ^ s)
    (hne : ¬isFull b e k β) :
    ((β * b ^ s + u) / k / b ^ (s - 1)) % b = e ↔ u1Of b e k < β ∧ β < u2Of b e k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := u1u2_bounds b e k hb he hk
  set w := (β * b ^ s + u) / k with hwdef
  have hpow : b ^ s = b ^ (s - 1) * b := by
    conv_lhs => rw [show s = (s - 1) + 1 from by omega]
    rw [pow_succ]
  have hult : w < b ^ s := by
    rw [hwdef, Nat.div_lt_iff_lt_mul hkpos]
    have h2 : (β + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hdiglt : w / b ^ (s - 1) < b := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1)),
      Nat.mul_comm b (b ^ (s - 1)), ← hpow]
    exact hult
  have hdigmod : (w / b ^ (s - 1)) % b = w / b ^ (s - 1) := Nat.mod_eq_of_lt hdiglt
  have hP : 0 < b ^ (s - 1) := by positivity
  constructor
  · intro hdig
    rw [hdigmod] at hdig
    have hge : e * b ^ (s - 1) ≤ w := by
      have h := Nat.div_mul_le_self w (b ^ (s - 1))
      rw [hdig] at h
      exact h
    have hlt2 : w < (e + 1) * b ^ (s - 1) := by
      rw [hwdef, Nat.div_lt_iff_lt_mul hkpos]
      have hswap : (e + 1) * b ^ (s - 1) * k = k * (e + 1) * b ^ (s - 1) := by ring
      rw [hswap]
      have h5 : β * b ^ s + u < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      by_cases hgt2 : β < u2Of b e k
      · have h1 : (β + 1) * b ^ s ≤ u2Of b e k * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
        have h2 : u2Of b e k * b ^ s ≤ k * (e + 1) * b ^ (s - 1) := by
          calc u2Of b e k * b ^ s = (b * u2Of b e k) * b ^ (s - 1) := by rw [h4]; ring
            _ ≤ (k * (e + 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ hb3
            _ = k * (e + 1) * b ^ (s - 1) := by ring
        exact lt_of_lt_of_le h5 (le_trans h1 h2)
      · -- β ≥ t2. When t2=k, β<k also excludes β>t2 (β=t2=k contradicts β<k, closed by the hβt2 branch);
        -- when t2<k, β=t2 is a full layer and contradicts hne; so β>t2 is excluded together with hdig by the strict bounds below.
        have hβt2 : β = u2Of b e k := by
          have hle2k : u2Of b e k ≤ k := u2_le_k b e k he hkpos
          have hnotlt : ¬ β < u2Of b e k := hgt2
          by_cases hfull2eq : β = u2Of b e k
          · exact hfull2eq
          · have hgt : u2Of b e k < β := by omega
            have hgeu : (e + 1) * b ^ (s - 1) ≤ w := by
              rw [hwdef, Nat.le_div_iff_mul_le hkpos]
              have h1 : (u2Of b e k + 1) * b ^ s ≤ β * b ^ s :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (e + 1) * b ^ (s - 1) * k < (u2Of b e k + 1) * b ^ s := by
                have h4 : (e + 1) * b ^ (s - 1) * k = (k * (e + 1)) * b ^ (s - 1) := by ring
                have h5' : (u2Of b e k + 1) * b ^ s = (b * (u2Of b e k + 1)) * b ^ (s - 1) := by
                  rw [hpow]; ring
                rw [h4, h5']
                exact Nat.mul_lt_mul_of_pos_right hb4 hP
              omega
            have hlt3 : w < (e + 1) * b ^ (s - 1) := by
              have hdm := Nat.div_add_mod w (b ^ (s - 1))
              have hmodlt : w % b ^ (s - 1) < b ^ (s - 1) := Nat.mod_lt _ hP
              rw [hdig] at hdm
              have heq : (e + 1) * b ^ (s - 1) = e * b ^ (s - 1) + b ^ (s - 1) := by ring
              have hcomm : b ^ (s - 1) * e = e * b ^ (s - 1) := by ring
              omega
            omega
        have hfull2 : u2Of b e k < k ∧ β = u2Of b e k := by
          have hle2k : u2Of b e k ≤ k := u2_le_k b e k he hkpos
          by_cases hlt2k : u2Of b e k < k
          · exact ⟨hlt2k, hβt2⟩
          · have ht2k : u2Of b e k = k := by omega
            have heeq : e + 1 = b := by
              have heb : e = b - 1 := (u2_eq_k_iff b e k he hkpos).1 ht2k
              omega
            have h1 : (β + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ (by omega)
            have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
            have h2 : k * b ^ s ≤ k * (e + 1) * b ^ (s - 1) := by
              have he : k * b ^ s = k * (e + 1) * b ^ (s - 1) := by
                rw [h4, heeq]; ring
              exact le_of_eq he
            have hltle : β * b ^ s + u ≤ k * (e + 1) * b ^ (s - 1) :=
              le_trans (le_of_lt h5) (le_trans h1 h2)
            have hsw : (e + 1) * b ^ (s - 1) * k = k * (e + 1) * b ^ (s - 1) := by ring
            omega
        exact absurd hfull2 (fun hh => hne (Or.inr hh))
    constructor
    · by_contra hle
      push_neg at hle
      have hβt1 : β ≤ u1Of b e k := hle
      have hβne : β ≠ u1Of b e k := by
        intro hh
        exact hne (Or.inl hh)
      have hβlt1 : β < u1Of b e k := by omega
      have hlt : w < e * b ^ (s - 1) := by
        rw [hwdef, Nat.div_lt_iff_lt_mul hkpos]
        have hswap2 : e * b ^ (s - 1) * k = k * e * b ^ (s - 1) := by ring
        rw [hswap2]
        have h1 : (β + 1) * b ^ s ≤ u1Of b e k * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
        have h2 : u1Of b e k * b ^ s ≤ k * e * b ^ (s - 1) := by
          calc u1Of b e k * b ^ s = (b * u1Of b e k) * b ^ (s - 1) := by rw [h4]; ring
            _ ≤ (k * e) * b ^ (s - 1) := Nat.mul_le_mul_right _ hb1
            _ = k * e * b ^ (s - 1) := by ring
        have h5 : β * b ^ s + u < (β + 1) * b ^ s := by
          have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
          omega
        exact lt_of_lt_of_le h5 (le_trans h1 h2)
      omega
    · by_contra hge
      push_neg at hge
      have hβt2 : u2Of b e k ≤ β := hge
      have hβne2 : β ≠ u2Of b e k ∨ ¬ (u2Of b e k < k) := by
        by_contra hc
        push_neg at hc
        exact hne (Or.inr ⟨hc.2, hc.1⟩)
      have hβgt2 : u2Of b e k < β := by
        rcases hβne2 with hne2 | hnotlt
        · omega
        · have hle2k : u2Of b e k ≤ k := u2_le_k b e k he hkpos
          have ht2k : u2Of b e k = k := by omega
          have h1 : (u2Of b e k + 1) * b ^ s ≤ β * b ^ s :=
            Nat.mul_le_mul_right _ (by omega)
          have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
          have h2 : (e + 1) * b ^ (s - 1) * k ≤ (u2Of b e k + 1) * b ^ s := by
            have heeq : e + 1 = b := by
              have heb : e = b - 1 := (u2_eq_k_iff b e k he hkpos).1 ht2k
              omega
            have h5 : (u2Of b e k + 1) * b ^ s = (b * (u2Of b e k + 1)) * b ^ (s - 1) := by
              rw [hpow]; ring
            have h4' : (e + 1) * b ^ (s - 1) * k = (k * (e + 1)) * b ^ (s - 1) := by ring
            rw [h4', h5, heeq, ht2k]
            have hge : b * (k + 1) ≥ k * b := by
              have hbk : b * k ≤ b * (k + 1) := Nat.mul_le_mul_left b (by omega)
              omega
            exact Nat.mul_le_mul_right _ hge
          have hgeu : (e + 1) * b ^ (s - 1) ≤ w := by
            rw [hwdef, Nat.le_div_iff_mul_le hkpos]
            omega
          omega
      have hlt : (e + 1) * b ^ (s - 1) ≤ w := by
        rw [hwdef, Nat.le_div_iff_mul_le hkpos]
        have h1 : (u2Of b e k + 1) * b ^ s ≤ β * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (e + 1) * b ^ (s - 1) * k < (u2Of b e k + 1) * b ^ s := by
          have h4 : (e + 1) * b ^ (s - 1) * k = (k * (e + 1)) * b ^ (s - 1) := by ring
          have h5 : (u2Of b e k + 1) * b ^ s = (b * (u2Of b e k + 1)) * b ^ (s - 1) := by
            rw [hpow]; ring
          rw [h4, h5]
          exact Nat.mul_lt_mul_of_pos_right hb4 hP
        omega
      omega
  · rintro ⟨hgt1, hlt2⟩
    rw [hdigmod]
    have hge : e * b ^ (s - 1) ≤ w := by
      rw [hwdef, Nat.le_div_iff_mul_le hkpos]
      have h1 : (u1Of b e k + 1) * b ^ s ≤ β * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : e * b ^ (s - 1) * k < (u1Of b e k + 1) * b ^ s := by
        have h4 : e * b ^ (s - 1) * k = (k * e) * b ^ (s - 1) := by ring
        have h5 : (u1Of b e k + 1) * b ^ s = (b * (u1Of b e k + 1)) * b ^ (s - 1) := by
          rw [hpow]; ring
        rw [h4, h5]
        exact Nat.mul_lt_mul_of_pos_right hb2 hP
      omega
    have hlt : w < (e + 1) * b ^ (s - 1) := by
      rw [hwdef, Nat.div_lt_iff_lt_mul hkpos]
      have hswap : (e + 1) * b ^ (s - 1) * k = k * (e + 1) * b ^ (s - 1) := by ring
      rw [hswap]
      have h1 : (β + 1) * b ^ s ≤ u2Of b e k * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
      have h2 : u2Of b e k * b ^ s ≤ k * (e + 1) * b ^ (s - 1) := by
        calc u2Of b e k * b ^ s = (b * u2Of b e k) * b ^ (s - 1) := by rw [h4]; ring
          _ ≤ (k * (e + 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ hb3
          _ = k * (e + 1) * b ^ (s - 1) := by ring
      have h5 : β * b ^ s + u < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      exact lt_of_lt_of_le h5 (le_trans h1 h2)
    have hge2 : e ≤ w / b ^ (s - 1) := (Nat.le_div_iff_mul_le hP).2 hge
    have hlt2' : w / b ^ (s - 1) < e + 1 := (Nat.div_lt_iff_lt_mul hP).2 (by
      have hcomm : (e + 1) * b ^ (s - 1) = b ^ (s - 1) * (e + 1) := by ring
      rw [hcomm] at hlt ⊢
      exact hlt)
    omega

/-- Two-valued criterion for first digit 0 (when `β≠s`): `((β·b^s+u)/k / b^(s-1)) % b = 0 ↔ β<s`. -/
lemma digit_eq_zero_iff (b d k β s u : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hβ : β < k) (hs : 0 < s) (hu : u < b ^ s)
    (hne : ¬isFull0 b k β) :
    ((β * b ^ s + u) / k / b ^ (s - 1)) % b = 0 ↔ β < sOf b k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hss : sOf b k = k / b := rfl
  have hbnd : b * sOf b k ≤ k ∧ k < b * (sOf b k + 1) := by
    have h1 : b * (k / b) ≤ k := by
      have h := Nat.div_mul_le_self k b
      have hc : b * (k / b) = (k / b) * b := Nat.mul_comm _ _
      omega
    have h2 : k < b * (k / b + 1) := by
      have hdm := Nat.div_add_mod k b
      have hmodlt : k % b < b := Nat.mod_lt _ (by omega)
      have e3 : b * (k / b + 1) = b * (k / b) + b := by ring
      have hc : b * (k / b) = (k / b) * b := Nat.mul_comm _ _
      omega
    rw [hss]
    exact ⟨h1, h2⟩
  have hβne : β ≠ sOf b k := fun hh => hne hh
  set w := (β * b ^ s + u) / k with hwdef
  have hpow : b ^ s = b ^ (s - 1) * b := by
    conv_lhs => rw [show s = (s - 1) + 1 from by omega]
    rw [pow_succ]
  have hult : w < b ^ s := by
    rw [hwdef, Nat.div_lt_iff_lt_mul hkpos]
    have h2 : (β + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hdiglt : w / b ^ (s - 1) < b := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1)),
      Nat.mul_comm b (b ^ (s - 1)), ← hpow]
    exact hult
  have hdigmod : (w / b ^ (s - 1)) % b = w / b ^ (s - 1) := Nat.mod_eq_of_lt hdiglt
  have hP : 0 < b ^ (s - 1) := by positivity
  constructor
  · intro hdig
    rw [hdigmod] at hdig
    have hlt : w < b ^ (s - 1) := by
      have hdm := Nat.div_add_mod w (b ^ (s - 1))
      have hmodlt : w % b ^ (s - 1) < b ^ (s - 1) := Nat.mod_lt _ hP
      rw [hdig] at hdm
      omega
    by_contra hge
    push_neg at hge
    have hge1 : sOf b k < β := by omega
    have hge2 : b ^ (s - 1) ≤ w := by
      rw [hwdef, Nat.le_div_iff_mul_le hkpos]
      have h1 : (sOf b k + 1) * b ^ s ≤ β * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : b ^ (s - 1) * k < (sOf b k + 1) * b ^ s := by
        have h4 : b ^ (s - 1) * k = k * b ^ (s - 1) := by ring
        have h5 : (sOf b k + 1) * b ^ s = (b * (sOf b k + 1)) * b ^ (s - 1) := by
          rw [hpow]; ring
        rw [h4, h5]
        exact Nat.mul_lt_mul_of_pos_right hbnd.2 hP
      omega
    omega
  · intro hltβ
    rw [hdigmod]
    have hlt : w < b ^ (s - 1) := by
      rw [hwdef, Nat.div_lt_iff_lt_mul hkpos]
      have hswap : b ^ (s - 1) * k = k * b ^ (s - 1) := by ring
      rw [hswap]
      have h1 : (β + 1) * b ^ s ≤ sOf b k * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
      have h2 : sOf b k * b ^ s ≤ k * b ^ (s - 1) := by
        calc sOf b k * b ^ s = (b * sOf b k) * b ^ (s - 1) := by rw [h4]; ring
          _ ≤ k * b ^ (s - 1) := Nat.mul_le_mul_right _ hbnd.1
      have h5 : β * b ^ s + u < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      exact lt_of_lt_of_le h5 (le_trans h1 h2)
    have hge2 : w / b ^ (s - 1) = 0 := Nat.div_eq_of_lt hlt
    rw [hge2]

/-- Aligned-block concatenation (`e ≥ 1` case; the DE analogue of `DD.occDD_aligned`): when `w < b^(P-1)` digit `P-1` is `0≠e`,
so the boundary term vanishes and `occDE (A*b^P+w) = occDE A + occDE w`. -/
lemma occDE_aligned (b d e A w P : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hA : 0 < A)
    (hw : w < b ^ (P - 1)) (hP : 0 < P) (he1 : 1 ≤ e) :
    occDE b d e (A * b ^ P + w) = occDE b d e A + occDE b d e w := by
  have hwP : w < b ^ P := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))
  have hdig : (w / b ^ (P - 1)) % b = 0 := by
    have h1 : w / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hw
    rw [h1]; simp
  have h := occDE_block b d e A w P hb hd1 hA hwP hP
  rw [hdig] at h
  have hneg : ¬((0:ℕ) = e ∧ A % b = d) := by omega
  rw [if_neg hneg] at h
  omega

/-- Aligned-block concatenation (`e = 0` case): the boundary term is `[A%b=d]`, so for `A%b≠d`,
`occDE (A*b^P+w) = occDE A + occDE w`. -/
lemma occDE_aligned0 (b d A w P : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hA : 0 < A)
    (hw : w < b ^ (P - 1)) (hP : 0 < P) (hAd : A % b ≠ d) :
    occDE b d 0 (A * b ^ P + w) = occDE b d 0 A + occDE b d 0 w := by
  have hwP : w < b ^ P := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))
  have hdig : (w / b ^ (P - 1)) % b = 0 := by
    have h1 : w / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hw
    rw [h1]; simp
  have h := occDE_block b d 0 A w P hb hd1 hA hwP hP
  rw [hdig] at h
  have hneg : ¬((0:ℕ) = 0 ∧ A % b = d) := by
    rintro ⟨-, h2⟩
    exact hAd h2
  rw [if_neg hneg] at h
  omega

/-- Aligned-block point in a window with prescribed count (`e ≥ 1` case; the DE analogue of `DD.window_occDD`). -/
lemma window_occDE (b d e M lo y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) (hM : 0 < M) (hy : y < M) :
    ∃ w, lo ≤ w ∧ w < lo + 2 * b ^ (4 * M + 4) ∧ occDE b d e w % M = y := by
  set P := 4 * M + 4 with hPdef
  have hP : 0 < P := by omega
  obtain ⟨A, hA1, hA2⟩ := exists_block lo (b ^ P) (pow_pos (by omega) P)
  have hA1' : lo ≤ A * b ^ P := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A * b ^ P < lo + b ^ P := by rw [Nat.mul_comm]; exact hA2
  -- Boundary bit `c` (first digit of `FfamDE` is 0): choose `t` with `(occ A + c + t) % M = y`.
  obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (occDE b d e A + (if (0:ℕ) = e ∧ A % b = d then 1 else 0) + t) % M = y := by
    set C := occDE b d e A + (if (0:ℕ) = e ∧ A % b = d then 1 else 0) with hCdef
    have hCM : C % M < M := Nat.mod_lt _ hM
    by_cases hle : C % M ≤ y
    · refine ⟨y - C % M, by omega, ?_⟩
      have h1 : (C + (y - C % M)) % M = y := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - C % M < M)]
        have h2 : C % M + (y - C % M) = y := by omega
        rw [h2]; exact Nat.mod_eq_of_lt hy
      exact h1
    · refine ⟨y + M - C % M, by omega, ?_⟩
      have h1 : (C + (y + M - C % M)) % M = y := by
        have h2 : (C + (y + M - C % M)) % M = (y + M) % M := by
          have h3 : C + (y + M - C % M) = (C % M + (y + M - C % M)) + M * (C / M) := by
            have hdm := Nat.div_add_mod C M
            omega
          rw [h3]
          have h4 : C % M + (y + M - C % M) = y + M := by omega
          rw [h4, Nat.add_mul_mod_self_left]
        rw [h2, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hy
      exact h1
  have hBlt : FfamDE b d e t < b ^ P := by
    have h1 := FfamDE_lt b d e t (by omega) hd he
    have h2 : 4 * t ≤ P := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  have hBlt2 : FfamDE b d e t < b ^ (P - 1) := by
    have h1 := FfamDE_lt b d e t (by omega) hd he
    have h2 : 4 * t ≤ P - 1 := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  by_cases hA0 : A = 0
  · have hlo : lo < b ^ P := by
      have h2 : b ^ P * A < lo + b ^ P := hA2
      subst hA0
      simp only [mul_zero] at h2
      omega
    obtain ⟨t2, ht2M, ht2Eq⟩ : ∃ t2, t2 < M ∧
        ((if (0:ℕ) = e ∧ (1:ℕ) % b = d then 1 else 0) + t2) % M = y := by
      set C1 := (if (0:ℕ) = e ∧ (1:ℕ) % b = d then (1:ℕ) else 0) with hC1def
      have hC1M : C1 % M < M := Nat.mod_lt _ hM
      by_cases hle : C1 % M ≤ y
      · refine ⟨y - C1 % M, by omega, ?_⟩
        have h1 : (C1 + (y - C1 % M)) % M = y := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - C1 % M < M)]
          have h2 : C1 % M + (y - C1 % M) = y := by omega
          rw [h2]; exact Nat.mod_eq_of_lt hy
        exact h1
      · refine ⟨y + M - C1 % M, by omega, ?_⟩
        have h1 : (C1 + (y + M - C1 % M)) % M = y := by
          have h2 : (C1 + (y + M - C1 % M)) % M = (y + M) % M := by
            have h3 : C1 + (y + M - C1 % M) = (C1 % M + (y + M - C1 % M)) + M * (C1 / M) := by
              have hdm := Nat.div_add_mod C1 M
              omega
            rw [h3]
            have h4 : C1 % M + (y + M - C1 % M) = y + M := by omega
            rw [h4, Nat.add_mul_mod_self_left]
          rw [h2, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hy
        exact h1
    have hB2lt : FfamDE b d e t2 < b ^ P := by
      have h1 := FfamDE_lt b d e t2 (by omega) hd he
      have h2 : 4 * t2 ≤ P := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hB2lt2 : FfamDE b d e t2 < b ^ (P - 1) := by
      have h1 := FfamDE_lt b d e t2 (by omega) hd he
      have h2 : 4 * t2 ≤ P - 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    refine ⟨1 * b ^ P + FfamDE b d e t2, by omega, by omega, ?_⟩
    · rw [occDE_block b d e 1 (FfamDE b d e t2) P (by omega) hd1 (by norm_num) hB2lt hP]
      have htop : (FfamDE b d e t2 / b ^ (P - 1)) % b = 0 := by
        have h1 : FfamDE b d e t2 / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hB2lt2
        rw [h1]; simp
      rw [htop]
      have h1occ : occDE b d e 1 = 0 := occDE_of_lt b d e 1 (by omega) (by omega)
      rw [h1occ, occDE_FfamDE b d e t2 (by omega) hd1 hd he hde]
      have hcomm : t2 + 0 + (if (0:ℕ) = e ∧ (1:ℕ) % b = d then 1 else 0) =
          (if (0:ℕ) = e ∧ (1:ℕ) % b = d then 1 else 0) + t2 := by ring
      rw [hcomm]
      exact ht2Eq
  · have hApos : 0 < A := Nat.pos_of_ne_zero hA0
    refine ⟨A * b ^ P + FfamDE b d e t, by omega, by omega, ?_⟩
    · rw [occDE_block b d e A (FfamDE b d e t) P (by omega) hd1 hApos hBlt hP]
      have htop : (FfamDE b d e t / b ^ (P - 1)) % b = 0 := by
        have h1 : FfamDE b d e t / b ^ (P - 1) = 0 := Nat.div_eq_of_lt hBlt2
        rw [h1]; simp
      rw [htop, occDE_FfamDE b d e t (by omega) hd1 hd he hde]
      have hmid : t + occDE b d e A + (if (0:ℕ) = e ∧ A % b = d then 1 else 0) =
          occDE b d e A + (if (0:ℕ) = e ∧ A % b = d then 1 else 0) + t := by ring
      rw [hmid]
      exact htEq

/-- Aligned-block point in a window with prescribed count and `A%b≠d` (`e = 0` case; the aligned-block
clause `last(A)≠d` of Lemma 3). The window has length `2*b*b^P`:
one of the two candidate blocks `A0`, `A0+1` satisfies `A%b≠d` and has room for a full block. -/
lemma window_occDE0 (b d M lo y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 0 < M) (hy : y < M) :
    ∃ w, lo ≤ w ∧ w < lo + 2 * b * b ^ (4 * M + 4) ∧ occDE b d 0 w % M = y ∧
      (w / b ^ (4 * M + 4)) % b ≠ d := by
  set P := 4 * M + 4 with hPdef
  have hP : 0 < P := by omega
  have hbP : 0 < b ^ P := pow_pos (by omega) P
  have hle1 : b ^ (P - 1) ≤ b ^ P := Nat.pow_le_pow_right (by omega) (by omega)
  -- Choose `t` with `(occ A + t) % M = y`.
  have htchoice : ∀ A : ℕ, ∃ t, t < M ∧ (occDE b d 0 A + t) % M = y := by
    intro A
    set C := occDE b d 0 A with hCdef
    have hCM : C % M < M := Nat.mod_lt _ hM
    by_cases hle : C % M ≤ y
    · refine ⟨y - C % M, by omega, ?_⟩
      have h1 : (C + (y - C % M)) % M = y := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - C % M < M)]
        have h2 : C % M + (y - C % M) = y := by omega
        rw [h2]; exact Nat.mod_eq_of_lt hy
      exact h1
    · refine ⟨y + M - C % M, by omega, ?_⟩
      have h1 : (C + (y + M - C % M)) % M = y := by
        have h2 : (C + (y + M - C % M)) % M = (y + M) % M := by
          have h3 : C + (y + M - C % M) = (C % M + (y + M - C % M)) + M * (C / M) := by
            have hdm := Nat.div_add_mod C M
            omega
          rw [h3]
          have h4 : C % M + (y + M - C % M) = y + M := by omega
          rw [h4, Nat.add_mul_mod_self_left]
        rw [h2, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hy
      exact h1
  have hF : ∀ t : ℕ, t < M → FfamDE b d 0 t < b ^ (P - 1) ∧ occDE b d 0 (FfamDE b d 0 t) = t := by
    intro t ht
    have h1 := FfamDE_lt b d 0 t (by omega) hd (by omega)
    have h2 : 4 * t ≤ P - 1 := by omega
    exact ⟨lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2),
      occDE_FfamDE b d 0 t (by omega) hd1 hd (by omega) (by omega)⟩
  obtain ⟨A0, hA1, hA2⟩ := exists_block lo (b ^ P) hbP
  have hA1' : lo ≤ A0 * b ^ P := by rw [Nat.mul_comm]; exact hA1
  have hA2' : A0 * b ^ P < lo + b ^ P := by rw [Nat.mul_comm]; exact hA2
  have hdm1 : (d + 1) % b ≠ d := by
    by_cases hlt : d + 1 < b
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : d + 1 = b := by omega
      rw [heq, Nat.mod_self]; omega
  have hconstruct : ∀ A : ℕ, 0 < A → A % b ≠ d → lo ≤ A * b ^ P →
      A * b ^ P + b ^ (P - 1) ≤ lo + 2 * b * b ^ P →
      ∃ w, lo ≤ w ∧ w < lo + 2 * b * b ^ P ∧ occDE b d 0 w % M = y ∧
        (w / b ^ P) % b ≠ d := by
    intro A hApos hAmod hAge hAroom
    obtain ⟨t, htM, htEq⟩ := htchoice A
    obtain ⟨hFlt, hFocc⟩ := hF t htM
    refine ⟨A * b ^ P + FfamDE b d 0 t, by omega, by omega, ?_, ?_⟩
    · rw [occDE_aligned0 b d A (FfamDE b d 0 t) P (by omega) hd1 hApos hFlt hP hAmod, hFocc]
      exact htEq
    · have hdiv : (A * b ^ P + FfamDE b d 0 t) / b ^ P = A := by
        have heq : A * b ^ P + FfamDE b d 0 t = b ^ P * A + FfamDE b d 0 t := by ring
        rw [heq, Nat.mul_add_div hbP,
          Nat.div_eq_of_lt (lt_of_lt_of_le hFlt hle1), add_zero]
      rw [hdiv]; exact hAmod
  by_cases hA1mod : (A0 + 1) % b ≠ d
  · apply hconstruct (A0 + 1) (by omega) hA1mod
    · have h : A0 * b ^ P ≤ (A0 + 1) * b ^ P := Nat.mul_le_mul_right _ (by omega)
      omega
    · have heq : (A0 + 1) * b ^ P = A0 * b ^ P + b ^ P := by ring
      have h3le : 3 * b ^ P ≤ 2 * b * b ^ P := by
        have h : (3:ℕ) * b ^ P ≤ (2 * b) * b ^ P := Nat.mul_le_mul_right _ (by omega)
        calc (3:ℕ) * b ^ P ≤ (2 * b) * b ^ P := h
          _ = 2 * b * b ^ P := by ring
      omega
  · push_neg at hA1mod
    have hA2mod : (A0 + 2) % b ≠ d := by
      have e1 : (A0 + 2) % b = ((A0 + 1) % b + 1) % b := by
        conv_lhs => rw [show A0 + 2 = (A0 + 1) + 1 by ring]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (1:ℕ) < b)]
      rw [e1, hA1mod]; exact hdm1
    apply hconstruct (A0 + 2) (by omega) hA2mod
    · have h : A0 * b ^ P ≤ (A0 + 2) * b ^ P := Nat.mul_le_mul_right _ (by omega)
      omega
    · have heq : (A0 + 2) * b ^ P = A0 * b ^ P + 2 * b ^ P := by ring
      have h4le : 4 * b ^ P ≤ 2 * b * b ^ P := by
        have h : (4:ℕ) * b ^ P ≤ (2 * b) * b ^ P := Nat.mul_le_mul_right _ (by omega)
        calc (4:ℕ) * b ^ P ≤ (2 * b) * b ^ P := h
          _ = 2 * b * b ^ P := by ring
      omega

/-- Hitting-interval core (non-full layers; the DE analogue of `DD.hitting_coreDD`): there are `s,u` with
the `occDE` count of `(β·b^s+u)/k` equal to `y` and length `≥ k+1` (via `window_occDE`/`window_occDE0`). -/
lemma hitting_coreDE (b d e k r β y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) (hkpos : 0 < k) (hβ : β < k)
    (hr : r < k) (M : ℕ) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDE b d e ((β * b ^ s + u) / k) % M = y ∧
      k + 1 ≤ s := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * (k * b ^ P) + 2 * k with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ s := ⟨_, rfl⟩
  have hsB : s < B := by
    rw [hB]
    exact Nat.lt_pow_self (by omega)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * B) k hkpos
  obtain ⟨w, hw1, hw2, hwchi⟩ := window_occDE b d e M lo y hb hd1 hd he hde hM0 hy
  have hkd : k * lo ≤ k * w := Nat.mul_le_mul_left k hw1
  have hkd1 : k * (w + 1) ≤ k * lo + 2 * (k * b ^ P) := by
    have hw2' : w < lo + 2 * b ^ P := hw2
    have hw1' : w + 1 ≤ lo + 2 * b ^ P := by omega
    have h := Nat.mul_le_mul_left k hw1'
    have heqC : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
    rw [heqC] at h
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

/-- Full-layer hitting interval (`e≥1` case; the DE analogue of `DD.hitting_fullDD`): a point with count `y` in the region where the first digit is `≠e`. -/
lemma hitting_fullDE (b d e k r β y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) (hk : Nat.Coprime k b) (hβ : β < k) (hr : r < k) (M : ℕ) (hM : 2 ≤ M) (hy : y < M)
    (hfull : isFull b e k β) (he1 : 1 ≤ e) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDE b d e ((β * b ^ s + u) / k) % M = y ∧
      k + 1 ≤ s ∧
      (((β * b ^ s + u) / k / b ^ (s - 1)) % b ≠ e) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := u1u2_bounds b e k hb he hk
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
  -- Common assembly: when the window lower bound `L` satisfies the three conditions, the window point `w` gives the required `u`.
  have hconstruct : ∀ (L : ℕ) (hL1 : β * b ^ s ≤ k * L + r)
      (hL2 : k * (L + 2 * b ^ P) ≤ (β + 1) * b ^ s)
      (hL3 : ∀ w : ℕ, L ≤ w → w < L + 2 * b ^ P → (w / b ^ (s - 1)) % b ≠ e),
      ∃ u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDE b d e ((β * b ^ s + u) / k) % M = y ∧
        (((β * b ^ s + u) / k / b ^ (s - 1)) % b ≠ e) := by
    intro L hL1 hL2 hL3
    obtain ⟨w, hw1, hw2, hwchi⟩ := window_occDE b d e M L y hb hd1 hd he hde hM0 hy
    have hkd : k * L ≤ k * w := Nat.mul_le_mul_left k hw1
    have hkd1 : k * (w + 1) ≤ k * (L + 2 * b ^ P) := by
      have h1 : w + 1 ≤ L + 2 * b ^ P := Nat.succ_le_of_lt hw2
      exact Nat.mul_le_mul_left k h1
    obtain ⟨u, hu⟩ : ∃ u, u = k * w + r - β * b ^ s := ⟨_, rfl⟩
    have hβB : β * b ^ s ≤ k * w + r := by omega
    have hsum : β * b ^ s + u = k * w + r := by omega
    have hu' : u < b ^ s := by
      have h1 : k * w + r < k * (w + 1) := by
        have heqX : k * (w + 1) = k * w + k := by ring
        omega
      have h3 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
      omega
    refine ⟨u, hu', ?_, ?_, ?_⟩
    · rw [hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
      exact hwchi
    · rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
      exact hL3 w hw1 hw2
  have hfull' : β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k) := hfull
  rcases hfull' with hβ1 | ⟨ht2k, hβ2⟩
  · -- `u1` branch: `L = lo`, the whole window lies below `e·b^(s-1)` (`δ1 ≥ 1` gives room).
    have hδ1 : 1 ≤ k * e - b * β := by
      rw [hβ1]; exact (delta1_pos b e k hb he1 he hk).1
    have hL1 : β * b ^ s ≤ k * lo + r := by omega
    have hL2 : k * (lo + 2 * b ^ P) ≤ (β + 1) * b ^ s := by
      have heqX : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
      have hle : b ^ (s - 1) ≤ b ^ s := Nat.pow_le_pow_right (by omega) (by omega)
      have hβ1eq : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
      omega
    have hup : k * (lo + 2 * b ^ P) < k * e * b ^ (s - 1) := by
      have heqX : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
      have h1 : (b * β + 1) * b ^ (s - 1) ≤ (k * e) * b ^ (s - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have e2 : (k * e) * b ^ (s - 1) = k * e * b ^ (s - 1) := by ring
      have e3 : (b * β + 1) * b ^ (s - 1) = (b * β) * b ^ (s - 1) + b ^ (s - 1) := by ring
      omega
    have hL3 : ∀ w : ℕ, lo ≤ w → w < lo + 2 * b ^ P → (w / b ^ (s - 1)) % b ≠ e := by
      intro w hw1 hw2
      have hwlt : w < e * b ^ (s - 1) := by
        by_contra hcon
        push_neg at hcon
        have h1 : k * (e * b ^ (s - 1)) ≤ k * w := Nat.mul_le_mul_left k hcon
        have h2 : k * w < k * (lo + 2 * b ^ P) := (Nat.mul_lt_mul_left hkpos).2 hw2
        have heqX : k * (e * b ^ (s - 1)) = k * e * b ^ (s - 1) := by ring
        omega
      have hdivlt : w / b ^ (s - 1) < e := by
        rw [Nat.div_lt_iff_lt_mul hBpos]
        have heqX : b ^ (s - 1) * e = e * b ^ (s - 1) := by ring
        omega
      rw [Nat.mod_eq_of_lt (by omega : w / b ^ (s - 1) < b)]
      omega
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hconstruct lo hL1 hL2 hL3
    exact ⟨s, u, hu1, hu2, hu3, hsge, hu4⟩
  · -- `u2` branch: `L = (e+1)·b^(s-1)`, the window first digit is exactly `e+1` (`δ2 ∈ [1,b)` gives the bounds).
    have hδ2ge : 1 ≤ k * (e + 1) - b * β := by
      rw [hβ2]; exact (delta2_bounds b e k hb he hk).2.2 ht2k
    have hδ2lt : k * (e + 1) - b * β < b := by
      rw [hβ2]; exact (delta2_bounds b e k hb he hk).2.1
    set L := (e + 1) * b ^ (s - 1) with hLdef
    have hL1 : β * b ^ s ≤ k * L + r := by
      have h1 : (b * β + 1) * b ^ (s - 1) ≤ (k * (e + 1)) * b ^ (s - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have e1 : k * L = (k * (e + 1)) * b ^ (s - 1) := by rw [hLdef]; ring
      have e2 : (b * β + 1) * b ^ (s - 1) = β * b ^ s + b ^ (s - 1) := by
        rw [hβs]; ring
      omega
    have hL2 : k * (L + 2 * b ^ P) ≤ (β + 1) * b ^ s := by
      have hle0 : k * (e + 1) + 1 ≤ b * (β + 1) := by
        have h1 : b * β + 1 ≤ k * (e + 1) := by omega
        have heqX : b * (β + 1) = b * β + b := by ring
        have h2 : b * β + b ≤ b * (β + 1) := by omega
        have h3 : 1 ≤ b := by omega
        omega
      have h1 : (k * (e + 1) + 1) * b ^ (s - 1) ≤ (b * (β + 1)) * b ^ (s - 1) :=
        Nat.mul_le_mul_right _ hle0
      have e1 : k * (L + 2 * b ^ P) = (k * (e + 1)) * b ^ (s - 1) + 2 * (k * b ^ P) := by
        rw [hLdef]; ring
      have e2 : (k * (e + 1) + 1) * b ^ (s - 1) =
          (k * (e + 1)) * b ^ (s - 1) + b ^ (s - 1) := by ring
      have h3 : 2 * (k * b ^ P) < b ^ (s - 1) := by omega
      omega
    have hL3 : ∀ w : ℕ, L ≤ w → w < L + 2 * b ^ P → (w / b ^ (s - 1)) % b ≠ e := by
      intro w hw1 hw2
      have hge : (e + 1) * b ^ (s - 1) ≤ w := by rw [hLdef] at hw1; exact hw1
      have hlt : w < (e + 2) * b ^ (s - 1) := by
        have hB2 : 2 * b ^ P ≤ b ^ (s - 1) := by
          have hle : 2 * (k * b ^ P) ≤ b ^ (s - 1) := by omega
          have h1 : 2 * b ^ P ≤ 2 * (k * b ^ P) := by
            have h2 : b ^ P ≤ k * b ^ P := Nat.le_mul_of_pos_left _ hkpos
            have h3 : 2 * b ^ P ≤ 2 * (k * b ^ P) := Nat.mul_le_mul_left 2 h2
            exact h3
          omega
        have hw2l : w < (e + 1) * b ^ (s - 1) + 2 * b ^ P := by
          rw [hLdef] at hw2; omega
        have heqX : (e + 2) * b ^ (s - 1) = (e + 1) * b ^ (s - 1) + b ^ (s - 1) := by ring
        omega
      have hdiv : w / b ^ (s - 1) = e + 1 := by
        have h1 : e + 1 ≤ w / b ^ (s - 1) := (Nat.le_div_iff_mul_le hBpos).2 hge
        have h2 : w / b ^ (s - 1) < e + 2 := by
          rw [Nat.div_lt_iff_lt_mul hBpos]
          have heqX : b ^ (s - 1) * (e + 2) = (e + 2) * b ^ (s - 1) := by ring
          omega
        omega
      rw [hdiv]
      by_cases hdb : e + 1 < b
      · rw [Nat.mod_eq_of_lt hdb]; omega
      · have hd1b : e + 1 = b := by omega
        rw [hd1b, Nat.mod_self]; omega
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hconstruct L hL1 hL2 hL3
    exact ⟨s, u, hu1, hu2, hu3, hsge, hu4⟩

/-- Full-layer hitting interval (`e=0` case): a point with count `y` in the region where the first digit is `≠0` (`u ≥ b^(s-1)`). -/
lemma hitting_fullDE0 (b d k r β y : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hk : Nat.Coprime k b) (hβ : β < k) (hr : r < k) (M : ℕ) (hM : 2 ≤ M) (hy : y < M)
    (hfull : isFull0 b k β) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDE b d 0 ((β * b ^ s + u) / k) % M = y ∧
      k + 1 ≤ s ∧
      (((β * b ^ s + u) / k / b ^ (s - 1)) % b ≠ 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hβs : β = sOf b k := hfull
  have hb1 : b * sOf b k ≤ k := by
    have h := Nat.div_mul_le_self k b
    have hc : b * (k / b) = (k / b) * b := Nat.mul_comm _ _
    have hss : sOf b k = k / b := rfl
    rw [hss]
    omega
  have hb2 : k < b * (sOf b k + 1) := by
    have hss : sOf b k = k / b := rfl
    rw [hss]
    have hdm := Nat.div_add_mod k b
    have hmodlt : k % b < b := Nat.mod_lt _ (by omega)
    have e3 : b * (k / b + 1) = b * (k / b) + b := by ring
    have hc : b * (k / b) = (k / b) * b := Nat.mul_comm _ _
    omega
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * b * (k * b ^ P) + k + r + 2 with hsdef
  have hsge : k + 1 ≤ s := by omega
  have hBpos : 0 < b ^ (s - 1) := by positivity
  have hBbig : k + r + 2 * b * (k * b ^ P) + 1 ≤ b ^ (s - 1) := by
    have h1 : k + r + 2 * b * (k * b ^ P) + 1 < b ^ (k + r + 2 * b * (k * b ^ P) + 1) :=
      Nat.lt_pow_self (by omega)
    have h2 : b ^ (k + r + 2 * b * (k * b ^ P) + 1) ≤ b ^ (s - 1) :=
      Nat.pow_le_pow_right (by omega) (by rw [hsdef]; omega)
    omega
  have hpow : b ^ s = b * b ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ]; ring
  set L := b ^ (s - 1) with hLdef
  have hconstruct : ∀ (Lw : ℕ) (hL1 : β * b ^ s ≤ k * Lw + r)
      (hL2 : k * (Lw + 2 * b * b ^ P) ≤ (β + 1) * b ^ s)
      (hL3 : ∀ w : ℕ, Lw ≤ w → w < Lw + 2 * b * b ^ P → (w / b ^ (s - 1)) % b ≠ 0),
      ∃ u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧ occDE b d 0 ((β * b ^ s + u) / k) % M = y ∧
        (((β * b ^ s + u) / k / b ^ (s - 1)) % b ≠ 0) := by
    intro Lw hL1 hL2 hL3
    obtain ⟨w, hw1, hw2, hwchi, -⟩ := window_occDE0 b d M Lw y hb hd1 hd hM0 hy
    have hkd : k * Lw ≤ k * w := Nat.mul_le_mul_left k hw1
    have hkd1 : k * (w + 1) ≤ k * (Lw + 2 * b * b ^ P) := by
      have h1 : w + 1 ≤ Lw + 2 * b * b ^ P := Nat.succ_le_of_lt hw2
      exact Nat.mul_le_mul_left k h1
    obtain ⟨u, hu⟩ : ∃ u, u = k * w + r - β * b ^ s := ⟨_, rfl⟩
    have hβB : β * b ^ s ≤ k * w + r := by omega
    have hsum : β * b ^ s + u = k * w + r := by omega
    have hu' : u < b ^ s := by
      have h1 : k * w + r < k * (w + 1) := by
        have heqX : k * (w + 1) = k * w + k := by ring
        omega
      have h3 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
      omega
    refine ⟨u, hu', ?_, ?_, ?_⟩
    · rw [hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
      exact hwchi
    · rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
      exact hL3 w hw1 hw2
  have hbβle : b * β ≤ k := by rw [hβs]; exact hb1
  have hbβge : k + 1 ≤ b * (β + 1) := by
    have h : b * (sOf b k + 1) = b * (β + 1) := by rw [hβs]
    omega
  have hL1 : β * b ^ s ≤ k * L + r := by
    calc β * b ^ s = (b * β) * b ^ (s - 1) := by rw [hpow]; ring
      _ ≤ k * b ^ (s - 1) := Nat.mul_le_mul_right _ hbβle
      _ = k * L := rfl
      _ ≤ k * L + r := Nat.le_add_right _ _
  have hL2 : k * (L + 2 * b * b ^ P) ≤ (β + 1) * b ^ s := by
    have h3 : 2 * b * (k * b ^ P) < b ^ (s - 1) := by omega
    calc k * (L + 2 * b * b ^ P) = k * b ^ (s - 1) + 2 * b * (k * b ^ P) := by
          rw [hLdef]; ring
      _ ≤ k * b ^ (s - 1) + b ^ (s - 1) := Nat.add_le_add_left (le_of_lt h3) _
      _ = (k + 1) * b ^ (s - 1) := by ring
      _ ≤ (b * (β + 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ hbβge
      _ = (β + 1) * b ^ s := by rw [hpow]; ring
  have hL3 : ∀ w : ℕ, L ≤ w → w < L + 2 * b * b ^ P → (w / b ^ (s - 1)) % b ≠ 0 := by
    intro w hw1 hw2
    have hge : b ^ (s - 1) ≤ w := by rw [hLdef] at hw1; exact hw1
    have hlt : w < 2 * b ^ (s - 1) := by
      have hB2 : 2 * b * b ^ P ≤ b ^ (s - 1) := by
        have hle : 2 * b * (k * b ^ P) + 1 ≤ b ^ (s - 1) := by omega
        have h1 : 2 * b * b ^ P ≤ 2 * b * (k * b ^ P) := by
          have h2 : b ^ P ≤ k * b ^ P := Nat.le_mul_of_pos_left _ hkpos
          have h3 : 2 * b * b ^ P ≤ 2 * b * (k * b ^ P) := by
            have h4 : (k * b ^ P) = (1:ℕ) * (k * b ^ P) := by ring
            nlinarith
          exact h3
        omega
      have hw2l : w < b ^ (s - 1) + 2 * b * b ^ P := by
        rw [hLdef] at hw2; omega
      omega
    have hdiv : w / b ^ (s - 1) = 1 := by
      have h1 : 1 ≤ w / b ^ (s - 1) := (Nat.le_div_iff_mul_le hBpos).2 (by simpa using hge)
      have h2 : w / b ^ (s - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hBpos]
        simpa using hlt
      omega
    rw [hdiv]
    have h1b : (1:ℕ) % b = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1b]
    omega
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hconstruct L hL1 hL2 hL3
  exact ⟨s, u, hu1, hu2, hu3, hsge, hu4⟩

/-- A digit with `κ=e` in the full `u1` branch (the DE analogue of `DD.exists_carry_d_t1`): `c0=δ1` gives
`(b·u1+c0)/k=e` and `b·u1+c0=k·e`. -/
lemma exists_carry_e_u1 (b e k : ℕ) (hb : 3 ≤ b) (he1 : 1 ≤ e) (he : e < b)
    (hk : Nat.Coprime k b) :
    ∃ c0, c0 < b ∧ (b * u1Of b e k + c0) / k = e ∧
      b * u1Of b e k + c0 = k * e := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, -, -⟩ := u1u2_bounds b e k hb he hk
  obtain ⟨-, hδ2⟩ := delta1_pos b e k hb he1 he hk
  have ht1k : u1Of b e k < k := u1_lt_k b e k he1 he hk hb
  refine ⟨k * e - b * u1Of b e k, hδ2, ?_, by omega⟩
  rw [carry_eq_e_iff b e k (u1Of b e k) _ ht1k hδ2 hkpos]
  have hkk : k * (e + 1) = k * e + k := by ring
  constructor <;> omega

/-- A digit with `κ=e` in the full `u2` branch (the DE analogue of `DD.carry_d_t2_zero`): take `c0=0` when `u1<u2<k`.
 -/
lemma carry_e_u2_zero (b e k : ℕ) (hb : 3 ≤ b) (he : e < b)
    (hk : Nat.Coprime k b) (h12 : u1Of b e k < u2Of b e k) (h2k : u2Of b e k < k) :
    (b * u2Of b e k + 0) / k = e := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := u1u2_bounds b e k hb he hk
  obtain ⟨-, -, hδ2ge⟩ := delta2_bounds b e k hb he hk
  have hδ2 : 1 ≤ k * (e + 1) - b * u2Of b e k := hδ2ge h2k
  rw [carry_eq_e_iff b e k (u2Of b e k) 0 h2k (by omega) hkpos]
  have hlow : k * e ≤ b * u2Of b e k := by
    have h10 : u1Of b e k + 1 ≤ u2Of b e k := by omega
    have h11 : b * (u1Of b e k + 1) ≤ b * u2Of b e k :=
      Nat.mul_le_mul_left b h10
    omega
  constructor <;> omega

/-- A digit with `κ=0` in the full `e=0` branch: `c0=0` (since `k-bs≥1` gives `bs<k`). -/
lemma carry_zero_s (b k : ℕ) (hb : 3 ≤ b)
    (hk : Nat.Coprime k b) :
    (b * sOf b k + 0) / k = 0 := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [carry_eq_e_iff b 0 k (sOf b k) 0 (by
    have h1 : sOf b k < k := by
      unfold sOf
      rw [Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)]
      have h2 : k * 1 < k * b := Nat.mul_lt_mul_of_pos_left (by omega) hkpos
      simpa using h2
    exact h1) (by omega) hkpos]
  have hle : b * sOf b k ≤ k := by
    unfold sOf
    have h := Nat.div_mul_le_self k b
    have hc : b * (k / b) = (k / b) * b := Nat.mul_comm _ _
    omega
  have hlt : b * sOf b k < k := by
    by_contra hge
    push_neg at hge
    have heq : b * sOf b k = k := by omega
    have hdiv : b ∣ k := ⟨sOf b k, heq.symm⟩
    have hbd : Nat.gcd b k = 1 := by rw [Nat.gcd_comm]; exact hk
    have h1 : b ∣ 1 := by
      have h : b ∣ Nat.gcd b k := Nat.dvd_gcd (dvd_refl b) hdiv
      rw [hbd] at h
      exact h
    have hle1 := Nat.le_of_dvd (by norm_num) h1
    omega
  constructor <;> omega

/-- Successor count (when `κ=e`): the `xsOfDE` count of `(X·b+c0)/k` is `cnt+last`. -/
lemma succ_cnt_eq_of_carryDE (b d e M k X e0 : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (he : e < b) (hM : 0 < M)
    (hkpos : 0 < k) (he0 : e0 < b)
    (hcarry : (b * (X % k) + e0) / k = e) :
    (xsOfDE b d e M ((X * b + e0) / k)).2.2 =
      ((xsOfDE b d e M (X / k)).2.2 + (xsOfDE b d e M (X / k)).2.1) % M := by
  have hdiv1 : (X * b + e0) / k = (X / k) * b + e := by
    have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
    have e : X * b + e0 = k * ((X / k) * b) + (b * (X % k) + e0) := by
      have h2 : X * b + e0 = (k * (X / k) + X % k) * b + e0 :=
        congrArg (fun x : ℕ => x * b + e0) hdm.symm
      rw [h2]; ring
    rw [e, Nat.mul_add_div hkpos, hcarry]
  have hstate : xsOfDE b d e M ((X * b + e0) / k) =
      feedDigitDE b d e M (xsOfDE b d e M (X / k)) e := by
    rw [hdiv1]
    exact (feedDigitDE_xsOfDE b d e M (X / k) e (show (1:ℕ) < b by omega) hd1 he).symm
  rw [hstate]
  by_cases hst : (xsOfDE b d e M (X / k)).1 = 0
  · have hx : xsOfDE b d e M (X / k) = (0, 0, 0) := by
      by_cases hq0 : X / k = 0
      · rw [hq0]; exact xsOfDE_zero b d e M
      · simp [xsOfDE, hq0] at hst
    rw [hx]
    by_cases he0z : e = 0
    · simp [feedDigitDE, he0z]
    · simp [feedDigitDE, he0z]
  · have h1 : (feedDigitDE b d e M (xsOfDE b d e M (X / k)) e) =
        (1, if e = d then 1 else 0, ((xsOfDE b d e M (X / k)).2.2 + (xsOfDE b d e M (X / k)).2.1) % M) := by
      simp [feedDigitDE, hst]
    rw [h1]

/-- Successor layer (when `b·β+c0=k·e` the next layer is 0; the DE analogue of `DD.succ_layer_of_carry`). -/
lemma succ_layer_of_carryDE (b d e k X e0 : ℕ) (hkpos : 0 < k)
    (hcarry : (b * (X % k) + e0) / k = e) (hβe : b * (X % k) + e0 = k * e) :
    (X * b + e0) % k = 0 := by
  have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
  have heq : X * b + e0 = (b * (X % k) + e0) + k * ((X / k) * b) := by
    have h2 : X * b + e0 = (k * (X / k) + X % k) * b + e0 :=
      congrArg (fun x : ℕ => x * b + e0) hdm.symm
    rw [h2]; ring
  rw [heq, hβe]
  have hsum : k * e + k * ((X / k) * b) = k * (e + (X / k) * b) := by ring
  rw [hsum]
  exact Nat.mul_mod_right _ _

theorem copKey_suff (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (he1 : 1 ≤ e) (N N' : ℕ)
    (h : copKey b e M R k r (N % k) (xsOfDE b d e M (N / k)) =
      copKey b e M R k r (N' % k) (xsOfDE b d e M (N' / k))) :
    qDE b d e M R k r N = qDE b d e M R k r N' := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have key : ∀ (A B : ℕ), copKey b e M R k r (A % k) (xsOfDE b d e M (A / k)) =
      copKey b e M R k r (B % k) (xsOfDE b d e M (B / k)) → ∀ w, w ∈ qDE b d e M R k r A → w ∈ qDE b d e M R k r B := by
    intro A B h w hw
    have hβ : (A % k) = (B % k) := by
      have ekey := congrArg Prod.fst h
      simp only [copKey] at ekey
      split_ifs at ekey
      all_goals simp only [] at ekey
      all_goals exact ekey
    have hβlt : A % k < k := Nat.mod_lt _ hkpos
    rw [accept_of_coord b d e M R k r A (by omega) hd1 hkpos w] at hw
    rw [hβ] at hw
    rw [accept_of_coord b d e M R k r B (by omega) hd1 hkpos w]
    obtain ⟨h1, h2⟩ := hw
    refine ⟨h1, ?_⟩
    have hacc := h2
    by_cases hfull : isFull b e k (A % k)
    · rcases hfull with ht1 | ⟨ht2k, ht2⟩
      · have hcnt : (xsOfDE b d e M (A / k)).2.2 = (xsOfDE b d e M (B / k)).2.2 := by
          have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
          have ht' : (B % k) = u1Of b e k := by rw [← hβ]; exact ht1
          simp only [copKey, ht1, ht', ↓reduceIte] at e1
          simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e1 ⊢
          exact e1
        have hlast : (xsOfDE b d e M (A / k)).2.1 = (xsOfDE b d e M (B / k)).2.1 := by
          have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have ht' : (B % k) = u1Of b e k := by rw [← hβ]; exact ht1
          simp only [copKey, ht1, ht', ↓reduceIte] at e2
          simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e2 ⊢
          exact e2
        rw [hcnt, hlast] at hacc
        exact hacc
      · have hcnt : (xsOfDE b d e M (A / k)).2.2 = (xsOfDE b d e M (B / k)).2.2 := by
          have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
          have ht' : (B % k) = u2Of b e k := by rw [← hβ]; exact ht2
          by_cases h1eq : (A % k) = u1Of b e k
          · have h1eq' : (B % k) = u1Of b e k := by rw [← hβ]; exact h1eq
            simp only [copKey, h1eq, h1eq', ↓reduceIte] at e1
            simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e1 ⊢
            exact e1
          · have h1eq' : ¬ ((B % k) = u1Of b e k) := by rw [← hβ]; exact h1eq
            have ht2' : (B % k) = u2Of b e k := ht'
            simp only [copKey, h1eq, h1eq', ht2, ht2', ht2k, ↓reduceIte, and_true] at e1
            simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e1 ⊢
            exact e1
        have hlast : (xsOfDE b d e M (A / k)).2.1 = (xsOfDE b d e M (B / k)).2.1 := by
          have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have ht' : (B % k) = u2Of b e k := by rw [← hβ]; exact ht2
          by_cases h1eq : (A % k) = u1Of b e k
          · have h1eq' : (B % k) = u1Of b e k := by rw [← hβ]; exact h1eq
            simp only [copKey, h1eq, h1eq', ↓reduceIte] at e2
            simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e2 ⊢
            exact e2
          · have h1eq' : ¬ ((B % k) = u1Of b e k) := by rw [← hβ]; exact h1eq
            have ht2' : (B % k) = u2Of b e k := ht'
            simp only [copKey, h1eq, h1eq', ht2, ht2', ht2k, ↓reduceIte, and_true] at e2
            simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e2 ⊢
            exact e2
        rw [hcnt, hlast] at hacc
        exact hacc
    · have heff : effCnt b e M k (A % k) (xsOfDE b d e M (A / k)) =
          effCnt b e M k (B % k) (xsOfDE b d e M (B / k)) := by
        have ekey := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        by_cases hcond : (A % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k
        · have hcond' : (B % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k := by rw [← hβ]; exact hcond
          have hnot1 : ¬ ((A % k) = u1Of b e k) := fun hh => hfull (Or.inl hh)
          have hnot1' : ¬ ((B % k) = u1Of b e k) := fun hh => hfull (Or.inl (by rw [← hβ] at hh; exact hh))
          have hnot2 : ¬ (u2Of b e k < k ∧ (A % k) = u2Of b e k) := fun hh => hfull (Or.inr hh)
          have hnot2' : ¬ (u2Of b e k < k ∧ (B % k) = u2Of b e k) := fun hh => hfull (Or.inr ⟨hh.1, by exact hβ.trans hh.2⟩)
          simp only [copKey, hnot1, hnot2, hnot1', hnot2', hcond, hcond', ↓reduceIte] at ekey
          rw [hcond.1, hcond'.1]
          have hrn1 : ¬ (r = u1Of b e k) := by omega
          have hrn2 : ¬ (u2Of b e k < k ∧ r = u2Of b e k) := by omega
          simp only [hrn1, hrn2, ↓reduceIte, and_true] at ekey
          exact ekey
        · have hcond' : ¬ ((B % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k) := by
            rw [← hβ]; exact hcond
          have hnot1 : ¬ ((A % k) = u1Of b e k) := fun hh => hfull (Or.inl hh)
          have hnot1' : ¬ ((B % k) = u1Of b e k) := fun hh => hfull (Or.inl (by rw [← hβ] at hh; exact hh))
          have hnot2 : ¬ (u2Of b e k < k ∧ (A % k) = u2Of b e k) := fun hh => hfull (Or.inr hh)
          have hnot2' : ¬ (u2Of b e k < k ∧ (B % k) = u2Of b e k) := fun hh => hfull (Or.inr ⟨hh.1, by exact hβ.trans hh.2⟩)
          simp only [copKey, hnot1, hnot2, hnot1', hnot2', hcond, hcond', ↓reduceIte] at ekey
          rw [hβ] at ekey ⊢
          exact ekey
      have haccbit : accBit R r (A % k) (xsOfDE b d e M (A / k)) =
          accBit R r (B % k) (xsOfDE b d e M (B / k)) := by
        by_cases hcond : (A % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k
        · have ekey := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have hcond' : (B % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k := by rw [← hβ]; exact hcond
          have hnot1 : ¬ ((A % k) = u1Of b e k) := fun hh => hfull (Or.inl hh)
          have hnot1' : ¬ ((B % k) = u1Of b e k) := fun hh => hfull (Or.inl (by rw [← hβ] at hh; exact hh))
          have hnot2 : ¬ (u2Of b e k < k ∧ (A % k) = u2Of b e k) := fun hh => hfull (Or.inr hh)
          have hnot2' : ¬ (u2Of b e k < k ∧ (B % k) = u2Of b e k) := fun hh => hfull (Or.inr ⟨hh.1, by exact hβ.trans hh.2⟩)
          simp only [copKey, hnot1, hnot2, hnot1', hnot2', hcond, hcond', ↓reduceIte] at ekey
          rw [hcond.1, hcond'.1]
          have hrn1 : ¬ (r = u1Of b e k) := by omega
          have hrn2 : ¬ (u2Of b e k < k ∧ r = u2Of b e k) := by omega
          simp only [hrn1, hrn2, ↓reduceIte, and_true] at ekey
          exact ekey
        · by_cases hβr : (A % k) = r
          · have hδ : ¬ (u1Of b e k < (A % k) ∧ (A % k) < u2Of b e k) := by
              intro hh
              exact hcond ⟨hβr, by rw [hβr] at hh; exact hh.1, by rw [hβr] at hh; exact hh.2⟩
            have hcnt : (xsOfDE b d e M (A / k)).2.2 = (xsOfDE b d e M (B / k)).2.2 := by
              have eeff2 := heff
              have hδ' : ¬ (u1Of b e k < (B % k) ∧ (B % k) < u2Of b e k) := by rw [← hβ]; exact hδ
              rw [effCnt_xsOfDE, effCnt_xsOfDE, if_neg hδ, if_neg hδ'] at eeff2
              simp only [Nat.mul_zero, Nat.add_zero] at eeff2
              rw [Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d e M _ hM0),
                Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d e M _ hM0)] at eeff2
              exact eeff2
            rw [accBit_xsOfDE, accBit_xsOfDE]
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            simp [hβr, hβ'r, hcnt]
          · have hβ'r : (B % k) ≠ r := by rw [← hβ]; exact hβr
            rw [accBit_xsOfDE, accBit_xsOfDE]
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
        have hneA : ¬ ((0:ℕ) ≠ 0 ∧ (B % k / k / b ^ (0 - 1)) % b = e ∧
            (xsOfDE b d e M (A / k)).2.1 = 1) :=
          fun h => h.1 rfl
        have hneB : ¬ ((0:ℕ) ≠ 0 ∧ (B % k / k / b ^ (0 - 1)) % b = e ∧
            (xsOfDE b d e M (B / k)).2.1 = 1) :=
          fun h => h.1 rfl
        rw [if_neg hneA] at hacc
        rw [if_neg hneB]
        rw [hdiv0] at hacc ⊢
        simp only [occDE_zero, Nat.add_zero] at hacc ⊢
        by_cases hmid : u1Of b e k < (A % k) ∧ (A % k) < u2Of b e k
        · by_cases hβr : (A % k) = r
          · have hcond : (A % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k :=
              ⟨hβr, by rw [← hβr]; exact hmid.1, by rw [← hβr]; exact hmid.2⟩
            have eacc := haccbit
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            rw [accBit_xsOfDE, accBit_xsOfDE, hβr, hβ'r] at eacc
            simp only [true_and] at eacc
            by_cases hc1 : (xsOfDE b d e M (A / k)).2.2 = R
            · have hc2 : (xsOfDE b d e M (B / k)).2.2 = R := by
                by_contra hc2
                rw [if_pos hc1, if_neg hc2] at eacc
                norm_num at eacc
              rw [Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d e M _ hM0), hc2]
            · exfalso
              apply hc1
              have hccA : (xsOfDE b d e M (A / k)).2.2 % M = R := hacc
              rw [Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d e M _ hM0)] at hccA
              exact hccA
          · exfalso
            rw [hl0, hval0] at h1
            simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.mod_mod] at h1
            exact hβr (hβ.trans h1)
        · have eeff := heff
          have hmid' : ¬ (u1Of b e k < (B % k) ∧ (B % k) < u2Of b e k) := by rw [← hβ]; exact hmid
          rw [effCnt_xsOfDE, effCnt_xsOfDE, if_neg hmid, if_neg hmid'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff ⊢
          rw [eeff] at hacc
          exact hacc
      · have hspos : 0 < w.length := Nat.pos_of_ne_zero hl0
        have hval : val b w < b ^ w.length := val_lt_base_pow_length (by omega) w
        have hdigit := digit_eq_e_iff b d e k (B % k) w.length (val b w) hb hd1 hd he hk
          (hβ ▸ hβlt) hspos hval (by rw [← hβ]; exact hfull)
        have hdigiff : (((B % k) * b ^ w.length + val b w) / k /
            b ^ (w.length - 1)) % b = e ↔
            u1Of b e k < (B % k) ∧ (B % k) < u2Of b e k := hdigit
        by_cases hmid : u1Of b e k < (A % k) ∧ (A % k) < u2Of b e k
        · have hmid' : u1Of b e k < (B % k) ∧ (B % k) < u2Of b e k := hβ ▸ hmid
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = e := hdigiff.2 hmid'
          have hdigA : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = e := hdig
          have hbnd : ∀ q : ℕ,
              (if w.length ≠ 0 ∧ (((B % k) * b ^ w.length + val b w) / k / b ^ (w.length - 1)) % b = e ∧
                  (xsOfDE b d e M q).2.1 = 1 then 1 else 0) =
                (xsOfDE b d e M q).2.1 := by
            intro q
            have hlt2 : (xsOfDE b d e M q).2.1 < 2 := xsOfDE_last_lt b d e M q
            by_cases hk1 : (xsOfDE b d e M q).2.1 = 1
            · rw [if_pos ⟨hl0, hdigA, hk1⟩, hk1]
            · have h0 : (xsOfDE b d e M q).2.1 = 0 := by omega
              rw [if_neg (by rintro ⟨-, -, h2⟩; omega), h0]
          rw [hbnd (A / k)] at hacc
          rw [hbnd (B / k)]
          have eeff := heff
          rw [effCnt_xsOfDE, effCnt_xsOfDE, if_pos hmid, if_pos hmid'] at eeff
          simp only [Nat.mul_one] at eeff
          have hswap1 : ((xsOfDE b d e M (A / k)).2.2 +
              occDE b d e (((B % k) * b ^ w.length + val b w) / k) + (xsOfDE b d e M (A / k)).2.1) =
              ((xsOfDE b d e M (A / k)).2.2 + (xsOfDE b d e M (A / k)).2.1) +
                occDE b d e (((B % k) * b ^ w.length + val b w) / k) := by ring
          have hswap2 : ((xsOfDE b d e M (B / k)).2.2 +
              occDE b d e (((B % k) * b ^ w.length + val b w) / k) + (xsOfDE b d e M (B / k)).2.1) =
              ((xsOfDE b d e M (B / k)).2.2 + (xsOfDE b d e M (B / k)).2.1) +
                occDE b d e (((B % k) * b ^ w.length + val b w) / k) := by ring
          rw [hswap1] at hacc
          rw [hswap2]
          have hmodeq : ((xsOfDE b d e M (A / k)).2.2 + (xsOfDE b d e M (A / k)).2.1) ≡
              ((xsOfDE b d e M (B / k)).2.2 + (xsOfDE b d e M (B / k)).2.1) [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occDE b d e (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
        · have hmid' : ¬ (u1Of b e k < (B % k) ∧ (B % k) < u2Of b e k) := by rw [← hβ]; exact hmid
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b ≠ e := fun hc => hmid' (hdigiff.1 hc)
          have hneA : ¬ (w.length ≠ 0 ∧ (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = e ∧ (xsOfDE b d e M (A / k)).2.1 = 1) :=
            fun hc => hdig hc.2.1
          have hneB : ¬ (w.length ≠ 0 ∧ (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = e ∧ (xsOfDE b d e M (B / k)).2.1 = 1) :=
            fun hc => hdig hc.2.1
          rw [if_neg hneA] at hacc
          rw [if_neg hneB]
          simp only [Nat.add_zero] at hacc ⊢
          have eeff := heff
          rw [effCnt_xsOfDE, effCnt_xsOfDE, if_neg hmid, if_neg hmid'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff
          have hmodeq : (xsOfDE b d e M (A / k)).2.2 ≡ (xsOfDE b d e M (B / k)).2.2 [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occDE b d e (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
  ext w
  constructor
  · intro hw
    exact key N N' h w hw
  · intro hw
    exact key N' N h.symm w hw

/-- Sufficiency (`e = 0` case, Theorem 4'): equal keys give equal quotients. -/
theorem copKey0_suff (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hde : d ≠ 0) (N N' : ℕ)
    (h : copKey0 b M R k r (N % k) (xsOfDE b d 0 M (N / k)) =
      copKey0 b M R k r (N' % k) (xsOfDE b d 0 M (N' / k))) :
    qDE b d 0 M R k r N = qDE b d 0 M R k r N' := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have key : ∀ (A B : ℕ), copKey0 b M R k r (A % k) (xsOfDE b d 0 M (A / k)) =
      copKey0 b M R k r (B % k) (xsOfDE b d 0 M (B / k)) → ∀ w, w ∈ qDE b d 0 M R k r A → w ∈ qDE b d 0 M R k r B := by
    intro A B h w hw
    have hβ : (A % k) = (B % k) := by
      have ekey := congrArg Prod.fst h
      simp only [copKey0] at ekey
      split_ifs at ekey
      all_goals simp only [] at ekey
      all_goals exact ekey
    have hβlt : A % k < k := Nat.mod_lt _ hkpos
    rw [accept_of_coord b d 0 M R k r A (by omega) hd1 hkpos w] at hw
    rw [hβ] at hw
    rw [accept_of_coord b d 0 M R k r B (by omega) hd1 hkpos w]
    obtain ⟨h1, h2⟩ := hw
    refine ⟨h1, ?_⟩
    have hacc := h2
    by_cases hfull : isFull0 b k (A % k)
    · have hcnt : (xsOfDE b d 0 M (A / k)).2.2 = (xsOfDE b d 0 M (B / k)).2.2 := by
        have e1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        have ht' : (B % k) = sOf b k := by rw [← hβ]; exact hfull
        simp only [copKey0] at e1
        have hfeq : (A % k) = sOf b k := hfull
        rw [if_pos hfeq, if_pos ht'] at e1
        simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e1 ⊢
        exact e1
      have hlast : (xsOfDE b d 0 M (A / k)).2.1 = (xsOfDE b d 0 M (B / k)).2.1 := by
        have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
        have ht' : (B % k) = sOf b k := by rw [← hβ]; exact hfull
        simp only [copKey0] at e2
        have hfeq : (A % k) = sOf b k := hfull
        rw [if_pos hfeq, if_pos ht'] at e2
        simp [xsOfDE_cnt_eq, xsOfDE_last_eq] at e2 ⊢
        exact e2
      rw [hcnt, hlast] at hacc
      exact hacc
    · have heff : effCnt0 b M k (A % k) (xsOfDE b d 0 M (A / k)) =
          effCnt0 b M k (B % k) (xsOfDE b d 0 M (B / k)) := by
        have ekey := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h
        by_cases hcond : (A % k) = r ∧ r < sOf b k
        · have hcond' : (B % k) = r ∧ r < sOf b k := by rw [← hβ]; exact hcond
          have hfull' : ¬ ((B % k) = sOf b k) := by rw [← hβ]; exact hfull
          simp only [copKey0] at ekey
          have hfA : ¬ ((A % k) = sOf b k) := hfull
          rw [if_neg hfA, if_neg hfull', if_pos hcond, if_pos hcond'] at ekey
          rw [hcond.1, hcond'.1] at ekey
          simp only [] at ekey
          rw [hcond.1, hcond'.1]
          exact ekey
        · have hcond' : ¬ ((B % k) = r ∧ r < sOf b k) := by
            rw [← hβ]; exact hcond
          have hfull' : ¬ ((B % k) = sOf b k) := by rw [← hβ]; exact hfull
          simp only [copKey0] at ekey
          have hfA : ¬ ((A % k) = sOf b k) := hfull
          rw [if_neg hfA, if_neg hfull', if_neg hcond, if_neg hcond'] at ekey
          rw [hβ] at ekey ⊢
          exact ekey
      have haccbit : accBit R r (A % k) (xsOfDE b d 0 M (A / k)) =
          accBit R r (B % k) (xsOfDE b d 0 M (B / k)) := by
        by_cases hcond : (A % k) = r ∧ r < sOf b k
        · have ekey := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h
          have hcond' : (B % k) = r ∧ r < sOf b k := by rw [← hβ]; exact hcond
          have hfull' : ¬ ((B % k) = sOf b k) := by rw [← hβ]; exact hfull
          simp only [copKey0] at ekey
          have hfA : ¬ ((A % k) = sOf b k) := hfull
          rw [if_neg hfA, if_neg hfull', if_pos hcond, if_pos hcond'] at ekey
          rw [hcond.1, hcond'.1] at ekey
          simp only [] at ekey
          rw [hcond.1, hcond'.1]
          exact ekey
        · by_cases hβr : (A % k) = r
          · have hδ : ¬ ((A % k) < sOf b k) := by
              intro hh
              exact hcond ⟨hβr, by rw [hβr] at hh; exact hh⟩
            have hcnt : (xsOfDE b d 0 M (A / k)).2.2 = (xsOfDE b d 0 M (B / k)).2.2 := by
              have eeff2 := heff
              have hδ' : ¬ ((B % k) < sOf b k) := by rw [← hβ]; exact hδ
              rw [effCnt0_xsOfDE, effCnt0_xsOfDE, if_neg hδ, if_neg hδ'] at eeff2
              simp only [Nat.mul_zero, Nat.add_zero] at eeff2
              rw [Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d 0 M _ hM0),
                Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d 0 M _ hM0)] at eeff2
              exact eeff2
            rw [accBit_xsOfDE, accBit_xsOfDE]
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            simp [hβr, hβ'r, hcnt]
          · have hβ'r : (B % k) ≠ r := by rw [← hβ]; exact hβr
            rw [accBit_xsOfDE, accBit_xsOfDE]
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
        have hneA : ¬ ((0:ℕ) ≠ 0 ∧ (B % k / k / b ^ (0 - 1)) % b = 0 ∧
            (xsOfDE b d 0 M (A / k)).2.1 = 1) :=
          fun h => h.1 rfl
        have hneB : ¬ ((0:ℕ) ≠ 0 ∧ (B % k / k / b ^ (0 - 1)) % b = 0 ∧
            (xsOfDE b d 0 M (B / k)).2.1 = 1) :=
          fun h => h.1 rfl
        rw [if_neg hneA] at hacc
        rw [if_neg hneB]
        rw [hdiv0] at hacc ⊢
        simp only [occDE_zero, Nat.add_zero] at hacc ⊢
        by_cases hmid : (A % k) < sOf b k
        · by_cases hβr : (A % k) = r
          · have eacc := haccbit
            have hβ'r : (B % k) = r := hβ.symm.trans hβr
            rw [accBit_xsOfDE, accBit_xsOfDE, hβr, hβ'r] at eacc
            simp only [true_and] at eacc
            by_cases hc1 : (xsOfDE b d 0 M (A / k)).2.2 = R
            · have hc2 : (xsOfDE b d 0 M (B / k)).2.2 = R := by
                by_contra hc2
                rw [if_pos hc1, if_neg hc2] at eacc
                norm_num at eacc
              rw [Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d 0 M _ hM0), hc2]
            · exfalso
              apply hc1
              have hccA : (xsOfDE b d 0 M (A / k)).2.2 % M = R := hacc
              rw [Nat.mod_eq_of_lt (xsOfDE_cnt_lt b d 0 M _ hM0)] at hccA
              exact hccA
          · exfalso
            rw [hl0, hval0] at h1
            simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.mod_mod] at h1
            exact hβr (hβ.trans h1)
        · have eeff := heff
          have hmid' : ¬ ((B % k) < sOf b k) := by rw [← hβ]; exact hmid
          rw [effCnt0_xsOfDE, effCnt0_xsOfDE, if_neg hmid, if_neg hmid'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff ⊢
          rw [eeff] at hacc
          exact hacc
      · have hspos : 0 < w.length := Nat.pos_of_ne_zero hl0
        have hval : val b w < b ^ w.length := val_lt_base_pow_length (by omega) w
        have hdigit := digit_eq_zero_iff b d k (B % k) w.length (val b w) hb hd1 hd hk
          (hβ ▸ hβlt) hspos hval (by rw [← hβ]; exact hfull)
        have hdigiff : (((B % k) * b ^ w.length + val b w) / k /
            b ^ (w.length - 1)) % b = 0 ↔
            (B % k) < sOf b k := hdigit
        by_cases hmid : (A % k) < sOf b k
        · have hmid' : (B % k) < sOf b k := hβ ▸ hmid
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = 0 := hdigiff.2 hmid'
          have hbnd : ∀ q : ℕ,
              (if w.length ≠ 0 ∧ (((B % k) * b ^ w.length + val b w) / k / b ^ (w.length - 1)) % b = 0 ∧
                  (xsOfDE b d 0 M q).2.1 = 1 then 1 else 0) =
                (xsOfDE b d 0 M q).2.1 := by
            intro q
            have hlt2 : (xsOfDE b d 0 M q).2.1 < 2 := xsOfDE_last_lt b d 0 M q
            by_cases hk1 : (xsOfDE b d 0 M q).2.1 = 1
            · rw [if_pos ⟨hl0, hdig, hk1⟩, hk1]
            · have h0 : (xsOfDE b d 0 M q).2.1 = 0 := by omega
              rw [if_neg (by rintro ⟨-, -, h2⟩; omega), h0]
          rw [hbnd (A / k)] at hacc
          rw [hbnd (B / k)]
          have eeff := heff
          rw [effCnt0_xsOfDE, effCnt0_xsOfDE, if_pos hmid, if_pos hmid'] at eeff
          simp only [Nat.mul_one] at eeff
          have hswap1 : ((xsOfDE b d 0 M (A / k)).2.2 +
              occDE b d 0 (((B % k) * b ^ w.length + val b w) / k) + (xsOfDE b d 0 M (A / k)).2.1) =
              ((xsOfDE b d 0 M (A / k)).2.2 + (xsOfDE b d 0 M (A / k)).2.1) +
                occDE b d 0 (((B % k) * b ^ w.length + val b w) / k) := by ring
          have hswap2 : ((xsOfDE b d 0 M (B / k)).2.2 +
              occDE b d 0 (((B % k) * b ^ w.length + val b w) / k) + (xsOfDE b d 0 M (B / k)).2.1) =
              ((xsOfDE b d 0 M (B / k)).2.2 + (xsOfDE b d 0 M (B / k)).2.1) +
                occDE b d 0 (((B % k) * b ^ w.length + val b w) / k) := by ring
          rw [hswap1] at hacc
          rw [hswap2]
          have hmodeq : ((xsOfDE b d 0 M (A / k)).2.2 + (xsOfDE b d 0 M (A / k)).2.1) ≡
              ((xsOfDE b d 0 M (B / k)).2.2 + (xsOfDE b d 0 M (B / k)).2.1) [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occDE b d 0 (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
        · have hmid' : ¬ ((B % k) < sOf b k) := by rw [← hβ]; exact hmid
          have hdig : (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b ≠ 0 := fun hc => hmid' (hdigiff.1 hc)
          have hneA : ¬ (w.length ≠ 0 ∧ (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = 0 ∧ (xsOfDE b d 0 M (A / k)).2.1 = 1) :=
            fun hc => hdig hc.2.1
          have hneB : ¬ (w.length ≠ 0 ∧ (((B % k) * b ^ w.length + val b w) / k /
              b ^ (w.length - 1)) % b = 0 ∧ (xsOfDE b d 0 M (B / k)).2.1 = 1) :=
            fun hc => hdig hc.2.1
          rw [if_neg hneA] at hacc
          rw [if_neg hneB]
          simp only [Nat.add_zero] at hacc ⊢
          have eeff := heff
          rw [effCnt0_xsOfDE, effCnt0_xsOfDE, if_neg hmid, if_neg hmid'] at eeff
          simp only [Nat.mul_zero, Nat.add_zero] at eeff
          have hmodeq : (xsOfDE b d 0 M (A / k)).2.2 ≡ (xsOfDE b d 0 M (B / k)).2.2 [MOD M] := eeff
          have hsum := hmodeq.add_right
            (occDE b d 0 (((B % k) * b ^ w.length + val b w) / k))
          exact hsum ▸ hacc
  ext w
  constructor
  · intro hw
    exact key N N' h w hw
  · intro hw
    exact key N' N h.symm w hw

/-- Layer reachability (`e ≥ 1` case; the DE analogue of `DD.copKey_reachable`): every legal key is reached by some `N`. -/
theorem copKey_reachable (b d e M R k r β : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b)
    (hde : d ≠ e) (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hβ : β < k)
    (xs : ℕ × ℕ × ℕ)
    (hxs : xs = (0, 0, 0) ∨ (xs.1 = 1 ∧ xs.2.1 < 2 ∧ xs.2.2 < M)) :
    ∃ N, copKey b e M R k r (N % k) (xsOfDE b d e M (N / k)) = copKey b e M R k r β xs := by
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
    rw [Nat.mod_eq_of_lt hβ, Nat.div_eq_of_lt hβ, xsOfDE_zero]
  · have ha' : a = 1 := ha
    subst ha'
    obtain ⟨q, hqpos, hq⟩ := exists_q_stateDE b d e M hb hd1 hd he hde (by omega) b0 c0 hb2 hc
    refine ⟨β + k * q, ?_⟩
    have hmod : (β + k * q) % k = β := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
    have hdiv : (β + k * q) / k = q := by
      rw [Nat.add_mul_div_left β q hkpos, Nat.div_eq_of_lt hβ, zero_add]
    rw [hmod, hdiv, hq]

/-- Layer reachability (`e = 0` case): every legal key is reached by some `N`. -/
theorem copKey0_reachable (b d M R k r β : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hde : d ≠ 0) (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hβ : β < k)
    (xs : ℕ × ℕ × ℕ)
    (hxs : xs = (0, 0, 0) ∨ (xs.1 = 1 ∧ xs.2.1 < 2 ∧ xs.2.2 < M)) :
    ∃ N, copKey0 b M R k r (N % k) (xsOfDE b d 0 M (N / k)) = copKey0 b M R k r β xs := by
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
    rw [Nat.mod_eq_of_lt hβ, Nat.div_eq_of_lt hβ, xsOfDE_zero]
  · have ha' : a = 1 := ha
    subst ha'
    obtain ⟨q, hqpos, hq⟩ := exists_q_stateDE b d 0 M hb hd1 hd (by omega) hde (by omega) b0 c0 hb2 hc
    refine ⟨β + k * q, ?_⟩
    have hmod : (β + k * q) % k = β := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
    have hdiv : (β + k * q) / k = q := by
      rw [Nat.add_mul_div_left β q hkpos, Nat.div_eq_of_lt hβ, zero_add]
    rw [hmod, hdiv, hq]

lemma mem_cons_bDE (b d e M R m r N c : ℕ) (hb : 3 ≤ b) (hm : 0 < m) (hc : c < b)
    (w : List (Fin b)) :
    (⟨c, hc⟩ : Fin b) :: w ∈ qDE b d e M R m r N ↔ w ∈ qDE b d e M R m r (N * b + c) := by
  have hlen : ((⟨c, hc⟩ : Fin b) :: w).length = w.length + 1 := by simp
  have hval : val b ((⟨c, hc⟩ : Fin b) :: w) = c * b ^ w.length + val b w := by
    have h := val_append b [(⟨c, hc⟩ : Fin b)] w
    have hval1 : val b [(⟨c, hc⟩ : Fin b)] = c := by simp [val]
    rw [hval1] at h
    simpa [List.cons_append] using h
  rw [mem_qDE_iff, mem_qDE_iff, hlen, hval]
  have heq : N * b ^ (w.length + 1) + (c * b ^ w.length + val b w) =
      (N * b + c) * b ^ w.length + val b w := by
    rw [pow_succ]; ring
  rw [heq]

lemma eq_of_mod_eq_kDE (b k u j j' r : ℕ) (hkpos : 0 < k) (hk : Nat.Coprime k b)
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


lemma exists_yv_addDE (c R M : ℕ) (hM : 0 < M) (hR : R < M) :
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


lemma necc_same_layer_neDE (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) (hde : d ≠ e) (hM : 2 ≤ M) (hR : R < M) (he1 : 1 ≤ e)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (hβh : ¬isFull b e k (N % k))
    (h : qDE b d e M R k r N = qDE b d e M R k r N') :
    N % k = N' % k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDE
    ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1 *
      (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreDE b d e k r (N % k) yv hb hd1 hd he hde hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hPN : v ∈ qDE b d e M R k r N := by
    rw [accept_of_coord b d e M R k r N (by omega) hd1 hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hdig := digit_eq_e_iff b d e k (N % k) s u hb hd1 hd he hk (Nat.mod_lt _ hkpos) (by omega) hu hβh
    have hbnd : (if s ≠ 0 ∧ ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = e ∧
        (xsOfDE b d e M (N / k)).2.1 = 1 then 1 else 0) =
        (xsOfDE b d e M (N / k)).2.1 * (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0) := by
      by_cases hmid : u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k
      · have hdigc : ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = e := hdig.2 hmid
        rw [if_pos hmid]
        by_cases hk1 : (xsOfDE b d e M (N / k)).2.1 = 1
        · rw [if_pos ⟨by omega, hdigc, hk1⟩, hk1]
        · have hk0 : (xsOfDE b d e M (N / k)).2.1 = 0 := by
            have hlt : (xsOfDE b d e M (N / k)).2.1 < 2 := xsOfDE_last_lt b d e M _
            omega
          rw [if_neg (by simp [hk0]), hk0]
      · have hdigc : ¬ ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = e :=
          fun hc => hmid (hdig.1 hc)
        rw [if_neg hmid]
        simp [hdigc]
    rw [hbnd]
    have heq : occDE b d e (((N % k) * b ^ s + u) / k) =
        M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDE b d e (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOfDE b d e M (N / k)).2.2 +
        (M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOfDE b d e M (N / k)).2.1 * (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0) =
        (((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1 *
          (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) + yv) +
        M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  have hPN' : v ∈ qDE b d e M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b d e M R k r N' (by omega) hd1 hkpos v, hvlen, hvval] at hPN'
  obtain ⟨hmodP, -⟩ := hPN'
  exact eq_of_mod_eq_kDE b k u (N % k) (N' % k) r hkpos hk
    (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) s hmod hmodP


lemma necc_eff_eqDE (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) (hde : d ≠ e) (hM : 2 ≤ M) (hR : R < M) (he1 : 1 ≤ e)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ) (hβh : ¬isFull b e k (N % k))
    (h : qDE b d e M R k r N = qDE b d e M R k r N') :
    effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) =
      effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hlayer : N % k = N' % k := necc_same_layer_neDE b d e M R k r hb hd1 hd he hde hM hR he1 hk hr N N' hβh h
  have hβh' : ¬isFull b e k (N' % k) := by rw [← hlayer]; exact hβh
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDE
    (effCnt b e M k (N % k) (xsOfDE b d e M (N / k))) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreDE b d e k r (N % k) yv hb hd1 hd he hde hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hbnd : ∀ (X : ℕ) (hX : ¬isFull b e k (X % k)),
      (if s ≠ 0 ∧ ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = e ∧
          (xsOfDE b d e M (X / k)).2.1 = 1 then 1 else 0) =
        (xsOfDE b d e M (X / k)).2.1 * (if u1Of b e k < (X % k) ∧ (X % k) < u2Of b e k then 1 else 0) := by
    intro X hX
    have hdig := digit_eq_e_iff b d e k (X % k) s u hb hd1 hd he hk (Nat.mod_lt _ hkpos) (by omega) hu hX
    by_cases hmid : u1Of b e k < (X % k) ∧ (X % k) < u2Of b e k
    · have hdigc : ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = e := hdig.2 hmid
      rw [if_pos hmid]
      by_cases hk1 : (xsOfDE b d e M (X / k)).2.1 = 1
      · rw [if_pos ⟨by omega, hdigc, hk1⟩, hk1]
      · have hk0 : (xsOfDE b d e M (X / k)).2.1 = 0 := by
          have hlt : (xsOfDE b d e M (X / k)).2.1 < 2 := xsOfDE_last_lt b d e M _
          omega
        rw [if_neg (by simp [hk0]), hk0]
    · have hdigc : ¬ ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = e :=
        fun hc => hmid (hdig.1 hc)
      rw [if_neg hmid]
      simp [hdigc]
  have hPN : v ∈ qDE b d e M R k r N := by
    rw [accept_of_coord b d e M R k r N (by omega) hd1 hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    rw [hbnd N hβh]
    have heffN : effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) =
        ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1 *
          (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) % M := effCnt_xsOfDE b d e M k _ _
    have heq : occDE b d e (((N % k) * b ^ s + u) / k) =
        M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDE b d e (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOfDE b d e M (N / k)).2.2 +
        (M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOfDE b d e M (N / k)).2.1 * (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0) =
        (((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1 *
          (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) + yv) +
        M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    have hmod_eq : (((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1 *
        (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) + yv) % M =
        (((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1 *
        (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) % M + yv) % M := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM]
    rw [hmod_eq, ← heffN]
    exact hyvEq
  have hPN' : v ∈ qDE b d e M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b d e M R k r N' (by omega) hd1 hkpos v, hvlen, hvval] at hPN'
  obtain ⟨-, h2'⟩ := hPN'
  rw [hbnd N' hβh'] at h2'
  rw [← hlayer] at h2'
  have heffN' : effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k)) =
      ((xsOfDE b d e M (N' / k)).2.2 + (xsOfDE b d e M (N' / k)).2.1 *
        (if u1Of b e k < (N' % k) ∧ (N' % k) < u2Of b e k then 1 else 0)) % M := effCnt_xsOfDE b d e M k _ _
  have heq : occDE b d e (((N % k) * b ^ s + u) / k) =
      M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) + yv := by
    have hdm := Nat.div_add_mod (occDE b d e (((N % k) * b ^ s + u) / k)) M
    rw [hocc] at hdm; omega
  rw [heq] at h2'
  have hδeq : (if u1Of b e k < (N' % k) ∧ (N' % k) < u2Of b e k then 1 else 0) =
      (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0) := by rw [hlayer]
  rw [hδeq] at heffN'
  have hswap : (xsOfDE b d e M (N' / k)).2.2 +
      (M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) + yv) +
      (xsOfDE b d e M (N' / k)).2.1 * (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0) =
      (((xsOfDE b d e M (N' / k)).2.2 + (xsOfDE b d e M (N' / k)).2.1 *
        (if u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k then 1 else 0)) + yv) +
      M * (occDE b d e (((N % k) * b ^ s + u) / k) / M) := by ring
  rw [hswap, Nat.add_mul_mod_self_left] at h2'
  rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM, ← heffN'] at h2'
  have hA : (effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) + yv) % M = R := hyvEq
  have hB : (effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k)) + yv) % M = R := h2'
  have hmodeq : (effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) + yv) ≡
      (effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k)) + yv) [MOD M] := by
    unfold Nat.ModEq
    rw [hA, hB]
  have hcancel := Nat.ModEq.add_right_cancel' yv hmodeq
  have h1 : (effCnt b e M k (N % k) (xsOfDE b d e M (N / k))) % M =
      (effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k))) % M := hcancel
  have hlt1 : effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) < M := Nat.mod_lt _ hM0
  have hlt2 : effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k)) < M := Nat.mod_lt _ hM0
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1


lemma eq_of_hitting_fullDE (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) (hde : d ≠ e) (hM : 2 ≤ M) (hR : R < M) (he1 : 1 ≤ e)
    (hk : Nat.Coprime k b) (hr : r < k) (A B : ℕ)
    (hAfull : isFull b e k (A % k)) (hAB : qDE b d e M R k r A = qDE b d e M R k r B) :
    A % k = B % k ∧ (xsOfDE b d e M (A / k)).2.2 = (xsOfDE b d e M (B / k)).2.2 := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hAβ : A % k < k := Nat.mod_lt _ hkpos
  have hBβ : B % k < k := Nat.mod_lt _ hkpos
  -- The boundary term is always 0: the full-layer hitting first digit is `≠ d`
  have hstep : ∀ (X : ℕ) (yv : ℕ) (hyvM : yv < M) (hyvEq : ((xsOfDE b d e M (X / k)).2.2 + yv) % M = R) (s u : ℕ)
      (hu : u < b ^ s) (hmod : ((X % k) * b ^ s + u) % k = r)
      (hocc : occDE b d e (((X % k) * b ^ s + u) / k) % M = yv)
      (hdig : (((X % k) * b ^ s + u) / k / b ^ (s - 1)) % b ≠ e),
      (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDE b d e M R k r X := by
    intro X yv hyvM hyvEq s u hu hmod hocc hdig
    have hvval : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s u) = u :=
      val_wordOfLen (by omega) s u
    have hvlen : (wordOfLen (by omega : (2:ℕ) ≤ b) s u).length = s :=
      wordOfLen_length (by omega) hu
    rw [accept_of_coord b d e M R k r X (by omega) hd1 hkpos _]
    rw [hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hne : ¬ (s ≠ 0 ∧ (((X % k) * b ^ s + u) / k / b ^ (s - 1)) % b = e ∧
        (xsOfDE b d e M (X / k)).2.1 = 1) := fun hc => hdig hc.2.1
    rw [if_neg hne]
    have heq : occDE b d e (((X % k) * b ^ s + u) / k) =
        M * (occDE b d e (((X % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDE b d e (((X % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOfDE b d e M (X / k)).2.2 +
        (M * (occDE b d e (((X % k) * b ^ s + u) / k) / M) + yv) + 0 =
        (((xsOfDE b d e M (X / k)).2.2 + yv) +
          M * (occDE b d e (((X % k) * b ^ s + u) / k) / M)) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  -- Take hitting remainders for `A` and `B` from `hstep`, then cancel via `eq_of_mod_eq_kDE` and `ModEq` to get the same layer and count.
  -- Take a hitting point with `cnt_A + y ≡ R (mod M)`: `A` accepts, so `B` needs the same remainder; swapping `A` and `B` gives the same count.
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDE (xsOfDE b d e M (A / k)).2.2 R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge, hdig⟩ := hitting_fullDE b d e k r (A % k) yv hb hd1 hd he hde hk
    hAβ hr M hM hyvM hAfull he1
  have hmem : (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDE b d e M R k r A := by
    have h := hstep A yv hyvM hyvEq s u hu hmod hocc hdig
    exact h
  have hmemB : (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDE b d e M R k r B := by
    rw [← hAB]; exact hmem
  rw [accept_of_coord b d e M R k r B (by omega) hd1 hkpos _] at hmemB
  have hvval : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s u) = u :=
    val_wordOfLen (by omega) s u
  have hvlen : (wordOfLen (by omega : (2:ℕ) ≤ b) s u).length = s :=
    wordOfLen_length (by omega) hu
  rw [hvlen, hvval] at hmemB
  obtain ⟨hmodB, -⟩ := hmemB
  have hlayer : A % k = B % k :=
    eq_of_mod_eq_kDE b k u (A % k) (B % k) r hkpos hk hAβ hBβ s hmod hmodB
  refine ⟨hlayer, ?_⟩
  have hfullB : isFull b e k (B % k) := hlayer ▸ hAfull
  obtain ⟨yv2, hyv2M, hyv2Eq⟩ := exists_yv_addDE (xsOfDE b d e M (B / k)).2.2 R M hM0 hR
  obtain ⟨s2, u2, hu2, hmod2, hocc2, -, hdig2⟩ := hitting_fullDE b d e k r (B % k) yv2 hb hd1 hd he hde hk
    hBβ hr M hM hyv2M hfullB he1
  have hmem2 : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) ∈ qDE b d e M R k r B := by
    have h := hstep B yv2 hyv2M hyv2Eq s2 u2 hu2 hmod2 hocc2 hdig2
    exact h
  have hmem2A : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) ∈ qDE b d e M R k r A := by
    rw [hAB]; exact hmem2
  rw [accept_of_coord b d e M R k r A (by omega) hd1 hkpos _] at hmem2A
  have hvval2 : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) = u2 :=
    val_wordOfLen (by omega) s2 u2
  have hvlen2 : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2).length = s2 :=
    wordOfLen_length (by omega) hu2
  rw [hvlen2, hvval2] at hmem2A
  obtain ⟨hmod2A, haccA⟩ := hmem2A
  have hneA : ¬ (s2 ≠ 0 ∧ (((A % k) * b ^ s2 + u2) / k / b ^ (s2 - 1)) % b = e ∧
      (xsOfDE b d e M (A / k)).2.1 = 1) := by
    intro hc
    have h3 : (B % k) = A % k := hlayer.symm
    rw [h3] at hdig2
    exact hdig2 hc.2.1
  rw [if_neg hneA] at haccA
  have heq2 : occDE b d e (((A % k) * b ^ s2 + u2) / k) =
      M * (occDE b d e (((A % k) * b ^ s2 + u2) / k) / M) + yv2 := by
    have hdm := Nat.div_add_mod (occDE b d e (((A % k) * b ^ s2 + u2) / k)) M
    have hocc2A : occDE b d e (((A % k) * b ^ s2 + u2) / k) % M = yv2 := by
      have h3 : (A % k) = (B % k) := hlayer
      rw [h3]
      exact hocc2
    rw [hocc2A] at hdm; omega
  rw [heq2] at haccA
  have h3 : (xsOfDE b d e M (A / k)).2.2 +
      (M * (occDE b d e (((A % k) * b ^ s2 + u2) / k) / M) + yv2) + 0 =
      ((xsOfDE b d e M (A / k)).2.2 + yv2) +
        M * (occDE b d e (((A % k) * b ^ s2 + u2) / k) / M) := by ring
  rw [h3, Nat.add_mul_mod_self_left] at haccA
  have hmodeq : ((xsOfDE b d e M (A / k)).2.2 + yv2) ≡ ((xsOfDE b d e M (B / k)).2.2 + yv2) [MOD M] := by
    unfold Nat.ModEq
    rw [hyv2Eq, haccA]
  have hcancel := Nat.ModEq.add_right_cancel' yv2 hmodeq
  have hlt1 : (xsOfDE b d e M (A / k)).2.2 < M := xsOfDE_cnt_lt b d e M _ hM0
  have hlt2 : (xsOfDE b d e M (B / k)).2.2 < M := xsOfDE_cnt_lt b d e M _ hM0
  have h1 : (xsOfDE b d e M (A / k)).2.2 % M = (xsOfDE b d e M (B / k)).2.2 % M := hcancel
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1


theorem copKey_necc (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (he1 : 1 ≤ e) (N N' : ℕ)
    (h : qDE b d e M R k r N = qDE b d e M R k r N') :
    copKey b e M R k r (N % k) (xsOfDE b d e M (N / k)) =
      copKey b e M R k r (N' % k) (xsOfDE b d e M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  by_cases hfullN : isFull b e k (N % k)
  · obtain ⟨hlayer, hcnt⟩ := eq_of_hitting_fullDE b d e M R k r hb hd1 hd he hde hM hR he1 hk hr N N' hfullN h
    have hfullN' : isFull b e k (N' % k) := hlayer ▸ hfullN
    have hM0 : 0 < M := by omega
    -- The successor digit `e0` gives carry `d` and next layer 0; `cnt'=(cnt+last)%M`; equal quotients at the new layer give equal `eff` or `cnt`.
    have hlast : (xsOfDE b d e M (N / k)).2.1 = (xsOfDE b d e M (N' / k)).2.1 := by
      obtain ⟨e0, he0b, hcarryN⟩ : ∃ e0, e0 < b ∧ (b * (N % k) + e0) / k = e := by
        rcases hfullN with h1 | ⟨h2k, h2⟩
        · have hβ1 : (N % k) = u1Of b e k := h1
          obtain ⟨e0, he0b, hcarry, -⟩ := exists_carry_e_u1 b e k hb he1 he hk
          exact ⟨e0, he0b, by rw [hβ1]; exact hcarry⟩
        · have hβ2 : (N % k) = u2Of b e k := h2
          by_cases hteq : u1Of b e k = u2Of b e k
          · have hβ1 : (N % k) = u1Of b e k := by rw [hβ2, ← hteq]
            obtain ⟨e0, he0b, hcarry, -⟩ := exists_carry_e_u1 b e k hb he1 he hk
            exact ⟨e0, he0b, by rw [hβ1]; exact hcarry⟩
          · have hht : u1Of b e k < u2Of b e k := by
              have ht1 : u1Of b e k ≤ u2Of b e k := u1_le_u2 b e k
              omega
            exact ⟨0, by omega, by rw [hβ2]; exact carry_e_u2_zero b e k hb he hk hht h2k⟩
      have hcarryN' : (b * (N' % k) + e0) / k = e := by rw [← hlayer]; exact hcarryN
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
      have hABsucc : qDE b d e M R k r (N * b + e0) = qDE b d e M R k r (N' * b + e0) := by
        ext w
        rw [← mem_cons_bDE b d e M R k r N e0 hb hkpos he0b w,
          ← mem_cons_bDE b d e M R k r N' e0 hb hkpos he0b w, h]
      have hcntN : (xsOfDE b d e M ((N * b + e0) / k)).2.2 =
          ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1) % M :=
        succ_cnt_eq_of_carryDE b d e M k N e0 hb hd1 hd he hM0 hkpos he0b hcarryN
      have hcntN' : (xsOfDE b d e M ((N' * b + e0) / k)).2.2 =
          ((xsOfDE b d e M (N' / k)).2.2 + (xsOfDE b d e M (N' / k)).2.1) % M :=
        succ_cnt_eq_of_carryDE b d e M k N' e0 hb hd1 hd he hM0 hkpos he0b hcarryN'
      have hlastN1 : (xsOfDE b d e M ((N * b + e0) / k)).2.1 = (if e = d then 1 else 0) := by
        have hstate : xsOfDE b d e M ((N * b + e0) / k) =
            feedDigitDE b d e M (xsOfDE b d e M (N / k)) e := by
          have h := coordDE_step b d e M k N e0 (by omega) hd1 hkpos he0b
          have h2 := congrArg Prod.snd h
          simp only [coordDE] at h2
          rw [hcarryN] at h2
          exact h2
        rw [hstate]
        by_cases hst : (xsOfDE b d e M (N / k)).1 = 0
        · have hx : xsOfDE b d e M (N / k) = (0, 0, 0) := by
            by_cases hq0 : N / k = 0
            · rw [hq0]; exact xsOfDE_zero b d e M
            · simp [xsOfDE, hq0] at hst
          rw [hx]
          simp only [feedDigitDE, ↓reduceIte]
          by_cases he0 : e = 0
          · rw [if_pos he0]
            have h0d : ¬ ((0:ℕ) = d) := by omega
            simp [he0, h0d]
          · rw [if_neg he0]
        · simp [feedDigitDE, hst]
      have hlastN1' : (xsOfDE b d e M ((N' * b + e0) / k)).2.1 = (if e = d then 1 else 0) := by
        have hstate : xsOfDE b d e M ((N' * b + e0) / k) =
            feedDigitDE b d e M (xsOfDE b d e M (N' / k)) e := by
          have h := coordDE_step b d e M k N' e0 (by omega) hd1 hkpos he0b
          have h2 := congrArg Prod.snd h
          simp only [coordDE] at h2
          rw [hcarryN'] at h2
          exact h2
        rw [hstate]
        by_cases hst : (xsOfDE b d e M (N' / k)).1 = 0
        · have hx : xsOfDE b d e M (N' / k) = (0, 0, 0) := by
            by_cases hq0 : N' / k = 0
            · rw [hq0]; exact xsOfDE_zero b d e M
            · simp [xsOfDE, hq0] at hst
          rw [hx]
          simp only [feedDigitDE, ↓reduceIte]
          by_cases he0 : e = 0
          · rw [if_pos he0]
            have h0d : ¬ ((0:ℕ) = d) := by omega
            simp [he0, h0d]
          · rw [if_neg he0]
        · simp [feedDigitDE, hst]
      by_cases hnewfull : isFull b e k ((N * b + e0) % k)
      · obtain ⟨-, hcnt2⟩ := eq_of_hitting_fullDE b d e M R k r hb hd1 hd he hde hM hR he1 hk hr
          (N * b + e0) (N' * b + e0) hnewfull hABsucc
        rw [hcntN, hcntN'] at hcnt2
        have hkmodeq : ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1) ≡
            ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [← hcnt] at hcnt2
          exact hcnt2
        have hcancel := Nat.ModEq.add_left_cancel' ((xsOfDE b d e M (N / k)).2.2) hkmodeq
        have h1 : (xsOfDE b d e M (N / k)).2.1 % M = (xsOfDE b d e M (N' / k)).2.1 % M := hcancel
        have hlt1' : (xsOfDE b d e M (N / k)).2.1 < M := by
          have h1lt : (xsOfDE b d e M (N / k)).2.1 < 2 := xsOfDE_last_lt b d e M _
          omega
        have hlt2' : (xsOfDE b d e M (N' / k)).2.1 < M := by
          have h2lt : (xsOfDE b d e M (N' / k)).2.1 < 2 := xsOfDE_last_lt b d e M _
          omega
        rw [Nat.mod_eq_of_lt hlt1', Nat.mod_eq_of_lt hlt2'] at h1
        exact h1
      · have heff0 := necc_eff_eqDE b d e M R k r hb hd1 hd he hde hM hR he1 hk hr
          (N * b + e0) (N' * b + e0) hnewfull hABsucc
        rw [hlayerNew] at heff0
        rw [effCnt_xsOfDE, effCnt_xsOfDE, hcntN, hcntN', hlastN1, hlastN1'] at heff0
        have hkmodeq : ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N / k)).2.1) ≡
            ((xsOfDE b d e M (N / k)).2.2 + (xsOfDE b d e M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [hcnt] at heff0 ⊢
          have hmodeq2 : (((xsOfDE b d e M (N' / k)).2.2 + (xsOfDE b d e M (N / k)).2.1) % M +
              (if e = d then 1 else 0) * (if u1Of b e k < (N' * b + e0) % k ∧ (N' * b + e0) % k < u2Of b e k then 1 else 0)) ≡
              (((xsOfDE b d e M (N' / k)).2.2 + (xsOfDE b d e M (N' / k)).2.1) % M +
              (if e = d then 1 else 0) * (if u1Of b e k < (N' * b + e0) % k ∧ (N' * b + e0) % k < u2Of b e k then 1 else 0)) [MOD M] := heff0
          have h2 := Nat.ModEq.add_right_cancel' _ hmodeq2
          unfold Nat.ModEq at h2
          rw [Nat.mod_mod, Nat.mod_mod] at h2
          exact h2
        have hcancel := Nat.ModEq.add_left_cancel' ((xsOfDE b d e M (N / k)).2.2) hkmodeq
        have h1 : (xsOfDE b d e M (N / k)).2.1 % M = (xsOfDE b d e M (N' / k)).2.1 % M := hcancel
        have hlt1' : (xsOfDE b d e M (N / k)).2.1 < M := by
          have h1lt : (xsOfDE b d e M (N / k)).2.1 < 2 := xsOfDE_last_lt b d e M _
          omega
        have hlt2' : (xsOfDE b d e M (N' / k)).2.1 < M := by
          have h2lt : (xsOfDE b d e M (N' / k)).2.1 < 2 := xsOfDE_last_lt b d e M _
          omega
        rw [Nat.mod_eq_of_lt hlt1', Nat.mod_eq_of_lt hlt2'] at h1
        exact h1
    -- A full-layer key sees only `(cnt,last)`; after one digit in the same layer the keys agree.
    unfold copKey
    rcases hfullN with h1 | h2
    · have h1' : (N' % k) = u1Of b e k := by rw [← hlayer]; exact h1
      simp only [h1, h1', ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
      rw [hcnt, hlast]
    · have h1b : (N % k) = u2Of b e k := h2.2
      have h1'b : (N' % k) = u2Of b e k := by rw [← hlayer]; exact h1b
      by_cases hteq : u1Of b e k = u2Of b e k
      · have h1t1 : (N % k) = u1Of b e k := by rw [h1b, ← hteq]
        have h1't1 : (N' % k) = u1Of b e k := by rw [h1'b, ← hteq]
        simp only [h1t1, h1't1, ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
        rw [hcnt, hlast]
      · have hnot1 : ¬ ((N % k) = u1Of b e k) := by
          intro hh
          rw [h1b] at hh
          exact hteq hh.symm
        have hnot1' : ¬ ((N' % k) = u1Of b e k) := by
          rw [← hlayer]; exact hnot1
        simp only [hnot1, hnot1', ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
        rw [if_pos h2, if_pos ⟨h2.1, h1'b⟩, hcnt, hlast, hlayer]
  · have hlayer : N % k = N' % k :=
      necc_same_layer_neDE b d e M R k r hb hd1 hd he hde hM hR he1 hk hr N N' hfullN h
    have hfullN' : ¬isFull b e k (N' % k) := by rw [← hlayer]; exact hfullN
    have heffEq : effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) =
        effCnt b e M k (N' % k) (xsOfDE b d e M (N' / k)) :=
      necc_eff_eqDE b d e M R k r hb hd1 hd he hde hM hR he1 hk hr N N' hfullN h
    by_cases hcond : (N % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k
    · have hcond' : (N' % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k := by
        rw [← hlayer]; exact hcond
      have hcntN : ∀ q : ℕ, (xsOfDE b d e M q).2.2 = occDE b d e q % M := by
        intro q
        by_cases hq : q = 0
        · subst hq
          simp [xsOfDE_zero, occDE_zero]
        · simp [xsOfDE, hq]
      have haccEq : accBit R r (N % k) (xsOfDE b d e M (N / k)) =
          accBit R r (N' % k) (xsOfDE b d e M (N' / k)) := by
        rw [accBit_xsOfDE, accBit_xsOfDE, hcond.1, hcond'.1]
        by_cases hc1 : (xsOfDE b d e M (N / k)).2.2 = R
        · have hc2 : (xsOfDE b d e M (N' / k)).2.2 = R := by
            have hmem : ([] : List (Fin b)) ∈ qDE b d e M R k r N := by
              rw [qDE_nil_mem]
              exact ⟨hcond.1, by rw [← hcntN (N / k)]; exact hc1⟩
            have hmem' : ([] : List (Fin b)) ∈ qDE b d e M R k r N' := by rw [← h]; exact hmem
            rw [qDE_nil_mem] at hmem'
            rw [hcntN (N' / k)]
            exact hmem'.2
          rw [if_pos ⟨rfl, hc1⟩, if_pos ⟨rfl, hc2⟩]
        · have hc2 : (xsOfDE b d e M (N' / k)).2.2 ≠ R := by
            intro hc2
            apply hc1
            have hmem' : ([] : List (Fin b)) ∈ qDE b d e M R k r N' := by
              rw [qDE_nil_mem]
              exact ⟨hcond'.1, by rw [← hcntN (N' / k)]; exact hc2⟩
            have hmem : ([] : List (Fin b)) ∈ qDE b d e M R k r N := by rw [h]; exact hmem'
            rw [qDE_nil_mem] at hmem
            rw [hcntN (N / k)]
            exact hmem.2
          rw [if_neg (fun hh => hc1 hh.2), if_neg (fun hh => hc2 hh.2)]
      have hfull1 : ¬ ((N % k) = u1Of b e k) := by
        intro hh
        exact hfullN (Or.inl hh)
      have hfull1' : ¬ ((N' % k) = u1Of b e k) := by
        intro hh
        exact hfullN' (Or.inl hh)
      have hfull2 : ¬ (u2Of b e k < k ∧ (N % k) = u2Of b e k) := by
        rintro ⟨-, hh⟩
        exact hfullN (Or.inr ⟨by omega, hh⟩)
      have hfull2' : ¬ (u2Of b e k < k ∧ (N' % k) = u2Of b e k) := by
        rintro ⟨-, hh⟩
        exact hfullN' (Or.inr ⟨by omega, hh⟩)
      simp only [copKey, hfull1, hfull1', hfull2, hfull2', ↓reduceIte]
      rw [if_pos hcond, if_pos hcond', heffEq, haccEq, hlayer]
    · have hcond' : ¬ ((N' % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k) := by
        rw [← hlayer]; exact hcond
      have hfull1 : ¬ ((N % k) = u1Of b e k) := by
        intro hh
        exact hfullN (Or.inl hh)
      have hfull1' : ¬ ((N' % k) = u1Of b e k) := by
        intro hh
        exact hfullN' (Or.inl hh)
      have hfull2 : ¬ (u2Of b e k < k ∧ (N % k) = u2Of b e k) := by
        rintro ⟨h1, hh⟩
        exact hfullN (Or.inr ⟨h1, hh⟩)
      have hfull2' : ¬ (u2Of b e k < k ∧ (N' % k) = u2Of b e k) := by
        rintro ⟨h1, hh⟩
        exact hfullN' (Or.inr ⟨h1, hh⟩)
      simp only [copKey, hfull1, hfull1', hfull2, hfull2', ↓reduceIte]
      rw [if_neg hcond, if_neg hcond', heffEq, hlayer]

lemma necc_same_layer_neDE0 (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hde : d ≠ 0) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ)
    (hβh : ¬isFull0 b k (N % k))
    (h : qDE b d 0 M R k r N = qDE b d 0 M R k r N') :
    N % k = N' % k := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDE
    ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1 *
      (if (N % k) < sOf b k then 1 else 0)) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreDE b d 0 k r (N % k) yv hb hd1 hd (by omega) hde hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hPN : v ∈ qDE b d 0 M R k r N := by
    rw [accept_of_coord b d 0 M R k r N (by omega) hd1 hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hdig := digit_eq_zero_iff b d k (N % k) s u hb hd1 hd hk (Nat.mod_lt _ hkpos) (by omega) hu hβh
    have hbnd : (if s ≠ 0 ∧ ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = 0 ∧
        (xsOfDE b d 0 M (N / k)).2.1 = 1 then 1 else 0) =
        (xsOfDE b d 0 M (N / k)).2.1 * (if (N % k) < sOf b k then 1 else 0) := by
      by_cases hmid : (N % k) < sOf b k
      · have hdigc : ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = 0 := hdig.2 hmid
        rw [if_pos hmid]
        by_cases hk1 : (xsOfDE b d 0 M (N / k)).2.1 = 1
        · rw [if_pos ⟨by omega, hdigc, hk1⟩, hk1]
        · have hk0 : (xsOfDE b d 0 M (N / k)).2.1 = 0 := by
            have hlt : (xsOfDE b d 0 M (N / k)).2.1 < 2 := xsOfDE_last_lt b d 0 M _
            omega
          rw [if_neg (by simp [hk0]), hk0]
      · have hdigc : ¬ ((N % k) * b ^ s + u) / k / b ^ (s - 1) % b = 0 :=
          fun hc => hmid (hdig.1 hc)
        rw [if_neg hmid]
        simp [hdigc]
    rw [hbnd]
    have heq : occDE b d 0 (((N % k) * b ^ s + u) / k) =
        M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDE b d 0 (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOfDE b d 0 M (N / k)).2.2 +
        (M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOfDE b d 0 M (N / k)).2.1 * (if (N % k) < sOf b k then 1 else 0) =
        (((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1 *
          (if (N % k) < sOf b k then 1 else 0)) + yv) +
        M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  have hPN' : v ∈ qDE b d 0 M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b d 0 M R k r N' (by omega) hd1 hkpos v, hvlen, hvval] at hPN'
  obtain ⟨hmodP, -⟩ := hPN'
  exact eq_of_mod_eq_kDE b k u (N % k) (N' % k) r hkpos hk
    (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) s hmod hmodP

lemma necc_eff_eqDE0 (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hde : d ≠ 0) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (N N' : ℕ) (hβh : ¬isFull0 b k (N % k))
    (h : qDE b d 0 M R k r N = qDE b d 0 M R k r N') :
    effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) =
      effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hlayer : N % k = N' % k := necc_same_layer_neDE0 b d M R k r hb hd1 hd hde hM hR hk hr N N' hβh h
  have hβh' : ¬isFull0 b k (N' % k) := by rw [← hlayer]; exact hβh
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDE
    (effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k))) R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge⟩ := hitting_coreDE b d 0 k r (N % k) yv hb hd1 hd (by omega) hde hkpos
    (Nat.mod_lt _ hkpos) hr M hM hyvM
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen (by omega) s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length (by omega) hu
  have hbnd : ∀ (X : ℕ) (hX : ¬isFull0 b k (X % k)),
      (if s ≠ 0 ∧ ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = 0 ∧
          (xsOfDE b d 0 M (X / k)).2.1 = 1 then 1 else 0) =
        (xsOfDE b d 0 M (X / k)).2.1 * (if (X % k) < sOf b k then 1 else 0) := by
    intro X hX
    have hdig := digit_eq_zero_iff b d k (X % k) s u hb hd1 hd hk (Nat.mod_lt _ hkpos) (by omega) hu hX
    by_cases hmid : (X % k) < sOf b k
    · have hdigc : ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = 0 := hdig.2 hmid
      rw [if_pos hmid]
      by_cases hk1 : (xsOfDE b d 0 M (X / k)).2.1 = 1
      · rw [if_pos ⟨by omega, hdigc, hk1⟩, hk1]
      · have hk0 : (xsOfDE b d 0 M (X / k)).2.1 = 0 := by
          have hlt : (xsOfDE b d 0 M (X / k)).2.1 < 2 := xsOfDE_last_lt b d 0 M _
          omega
        rw [if_neg (by simp [hk0]), hk0]
    · have hdigc : ¬ ((X % k) * b ^ s + u) / k / b ^ (s - 1) % b = 0 :=
        fun hc => hmid (hdig.1 hc)
      rw [if_neg hmid]
      simp [hdigc]
  have hPN : v ∈ qDE b d 0 M R k r N := by
    rw [accept_of_coord b d 0 M R k r N (by omega) hd1 hkpos v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    rw [hbnd N hβh]
    have heffN : effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) =
        ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1 *
          (if (N % k) < sOf b k then 1 else 0)) % M := effCnt0_xsOfDE b d 0 M k _ _
    have heq : occDE b d 0 (((N % k) * b ^ s + u) / k) =
        M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDE b d 0 (((N % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOfDE b d 0 M (N / k)).2.2 +
        (M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) + yv) +
        (xsOfDE b d 0 M (N / k)).2.1 * (if (N % k) < sOf b k then 1 else 0) =
        (((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1 *
          (if (N % k) < sOf b k then 1 else 0)) + yv) +
        M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    have hmod_eq : (((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1 *
        (if (N % k) < sOf b k then 1 else 0)) + yv) % M =
        (((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1 *
        (if (N % k) < sOf b k then 1 else 0)) % M + yv) % M := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM]
    rw [hmod_eq, ← heffN]
    exact hyvEq
  have hPN' : v ∈ qDE b d 0 M R k r N' := by rw [← h]; exact hPN
  rw [accept_of_coord b d 0 M R k r N' (by omega) hd1 hkpos v, hvlen, hvval] at hPN'
  obtain ⟨-, h2'⟩ := hPN'
  rw [hbnd N' hβh'] at h2'
  rw [← hlayer] at h2'
  have heffN' : effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k)) =
      ((xsOfDE b d 0 M (N' / k)).2.2 + (xsOfDE b d 0 M (N' / k)).2.1 *
        (if (N' % k) < sOf b k then 1 else 0)) % M := effCnt0_xsOfDE b d 0 M k _ _
  have heq : occDE b d 0 (((N % k) * b ^ s + u) / k) =
      M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) + yv := by
    have hdm := Nat.div_add_mod (occDE b d 0 (((N % k) * b ^ s + u) / k)) M
    rw [hocc] at hdm; omega
  rw [heq] at h2'
  have hδeq : (if (N' % k) < sOf b k then 1 else 0) =
      (if (N % k) < sOf b k then 1 else 0) := by rw [hlayer]
  rw [hδeq] at heffN'
  have hswap : (xsOfDE b d 0 M (N' / k)).2.2 +
      (M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) + yv) +
      (xsOfDE b d 0 M (N' / k)).2.1 * (if (N % k) < sOf b k then 1 else 0) =
      (((xsOfDE b d 0 M (N' / k)).2.2 + (xsOfDE b d 0 M (N' / k)).2.1 *
        (if (N % k) < sOf b k then 1 else 0)) + yv) +
      M * (occDE b d 0 (((N % k) * b ^ s + u) / k) / M) := by ring
  rw [hswap, Nat.add_mul_mod_self_left] at h2'
  rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM, ← heffN'] at h2'
  have hA : (effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) + yv) % M = R := hyvEq
  have hB : (effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k)) + yv) % M = R := h2'
  have hmodeq : (effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) + yv) ≡
      (effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k)) + yv) [MOD M] := by
    unfold Nat.ModEq
    rw [hA, hB]
  have hcancel := Nat.ModEq.add_right_cancel' yv hmodeq
  have h1 : (effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k))) % M =
      (effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k))) % M := hcancel
  have hlt1 : effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) < M := Nat.mod_lt _ hM0
  have hlt2 : effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k)) < M := Nat.mod_lt _ hM0
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1

lemma eq_of_hitting_fullDE0 (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (hde : d ≠ 0) (hM : 2 ≤ M) (hR : R < M)
    (hk : Nat.Coprime k b) (hr : r < k) (A B : ℕ)
    (hAfull : isFull0 b k (A % k)) (hAB : qDE b d 0 M R k r A = qDE b d 0 M R k r B) :
    A % k = B % k ∧ (xsOfDE b d 0 M (A / k)).2.2 = (xsOfDE b d 0 M (B / k)).2.2 := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hAβ : A % k < k := Nat.mod_lt _ hkpos
  have hBβ : B % k < k := Nat.mod_lt _ hkpos
  -- The boundary term is always 0: the full-layer hitting first digit is `≠ d`
  have hstep : ∀ (X : ℕ) (yv : ℕ) (hyvM : yv < M) (hyvEq : ((xsOfDE b d 0 M (X / k)).2.2 + yv) % M = R) (s u : ℕ)
      (hu : u < b ^ s) (hmod : ((X % k) * b ^ s + u) % k = r)
      (hocc : occDE b d 0 (((X % k) * b ^ s + u) / k) % M = yv)
      (hdig : (((X % k) * b ^ s + u) / k / b ^ (s - 1)) % b ≠ 0),
      (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDE b d 0 M R k r X := by
    intro X yv hyvM hyvEq s u hu hmod hocc hdig
    have hvval : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s u) = u :=
      val_wordOfLen (by omega) s u
    have hvlen : (wordOfLen (by omega : (2:ℕ) ≤ b) s u).length = s :=
      wordOfLen_length (by omega) hu
    rw [accept_of_coord b d 0 M R k r X (by omega) hd1 hkpos _]
    rw [hvlen, hvval]
    refine ⟨hmod, ?_⟩
    have hne : ¬ (s ≠ 0 ∧ (((X % k) * b ^ s + u) / k / b ^ (s - 1)) % b = 0 ∧
        (xsOfDE b d 0 M (X / k)).2.1 = 1) := fun hc => hdig hc.2.1
    rw [if_neg hne]
    have heq : occDE b d 0 (((X % k) * b ^ s + u) / k) =
        M * (occDE b d 0 (((X % k) * b ^ s + u) / k) / M) + yv := by
      have hdm := Nat.div_add_mod (occDE b d 0 (((X % k) * b ^ s + u) / k)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have h3 : (xsOfDE b d 0 M (X / k)).2.2 +
        (M * (occDE b d 0 (((X % k) * b ^ s + u) / k) / M) + yv) + 0 =
        (((xsOfDE b d 0 M (X / k)).2.2 + yv) +
          M * (occDE b d 0 (((X % k) * b ^ s + u) / k) / M)) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hyvEq
  -- Take hitting remainders for `A` and `B` from `hstep`, then cancel via `eq_of_mod_eq_kDE` and `ModEq` to get the same layer and count.
  -- Take a hitting point with `cnt_A + y ≡ R (mod M)`: `A` accepts, so `B` needs the same remainder; swapping `A` and `B` gives the same count.
  obtain ⟨yv, hyvM, hyvEq⟩ := exists_yv_addDE (xsOfDE b d 0 M (A / k)).2.2 R M hM0 hR
  obtain ⟨s, u, hu, hmod, hocc, hsge, hdig⟩ := hitting_fullDE0 b d k r (A % k) yv hb hd1 hd hk
    hAβ hr M hM hyvM hAfull
  have hmem : (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDE b d 0 M R k r A := by
    have h := hstep A yv hyvM hyvEq s u hu hmod hocc hdig
    exact h
  have hmemB : (wordOfLen (by omega : (2:ℕ) ≤ b) s u) ∈ qDE b d 0 M R k r B := by
    rw [← hAB]; exact hmem
  rw [accept_of_coord b d 0 M R k r B (by omega) hd1 hkpos _] at hmemB
  have hvval : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s u) = u :=
    val_wordOfLen (by omega) s u
  have hvlen : (wordOfLen (by omega : (2:ℕ) ≤ b) s u).length = s :=
    wordOfLen_length (by omega) hu
  rw [hvlen, hvval] at hmemB
  obtain ⟨hmodB, -⟩ := hmemB
  have hlayer : A % k = B % k :=
    eq_of_mod_eq_kDE b k u (A % k) (B % k) r hkpos hk hAβ hBβ s hmod hmodB
  refine ⟨hlayer, ?_⟩
  have hfullB : isFull0 b k (B % k) := hlayer ▸ hAfull
  obtain ⟨yv2, hyv2M, hyv2Eq⟩ := exists_yv_addDE (xsOfDE b d 0 M (B / k)).2.2 R M hM0 hR
  obtain ⟨s2, u2, hu2, hmod2, hocc2, -, hdig2⟩ := hitting_fullDE0 b d k r (B % k) yv2 hb hd1 hd hk
    hBβ hr M hM hyv2M hfullB
  have hmem2 : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) ∈ qDE b d 0 M R k r B := by
    have h := hstep B yv2 hyv2M hyv2Eq s2 u2 hu2 hmod2 hocc2 hdig2
    exact h
  have hmem2A : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) ∈ qDE b d 0 M R k r A := by
    rw [hAB]; exact hmem2
  rw [accept_of_coord b d 0 M R k r A (by omega) hd1 hkpos _] at hmem2A
  have hvval2 : val b (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2) = u2 :=
    val_wordOfLen (by omega) s2 u2
  have hvlen2 : (wordOfLen (by omega : (2:ℕ) ≤ b) s2 u2).length = s2 :=
    wordOfLen_length (by omega) hu2
  rw [hvlen2, hvval2] at hmem2A
  obtain ⟨hmod2A, haccA⟩ := hmem2A
  have hneA : ¬ (s2 ≠ 0 ∧ (((A % k) * b ^ s2 + u2) / k / b ^ (s2 - 1)) % b = 0 ∧
      (xsOfDE b d 0 M (A / k)).2.1 = 1) := by
    intro hc
    have h3 : (B % k) = A % k := hlayer.symm
    rw [h3] at hdig2
    exact hdig2 hc.2.1
  rw [if_neg hneA] at haccA
  have heq2 : occDE b d 0 (((A % k) * b ^ s2 + u2) / k) =
      M * (occDE b d 0 (((A % k) * b ^ s2 + u2) / k) / M) + yv2 := by
    have hdm := Nat.div_add_mod (occDE b d 0 (((A % k) * b ^ s2 + u2) / k)) M
    have hocc2A : occDE b d 0 (((A % k) * b ^ s2 + u2) / k) % M = yv2 := by
      have h3 : (A % k) = (B % k) := hlayer
      rw [h3]
      exact hocc2
    rw [hocc2A] at hdm; omega
  rw [heq2] at haccA
  have h3 : (xsOfDE b d 0 M (A / k)).2.2 +
      (M * (occDE b d 0 (((A % k) * b ^ s2 + u2) / k) / M) + yv2) + 0 =
      ((xsOfDE b d 0 M (A / k)).2.2 + yv2) +
        M * (occDE b d 0 (((A % k) * b ^ s2 + u2) / k) / M) := by ring
  rw [h3, Nat.add_mul_mod_self_left] at haccA
  have hmodeq : ((xsOfDE b d 0 M (A / k)).2.2 + yv2) ≡ ((xsOfDE b d 0 M (B / k)).2.2 + yv2) [MOD M] := by
    unfold Nat.ModEq
    rw [hyv2Eq, haccA]
  have hcancel := Nat.ModEq.add_right_cancel' yv2 hmodeq
  have hlt1 : (xsOfDE b d 0 M (A / k)).2.2 < M := xsOfDE_cnt_lt b d 0 M _ hM0
  have hlt2 : (xsOfDE b d 0 M (B / k)).2.2 < M := xsOfDE_cnt_lt b d 0 M _ hM0
  have h1 : (xsOfDE b d 0 M (A / k)).2.2 % M = (xsOfDE b d 0 M (B / k)).2.2 % M := hcancel
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  exact h1

/-- Necessity (`e = 0` case, Theorem 4'): equal quotients give equal keys. -/
theorem copKey0_necc (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hde : d ≠ 0) (N N' : ℕ)
    (h : qDE b d 0 M R k r N = qDE b d 0 M R k r N') :
    copKey0 b M R k r (N % k) (xsOfDE b d 0 M (N / k)) =
      copKey0 b M R k r (N' % k) (xsOfDE b d 0 M (N' / k)) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  by_cases hfullN : isFull0 b k (N % k)
  · obtain ⟨hlayer, hcnt⟩ := eq_of_hitting_fullDE0 b d M R k r hb hd1 hd hde hM hR hk hr N N' hfullN h
    have hfullN' : isFull0 b k (N' % k) := hlayer ▸ hfullN
    have hM0 : 0 < M := by omega
    have hlast : (xsOfDE b d 0 M (N / k)).2.1 = (xsOfDE b d 0 M (N' / k)).2.1 := by
      have hcarryN : (b * (N % k) + 0) / k = 0 := by
        have hβ1 : (N % k) = sOf b k := hfullN
        rw [hβ1]
        exact carry_zero_s b k hb hk
      have hcarryN' : (b * (N' % k) + 0) / k = 0 := by rw [← hlayer]; exact hcarryN
      have hlayerNew : (N * b + 0) % k = (N' * b + 0) % k := by
        have hmodX : ∀ X : ℕ, (X * b + 0) % k = (b * (X % k) + 0) % k := by
          intro X
          have hdm : k * (X / k) + X % k = X := Nat.div_add_mod X k
          have e : X * b + 0 = (b * (X % k) + 0) + k * ((X / k) * b) := by
            have h2 : X * b + 0 = (k * (X / k) + X % k) * b + 0 :=
              congrArg (fun x : ℕ => x * b + 0) hdm.symm
            rw [h2]; ring
          rw [e]
          have hsum : (b * (X % k) + 0) + k * ((X / k) * b) =
              k * ((X / k) * b) + (b * (X % k) + 0) := by ring
          rw [hsum]
          exact Nat.mul_add_mod k ((X / k) * b) (b * (X % k) + 0)
        rw [hmodX N, hmodX N', hlayer]
      have hABsucc : qDE b d 0 M R k r (N * b + 0) = qDE b d 0 M R k r (N' * b + 0) := by
        ext w
        rw [← mem_cons_bDE b d 0 M R k r N 0 hb hkpos (by omega) w,
          ← mem_cons_bDE b d 0 M R k r N' 0 hb hkpos (by omega) w, h]
      have hcntN : (xsOfDE b d 0 M ((N * b + 0) / k)).2.2 =
          ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1) % M :=
        succ_cnt_eq_of_carryDE b d 0 M k N 0 hb hd1 hd (by omega) hM0 hkpos (by omega) hcarryN
      have hcntN' : (xsOfDE b d 0 M ((N' * b + 0) / k)).2.2 =
          ((xsOfDE b d 0 M (N' / k)).2.2 + (xsOfDE b d 0 M (N' / k)).2.1) % M :=
        succ_cnt_eq_of_carryDE b d 0 M k N' 0 hb hd1 hd (by omega) hM0 hkpos (by omega) hcarryN'
      have hlastN1 : (xsOfDE b d 0 M ((N * b + 0) / k)).2.1 = (if (0:ℕ) = d then 1 else 0) := by
        have hstate : xsOfDE b d 0 M ((N * b + 0) / k) =
            feedDigitDE b d 0 M (xsOfDE b d 0 M (N / k)) 0 := by
          have h := coordDE_step b d 0 M k N 0 (by omega) hd1 hkpos (by omega)
          have h2 := congrArg Prod.snd h
          simp only [coordDE] at h2
          rw [hcarryN] at h2
          exact h2
        rw [hstate]
        by_cases hst : (xsOfDE b d 0 M (N / k)).1 = 0
        · have hx : xsOfDE b d 0 M (N / k) = (0, 0, 0) := by
            by_cases hq0 : N / k = 0
            · rw [hq0]; exact xsOfDE_zero b d 0 M
            · simp [xsOfDE, hq0] at hst
          rw [hx]
          simp only [feedDigitDE, ↓reduceIte]
          by_cases h0d : (0:ℕ) = d
          · exfalso; exact hde h0d.symm
          · rw [if_neg h0d]
        · simp [feedDigitDE, hst]
      have hlastN1' : (xsOfDE b d 0 M ((N' * b + 0) / k)).2.1 = (if (0:ℕ) = d then 1 else 0) := by
        have hstate : xsOfDE b d 0 M ((N' * b + 0) / k) =
            feedDigitDE b d 0 M (xsOfDE b d 0 M (N' / k)) 0 := by
          have h := coordDE_step b d 0 M k N' 0 (by omega) hd1 hkpos (by omega)
          have h2 := congrArg Prod.snd h
          simp only [coordDE] at h2
          rw [hcarryN'] at h2
          exact h2
        rw [hstate]
        by_cases hst : (xsOfDE b d 0 M (N' / k)).1 = 0
        · have hx : xsOfDE b d 0 M (N' / k) = (0, 0, 0) := by
            by_cases hq0 : N' / k = 0
            · rw [hq0]; exact xsOfDE_zero b d 0 M
            · simp [xsOfDE, hq0] at hst
          rw [hx]
          simp only [feedDigitDE, ↓reduceIte]
          by_cases h0d : (0:ℕ) = d
          · exfalso; exact hde h0d.symm
          · rw [if_neg h0d]
        · simp [feedDigitDE, hst]
      by_cases hnewfull : isFull0 b k ((N * b + 0) % k)
      · obtain ⟨-, hcnt2⟩ := eq_of_hitting_fullDE0 b d M R k r hb hd1 hd hde hM hR hk hr
          (N * b + 0) (N' * b + 0) hnewfull hABsucc
        rw [hcntN, hcntN'] at hcnt2
        have hkmodeq : ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1) ≡
            ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [← hcnt] at hcnt2
          exact hcnt2
        have hcancel := Nat.ModEq.add_left_cancel' ((xsOfDE b d 0 M (N / k)).2.2) hkmodeq
        have h1 : (xsOfDE b d 0 M (N / k)).2.1 % M = (xsOfDE b d 0 M (N' / k)).2.1 % M := hcancel
        have hlt1' : (xsOfDE b d 0 M (N / k)).2.1 < M := by
          have h1lt : (xsOfDE b d 0 M (N / k)).2.1 < 2 := xsOfDE_last_lt b d 0 M _
          omega
        have hlt2' : (xsOfDE b d 0 M (N' / k)).2.1 < M := by
          have h2lt : (xsOfDE b d 0 M (N' / k)).2.1 < 2 := xsOfDE_last_lt b d 0 M _
          omega
        rw [Nat.mod_eq_of_lt hlt1', Nat.mod_eq_of_lt hlt2'] at h1
        exact h1
      · have heff0 := necc_eff_eqDE0 b d M R k r hb hd1 hd hde hM hR hk hr
          (N * b + 0) (N' * b + 0) hnewfull hABsucc
        rw [hlayerNew] at heff0
        rw [effCnt0_xsOfDE, effCnt0_xsOfDE, hcntN, hcntN', hlastN1, hlastN1'] at heff0
        have hkmodeq : ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1) ≡
            ((xsOfDE b d 0 M (N / k)).2.2 + (xsOfDE b d 0 M (N' / k)).2.1) [MOD M] := by
          unfold Nat.ModEq
          rw [hcnt] at heff0 ⊢
          have hmodeq2 : (((xsOfDE b d 0 M (N' / k)).2.2 + (xsOfDE b d 0 M (N / k)).2.1) % M +
              (if (0:ℕ) = d then 1 else 0) * (if (N' * b + 0) % k < sOf b k then 1 else 0)) ≡
              (((xsOfDE b d 0 M (N' / k)).2.2 + (xsOfDE b d 0 M (N' / k)).2.1) % M +
              (if (0:ℕ) = d then 1 else 0) * (if (N' * b + 0) % k < sOf b k then 1 else 0)) [MOD M] := heff0
          have h2 := Nat.ModEq.add_right_cancel' _ hmodeq2
          unfold Nat.ModEq at h2
          rw [Nat.mod_mod, Nat.mod_mod] at h2
          exact h2
        have hcancel := Nat.ModEq.add_left_cancel' ((xsOfDE b d 0 M (N / k)).2.2) hkmodeq
        have h1 : (xsOfDE b d 0 M (N / k)).2.1 % M = (xsOfDE b d 0 M (N' / k)).2.1 % M := hcancel
        have hlt1' : (xsOfDE b d 0 M (N / k)).2.1 < M := by
          have h1lt : (xsOfDE b d 0 M (N / k)).2.1 < 2 := xsOfDE_last_lt b d 0 M _
          omega
        have hlt2' : (xsOfDE b d 0 M (N' / k)).2.1 < M := by
          have h2lt : (xsOfDE b d 0 M (N' / k)).2.1 < 2 := xsOfDE_last_lt b d 0 M _
          omega
        rw [Nat.mod_eq_of_lt hlt1', Nat.mod_eq_of_lt hlt2'] at h1
        exact h1
    unfold copKey0
    have h1eq : (N % k) = sOf b k := hfullN
    have h1' : (N' % k) = sOf b k := by rw [← hlayer]; exact h1eq
    simp only [h1eq, h1', ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
    rw [hcnt, hlast]
  · have hlayer : N % k = N' % k :=
      necc_same_layer_neDE0 b d M R k r hb hd1 hd hde hM hR hk hr N N' hfullN h
    have hfullN' : ¬isFull0 b k (N' % k) := by rw [← hlayer]; exact hfullN
    have heffEq : effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) =
        effCnt0 b M k (N' % k) (xsOfDE b d 0 M (N' / k)) :=
      necc_eff_eqDE0 b d M R k r hb hd1 hd hde hM hR hk hr N N' hfullN h
    by_cases hcond : (N % k) = r ∧ r < sOf b k
    · have hcond' : (N' % k) = r ∧ r < sOf b k := by
        rw [← hlayer]; exact hcond
      have hcntN : ∀ q : ℕ, (xsOfDE b d 0 M q).2.2 = occDE b d 0 q % M := by
        intro q
        by_cases hq : q = 0
        · subst hq
          simp [xsOfDE_zero, occDE_zero]
        · simp [xsOfDE, hq]
      have haccEq : accBit R r (N % k) (xsOfDE b d 0 M (N / k)) =
          accBit R r (N' % k) (xsOfDE b d 0 M (N' / k)) := by
        rw [accBit_xsOfDE, accBit_xsOfDE, hcond.1, hcond'.1]
        by_cases hc1 : (xsOfDE b d 0 M (N / k)).2.2 = R
        · have hc2 : (xsOfDE b d 0 M (N' / k)).2.2 = R := by
            have hmem : ([] : List (Fin b)) ∈ qDE b d 0 M R k r N := by
              rw [qDE_nil_mem]
              exact ⟨hcond.1, by rw [← hcntN (N / k)]; exact hc1⟩
            have hmem' : ([] : List (Fin b)) ∈ qDE b d 0 M R k r N' := by rw [← h]; exact hmem
            rw [qDE_nil_mem] at hmem'
            rw [hcntN (N' / k)]
            exact hmem'.2
          rw [if_pos ⟨rfl, hc1⟩, if_pos ⟨rfl, hc2⟩]
        · have hc2 : (xsOfDE b d 0 M (N' / k)).2.2 ≠ R := by
            intro hc2
            apply hc1
            have hmem' : ([] : List (Fin b)) ∈ qDE b d 0 M R k r N' := by
              rw [qDE_nil_mem]
              exact ⟨hcond'.1, by rw [← hcntN (N' / k)]; exact hc2⟩
            have hmem : ([] : List (Fin b)) ∈ qDE b d 0 M R k r N := by rw [h]; exact hmem'
            rw [qDE_nil_mem] at hmem
            rw [hcntN (N / k)]
            exact hmem.2
          rw [if_neg (fun hh => hc1 hh.2), if_neg (fun hh => hc2 hh.2)]
      have hfull1 : ¬ ((N % k) = sOf b k) := hfullN
      have hfull1' : ¬ ((N' % k) = sOf b k) := hfullN'
      simp only [copKey0, hfull1, hfull1', ↓reduceIte]
      rw [if_pos hcond, if_pos hcond', heffEq, haccEq, hlayer]
    · have hcond' : ¬ ((N' % k) = r ∧ r < sOf b k) := by
        rw [← hlayer]; exact hcond
      have hfull1 : ¬ ((N % k) = sOf b k) := hfullN
      have hfull1' : ¬ ((N' % k) = sOf b k) := hfullN'
      simp only [copKey0, hfull1, hfull1', ↓reduceIte]
      rw [if_neg hcond, if_neg hcond', heffEq, hlayer]

lemma mem_layerKeys_fullDE {b d e M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hh : isFull b e k β) :
    y ∈ layerKeys b e M R k r β ↔ y.1 = β ∧ y.2.2.2 = 0 ∧ y.2.1 < M ∧ y.2.2.1 < 2 := by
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
  · by_cases h1eq : β = u1Of b e k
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

lemma mem_layerKeys_accDE {b d e M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hnot : ¬isFull b e k β) (hc : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k) :
    y ∈ layerKeys b e M R k r β ↔
      y.1 = β ∧ ((y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0) ∨
      (y.2.2.1 = 1 ∧ (y.2.1 = R ∨ y.2.1 = (R + 1) % M) ∧ y.2.2.2 = 0)) := by
  unfold layerKeys
  have hnot1 : ¬ (β = u1Of b e k) := fun hh => hnot (Or.inl hh)
  have hnot2 : ¬ (u2Of b e k < k ∧ β = u2Of b e k) := fun hh => hnot (Or.inr hh)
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


lemma mem_layerKeys_elseDE {b d e M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hnot : ¬isFull b e k β) (hc : ¬ (β = r ∧ u1Of b e k < r ∧ r < u2Of b e k)) :
    y ∈ layerKeys b e M R k r β ↔ y.1 = β ∧ y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0 := by
  unfold layerKeys
  have hnot1 : ¬ (β = u1Of b e k) := fun hh => hnot (Or.inl hh)
  have hnot2 : ¬ (u2Of b e k < k ∧ β = u2Of b e k) := fun hh => hnot (Or.inr hh)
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

theorem copKey_card (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (he1 : 1 ≤ e) :
    Nat.card (Set.range (copKeyOf b d e M R k r)) =
      M * (k + 1) + (if u1Of b e k < u2Of b e k ∧ u2Of b e k < k then M else 0) +
        (if u1Of b e k < r ∧ r < u2Of b e k then 2 else 0) := by
  classical
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have ht1lt : u1Of b e k < k := u1_lt_k b e k he1 he hk hb
  have hset : Set.range (copKeyOf b d e M R k r) =
      ⋃ β < k, ↑(layerKeys b e M R k r β) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨N, rfl⟩
      refine ⟨N % k, Nat.mod_lt _ hkpos, ?_⟩
      have hxs : xsOfDE b d e M (N / k) = (0, 0, 0) ∨
          ((xsOfDE b d e M (N / k)).1 = 1 ∧ (xsOfDE b d e M (N / k)).2.1 < 2 ∧ (xsOfDE b d e M (N / k)).2.2 < M) := by
        by_cases hq0 : N / k = 0
        · left
          rw [hq0]
          exact xsOfDE_zero b d e M
        · right
          refine ⟨by simp [xsOfDE, hq0], ?_, ?_⟩
          · have h2 : (xsOfDE b d e M (N / k)).2.1 =
                (if (N / k) % b = d then 1 else 0) := by simp [xsOfDE, hq0]
            rw [h2]
            by_cases h3 : (N / k) % b = d <;> simp [h3]
          · have h2 : (xsOfDE b d e M (N / k)).2.2 = occDE b d e (N / k) % M := by simp [xsOfDE, hq0]
            rw [h2]
            exact Nat.mod_lt _ hM0
      by_cases hh : isFull b e k (N % k)
      · rw [mem_layerKeys_fullDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh]
        rcases hh with h1 | ⟨h2k, h2⟩
        · simp only [copKeyOf, copKey, h1, ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
          rcases hxs with hx | ⟨hs, hk2, hcM⟩
          · rw [hx]
            simp
            exact hM0
          · simp [hs, hcM, hk2]
        · by_cases h1eq : (N % k) = u1Of b e k
          · simp only [copKeyOf, copKey, h1eq, ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
            rcases hxs with hx | ⟨hs, hk2, hcM⟩
            · rw [hx]
              simp
              exact hM0
            · simp [hs, hcM, hk2]
          · simp only [copKeyOf, copKey, h1eq, h2, h2k, ↓reduceIte, and_true, xsOfDE_cnt_eq, xsOfDE_last_eq]
            rcases hxs with hx | ⟨hs, hk2, hcM⟩
            · rw [hx]
              simp
              exact hM0
            · simp [hs, hcM, hk2]
      · by_cases hcond : (N % k) = r ∧ u1Of b e k < r ∧ r < u2Of b e k
        · rw [mem_layerKeys_accDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond]
          have hnot1 : ¬ ((N % k) = u1Of b e k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (u2Of b e k < k ∧ (N % k) = u2Of b e k) := fun h1 => hh (Or.inr h1)
          have hrn1 : ¬ (r = u1Of b e k) := by omega
          have hrn2 : ¬ (u2Of b e k < k ∧ r = u2Of b e k) := by omega
          simp [copKeyOf, copKey, hnot1, hnot2, hcond, hrn1, hrn2]
          by_cases hacc : accBit R r (N % k) (xsOfDE b d e M (N / k)) = 1
          · right
            have hcntR : (if (xsOfDE b d e M (N / k)).1 = 0 then 0 else (xsOfDE b d e M (N / k)).2.2) = R := by
              by_contra hc
              simp [accBit, hc] at hacc
            have hmid : u1Of b e k < (N % k) ∧ (N % k) < u2Of b e k := by
              rw [hcond.1]; exact ⟨hcond.2.1, hcond.2.2⟩
            have hkmp2 : (if (xsOfDE b d e M (N / k)).1 = 0 then 0 else (xsOfDE b d e M (N / k)).2.1) < 2 := by
              rcases hxs with hx | ⟨hs1, hk2, -⟩
              · rw [hx]; norm_num
              · have hne : ¬ (xsOfDE b d e M (N / k)).1 = 0 := by omega
                simp only [hne, ↓reduceIte]
                exact hk2
            have heff : effCnt b e M k (N % k) (xsOfDE b d e M (N / k)) =
                (R + (if (xsOfDE b d e M (N / k)).1 = 0 then 0 else (xsOfDE b d e M (N / k)).2.1)) % M := by
              have hcntR' : (xsOfDE b d e M (N / k)).2.2 = R := by
                rw [← xsOfDE_cnt_eq]; exact hcntR
              simp [effCnt_xsOfDE, hmid, hcntR', xsOfDE_last_eq]
            have heffr : effCnt b e M k r (xsOfDE b d e M (N / k)) =
                (R + (if (xsOfDE b d e M (N / k)).1 = 0 then 0 else (xsOfDE b d e M (N / k)).2.1)) % M :=
              hcond.1 ▸ heff
            have haccr : accBit R r r (xsOfDE b d e M (N / k)) = 1 := hcond.1 ▸ hacc
            by_cases hk0 : (if (xsOfDE b d e M (N / k)).1 = 0 then 0 else (xsOfDE b d e M (N / k)).2.1) = 0
            · refine ⟨haccr, Or.inl ?_⟩
              rw [heffr, hk0]
              simp [hR, Nat.mod_eq_of_lt hR]
            · have hk1 : (if (xsOfDE b d e M (N / k)).1 = 0 then 0 else (xsOfDE b d e M (N / k)).2.1) = 1 := by omega
              refine ⟨haccr, Or.inr ?_⟩
              rw [heffr, hk1]
          · left
            have hacc0 : accBit R r (N % k) (xsOfDE b d e M (N / k)) = 0 := by
              rcases Nat.eq_zero_or_pos (accBit R r (N % k) (xsOfDE b d e M (N / k))) with h | h
              · exact h
              · by_cases h1 : accBit R r (N % k) (xsOfDE b d e M (N / k)) = 1
                · exact absurd h1 hacc
                · have hle : accBit R r (N % k) (xsOfDE b d e M (N / k)) ≤ 1 := by
                    simp [accBit]
                    split_ifs <;> omega
                  omega
            exact ⟨hcond.1 ▸ hacc0, Nat.mod_lt _ hM0⟩
        · rw [mem_layerKeys_elseDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond]
          have hnot1 : ¬ ((N % k) = u1Of b e k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (u2Of b e k < k ∧ (N % k) = u2Of b e k) := fun h1 => hh (Or.inr h1)
          simp [copKeyOf, copKey, hnot1, hnot2, hcond, Nat.mod_lt _ hM0]
          exact Nat.mod_lt _ hM0
    · rintro ⟨β, hβ, hy⟩
      by_cases hh : isFull b e k β
      · rw [mem_layerKeys_fullDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh] at hy
        obtain ⟨hy1, h0, h1, h2⟩ := hy
        obtain ⟨N, hN⟩ := copKey_reachable b d e M R k r β hb hd1 hd he hde hM hR hk hr hβ (1, y.2.2.1, y.2.1)
          (Or.inr ⟨rfl, h2, h1⟩)
        refine ⟨N, ?_⟩
        simp only [copKeyOf]
        rw [hN]
        obtain ⟨y1, y2, y3, y4⟩ := y
        simp only [Prod.fst, Prod.snd] at h0 h1 h2 hy1 ⊢
        rcases hh with h1c | ⟨h2k, h2c⟩
        · simp [copKey, h1c, h0, hy1]
        · by_cases h1eq : β = u1Of b e k
          · simp [copKey, h1eq, h0, hy1]
          · simp [copKey, h1eq, h2c, h2k, h0, hy1]
      · by_cases hcond : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k
        · rw [mem_layerKeys_accDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond] at hy
          have hnot1 : ¬ (β = u1Of b e k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (u2Of b e k < k ∧ β = u2Of b e k) := fun h1 => hh (Or.inr h1)
          have hrn1 : ¬ (r = u1Of b e k) := by omega
          have hrn2 : ¬ (u2Of b e k < k ∧ r = u2Of b e k) := by omega
          have hmid : u1Of b e k < β ∧ β < u2Of b e k := by
            rw [hcond.1]; exact ⟨hcond.2.1, hcond.2.2⟩
          rcases hy with ⟨hy1, ⟨hc0, heM, hd0⟩ | ⟨hc1, heq, hd0⟩⟩
          · by_cases heR : y.2.1 = R
            · obtain ⟨N, hN⟩ := copKey_reachable b d e M R k r β hb hd1 hd he hde hM hR hk hr hβ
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
            · obtain ⟨N, hN⟩ := copKey_reachable b d e M R k r β hb hd1 hd he hde hM hR hk hr hβ (1, 0, y.2.1)
                (Or.inr ⟨rfl, by norm_num, heM⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf]
              rw [hN]
              simp [copKey, hnot1, hnot2, hcond, hrn1, hrn2, effCnt, accBit, hmid, heR]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
              rw [hd0, hc0, hy1, hcond.1]
              simp [effCnt, hmid, Nat.mod_eq_of_lt heM]
          · obtain ⟨N, hN⟩ := copKey_reachable b d e M R k r β hb hd1 hd he hde hM hR hk hr hβ (1, 0, R)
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
            · obtain ⟨N2, hN2⟩ := copKey_reachable b d e M R k r β hb hd1 hd he hde hM hR hk hr hβ (1, 1, R)
                (Or.inr ⟨rfl, by norm_num, hR⟩)
              refine ⟨N2, ?_⟩
              simp only [copKeyOf]
              rw [hN2]
              simp [copKey, hnot1, hnot2, hcond, hrn1, hrn2, effCnt, accBit, hmid, heq]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
        · rw [mem_layerKeys_elseDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond] at hy
          obtain ⟨hy1, hc0, heM, hd0⟩ := hy
          obtain ⟨N, hN⟩ := copKey_reachable b d e M R k r β hb hd1 hd he hde hM hR hk hr hβ (1, 0, y.2.1)
            (Or.inr ⟨rfl, by norm_num, heM⟩)
          refine ⟨N, ?_⟩
          simp only [copKeyOf]
          rw [hN]
          have hnot1 : ¬ (β = u1Of b e k) := fun h1 => hh (Or.inl h1)
          have hnot2 : ¬ (u2Of b e k < k ∧ β = u2Of b e k) := fun h1 => hh (Or.inr h1)
          simp [copKey, hnot1, hnot2, hcond, effCnt]
          obtain ⟨a, b, c, dd⟩ := y
          simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
          rw [hd0, hc0, hy1]
          simp [effCnt, Nat.mod_eq_of_lt heM]
  rw [hset]
  have hU : (⋃ β < k, (layerKeys b e M R k r β : Set (ℕ × ℕ × ℕ × ℕ))) =
      (((Finset.range k).biUnion (layerKeys b e M R k r)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext y
    simp [Finset.mem_biUnion]
  rw [hU]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : ∀ β ∈ Finset.range k, ∀ β' ∈ Finset.range k, β ≠ β' →
      Disjoint (layerKeys b e M R k r β) (layerKeys b e M R k r β') := by
    intro β _ β' _ hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1y : y.1 = β := by
      by_cases hh : isFull b e k β
      · exact ((mem_layerKeys_fullDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh).1 hy).1
      · by_cases hcond : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k
        · exact ((mem_layerKeys_accDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy).1
        · exact ((mem_layerKeys_elseDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy).1
    have h2y : y.1 = β' := by
      by_cases hh : isFull b e k β'
      · exact ((mem_layerKeys_fullDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh).1 hy').1
      · by_cases hcond : β' = r ∧ u1Of b e k < r ∧ r < u2Of b e k
        · exact ((mem_layerKeys_accDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy').1
        · exact ((mem_layerKeys_elseDE (b := b) (d := d) (e := e) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy').1
    exact hne (h1y.symm.trans h2y)
  rw [Finset.card_biUnion hdisj]
  classical
  have hsum : ∑ β ∈ Finset.range k, (layerKeys b e M R k r β).card =
      ∑ β ∈ Finset.range k, (if isFull b e k β then 2 * M
        else if u1Of b e k < β ∧ β < u2Of b e k ∧ β = r then M + 2 else M) := by
    apply Finset.sum_congr rfl
    intro β hβmem
    have hβlt : β < k := Finset.mem_range.1 hβmem
    have h := layerKeys_card b e M R k r β hb he hM hR hk hr he1 hβlt
    rw [h]
    by_cases hf : isFull b e k β
    · have hf2 : β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k) := hf
      simp only [hf2, ↓reduceIte, if_pos hf]
    · by_cases hc : u1Of b e k < β ∧ β < u2Of b e k ∧ β = r
      · have hc2 : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k := by
          refine ⟨hc.2.2, ?_, ?_⟩ <;> rw [← hc.2.2] <;> omega
        have hf2 : ¬ (β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k)) := hf
        simp only [hf2, ↓reduceIte, if_pos hc, if_pos hc2, if_neg hf]
      · have hc2 : ¬ (β = r ∧ u1Of b e k < r ∧ r < u2Of b e k) := by
          rintro ⟨h1, h2, h3⟩
          apply hc
          rw [h1]; exact ⟨h2, h3, rfl⟩
        have hf2 : ¬ (β = u1Of b e k ∨ (u2Of b e k < k ∧ β = u2Of b e k)) := hf
        simp only [hf2, ↓reduceIte, if_neg hc, if_neg hc2, if_neg hf]
  rw [hsum]
  -- a full layer `β` always contributes `2M`, other non-acc layers contribute `M`, and the acc layer (if any) contributes `M+2`
  classical
  have hcardβ : ∀ β : ℕ, (if isFull b e k β then 2 * M
      else if u1Of b e k < β ∧ β < u2Of b e k ∧ β = r then M + 2 else M) =
      M + (if isFull b e k β then M else 0) +
        (if β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β then 2 else 0) := by
    intro β
    by_cases hfull : isFull b e k β
    · rw [if_pos hfull, if_pos hfull]
      have haccneg : ¬ (β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β) :=
        fun h => h.2.2.2 hfull
      rw [if_neg haccneg]; ring
    · rw [if_neg hfull, if_neg hfull]
      by_cases hcond : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k
      · have hmid : u1Of b e k < β ∧ β < u2Of b e k ∧ β = r := by
          rw [hcond.1]; exact ⟨hcond.2.1, hcond.2.2, rfl⟩
        rw [if_pos hmid]
        have haccpos : β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β :=
          ⟨hcond.1, hcond.2.1, hcond.2.2, hfull⟩
        rw [if_pos haccpos]
      · have hmid : ¬ (u1Of b e k < β ∧ β < u2Of b e k ∧ β = r) := by
          rintro ⟨h1, h2, h3⟩
          apply hcond
          rw [← h3]; exact ⟨rfl, h1, h2⟩
        rw [if_neg hmid]
        have haccneg : ¬ (β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β) :=
          fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
        rw [if_neg haccneg]; ring
  rw [Finset.sum_congr rfl (fun β _ => hcardβ β), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfullsum : ∑ β ∈ Finset.range k, (if isFull b e k β then M else 0) =
      M + (if u1Of b e k < u2Of b e k ∧ u2Of b e k < k then M else 0) := by
    have ht1mem : u1Of b e k ∈ Finset.range k := Finset.mem_range.2 ht1lt
    by_cases h2cond : u1Of b e k < u2Of b e k ∧ u2Of b e k < k
    · rw [if_pos h2cond]
      obtain ⟨hlt, ht2k⟩ := h2cond
      have ht2mem : u2Of b e k ∈ Finset.range k := Finset.mem_range.2 ht2k
      have hne : u1Of b e k ≠ u2Of b e k := by omega
      have hsplit : ∀ β ∈ ((Finset.range k).erase (u2Of b e k)).erase (u1Of b e k),
          (if isFull b e k β then M else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        obtain ⟨hβ1, hβ2, -⟩ := hβ
        rw [if_neg]
        rintro (h1 | ⟨-, h2⟩)
        · exact hβ1 h1
        · exact hβ2 h2
      have h1mem : u1Of b e k ∈ (Finset.range k).erase (u2Of b e k) :=
        Finset.mem_erase.2 ⟨hne, ht1mem⟩
      rw [← Finset.add_sum_erase _ _ ht2mem, ← Finset.add_sum_erase _ _ h1mem]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have hf1 : (if isFull b e k (u1Of b e k) then M else 0) = M := if_pos (Or.inl rfl)
      have hf2 : (if isFull b e k (u2Of b e k) then M else 0) = M := if_pos (Or.inr ⟨ht2k, rfl⟩)
      rw [hf1, hf2]
    · rw [if_neg h2cond]
      have hsplit : ∀ β ∈ (Finset.range k).erase (u1Of b e k),
          (if isFull b e k β then M else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        obtain ⟨hβ1, -⟩ := hβ
        rw [if_neg]
        rintro (h1 | ⟨h2k, h2⟩)
        · exact hβ1 h1
        · have hle : u1Of b e k ≤ u2Of b e k := u1_le_u2 b e k
          have heq : β = u2Of b e k := h2
          have : u1Of b e k < u2Of b e k ∧ u2Of b e k < k := by omega
          exact h2cond this
      rw [← Finset.add_sum_erase _ _ ht1mem]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have hf1 : (if isFull b e k (u1Of b e k) then M else 0) = M := if_pos (Or.inl rfl)
      rw [hf1]
  have haccsum : ∑ β ∈ Finset.range k,
      (if β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β then 2 else 0) =
      (if u1Of b e k < r ∧ r < u2Of b e k then 2 else 0) := by
    by_cases hmid : u1Of b e k < r ∧ r < u2Of b e k
    · rw [if_pos hmid]
      have hrmem : r ∈ Finset.range k := Finset.mem_range.2 hr
      have hnotfullr : ¬isFull b e k r := by
        rintro (h1 | ⟨-, h2⟩)
        · omega
        · omega
      rw [← Finset.add_sum_erase _ _ hrmem]
      have hsplit : ∀ β ∈ (Finset.range k).erase r,
          (if β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β then 2 else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        rw [if_neg (by omega : ¬ (β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β))]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp [hmid, hnotfullr]
    · rw [if_neg hmid]
      apply Finset.sum_eq_zero
      intro β _
      rw [if_neg (by omega : ¬ (β = r ∧ u1Of b e k < r ∧ r < u2Of b e k ∧ ¬isFull b e k β))]
  rw [hfullsum, haccsum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem sc_coprime (b d e M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b) (he : e < b) (hde : d ≠ e)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (he1 : 1 ≤ e) :
    sc (LDE b d e M R k r) = M * (k + 1) +
      (if u1Of b e k < u2Of b e k ∧ u2Of b e k < k then M else 0) +
      (if u1Of b e k < r ∧ r < u2Of b e k then 2 else 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [sc_eq_card_qDE b d e M R k r (by omega) hkpos hr]
  rw [← copKey_card b d e M R k r hb hd1 hd he hde hM hR hk hr he1]
  have hbij : Function.Bijective (fun S : Set.range (qDE b d e M R k r) =>
      (⟨copKeyOf b d e M R k r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ :
        Set.range (copKeyOf b d e M R k r))) := by
    constructor
    · intro S₁ S₂ hEq
      have hEq1 : copKeyOf b d e M R k r (Classical.choose S₁.2) =
          copKeyOf b d e M R k r (Classical.choose S₂.2) := by
        have h1 := congrArg Subtype.val hEq
        exact h1
      have hsuff := copKey_suff b d e M R k r hb hd1 hd he hM hR hk hr he1 (Classical.choose S₁.2)
        (Classical.choose S₂.2) hEq1
      have hspec₁ := Classical.choose_spec S₁.2
      have hspec₂ := Classical.choose_spec S₂.2
      apply Subtype.ext
      rw [← hspec₁, ← hspec₂]
      exact hsuff
    · intro T
      obtain ⟨y, hy⟩ := T
      obtain ⟨N, hN⟩ := hy
      have hmemN : qDE b d e M R k r N ∈ Set.range (qDE b d e M R k r) := ⟨N, rfl⟩
      refine ⟨⟨qDE b d e M R k r N, hmemN⟩, ?_⟩
      apply Subtype.ext
      have hspec := Classical.choose_spec hmemN
      have hEq : qDE b d e M R k r N = qDE b d e M R k r (Classical.choose hmemN) := hspec.symm
      have hnecc := copKey_necc b d e M R k r hb hd1 hd he hde hM hR hk hr he1 N (Classical.choose hmemN) hEq
      have hgoal : copKeyOf b d e M R k r (Classical.choose hmemN) = y := by
        rw [← hN]
        exact hnecc.symm
      exact hgoal
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

lemma mem_layerKeys_fullDE0 {b d M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hh : isFull0 b k β) :
    y ∈ layerKeys0 b M R k r β ↔ y.1 = β ∧ y.2.2.2 = 0 ∧ y.2.1 < M ∧ y.2.2.1 < 2 := by
  unfold layerKeys0
  have h1 : β = sOf b k := hh
  rw [if_pos h1]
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

lemma mem_layerKeys_accDE0 {b d M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hnot : ¬isFull0 b k β) (hc : β = r ∧ r < sOf b k) :
    y ∈ layerKeys0 b M R k r β ↔
      y.1 = β ∧ ((y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0) ∨
      (y.2.2.1 = 1 ∧ (y.2.1 = R ∨ y.2.1 = (R + 1) % M) ∧ y.2.2.2 = 0)) := by
  unfold layerKeys0
  have hnot1 : ¬ (β = sOf b k) := hnot
  rw [if_neg hnot1, if_pos hc]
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

lemma mem_layerKeys_elseDE0 {b d M R k r β : ℕ} {y : ℕ × ℕ × ℕ × ℕ}
    (hnot : ¬isFull0 b k β) (hc : ¬ (β = r ∧ r < sOf b k)) :
    y ∈ layerKeys0 b M R k r β ↔ y.1 = β ∧ y.2.2.1 = 0 ∧ y.2.1 < M ∧ y.2.2.2 = 0 := by
  unfold layerKeys0
  have hnot1 : ¬ (β = sOf b k) := hnot
  rw [if_neg hnot1, if_neg hc]
  constructor
  · intro hy
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.1 hy
    have hlt : e < M := Finset.mem_range.1 he
    rw [← hEq]
    exact ⟨rfl, rfl, hlt, rfl⟩
  · rintro ⟨hy1, h0, h1, h2⟩
    apply Finset.mem_image.2
    exact ⟨y.2.1, Finset.mem_range.2 h1, by obtain ⟨a, b, c, dd⟩ := y; simp_all⟩

lemma layerKeys0_card' (b M R k r β : ℕ) (hb : 3 ≤ b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k)
    (hβ : β < k) :
    (layerKeys0 b M R k r β).card =
      (if β = sOf b k then 2 * M
       else if β < sOf b k ∧ β = r then M + 2 else M) := by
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
  unfold layerKeys0
  by_cases hfull : β = sOf b k
  · rw [if_pos hfull, if_pos hfull]
    exact hfullcard _ _ rfl
  · rw [if_neg hfull, if_neg hfull]
    by_cases hcond : β = r ∧ r < sOf b k
    · have hcond' : β < sOf b k ∧ β = r := by
        rw [hcond.1]; exact ⟨hcond.2, rfl⟩
      rw [if_pos hcond, if_pos hcond']
      exact haccbcard _ _ rfl
    · have hcond' : ¬ (β < sOf b k ∧ β = r) := by
        rintro ⟨h1, h2⟩
        exact hcond ⟨h2, h2 ▸ h1⟩
      rw [if_neg hcond, if_neg hcond']
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact hab.2.1

theorem copKey0_card (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hde : d ≠ 0) :
    Nat.card (Set.range (copKeyOf0 b d M R k r)) =
      M * (k + 1) +
        (if r < sOf b k then 2 else 0) := by
  classical
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hM0 : 0 < M := by omega
  have hslt : sOf b k < k := by
    rw [show sOf b k = k / b from rfl, Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)]
    have h2 : k * 1 < k * b := Nat.mul_lt_mul_of_pos_left (by omega) hkpos
    simpa using h2
  have hset : Set.range (copKeyOf0 b d M R k r) =
      ⋃ β < k, ↑(layerKeys0 b M R k r β) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨N, rfl⟩
      refine ⟨N % k, Nat.mod_lt _ hkpos, ?_⟩
      have hxs : xsOfDE b d 0 M (N / k) = (0, 0, 0) ∨
          ((xsOfDE b d 0 M (N / k)).1 = 1 ∧ (xsOfDE b d 0 M (N / k)).2.1 < 2 ∧ (xsOfDE b d 0 M (N / k)).2.2 < M) := by
        by_cases hq0 : N / k = 0
        · left
          rw [hq0]
          exact xsOfDE_zero b d 0 M
        · right
          refine ⟨by simp [xsOfDE, hq0], ?_, ?_⟩
          · have h2 : (xsOfDE b d 0 M (N / k)).2.1 =
                (if (N / k) % b = d then 1 else 0) := by simp [xsOfDE, hq0]
            rw [h2]
            by_cases h3 : (N / k) % b = d <;> simp [h3]
          · have h2 : (xsOfDE b d 0 M (N / k)).2.2 = occDE b d 0 (N / k) % M := by simp [xsOfDE, hq0]
            rw [h2]
            exact Nat.mod_lt _ hM0
      by_cases hh : isFull0 b k (N % k)
      · rw [mem_layerKeys_fullDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh]
        have h1 : (N % k) = sOf b k := hh
        simp only [copKeyOf0, copKey0, h1, ↓reduceIte, xsOfDE_cnt_eq, xsOfDE_last_eq]
        rcases hxs with hx | ⟨hs, hk2, hcM⟩
        · rw [hx]
          simp
          exact hM0
        · simp [hs, hcM, hk2]
      · by_cases hcond : (N % k) = r ∧ r < sOf b k
        · rw [mem_layerKeys_accDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond]
          have hnot1 : ¬ ((N % k) = sOf b k) := hh
          have hrneq : ¬ (r = sOf b k) := by omega
          simp [copKeyOf0, copKey0, hnot1, hcond, hrneq]
          by_cases hacc : accBit R r (N % k) (xsOfDE b d 0 M (N / k)) = 1
          · right
            have hcntR : (if (xsOfDE b d 0 M (N / k)).1 = 0 then 0 else (xsOfDE b d 0 M (N / k)).2.2) = R := by
              by_contra hc
              simp [accBit, hc] at hacc
            have hmid : (N % k) < sOf b k := by rw [hcond.1]; exact hcond.2
            have hkmp2 : (if (xsOfDE b d 0 M (N / k)).1 = 0 then 0 else (xsOfDE b d 0 M (N / k)).2.1) < 2 := by
              rcases hxs with hx | ⟨hs1, hk2, -⟩
              · rw [hx]; norm_num
              · have hne : ¬ (xsOfDE b d 0 M (N / k)).1 = 0 := by omega
                simp only [hne, ↓reduceIte]
                exact hk2
            have heff : effCnt0 b M k (N % k) (xsOfDE b d 0 M (N / k)) =
                (R + (if (xsOfDE b d 0 M (N / k)).1 = 0 then 0 else (xsOfDE b d 0 M (N / k)).2.1)) % M := by
              have hcntR' : (xsOfDE b d 0 M (N / k)).2.2 = R := by
                rw [← xsOfDE_cnt_eq]; exact hcntR
              simp [effCnt0_xsOfDE, hmid, hcntR', xsOfDE_last_eq]
            have heffr : effCnt0 b M k r (xsOfDE b d 0 M (N / k)) =
                (R + (if (xsOfDE b d 0 M (N / k)).1 = 0 then 0 else (xsOfDE b d 0 M (N / k)).2.1)) % M :=
              hcond.1 ▸ heff
            have haccr : accBit R r r (xsOfDE b d 0 M (N / k)) = 1 := hcond.1 ▸ hacc
            by_cases hk0 : (if (xsOfDE b d 0 M (N / k)).1 = 0 then 0 else (xsOfDE b d 0 M (N / k)).2.1) = 0
            · refine ⟨haccr, Or.inl ?_⟩
              rw [heffr, hk0]
              simp [hR, Nat.mod_eq_of_lt hR]
            · have hk1 : (if (xsOfDE b d 0 M (N / k)).1 = 0 then 0 else (xsOfDE b d 0 M (N / k)).2.1) = 1 := by omega
              refine ⟨haccr, Or.inr ?_⟩
              rw [heffr, hk1]
          · left
            have hacc0 : accBit R r (N % k) (xsOfDE b d 0 M (N / k)) = 0 := by
              rcases Nat.eq_zero_or_pos (accBit R r (N % k) (xsOfDE b d 0 M (N / k))) with h | h
              · exact h
              · by_cases h1 : accBit R r (N % k) (xsOfDE b d 0 M (N / k)) = 1
                · exact absurd h1 hacc
                · have hle : accBit R r (N % k) (xsOfDE b d 0 M (N / k)) ≤ 1 := by
                    simp [accBit]
                    split_ifs <;> omega
                  omega
            exact ⟨hcond.1 ▸ hacc0, Nat.mod_lt _ hM0⟩
        · rw [mem_layerKeys_elseDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond]
          have hnot1 : ¬ ((N % k) = sOf b k) := hh
          simp [copKeyOf0, copKey0, hnot1, hcond, Nat.mod_lt _ hM0]
          exact Nat.mod_lt _ hM0
    · rintro ⟨β, hβ, hy⟩
      by_cases hh : isFull0 b k β
      · rw [mem_layerKeys_fullDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh] at hy
        obtain ⟨hy1, h0, h1, h2⟩ := hy
        obtain ⟨N, hN⟩ := copKey0_reachable b d M R k r β hb hd1 hd hde hM hR hk hr hβ (1, y.2.2.1, y.2.1)
          (Or.inr ⟨rfl, h2, h1⟩)
        refine ⟨N, ?_⟩
        simp only [copKeyOf0]
        rw [hN]
        obtain ⟨y1, y2, y3, y4⟩ := y
        simp only [Prod.fst, Prod.snd] at h0 h1 h2 hy1 ⊢
        have h1c : β = sOf b k := hh
        simp [copKey0, h1c, h0, hy1]
      · by_cases hcond : β = r ∧ r < sOf b k
        · rw [mem_layerKeys_accDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond] at hy
          have hnot1 : ¬ (β = sOf b k) := hh
          have hmid : β < sOf b k := by rw [hcond.1]; exact hcond.2
          rcases hy with ⟨hy1, ⟨hc0, heM, hd0⟩ | ⟨hc1, heq, hd0⟩⟩
          · by_cases heR : y.2.1 = R
            · obtain ⟨N, hN⟩ := copKey0_reachable b d M R k r β hb hd1 hd hde hM hR hk hr hβ
                (1, 1, (R + M - 1) % M)
                (Or.inr ⟨rfl, by norm_num, Nat.mod_lt _ hM0⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf0]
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
              have hrneq : ¬ (r = sOf b k) := by omega
              simp [copKey0, hnot1, hcond, hrneq, effCnt0, accBit, hmid, hcnt, heR]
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
            · obtain ⟨N, hN⟩ := copKey0_reachable b d M R k r β hb hd1 hd hde hM hR hk hr hβ (1, 0, y.2.1)
                (Or.inr ⟨rfl, by norm_num, heM⟩)
              refine ⟨N, ?_⟩
              simp only [copKeyOf0]
              rw [hN]
              have hrneq : ¬ (r = sOf b k) := by omega
              simp [copKey0, hnot1, hcond, hrneq, effCnt0, accBit, hmid, heR]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
              rw [hd0, hc0, hy1, hcond.1]
              simp [effCnt0, hmid, Nat.mod_eq_of_lt heM]
          · obtain ⟨N, hN⟩ := copKey0_reachable b d M R k r β hb hd1 hd hde hM hR hk hr hβ (1, 0, R)
              (Or.inr ⟨rfl, by norm_num, hR⟩)
            rcases heq with heq | heq
            · refine ⟨N, ?_⟩
              simp only [copKeyOf0]
              rw [hN]
              have hrneq : ¬ (r = sOf b k) := by omega
              simp [copKey0, hnot1, hcond, hrneq, effCnt0, accBit, hmid, heq]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
              simp [effCnt0, hmid, Nat.mod_eq_of_lt hR]
            · obtain ⟨N2, hN2⟩ := copKey0_reachable b d M R k r β hb hd1 hd hde hM hR hk hr hβ (1, 1, R)
                (Or.inr ⟨rfl, by norm_num, hR⟩)
              refine ⟨N2, ?_⟩
              simp only [copKeyOf0]
              rw [hN2]
              have hrneq : ¬ (r = sOf b k) := by omega
              simp [copKey0, hnot1, hcond, hrneq, effCnt0, accBit, hmid, heq]
              obtain ⟨a, b, c, dd⟩ := y
              simp only [Prod.fst, Prod.snd] at hc1 heq hd0 hy1 ⊢
              rw [hd0, hc1, heq, hy1, hcond.1]
        · rw [mem_layerKeys_elseDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond] at hy
          obtain ⟨hy1, hc0, heM, hd0⟩ := hy
          obtain ⟨N, hN⟩ := copKey0_reachable b d M R k r β hb hd1 hd hde hM hR hk hr hβ (1, 0, y.2.1)
            (Or.inr ⟨rfl, by norm_num, heM⟩)
          refine ⟨N, ?_⟩
          simp only [copKeyOf0]
          rw [hN]
          have hnot1 : ¬ (β = sOf b k) := hh
          simp [copKey0, hnot1, hcond, effCnt0]
          obtain ⟨a, b, c, dd⟩ := y
          simp only [Prod.fst, Prod.snd] at hc0 heM hd0 hy1 ⊢
          rw [hd0, hc0, hy1]
          simp [effCnt0, Nat.mod_eq_of_lt heM]
  rw [hset]
  have hU : (⋃ β < k, (layerKeys0 b M R k r β : Set (ℕ × ℕ × ℕ × ℕ))) =
      (((Finset.range k).biUnion (layerKeys0 b M R k r)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext y
    simp [Finset.mem_biUnion]
  rw [hU]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : ∀ β ∈ Finset.range k, ∀ β' ∈ Finset.range k, β ≠ β' →
      Disjoint (layerKeys0 b M R k r β) (layerKeys0 b M R k r β') := by
    intro β _ β' _ hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1y : y.1 = β := by
      by_cases hh : isFull0 b k β
      · exact ((mem_layerKeys_fullDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh).1 hy).1
      · by_cases hcond : β = r ∧ r < sOf b k
        · exact ((mem_layerKeys_accDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy).1
        · exact ((mem_layerKeys_elseDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy).1
    have h2y : y.1 = β' := by
      by_cases hh : isFull0 b k β'
      · exact ((mem_layerKeys_fullDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh).1 hy').1
      · by_cases hcond : β' = r ∧ r < sOf b k
        · exact ((mem_layerKeys_accDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy').1
        · exact ((mem_layerKeys_elseDE0 (b := b) (d := d) (M := M) (R := R) (k := k) (r := r) hh hcond).1 hy').1
    exact hne (h1y.symm.trans h2y)
  rw [Finset.card_biUnion hdisj]
  have hsum : ∑ β ∈ Finset.range k, (layerKeys0 b M R k r β).card =
      ∑ β ∈ Finset.range k, (if β = sOf b k then 2 * M
        else if β < sOf b k ∧ β = r then M + 2 else M) := by
    apply Finset.sum_congr rfl
    intro β hβmem
    have hβlt : β < k := Finset.mem_range.1 hβmem
    exact layerKeys0_card' b M R k r β hb hM hR hk hr hβlt
  rw [hsum]
  classical
  have hcardβ : ∀ β : ℕ, (if β = sOf b k then 2 * M
      else if β < sOf b k ∧ β = r then M + 2 else M) =
      M + (if isFull0 b k β then M else 0) +
        (if β = r ∧ r < sOf b k ∧ ¬isFull0 b k β then 2 else 0) := by
    intro β
    classical
    by_cases hfull : isFull0 b k β
    · have hf : β = sOf b k := hfull
      rw [if_pos hf, if_pos hfull]
      have haccneg : ¬ (β = r ∧ r < sOf b k ∧ ¬isFull0 b k β) :=
        fun h => h.2.2 hfull
      rw [if_neg haccneg]; ring
    · have hf : ¬ (β = sOf b k) := hfull
      rw [if_neg hf, if_neg hfull]
      by_cases hcond : β = r ∧ r < sOf b k
      · have hmid : β < sOf b k ∧ β = r := by
          rw [hcond.1]; exact ⟨hcond.2, rfl⟩
        rw [if_pos hmid]
        have haccpos : β = r ∧ r < sOf b k ∧ ¬isFull0 b k β :=
          ⟨hcond.1, hcond.2, hfull⟩
        rw [if_pos haccpos]
      · have hmid : ¬ (β < sOf b k ∧ β = r) := by
          rintro ⟨h1, h2⟩
          exact hcond ⟨h2, h2 ▸ h1⟩
        rw [if_neg hmid]
        have haccneg : ¬ (β = r ∧ r < sOf b k ∧ ¬isFull0 b k β) :=
          fun h => hcond ⟨h.1, h.2.1⟩
        rw [if_neg haccneg]; ring
  rw [Finset.sum_congr rfl (fun β _ => hcardβ β), Finset.sum_add_distrib, Finset.sum_add_distrib]
  classical
  have hfullsum : ∑ β ∈ Finset.range k, (if isFull0 b k β then M else 0) = M := by
    have hsmem : sOf b k ∈ Finset.range k := Finset.mem_range.2 hslt
    have hsplit : ∀ β ∈ (Finset.range k).erase (sOf b k),
        (if isFull0 b k β then M else 0) = 0 := by
      intro β hβ
      simp only [Finset.mem_erase] at hβ
      obtain ⟨hβ1, -⟩ := hβ
      rw [if_neg]
      intro h
      exact hβ1 h
    rw [← Finset.add_sum_erase _ _ hsmem]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
    simp only [smul_eq_mul, mul_zero, add_zero]
    have hf1 : (if isFull0 b k (sOf b k) then M else 0) = M := if_pos rfl
    rw [hf1]
  have haccsum : ∑ β ∈ Finset.range k,
      (if β = r ∧ r < sOf b k ∧ ¬isFull0 b k β then 2 else 0) =
      (if r < sOf b k then 2 else 0) := by
    by_cases hmid : r < sOf b k
    · rw [if_pos hmid]
      have hrmem : r ∈ Finset.range k := Finset.mem_range.2 hr
      have hnotfullr : ¬isFull0 b k r := by
        intro h
        have hr2 : r = sOf b k := h
        omega
      rw [← Finset.add_sum_erase _ _ hrmem]
      have hsplit : ∀ β ∈ (Finset.range k).erase r,
          (if β = r ∧ r < sOf b k ∧ ¬isFull0 b k β then 2 else 0) = 0 := by
        intro β hβ
        simp only [Finset.mem_erase] at hβ
        rw [if_neg (by omega : ¬ (β = r ∧ r < sOf b k ∧ ¬isFull0 b k β))]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const]
      simp [hmid, hnotfullr]
    · rw [if_neg hmid]
      apply Finset.sum_eq_zero
      intro β _
      rw [if_neg (by omega : ¬ (β = r ∧ r < sOf b k ∧ ¬isFull0 b k β))]
  rw [hfullsum, haccsum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- Theorem 4' (`e = 0` case): `sc (LDE ... k r) = M*(k+1) + 2·[r<s]`. -/
theorem sc_coprime0 (b d M R k r : ℕ) (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hd : d < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b) (hr : r < k) (hde : d ≠ 0) :
    sc (LDE b d 0 M R k r) = M * (k + 1) +
      (if r < sOf b k then 2 else 0) := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  rw [sc_eq_card_qDE b d 0 M R k r (by omega) hkpos hr]
  rw [← copKey0_card b d M R k r hb hd1 hd hM hR hk hr hde]
  have hbij : Function.Bijective (fun S : Set.range (qDE b d 0 M R k r) =>
      (⟨copKeyOf0 b d M R k r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ :
        Set.range (copKeyOf0 b d M R k r))) := by
    constructor
    · intro S₁ S₂ hEq
      have hEq1 : copKeyOf0 b d M R k r (Classical.choose S₁.2) =
          copKeyOf0 b d M R k r (Classical.choose S₂.2) := by
        have h1 := congrArg Subtype.val hEq
        exact h1
      have hsuff := copKey0_suff b d M R k r hb hd1 hd hM hR hk hr hde (Classical.choose S₁.2)
        (Classical.choose S₂.2) hEq1
      have hspec₁ := Classical.choose_spec S₁.2
      have hspec₂ := Classical.choose_spec S₂.2
      apply Subtype.ext
      rw [← hspec₁, ← hspec₂]
      exact hsuff
    · intro T
      obtain ⟨y, hy⟩ := T
      obtain ⟨N, hN⟩ := hy
      have hmemN : qDE b d 0 M R k r N ∈ Set.range (qDE b d 0 M R k r) := ⟨N, rfl⟩
      refine ⟨⟨qDE b d 0 M R k r N, hmemN⟩, ?_⟩
      apply Subtype.ext
      have hspec := Classical.choose_spec hmemN
      have hEq : qDE b d 0 M R k r N = qDE b d 0 M R k r (Classical.choose hmemN) := hspec.symm
      have hnecc := copKey0_necc b d M R k r hb hd1 hd hM hR hk hr hde N (Classical.choose hmemN) hEq
      have hgoal : copKeyOf0 b d M R k r (Classical.choose hmemN) = y := by
        rw [← hN]
        exact hnecc.symm
      exact hgoal
  exact Nat.card_congr (Equiv.ofBijective _ hbij)


end DE
