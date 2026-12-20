import Proofs.ConjAW_Defs
import Proofs.ConjAW_LemmaP

namespace ConjAW

open Finset

/-- Closed-form lower bound `Rlo` for the first-half columns (`k<A`): for the `v=2` branch `max(j, 2j-(A-k))`; for the `v=0` branch `max(0, j-k)=j-k`. -/
def RloHalf (A k j : ℕ) : ℕ :=
  if vK A k = 2 then max j (2 * j - (A - k)) else j - k

/-- Closed-form upper bound `Rhi` for the first-half columns: for the `v=2` branch `min(2j, j+k)`; for the `v=0` branch `min(j, Q_k)`. -/
def RhiHalf (A k j : ℕ) : ℕ :=
  if vK A k = 2 then min (2 * j) (j + k) else min j (Qk A k)

/-- Closed-form lower bound `Clo` for the first-half columns: for the `v=2` branch `min(max(0,2j-(lo+1)), Q-(L-j))`;
for the `v=0` branch `max(min(j,lo), Q-2(L-j))` (truncated subtraction agrees with `max(0,·)`). -/
def CloHalf (A k j : ℕ) : ℕ :=
  if vK A k = 2 then min (2 * j - (loK A k + 1)) (Qk A k - (Lvec A k - j))
  else max (min j (loK A k)) (Qk A k - 2 * (Lvec A k - j))

/-- Closed-form upper bound `Chi` for the first-half columns: for the `v=2` branch `min(max(j,2j-lo), Q)`;
for the `v=0` branch `max(min(2j,lo+1), Q-(L-j))`. -/
def ChiHalf (A k j : ℕ) : ℕ :=
  if vK A k = 2 then min (max j (2 * j - loK A k)) (Qk A k)
  else max (min (2 * j) (loK A k + 1)) (Qk A k - (Lvec A k - j))

/-- Mirror column index `k* = N-k`, with `N=2A-1`. -/
def kMir (A k : ℕ) : ℕ := 2 * A - 1 - k

/-- Lower bound `Rlo` for the second-half columns: when `k≥A`, `Rlo_j = 2j - Q' + Clo'_{L-j}` (with `Q'=Q_{k*}`). -/
def Rlo (A k j : ℕ) : ℕ :=
  if k < A then RloHalf A k j
  else 2 * j + CloHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k)

/-- Upper bound `Rhi` for the second-half columns: `Rhi_j = 2j - Q' + Chi'_{L-j}`. -/
def Rhi (A k j : ℕ) : ℕ :=
  if k < A then RhiHalf A k j
  else 2 * j + ChiHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k)

/-- Lower bound `Clo` for the second-half columns: `Clo_j = 2j - Q' + Rlo'_{L-j}`. -/
def Clo (A k j : ℕ) : ℕ :=
  if k < A then CloHalf A k j
  else 2 * j + RloHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k)

/-- Upper bound `Chi` for the second-half columns: `Chi_j = 2j - Q' + Rhi'_{L-j}`. -/
def Chi (A k j : ℕ) : ℕ :=
  if k < A then ChiHalf A k j
  else 2 * j + RhiHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k)

/-- Membership in the R box: the total is `Q_k`, and every prefix lies in `[Rlo_j, Rhi_j]` (entries at most 2 are supplied separately by the masks/structure). -/
def InBoxR {w : ℕ} (A k : ℕ) (s : Fin w → ℕ) : Prop :=
  pref s w = Qk A k ∧ ∀ j ≤ w, Rlo A k j ≤ pref s j ∧ pref s j ≤ Rhi A k j

/-- Membership in the C box: the total is `Q_k`, and every prefix lies in `[Clo_j, Chi_j]`. -/
def InBoxC {w : ℕ} (A k : ℕ) (s : Fin w → ℕ) : Prop :=
  pref s w = Qk A k ∧ ∀ j ≤ w, Clo A k j ≤ pref s j ∧ pref s j ≤ Chi A k j

theorem vK_eq_zero {A k : ℕ} (h : (k + A) % 2 ≠ 1) : vK A k = 0 := by
  unfold vK; rw [if_neg h]

theorem vK_eq_two {A k : ℕ} (h : (k + A) % 2 = 1) : vK A k = 2 := by
  unfold vK; rw [if_pos h]

theorem RloHalf_of_v0 {A k : ℕ} (h : vK A k = 0) (j : ℕ) :
    RloHalf A k j = j - k := by
  unfold RloHalf; rw [if_neg (by omega)]

theorem RloHalf_of_v2 {A k : ℕ} (h : vK A k = 2) (j : ℕ) :
    RloHalf A k j = max j (2 * j - (A - k)) := by
  unfold RloHalf; rw [if_pos h]

theorem RhiHalf_of_v0 {A k : ℕ} (h : vK A k = 0) (j : ℕ) :
    RhiHalf A k j = min j (Qk A k) := by
  unfold RhiHalf; rw [if_neg (by omega)]

theorem RhiHalf_of_v2 {A k : ℕ} (h : vK A k = 2) (j : ℕ) :
    RhiHalf A k j = min (2 * j) (j + k) := by
  unfold RhiHalf; rw [if_pos h]

theorem CloHalf_of_v0 {A k : ℕ} (h : vK A k = 0) (j : ℕ) :
    CloHalf A k j = max (min j (loK A k)) (Qk A k - 2 * (Lvec A k - j)) := by
  unfold CloHalf; rw [if_neg (by omega)]

theorem CloHalf_of_v2 {A k : ℕ} (h : vK A k = 2) (j : ℕ) :
    CloHalf A k j = min (2 * j - (loK A k + 1)) (Qk A k - (Lvec A k - j)) := by
  unfold CloHalf; rw [if_pos h]

theorem ChiHalf_of_v0 {A k : ℕ} (h : vK A k = 0) (j : ℕ) :
    ChiHalf A k j = max (min (2 * j) (loK A k + 1)) (Qk A k - (Lvec A k - j)) := by
  unfold ChiHalf; rw [if_neg (by omega)]

theorem ChiHalf_of_v2 {A k : ℕ} (h : vK A k = 2) (j : ℕ) :
    ChiHalf A k j = min (max j (2 * j - loK A k)) (Qk A k) := by
  unfold ChiHalf; rw [if_pos h]

/-- Total degree of an R1a column: when `k<A-1` and `k+A` is even, `Q_k = A-k+1` (that is, `2lo+1`). -/
theorem Qk_R1a {A k : ℕ} (hA : 1 ≤ A) (hk : k < A - 1) (hp : (k + A) % 2 ≠ 1) :
    Qk A k = A - k + 1 := by
  have hkA : k < A := by omega
  have hv : vK A k = 0 := vK_eq_zero hp
  have hL : Lvec A k = A + 1 := by
    rw [Lvec_lt hkA, if_pos (by omega)]
  have hn : nK A k = k + 1 := nK_lt hA hkA
  unfold Qk
  rw [hv, hL, hn]
  omega

/-- Total degree of an R1b column: when `k<A-1` and `k+A` is odd, `Q_k = A+k`. -/
theorem Qk_R1b {A k : ℕ} (hA : 1 ≤ A) (hk : k < A - 1) (hp : (k + A) % 2 = 1) :
    Qk A k = A + k := by
  have hkA : k < A := by omega
  have hv : vK A k = 2 := vK_eq_two hp
  have hL : Lvec A k = A := by
    rw [Lvec_lt hkA, if_neg (by omega)]
  have hn : nK A k = k + 1 := nK_lt hA hkA
  unfold Qk
  rw [hv, hL, hn]
  omega

/-- Total degree of an R2 column: `Q_{A-1} = 2A-1`. -/
theorem Qk_R2 {A : ℕ} (hA : 2 ≤ A) : Qk A (A - 1) = 2 * A - 1 := by
  have hL : Lvec A (A - 1) = A := by
    rw [Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
  have hn : nK A (A - 1) = A := by
    have h := nK_lt (by omega : 1 ≤ A) (show A - 1 < A by omega)
    rwa [show A - 1 + 1 = A by omega] at h
  have hv : vK A (A - 1) = 2 := vK_eq_two (by omega)
  unfold Qk
  rw [hv, hL, hn]
  omega

/-- Total degree of an R3 column: `Q_A = 1`. -/
theorem Qk_R3 {A : ℕ} (hA : 1 ≤ A) : Qk A A = 1 := by
  have hv : vK A A = 0 := vK_eq_zero (by omega)
  unfold Qk
  rw [hv, Lvec_self, nK_self hA]
  omega

/-- Total degree of an R4a column: when `k>A`, `k+A` is odd and `k≤2A-1`, `Q_k = 3A-k`. -/
theorem Qk_R4a {A k : ℕ} (hA : 1 ≤ A) (hk : A < k) (hk2 : k ≤ 2 * A - 1)
    (hp : (k + A) % 2 = 1) : Qk A k = 3 * A - k := by
  have hv : vK A k = 2 := vK_eq_two hp
  have hL : Lvec A k = A + 1 := by
    rw [Lvec_gt hk, if_pos (by omega)]
  have hn : nK A k = 2 * A - k := nK_gt hk
  unfold Qk
  rw [hv, hL, hn]
  omega

/-- Total degree of an R4b column: when `k>A`, `k+A` is even and `k≤2A-1`, `Q_k = k-A+1`. -/
theorem Qk_R4b {A k : ℕ} (hA : 1 ≤ A) (hk : A < k) (hk2 : k ≤ 2 * A - 1)
    (hp : (k + A) % 2 ≠ 1) : Qk A k = k - A + 1 := by
  have hv : vK A k = 0 := vK_eq_zero hp
  have hL : Lvec A k = A := by
    rw [Lvec_gt hk, if_neg (by omega)]
  have hn : nK A k = 2 * A - k := nK_gt hk
  unfold Qk
  rw [hv, hL, hn]
  omega

/-- Prefix-sum bound: when every entry is at most 2, `P_m ≤2m`. -/
theorem pref_le_two_mul {w : ℕ} {s : Fin w → ℕ} (hs : ∀ i, s i ≤ 2)
    {m : ℕ} (hm : m ≤ w) : pref s m ≤ 2 * m := by
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin w)),
      (if i.val < m then s i else 0) ≤ (if i.val < m then (2 : ℕ) else 0) := by
    intro i _
    by_cases hi : i.val < m
    · rw [if_pos hi, if_pos hi]; exact hs i
    · rw [if_neg hi, if_neg hi]
  unfold pref
  calc (∑ i, if i.val < m then s i else 0)
      ≤ ∑ i, if i.val < m then (2 : ℕ) else 0 := Finset.sum_le_sum hle
    _ = 2 * m := sum_ite_lt_two hm

/-- Suffix-sum bound: `P_w ≤ P_m + 2(w-m)` (every entry at most 2). -/
theorem pref_add_le {w : ℕ} {s : Fin w → ℕ} (hs : ∀ i, s i ≤ 2)
    {m : ℕ} (hm : m ≤ w) : pref s w ≤ pref s m + 2 * (w - m) := by
  have hsplit : pref s w = pref s m + (∑ i : Fin w, if m ≤ i.val then s i else 0) := by
    rw [pref_full]
    unfold pref
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < m
    · rw [if_pos hi, if_neg (by omega : ¬ m ≤ i.val), Nat.add_zero]
    · rw [if_neg hi, if_pos (by omega : m ≤ i.val), Nat.zero_add]
  have hle2 : (∑ i : Fin w, if m ≤ i.val then s i else 0)
      ≤ (∑ i : Fin w, if m ≤ i.val then (2 : ℕ) else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : m ≤ i.val
    · rw [if_pos hi, if_pos hi]; exact hs i
    · rw [if_neg hi, if_neg hi]
  have hpt : ∀ i : Fin w,
      (if i.val < m then (2 : ℕ) else 0) + (if m ≤ i.val then (2 : ℕ) else 0) = 2 := by
    intro i
    by_cases hi : i.val < m
    · rw [if_pos hi, if_neg (by omega : ¬ m ≤ i.val)]
    · rw [if_neg hi, if_pos (by omega : m ≤ i.val)]
  have e1 : (∑ i : Fin w, ((if i.val < m then (2 : ℕ) else 0) +
      (if m ≤ i.val then (2 : ℕ) else 0))) = 2 * w := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib] at e1
  have e2 : (∑ i : Fin w, if i.val < m then (2 : ℕ) else 0) = 2 * m := sum_ite_lt_two hm
  rw [hsplit]
  omega

/-- If every prefix satisfies `P_j=j`, then every entry equals 1. -/
theorem eq_one_of_pref_eq_self {w : ℕ} {s : Fin w → ℕ}
    (h : ∀ j ≤ w, pref s j = j) (i : Fin w) : s i = 1 := by
  have h1 := h i.val (Nat.le_of_lt i.isLt)
  have h2 := h (i.val + 1) (by have hh := i.isLt; omega)
  have hs : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  omega

/-- The Lemma P identity for `t=0` also holds at `j=0`: `P_0(s)+P_1(s)+bit(u_0)=2`. -/
theorem lemmaP_t0_all {v : ℕ} (hv : 0 < v) {s : Fin (v + 1) → ℕ} {tau : Fin v → ℕ}
    {u : Fin (v + 1) → Bool} (h : realisedMask (t := 0) s tau u) :
    pref s 1 + bit (u ⟨0, by omega⟩) = 2 := by
  have hr := h.2.2.1 ⟨0, by omega⟩
  have hlow : ¬ lowIn v 0 (⟨0, by omega⟩ : Fin (v + 1)).val := by
    unfold lowIn; simp
  have hup : upIn v 0 (⟨0, by omega⟩ : Fin (v + 1)).val := by
    unfold upIn
    simp only [Nat.zero_add]
    omega
  rw [if_neg hlow, if_pos hup] at hr
  have hsi : s ⟨0, by omega⟩ ≤ 2 := h.1 ⟨0, by omega⟩
  have hp1 : pref s 1 = s ⟨0, by omega⟩ := pref_one s (by omega)
  rw [hp1]
  simp only [zero_add] at hr
  omega

/-- The dagger dual: `s†_i = 2 - s_{L-1-i}`. -/
def dagger {n : ℕ} (s : Fin n → ℕ) : Fin n → ℕ :=
  fun i => 2 - s ⟨n - 1 - i.val, by have h := i.isLt; omega⟩

theorem dagger_apply {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    dagger s i = 2 - s ⟨n - 1 - i.val, by have h := i.isLt; omega⟩ := rfl

/-- The dagger prefix identity (additive form): `P_j(s†) + P_L(s) = 2j + P_{L-j}(s)` (entries at most 2). -/
theorem pref_dagger_add {n : ℕ} {s : Fin n → ℕ} (hs : ∀ i, s i ≤ 2) {j : ℕ} (hj : j ≤ n) :
    pref (dagger s) j + pref s n = 2 * j + pref s (n - j) := by
  have aux : ∀ j, j ≤ n → pref (dagger s) j + pref s n = 2 * j + pref s (n - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [pref_zero]
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hjn : j < n := by omega
      have h1 : pref (dagger s) (j + 1) = pref (dagger s) j + dagger s ⟨j, hjn⟩ :=
        pref_succ (dagger s) hjn
      have h2 : pref s (n - j) = pref s (n - j - 1) + s ⟨n - j - 1, by omega⟩ := by
        have hh := pref_succ s (show n - j - 1 < n by omega)
        rwa [show n - j - 1 + 1 = n - j by omega] at hh
      have hd : dagger s ⟨j, hjn⟩ = 2 - s ⟨n - j - 1, by omega⟩ := by
        have e : (⟨n - 1 - (⟨j, hjn⟩ : Fin n).val, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        exact congrArg (fun x => 2 - s x) e
      rw [hd] at h1
      have hsi : s ⟨n - j - 1, by omega⟩ ≤ 2 := hs ⟨n - j - 1, by omega⟩
      have e2 : n - (j + 1) = n - j - 1 := by omega
      rw [e2]
      omega
  exact aux j hj

/-- The dagger is an involution (when entries are at most 2). -/
theorem dagger_dagger {n : ℕ} {s : Fin n → ℕ} (hs : ∀ i, s i ≤ 2) :
    dagger (dagger s) = s := by
  funext i
  show 2 - (2 - s ⟨n - 1 - (n - 1 - i.val), by have h := i.isLt; omega⟩) = s i
  have e : (⟨n - 1 - (n - 1 - i.val), by have h := i.isLt; omega⟩ : Fin n) = i :=
    Fin.ext (by have h := i.isLt; simp; omega)
  rw [e]
  have hsi := hs i
  omega

/-- The total of the dagger: `P_w(s†) = 2w - P_w(s)`. -/
theorem pref_dagger_total {n : ℕ} {s : Fin n → ℕ} (hs : ∀ i, s i ≤ 2) :
    pref (dagger s) n = 2 * n - pref s n := by
  have h := pref_dagger_add hs (j := n) (le_refl n)
  simp [pref_zero] at h
  omega

/-- Column height `HB` of the B letter: for `k≤A` it equals the S-column height, and afterwards it is `L_{k-2}`. -/
def HB (A k : ℕ) : ℕ :=
  if k ≤ A then Lvec A k else Lvec A (k - 2)

/-- Carry `tB` of the B letter: 1 at the central step `A`, and otherwise the same as the corresponding S step. -/
def tB (A k : ℕ) : ℕ :=
  if k = A then 1 else if k < A then tK A k else tK A (k - 2)

/-- The specification triple `TB_k` of the B letter. -/
def TBspec (A k : ℕ) : ℕ × ℕ × ℕ := (HB A k, HB A (k + 1), tB A k)

/-- (HBox-B), left part: when `k<A`, `TB_k = TS_k` verbatim. -/
theorem TBspec_lt {A k : ℕ} (hk : k < A) : TBspec A k = spec A k := by
  unfold TBspec spec HB tB
  rw [if_pos (by omega : k ≤ A), if_pos (by omega : k + 1 ≤ A),
    if_neg (by omega : ¬ k = A), if_pos hk]

/-- (HBox-B), right part: when `k≥A+2`, `TB_k = TS_{k-2}` verbatim. -/
theorem TBspec_ge {A k : ℕ} (hk : A + 2 ≤ k) : TBspec A k = spec A (k - 2) := by
  unfold TBspec spec HB tB
  rw [if_neg (by omega : ¬ k ≤ A), if_neg (by omega : ¬ k + 1 ≤ A),
    if_neg (by omega : ¬ k = A), if_neg (by omega : ¬ k < A),
    show k + 1 - 2 = k - 2 + 1 by omega]

/-- (HBox-B), the two central steps explicitly: `TB_A=(A,A,1)` and `TB_{A+1}=(A,A,0)`. -/
theorem TBspec_center {A : ℕ} (hA : 1 ≤ A) :
    TBspec A A = (A, A, 1) ∧ TBspec A (A + 1) = (A, A, 0) := by
  have hL1 : Lvec A (A - 1) = A := by
    rw [Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
  have ht1 : tK A (A - 1) = 0 := by
    unfold tK
    rw [show A - 1 + 1 = A by omega, Lvec_self, hL1, if_neg (by omega)]
  constructor
  · unfold TBspec HB tB
    rw [if_pos (le_refl A), if_neg (by omega : ¬ A + 1 ≤ A), if_pos rfl,
      Lvec_self, show A + 1 - 2 = A - 1 by omega, hL1]
  · unfold TBspec HB tB
    rw [if_neg (by omega : ¬ A + 1 ≤ A), if_neg (by omega : ¬ A + 1 + 1 ≤ A),
      if_neg (by omega : ¬ A + 1 = A), if_neg (by omega : ¬ A + 1 < A),
      show A + 1 - 2 = A - 1 by omega, show A + 1 + 1 - 2 = A by omega,
      hL1, Lvec_self, ht1]

/-- Box mirror transport (R←C): when `k≥A`, `s∈Box(C)_{k*}` implies `dagger s∈Box(R)_k`. -/
theorem inBoxR_of_inBoxC_mirror {A k w : ℕ} {s : Fin w → ℕ} (hA : 1 ≤ A)
    (hkA : A ≤ k) (hk : k ≤ 2 * A - 1) (hw : w = Lvec A k) (hsrow : ∀ i, s i ≤ 2)
    (hs : InBoxC A (kMir A k) s) : InBoxR A k (dagger s) := by
  have hkm : kMir A k < A := by unfold kMir; omega
  have hQ : Qk A k + Qk A (kMir A k) = 2 * Lvec A k := Qk_add_symm hA hk
  obtain ⟨htot, hb⟩ := hs
  constructor
  · rw [pref_dagger_total hsrow, htot]
    omega
  · intro j hj
    have hm := hb (Lvec A k - j) (by rw [hw]; omega)
    have hClo : Clo A (kMir A k) (Lvec A k - j)
        = CloHalf A (kMir A k) (Lvec A k - j) := by
      unfold Clo; rw [if_pos hkm]
    have hChi : Chi A (kMir A k) (Lvec A k - j)
        = ChiHalf A (kMir A k) (Lvec A k - j) := by
      unfold Chi; rw [if_pos hkm]
    rw [hClo] at hm
    rw [hChi] at hm
    have hdag := pref_dagger_add hsrow (j := j) (by rw [hw]; omega)
    rw [htot] at hdag
    have hwj : w - j = Lvec A k - j := by rw [hw]
    rw [hwj] at hdag
    have hRlo : Rlo A k j
        = 2 * j + CloHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k) := by
      unfold Rlo; rw [if_neg (by omega)]
    have hRhi : Rhi A k j
        = 2 * j + ChiHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k) := by
      unfold Rhi; rw [if_neg (by omega)]
    rw [hRlo, hRhi]
    have hLsym : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
    unfold CloHalf at hm
    unfold CloHalf
    unfold ChiHalf at hm
    unfold ChiHalf
    rw [hLsym] at hm ⊢
    split_ifs at hm ⊢ <;> omega

/-- Box mirror transport (C←R): when `k≥A`, `s∈Box(R)_{k*}` implies `dagger s∈Box(C)_k`. -/
theorem inBoxC_of_inBoxR_mirror {A k w : ℕ} {s : Fin w → ℕ} (hA : 1 ≤ A)
    (hkA : A ≤ k) (hk : k ≤ 2 * A - 1) (hw : w = Lvec A k) (hsrow : ∀ i, s i ≤ 2)
    (hs : InBoxR A (kMir A k) s) : InBoxC A k (dagger s) := by
  have hkm : kMir A k < A := by unfold kMir; omega
  have hQ : Qk A k + Qk A (kMir A k) = 2 * Lvec A k := Qk_add_symm hA hk
  obtain ⟨htot, hb⟩ := hs
  constructor
  · rw [pref_dagger_total hsrow, htot]
    omega
  · intro j hj
    have hm := hb (Lvec A k - j) (by rw [hw]; omega)
    have hRlo : Rlo A (kMir A k) (Lvec A k - j)
        = RloHalf A (kMir A k) (Lvec A k - j) := by
      unfold Rlo; rw [if_pos hkm]
    have hRhi : Rhi A (kMir A k) (Lvec A k - j)
        = RhiHalf A (kMir A k) (Lvec A k - j) := by
      unfold Rhi; rw [if_pos hkm]
    rw [hRlo] at hm
    rw [hRhi] at hm
    have hdag := pref_dagger_add hsrow (j := j) (by rw [hw]; omega)
    rw [htot] at hdag
    have hwj : w - j = Lvec A k - j := by rw [hw]
    rw [hwj] at hdag
    have hClo2 : Clo A k j
        = 2 * j + RloHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k) := by
      unfold Clo; rw [if_neg (by omega)]
    have hChi2 : Chi A k j
        = 2 * j + RhiHalf A (kMir A k) (Lvec A k - j) - Qk A (kMir A k) := by
      unfold Chi; rw [if_neg (by omega)]
    rw [hClo2, hChi2]
    unfold RloHalf RhiHalf at hm ⊢
    split_ifs at hm ⊢ <;> omega

/-- `sigma(k,S)`: the block `[lo,hi)` takes the value `v`, the entries outside the block take 1, and the exceptional position `a=lo+(jmax-S)` takes 1. -/
def sigma {A : ℕ} (k S : ℕ) : Fin (Lvec A k) → ℕ :=
  fun i =>
    let lo := loK A k
    let hi := hiK A k
    let a := lo + (min k (A - 1) - S)
    if i.val < lo then 1
    else if i.val < hi then (if i.val = a then 1 else vK A k)
    else 1

/-- Prefixes of sigma (for `j≤lo`): an all-ones prefix, giving `j`. -/
theorem sigma_pref_le_lo {A k S : ℕ} {j : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1)
    (hj : j ≤ loK A k) :
    pref (sigma (A := A) k S) j = j := by
  unfold pref
  have hpt : ∀ i : Fin (Lvec A k),
      (if i.val < j then sigma (A := A) k S i else 0) =
        (if i.val < j then (1 : ℕ) else 0) := by
    intro i
    by_cases hi : i.val < j
    · rw [if_pos hi, if_pos hi]
      have hlt : i.val < loK A k := by omega
      show sigma (A := A) k S i = 1
      simp [sigma, hlt]
    · rw [if_neg hi, if_neg hi]
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  have hL : j ≤ Lvec A k := by
    have h2 : 2 * loK A k + nK A k = Lvec A k := two_loK_add_nK hA hk
    omega
  have hs := sum_ite_lt_two (w := Lvec A k) (j := j) hL
  have hs1 : (∑ i : Fin (Lvec A k), if i.val < j then (1 : ℕ) else 0) = j := by
    have hpt2 : ∀ i : Fin (Lvec A k),
        (if i.val < j then (2 : ℕ) else 0) = 2 * (if i.val < j then (1 : ℕ) else 0) := by
      intro i; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i _ => hpt2 i)] at hs
    rw [← Finset.mul_sum] at hs
    omega
  exact hs1

/-- Entry values of sigma (1 outside the block, 1 at the exceptional position inside the block, and `v` elsewhere). -/
theorem sigma_apply {A k S : ℕ} (i : Fin (Lvec A k)) :
    sigma (A := A) k S i =
      if i.val < loK A k then 1
      else if i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then 1 else vK A k)
      else 1 := rfl

theorem count_lt_one {w j : ℕ} (hj : j ≤ w) :
    (∑ i : Fin w, if i.val < j then (1 : ℕ) else 0) = j := by
  have hs := sum_ite_lt_two (w := w) (j := j) hj
  have hpt : ∀ i : Fin w,
      (if i.val < j then (2 : ℕ) else 0) = 2 * (if i.val < j then (1 : ℕ) else 0) := by
    intro i; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum] at hs
  omega

theorem count_ge_one {w j : ℕ} (hj : j ≤ w) :
    (∑ i : Fin w, if j ≤ i.val then (1 : ℕ) else 0) = w - j := by
  have hpt : ∀ i : Fin w,
      (if j ≤ i.val then (1 : ℕ) else 0) + (if i.val < j then (1 : ℕ) else 0) = 1 := by
    intro i
    split_ifs <;> omega
  have hsum : (∑ i : Fin w, ((if j ≤ i.val then (1 : ℕ) else 0) +
      (if i.val < j then (1 : ℕ) else 0))) = w := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp
  rw [Finset.sum_add_distrib, count_lt_one hj] at hsum
  omega

theorem count_block_one {w a b : ℕ} (hab : a ≤ b) (hb : b ≤ w) :
    (∑ i : Fin w, if a ≤ i.val ∧ i.val < b then (1 : ℕ) else 0) = b - a := by
  have hpt : ∀ i : Fin w,
      (if a ≤ i.val ∧ i.val < b then (1 : ℕ) else 0) =
      (if i.val < b then (1 : ℕ) else 0) - (if i.val < a then (1 : ℕ) else 0) := by
    intro i; split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  have hsum : (∑ i : Fin w, ((if i.val < b then (1 : ℕ) else 0) -
      (if i.val < a then (1 : ℕ) else 0))) +
      (∑ i : Fin w, if i.val < a then (1 : ℕ) else 0) =
      (∑ i : Fin w, if i.val < b then (1 : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [count_lt_one hb, count_lt_one (le_trans hab hb)] at hsum
  omega

/-- The total of sigma equals `Q_k` (when `S` is defined). -/
theorem sigma_sum {A k : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1) {S : ℕ}
    (hS : min k (A - 1) - S < nK A k) :
    pref (sigma (A := A) k S) (Lvec A k) = Qk A k := by
  have h2 : 2 * loK A k + nK A k = Lvec A k := two_loK_add_nK hA hk
  have hn1 : 1 ≤ nK A k := by unfold nK; omega
  have hplen := pref_full (sigma (A := A) k S)
  rw [hplen]
  have hpt : ∀ i : Fin (Lvec A k), sigma (A := A) k S i =
      (if i.val < loK A k then 1 else 0) +
      (if loK A k ≤ i.val ∧ i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then 1 else vK A k) else 0) +
      (if hiK A k ≤ i.val then 1 else 0) := by
    intro i
    rw [sigma_apply]
    by_cases h1 : i.val < loK A k
    · have hb : ¬ (loK A k ≤ i.val ∧ i.val < hiK A k) := by omega
      have hc : ¬ hiK A k ≤ i.val := by unfold hiK; omega
      simp [h1, hb, hc]
    · by_cases h2' : i.val < hiK A k
      · have hb : loK A k ≤ i.val ∧ i.val < hiK A k := ⟨by omega, h2'⟩
        have hc : ¬ hiK A k ≤ i.val := by omega
        simp [h1, h2', hb, hc]
      · have hb : ¬ (loK A k ≤ i.val ∧ i.val < hiK A k) := by omega
        have hc : hiK A k ≤ i.val := by omega
        simp [h1, h2', hb, hc]
  have e1 : (∑ i : Fin (Lvec A k), if i.val < loK A k then (1 : ℕ) else 0) = loK A k :=
    count_lt_one (by omega)
  have e3 : (∑ i : Fin (Lvec A k), if hiK A k ≤ i.val then (1 : ℕ) else 0) =
      Lvec A k - hiK A k :=
    count_ge_one (by unfold hiK; omega)
  have ha : loK A k ≤ loK A k + (min k (A - 1) - S) ∧
      loK A k + (min k (A - 1) - S) < hiK A k := by
    unfold hiK; omega
  have hltL : loK A k + (min k (A - 1) - S) < Lvec A k := by
    have hhi : hiK A k ≤ Lvec A k := by unfold hiK; omega
    omega
  have hanom : (∑ i : Fin (Lvec A k),
      if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨loK A k + (min k (A - 1) - S), hltL⟩]
    · simp
    · intro b _ hb
      rw [if_neg (by intro hh; exact hb (Fin.ext hh))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have e2 : (∑ i : Fin (Lvec A k),
      if loK A k ≤ i.val ∧ i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then 1 else vK A k) else 0) =
      1 + (nK A k - 1) * vK A k := by
    rcases vK_cases A k with hv | hv
    · have hpt2 : ∀ i : Fin (Lvec A k),
          (if loK A k ≤ i.val ∧ i.val < hiK A k then
            (if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else vK A k) else 0) =
          (if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else 0) := by
        intro i
        by_cases h1 : i.val = loK A k + (min k (A - 1) - S)
        · have hb : loK A k ≤ i.val ∧ i.val < hiK A k := by omega
          rw [if_pos hb, if_pos h1, if_pos h1]
        · by_cases hb : loK A k ≤ i.val ∧ i.val < hiK A k
          · rw [if_pos hb, if_neg h1, if_neg h1, hv]
          · rw [if_neg hb, if_neg h1]
      rw [Finset.sum_congr rfl (fun i _ => hpt2 i), hanom, hv]
      simp
    · have hpt2 : ∀ i : Fin (Lvec A k),
          (if loK A k ≤ i.val ∧ i.val < hiK A k then
            (if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else vK A k) else 0) =
          (if loK A k ≤ i.val ∧ i.val < hiK A k then (2 : ℕ) else 0) -
          (if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else 0) := by
        intro i
        by_cases hb : loK A k ≤ i.val ∧ i.val < hiK A k
        · by_cases h1 : i.val = loK A k + (min k (A - 1) - S)
          · rw [if_pos hb, if_pos h1, if_pos hb, if_pos h1]
          · rw [if_pos hb, if_neg h1, if_pos hb, if_neg h1, hv]
        · have hna : i.val ≠ loK A k + (min k (A - 1) - S) := by
            intro hh; apply hb; rw [hh]; exact ha
          rw [if_neg hb, if_neg hna, if_neg hb]
      have hc1 : (∑ i : Fin (Lvec A k),
          if loK A k ≤ i.val ∧ i.val < hiK A k then (2 : ℕ) else 0) = 2 * nK A k := by
        have hpt3 : ∀ i : Fin (Lvec A k),
            (if loK A k ≤ i.val ∧ i.val < hiK A k then (2 : ℕ) else 0) =
            2 * (if loK A k ≤ i.val ∧ i.val < hiK A k then (1 : ℕ) else 0) := by
          intro i; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun i _ => hpt3 i), ← Finset.mul_sum,
          count_block_one (by unfold hiK; omega) (by unfold hiK; omega)]
        unfold hiK; omega
      rw [Finset.sum_congr rfl (fun i _ => hpt2 i)]
      have hsum : (∑ i : Fin (Lvec A k),
          ((if loK A k ≤ i.val ∧ i.val < hiK A k then (2 : ℕ) else 0) -
          (if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else 0))) +
          (∑ i : Fin (Lvec A k),
          if i.val = loK A k + (min k (A - 1) - S) then (1 : ℕ) else 0) =
          (∑ i : Fin (Lvec A k),
          if loK A k ≤ i.val ∧ i.val < hiK A k then (2 : ℕ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> omega
      rw [hc1, hanom] at hsum
      rw [hv] at *
      omega
  have hgoal : (∑ i : Fin (Lvec A k), sigma (A := A) k S i) = Qk A k := by
    have hsum3 : (∑ i : Fin (Lvec A k), sigma (A := A) k S i) =
        (∑ i : Fin (Lvec A k), if i.val < loK A k then (1 : ℕ) else 0) +
        (∑ i : Fin (Lvec A k),
          if loK A k ≤ i.val ∧ i.val < hiK A k then
            (if i.val = loK A k + (min k (A - 1) - S) then 1 else vK A k) else 0) +
        (∑ i : Fin (Lvec A k), if hiK A k ≤ i.val then (1 : ℕ) else 0) := by
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib,
        Finset.sum_add_distrib]
    rw [hsum3, e1, e2, e3]
    have hQ : Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 := rfl
    have hhi : hiK A k = loK A k + nK A k := rfl
    omega
  exact hgoal


theorem Qstep {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2 * A - 1) :
    Qk A (k + 1) = 2 * Lvec A k - Qk A k := by
  have hv1 : vK A (k + 1) = 2 - vK A k := by unfold vK; split_ifs <;> omega
  by_cases h1 : k < A - 1
  · have hkA : k < A := by omega
    have hk1A : k + 1 < A := by omega
    have en : nK A k = k + 1 := nK_lt (by omega) hkA
    have en1 : nK A (k + 1) = k + 2 := by
      have := nK_lt (show 1 ≤ A by omega) hk1A; omega
    rw [Qk_eq, Qk_eq, en, en1, hv1, Lvec_lt hkA, Lvec_lt hk1A]
    by_cases hp : (k % 2 = A % 2)
    · rw [if_pos hp, if_neg (by omega : ¬ ((k + 1) % 2 = A % 2))]
      have hv : vK A k = 0 := by unfold vK; rw [if_neg (by omega)]
      rw [hv]; omega
    · rw [if_neg hp, if_pos (by omega : (k + 1) % 2 = A % 2)]
      have hv : vK A k = 2 := by unfold vK; rw [if_pos (by omega)]
      rw [hv]; omega
  · by_cases h2 : k = A - 1
    · subst h2
      have eL : Lvec A (A - 1) = A := by
        rw [Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      have eL1 : Lvec A (A - 1 + 1) = A := by
        rw [show A - 1 + 1 = A by omega, Lvec_self]
      have en : nK A (A - 1) = A := by
        have := nK_lt (show 1 ≤ A by omega) (show A - 1 < A by omega); omega
      have en1 : nK A (A - 1 + 1) = A := by
        rw [show A - 1 + 1 = A by omega]; exact nK_self (by omega)
      have hv : vK A (A - 1) = 2 := vK_eq_two (by omega)
      rw [Qk_eq, Qk_eq, eL, eL1, en, en1, hv]
      rw [hv1, hv]
      omega
    · by_cases h3 : k = A
      · rw [h3]
        have eL1 : Lvec A (A + 1) = A + 1 := by
          rw [Lvec_gt (by omega : A < A + 1), if_pos (by omega)]
        have en : nK A A = A := nK_self (by omega)
        have en1 : nK A (A + 1) = A - 1 := by have := nK_gt (show A < A + 1 by omega); omega
        have hv : vK A A = 0 := vK_eq_zero (by omega)
        have hv2 : vK A (A + 1) = 2 := by unfold vK; rw [if_pos (by omega)]
        rw [Qk_eq, Qk_eq, eL1, Lvec_self, en, en1, hv, hv2]; omega
      · have hgt : A < k := by omega
        have en : nK A (k + 1) = 2 * A - (k + 1) := nK_gt (by omega)
        rw [Qk_eq, Qk_eq, en, nK_gt hgt, hv1,
          Lvec_gt hgt, Lvec_gt (show A < k + 1 by omega)]
        by_cases hp : (k % 2 ≠ A % 2)
        · rw [if_pos hp, if_neg (by omega : ¬ ((k + 1) % 2 ≠ A % 2))]
          have hv : vK A k = 2 := by unfold vK; rw [if_pos (by omega)]
          rw [hv]; omega
        · rw [if_neg hp, if_pos (by omega : (k + 1) % 2 ≠ A % 2)]
          have hv : vK A k = 0 := by unfold vK; rw [if_neg (by omega)]
          rw [hv]; omega

#print axioms Qstep



theorem Qk_R1a_of_v0 {A k : ℕ} (hA : 1 ≤ A) (hkA : k < A) (hv : vK A k = 0) :
    k < A - 1 ∧ Qk A k = A - k + 1 := by
  have hklt : k < A - 1 := by
    by_contra hc
    have hke : k = A - 1 := by omega
    have hv2 : vK A (A - 1) = 2 := vK_eq_two (by omega)
    rw [hke] at hv
    omega
  refine ⟨hklt, Qk_R1a hA hklt ?_⟩
  by_cases hh : (k + A) % 2 = 1
  · exfalso
    have hv2 : vK A k = 2 := vK_eq_two hh
    omega
  · exact hh

theorem Qk_R1b_or_R2 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hv : vK A k = 2) :
    (k < A - 1 ∧ Qk A k = A + k) ∨ (k = A - 1 ∧ Qk A k = 2 * A - 1) := by
  by_cases hkc : k = A - 1
  · rw [hkc]
    exact Or.inr ⟨rfl, Qk_R2 hA⟩
  · have hklt : k < A - 1 := by omega
    have hp : (k + A) % 2 = 1 := by
      by_cases hh : (k + A) % 2 = 1
      · exact hh
      · exfalso
        have hv0 : vK A k = 0 := vK_eq_zero hh
        omega
    exact Or.inl ⟨hklt, Qk_R1b (by omega) hklt hp⟩

theorem Lvec_half_v0 {A k : ℕ} (hkA : k < A) (hklt : k < A - 1) (hv : vK A k = 0) :
    Lvec A k = A + 1 := by
  have hvne : (k + A) % 2 ≠ 1 := by
    by_cases hh : (k + A) % 2 = 1
    · have hv2 : vK A k = 2 := vK_eq_two hh
      omega
    · exact hh
  have hpar : k % 2 = A % 2 := by omega
  rw [Lvec_lt hkA, if_pos hpar]

theorem Lvec_half_v2 {A k : ℕ} (hkA : k < A) (hklt : k < A - 1) (hv : vK A k = 2) :
    Lvec A k = A := by
  have hpe : (k + A) % 2 = 1 := by
    by_cases hh : (k + A) % 2 = 1
    · exact hh
    · have hv0 : vK A k = 0 := vK_eq_zero hh
      omega
  have hpar : ¬ k % 2 = A % 2 := by omega
  rw [Lvec_lt hkA, if_neg hpar]



theorem sigma_le_two {A k S : ℕ} (i : Fin (Lvec A k)) :
    sigma (A := A) k S i ≤ 2 := by
  rcases vK_cases A k with hv | hv <;>
    simp only [sigma_apply, hv] <;> split_ifs <;> omega

/-- Prefixes of sigma inside the block (`v=0` branch). -/
theorem sigma_pref_block_v0 {A k S : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0) {j : ℕ} (hj1 : loK A k ≤ j) (hj2 : j ≤ hiK A k)
    (ha : loK A k + (min k (A - 1) - S) < hiK A k)
    (hhi : hiK A k ≤ Lvec A k) :
    pref (sigma (A := A) k S) j =
      loK A k + (if loK A k + (min k (A - 1) - S) < j then 1 else 0) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    rw [sigma_pref_le_lo hA hk (le_refl _),
      if_neg (by omega : ¬ loK A k + (min k (A - 1) - S) < loK A k)]
    omega
  | succ j hjlo ih =>
    have ih' := ih (by omega)
    have hjL : j < Lvec A k := by omega
    have hsj : sigma (A := A) k S ⟨j, hjL⟩ =
        if j = loK A k + (min k (A - 1) - S) then 1 else 0 := by
      rw [sigma_apply]
      simp only []
      split_ifs <;> omega
    rw [pref_succ _ hjL, ih', hsj]
    split_ifs <;> omega

/-- Prefixes of sigma inside the block (`v=2` branch). -/
theorem sigma_pref_block_v2 {A k S : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 2) {j : ℕ} (hj1 : loK A k ≤ j) (hj2 : j ≤ hiK A k)
    (hhi : hiK A k ≤ Lvec A k) :
    pref (sigma (A := A) k S) j =
      loK A k + 2 * (j - loK A k) -
        (if loK A k + (min k (A - 1) - S) < j then 1 else 0) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    rw [sigma_pref_le_lo hA hk (le_refl _),
      if_neg (by omega : ¬ loK A k + (min k (A - 1) - S) < loK A k)]
    omega
  | succ j hjlo ih =>
    have ih' := ih (by omega)
    have hjL : j < Lvec A k := by omega
    have hsj : sigma (A := A) k S ⟨j, hjL⟩ =
        if j = loK A k + (min k (A - 1) - S) then 1 else 2 := by
      rw [sigma_apply]
      simp only []
      split_ifs <;> omega
    rw [pref_succ _ hjL, ih', hsj]
    split_ifs <;> omega

/-- Prefixes of sigma after the block: `P_j = Q_k - (L-j)`. -/
theorem sigma_pref_suffix {A k S : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1)
    (ha : loK A k + (min k (A - 1) - S) < hiK A k)
    {j : ℕ} (hj1 : hiK A k ≤ j) (hj2 : j ≤ Lvec A k) :
    pref (sigma (A := A) k S) j = Qk A k - (Lvec A k - j) := by
  have h2 : 2 * loK A k + nK A k = Lvec A k := two_loK_add_nK hA hk
  have hn1 : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k ≤ Lvec A k := by unfold hiK; omega
  induction j, hj1 using Nat.le_induction with
  | base =>
    rcases vK_cases A k with hv | hv
    · rw [sigma_pref_block_v0 hA hk hv (by unfold hiK; omega) (le_refl _) ha hhi,
        if_pos ha, Qk_eq, hv]
      unfold hiK
      omega
    · rw [sigma_pref_block_v2 hA hk hv (by unfold hiK; omega) (le_refl _) hhi,
        if_pos ha, Qk_eq, hv]
      unfold hiK
      omega
  | succ j hjhi ih =>
    have ih' := ih (by omega)
    have hjL : j < Lvec A k := by omega
    have hsj : sigma (A := A) k S ⟨j, hjL⟩ = 1 := by
      rw [sigma_apply]
      simp only []
      split_ifs <;> omega
    rw [pref_succ _ hjL, ih', hsj]
    have hq : Lvec A k - j ≤ Qk A k := by
      rw [Qk_eq]; unfold hiK at hjhi; omega
    omega

#print axioms sigma_le_two
#print axioms sigma_pref_block_v0
#print axioms sigma_pref_block_v2
#print axioms sigma_pref_suffix

theorem sigma_inBoxR_half {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A)
    (hk : k ≤ 2 * A - 1) {S : ℕ} (ha : loK A k + (min k (A - 1) - S) < hiK A k) :
    InBoxR A k (sigma (A := A) k S) := by
  have h2 : 2 * loK A k + nK A k = Lvec A k := two_loK_add_nK (by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  have hiDef : hiK A k = loK A k + nK A k := rfl
  have hhi : hiK A k ≤ Lvec A k := by unfold hiK; omega
  have hsum := sigma_sum (by omega) hk (S := S) (by unfold hiK at ha; omega)
  refine ⟨hsum, fun j hj => ?_⟩
  have hRlo : Rlo A k j = RloHalf A k j := by unfold Rlo; rw [if_pos hkA]
  have hRhi : Rhi A k j = RhiHalf A k j := by unfold Rhi; rw [if_pos hkA]
  rw [hRlo, hRhi]
  rcases vK_cases A k with hv | hv
  · rw [RloHalf_of_v0 hv, RhiHalf_of_v0 hv]
    obtain ⟨hklt, hQ⟩ := Qk_R1a_of_v0 (by omega) hkA hv
    have hL : Lvec A k = A + 1 := Lvec_half_v0 hkA hklt hv
    by_cases hjlo : j ≤ loK A k
    · rw [sigma_pref_le_lo (by omega) hk hjlo]
      omega
    · by_cases hjhi : j ≤ hiK A k
      · rw [sigma_pref_block_v0 (by omega) hk hv (by omega) hjhi ha hhi]
        split_ifs <;> omega
      · rw [sigma_pref_suffix (by omega) hk ha (by omega) hj]
        omega
  · rw [RloHalf_of_v2 hv, RhiHalf_of_v2 hv]
    have hQcases := Qk_R1b_or_R2 hA hkA hv
    rcases hQcases with ⟨hklt, hQ⟩ | ⟨hke, hQc⟩
    · have height := Lvec_half_v2 hkA hklt hv
      by_cases hjlo : j ≤ loK A k
      · rw [sigma_pref_le_lo (by omega) hk hjlo]
        omega
      · by_cases hjhi : j ≤ hiK A k
        · rw [sigma_pref_block_v2 (by omega) hk hv (by omega) hjhi hhi]
          have hL : Lvec A k = A := Lvec_half_v2 hkA hklt hv
          have e2 : 2 * loK A k = A - k - 1 := by omega
          split_ifs <;> omega
        · rw [sigma_pref_suffix (by omega) hk ha (by omega) hj]
          omega
    · have hL : Lvec A k = A := by rw [hke, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      have hQ2 : Qk A k = 2 * A - 1 := hQc
      have hnA : nK A k = A := by
        have hnn := nK_lt (show 1 ≤ A by omega) hkA
        omega
      by_cases hjlo : j ≤ loK A k
      · rw [sigma_pref_le_lo (by omega) hk hjlo]
        omega
      · by_cases hjhi : j ≤ hiK A k
        · rw [sigma_pref_block_v2 (by omega) hk hv (by omega) hjhi hhi]
          split_ifs <;> omega
        · rw [sigma_pref_suffix (by omega) hk ha (by omega) hj]
          omega

theorem sigma_inBoxC_half {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A)
    (hk : k ≤ 2 * A - 1) {S : ℕ} (ha : loK A k + (min k (A - 1) - S) < hiK A k) :
    InBoxC A k (sigma (A := A) k S) := by
  have h2 : 2 * loK A k + nK A k = Lvec A k := two_loK_add_nK (by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  have hiDef : hiK A k = loK A k + nK A k := rfl
  have hhi : hiK A k ≤ Lvec A k := by unfold hiK; omega
  have hsum := sigma_sum (by omega) hk (S := S) (by unfold hiK at ha; omega)
  refine ⟨hsum, fun j hj => ?_⟩
  have hClo : Clo A k j = CloHalf A k j := by unfold Clo; rw [if_pos hkA]
  have hChi : Chi A k j = ChiHalf A k j := by unfold Chi; rw [if_pos hkA]
  rw [hClo, hChi]
  rcases vK_cases A k with hv | hv
  · rw [CloHalf_of_v0 hv, ChiHalf_of_v0 hv]
    obtain ⟨hklt, hQ⟩ := Qk_R1a_of_v0 (by omega) hkA hv
    have hL : Lvec A k = A + 1 := Lvec_half_v0 hkA hklt hv
    by_cases hjlo : j ≤ loK A k
    · rw [sigma_pref_le_lo (by omega) hk hjlo]
      omega
    · by_cases hjhi : j ≤ hiK A k
      · rw [sigma_pref_block_v0 (by omega) hk hv (by omega) hjhi ha hhi]
        split_ifs <;> omega
      · rw [sigma_pref_suffix (by omega) hk ha (by omega) hj]
        omega
  · rw [CloHalf_of_v2 hv, ChiHalf_of_v2 hv]
    have hQcases := Qk_R1b_or_R2 hA hkA hv
    rcases hQcases with ⟨hklt, hQ⟩ | ⟨hke, hQc⟩
    · have height := Lvec_half_v2 hkA hklt hv
      by_cases hjlo : j ≤ loK A k
      · rw [sigma_pref_le_lo (by omega) hk hjlo]
        omega
      · by_cases hjhi : j ≤ hiK A k
        · rw [sigma_pref_block_v2 (by omega) hk hv (by omega) hjhi hhi]
          have hL : Lvec A k = A := Lvec_half_v2 hkA hklt hv
          have e2 : 2 * loK A k = A - k - 1 := by omega
          split_ifs <;> omega
        · rw [sigma_pref_suffix (by omega) hk ha (by omega) hj]
          omega
    · have hL : Lvec A k = A := by rw [hke, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      have hQ2 : Qk A k = 2 * A - 1 := hQc
      have hnA : nK A k = A := by
        have hnn := nK_lt (show 1 ≤ A by omega) hkA
        omega
      by_cases hjlo : j ≤ loK A k
      · rw [sigma_pref_le_lo (by omega) hk hjlo]
        omega
      · by_cases hjhi : j ≤ hiK A k
        · rw [sigma_pref_block_v2 (by omega) hk hv (by omega) hjhi hhi]
          split_ifs <;> omega
        · rw [sigma_pref_suffix (by omega) hk ha (by omega) hj]
          omega
#print axioms sigma_inBoxR_half
#print axioms sigma_inBoxC_half
#print axioms inBoxR_of_inBoxC_mirror
#print axioms inBoxC_of_inBoxR_mirror
#print axioms sigma_sum
#print axioms pref_dagger_add

/-- Correspondence of parameters between dagger and sigma (pointwise form; dimensions are connected by the symmetry of `Lvec`). -/
theorem dagger_sigma_apply {A k S : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1)
    (hS : min k (A - 1) - S < nK A k) (hSle : S ≤ min k (A - 1))
    (i : Fin (Lvec A (2 * A - 1 - k))) :
    dagger (sigma (A := A) k S) ⟨i.val, by
        have h := Lvec_symm A k hk; have := i.isLt; omega⟩
      = sigma (A := A) (2 * A - 1 - k) (A - 1 - S) i := by
  have hL : Lvec A (2 * A - 1 - k) = Lvec A k := Lvec_symm A k hk
  have hn : nK A (2 * A - 1 - k) = nK A k := nK_symm hk
  have h2 : 2 * loK A k + nK A k = Lvec A k := two_loK_add_nK hA hk
  have hv : vK A (2 * A - 1 - k) = 2 - vK A k := vK_symm hA hk
  rw [dagger_apply]
  have e1 : sigma (A := A) k S ⟨Lvec A k - 1 - i.val, by
        have := i.isLt; omega⟩ =
      if Lvec A k - 1 - i.val < loK A k then 1
      else if Lvec A k - 1 - i.val < hiK A k then
        (if Lvec A k - 1 - i.val = loK A k + (min k (A - 1) - S) then 1 else vK A k)
      else 1 := sigma_apply _
  have e2 : sigma (A := A) (2 * A - 1 - k) (A - 1 - S) i =
      if i.val < loK A (2 * A - 1 - k) then 1
      else if i.val < hiK A (2 * A - 1 - k) then
        (if i.val = loK A (2 * A - 1 - k) + (min (2 * A - 1 - k) (A - 1) - (A - 1 - S))
          then 1 else vK A (2 * A - 1 - k))
      else 1 := sigma_apply i
  have hlo : loK A (2 * A - 1 - k) = loK A k := by
    unfold loK
    rw [hL, hn]
  have hhi : hiK A (2 * A - 1 - k) = hiK A k := by
    unfold hiK
    rw [hlo, hn]
  have hmin : min (2 * A - 1 - k) (A - 1) - (A - 1 - S) = nK A k - 1 - (min k (A - 1) - S) := by
    have hnn : nK A k = min (k + 1) (min A (2 * A - k)) := rfl
    by_cases h1 : k < A
    · have hmk : min k (A - 1) = k := by omega
      have hmk' : min (2 * A - 1 - k) (A - 1) = A - 1 := by omega
      have hnk : nK A k = k + 1 := nK_lt hA h1
      rw [hmk, hmk', hnk]
      omega
    · by_cases h2c : k = A
      · have hmk : min k (A - 1) = A - 1 := by omega
        have hmk' : min (2 * A - 1 - k) (A - 1) = A - 1 := by omega
        have hnk : nK A k = A := by rw [h2c]; exact nK_self hA
        rw [hmk, hmk', hnk]
      · have hgt : A < k := by omega
        have hmk : min k (A - 1) = A - 1 := by omega
        have hmk' : min (2 * A - 1 - k) (A - 1) = 2 * A - 1 - k := by omega
        have hnk : nK A k = 2 * A - k := nK_gt hgt
        rw [hmk, hmk', hnk]
        omega
  have hh : hiK A k = loK A k + nK A k := rfl
  rw [e1, e2, hlo, hhi, hmin, hv]
  split_ifs <;> omega
#print axioms dagger_sigma_apply
end ConjAW
