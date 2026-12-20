import Proofs.ConjAW_LocalBase

namespace ConjAW

open Finset

set_option Elab.async false

/-- The half-column classification pins the prefix at `loK` and at `hiK`:
    the intersection of the R and C bounds there is a single value.
    In the `v = 0` case the value at `hiK` is `lo + 1`; in the `v = 2`
    case it is `lo + 2n - 1`. -/
theorem pref_pin_half_lo {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    pref s (loK A k) = loK A k := by
  obtain ⟨-, hbR⟩ := hR
  obtain ⟨-, hbC⟩ := hC
  have hLlo : loK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    omega
  have hRlo : Rlo A k (loK A k) = RloHalf A k (loK A k) := by
    unfold Rlo; rw [if_pos hkA]
  have hRhi : Rhi A k (loK A k) = RhiHalf A k (loK A k) := by
    unfold Rhi; rw [if_pos hkA]
  have hClo : Clo A k (loK A k) = CloHalf A k (loK A k) := by
    unfold Clo; rw [if_pos hkA]
  have hChi : Chi A k (loK A k) = ChiHalf A k (loK A k) := by
    unfold Chi; rw [if_pos hkA]
  obtain ⟨r1, r2⟩ := hbR (loK A k) hLlo
  obtain ⟨c1, c2⟩ := hbC (loK A k) hLlo
  rw [hRlo] at r1; rw [hRhi] at r2
  rw [hClo] at c1; rw [hChi] at c2
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  rcases vK_cases A k with hv | hv
  · rw [RloHalf_of_v0 hv] at r1
    rw [RhiHalf_of_v0 hv] at r2
    rw [CloHalf_of_v0 hv] at c1
    rw [ChiHalf_of_v0 hv] at c2
    omega
  · rw [RloHalf_of_v2 hv] at r1
    rw [RhiHalf_of_v2 hv] at r2
    rw [CloHalf_of_v2 hv] at c1
    rw [ChiHalf_of_v2 hv] at c2
    have hL : Lvec A k = A ∨ Lvec A k = A + 1 := Lvec_eq A k
    omega

/-- The prefix at `hiK` is pinned to `lo + 1` when `v = 0`. -/
theorem pref_pin_half_hi_v0 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    pref s (hiK A k) = loK A k + 1 := by
  obtain ⟨-, hbR⟩ := hR
  obtain ⟨-, hbC⟩ := hC
  have hLhi : hiK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    unfold hiK; omega
  have hRlo : Rlo A k (hiK A k) = RloHalf A k (hiK A k) := by
    unfold Rlo; rw [if_pos hkA]
  have hRhi : Rhi A k (hiK A k) = RhiHalf A k (hiK A k) := by
    unfold Rhi; rw [if_pos hkA]
  have hClo : Clo A k (hiK A k) = CloHalf A k (hiK A k) := by
    unfold Clo; rw [if_pos hkA]
  have hChi : Chi A k (hiK A k) = ChiHalf A k (hiK A k) := by
    unfold Chi; rw [if_pos hkA]
  obtain ⟨r1, r2⟩ := hbR (hiK A k) hLhi
  obtain ⟨c1, c2⟩ := hbC (hiK A k) hLhi
  rw [hRlo] at r1; rw [hRhi] at r2
  rw [hClo] at c1; rw [hChi] at c2
  rw [RloHalf_of_v0 hv] at r1
  rw [RhiHalf_of_v0 hv] at r2
  rw [CloHalf_of_v0 hv] at c1
  rw [ChiHalf_of_v0 hv] at c2
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  have hQ : Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 := rfl
  have hL : Lvec A k = A ∨ Lvec A k = A + 1 := Lvec_eq A k
  unfold hiK at r1 r2 c1 c2 ⊢
  rw [hv] at hQ
  omega

/-- The prefix at `hiK` is pinned to `lo + 2n - 1` when `v = 2`. -/
theorem pref_pin_half_hi_v2 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 2)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    pref s (hiK A k) = loK A k + 2 * nK A k - 1 := by
  obtain ⟨-, hbR⟩ := hR
  obtain ⟨-, hbC⟩ := hC
  have hLhi : hiK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    unfold hiK; omega
  have hRlo : Rlo A k (hiK A k) = RloHalf A k (hiK A k) := by
    unfold Rlo; rw [if_pos hkA]
  have hRhi : Rhi A k (hiK A k) = RhiHalf A k (hiK A k) := by
    unfold Rhi; rw [if_pos hkA]
  have hClo : Clo A k (hiK A k) = CloHalf A k (hiK A k) := by
    unfold Clo; rw [if_pos hkA]
  have hChi : Chi A k (hiK A k) = ChiHalf A k (hiK A k) := by
    unfold Chi; rw [if_pos hkA]
  obtain ⟨r1, r2⟩ := hbR (hiK A k) hLhi
  obtain ⟨c1, c2⟩ := hbC (hiK A k) hLhi
  rw [hRlo] at r1; rw [hRhi] at r2
  rw [hClo] at c1; rw [hChi] at c2
  rw [RloHalf_of_v2 hv] at r1
  rw [RhiHalf_of_v2 hv] at r2
  rw [CloHalf_of_v2 hv] at c1
  rw [ChiHalf_of_v2 hv] at c2
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  have hhn : 1 ≤ nK A k := by unfold nK; omega
  have hQ : Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 := rfl
  have hL : Lvec A k = A ∨ Lvec A k = A + 1 := Lvec_eq A k
  unfold hiK at r1 r2 c1 c2 ⊢
  rw [hv] at hQ
  omega


/-- Prefix lower bound from entries at least `1` on a range. -/
theorem le_pref_of_one_le {w : ℕ} {s : Fin w → ℕ} {a b : ℕ}
    (h : ∀ t, a ≤ t → t < b → ∀ ht : t < w, 1 ≤ s ⟨t, ht⟩) (hab : a ≤ b) (hb : b ≤ w) :
    b - a ≤ pref s b - pref s a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hbw : b < w := by omega
    have hstep : pref s (b + 1) = pref s b + s ⟨b, hbw⟩ := pref_succ s hbw
    have h1 : 1 ≤ s ⟨b, hbw⟩ := h b hab (by omega) hbw
    have ih' := ih (fun t ht1 ht2 ht3 => h t ht1 (by omega) ht3)
    have hmono : pref s a ≤ pref s b := pref_mono hab
    omega

/-- Prefix upper bound from entries at most `1` on a range. -/
theorem pref_sub_le_of_le_one {w : ℕ} {s : Fin w → ℕ} {a b : ℕ}
    (h : ∀ t, a ≤ t → t < b → ∀ ht : t < w, s ⟨t, ht⟩ ≤ 1) (hab : a ≤ b) (hb : b ≤ w) :
    pref s b - pref s a ≤ b - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hbw : b < w := by omega
    have hstep : pref s (b + 1) = pref s b + s ⟨b, hbw⟩ := pref_succ s hbw
    have h1 : s ⟨b, hbw⟩ ≤ 1 := h b hab (by omega) hbw
    have ih' := ih (fun t ht1 ht2 ht3 => h t ht1 (by omega) ht3)
    have hmono : pref s a ≤ pref s b := pref_mono hab
    omega


/-- Every prefix up to `loK` is pinned: `pref s j = j` for `j ≤ loK`. -/
theorem pref_eq_self_le_lo {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s)
    {j : ℕ} (hj : j ≤ loK A k) : pref s j = j := by
  obtain ⟨-, hbR⟩ := hR
  obtain ⟨-, hbC⟩ := hC
  have hLj : j ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    omega
  have hRlo : Rlo A k j = RloHalf A k j := by
    unfold Rlo; rw [if_pos hkA]
  have hRhi : Rhi A k j = RhiHalf A k j := by
    unfold Rhi; rw [if_pos hkA]
  have hClo : Clo A k j = CloHalf A k j := by
    unfold Clo; rw [if_pos hkA]
  have hChi : Chi A k j = ChiHalf A k j := by
    unfold Chi; rw [if_pos hkA]
  obtain ⟨r1, r2⟩ := hbR j hLj
  obtain ⟨c1, c2⟩ := hbC j hLj
  rw [hRlo] at r1; rw [hRhi] at r2
  rw [hClo] at c1; rw [hChi] at c2
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  have hQ : Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 := rfl
  rcases vK_cases A k with hv | hv
  · rw [RloHalf_of_v0 hv] at r1
    rw [RhiHalf_of_v0 hv] at r2
    rw [CloHalf_of_v0 hv] at c1
    rw [ChiHalf_of_v0 hv] at c2
    rw [hv] at hQ
    have hL : Lvec A k = A + 1 := by
      have hklt : k < A - 1 := by
        by_contra hc
        have hke : k = A - 1 := by omega
        have hv2 : vK A (A - 1) = 2 := vK_eq_two (by omega)
        rw [hke] at hv
        omega
      exact Lvec_half_v0 hkA hklt hv
    omega
  · rw [RloHalf_of_v2 hv] at r1
    rw [RhiHalf_of_v2 hv] at r2
    rw [CloHalf_of_v2 hv] at c1
    rw [ChiHalf_of_v2 hv] at c2
    rw [hv] at hQ
    rcases Qk_R1b_or_R2 hA hkA hv with ⟨hklt, hQv⟩ | ⟨hke, hQv⟩
    · have hL : Lvec A k = A := Lvec_half_v2 hkA hklt hv
      omega
    · have hL : Lvec A k = A := by
        rw [hke, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      omega

/-- Every prefix from `hiK` on is pinned: `pref s j = Qk - (L - j)`. -/
theorem pref_eq_suffix_ge_hi {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s)
    {j : ℕ} (hj1 : hiK A k ≤ j) (hj2 : j ≤ Lvec A k) :
    pref s j = Qk A k - (Lvec A k - j) := by
  obtain ⟨-, hbR⟩ := hR
  obtain ⟨-, hbC⟩ := hC
  have hRlo : Rlo A k j = RloHalf A k j := by
    unfold Rlo; rw [if_pos hkA]
  have hRhi : Rhi A k j = RhiHalf A k j := by
    unfold Rhi; rw [if_pos hkA]
  have hClo : Clo A k j = CloHalf A k j := by
    unfold Clo; rw [if_pos hkA]
  have hChi : Chi A k j = ChiHalf A k j := by
    unfold Chi; rw [if_pos hkA]
  obtain ⟨r1, r2⟩ := hbR j hj2
  obtain ⟨c1, c2⟩ := hbC j hj2
  rw [hRlo] at r1; rw [hRhi] at r2
  rw [hClo] at c1; rw [hChi] at c2
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
  have hn : nK A k = k + 1 := nK_lt (by omega) hkA
  have hQ : Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 := rfl
  have hhi : hiK A k = loK A k + nK A k := rfl
  rcases vK_cases A k with hv | hv
  · rw [RloHalf_of_v0 hv] at r1
    rw [RhiHalf_of_v0 hv] at r2
    rw [CloHalf_of_v0 hv] at c1
    rw [ChiHalf_of_v0 hv] at c2
    rw [hv] at hQ
    have hklt : k < A - 1 := by
      by_contra hc
      have hke : k = A - 1 := by omega
      have hv2 : vK A (A - 1) = 2 := vK_eq_two (by omega)
      rw [hke] at hv
      omega
    have hL : Lvec A k = A + 1 := Lvec_half_v0 hkA hklt hv
    omega
  · rw [RloHalf_of_v2 hv] at r1
    rw [RhiHalf_of_v2 hv] at r2
    rw [CloHalf_of_v2 hv] at c1
    rw [ChiHalf_of_v2 hv] at c2
    rw [hv] at hQ
    rcases Qk_R1b_or_R2 hA hkA hv with ⟨hklt, hQv⟩ | ⟨hke, hQv⟩
    · have hL : Lvec A k = A := Lvec_half_v2 hkA hklt hv
      omega
    · have hL : Lvec A k = A := by
        rw [hke, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      omega

/-- Entries before `loK` are all `1`. -/
theorem entry_one_before_lo {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) {i : Fin (Lvec A k)}
    (hi : i.val < loK A k) : s i = 1 := by
  have h1 : pref s i.val = i.val :=
    pref_eq_self_le_lo hA hkA hk hs hR hC (by omega)
  have h2 : pref s (i.val + 1) = i.val + 1 :=
    pref_eq_self_le_lo hA hkA hk hs hR hC (by omega)
  have hstep : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  omega

/-- Entries at or after `hiK` are all `1`. -/
theorem entry_one_after_hi {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) {i : Fin (Lvec A k)}
    (hi : hiK A k ≤ i.val) : s i = 1 := by
  have hL : i.val + 1 ≤ Lvec A k := i.isLt
  have h1 : pref s i.val = Qk A k - (Lvec A k - i.val) :=
    pref_eq_suffix_ge_hi hA hkA hk hs hR hC hi (by omega)
  have h2 : pref s (i.val + 1) = Qk A k - (Lvec A k - (i.val + 1)) :=
    pref_eq_suffix_ge_hi hA hkA hk hs hR hC (by omega) hL
  have hstep : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  obtain ⟨htot, -⟩ := hR
  have h2lo : 2 * loK A k + nK A k = Lvec A k :=
    two_loK_add_nK (show 1 ≤ A by omega) hk
  have hQlo : loK A k ≤ Qk A k := by
    have hQ : Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 := rfl
    omega
  have hmonoL : pref s (Lvec A k) ≤ Qk A k := by omega
  have hpre2 : pref s (i.val + 1) ≤ Qk A k :=
    le_trans (pref_mono (by omega : i.val + 1 ≤ Lvec A k)) (by omega)
  have hsub : Lvec A k - i.val ≤ Qk A k := by unfold hiK at hi; omega
  have h1' : pref s i.val + (Lvec A k - i.val) = Qk A k := by omega
  have h2' : pref s (i.val + 1) + (Lvec A k - (i.val + 1)) = Qk A k := by omega
  have hdiff : Lvec A k - i.val = (Lvec A k - (i.val + 1)) + 1 := by omega
  omega

/-- Block entries in the `v = 0` case: at most one is `1`, the rest `0`. -/
theorem entry_block_v0_le_one {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) {i : Fin (Lvec A k)}
    (hi1 : loK A k ≤ i.val) (hi2 : i.val < hiK A k) : s i ≤ 1 := by
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hpinhi : pref s (hiK A k) = loK A k + 1 :=
    pref_pin_half_hi_v0 hA hkA hk hv hs hR hC
  have hstep : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  have hle2 : pref s (i.val + 1) ≤ pref s (hiK A k) := pref_mono (by omega)
  have hge1 : pref s (loK A k) ≤ pref s i.val := pref_mono (by omega)
  omega

/-- Two distinct block positions cannot both carry value `1` when `v = 0`. -/
theorem entry_block_v0_unique {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s)
    {i j : Fin (Lvec A k)} (hi1 : loK A k ≤ i.val) (hi2 : i.val < hiK A k)
    (hj1 : loK A k ≤ j.val) (hj2 : j.val < hiK A k) (hij : i.val < j.val) :
    ¬ (s i = 1 ∧ s j = 1) := by
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hpinhi : pref s (hiK A k) = loK A k + 1 :=
    pref_pin_half_hi_v0 hA hkA hk hv hs hR hC
  have hstepi : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  have hstepj : pref s (j.val + 1) = pref s j.val + s j := pref_succ s j.isLt
  have hlei : pref s (i.val + 1) ≤ pref s j.val := pref_mono (by omega)
  have hlehi : pref s (j.val + 1) ≤ pref s (hiK A k) := pref_mono (by omega)
  have hgei : pref s (loK A k) ≤ pref s i.val := pref_mono (by omega)
  intro hboth
  omega

/-- The block sum in the `v = 0` case is exactly `1`. -/
theorem block_sum_v0 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    pref s (hiK A k) - pref s (loK A k) = 1 := by
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hpinhi : pref s (hiK A k) = loK A k + 1 :=
    pref_pin_half_hi_v0 hA hkA hk hv hs hR hC
  omega

/-- Range sum upper bound from entries at most `c`. -/
theorem pref_sub_le_mul {w : ℕ} {s : Fin w → ℕ} {c a b : ℕ}
    (h : ∀ t, a ≤ t → t < b → ∀ ht : t < w, s ⟨t, ht⟩ ≤ c) (hab : a ≤ b) (hb : b ≤ w) :
    pref s b - pref s a ≤ c * (b - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hbw : b < w := by omega
    have hstep : pref s (b + 1) = pref s b + s ⟨b, hbw⟩ := pref_succ s hbw
    have h1 : s ⟨b, hbw⟩ ≤ c := h b hab (by omega) hbw
    have ih' := ih (fun t ht1 ht2 ht3 => h t ht1 (by omega) ht3)
    have hmono : pref s a ≤ pref s b := pref_mono hab
    have hmul : c * (b + 1 - a) = c * (b - a) + c := by
      have : b + 1 - a = (b - a) + 1 := by omega
      rw [this]; ring
    omega

/-- Block entries in the `v = 2` case are at least `1`. -/
theorem entry_block_v2_ge_one {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 2)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) {i : Fin (Lvec A k)}
    (hi1 : loK A k ≤ i.val) (hi2 : i.val < hiK A k) : 1 ≤ s i := by
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hpinhi : pref s (hiK A k) = loK A k + 2 * nK A k - 1 :=
    pref_pin_half_hi_v2 hA hkA hk hv hs hR hC
  have hstep : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  have hnn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hLhi : hiK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    omega
  have hleft : pref s i.val - pref s (loK A k) ≤ 2 * (i.val - loK A k) := by
    have h := pref_sub_le_mul (s := s) (c := 2) (a := loK A k) (b := i.val)
      (fun t ht1 ht2 ht => hs ⟨t, ht⟩) (by omega) (by omega)
    omega
  have hright : pref s (hiK A k) - pref s (i.val + 1) ≤
      2 * (hiK A k - (i.val + 1)) := by
    have h := pref_sub_le_mul (s := s) (c := 2) (a := i.val + 1) (b := hiK A k)
      (fun t ht1 ht2 ht => hs ⟨t, ht⟩) (by omega) hLhi
    omega
  have hdecomp : pref s (hiK A k) - pref s (loK A k) =
      (pref s i.val - pref s (loK A k)) + s i +
        (pref s (hiK A k) - pref s (i.val + 1)) := by
    have hmono1 : pref s (loK A k) ≤ pref s i.val := pref_mono (by omega)
    have hmono2 : pref s (i.val + 1) ≤ pref s (hiK A k) := pref_mono (by omega)
    omega
  have hlen : (i.val - loK A k) + 1 + (hiK A k - (i.val + 1)) = nK A k := by omega
  omega

/-- Two distinct block positions cannot both differ from `2` when `v = 2`. -/
theorem entry_block_v2_unique {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 2)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s)
    {i j : Fin (Lvec A k)} (hi1 : loK A k ≤ i.val) (hi2 : i.val < hiK A k)
    (hj1 : loK A k ≤ j.val) (hj2 : j.val < hiK A k) (hij : i.val < j.val) :
    ¬ (s i ≤ 1 ∧ s j ≤ 1) := by
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hpinhi : pref s (hiK A k) = loK A k + 2 * nK A k - 1 :=
    pref_pin_half_hi_v2 hA hkA hk hv hs hR hC
  have hnn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hLhi : hiK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    omega
  have hstepi : pref s (i.val + 1) = pref s i.val + s i := pref_succ s i.isLt
  have hstepj : pref s (j.val + 1) = pref s j.val + s j := pref_succ s j.isLt
  have hcap : pref s (hiK A k) - pref s (loK A k) ≤
      2 * (nK A k - 2) + s i + s j := by
    have hseg1 : pref s i.val - pref s (loK A k) ≤ 2 * (i.val - loK A k) := by
      have h := pref_sub_le_mul (s := s) (c := 2) (a := loK A k) (b := i.val)
        (fun t ht1 ht2 ht => hs ⟨t, ht⟩) (by omega) (by omega)
      omega
    have hseg2 : pref s j.val - pref s (i.val + 1) ≤ 2 * (j.val - (i.val + 1)) := by
      have h := pref_sub_le_mul (s := s) (c := 2) (a := i.val + 1) (b := j.val)
        (fun t ht1 ht2 ht => hs ⟨t, ht⟩) (by omega) (by omega)
      omega
    have hseg3 : pref s (hiK A k) - pref s (j.val + 1) ≤
        2 * (hiK A k - (j.val + 1)) := by
      have h := pref_sub_le_mul (s := s) (c := 2) (a := j.val + 1) (b := hiK A k)
        (fun t ht1 ht2 ht => hs ⟨t, ht⟩) (by omega) hLhi
      omega
    have hdecomp : pref s (hiK A k) - pref s (loK A k) =
        (pref s i.val - pref s (loK A k)) + s i +
          (pref s j.val - pref s (i.val + 1)) + s j +
          (pref s (hiK A k) - pref s (j.val + 1)) := by
      have hm1 : pref s (loK A k) ≤ pref s i.val := pref_mono (by omega)
      have hm2 : pref s (i.val + 1) ≤ pref s j.val := pref_mono (by omega)
      have hm3 : pref s (j.val + 1) ≤ pref s (hiK A k) := pref_mono (by omega)
      omega
    have hlen : (i.val - loK A k) + (j.val - (i.val + 1)) +
        (hiK A k - (j.val + 1)) = nK A k - 2 := by omega
    omega
  intro hboth
  have hsi := hs i
  have hsj := hs j
  omega








/-- Existence of the anomaly position in the `v = 0` case. -/
theorem exists_anomaly_v0 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    ∃ a : Fin (Lvec A k), loK A k ≤ a.val ∧ a.val < hiK A k ∧ s a = 1 ∧
      ∀ i : Fin (Lvec A k), loK A k ≤ i.val → i.val < hiK A k → i ≠ a → s i = 0 := by
  have hsum : pref s (hiK A k) - pref s (loK A k) = 1 :=
    block_sum_v0 hA hkA hk hv hs hR hC
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hnn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hLhi : hiK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    unfold hiK; omega
  have hex : ∃ t, ∃ ht : t < Lvec A k, loK A k ≤ t ∧ t < hiK A k ∧ 1 ≤ s ⟨t, ht⟩ := by
    by_contra hcon
    push_neg at hcon
    have hcap : pref s (hiK A k) - pref s (loK A k) ≤ 0 := by
      have hz : ∀ t, loK A k ≤ t → t < hiK A k → ∀ ht : t < Lvec A k, s ⟨t, ht⟩ ≤ 0 := by
        intro t ht1 ht2 ht
        have hh := hcon t ht ht1 ht2
        omega
      have h := pref_sub_le_of_le_one (s := s) (a := loK A k) (b := hiK A k)
        (fun t ht1 ht2 ht => by have := hz t ht1 ht2 ht; omega) (by omega) hLhi
      have hge : pref s (loK A k) ≤ pref s (hiK A k) := pref_mono (by omega)
      have hsum2 : pref s (hiK A k) - pref s (loK A k) = 1 := hsum
      have hstep0 : ∀ j, loK A k ≤ j → j ≤ hiK A k → pref s j = pref s (loK A k) := by
        intro j hj1 hj2
        have hle := pref_sub_le_of_le_one (s := s) (a := loK A k) (b := j)
          (fun t ht1 ht2 ht => by have := hz t ht1 (by omega) ht; omega) hj1 (by omega)
        have hmono : pref s (loK A k) ≤ pref s j := pref_mono hj1
        have hge2 : pref s j ≤ pref s (hiK A k) := pref_mono hj2
        have hzero : pref s j - pref s (loK A k) = 0 := by
          have hh0 : ∀ t, loK A k ≤ t → t < j → ∀ ht : t < Lvec A k, s ⟨t, ht⟩ ≤ 0 :=
            fun t ht1 ht2 ht => hz t ht1 (by omega) ht
          have hle2 := pref_sub_le_mul (s := s) (c := 0) (a := loK A k) (b := j) hh0 hj1 (by omega)
          omega
        omega
      have hfin := hstep0 (hiK A k) (by omega) (le_refl _)
      omega
    have hpos : 0 < pref s (hiK A k) - pref s (loK A k) := by omega
    exact absurd hcap (by omega)
  obtain ⟨t, htL, ht1, ht2, ht3⟩ := hex
  set a : Fin (Lvec A k) := ⟨t, htL⟩ with ha
  have haval : a.val = t := rfl
  have hval : s a = 1 := by
    have hle2 := entry_block_v0_le_one (i := a) hA hkA hk hv hs hR hC ht1 ht2
    omega
  refine ⟨a, ht1, ht2, hval, ?_⟩
  intro i hi1 hi2 hne
  have hle := entry_block_v0_le_one (i := i) hA hkA hk hv hs hR hC hi1 hi2
  by_cases hlt : i.val < t
  · have huniq := entry_block_v0_unique (i := i) (j := a) hA hkA hk hv hs hR hC hi1 hi2 ht1 ht2 (by omega)
    omega
  · by_cases heq : i.val = t
    · exact absurd (Fin.ext heq) hne
    · have huniq := entry_block_v0_unique (i := a) (j := i) hA hkA hk hv hs hR hC ht1 ht2 hi1 hi2 (by omega)
      omega

/-- Existence of the anomaly position in the `v = 2` case. -/
theorem exists_anomaly_v2 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 2)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    ∃ a : Fin (Lvec A k), loK A k ≤ a.val ∧ a.val < hiK A k ∧ s a = 1 ∧
      ∀ i : Fin (Lvec A k), loK A k ≤ i.val → i.val < hiK A k → i ≠ a → s i = 2 := by
  have hpinlo : pref s (loK A k) = loK A k := pref_pin_half_lo hA hkA hk hs hR hC
  have hpinhi : pref s (hiK A k) = loK A k + 2 * nK A k - 1 :=
    pref_pin_half_hi_v2 hA hkA hk hv hs hR hC
  have hnn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hLhi : hiK A k ≤ Lvec A k := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) hk
    unfold hiK; omega
  have hex : ∃ t, ∃ ht : t < Lvec A k, loK A k ≤ t ∧ t < hiK A k ∧ s ⟨t, ht⟩ ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hge2 : ∀ t, loK A k ≤ t → t < hiK A k → ∀ ht : t < Lvec A k, 2 ≤ s ⟨t, ht⟩ := by
      intro t ht1 ht2 ht
      have hh := hcon t ht ht1 ht2
      omega
    have hcap : 2 * (hiK A k - loK A k) ≤ pref s (hiK A k) - pref s (loK A k) := by
      have hsumlo := sum_ite_lt_sub hs (j := loK A k) (by omega)
      have hsumhi := sum_ite_lt_sub hs (j := hiK A k) hLhi
      have hblk0 : (∑ i : Fin (Lvec A k),
          if loK A k ≤ i.val ∧ i.val < hiK A k then (2 - s i) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hc : loK A k ≤ i.val ∧ i.val < hiK A k
        · rw [if_pos hc]
          have hh := hge2 i.val hc.1 hc.2 i.isLt
          have hsi := hs i
          have heq : (⟨i.val, i.isLt⟩ : Fin (Lvec A k)) = i := Fin.eta i i.isLt
          rw [heq] at hh
          omega
        · rw [if_neg hc]
      have hsplit : (∑ i : Fin (Lvec A k), if i.val < hiK A k then (2 - s i) else 0) =
          (∑ i : Fin (Lvec A k), if i.val < loK A k then (2 - s i) else 0) := by
        have hpoint : ∀ i : Fin (Lvec A k),
            (if i.val < hiK A k then (2 - s i) else 0) =
              (if i.val < loK A k then (2 - s i) else 0) +
              (if loK A k ≤ i.val ∧ i.val < hiK A k then (2 - s i) else 0) := by
          intro i
          by_cases h1 : i.val < loK A k
          · rw [if_pos (by omega : i.val < hiK A k), if_pos h1,
              if_neg (by omega : ¬ (loK A k ≤ i.val ∧ i.val < hiK A k))]
            omega
          · by_cases h2 : i.val < hiK A k
            · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩]
              omega
            · rw [if_neg h2, if_neg h1,
                if_neg (by omega : ¬ (loK A k ≤ i.val ∧ i.val < hiK A k))]
        rw [Finset.sum_congr rfl (fun i _ => hpoint i), Finset.sum_add_distrib, hblk0]
        omega
      omega
    have hcontra : pref s (hiK A k) - pref s (loK A k) = 2 * nK A k - 1 := by omega
    have hlen : hiK A k - loK A k = nK A k := by unfold hiK; omega
    omega
  obtain ⟨t, htL, ht1, ht2, ht3⟩ := hex
  set a : Fin (Lvec A k) := ⟨t, htL⟩ with ha
  have haval : a.val = t := rfl
  have hval : s a = 1 := by
    have hge := entry_block_v2_ge_one (i := a) hA hkA hk hv hs hR hC ht1 ht2
    have hsi := hs a
    omega
  refine ⟨a, ht1, ht2, hval, ?_⟩
  intro i hi1 hi2 hne
  have hge := entry_block_v2_ge_one (i := i) hA hkA hk hv hs hR hC hi1 hi2
  have hsi := hs i
  by_cases hlt : i.val < t
  · have huniq := entry_block_v2_unique (i := i) (j := a) hA hkA hk hv hs hR hC hi1 hi2 ht1 ht2 (by omega)
    omega
  · by_cases heq : i.val = t
    · exact absurd (Fin.ext heq) hne
    · have huniq := entry_block_v2_unique (i := a) (j := i) hA hkA hk hv hs hR hC ht1 ht2 hi1 hi2 (by omega)
      omega

/-- Half-column classification: a sequence in both boxes in the
    `v = 0` regime equals `sigma k S` for the `S` read off from the
    anomaly position. -/
theorem classify_half_v0 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 0)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧
      s = sigma (A := A) k S := by
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_anomaly_v0 hA hkA hk hv hs hR hC
  have hnn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hmk : min k (A - 1) = k := by omega
  refine ⟨min k (A - 1) - (a.val - loK A k), by omega, by omega, ?_⟩
  funext i
  rw [sigma_apply]
  have hSval : min k (A - 1) - (min k (A - 1) - (a.val - loK A k)) = a.val - loK A k := by
    have h1 : a.val - loK A k ≤ min k (A - 1) := by
      have h2 : a.val - loK A k < nK A k := by omega
      have h3 : nK A k = k + 1 := nK_lt (by omega) hkA
      omega
    omega
  rw [hSval]
  by_cases hlt : i.val < loK A k
  · rw [if_pos hlt]
    exact entry_one_before_lo hA hkA hk hs hR hC hlt
  · by_cases hlt2 : i.val < hiK A k
    · rw [if_neg hlt, if_pos hlt2]
      by_cases heq : i.val = loK A k + (a.val - loK A k)
      · have hieq : i = a := Fin.ext (by omega)
        rw [if_pos heq, hieq]
        exact ha3
      · rw [if_neg heq]
        have hne : i ≠ a := by
          intro hh
          exact heq (by rw [hh]; omega)
        have h0 := ha4 i (by omega) hlt2 hne
        omega
    · rw [if_neg hlt, if_neg hlt2]
      exact entry_one_after_hi hA hkA hk hs hR hC (by omega)

/-- Half-column classification in the `v = 2` regime. -/
theorem classify_half_v2 {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    (hv : vK A k = 2)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧
      s = sigma (A := A) k S := by
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_anomaly_v2 hA hkA hk hv hs hR hC
  have hnn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hmk : min k (A - 1) = k := by omega
  refine ⟨min k (A - 1) - (a.val - loK A k), by omega, by omega, ?_⟩
  funext i
  rw [sigma_apply]
  have hSval : min k (A - 1) - (min k (A - 1) - (a.val - loK A k)) = a.val - loK A k := by
    have h1 : a.val - loK A k ≤ min k (A - 1) := by
      have h2 : a.val - loK A k < nK A k := by omega
      have h3 : nK A k = k + 1 := nK_lt (by omega) hkA
      omega
    omega
  rw [hSval]
  by_cases hlt : i.val < loK A k
  · rw [if_pos hlt]
    exact entry_one_before_lo hA hkA hk hs hR hC hlt
  · by_cases hlt2 : i.val < hiK A k
    · rw [if_neg hlt, if_pos hlt2]
      by_cases heq : i.val = loK A k + (a.val - loK A k)
      · have hieq : i = a := Fin.ext (by omega)
        rw [if_pos heq, hieq]
        exact ha3
      · rw [if_neg heq]
        have hne : i ≠ a := by
          intro hh
          exact heq (by rw [hh]; omega)
        have h2v := ha4 i (by omega) hlt2 hne
        omega
    · rw [if_neg hlt, if_neg hlt2]
      exact entry_one_after_hi hA hkA hk hs hR hC (by omega)

/-- Half-column classification, both regimes combined. -/
theorem classify_half {A k : ℕ} (hA : 2 ≤ A) (hkA : k < A) (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧
      s = sigma (A := A) k S := by
  rcases vK_cases A k with hv | hv
  · exact classify_half_v0 hA hkA hk hv hs hR hC
  · exact classify_half_v2 hA hkA hk hv hs hR hC

/-- The `KHyp` classification in the half columns `k < A`, both directions. -/
theorem KHyp_half {A : ℕ} (hA : 2 ≤ A) (k : ℕ) (hkA : k < A)
    (s : Fin (Lvec A k) → ℕ) (hs : ∀ i, s i ≤ 2) :
    (InBoxR A k s ∧ InBoxC A k s) ↔
      ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧ s = sigma (A := A) k S := by
  constructor
  · rintro ⟨hR, hC⟩
    exact classify_half hA hkA (by omega) hs hR hC
  · rintro ⟨S, -, hS, rfl⟩
    exact ⟨sigma_inBoxR hA hkA hS, sigma_inBoxC hA hkA hS⟩

/-- Entry bound for the dagger sequence. -/
theorem dagger_le_two {n : ℕ} {s : Fin n → ℕ} (hs : ∀ i, s i ≤ 2) :
    ∀ i, dagger s i ≤ 2 := by
  intro i
  unfold dagger
  omega

/-- Mirror membership, half column to full column (C to R). -/
theorem inBoxR_mirror_of_half {A k : ℕ} (hA : 2 ≤ A) (hkA : A ≤ k)
    (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hsrow : ∀ i, s i ≤ 2)
    (hs : InBoxC A (kMir A k) s) : InBoxR A k (dagger s) :=
  inBoxR_of_inBoxC_mirror (by omega) hkA hk rfl hsrow hs
/-- Mirror membership, inverse direction (R at k to C at kMir
    for the dagger). -/
theorem inBoxR_mirror_inv {A k : ℕ} (hA : 2 ≤ A) (hkA : A ≤ k)
    (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hsrow : ∀ i, s i ≤ 2)
    (hs : InBoxR A k s) : InBoxC A (kMir A k) (dagger s) := by
  have hkm : kMir A k < A := by unfold kMir; omega
  have hQ : Qk A k + Qk A (kMir A k) = 2 * Lvec A k := Qk_add_symm (by omega) hk
  obtain ⟨htot, hb⟩ := hs
  constructor
  · rw [pref_dagger_total hsrow, htot]
    have hLsym : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
    omega
  · intro j hj
    have hLsym : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
    have hjk : j ≤ Lvec A k := by omega
    have hm := hb (Lvec A k - j) (by omega)
    have hRlo : Rlo A k (Lvec A k - j)
        = 2 * (Lvec A k - j) + CloHalf A (kMir A k) (Lvec A k - (Lvec A k - j)) - Qk A (kMir A k) := by
      unfold Rlo; rw [if_neg (by omega)]
    have hRhi : Rhi A k (Lvec A k - j)
        = 2 * (Lvec A k - j) + ChiHalf A (kMir A k) (Lvec A k - (Lvec A k - j)) - Qk A (kMir A k) := by
      unfold Rhi; rw [if_neg (by omega)]
    rw [hRlo, hRhi] at hm
    have hdag := pref_dagger_add hsrow (j := j) (by omega)
    rw [htot] at hdag
    rw [show Lvec A k - (Lvec A k - j) = j by omega] at hm
    simp only [Clo, Chi, if_pos hkm]
    have hn := nK_lt (show 1 ≤ A by omega) hkm
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) (show kMir A k ≤ 2 * A - 1 by omega)
    have he := Qk_eq A (kMir A k)
    have hg := Lvec_ge A (kMir A k)
    unfold ChiHalf at hm ⊢
    rcases vK_cases A (kMir A k) with hv | hv <;> rw [hv] at he <;>
      simp only [hv, show (0 : ℕ) ≠ 2 by decide, if_false, if_true] at hm ⊢ <;> omega

/-- Mirror membership, inverse direction (C at k to R at kMir). -/
theorem inBoxC_mirror_inv {A k : ℕ} (hA : 2 ≤ A) (hkA : A ≤ k)
    (hk : k ≤ 2 * A - 1)
    {s : Fin (Lvec A k) → ℕ} (hsrow : ∀ i, s i ≤ 2)
    (hs : InBoxC A k s) : InBoxR A (kMir A k) (dagger s) := by
  have hkm : kMir A k < A := by unfold kMir; omega
  have hQ : Qk A k + Qk A (kMir A k) = 2 * Lvec A k := Qk_add_symm (by omega) hk
  obtain ⟨htot, hb⟩ := hs
  constructor
  · rw [pref_dagger_total hsrow, htot]
    have hLsym : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
    omega
  · intro j hj
    have hLsym : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
    have hjk : j ≤ Lvec A k := by omega
    have hm := hb (Lvec A k - j) (by omega)
    have hClo : Clo A k (Lvec A k - j)
        = 2 * (Lvec A k - j) + RloHalf A (kMir A k) (Lvec A k - (Lvec A k - j)) - Qk A (kMir A k) := by
      unfold Clo; rw [if_neg (by omega)]
    have hChi : Chi A k (Lvec A k - j)
        = 2 * (Lvec A k - j) + RhiHalf A (kMir A k) (Lvec A k - (Lvec A k - j)) - Qk A (kMir A k) := by
      unfold Chi; rw [if_neg (by omega)]
    rw [hClo, hChi] at hm
    have hdag := pref_dagger_add hsrow (j := j) (by omega)
    rw [htot] at hdag
    rw [show Lvec A k - (Lvec A k - j) = j by omega] at hm
    simp only [Rlo, Rhi, if_pos hkm]
    have hn := nK_lt (show 1 ≤ A by omega) hkm
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) (show kMir A k ≤ 2 * A - 1 by omega)
    have he := Qk_eq A (kMir A k)
    have hg := Lvec_ge A (kMir A k)
    unfold RhiHalf at hm ⊢
    rcases vK_cases A (kMir A k) with hv | hv <;> rw [hv] at he <;>
      simp only [hv, show (0 : ℕ) ≠ 2 by decide, if_false, if_true] at hm ⊢ <;> omega

private theorem castBoxes {A k w : ℕ} (hw : w = Lvec A k) (s : Fin w → ℕ) :
    (InBoxR A k s ∧ InBoxC A k s) ↔
    (InBoxR A k (fun i : Fin (Lvec A k) => s ⟨i.val, hw.symm ▸ i.isLt⟩) ∧
     InBoxC A k (fun i : Fin (Lvec A k) => s ⟨i.val, hw.symm ▸ i.isLt⟩)) := by
  subst w
  rfl

private theorem mirrorSigma {A k S : ℕ} (hA : 2 ≤ A) (hk : k ≤ 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hS : min k (A - 1) - S < nK A k) :
    (fun i : Fin (Lvec A (kMir A k)) => dagger (sigma (A := A) k S)
      ⟨i.val, lt_of_lt_of_eq i.isLt (Lvec_symm A k hk)⟩) =
      sigma (A := A) (kMir A k) (A - 1 - S) := by
  funext i
  exact dagger_sigma_apply (by omega) hk hS hSle i

theorem classify_mirror {A k : ℕ} (hA : 2 ≤ A) (hk : k ≤ 2 * A - 1)
    (hkA : A ≤ k)
    {s : Fin (Lvec A k) → ℕ} (hs : ∀ i, s i ≤ 2)
    (hR : InBoxR A k s) (hC : InBoxC A k s) :
    ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧
      s = sigma (A := A) k S := by
  have hkm : kMir A k < A := by unfold kMir; omega
  have hk2 : kMir A k ≤ 2 * A - 1 := by unfold kMir; omega
  have hLk : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
  have hb := (castBoxes (A := A) (k := kMir A k) hLk.symm (dagger s)).mp
    ⟨inBoxC_mirror_inv hA hkA hk hs hC, inBoxR_mirror_inv hA hkA hk hs hR⟩
  obtain ⟨S, hle, hlt, he⟩ := classify_half hA hkm hk2 (fun i => dagger_le_two hs _) hb.1 hb.2
  have hn : nK A k = kMir A k + 1 := (nK_symm hk).symm.trans (nK_lt (by omega) hkm)
  have h1 : A - 1 - S ≤ min k (A - 1) := by omega
  have h2 : min k (A - 1) - (A - 1 - S) < nK A k := by omega
  refine ⟨_, h1, h2, ?_⟩
  have hd := mirrorSigma hA hk h1 h2
  rw [show A - 1 - (A - 1 - S) = S by omega] at hd
  have eq : dagger s = dagger (sigma (A := A) k (A - 1 - S)) := by
    funext i
    exact congrFun (he.trans hd.symm) ⟨i.val, by omega⟩
  have hh := congrArg dagger eq
  rwa [dagger_dagger hs, dagger_dagger sigma_le_two] at hh

/-- `sigma` at a mirror column `k ≥ A` is in both boxes. -/
theorem sigma_both_mirror {A k : ℕ} (hA : 2 ≤ A) (hk : k ≤ 2 * A - 1)
    (hkA : A ≤ k) {S : ℕ} (hSle : S ≤ min k (A - 1))
    (hS : min k (A - 1) - S < nK A k) :
    InBoxR A k (sigma (A := A) k S) ∧ InBoxC A k (sigma (A := A) k S) := by
  have hkm : kMir A k < A := by unfold kMir; omega
  have hk2 : kMir A k ≤ 2 * A - 1 := by unfold kMir; omega
  have hn := nK_lt (show 1 ≤ A by omega) hkm
  have hlt : min (kMir A k) (A - 1) - (A - 1 - S) < nK A (kMir A k) := by omega
  have hL : Lvec A (kMir A k) = Lvec A k := Lvec_symm A k hk
  have hb : InBoxR A (kMir A k) (dagger (sigma (A := A) k S)) ∧
      InBoxC A (kMir A k) (dagger (sigma (A := A) k S)) := by
    apply (castBoxes hL.symm _).mpr
    rw [mirrorSigma hA hk hSle hS]
    exact ⟨sigma_inBoxR hA hkm hlt, sigma_inBoxC hA hkm hlt⟩
  have hr := inBoxR_of_inBoxC_mirror (by omega) hkA hk rfl (dagger_le_two sigma_le_two) hb.2
  have hc := inBoxC_of_inBoxR_mirror (by omega) hkA hk rfl (dagger_le_two sigma_le_two) hb.1
  rw [dagger_dagger sigma_le_two] at hr hc
  exact ⟨hr, hc⟩

/-- The `KHyp` classification at mirror columns `k ≥ A`. -/
theorem KHyp_mirror {A : ℕ} (hA : 2 ≤ A) (k : ℕ) (hk : k ≤ 2 * A - 1) (hkA : A ≤ k)
    (s : Fin (Lvec A k) → ℕ) (hs : ∀ i, s i ≤ 2) :
    (InBoxR A k s ∧ InBoxC A k s) ↔
      ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧ s = sigma (A := A) k S := by
  constructor
  · rintro ⟨hR, hC⟩
    exact classify_mirror hA hk hkA hs hR hC
  · rintro ⟨S, hSle, hS, rfl⟩
    exact sigma_both_mirror hA hk hkA hSle hS

/-- The original `KHyp` hypothesis for every `A ≥ 2`, assembled from the
    half-column and mirror-column classifications. The only entry-bound
    premise is the original `∀ i, s i ≤ 2`. -/
theorem KHyp_of_box (A : ℕ) (hA : 2 ≤ A) : KHyp A := by
  intro k hk s hs
  by_cases hkA : k < A
  · exact KHyp_half hA k hkA s hs
  · exact KHyp_mirror hA k hk (by omega) s hs

/-- At the central step the source has exactly one unit of deficit. -/
theorem bwdC_R2 {A k : ℕ} (hA : 2 ≤ A) (hk : k = A - 1)
    {s : Fin (Lvec A k) → ℕ} {tau : Fin (Lvec A (k + 1)) → ℕ}
    {u : Fin (Lvec A k) → Bool} (hm : realisedMask (t := tK A k) s tau u)
    (hc : InBoxC A (k + 1) tau) : InBoxC A k s := by
  have hl : Lvec A k = A := by rw [Lvec_lt (by omega), if_neg (by omega)]
  have hq : Qk A k = 2 * A - 1 := hk ▸ Qk_R2 hA
  have ht := lemmaP_total hm
  rw [hc.1, Qstep hA (by omega)] at ht
  have hs : pref s (Lvec A k) = Qk A k := by omega
  refine ⟨hs, ?_⟩
  intro j hj
  have hu := pref_le_two_mul hm.1 hj
  have hd := pref_add_le hm.1 hj
  have hv : vK A k = 2 := vK_eq_two (by omega)
  have hn := nK_lt (show 1 ≤ A by omega) (show k < A by omega)
  have hz : loK A k = 0 := by unfold loK; omega
  have hp : pref s j ≤ pref s (Lvec A k) := by
    unfold pref
    apply Finset.sum_le_sum
    intro i _
    have := i.isLt
    split_ifs <;> omega
  simp only [Clo, Chi, if_pos (show k < A by omega), CloHalf, ChiHalf, if_pos hv, hz]
  omega

private def Cut {w v : ℕ} (s : Fin w → ℕ) (b : Fin v → ℕ) : Prop :=
  pref b v + pref s w = 2*w ∧
  ∀ i j, i ≤ w → j ≤ v →
    (i + (if w < v then 1 else 0) = j →
      2*i ≤ pref s i + pref b j ∧ pref s i + pref b j ≤ 2*i+1) ∧
    (i + (if w < v then 1 else 0) = j + 1 →
      2*i ≤ pref s i + pref b j + 1 ∧ pref s i + pref b j ≤ 2*i)

private theorem maskCut {w v t : ℕ} {s : Fin w → ℕ} {b : Fin v → ℕ} {u : Fin w → Bool}
    (hm : realisedMask (t := t) s b u) (hv : 0 < v)
    (hd : w = v+1 ∨ v = w+1) (ht : t = if w < v then 1 else 0) : Cut s b := by
  have h := lemmaP_total hm
  have hl := pref_le_two_mul hm.1 (le_refl w)
  refine ⟨by omega, ?_⟩
  intro i j hi hj
  rcases hd with rfl | rfl
  · simp only [if_neg (show ¬v+1 < v by omega), Nat.add_zero] at ht ⊢
    subst t
    by_cases hz : j = 0
    · subst j
      have e := lemmaP_t0_all hv hm
      have d := bit_le_one (u ⟨0, by omega⟩)
      constructor
      · intro he; subst i; simp [pref_zero]
      · intro he; subst i; rw [pref_zero]; norm_num at *; omega
    by_cases he : j = v
    · subst j
      have e := pref_succ s (show v < v+1 by omega)
      have d := top_t0 hm
      have f := hm.1 ⟨v, by omega⟩
      constructor <;> intro he <;> subst i <;> omega
    have e := lemmaP_t0 hm (j := j) (by omega) (by omega)
    have d := bit_le_one (u ⟨j, by omega⟩)
    have f := pref_succ s (show j < v+1 by omega)
    have a := couple_C1 hm ⟨j, by omega⟩ (by simp [lowIn]; omega) (by simp [upIn]; omega)
    have c := couple_C2 hm ⟨j, by omega⟩ (by simp [lowIn]; omega) (by simp [upIn]; omega)
    constructor <;> intro hh <;> subst i <;> omega
  · simp only [if_pos (show w < w+1 by omega)] at ht ⊢
    subst t
    by_cases hz : j = 0
    · subst j
      constructor
      · omega
      · intro he; have : i = 0 := by omega
        subst i; simp [pref_zero]
    by_cases he : j = w+1
    · subst j
      constructor
      · intro hh; have : i = w := by omega
        subst i; omega
      · omega
    have e := lemmaP_t1 hm (j := j) (by omega) (by omega)
    have d := bit_le_one (u ⟨j-1, by omega⟩)
    have f := pref_succ s (show j-1 < w by omega)
    rw [show j-1+1 = j by omega] at f
    have a := couple_C1 hm ⟨j-1, by omega⟩ (by simp [lowIn]; omega) (by simp [upIn]; omega)
    have c := couple_C2 hm ⟨j-1, by omega⟩ (by simp [lowIn]; omega) (by simp [upIn]; omega)
    constructor
    · intro hh; have : i = j-1 := by omega
      subst i; omega
    · intro hh; have : i = j := by omega
      subst i; omega

private theorem cutBound {w v : ℕ} {s : Fin w → ℕ} {b : Fin v → ℕ}
    (hc : Cut s b) (hd : w = v+1 ∨ v = w+1) : ∀ i, b i ≤ 2 := by
  intro i
  let r := i.val + (if w < v then 0 else 1)
  have hr : r ≤ w := by unfold r; split <;> omega
  have a := (hc.2 r i.val hr (by omega)).2 (by unfold r; split <;> omega)
  have c := (hc.2 r (i.val+1) hr (by omega)).1 (by unfold r; split <;> omega)
  have e := pref_succ b i.isLt
  simp only [Fin.eta] at e
  omega

private theorem cutMirror {w v : ℕ} {s : Fin w → ℕ} {b : Fin v → ℕ}
    (hc : Cut s b) (hd : w = v+1 ∨ v = w+1) (hs : ∀ i, s i ≤ 2) :
    Cut (dagger b) (dagger s) := by
  have hb := cutBound hc hd
  have ht := hc.1
  constructor
  · rw [pref_dagger_total hs, pref_dagger_total hb]
    have := pref_le_two_mul hb (le_refl v)
    omega
  intro i j hi hj
  have a := pref_dagger_add hb hi
  have c := pref_dagger_add hs hj
  have e := hc.2 (w-j) (v-i) (by omega) (by omega)
  split_ifs at e ⊢ <;> omega

set_option maxHeartbeats 1500000 in
private theorem halfCut {A k w v : ℕ} (hA : 2 ≤ A) (hk : k < A-1)
    (hw : w = Lvec A k) (hv : v = Lvec A (k+1))
    {s : Fin w → ℕ} {b : Fin v → ℕ} (hc : Cut s b) (hs : ∀ i, s i ≤ 2) :
    (InBoxR A k s → InBoxR A (k+1) b) ∧ (InBoxC A (k+1) b → InBoxC A k s) := by
  have h0 : k < A := by omega
  have h1 : k+1 < A := by omega
  have ht := hc.1
  have hq := Qstep hA (show k < 2*A-1 by omega)
  have n := nK_lt (by omega : 1 ≤ A) h0
  have m := nK_lt (by omega : 1 ≤ A) h1
  by_cases hp : (k+A)%2 = 1
  · have ew : w = A := by rw [hw,Lvec_lt h0,if_neg (by omega)]
    have ev : v = A+1 := by rw [hv,Lvec_lt h1,if_pos (by omega)]
    have q := Qk_R1b (by omega) hk hp
    have p := vK_eq_two hp
    have r := vK_eq_zero (show (k+1+A)%2 ≠ 1 by omega)
    simp only [InBoxR, InBoxC, Rlo, Rhi, Chi, Clo, if_pos h0, if_pos h1,
      RloHalf_of_v2 p, RhiHalf_of_v2 p, RloHalf_of_v0 r, RhiHalf_of_v0 r,
      CloHalf_of_v2 p, ChiHalf_of_v2 p, CloHalf_of_v0 r, ChiHalf_of_v0 r, loK]
    constructor
    · rintro ⟨h,bx⟩
      refine ⟨by omega, ?_⟩
      intro j hj
      have z := pref_mono (s := b) hj
      by_cases e : j ≤ w
      · have a := bx j e
        have c := (hc.2 j j e hj).2 (by simp [show w < v by omega])
        omega
      · have : j = v := by omega
        subst j; omega
    · rintro ⟨h,bx⟩
      refine ⟨by omega, ?_⟩
      intro j hj
      have z := pref_mono (s := s) hj
      have a := bx j (by omega)
      have d := bx (j+1) (by omega)
      have c := (hc.2 j j hj (by omega)).2 (by simp [show w < v by omega])
      have f := (hc.2 j (j+1) hj (by omega)).1 (by simp [show w < v by omega])
      have el : (Lvec A k - nK A k)/2 = (Lvec A (k+1) - nK A (k+1))/2 := by omega
      rw [← el] at a d
      have lower := a.1
      have upper := d.2
      clear a d hp p r n m el
      constructor
      · clear lower c; omega
      · clear upper f; omega
  · have ew : w = A+1 := by rw [hw,Lvec_lt h0,if_pos (by omega)]
    have ev : v = A := by rw [hv,Lvec_lt h1,if_neg (by omega)]
    have q := Qk_R1a (by omega) hk hp
    have p := vK_eq_zero hp
    have r := vK_eq_two (show (k+1+A)%2 = 1 by omega)
    simp only [InBoxR, InBoxC, Rlo, Rhi, Chi, Clo, if_pos h0, if_pos h1,
      RloHalf_of_v0 p, RhiHalf_of_v0 p, RloHalf_of_v2 r, RhiHalf_of_v2 r,
      CloHalf_of_v0 p, ChiHalf_of_v0 p, CloHalf_of_v2 r, ChiHalf_of_v2 r, loK]
    constructor
    · rintro ⟨h,bx⟩
      refine ⟨by omega, ?_⟩
      intro j hj
      have a := bx j (by omega)
      have d := bx (j+1) (by omega)
      have c := (hc.2 j j (by omega) hj).1 (by simp [show ¬w < v by omega])
      have f := (hc.2 (j+1) j (by omega) hj).2 (by simp [show ¬w < v by omega])
      have y := pref_le_two_mul (cutBound hc (Or.inl (by omega))) hj
      have z := pref_add_le (cutBound hc (Or.inl (by omega))) hj
      have x := d.2.trans (min_le_left _ _)
      have l := d.1
      clear a d c hp p r n m
      exact ⟨max_le (by omega) (by omega), le_min y (by omega)⟩
    · rintro ⟨h,bx⟩
      refine ⟨by omega, ?_⟩
      intro j hj
      have z := pref_mono (s := s) hj
      have y := pref_add_le hs hj
      have x := pref_le_two_mul hs hj
      by_cases e : j = 0
      · subst j; omega
      by_cases g : j = w
      · subst j; omega
      have a := bx j (by omega)
      have d := bx (j-1) (by omega)
      have c := (hc.2 j j hj (by omega)).1 (by simp [show ¬w < v by omega])
      have f := (hc.2 j (j-1) hj (by omega)).2 (by simp [show ¬w < v by omega]; omega)
      have el : (Lvec A k - nK A k)/2 = (Lvec A (k+1) - nK A (k+1))/2 + 1 := by omega
      rw [el]
      have lower := a.1
      have upper := d.2
      clear a d hp p r n m el
      constructor
      · clear lower c; omega
      · clear upper f; omega

private theorem bothCut {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2*A-1)
    {s : Fin (Lvec A k) → ℕ} {b : Fin (Lvec A (k+1)) → ℕ}
    {u : Fin (Lvec A k) → Bool} (hm : realisedMask (t := tK A k) s b u) :
    (InBoxR A k s → InBoxR A (k+1) b) ∧ (InBoxC A (k+1) b → InBoxC A k s) := by
  by_cases e : k = A-1
  · refine ⟨?_, bwdC_R2 hA e hm⟩
    intro h
    have eq : k+1 = A := by omega
    have q := Qk_R2 hA
    have p : vK A (A-1) = 2 := vK_eq_two (by omega)
    have l : Lvec A (A-1) = A := by rw [Lvec_lt (by omega), if_neg (by omega)]
    have n := nK_lt (by omega : 1 ≤ A) (show A-1 < A by omega)
    have z : loK A (A-1) = 0 := by unfold loK; omega
    have m : kMir A (k+1) = A-1 := by unfold kMir; omega
    have t := lemmaP_total hm
    rw [h.1, ← Qstep hA hk] at t
    refine ⟨t, ?_⟩
    intro j hj
    have a := pref_mono (s := b) hj
    have r : Qk A (k+1) = 1 := eq.symm ▸ Qk_R3 (by omega : 1 ≤ A)
    have w : Lvec A (k+1) = A := by rw [eq,Lvec_self]
    simp only [Rlo,Rhi,if_neg (show ¬ k+1 < A by omega),m,CloHalf,ChiHalf,if_pos p,z]
    by_cases hj0 : j = 0
    · subst j; rw [pref_zero]; omega
    by_cases hjw : j = Lvec A (k+1)
    · subst j; omega
    omega
  have hd : Lvec A k = Lvec A (k+1)+1 ∨ Lvec A (k+1) = Lvec A k+1 := by
    unfold Lvec; split_ifs <;> omega
  have c := maskCut hm (by have := Lvec_ge A (k+1); omega) hd
    (by unfold tK; split_ifs <;> omega)
  by_cases h : k < A-1
  · exact halfCut hA h rfl rfl c hm.1
  have h0 : A ≤ k := by omega
  have h1 : A ≤ k+1 := by omega
  have h2 : k+1 ≤ 2*A-1 := by omega
  have h3 : k ≤ 2*A-1 := by omega
  have hr : kMir A (k+1) < A-1 := by unfold kMir; omega
  have he : kMir A (k+1)+1 = kMir A k := by unfold kMir; omega
  have hb := cutBound c hd
  have hh := halfCut hA hr (Lvec_symm A (k+1) h2).symm
    (show Lvec A k = Lvec A (kMir A (k+1)+1) by rw [he]; exact (Lvec_symm A k h3).symm)
    (cutMirror c hd hm.1) (dagger_le_two hb)
  rw [he] at hh
  constructor
  · intro a
    have d := inBoxR_mirror_of_half hA h1 h2 (dagger_le_two hb)
      (hh.2 (inBoxR_mirror_inv hA h0 h3 hm.1 a))
    rwa [dagger_dagger hb] at d
  · intro a
    have d := inBoxC_of_inBoxR_mirror (by omega : 1 ≤ A) h0 h3 rfl (dagger_le_two hm.1)
      (hh.1 (inBoxC_mirror_inv hA h1 h2 hb a))
    rwa [dagger_dagger hm.1] at d

theorem FwdRHyp_of_box (A : ℕ) (hA : 2 ≤ A) : FwdRHyp A := by
  intro k hk s b u hm
  exact (bothCut hA hk hm).1

theorem BwdCHyp_of_box (A : ℕ) (hA : 2 ≤ A) : BwdCHyp A := by
  intro k hk s b u hm
  exact (bothCut hA hk hm).2

#print axioms FwdRHyp_of_box
#print axioms BwdCHyp_of_box
#print axioms bwdC_R2
#print axioms KHyp_of_box

end ConjAW
