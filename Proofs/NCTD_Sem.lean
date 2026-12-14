import Proofs.NCTD_Top

/-!
# r41 NCTD：充分性与必要性共用的语义辅助

前缀 N 的坐标记 `β = N % k`、`q = N / k`。键只经 `ℓ = [q % b = c]` 与
`μ = occ(q) % M` 依赖 q（`ncKey_xsOf`）。读一位 d 后 `β'' = (bβ+d) % k`、
`q'' = q·b + κ`，`κ = (bβ+d)/k`（`succ_split`、`key_succ`）；`κ = c` 的判据是
`carry_c_iff`。对齐常数：`t + L1 = k`（`t_add_L1`），`δ + k = b·L1`（`delta_add_k`），
`t = (B−1)·K0 + s_t`（`t_div_mod`），顶层 `β > t` 必有 `β/K0 = B−1`（`gt_div`）。
本模块 0 sorry。
-/

namespace NCTD

open EJC28P12

lemma kpos_nc (b k : ℕ) (hk1 : ¬ b ∣ k) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact absurd (dvd_zero b) hk1
  · exact h

/-- `t ≥ 1`。 -/
lemma thresh_pos_nc (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    0 < TD.thresh b k := by
  have hkpos := kpos_nc b k hk1
  have hB2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk2' : 2 ≤ k := le_trans hB2 (Nat.le_of_dvd hkpos hBdk)
  unfold TD.thresh
  exact Nat.div_pos (by
    have h1 : 2 * (b - 1) ≤ k * (b - 1) := Nat.mul_le_mul_right _ hk2'
    omega) (by omega)

lemma xsOf_cnt (b M q : ℕ) : (TD.xsOf b M q).2.2 = TD.occTD b q % M := by
  by_cases hq : q = 0
  · subst hq
    rw [TD.xsOf_zero, TD.occTD_zero, Nat.zero_mod]
  · rw [TD.xsOf, if_neg hq]

lemma xsOf_kmp (b M q : ℕ) (hb : 2 ≤ b) :
    (TD.xsOf b M q).2.1 = if q % b = b - 1 then 1 else 0 := by
  by_cases hq : q = 0
  · subst hq
    have h0 : ¬ ((0:ℕ) = b - 1) := by omega
    rw [TD.xsOf_zero, Nat.zero_mod, if_neg h0]
  · rw [TD.xsOf, if_neg hq]

/-- 键化成 `(1, ℓ, μ)` 形（U 用 `ncKey_U_eq`）。 -/
lemma ncKey_xsOf (b M R k r β q : ℕ) (hb : 2 ≤ b) :
    ncKey b M R k r β (TD.xsOf b M q) =
      ncKey b M R k r β (1, (if q % b = b - 1 then 1 else 0), TD.occTD b q % M) := by
  by_cases hq : q = 0
  · subst hq
    have h0 : ¬ ((0:ℕ) = b - 1) := by omega
    rw [TD.xsOf_zero, Nat.zero_mod, if_neg h0, TD.occTD_zero, Nat.zero_mod]
    exact ncKey_U_eq b M R k r β
  · rw [TD.xsOf, if_neg hq]

/-- 读首位：`d :: w ∈ q(N) ↔ w ∈ q(N·b+d)`。 -/
lemma mem_cons_qTD (b M R m r N d : ℕ) (hd : d < b) (w : List (Fin b)) :
    ((⟨d, hd⟩ : Fin b) :: w) ∈ TD.qTD b M R m r N ↔ w ∈ TD.qTD b M R m r (N * b + d) := by
  have hv : val b ((⟨d, hd⟩ : Fin b) :: w) = d * b ^ w.length + val b w := by
    have h := val_append b [(⟨d, hd⟩ : Fin b)] w
    rw [List.singleton_append] at h
    rw [h, val_singleton_eq]
  rw [TD.mem_qTD_iff, TD.mem_qTD_iff, hv, List.length_cons]
  have e : N * b ^ (w.length + 1) + (d * b ^ w.length + val b w) =
      (N * b + d) * b ^ w.length + val b w := by ring
  rw [e]

lemma succ_split (b k N d : ℕ) (hk : 0 < k) :
    (N * b + d) % k = (b * (N % k) + d) % k ∧
    (N * b + d) / k = (N / k) * b + (b * (N % k) + d) / k := by
  have hdecomp : N = k * (N / k) + N % k := (Nat.div_add_mod N k).symm
  constructor
  · have h1 : N * b + d = (b * (N % k) + d) + k * (b * (N / k)) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.add_mul_mod_self_left]
  · have h1 : N * b + d = k * (b * (N / k)) + (b * (N % k) + d) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.mul_add_div hk]
    ring

lemma carry_lt_b (b k β d : ℕ) (hk : 0 < k) (hβ : β < k) (hd : d < b) :
    (b * β + d) / k < b := by
  rw [Nat.div_lt_iff_lt_mul hk]
  have h1 : b * (β + 1) ≤ b * k := Nat.mul_le_mul_left b hβ
  have h2 : b * (β + 1) = b * β + b := by ring
  omega

/-- 进位为 c 当且仅当 `β > t`，或 `β = t` 且 `d ≥ δ`。 -/
lemma carry_c_iff (b k β d : ℕ) (hb : 3 ≤ b) (hk : 0 < k) (hβ : β < k) (hd : d < b) :
    (b * β + d) / k = b - 1 ↔
      (TD.thresh b k < β ∨ (β = TD.thresh b k ∧ k * (b - 1) - b * TD.thresh b k ≤ d)) := by
  rw [TD.carry_eq_c_iff b k β d hβ hd]
  obtain ⟨h1, h2⟩ := thresh_bounds_nc b k hb hk
  have hub : b * β + d < k * b := by
    have h3 : b * (β + 1) ≤ b * k := Nat.mul_le_mul_left b hβ
    have h4 : b * (β + 1) = b * β + b := by ring
    have h5 : b * k = k * b := Nat.mul_comm _ _
    omega
  constructor
  · rintro ⟨hlo, -⟩
    rcases lt_trichotomy β (TD.thresh b k) with hlt | heq | hgt
    · exfalso
      have h3 : b * (β + 1) ≤ b * TD.thresh b k := Nat.mul_le_mul_left b hlt
      have h4 : b * (β + 1) = b * β + b := by ring
      omega
    · right
      refine ⟨heq, ?_⟩
      subst heq
      omega
    · left; exact hgt
  · rintro (hgt | ⟨heq, hδ⟩)
    · refine ⟨?_, hub⟩
      have h3 : b * (TD.thresh b k + 1) ≤ b * β := Nat.mul_le_mul_left b hgt
      have h4 : b * (TD.thresh b k + 1) = b * TD.thresh b k + b := by ring
      omega
    · refine ⟨?_, hub⟩
      subst heq
      omega

/-- 同 s 的两层读同一位数后落在同一层。 -/
lemma succ_same (b k β β' d : ℕ) (hk3 : Bpart b k ∣ b) (hkpos : 0 < k)
    (hs : β % (k / Bpart b k) = β' % (k / Bpart b k)) :
    (b * β + d) % k = (b * β' + d) % k := by
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hK0 : (k / Bpart b k) * Bpart b k = k := Nat.div_mul_cancel hBdk
  rw [succ_mod_k_of_s b k β d hk3 hK0, succ_mod_k_of_s b k β' d hk3 hK0, hs]

lemma t_add_L1 (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    TD.thresh b k + L1nc b k = k := by
  obtain ⟨h1, h2, h3⟩ := t_eq b k hb hk1 hk2 hk3
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hkpos := kpos_nc b k hk1
  have hBpos : 0 < Bpart b k := Nat.gcd_pos_of_pos_left _ hkpos
  have hle : k / Bpart b k ≤ Bpart b k * (k / Bpart b k) := Nat.le_mul_of_pos_left _ hBpos
  have hL : L1nc b k = ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := rfl
  omega

lemma L1_pos (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    1 ≤ L1nc b k ∧ L1nc b k ≤ k / Bpart b k :=
  ⟨(t_eq b k hb hk1 hk2 hk3).2.1, (t_eq b k hb hk1 hk2 hk3).2.2⟩

/-- `δ + k = b·L1`（`δ = k(b−1) − b·t`）。 -/
lemma delta_add_k (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    k * (b - 1) - b * TD.thresh b k + k = b * L1nc b k := by
  have hkpos := kpos_nc b k hk1
  obtain ⟨h1, -⟩ := thresh_bounds_nc b k hb hkpos
  have htl := t_add_L1 b k hb hk1 hk2 hk3
  have h2 : b * (TD.thresh b k + L1nc b k) = b * k := by rw [htl]
  have h3 : b * (TD.thresh b k + L1nc b k) = b * TD.thresh b k + b * L1nc b k := by ring
  have h4 : k * (b - 1) + k = k * b := by
    have hb1 : b - 1 + 1 = b := by omega
    calc k * (b - 1) + k = k * (b - 1 + 1) := by ring
      _ = k * b := by rw [hb1]
  have h5 : b * k = k * b := Nat.mul_comm _ _
  omega

lemma sT_le_sStar (b k : ℕ) (hb : 3 ≤ b) : sT b k ≤ sStar b k := by
  have h : L2nc b k ≤ L1nc b k := by
    unfold L2nc
    by_cases hL : L1nc b k = 0
    · rw [hL]
      have : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · apply Nat.div_le_of_le_mul
      have e : b * L1nc b k = L1nc b k + (b - 1) * L1nc b k := by
        have hb1 : b - 1 + 1 = b := by omega
        calc b * L1nc b k = (b - 1 + 1) * L1nc b k := by rw [hb1]
          _ = L1nc b k + (b - 1) * L1nc b k := by ring
      have e2 : b - 1 ≤ (b - 1) * L1nc b k := Nat.le_mul_of_pos_right _ (by omega)
      omega
  unfold sT sStar
  omega

/-- `t = (B−1)·K0 + s_t`：`t/K0 = B−1`、`t%K0 = s_t`。 -/
lemma t_div_mod (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    TD.thresh b k / (k / Bpart b k) = Bpart b k - 1 ∧
      TD.thresh b k % (k / Bpart b k) = sT b k := by
  have hkpos := kpos_nc b k hk1
  have hB2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  obtain ⟨hL1, hL1K⟩ := L1_pos b k hb hk1 hk2 hk3
  have htl := t_add_L1 b k hb hk1 hk2 hk3
  have hK0pos : 0 < k / Bpart b k := by omega
  have hdec : Bpart b k * (k / Bpart b k) =
      (k / Bpart b k) * (Bpart b k - 1) + k / Bpart b k := by
    have hB1 : Bpart b k - 1 + 1 = Bpart b k := by omega
    calc Bpart b k * (k / Bpart b k) = (Bpart b k - 1 + 1) * (k / Bpart b k) := by rw [hB1]
      _ = (k / Bpart b k) * (Bpart b k - 1) + k / Bpart b k := by ring
  have ht : TD.thresh b k = (k / Bpart b k - L1nc b k) + (k / Bpart b k) * (Bpart b k - 1) := by
    omega
  have hlt : k / Bpart b k - L1nc b k < k / Bpart b k := by omega
  constructor
  · rw [ht, Nat.add_mul_div_left _ _ hK0pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rfl

/-- 顶层 `β > t`：`β/K0 = B−1`，`s > s_t`，`β = (B−1)·K0 + s`。 -/
lemma gt_div (b k β : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hβ : β < k) (hgt : TD.thresh b k < β) :
    β / (k / Bpart b k) = Bpart b k - 1 ∧ sT b k < β % (k / Bpart b k) := by
  have hkpos := kpos_nc b k hk1
  have hB2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  obtain ⟨hL1, hL1K⟩ := L1_pos b k hb hk1 hk2 hk3
  have htl := t_add_L1 b k hb hk1 hk2 hk3
  have hK0pos : 0 < k / Bpart b k := by omega
  have hdec : Bpart b k * (k / Bpart b k) =
      (k / Bpart b k) * (Bpart b k - 1) + k / Bpart b k := by
    have hB1 : Bpart b k - 1 + 1 = Bpart b k := by omega
    calc Bpart b k * (k / Bpart b k) = (Bpart b k - 1 + 1) * (k / Bpart b k) := by rw [hB1]
      _ = (k / Bpart b k) * (Bpart b k - 1) + k / Bpart b k := by ring
  have hβdec : β = (β - (k / Bpart b k) * (Bpart b k - 1)) +
      (k / Bpart b k) * (Bpart b k - 1) := by omega
  have hlt : β - (k / Bpart b k) * (Bpart b k - 1) < k / Bpart b k := by omega
  have hsT : sT b k = k / Bpart b k - L1nc b k := rfl
  constructor
  · rw [hβdec, Nat.add_mul_div_left _ _ hK0pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [hβdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, hsT]
    omega

/-- 同 s 的两个顶层态相同。 -/
lemma gt_unique (b k β β' : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hβ : β < k) (hβ' : β' < k) (hgt : TD.thresh b k < β) (hgt' : TD.thresh b k < β')
    (hs : β % (k / Bpart b k) = β' % (k / Bpart b k)) : β = β' := by
  have h1 := (gt_div b k β hb hk1 hk2 hk3 hβ hgt).1
  have h2 := (gt_div b k β' hb hk1 hk2 hk3 hβ' hgt').1
  have e1 := Nat.div_add_mod β (k / Bpart b k)
  have e2 := Nat.div_add_mod β' (k / Bpart b k)
  rw [h1] at e1
  rw [h2] at e2
  omega

/-- `L1 = 1` 时没有顶层态（`t = k−1`）。 -/
lemma no_gt_of_L1 (b k β : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hβ : β < k) (hgt : TD.thresh b k < β) : 1 < L1nc b k := by
  have htl := t_add_L1 b k hb hk1 hk2 hk3
  omega

/-- t 层读 `d ≥ δ`：后继 `= d − δ`。 -/
lemma t_succ_ge (b k d : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hd : d < b) (hδ : k * (b - 1) - b * TD.thresh b k ≤ d) :
    (b * TD.thresh b k + d) % k = d - (k * (b - 1) - b * TD.thresh b k) ∧
      d - (k * (b - 1) - b * TD.thresh b k) < k := by
  have hkpos := kpos_nc b k hk1
  obtain ⟨h1, -⟩ := thresh_bounds_nc b k hb hkpos
  have hdk := delta_add_k b k hb hk1 hk2 hk3
  obtain ⟨hL1, -⟩ := L1_pos b k hb hk1 hk2 hk3
  have hbL : b ≤ b * L1nc b k := Nat.le_mul_of_pos_right _ (by omega)
  have hlt : d - (k * (b - 1) - b * TD.thresh b k) < k := by omega
  refine ⟨?_, hlt⟩
  have e : b * TD.thresh b k + d = (d - (k * (b - 1) - b * TD.thresh b k)) + k * (b - 1) := by
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `L1 ≥ 2` 时 t 层读 `d ≥ δ` 落在 t 以下。 -/
lemma t_succ_ge_lt (b k d : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hd : d < b) (hL : 1 < L1nc b k) :
    d - (k * (b - 1) - b * TD.thresh b k) < TD.thresh b k := by
  have hdk := delta_add_k b k hb hk1 hk2 hk3
  have htl := t_add_L1 b k hb hk1 hk2 hk3
  have e : b * L1nc b k = b * (L1nc b k - 1) + b := by
    have hq : L1nc b k - 1 + 1 = L1nc b k := by omega
    calc b * L1nc b k = b * (L1nc b k - 1 + 1) := by rw [hq]
      _ = b * (L1nc b k - 1) + b := by ring
  have e2 : 3 * (L1nc b k - 1) ≤ b * (L1nc b k - 1) := Nat.mul_le_mul_right _ hb
  have ht0 := thresh_pos_nc b k hb hk1 hk2 hk3
  omega

/-- `L1 = 1` 时 t 层读 `c` 回到 t。 -/
lemma t_succ_top (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hL : L1nc b k = 1) :
    (b * TD.thresh b k + (b - 1)) % k = TD.thresh b k ∧
      k * (b - 1) - b * TD.thresh b k ≤ b - 1 := by
  have hdk := delta_add_k b k hb hk1 hk2 hk3
  have htl := t_add_L1 b k hb hk1 hk2 hk3
  rw [hL] at hdk htl
  have hkpos := kpos_nc b k hk1
  have hδ : 1 ≤ k * (b - 1) - b * TD.thresh b k :=
    (delta_pos_nc b k hb hk1 hk2 hk3).1
  have hge : k * (b - 1) - b * TD.thresh b k ≤ b - 1 := by omega
  refine ⟨?_, hge⟩
  have h := (t_succ_ge b k (b - 1) hb hk1 hk2 hk3 (by omega) hge).1
  rw [h]
  omega

/-- t 层读 `d = δ` 落在 0（`< t`）。 -/
lemma t_succ_delta (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    (b * TD.thresh b k + (k * (b - 1) - b * TD.thresh b k)) % k = 0 := by
  have h := (t_succ_ge b k (k * (b - 1) - b * TD.thresh b k) hb hk1 hk2 hk3
    (delta_pos_nc b k hb hk1 hk2 hk3).2 le_rfl).1
  rw [h, Nat.sub_self]


/-- `d* = b·L2 − L1 < b`。 -/
lemma dstar_lt (b k : ℕ) (hb : 3 ≤ b) : b * L2nc b k - L1nc b k < b := by
  have h := Nat.div_mul_le_self (L1nc b k + b - 1) b
  have hL2 : L2nc b k = (L1nc b k + b - 1) / b := rfl
  have hc : (L1nc b k + b - 1) / b * b = b * L2nc b k := by rw [hL2, Nat.mul_comm]
  omega

/-- `β < t` 层的键与 ℓ 无关。 -/
lemma key_lt_congr (b M R k r β ℓ1 ℓ2 μ : ℕ) (hμ : μ < M) (hβt : β < TD.thresh b k) :
    ncKey b M R k r β (1, ℓ1, μ) = ncKey b M R k r β (1, ℓ2, μ) := by
  rw [ncKey_lt b M R k r β ℓ1 μ hμ hβt, ncKey_lt b M R k r β ℓ2 μ hμ hβt]

/-- `β > t` 层的键只经 `(μ+ℓ)%M` 与接受位依赖 `(ℓ, μ)`。 -/
lemma key_gt_congr (b M R k r β ℓ1 μ1 ℓ2 μ2 : ℕ) (h1 : μ1 < M) (h2 : μ2 < M)
    (hgt : TD.thresh b k < β)
    (he : (μ1 + ℓ1) % M = (μ2 + ℓ2) % M)
    (ha : (β = r ∧ μ1 = R) ↔ (β = r ∧ μ2 = R)) :
    ncKey b M R k r β (1, ℓ1, μ1) = ncKey b M R k r β (1, ℓ2, μ2) := by
  have hacc : (if β = r ∧ μ1 = R then 1 else 0) = (if β = r ∧ μ2 = R then 1 else 0) := by
    by_cases hc : β = r ∧ μ1 = R
    · rw [if_pos hc, if_pos (ha.1 hc)]
    · rw [if_neg hc, if_neg (fun hc2 => hc (ha.2 hc2))]
  by_cases hiso : L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k
  · rw [ncKey_top_iso b M R k r β ℓ1 μ1 h1 hgt hiso.1 hiso.2,
      ncKey_top_iso b M R k r β ℓ2 μ2 h2 hgt hiso.1 hiso.2, he, hacc]
  · by_cases hcr : sStar b k < β % (k / Bpart b k)
    · rw [ncKey_top_cross b M R k r β ℓ1 μ1 h1 hgt hiso hcr,
        ncKey_top_cross b M R k r β ℓ2 μ2 h2 hgt hiso hcr, he, hacc]
    · rw [ncKey_top_merged b M R k r β ℓ1 μ1 h1 hgt hiso hcr,
        ncKey_top_merged b M R k r β ℓ2 μ2 h2 hgt hiso hcr, he, hacc]

/-- 读 d 后的计数 `μ''`（`κ = c` 且前一态末位为 c 时加 1）。 -/
def muStep (b M k N d : ℕ) : ℕ :=
  (TD.occTD b (N / k) % M +
    (if (b * (N % k) + d) / k = b - 1 ∧ (N / k) % b = b - 1 then 1 else 0)) % M

lemma muStep_nonc (b M k N d : ℕ) (h : ¬ (b * (N % k) + d) / k = b - 1) :
    muStep b M k N d = TD.occTD b (N / k) % M := by
  unfold muStep
  rw [if_neg (fun hc => h hc.1), Nat.add_zero, Nat.mod_mod]

lemma muStep_c (b M k N d : ℕ) (h : (b * (N % k) + d) / k = b - 1) :
    muStep b M k N d =
      (TD.occTD b (N / k) % M + (if (N / k) % b = b - 1 then 1 else 0)) % M := by
  unfold muStep
  by_cases hq : (N / k) % b = b - 1
  · rw [if_pos ⟨h, hq⟩, if_pos hq]
  · rw [if_neg (fun hc => hq hc.2), if_neg hq]

lemma succ_sem (b M k N d : ℕ) (hb : 3 ≤ b) (hk : 0 < k) (hd : d < b) :
    TD.occTD b ((N * b + d) / k) % M = muStep b M k N d ∧
    ((N * b + d) / k) % b = (b * (N % k) + d) / k := by
  obtain ⟨-, hq⟩ := succ_split b k N d hk
  have hκ := carry_lt_b b k (N % k) d hk (Nat.mod_lt _ hk) hd
  rw [hq]
  constructor
  · unfold muStep
    rw [TD.occTD_mul_add b (N / k) _ (by omega) hκ, Nat.mod_add_mod]
  · rw [Nat.add_comm ((N / k) * b), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hκ]

/-- 后继键的 `(1, ℓ, μ)` 形：`ℓ = [κ = c]`、`μ = muStep`。 -/
lemma key_succ (b M R k r N d : ℕ) (hb : 3 ≤ b) (hk : 0 < k) (hd : d < b) :
    ncKey b M R k r ((N * b + d) % k) (TD.xsOf b M ((N * b + d) / k)) =
      ncKey b M R k r ((b * (N % k) + d) % k)
        (1, (if (b * (N % k) + d) / k = b - 1 then 1 else 0), muStep b M k N d) := by
  obtain ⟨hm, -⟩ := succ_split b k N d hk
  obtain ⟨ho, hmb⟩ := succ_sem b M k N d hb hk hd
  rw [hm, ncKey_xsOf b M R k r _ _ (by omega), ho, hmb]

lemma muStep_congr (b M k N N' d : ℕ) (hlay : N % k = N' % k)
    (hocc : TD.occTD b (N / k) % M = TD.occTD b (N' / k) % M)
    (hq : (N / k) % b = b - 1 ↔ (N' / k) % b = b - 1) :
    muStep b M k N d = muStep b M k N' d := by
  unfold muStep
  rw [hlay, hocc]
  by_cases hk : (b * (N' % k) + d) / k = b - 1
  · by_cases h1 : (N / k) % b = b - 1
    · rw [if_pos ⟨hk, h1⟩, if_pos ⟨hk, hq.1 h1⟩]
    · rw [if_neg (fun hc => h1 hc.2), if_neg (fun hc => h1 (hq.2 hc.2))]
  · rw [if_neg (fun hc => hk hc.1), if_neg (fun hc => hk hc.1)]

lemma tup5 {a b c d e a' b' c' d' e' : ℕ}
    (h : ((a, b, c, d, e) : ℕ × ℕ × ℕ × ℕ × ℕ) = (a', b', c', d', e')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' :=
  ⟨congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) h,
    congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) h,
    congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) h,
    congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) h,
    congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) h⟩

lemma succHits_of (b k r s d : ℕ) (hd : d < b) (h : (b * s + d) % k = r) :
    succHits b k r s = true := by
  unfold succHits
  rw [List.any_eq_true]
  exact ⟨d, List.mem_range.2 hd, decide_eq_true h⟩

/-- 键的第四分量是接受位。 -/
lemma ncKey_acc (b M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) :
    (ncKey b M R k r β xs).2.2.2.1 = accNC R r β xs := by
  simp only [ncKey]
  split_ifs <;> rfl

lemma accNC_xsOf (b M R k r N : ℕ) :
    accNC R r (N % k) (TD.xsOf b M (N / k)) =
      if N % k = r ∧ TD.occTD b (N / k) % M = R then 1 else 0 := by
  unfold accNC cntOf
  rw [TD.xsOf_cnt_eq, xsOf_cnt]

lemma mod_target (M R μ x : ℕ) (hμ : μ < M) (hR : R < M) (hx : x % M = (R + M - μ) % M) :
    (μ + x) % M = R := by
  rw [← Nat.add_mod_mod, hx, Nat.add_mod_mod]
  have e : μ + (R + M - μ) = R + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hR]

lemma mod_cancel (M R a a' x : ℕ) (h1 : (a + x) % M = R) (h2 : (a' + x) % M = R) :
    a % M = a' % M := by
  have h : a + x ≡ a' + x [MOD M] := by unfold Nat.ModEq; rw [h1, h2]
  exact Nat.ModEq.add_right_cancel' x h


lemma carry_nonc_lt (b k β d : ℕ) (hb : 3 ≤ b) (hk : 0 < k) (hβ : β < k) (hd : d < b)
    (hlt : β < TD.thresh b k) : ¬ (b * β + d) / k = b - 1 := by
  intro hc
  rw [carry_c_iff b k β d hb hk hβ hd] at hc
  rcases hc with h1 | ⟨h1, -⟩ <;> omega

lemma carry_c_gt (b k β d : ℕ) (hb : 3 ≤ b) (hk : 0 < k) (hβ : β < k) (hd : d < b)
    (hgt : TD.thresh b k < β) : (b * β + d) / k = b - 1 :=
  (carry_c_iff b k β d hb hk hβ hd).2 (Or.inl hgt)

lemma carry_t (b k d : ℕ) (hb : 3 ≤ b) (hk : 0 < k) (htk : TD.thresh b k < k) (hd : d < b) :
    (b * TD.thresh b k + d) / k = b - 1 ↔ k * (b - 1) - b * TD.thresh b k ≤ d := by
  rw [carry_c_iff b k _ d hb hk htk hd]
  constructor
  · rintro (h1 | ⟨-, h1⟩)
    · omega
    · exact h1
  · intro h1; exact Or.inr ⟨rfl, h1⟩

lemma thresh_lt_k_nc (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) : TD.thresh b k < k := by
  have h1 := t_add_L1 b k hb hk1 hk2 hk3
  have h2 := (L1_pos b k hb hk1 hk2 hk3).1
  omega

end NCTD
