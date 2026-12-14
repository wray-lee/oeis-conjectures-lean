import Proofs.TD_Coprime
import Proofs.NCTD_Key
import Mathlib.Data.Set.Card

/-!
# r41 NCTD：命中区间与必要性（proof.md Lemma C）

本模块 0 sorry。命中构造 `hit_upper`/`hit_lower`/`hitting_eps`（复用 TD 无互素的
`TD.window_occTD`），接受/反读框架 `accept_frame`/`readback_frame`，同层记录值分离
`necc_val_eq`，可达性 `ncKey_reachable`。必要性的其余部分（`necc_s_eq`、`necc_t_eq`、
`ncKey_necc` 等）在 `NCTD_Necc`。
-/

namespace NCTD

open EJC28P12

/- 【可复用提示，已证】`TD.hitting_coreTD`（TD_Coprime.lean:545）：
`∃ s u, u<b^s ∧ (β*b^s+u)%k=r ∧ occTD b ((β*b^s+u)/k)%M=y ∧ k+1≤s`，
假设 `hb:3≤b, hkpos:0<k, hβ:β<k, hr:r<k, hM:2≤M, hy:y<M` —— 无 `Nat.Coprime`。引用形见 `TD_Coprime.lean:545-555` 签名。
`TD.window_occTD`（:462）同样无互素。两者在填充轮直接复用，不重证。 -/

/-- 上侧命中构造（Round 5）：取窗口点 d 于 `lo≈β·B/k`，得 u < b^(s-1)（强 ε=0 侧）。
仿 `TD.hitting_coreTD` 体，s 加大备用界。 -/
lemma hit_upper (b k r β y M : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k) (hβ : β < k)
    (hr : r < k) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧
      TD.occTD b ((β * b ^ s + u) / k) % M = y ∧ k + 3 ≤ s ∧ u < b ^ (s - 1) := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * (k * b ^ P) + 2 * k + 2 with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ s := ⟨_, rfl⟩
  have hs1 : s - 1 = P + 2 * (k * b ^ P) + 2 * k + 1 := by omega
  have hZgt : s - 1 < b ^ (s - 1) := Nat.lt_pow_self (by omega)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * B) k hkpos
  obtain ⟨d, hd1, hd2, hdchi⟩ := TD.window_occTD b M lo y hb hM0 hy
  have hkd : k * lo ≤ k * d := Nat.mul_le_mul_left k hd1
  have hkd1 : k * (d + 1) ≤ k * lo + 2 * (k * b ^ P) := by
    have hd1' : d + 1 ≤ lo + 2 * b ^ P := by
      have h2P : 2 * b ^ P = 2 * b ^ (4 * M + 4) := rfl
      omega
    have h := Nat.mul_le_mul_left k hd1'
    have e : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
    rw [e] at h
    exact h
  obtain ⟨u, hu⟩ : ∃ u, u = k * d + r - β * B := ⟨_, rfl⟩
  have hβB : β * B ≤ k * d + r := by omega
  have hsum : β * B + u = k * d + r := by omega
  have hswap : k * (d + 1) = k * d + k := by ring
  have huZ : u < b ^ (s - 1) := by omega
  have hsB : s < B := by rw [hB]; exact Nat.lt_pow_self (by omega)
  have hZB : b ^ (s - 1) ≤ B := by
    rw [hB, show s = (s - 1) + 1 from by omega, pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hu' : u < B := lt_of_lt_of_le huZ hZB
  refine ⟨s, u, by rw [← hB]; exact hu', ?_, ?_, by omega, huZ⟩
  · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
    exact hdchi

/-- 下侧命中构造（Round 5）：取窗口点 d，于 `(β·B+X)/k+1` 起，强制 u ≥ X=(b-1)·b^(s-1)。 -/
lemma hit_lower (b k r β y M : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k) (hβ : β < k)
    (hr : r < k) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧
      TD.occTD b ((β * b ^ s + u) / k) % M = y ∧ k + 3 ≤ s ∧
      (b - 1) * b ^ (s - 1) ≤ u := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 4 with hPdef
  set s := P + 2 * (k * b ^ P) + 2 * k + 2 with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ s := ⟨_, rfl⟩
  have hs1 : s - 1 = P + 2 * (k * b ^ P) + 2 * k + 1 := by omega
  have hZgt : s - 1 < b ^ (s - 1) := Nat.lt_pow_self (by omega)
  set X : ℕ := (b - 1) * b ^ (s - 1) with hXdef
  have hXZ : X + b ^ (s - 1) = B := by
    rw [hB, show s = (s - 1) + 1 from by omega, pow_succ]
    have hb1 : b - 1 + 1 = b := by omega
    calc (b - 1) * b ^ (s - 1) + b ^ (s - 1) = ((b - 1) + 1) * b ^ (s - 1) := by ring
      _ = b * b ^ (s - 1) := by rw [hb1]
      _ = b ^ (s - 1) * b := by ring
  set lo : ℕ := (β * B + X) / k + 1 with hlodef
  have hdm := Nat.div_add_mod (β * B + X) k
  have hmodlt : (β * B + X) % k < k := Nat.mod_lt _ hkpos
  have hlo_eq : k * lo = k * ((β * B + X) / k) + k := by rw [hlodef]; ring
  have hlo_gt : β * B + X < k * lo := by omega
  have hlo_le : k * lo ≤ β * B + X + k := by omega
  obtain ⟨d, hd1, hd2, hdchi⟩ := TD.window_occTD b M lo y hb hM0 hy
  have hkd : k * lo ≤ k * d := Nat.mul_le_mul_left k hd1
  have hkd1 : k * (d + 1) ≤ k * lo + 2 * (k * b ^ P) := by
    have hd1' : d + 1 ≤ lo + 2 * b ^ P := by
      have h2P : 2 * b ^ P = 2 * b ^ (4 * M + 4) := rfl
      omega
    have h := Nat.mul_le_mul_left k hd1'
    have e : k * (lo + 2 * b ^ P) = k * lo + 2 * (k * b ^ P) := by ring
    rw [e] at h
    exact h
  obtain ⟨u, hu⟩ : ∃ u, u = k * d + r - β * B := ⟨_, rfl⟩
  have hβB : β * B ≤ k * d + r := by omega
  have hsum : β * B + u = k * d + r := by omega
  have hswap : k * (d + 1) = k * d + k := by ring
  have huB : u < B := by omega
  have huX : X ≤ u := by omega
  refine ⟨s, u, by rw [← hB]; exact huB, ?_, ?_, by omega, huX⟩
  · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, add_zero]
    exact hdchi

/-- Lemma C 命中（proof.md:298-326）：对每层 `β`、每目标 `r`、每预设余类 `y`，
存在 `s,u` 使 `u<b^s`、`(β*b^s+u)%k=r`、`occTD b ((β*b^s+u)/k)%M=y`，
且 `u` 在 `β` 要求的 ε 侧：`β>t` 时 `u ≥ (b−1)·b^(s−1)`，`β<t` 时 `u < (b−1)·b^(s−1)`，
`β=t` 时两侧各一（以命题 `∀ β, …` 的与形给出：下界侧结论 `u<b^(s)` 已含，下取大长度 `s ≥ k+3`）。
路线：命中区间 `I_L` 长度 `≥b^L/k−2`，ε 侧子区间长度 `→∞`，含一个 `b^P` 对齐块，
块内用 `TD.window_occTD` 取余类（仿 rs 中 aligned-block 论证）。L。 -/
lemma hitting_eps (b k r β y M : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (hβ : β < k) (hM : 2 ≤ M) (hy : y < M) :
    ∃ s u, u < b ^ s ∧ (β * b ^ s + u) % k = r ∧
      TD.occTD b ((β * b ^ s + u) / k) % M = y ∧ k + 3 ≤ s ∧
      (TD.thresh b k < β → (b - 1) * b ^ (s - 1) ≤ u) ∧
      (β < TD.thresh b k → u < (b - 1) * b ^ (s - 1)) := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  by_cases hgt : TD.thresh b k < β
  · obtain ⟨s, u, hu, hmod, hocc, hsge, huX⟩ :=
      hit_lower b k r β y M hb hkpos hβ hr hM hy
    exact ⟨s, u, hu, hmod, hocc, hsge, fun _ => huX, fun hlt => absurd hlt (by omega)⟩
  · obtain ⟨s, u, hu, hmod, hocc, hsge, huZ⟩ :=
      hit_upper b k r β y M hb hkpos hβ hr hM hy
    have hZle : b ^ (s - 1) ≤ (b - 1) * b ^ (s - 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨s, u, hu, hmod, hocc, hsge, fun h => absurd h hgt, ?_⟩
    intro _
    exact lt_of_lt_of_le huZ hZle

/-- Lemma C(1)（proof.md:330-343）：同商 ⟹ `s` 相同（`N%K0 = N'%K0`）。
路线：`hitting_eps` 配预设余类使第一侧接受；第二侧在 mod K0 上由 `gcd(b,K0)=1`
读出残基不同而拒绝（信号只需 mod K0，不用 mod k 单位）。仿
`TD_Coprime.necc_same_layer_ne`（:661）改 `eq_of_mod_eq_k`（:591，真用互素，不可复用）
为 mod-K0 版 `eq_of_mod_eq_K0`（填充轮新增，归 `NCTD_Hit`）。L。 -/
lemma necc_s_eq_doc_placeholder : True := trivial

/-- effNC 在 xsOf 上与 TD.effCnt 一致（xsOf_cnt/kmp_eq 直接展开）。 -/
lemma effNC_xsOf (b M k β q : ℕ) :
    effNC b M k β (TD.xsOf b M q) =
      ((TD.xsOf b M q).2.2 +
        (TD.xsOf b M q).2.1 * (if TD.thresh b k < β then 1 else 0)) % M := by
  by_cases hq : q = 0
  · subst hq; simp [effNC, TD.xsOf]
  · simp [effNC, TD.xsOf, hq]

/-- carry_at_thresh 的无互素版（Round 5 新增，仿 TD_Coprime.carry_at_thresh，
只用 `thresh_bounds_nc`）。 -/
lemma carry_at_thresh_nc (b k d : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hd : d < b) (hkpos : 0 < k) :
    (b * TD.thresh b k + d) / k = b - 1 ↔ k * (b - 1) - b * TD.thresh b k ≤ d := by
  have htlt : TD.thresh b k < k := by
    unfold TD.thresh
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hkpos
  rw [TD.carry_eq_c_iff b k (TD.thresh b k) d htlt hd]
  obtain ⟨h1, h2⟩ := thresh_bounds_nc b k hb hkpos
  have h2' : b * (TD.thresh b k + 1) = b * TD.thresh b k + b := by ring
  have hub : b * TD.thresh b k + d < k * b := by
    have h3 : b * TD.thresh b k + b ≤ k * b := by
      have h4 : TD.thresh b k + 1 ≤ k := by omega
      calc b * (TD.thresh b k + 1) ≤ b * k := Nat.mul_le_mul_left b h4
        _ = k * b := by ring
    omega
  constructor
  · rintro ⟨hlo, -⟩
    omega
  · intro hge
    constructor
    · omega
    · exact hub

/-- mod-K0 版同余消去（Round 5 新增）：由两式得 `j·b^s ≡ j'·b^s [MOD K0]`，
`gcd(b^s,K0)=1` 消因子得 `j≡j' [MOD K0]`。 -/
lemma eq_of_mod_eq_K0 (b k u j j' r : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hkpos : 0 < k) (hK0pos : 0 < k / Bpart b k)
    (hj : j < k / Bpart b k) (hj' : j' < k / Bpart b k) (s : ℕ)
    (h1 : (j * b ^ s + u) % k = r) (h2 : (j' * b ^ s + u) % k = r) :
    j % (k / Bpart b k) = j' % (k / Bpart b k) := by
  have hcopK0 : Nat.Coprime (k / Bpart b k) b := coprime_K0_b b k hb hk1 hk2 hk3
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hK0dvdk : (k / Bpart b k) ∣ k := ⟨Bpart b k, hk_eq.symm.trans (Nat.mul_comm _ _)⟩
  have hmodeq : j * b ^ s ≡ j' * b ^ s [MOD k / Bpart b k] := by
    have hmodk : (j * b ^ s + u) ≡ (j' * b ^ s + u) [MOD k] := by
      unfold Nat.ModEq
      rw [h1, h2]
    have hcan : j * b ^ s ≡ j' * b ^ s [MOD k] := Nat.ModEq.add_right_cancel' u hmodk
    exact Nat.ModEq.of_dvd hK0dvdk hcan
  have hcop_pow : Nat.Coprime (k / Bpart b k) (b ^ s) := hcopK0.pow_right s
  have hswap : b ^ s * j ≡ b ^ s * j' [MOD k / Bpart b k] := by
    have e1 : b ^ s * j = j * b ^ s := Nat.mul_comm _ _
    have e2 : b ^ s * j' = j' * b ^ s := Nat.mul_comm _ _
    rw [e1, e2]
    exact hmodeq
  have h6 : j ≡ j' [MOD k / Bpart b k] :=
    Nat.ModEq.cancel_left_of_coprime hcop_pow hswap
  unfold Nat.ModEq at h6
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h6
  rw [h6]

/-- acceptance 框架（Round 5 新增）：β≠t 时，命中 (s,u) 若 occ 余类预设为
`(R + M - effNC)%M` 则 wordOfLen s u 被 N 接受。仿 TD `necc_eff_eq` 的
hbnd/h3 模板：首位=c 当且仅当 t<β，故 carryval = kmp·[t<β]，effNC 展开即得。 -/
lemma accept_frame (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hkpos : 0 < k) (hr : r < k) (N : ℕ) (s u : ℕ)
    (hu : u < b ^ s) (hspos : 0 < s)
    (hβh : (N % k) ≠ TD.thresh b k)
    (hmod : ((N % k) * b ^ s + u) % k = r)
    (hocc : TD.occTD b (((N % k) * b ^ s + u) / k) % M =
      (R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M) :
    ∀ v : List (Fin b), v.length = s → EJC28P12.val b v = u →
      v ∈ TD.qTD b M R k r N := by
  intro v hvlen hvval
  rw [TD.accept_of_coord b M R k r N (by omega) hkpos v, hvlen, hvval]
  refine ⟨hmod, ?_⟩
  have hdig := digit_eq_c_iff_nc b k (N % k) s u hb hkpos
    (Nat.mod_lt _ hkpos) hspos hu hβh
  have hbnd : (if (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 ∧
        (TD.xsOf b M (N / k)).2.1 = 1 then 1 else 0) =
      (TD.xsOf b M (N / k)).2.1 * (if TD.thresh b k < (N % k) then 1 else 0) := by
    by_cases hgt : TD.thresh b k < (N % k)
    · have hdigc : (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 := hdig.2 hgt
      rw [if_pos hgt]
      by_cases hk1 : (TD.xsOf b M (N / k)).2.1 = 1
      · rw [if_pos ⟨hdigc, hk1⟩, hk1]
      · have hk0 : (TD.xsOf b M (N / k)).2.1 = 0 := by
          have hlt : (TD.xsOf b M (N / k)).2.1 < 2 := TD.xsOf_kmp_lt b M _
          omega
        rw [if_neg (by simp [hk0]), hk0]
    · have hdigc : ¬ (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 :=
        fun hc => hgt (hdig.1 hc)
      rw [if_neg hgt]
      simp [hdigc]
  rw [hbnd]
  have heffN : effNC b M k (N % k) (TD.xsOf b M (N / k)) =
      ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) % M := effNC_xsOf b M k _ _
  have heq : TD.occTD b (((N % k) * b ^ s + u) / k) =
      M * (TD.occTD b (((N % k) * b ^ s + u) / k) / M) + ((R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M) := by
    have hdm := Nat.div_add_mod (TD.occTD b (((N % k) * b ^ s + u) / k)) M
    rw [hocc] at hdm
    omega
  rw [heq]
  have h3 : (TD.xsOf b M (N / k)).2.2 +
      (M * (TD.occTD b (((N % k) * b ^ s + u) / k) / M) +
        ((R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M)) +
      (TD.xsOf b M (N / k)).2.1 * (if TD.thresh b k < (N % k) then 1 else 0) =
      (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) +
        ((R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M)) +
        M * (TD.occTD b (((N % k) * b ^ s + u) / k) / M) := by ring
  rw [h3, Nat.add_mul_mod_self_left]
  have hmod_eq : (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) +
      ((R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M)) % M =
      (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) % M +
      ((R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M)) % M := by
    have e1 : ((R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M) =
        (R + M - effNC b M k (N % k) (TD.xsOf b M (N / k))) % M := rfl
    rw [Nat.add_mod]
    have e2 : ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) % M =
        (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
          (if TD.thresh b k < (N % k) then 1 else 0)) % M) := rfl
    rw [e2, Nat.mod_mod]
  rw [hmod_eq, ← heffN]
  have hefflt : effNC b M k (N % k) (TD.xsOf b M (N / k)) < M := Nat.mod_lt _ (by omega)
  generalize hEgen : effNC b M k (N % k) (TD.xsOf b M (N / k)) = E
  have hElt : E < M := by
    rw [← hEgen]
    exact Nat.mod_lt _ (by omega)
  have hEle : E ≤ R + M :=
    le_trans (Nat.le_of_lt hElt) (Nat.le_add_left M R)
  have hmodeq : E + ((R + M - E) % M) ≡ R [MOD M] := by
    have h1 : E + ((R + M - E) % M) ≡ E + (R + M - E) [MOD M] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have h2 : E + (R + M - E) = R + M := Nat.add_sub_cancel' hEle
    rw [h2] at h1
    have h3 : R + M ≡ R [MOD M] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    exact h1.trans h3
  unfold Nat.ModEq at hmodeq
  rw [Nat.mod_eq_of_lt hR] at hmodeq
  exact hmodeq


/-- 低位（ε=0）命中时首位数字不是 c。供 t 层 ε=0 侧读回使用。 -/
lemma top_digit_ne_c (b s u : ℕ) (hb : 2 ≤ b) (hs : 0 < s)
    (hu : u < (b - 1) * b ^ (s - 1)) :
    u / b ^ (s - 1) % b ≠ b - 1 := by
  have hdivlt : u / b ^ (s - 1) < b - 1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1))]
    exact hu
  have hdivltb : u / b ^ (s - 1) < b := by omega
  rw [Nat.mod_eq_of_lt hdivltb]
  omega

lemma readback_frame (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hkpos : 0 < k) (hr : r < k) (N : ℕ) (s u : ℕ)
    (hu : u < b ^ s) (hspos : 0 < s)
    (hβh : (N % k) ≠ TD.thresh b k)
    (hacc : ∀ v : List (Fin b), v.length = s → EJC28P12.val b v = u →
      v ∈ TD.qTD b M R k r N)
    (v : List (Fin b)) (hvlen : v.length = s) (hvval : EJC28P12.val b v = u) :
    (effNC b M k (N % k) (TD.xsOf b M (N / k)) +
      TD.occTD b (((N % k) * b ^ s + u) / k)) % M = R := by
  have hmem := hacc v hvlen hvval
  rw [TD.accept_of_coord b M R k r N (by omega) hkpos v, hvlen, hvval] at hmem
  obtain ⟨-, h2⟩ := hmem
  have hdig := digit_eq_c_iff_nc b k (N % k) s u hb hkpos
    (Nat.mod_lt _ hkpos) hspos hu hβh
  have hbnd : (if (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 ∧
        (TD.xsOf b M (N / k)).2.1 = 1 then 1 else 0) =
      (TD.xsOf b M (N / k)).2.1 * (if TD.thresh b k < (N % k) then 1 else 0) := by
    by_cases hgt : TD.thresh b k < (N % k)
    · have hdigc : (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 := hdig.2 hgt
      rw [if_pos hgt]
      by_cases hk1 : (TD.xsOf b M (N / k)).2.1 = 1
      · rw [if_pos ⟨hdigc, hk1⟩, hk1]
      · have hk0 : (TD.xsOf b M (N / k)).2.1 = 0 := by
          have hlt : (TD.xsOf b M (N / k)).2.1 < 2 := TD.xsOf_kmp_lt b M _
          omega
        rw [if_neg (by simp [hk0]), hk0]
    · have hdigc : ¬ (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 :=
        fun hc => hgt (hdig.1 hc)
      rw [if_neg hgt]
      simp [hdigc]
  rw [hbnd] at h2
  have heffN : effNC b M k (N % k) (TD.xsOf b M (N / k)) =
      ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) % M := effNC_xsOf b M k _ _
  have hswap : (TD.xsOf b M (N / k)).2.2 +
      TD.occTD b (((N % k) * b ^ s + u) / k) +
      (TD.xsOf b M (N / k)).2.1 * (if TD.thresh b k < (N % k) then 1 else 0) =
      ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) +
        TD.occTD b (((N % k) * b ^ s + u) / k) := by ring
  rw [hswap] at h2
  have hmodeq : ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) % M +
      (TD.occTD b (((N % k) * b ^ s + u) / k) % M) ≡
      effNC b M k (N % k) (TD.xsOf b M (N / k)) +
        TD.occTD b (((N % k) * b ^ s + u) / k) [MOD M] := by
    unfold Nat.ModEq
    rw [← heffN, Nat.add_mod, Nat.add_mod]
    simp [Nat.mod_mod]
  unfold Nat.ModEq at hmodeq
  have h2mod : (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
        (if TD.thresh b k < (N % k) then 1 else 0)) +
        TD.occTD b (((N % k) * b ^ s + u) / k)) % M = R := h2
  have heq := hmodeq
  rw [Nat.add_mod] at h2mod
  have hgoal : (effNC b M k (N % k) (TD.xsOf b M (N / k)) +
      TD.occTD b (((N % k) * b ^ s + u) / k)) % M = R := by
    have e1 : ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
          (if TD.thresh b k < (N % k) then 1 else 0)) % M +
        (TD.occTD b (((N % k) * b ^ s + u) / k) % M) =
        effNC b M k (N % k) (TD.xsOf b M (N / k)) +
          (TD.occTD b (((N % k) * b ^ s + u) / k) % M) := by
      rw [heffN]
    have h2' : (effNC b M k (N % k) (TD.xsOf b M (N / k)) +
        (TD.occTD b (((N % k) * b ^ s + u) / k) % M)) % M = R := by
      have e2 : (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
            (if TD.thresh b k < (N % k) then 1 else 0)) % M +
          (TD.occTD b (((N % k) * b ^ s + u) / k) % M)) % M = R := by
        have e3 := h2
        rw [Nat.add_mod] at e3
        exact e3
      have e5 : (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
            (if TD.thresh b k < (N % k) then 1 else 0)) % M +
          (TD.occTD b (((N % k) * b ^ s + u) / k) % M)) =
          effNC b M k (N % k) (TD.xsOf b M (N / k)) +
            (TD.occTD b (((N % k) * b ^ s + u) / k) % M) := e1
      rw [e5] at e2
      exact e2
    have e4 : (effNC b M k (N % k) (TD.xsOf b M (N / k)) +
        TD.occTD b (((N % k) * b ^ s + u) / k)) % M =
        (effNC b M k (N % k) (TD.xsOf b M (N / k)) +
          (TD.occTD b (((N % k) * b ^ s + u) / k) % M)) % M := by
      have hmodeq4 : effNC b M k (N % k) (TD.xsOf b M (N / k)) +
          TD.occTD b (((N % k) * b ^ s + u) / k) ≡
          effNC b M k (N % k) (TD.xsOf b M (N / k)) +
            (TD.occTD b (((N % k) * b ^ s + u) / k) % M) [MOD M] := by
        have e6 : TD.occTD b (((N % k) * b ^ s + u) / k) ≡
            TD.occTD b (((N % k) * b ^ s + u) / k) % M [MOD M] :=
          (Nat.mod_modEq _ _).symm
        exact Nat.ModEq.add_left _ e6
      unfold Nat.ModEq at hmodeq4
      exact hmodeq4
    rw [e4]
    exact h2'
  exact hgoal


/-! Lemma C(4)（proof.md:384-391）：`nxt` 不同时一步后缀分离。
路线：`s∈C_r` 时有一位数字 `d` 使 `(b*s+d)%k=r`，`μnext` 的 `[·=R]` 差在到达层 r 立即读出。S/M（一步，`TD.mem_cons_b` 已证可复用）。 -/

/-- 对齐设定下 δ 被 Bpart 整除；连同 `2 ≤ Bpart` 排除 `δ=1`。供 t 层一步后继分支使用。 -/
lemma delta_ne_one_nc (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    k * (b - 1) - b * TD.thresh b k ≠ 1 := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hB2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  have hle : b * TD.thresh b k ≤ k * (b - 1) := (thresh_bounds_nc b k hb hkpos).1
  have hdvd1 : Bpart b k ∣ k * (b - 1) := dvd_mul_of_dvd_left hBdk _
  have hdvd2 : Bpart b k ∣ b * TD.thresh b k := dvd_mul_of_dvd_left hk3 _
  have hdvd : Bpart b k ∣ k * (b - 1) - b * TD.thresh b k := Nat.dvd_sub hdvd1 hdvd2
  intro hδ
  rw [hδ] at hdvd
  have hBle : Bpart b k ≤ 1 := Nat.le_of_dvd one_pos hdvd
  omega

lemma necc_val_eq_doc_placeholder : True := trivial

/-- 反读框架（Round 5 新增）：β≠t、命中 (s,u) 若被 N 接受，则
`(effNC_N + occ)%M = R`（carry 同上由 digit_eq_c_iff_nc 定）。 -/
lemma necc_val_eq (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ) (hβh : N % k ≠ TD.thresh b k)
    (hlayer : N % k = N' % k)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    effNC b M k (N % k) (TD.xsOf b M (N / k)) =
      effNC b M k (N' % k) (TD.xsOf b M (N' / k)) := by
  have hkpos : 0 < k := by
    by_contra hc
    push_neg at hc
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hM0 : 0 < M := by omega
  have hK0pos : 0 < k / Bpart b k := by
    have hBpos : 0 < Bpart b k := by
      unfold Bpart
      exact Nat.gcd_pos_of_pos_left _ hkpos
    have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
    exact Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  by_cases hβh' : (N' % k) ≠ TD.thresh b k
  · set EN := effNC b M k (N % k) (TD.xsOf b M (N / k)) with hENdef
    set EN' := effNC b M k (N' % k) (TD.xsOf b M (N' / k)) with hEN'def
    have hyvdef : (R + M - EN) % M < M := Nat.mod_lt _ hM0
    obtain ⟨s, u, hu, hmod, hocc, hsge, hεgt, hεlt⟩ :=
      hitting_eps b k r (N % k) ((R + M - EN) % M) M hb hk1 hk2 hk3 hr (Nat.mod_lt _ hkpos) hM
        hyvdef
    have hspos : 0 < s := by omega
    have hε : (u / b ^ (s - 1)) % b = b - 1 ↔ TD.thresh b k < (N % k) := by
      by_cases hgt : TD.thresh b k < (N % k)
      · have hle : (b - 1) * b ^ (s - 1) ≤ u := hεgt hgt
        have hlt : u / b ^ (s - 1) < b := by
          have hpow : b ^ s = b * b ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 from by omega]
            rw [pow_succ, Nat.mul_comm]
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1))]
          have hcomm : b * b ^ (s - 1) = b ^ s := hpow.symm
          rw [hcomm]
          exact hu
        have hmod2 : (u / b ^ (s - 1)) % b = u / b ^ (s - 1) := Nat.mod_eq_of_lt hlt
        rw [hmod2]
        have hge2 : b - 1 ≤ u / b ^ (s - 1) := by
          rw [Nat.le_div_iff_mul_le (by positivity : 0 < b ^ (s - 1))]
          exact hle
        constructor
        · intro _
          exact hgt
        · intro _
          omega
      · have hltβ : (N % k) < TD.thresh b k := by omega
        have hlt : u < (b - 1) * b ^ (s - 1) := hεlt hltβ
        have hlt2 : u / b ^ (s - 1) < b - 1 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1))]
          exact hlt
        have hltb : u / b ^ (s - 1) < b := by omega
        have hmod2 : (u / b ^ (s - 1)) % b = u / b ^ (s - 1) := Nat.mod_eq_of_lt hltb
        rw [hmod2]
        constructor
        · intro hc
          omega
        · intro hc
          omega
    obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = EJC28P12.wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
    have hvval : EJC28P12.val b v = u := by rw [hv]; exact EJC28P12.val_wordOfLen (by omega) s u
    have hvlen : v.length = s := by rw [hv]; exact EJC28P12.wordOfLen_length (by omega) hu
    have hoccN : TD.occTD b (((N % k) * b ^ s + u) / k) % M = (R + M - EN) % M := hocc
    have haccN : ∀ w : List (Fin b), w.length = s → EJC28P12.val b w = u →
        w ∈ TD.qTD b M R k r N :=
      accept_frame b M R k r hb hM hR hkpos hr N s u hu hspos hβh hmod hoccN
    have hvN : v ∈ TD.qTD b M R k r N := haccN v hvlen hvval
    have hvN' : v ∈ TD.qTD b M R k r N' := by rw [← h]; exact hvN
    have hβh'2 : (N' % k) ≠ TD.thresh b k := by rw [← hlayer]; exact hβh
    have hread : (effNC b M k (N' % k) (TD.xsOf b M (N' / k)) +
        TD.occTD b (((N' % k) * b ^ s + u) / k)) % M = R :=
      readback_frame b M R k r hb hM hR hkpos hr N' s u hu hspos hβh'2
        (fun w hwlen hwval => by rw [← h]; exact haccN w hwlen hwval) v hvlen hvval
    rw [← hlayer] at hread
    have hocc_val : TD.occTD b (((N % k) * b ^ s + u) / k) % M = (R + M - EN) % M := hocc
    have hmodeq : (EN + TD.occTD b (((N % k) * b ^ s + u) / k)) % M =
        (EN' + TD.occTD b (((N % k) * b ^ s + u) / k)) % M := by
      have hleft : (EN + TD.occTD b (((N % k) * b ^ s + u) / k)) % M = R := by
        have e1 : (EN + ((R + M - EN) % M)) % M = R := by
          have hElt : EN < M := Nat.mod_lt _ hM0
          have hmodeq1 : EN + ((R + M - EN) % M) ≡ R [MOD M] := by
            have h1 : EN + ((R + M - EN) % M) ≡ EN + (R + M - EN) [MOD M] :=
              Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
            have hEle : EN ≤ R + M := le_trans (Nat.le_of_lt hElt) (Nat.le_add_left M R)
            rw [Nat.add_sub_cancel' hEle] at h1
            have h3 : R + M ≡ R [MOD M] := by
              unfold Nat.ModEq
              rw [Nat.add_mod_right]
            exact h1.trans h3
          unfold Nat.ModEq at hmodeq1
          rwa [Nat.mod_eq_of_lt hR] at hmodeq1
        have e2 : (EN + TD.occTD b (((N % k) * b ^ s + u) / k)) % M =
            (EN + ((R + M - EN) % M)) % M := by
          have hmodeq2 : (EN + TD.occTD b (((N % k) * b ^ s + u) / k)) ≡
              (EN + ((R + M - EN) % M)) [MOD M] := by
            have h1 : TD.occTD b (((N % k) * b ^ s + u) / k) ≡
                (R + M - EN) % M [MOD M] := by
              unfold Nat.ModEq
              rw [hocc_val, Nat.mod_mod]
            exact Nat.ModEq.add_left _ h1
          unfold Nat.ModEq at hmodeq2
          exact hmodeq2
        rw [e2]; exact e1
      rw [hleft]
      have hread2 : (effNC b M k (N' % k) (TD.xsOf b M (N' / k)) +
          TD.occTD b (((N % k) * b ^ s + u) / k)) % M = R := by
        have e1 : effNC b M k (N % k) (TD.xsOf b M (N' / k)) =
            effNC b M k (N' % k) (TD.xsOf b M (N' / k)) := by rw [hlayer]
        rw [← e1]
        exact hread
      exact hread2.symm
    have hcancel : EN ≡ EN' [MOD M] := by
      have h1 : (EN + TD.occTD b (((N % k) * b ^ s + u) / k)) ≡
          (EN' + TD.occTD b (((N % k) * b ^ s + u) / k)) [MOD M] := by
        unfold Nat.ModEq
        exact hmodeq
      exact Nat.ModEq.add_right_cancel' _ h1
    have hmod_eq : EN % M = EN' % M := hcancel
    have hltN : EN < M := Nat.mod_lt _ hM0
    have hltN' : EN' < M := Nat.mod_lt _ hM0
    rw [Nat.mod_eq_of_lt hltN, Nat.mod_eq_of_lt hltN'] at hmod_eq
    exact hmod_eq
  · have hβh'' : (N' % k) ≠ TD.thresh b k := by
      have h1 : (N' % k) = N % k := hlayer.symm
      rw [h1]; exact hβh
    exact absurd hβh'' hβh'


/-- 可达性（proof.md:122-125 引 TD Lemma 3）：每键由某 N 到达。路线：`N=β+kq`，`q` 由
`TD.exists_q_state`（TD_Occ.lean:333，无互素）给出；键分支按 `ncKey` 定义逐支验。
仿 `TD_Coprime.copKey_reachable`（:1441）。M。 -/
theorem ncKey_reachable (b M R k r β : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (hβ : β < k) (xs : ℕ × ℕ × ℕ)
    (hxs : xs = (0, 0, 0) ∨ (xs.1 = 1 ∧ xs.2.1 < 2 ∧ xs.2.2 < M)) :
    ∃ N, ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) = ncKey b M R k r β xs := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  obtain ⟨a, b0, c0⟩ := xs
  rcases hxs with h0 | ⟨ha, hb2, hc⟩
  · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b0 = 0 ∧ c0 = 0 := by
      exact ⟨congrArg Prod.fst h0, congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h0,
        congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h0⟩
    refine ⟨β, ?_⟩
    rw [Nat.mod_eq_of_lt hβ, Nat.div_eq_of_lt hβ, TD.xsOf_zero]
  · have ha' : a = 1 := ha
    subst ha'
    obtain ⟨q, hqpos, hq⟩ := TD.exists_q_state b M hb (by omega) b0 c0 hb2 hc
    refine ⟨β + k * q, ?_⟩
    have hmod : (β + k * q) % k = β := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
    have hdiv : (β + k * q) / k = q := by
      rw [Nat.add_mul_div_left β q hkpos, Nat.div_eq_of_lt hβ, zero_add]
    rw [hmod, hdiv, hq]
end NCTD
