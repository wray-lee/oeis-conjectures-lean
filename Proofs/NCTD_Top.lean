import Proofs.NCTD_Hit

/-!
# r41 NCTD：顶层三分、修正键计数、dip 与 s4（proof.md Lemma D）

`B := Bpart b k`，`K0 := k/B`，`Q1 := b/B`，`L1 := L1nc b k = ⌈K0/Q1⌉`，
`L2 := L2nc b k = ⌈L1/b⌉`，`s* := sStar b k = K0−L2`，`t := TD.thresh b k`。

三分性（proof.md:441-460）：顶层 `β>t` 且 `s>s_t`（`s_t=K0−L1`）时，后继
`β'=(b·s+d)%k` 相对 t 的位置由 `v=b·u−d`（`u=K0−s`）与 L1 比较读出：
`s<s*` 全 `<t`，`s=s*` 时 `d=d*:=b·L2−L1` 落 t、两侧分开，`s>s*` 全 `>t`。
其证明在填充轮直接按 predecessor 方程展开（proof.md:643-665）。

计数（proof.md:462-513）：忽略 `acc/nxt` 时每 s 给 M 个合并键；额外族为
t-孤儿（`L1>1`，M）、t-全分裂（`L1=1`，在 s_t 处另加 M）、s*-隔离（`L1>1`，M），
合计 `M(K0+2)`。`acc` 与 `nxt` 的额外分裂恰给 `eNCTD`（子句 1–4，proof.md:506-513、
515-570 dip、572-665 s4）。
-/

namespace NCTD

open EJC28P12

/-- Q1*(L1-1) < K0：ceil 的 floor 对偶界（div_mul_le_self 上界）。 -/
lemma q1_pred_lt (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) <
      k / Bpart b k := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hQ1pos : 0 < b / Bpart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left k (b ^ k)
  have hK0pos : 0 < k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  have h1 : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)
      = (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - b / Bpart b k := by
    rw [Nat.mul_sub, Nat.mul_one]
  have hle : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) ≤
      (k / Bpart b k) + b / Bpart b k - 1 :=
    Nat.div_mul_le_self _ _
  have hcomm : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) =
      (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) :=
    Nat.mul_comm _ _
  omega

/-- top_succ 的纯算术核心（抽象变量版）：v=b·u−d<k 故 β'=k−v，三分纯线性。 -/
lemma top_arith (b k K0 L1 L2 s d t β' : ℕ)
    (hb : 0 < b) (hk : 0 < k) (hK0 : 0 < K0) (hs : s < K0) (hd : d < b)
    (hL1pos : 0 < L1) (hL1K0 : L1 ≤ K0)
    (hL2pos : 0 < L2) (hL2L1 : L2 ≤ L1)
    (hdecomp : L1 - 1 = b * (L2 - 1) + (L1 - 1) % b)
    (hmodlt : (L1 - 1) % b < b)
    (ht : t + L1 = k)
    (hbL1k : b * (L1 - 1) < k)
    (huL1 : K0 - s < L1)
    (hkdiv : k ∣ b * K0)
    (hβ' : β' = (b * s + d) % k) :
    (s < K0 - L2 → β' < t) ∧
    (s = K0 - L2 →
      (β' = t ↔ d = b * L2 - L1) ∧
      (d < b * L2 - L1 → β' < t) ∧
      (b * L2 - L1 < d → t < β')) ∧
    (K0 - L2 < s → t < β') := by
  set u := K0 - s with hudef
  set v := b * u - d with hvdef
  have hu1 : 1 ≤ u := by omega
  have hbu : b * 1 ≤ b * u := Nat.mul_le_mul_left b hu1
  have hdle : d ≤ b * u := by omega
  have hvpos : 0 < v := by omega
  have hveq : b * s + d = b * K0 - v := by
    have h1 : b * u = b * K0 - b * s := by
      rw [hudef, Nat.mul_sub]
    omega
  have hvk : v < k := by
    have h1 : u ≤ L1 - 1 := by omega
    have h2 : b * u ≤ b * (L1 - 1) := Nat.mul_le_mul_left b h1
    omega
  obtain ⟨Q, hQ⟩ := hkdiv
  have hbKpos : 0 < b * K0 := Nat.mul_pos hb hK0
  have hQpos : 0 < Q := by
    by_contra hQ0
    have hQ1 : Q = 0 := by omega
    rw [hQ1, Nat.mul_zero] at hQ
    omega
  have hβ'v : β' = k - v := by
    rw [hβ', hveq, hQ]
    have e1 : k * (Q - 1) = k * Q - k := by rw [Nat.mul_sub, Nat.mul_one]
    have h1 : k * Q - v = (Q - 1) * k + (k - v) := by
      have hcomm : k * (Q - 1) = (Q - 1) * k := Nat.mul_comm _ _
      have e2 : k * Q = (Q - 1) * k + k := by
        calc k * Q = k * (Q - 1 + 1) := by rw [show Q - 1 + 1 = Q by omega]
          _ = (Q - 1) * k + k := by ring
      omega
    rw [h1, Nat.add_comm ((Q - 1) * k) (k - v), Nat.mul_comm (Q - 1) k,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k - v < k)]
  have hL1le : L1 ≤ b * L2 := by
    have e1 : b * (L2 - 1) = b * L2 - b := by
      rw [Nat.mul_sub, Nat.mul_one]
    have e2 : b * L2 = b * (L2 - 1) + b := by
      have hq : L2 - 1 + 1 = L2 := by omega
      calc b * L2 = b * (L2 - 1 + 1) := by rw [hq]
        _ = b * (L2 - 1) + b := by ring
    omega
  have hL1gt : b * (L2 - 1) < L1 := by omega
  have hvlo : b * (u - 1) + 1 ≤ v := by
    have h1 : b * (u - 1) = b * u - b := by rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hvhi : v ≤ b * u := by omega
  have hdL2 : d ≤ b * L2 := by
    have h1 : b * 1 ≤ b * L2 := Nat.mul_le_mul_left b hL2pos
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hslt
    have h1 : L2 < u := by omega
    have h2 : b * L2 ≤ b * (u - 1) := Nat.mul_le_mul_left b (by omega)
    rw [hβ'v]
    omega
  · intro hseq
    have hu2 : u = L2 := by omega
    have hveqv : v = b * L2 - d := by
      rw [hvdef, hu2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hβ'v]
      constructor
      · intro hve
        have h1 : b * L2 - d = L1 := by omega
        have h2 : d ≤ b * L2 := hdL2
        omega
      · intro hde
        have h1 : d = b * L2 - L1 := hde
        omega
    · intro hdlt
      rw [hβ'v]
      omega
    · intro hdgt
      rw [hβ'v]
      omega
  · intro hsgt
    have h1 : u ≤ L2 - 1 := by omega
    have h2 : b * u ≤ b * (L2 - 1) := Nat.mul_le_mul_left b h1
    rw [hβ'v]
    omega

/-- Lemma D 三分性（proof.md:441-460）：顶层 `β>t`、`s=β%K0 > s_t` 时三支：
(1) `s<s*`：`∀ d<b, (b*β+d)%k < t`；(2) `s=s*`：后继 `=t` 当且仅当 `d = b*L2−L1`，
`<t` 当 `d` 小于它、`>t` 当大于它；(3) `s>s*`：`∀ d<b, t < (b*β+d)%k`。
在本骨架中写成三条合取式（每条为对给定 β,d 的等价/不等式）。
路线：`v=b·u−d` 落 `[b(u−1)+1, bu]`，`β'=t ⇔ v=L1`（`v=L1+BK0` 支由 `s>s_t` 排除）；
`s>s_t ⇔ u<L1`。仿 proof.md predecessor 方程。L。 -/
lemma top_succ (b k β d : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hβ : β < k) (hd : d < b) (hgt : TD.thresh b k < β)
    (hst : sT b k < β % (k / Bpart b k)) :
    (β % (k / Bpart b k) < sStar b k → (b * β + d) % k < TD.thresh b k) ∧
    (β % (k / Bpart b k) = sStar b k →
      ((b * β + d) % k = TD.thresh b k ↔ d = b * L2nc b k - L1nc b k) ∧
      (d < b * L2nc b k - L1nc b k → (b * β + d) % k < TD.thresh b k) ∧
      (b * L2nc b k - L1nc b k < d → TD.thresh b k < (b * β + d) % k)) ∧
    (sStar b k < β % (k / Bpart b k) → TD.thresh b k < (b * β + d) % k) := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  have hK0pos : 0 < k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  obtain ⟨hfloor, hL1pos, hL1leK0⟩ := t_eq b k hb hk1 hk2 hk3
  have hs_lt : β % (k / Bpart b k) < k / Bpart b k := Nat.mod_lt β hK0pos
  have hsucc : (b * β + d) % k = (b * (β % (k / Bpart b k)) + d) % k := by
    have h := succ_mod_k_of_s b k β d hk3 (by rw [Nat.mul_comm]; exact hk_eq)
    exact h
  have ht_eq : TD.thresh b k + ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) = k := by
    have h1 : TD.thresh b k = Bpart b k * (k / Bpart b k) -
        ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := hfloor
    have h2 : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤
        Bpart b k * (k / Bpart b k) := by
      calc ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤ k / Bpart b k := hL1leK0
        _ ≤ Bpart b k * (k / Bpart b k) := Nat.le_mul_of_pos_left _ hBpos
    omega
  have hbL1k : b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) < k := by
    have hq1 := q1_pred_lt b k hb hk1 hk2 hk3
    have h1 : b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) =
        Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)) := by
      have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
      calc b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)
          = (Bpart b k * (b / Bpart b k)) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) := by rw [← hbe]
        _ = Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)) := by ring
    have h2 : Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)) <
        Bpart b k * (k / Bpart b k) :=
      Nat.mul_lt_mul_of_pos_left hq1 hBpos
    omega
  have hL2pos : 0 < L2nc b k := by
    unfold L2nc
    have h1 : 1 ≤ L1nc b k := hL1pos
    have h2 : 0 < (L1nc b k + b - 1) / b :=
      Nat.div_pos (by omega) (by omega)
    exact h2
  have hL2L1 : L2nc b k ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := by
    have h1 : L1nc b k = ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := rfl
    have h2 : L2nc b k ≤ L1nc b k := by
      unfold L2nc
      have hK : L1nc b k + b - 1 ≤ b * L1nc b k := by
        have hge : 2 ≤ b := by omega
        have hpos : 1 ≤ L1nc b k := hL1pos
        have e1 : b * L1nc b k = L1nc b k + (b - 1) * L1nc b k := by
          have hq : b - 1 + 1 = b := by omega
          calc b * L1nc b k = ((b - 1) + 1) * L1nc b k := by rw [hq]
            _ = L1nc b k + (b - 1) * L1nc b k := by ring
        have e2 : b - 1 ≤ (b - 1) * L1nc b k := Nat.le_mul_of_pos_right _ hpos
        omega
      exact Nat.div_le_of_le_mul hK
    omega
  have hdecomp : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1 =
      b * (L2nc b k - 1) + (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) % b := by
    have hL1nc : L1nc b k = ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := rfl
    have hL2nc : L2nc b k - 1 =
        ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1) := rfl
    have hdm := Nat.div_add_mod
      (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) b
    have hL2' : L2nc b k - 1 =
        ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) := by
      have hn : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) =
          ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b) := by omega
      have hstep : (((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b) / b) =
          ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b + 1) := by
        have hcomm2 : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b) =
            b * 1 + (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) := by ring
        rw [hcomm2, Nat.add_comm (b * 1) _, Nat.add_mul_div_left _ _ (by omega : 0 < b)]
      have hn2 : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b) =
          ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) + 1 := by
        have h1 : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b) =
            (((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b) / b) := by rw [hn]
        rw [h1]; exact hstep
      have hL2r : L2nc b k - 1 =
          ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1) := rfl
      rw [hL2r]
      exact Nat.sub_eq_of_eq_add hn2
    rw [hL2']
    have hcomm : b * (((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b)) =
        (((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) * b) :=
      Nat.mul_comm _ _
    omega
  have hmodlt : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) % b < b :=
    Nat.mod_lt _ (by omega)
  have huL1 : k / Bpart b k - β % (k / Bpart b k) <
      ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := by
    have hst2 : sT b k = k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := rfl
    rw [hst2] at hst
    omega
  have hkdiv : k ∣ b * (k / Bpart b k) := by
    have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
    have h1 : b * (k / Bpart b k) = (b / Bpart b k) * k := by
      have hstep : b * (k / Bpart b k) = (Bpart b k * (b / Bpart b k)) * (k / Bpart b k) :=
        congrArg (fun x : ℕ => x * (k / Bpart b k)) hbe
      calc b * (k / Bpart b k)
          = (Bpart b k * (b / Bpart b k)) * (k / Bpart b k) := hstep
        _ = (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
        _ = (b / Bpart b k) * k := by rw [hk_eq]
    exact ⟨b / Bpart b k, by rw [h1, Nat.mul_comm]⟩
  have hcore := top_arith b k (k / Bpart b k)
    (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) (L2nc b k)
    (β % (k / Bpart b k)) d (TD.thresh b k) ((b * β + d) % k)
    (by omega) hkpos hK0pos hs_lt hd hL1pos hL1leK0 hL2pos hL2L1 hdecomp hmodlt
    ht_eq hbL1k huL1 hkdiv (by rw [hsucc])
  obtain ⟨hc1, hc2, hc3⟩ := hcore
  refine ⟨?_, ?_, ?_⟩
  · intro hcon
    exact hc1 hcon
  · intro hcon
    obtain ⟨h1, h2, h3⟩ := hc2 hcon
    exact ⟨h1, h2, h3⟩
  · intro hcon
    exact hc3 hcon

/-- 逐层键集（`ncKey` 在固定 β 层的值域，Finset 形，供计数）。
路线：按 `ncKey` 分支展开 + `xsOf` 像的刻画（`(0,0,0)` 与 `(1,ℓ,μ)`，`ℓ<2`、`μ<M`），
仿 `TD_Coprime.layerKeys`（TD_Coprime.lean:1472）写 explicit Finset。M。
注：键为五元组时 `layerKeysNC` 的显式元素按本文件注释的 tag 编码写。 -/
def layerKeysNC (b M R k r β : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  insert (ncKey b M R k r β (0, 0, 0))
    ((Finset.range 2 ×ˢ Finset.range M).image fun p => ncKey b M R k r β (1, p.1, p.2))

/-- 分支公式 A：β<t 时 ncKey (1,ℓ,μ) 展开（ℓ 不出现）。 -/
lemma ncKey_lt (b M R k r β ℓ μ : ℕ) (hμ : μ < M) (hβt : β < TD.thresh b k) :
    ncKey b M R k r β (1, ℓ, μ) =
      (β % (k / Bpart b k), 0, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) := by
  simp only [ncKey, hβt, cntOf, accNC, muNext, effNC]
  simp [show (1 : ℕ) ≠ 0 by norm_num, show ¬ TD.thresh b k < β by omega,
    Nat.mod_eq_of_lt hμ]

/-- 分支公式 B：β=t, L1nc≠1 时 ncKey (1,ℓ,μ) 展开。 -/
lemma ncKey_eq_t (b M R k r ℓ μ : ℕ) (hμ : μ < M) (hL : ¬ L1nc b k = 1) :
    ncKey b M R k r (TD.thresh b k) (1, ℓ, μ) =
      (TD.thresh b k % (k / Bpart b k),
        (if ℓ = 0 then 0 else 3), μ,
        (if TD.thresh b k = r ∧ μ = R then 1 else 0),
        (if sStar b k < TD.thresh b k % (k / Bpart b k) ∧
            succHits b k r (TD.thresh b k % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) := by
  have hβt : ¬ TD.thresh b k < TD.thresh b k := by simp
  simp only [ncKey, hβt, hL, cntOf, accNC, muNext, effNC]
  simp only [show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte,
    show ¬ TD.thresh b k < TD.thresh b k by omega,
    Nat.mod_eq_of_lt hμ, Prod.fst, Prod.snd]
  split_ifs <;> simp_all

/-- 分支公式 C：β=t, L1nc=1 时 ncKey (1,ℓ,μ) 展开。 -/
lemma ncKey_eq_t_full (b M R k r ℓ μ : ℕ) (hμ : μ < M) (hL : L1nc b k = 1) :
    ncKey b M R k r (TD.thresh b k) (1, ℓ, μ) =
      (TD.thresh b k % (k / Bpart b k), 2, ℓ * M + μ,
        (if TD.thresh b k = r ∧ μ = R then 1 else 0),
        (if sStar b k < TD.thresh b k % (k / Bpart b k) ∧
            succHits b k r (TD.thresh b k % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) := by
  have hβt : ¬ TD.thresh b k < TD.thresh b k := by simp
  simp only [ncKey, hβt, hL, cntOf, accNC, muNext, effNC]
  simp [show (1 : ℕ) ≠ 0 by norm_num,
    show ¬ TD.thresh b k < TD.thresh b k by omega,
    Nat.mod_eq_of_lt hμ]

/-- 分支公式 D1：β>t merged 情形。 -/
lemma ncKey_top_merged (b M R k r β ℓ μ : ℕ) (hμ : μ < M)
    (hgt : TD.thresh b k < β)
    (h1 : ¬ (L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k))
    (h2 : ¬ sStar b k < β % (k / Bpart b k)) :
    ncKey b M R k r β (1, ℓ, μ) =
      (β % (k / Bpart b k), 0, (μ + ℓ) % M,
        (if β = r ∧ μ = R then 1 else 0), 0) := by
  have hβt : ¬ β < TD.thresh b k := by omega
  have hβe : β ≠ TD.thresh b k := by omega
  simp only [ncKey, hβt, hβe, h1, h2, cntOf, accNC, muNext, effNC]
  simp [show (1 : ℕ) ≠ 0 by norm_num, show TD.thresh b k < β from hgt,
    show ¬ (sStar b k < β % (k / Bpart b k)) from h2]

/-- 分支公式 D2：β>t, L1>1, s=s* 隔离层。 -/
lemma ncKey_top_iso (b M R k r β ℓ μ : ℕ) (hμ : μ < M)
    (hgt : TD.thresh b k < β)
    (h1 : L1nc b k > 1) (h2 : β % (k / Bpart b k) = sStar b k) :
    ncKey b M R k r β (1, ℓ, μ) =
      (β % (k / Bpart b k), 4, (μ + ℓ) % M,
        (if β = r ∧ μ = R then 1 else 0), 0) := by
  have hβt : ¬ β < TD.thresh b k := by omega
  have hβe : β ≠ TD.thresh b k := by omega
  have hslt : ¬ sStar b k < β % (k / Bpart b k) := by rw [h2]; exact lt_irrefl _
  simp only [ncKey, hβt, hβe, show L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k from ⟨h1, h2⟩,
    cntOf, accNC, muNext, effNC]
  simp [show (1 : ℕ) ≠ 0 by norm_num, show TD.thresh b k < β from hgt, hslt]

/-- 分支公式 D3：β>t, s>s* crossed。 -/
lemma ncKey_top_cross (b M R k r β ℓ μ : ℕ) (hμ : μ < M)
    (hgt : TD.thresh b k < β)
    (h1 : ¬ (L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k))
    (h2 : sStar b k < β % (k / Bpart b k)) :
    ncKey b M R k r β (1, ℓ, μ) =
      (β % (k / Bpart b k), 0, ((μ + ℓ) % M + 1) % M,
        (if β = r ∧ μ = R then 1 else 0),
        (if succHits b k r (β % (k / Bpart b k)) = true
          then (if (μ + ℓ) % M = R then 1 else 0) else 0)) := by
  have hβt : ¬ β < TD.thresh b k := by omega
  have hβe : β ≠ TD.thresh b k := by omega
  simp only [ncKey, hβt, hβe, h1, h2, cntOf, accNC, muNext, effNC]
  simp [show (1 : ℕ) ≠ 0 by norm_num, show TD.thresh b k < β from hgt, h2]

/-- succ-mod 辅助：ν ↦ ν+1 mod M 在 range M 上单射。 -/
lemma succ_mod_inj (M ν₁ ν₂ : ℕ) (hM : 0 < M) (h₁ : ν₁ < M) (h₂ : ν₂ < M)
    (h : (ν₁ + 1) % M = (ν₂ + 1) % M) : ν₁ = ν₂ := by
  by_cases h1 : ν₁ + 1 < M <;> by_cases h2 : ν₂ + 1 < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1] at h
    have e : (ν₂ + 1) % M = 0 := by
      have h2e : ν₂ + 1 = M := by omega
      rw [h2e, Nat.mod_self]
    rw [e] at h; omega
  · rw [Nat.mod_eq_of_lt h2] at h
    have e : (ν₁ + 1) % M = 0 := by
      have h1e : ν₁ + 1 = M := by omega
      rw [h1e, Nat.mod_self]
    rw [e] at h; omega
  · have e1 : ν₁ + 1 = M := by omega
    have e2 : ν₂ + 1 = M := by omega
    omega

/-- eff 恢复：((R+M-1)%M+1)%M = R。 -/
lemma eff_pred_succ (R M : ℕ) (hM : 2 ≤ M) (hR : R < M) :
    ((R + M - 1) % M + 1) % M = R := by
  by_cases hR0 : R = 0
  · subst hR0
    have h1 : (0 + M - 1) % M = M - 1 := by
      rw [show (0 : ℕ) + M - 1 = M - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : M - 1 + 1 = M := by omega
    rw [h2, Nat.mod_self]
  · have h2 : R + M - 1 = (R - 1) + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : R - 1 < M)]
    have h3 : R - 1 + 1 = R := by omega
    rw [h3]
    exact Nat.mod_eq_of_lt hR

/-- 计数探针 1：β<t 层 = image over range M，card M。 -/
lemma card_lt (b M R k r β : ℕ) (hM : 2 ≤ M) (hR : R < M) (hβt : β < TD.thresh b k) :
    (layerKeysNC b M R k r β).card = M := by
  have hM0 : 0 < M := by omega
  have hE : layerKeysNC b M R k r β =
      (Finset.range M).image (fun μ => ncKey b M R k r β (1, 0, μ)) := by
    unfold layerKeysNC
    ext y
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        exact ⟨0, hM0, (ncKey_U_eq b M R k r β).symm⟩
      · refine ⟨μ, hμ, ?_⟩
        rw [ncKey_lt b M R k r β ℓ μ hμ hβt, ncKey_lt b M R k r β 0 μ hμ hβt]
    · rintro ⟨μ, hμ, rfl⟩
      exact Or.inr ⟨⟨0, μ⟩, ⟨by norm_num, hμ⟩, rfl⟩
  have hinj : Function.Injective (fun μ => ((β % (k / Bpart b k), 0, μ,
      (if β = r ∧ μ = R then 1 else 0),
      (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
        then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro μ₁ μ₂ hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    exact h1
  have hE' : layerKeysNC b M R k r β =
      (Finset.range M).image (fun μ => ((β % (k / Bpart b k), 0, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [hE]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨μ, hμ, (ncKey_lt b M R k r β 0 μ hμ hβt).symm⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨μ, hμ, ncKey_lt b M R k r β 0 μ hμ hβt⟩
  rw [hE', Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- 计数探针 2：β=t, L1=1 层 card 2M。 -/
lemma card_t_full (b M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hL : L1nc b k = 1) :
    (layerKeysNC b M R k r (TD.thresh b k)).card = 2 * M := by
  have hM0 : 0 < M := by omega
  set β := TD.thresh b k with hβdef
  have hE : layerKeysNC b M R k r β =
      (((Finset.range 2 ×ˢ Finset.range M).image fun p => ncKey b M R k r β (1, p.1, p.2))) := by
    unfold layerKeysNC
    rw [Finset.insert_eq_of_mem]
    apply Finset.mem_image.2
    exact ⟨⟨0, 0⟩, by simp [hM0], (ncKey_U_eq b M R k r β).symm⟩
  have hE' : layerKeysNC b M R k r β =
      ((Finset.range 2 ×ˢ Finset.range M).image fun p : ℕ × ℕ =>
        ((β % (k / Bpart b k), 2, p.1 * M + p.2,
          (if β = r ∧ p.2 = R then 1 else 0),
          (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
            then (if p.2 = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [hE]
    ext y
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩
      refine ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, ?_⟩
      exact (ncKey_eq_t_full b M R k r ℓ μ hμ hL).symm
    · rintro ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩
      refine ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, ?_⟩
      exact ncKey_eq_t_full b M R k r ℓ μ hμ hL
  rw [hE', Finset.card_image_of_injOn]
  · simp [Finset.card_product, Nat.mul_comm]
  · intro p hp q hq heq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    have hv := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) heq
    simp only [] at hv
    have hμeq : p.2 = q.2 := by
      have e1 : (p.1 * M + p.2) % M = p.2 := by
        rw [Nat.mul_comm p.1 M, Nat.add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp2]
      have e2 : (q.1 * M + q.2) % M = q.2 := by
        rw [Nat.mul_comm q.1 M, Nat.add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hq2]
      have := congrArg (fun n : ℕ => n % M) hv
      rw [e1, e2] at this
      exact this
    have hℓeq : p.1 = q.1 := by
      have h2 : p.1 * M = q.1 * M := by omega
      exact Nat.mul_right_cancel hM0 h2
    exact Prod.ext hℓeq hμeq

/-- 计数探针 3：β=t, L1>1 层 card 2M （merged tag0 ∪ orphan tag3）。 -/
lemma card_t_split (b M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hL : ¬ L1nc b k = 1) :
    (layerKeysNC b M R k r (TD.thresh b k)).card = 2 * M := by
  have hM0 : 0 < M := by omega
  set β := TD.thresh b k with hβdef
  have hE : layerKeysNC b M R k r β =
      (Finset.range M).image (fun μ => ((β % (k / Bpart b k), 0, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) ∪
      (Finset.range M).image (fun μ => ((β % (k / Bpart b k), 3, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_union]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        left
        refine ⟨0, hM0, ?_⟩
        have hU := ncKey_U_eq b M R k r β
        rw [hU]
        have hf := ncKey_eq_t b M R k r 0 0 hM0 hL
        simp only [↓reduceIte] at hf
        exact hf.symm
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          left
          refine ⟨μ, hμ, ?_⟩
          have hf := ncKey_eq_t b M R k r 0 μ hμ hL
          simp only [↓reduceIte] at hf
          rw [hf]
        · right
          refine ⟨μ, hμ, ?_⟩
          have hf := ncKey_eq_t b M R k r ℓ μ hμ hL
          simp only [hℓ0, ↓reduceIte] at hf
          rw [hf]
    · rintro (⟨μ, hμ, rfl⟩ | ⟨μ, hμ, rfl⟩)
      · refine Or.inr ⟨⟨0, μ⟩, ⟨by norm_num, hμ⟩, ?_⟩
        have hf := ncKey_eq_t b M R k r 0 μ hμ hL
        simp only [↓reduceIte] at hf
        rw [← hf]
      · refine Or.inr ⟨⟨1, μ⟩, ⟨by norm_num, hμ⟩, ?_⟩
        have hf := ncKey_eq_t b M R k r 1 μ hμ hL
        simp only [show ¬ (1 : ℕ) = 0 by norm_num, ↓reduceIte] at hf
        rw [← hf]
  have hdisj : Disjoint ((Finset.range M).image (fun μ => ((β % (k / Bpart b k), 0, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)))
      ((Finset.range M).image (fun μ => ((β % (k / Bpart b k), 3, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨μ1, -, rfl⟩ := Finset.mem_image.1 hy1
    obtain ⟨μ2, -, hEq⟩ := Finset.mem_image.1 hy2
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    omega
  have hinj0 : Set.InjOn (fun μ => ((β % (k / Bpart b k), 0, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) (Finset.range M) := by
    intro μ1 _ μ2 _ hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    exact h1
  have hinj3 : Set.InjOn (fun μ => ((β % (k / Bpart b k), 3, μ,
        (if β = r ∧ μ = R then 1 else 0),
        (if sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true
          then (if μ = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) (Finset.range M) := by
    intro μ1 _ μ2 _ hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    exact h1
  rw [hE, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj0, Finset.card_image_of_injOn hinj3]
  simp only [Finset.card_range]
  omega

/-- 计数探针 4a：β>t merged 层 (s<s* 或 L1=1 情形) card M。 -/
lemma card_top_merged (b M R k r β : ℕ) (hM : 2 ≤ M) (hR : R < M) (hgt : TD.thresh b k < β)
    (h1 : ¬ (L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k))
    (h2 : ¬ sStar b k < β % (k / Bpart b k)) (hβr : β ≠ r) :
    (layerKeysNC b M R k r β).card = M := by
  have hM0 : 0 < M := by omega
  have hE : layerKeysNC b M R k r β =
      (Finset.range M).image (fun ν => ncKey b M R k r β (1, 0, ν)) := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        exact ⟨0, hM0, (ncKey_U_eq b M R k r β).symm⟩
      · refine ⟨(μ + ℓ) % M, Nat.mod_lt _ hM0, ?_⟩
        rw [ncKey_top_merged b M R k r β ℓ μ hμ hgt h1 h2,
          ncKey_top_merged b M R k r β 0 ((μ + ℓ) % M) (Nat.mod_lt _ hM0) hgt h1 h2]
        simp [hβr]
    · rintro ⟨ν, hν, rfl⟩
      exact Or.inr ⟨⟨0, ν⟩, ⟨by norm_num, hν⟩, rfl⟩
  have hinj : Function.Injective (fun ν => ((β % (k / Bpart b k), 0, ν,
      (if β = r ∧ ν = R then 1 else 0), 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro ν1 ν2 hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    exact h1
  have hE' : layerKeysNC b M R k r β =
      (Finset.range M).image (fun ν => ((β % (k / Bpart b k), 0, ν,
        (if β = r ∧ ν = R then 1 else 0), 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [hE]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, hν, ?_⟩
      rw [ncKey_top_merged b M R k r β 0 ν hν hgt h1 h2]
      simp [hβr, Nat.mod_eq_of_lt hν]
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, hν, ?_⟩
      rw [ncKey_top_merged b M R k r β 0 ν hν hgt h1 h2]
      simp [hβr, Nat.mod_eq_of_lt hν]
  rw [hE', Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- 计数探针 4b：β>t, s=s*, L1>1 隔离层 card M。 -/
lemma card_top_iso (b M R k r β : ℕ) (hM : 2 ≤ M) (hR : R < M) (hgt : TD.thresh b k < β)
    (hB1 : L1nc b k > 1) (hB2 : β % (k / Bpart b k) = sStar b k) (hβr : β ≠ r) :
    (layerKeysNC b M R k r β).card = M := by
  have hM0 : 0 < M := by omega
  have hE : layerKeysNC b M R k r β =
      (Finset.range M).image (fun ν => ncKey b M R k r β (1, 0, ν)) := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        exact ⟨0, hM0, (ncKey_U_eq b M R k r β).symm⟩
      · refine ⟨(μ + ℓ) % M, Nat.mod_lt _ hM0, ?_⟩
        rw [ncKey_top_iso b M R k r β ℓ μ hμ hgt hB1 hB2,
          ncKey_top_iso b M R k r β 0 ((μ + ℓ) % M) (Nat.mod_lt _ hM0) hgt hB1 hB2]
        simp [hβr]
    · rintro ⟨ν, hν, rfl⟩
      exact Or.inr ⟨⟨0, ν⟩, ⟨by norm_num, hν⟩, rfl⟩
  have hinj : Function.Injective (fun ν => ((β % (k / Bpart b k), 4, ν,
      (if β = r ∧ ν = R then 1 else 0), 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro ν1 ν2 hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    exact h1
  have hE' : layerKeysNC b M R k r β =
      (Finset.range M).image (fun ν => ((β % (k / Bpart b k), 4, ν,
        (if β = r ∧ ν = R then 1 else 0), 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [hE]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, hν, ?_⟩
      rw [ncKey_top_iso b M R k r β 0 ν hν hgt hB1 hB2]
      simp [hβr, Nat.mod_eq_of_lt hν]
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, hν, ?_⟩
      rw [ncKey_top_iso b M R k r β 0 ν hν hgt hB1 hB2]
      simp [hβr, Nat.mod_eq_of_lt hν]
  rw [hE', Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- 计数探针 4c：β>t crossed 层 (s>s*) card M。 -/
lemma card_top_cross (b M R k r β : ℕ) (hM : 2 ≤ M) (hR : R < M) (hgt : TD.thresh b k < β)
    (h1 : ¬ (L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k))
    (h2 : sStar b k < β % (k / Bpart b k)) (hβr : β ≠ r) :
    (layerKeysNC b M R k r β).card = M := by
  have hM0 : 0 < M := by omega
  have hE : layerKeysNC b M R k r β =
      (Finset.range M).image (fun ν => ncKey b M R k r β (1, 0, ν)) := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        exact ⟨0, hM0, (ncKey_U_eq b M R k r β).symm⟩
      · refine ⟨(μ + ℓ) % M, Nat.mod_lt _ hM0, ?_⟩
        rw [ncKey_top_cross b M R k r β ℓ μ hμ hgt h1 h2,
          ncKey_top_cross b M R k r β 0 ((μ + ℓ) % M) (Nat.mod_lt _ hM0) hgt h1 h2]
        simp [hβr]
    · rintro ⟨ν, hν, rfl⟩
      exact Or.inr ⟨⟨0, ν⟩, ⟨by norm_num, hν⟩, rfl⟩
  have hinj : Set.InjOn (fun ν => ((β % (k / Bpart b k), 0, (ν + 1) % M,
      (if β = r ∧ ν = R then 1 else 0),
      (if succHits b k r (β % (k / Bpart b k)) = true
        then (if ν = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) (Finset.range M) := by
    intro ν1 hν1 ν2 hν2 hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hν1 hν2
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    exact succ_mod_inj M ν1 ν2 hM0 hν1 hν2 h1
  have hE' : layerKeysNC b M R k r β =
      (Finset.range M).image (fun ν => ((β % (k / Bpart b k), 0, (ν + 1) % M,
        (if β = r ∧ ν = R then 1 else 0),
        (if succHits b k r (β % (k / Bpart b k)) = true
          then (if ν = R then 1 else 0) else 0)) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [hE]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, hν, ?_⟩
      rw [ncKey_top_cross b M R k r β 0 ν hν hgt h1 h2]
      simp [hβr, Nat.mod_eq_of_lt hν]
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, hν, ?_⟩
      rw [ncKey_top_cross b M R k r β 0 ν hν hgt h1 h2]
      simp [hβr, Nat.mod_eq_of_lt hν]
  rw [hE', Finset.card_image_of_injOn hinj, Finset.card_range]

/-- 计数探针 5：β=r>t merged 层 card M+2。 -/
lemma card_r_merged (b M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hrt : TD.thresh b k < r)
    (h1 : ¬ (L1nc b k > 1 ∧ r % (k / Bpart b k) = sStar b k))
    (h2 : ¬ sStar b k < r % (k / Bpart b k)) :
    (layerKeysNC b M R k r r).card = M + 2 := by
  have hM0 : 0 < M := by omega
  set s := r % (k / Bpart b k) with hsdef
  -- E = image over range M of acc=0 keys, plus two acc=1 keys
  have hE : layerKeysNC b M R k r r =
      (Finset.range M).image (fun ν => ((s, 0, ν, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) ∪
      {(s, 0, R, 1, 0), (s, 0, (R + 1) % M, 1, 0)} := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        have hU := ncKey_U_eq b M R k r r
        rw [hU, ncKey_top_merged b M R k r r 0 0 hM0 hrt h1 h2]
        by_cases hR0 : R = 0
        · right
          left
          simp [hsdef, hR0]
        · left
          refine ⟨0, hM0, ?_⟩
          have hacc : ¬ (r = r ∧ (0 : ℕ) = R) := by
            rintro ⟨-, h0R⟩
            exact hR0 h0R.symm
          rw [if_neg hacc]
          simp only [Nat.add_zero, Nat.zero_mod]
          rfl
      · rw [ncKey_top_merged b M R k r r ℓ μ hμ hrt h1 h2]
        by_cases hμR : μ = R
        · have hν : (μ + ℓ) % M = R ∨ (μ + ℓ) % M = (R + 1) % M := by
            interval_cases ℓ
            · left; simp [hμR, Nat.mod_eq_of_lt hR]
            · right; simp [hμR]
          rcases hν with hν | hν
          · right; left
            rw [if_pos ⟨rfl, hμR⟩, hν]
          · right; right
            rw [if_pos ⟨rfl, hμR⟩, hν]
        · left
          refine ⟨(μ + ℓ) % M, Nat.mod_lt _ hM0, ?_⟩
          simp [hsdef, hμR]
    · rintro (⟨ν, hν, rfl⟩ | rfl | rfl)
      · -- acc=0 key: preimage (1,0,ν) if ν≠R; (1,1,R+M-1)%M if ν=R
        by_cases hνR : ν = R
        · refine Or.inr ⟨⟨1, (R + M - 1) % M⟩, ⟨by norm_num, Nat.mod_lt _ hM0⟩, ?_⟩
          rw [hνR]
          rw [ncKey_top_merged b M R k r r 1 ((R + M - 1) % M) (Nat.mod_lt _ hM0) hrt h1 h2]
          have hne : (R + M - 1) % M ≠ R := by
            have hlt : (R + M - 1) % M < M := Nat.mod_lt _ hM0
            by_contra hcon
            by_cases hR0 : R = 0
            · subst hR0
              have h1e : (0 + M - 1) % M = M - 1 := by
                rw [show (0 : ℕ) + M - 1 = M - 1 by omega]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1e] at hcon; omega
            · by_cases hR1 : R + 1 < M
              · have hRM : R + M - 1 = (R - 1) + M := by omega
                rw [hRM, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcon
                omega
              · have hRM : R + 1 = M := by omega
                have h1e : (R + M - 1) % M = M - 2 := by
                  have hR' : R = M - 1 := by omega
                  have h2e : R + M - 1 = (M - 2) + M := by
                    rw [hR']; omega
                  rw [h2e, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [h1e] at hcon; omega
          have heff : ((R + M - 1) % M + 1) % M = R := eff_pred_succ R M hM hR
          simp [hsdef, hne, heff]
        · refine Or.inr ⟨⟨0, ν⟩, ⟨by norm_num, hν⟩, ?_⟩
          rw [ncKey_top_merged b M R k r r 0 ν hν hrt h1 h2]
          simp [hsdef, hνR, Nat.mod_eq_of_lt hν]
      · refine Or.inr ⟨⟨0, R⟩, ⟨by norm_num, hR⟩, ?_⟩
        rw [ncKey_top_merged b M R k r r 0 R hR hrt h1 h2]
        simp [hsdef, Nat.mod_eq_of_lt hR]
      · refine Or.inr ⟨⟨1, R⟩, ⟨by norm_num, hR⟩, ?_⟩
        rw [ncKey_top_merged b M R k r r 1 R hR hrt h1 h2]
        simp [hsdef]
  have hdisj : Disjoint ((Finset.range M).image (fun ν => ((s, 0, ν, 0, 0) :
        ℕ × ℕ × ℕ × ℕ × ℕ)))
      ({(s, 0, R, 1, 0), (s, 0, (R + 1) % M, 1, 0)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hy1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
    rcases hy2 with h | h <;> simp at h
  have hinj : Function.Injective (fun ν => ((s, 0, ν, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro ν1 ν2 hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    exact h1
  have hcard2 : ({(s, 0, R, 1, 0), (s, 0, (R + 1) % M, 1, 0)} :
      Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 := by
    rw [Finset.card_pair]
    intro hcon
    have h2' : R = (R + 1) % M := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hcon
    by_cases hR1 : R + 1 < M
    · rw [Nat.mod_eq_of_lt hR1] at h2'; omega
    · have hRM : R + 1 = M := by omega
      rw [hRM, Nat.mod_self] at h2'; omega
  rw [hE, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, hcard2]
  simp

/-- 计数探针 6：β=r>t isolated 层 card M+2。 -/
lemma card_r_iso (b M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hrt : TD.thresh b k < r)
    (hB1 : L1nc b k > 1) (hB2 : r % (k / Bpart b k) = sStar b k) :
    (layerKeysNC b M R k r r).card = M + 2 := by
  have hM0 : 0 < M := by omega
  set s := r % (k / Bpart b k) with hsdef
  have hE : layerKeysNC b M R k r r =
      (Finset.range M).image (fun ν => ((s, 4, ν, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) ∪
      {(s, 4, R, 1, 0), (s, 4, (R + 1) % M, 1, 0)} := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        have hU := ncKey_U_eq b M R k r r
        rw [hU, ncKey_top_iso b M R k r r 0 0 hM0 hrt hB1 hB2]
        by_cases hR0 : R = 0
        · right
          left
          simp [hsdef, hR0]
        · left
          refine ⟨0, hM0, ?_⟩
          have hacc : ¬ (r = r ∧ (0 : ℕ) = R) := by
            rintro ⟨-, h0R⟩
            exact hR0 h0R.symm
          rw [if_neg hacc]
          simp only [Nat.add_zero, Nat.zero_mod]
          rfl
      · rw [ncKey_top_iso b M R k r r ℓ μ hμ hrt hB1 hB2]
        by_cases hμR : μ = R
        · have hν : (μ + ℓ) % M = R ∨ (μ + ℓ) % M = (R + 1) % M := by
            interval_cases ℓ
            · left; simp [hμR, Nat.mod_eq_of_lt hR]
            · right; simp [hμR]
          rcases hν with hν | hν
          · right; left
            rw [if_pos ⟨rfl, hμR⟩, hν]
          · right; right
            rw [if_pos ⟨rfl, hμR⟩, hν]
        · left
          refine ⟨(μ + ℓ) % M, Nat.mod_lt _ hM0, ?_⟩
          simp [hsdef, hμR]
    · rintro (⟨ν, hν, rfl⟩ | rfl | rfl)
      · by_cases hνR : ν = R
        · refine Or.inr ⟨⟨1, (R + M - 1) % M⟩, ⟨by norm_num, Nat.mod_lt _ hM0⟩, ?_⟩
          rw [hνR]
          rw [ncKey_top_iso b M R k r r 1 ((R + M - 1) % M) (Nat.mod_lt _ hM0) hrt hB1 hB2]
          have hne : (R + M - 1) % M ≠ R := by
            have hlt : (R + M - 1) % M < M := Nat.mod_lt _ hM0
            by_contra hcon
            by_cases hR0 : R = 0
            · subst hR0
              have h1e : (0 + M - 1) % M = M - 1 := by
                rw [show (0 : ℕ) + M - 1 = M - 1 by omega]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1e] at hcon; omega
            · by_cases hR1 : R + 1 < M
              · have hRM : R + M - 1 = (R - 1) + M := by omega
                rw [hRM, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcon
                omega
              · have hRM : R + 1 = M := by omega
                have h1e : (R + M - 1) % M = M - 2 := by
                  have hR' : R = M - 1 := by omega
                  have h2e : R + M - 1 = (M - 2) + M := by
                    rw [hR']; omega
                  rw [h2e, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [h1e] at hcon; omega
          have heff : ((R + M - 1) % M + 1) % M = R := eff_pred_succ R M hM hR
          simp [hsdef, hne, heff]
        · refine Or.inr ⟨⟨0, ν⟩, ⟨by norm_num, hν⟩, ?_⟩
          rw [ncKey_top_iso b M R k r r 0 ν hν hrt hB1 hB2]
          simp [hsdef, hνR, Nat.mod_eq_of_lt hν]
      · refine Or.inr ⟨⟨0, R⟩, ⟨by norm_num, hR⟩, ?_⟩
        rw [ncKey_top_iso b M R k r r 0 R hR hrt hB1 hB2]
        simp [hsdef, Nat.mod_eq_of_lt hR]
      · refine Or.inr ⟨⟨1, R⟩, ⟨by norm_num, hR⟩, ?_⟩
        rw [ncKey_top_iso b M R k r r 1 R hR hrt hB1 hB2]
        simp [hsdef]
  have hdisj : Disjoint ((Finset.range M).image (fun ν => ((s, 4, ν, 0, 0) :
        ℕ × ℕ × ℕ × ℕ × ℕ)))
      ({(s, 4, R, 1, 0), (s, 4, (R + 1) % M, 1, 0)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hy1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
    rcases hy2 with h | h <;> simp at h
  have hinj : Function.Injective (fun ν => ((s, 4, ν, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro ν1 ν2 hEq
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    exact h1
  have hcard2 : ({(s, 4, R, 1, 0), (s, 4, (R + 1) % M, 1, 0)} :
      Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 := by
    rw [Finset.card_pair]
    intro hcon
    have h2' : R = (R + 1) % M := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hcon
    by_cases hR1 : R + 1 < M
    · rw [Nat.mod_eq_of_lt hR1] at h2'; omega
    · have hRM : R + 1 = M := by omega
      rw [hRM, Nat.mod_self] at h2'; omega
  rw [hE, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, hcard2]
  simp


lemma succ_succ_mod (M ν : ℕ) : ((ν + 1) % M + 1) % M = (ν + 2) % M := by
  have h1 : ((ν + 1) % M + 1) % M = (ν + 1 + 1) % M := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]

/-- 计数探针 7：β=r>t crossed 层 card M+2。 -/
lemma card_r_cross (b M R k r : ℕ) (hM : 2 ≤ M) (hR : R < M) (hrt : TD.thresh b k < r)
    (h1 : ¬ (L1nc b k > 1 ∧ r % (k / Bpart b k) = sStar b k))
    (h2 : sStar b k < r % (k / Bpart b k)) :
    (layerKeysNC b M R k r r).card = M + 2 := by
  have hM0 : 0 < M := by omega
  set s := r % (k / Bpart b k) with hsdef
  have hsucc_ne : (R + 1) % M ≠ R := by
    by_cases h : R + 1 < M
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show R + 1 = M by omega, Nat.mod_self]; omega
  have hval : ((R + 1) % M + 1) % M = (R + 2) % M := succ_succ_mod M R
  have hdistinct : (R + 1) % M ≠ (R + 2) % M := by
    intro hcon
    by_cases h1 : R + 1 < M
    · rw [Nat.mod_eq_of_lt h1] at hcon
      by_cases h2 : R + 2 < M
      · rw [Nat.mod_eq_of_lt h2] at hcon; omega
      · have hRM : R + 2 = M := by omega
        rw [hRM, Nat.mod_self] at hcon; omega
    · have hRM : R + 1 = M := by omega
      rw [hRM, Nat.mod_self] at hcon
      have h1v : (R + 2) % M = 1 := by
        have e : R + 2 = M + 1 := by omega
        calc (R + 2) % M = (1 + M) % M := by rw [e, Nat.add_comm]
          _ = 1 := by
            rw [Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
      rw [h1v] at hcon
      omega
  have hE : layerKeysNC b M R k r r =
      (Finset.range M).image (fun ν => ((s, 0, (ν + 1) % M, 0,
        (if succHits b k r s = true then (if ν = R then 1 else 0) else 0)) :
        ℕ × ℕ × ℕ × ℕ × ℕ)) ∪
      {(s, 0, (R + 1) % M, 1,
        (if succHits b k r s = true then 1 else 0)),
       (s, 0, (R + 2) % M, 1,
        (if succHits b k r s = true then (if (R + 1) % M = R then 1 else 0) else 0))} := by
    ext y
    simp only [layerKeysNC, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨⟨ℓ, μ⟩, ⟨hℓ, hμ⟩, rfl⟩)
      · rw [h]
        have hU := ncKey_U_eq b M R k r r
        rw [hU, ncKey_top_cross b M R k r r 0 0 hM0 hrt h1 h2]
        by_cases hR0 : R = 0
        · right
          left
          simp [hsdef, hR0]
        · left
          refine ⟨0, hM0, ?_⟩
          have h0R : (0 : ℕ) ≠ R := fun h => hR0 h.symm
          simp [hsdef, hR0, h0R]
      · rw [ncKey_top_cross b M R k r r ℓ μ hμ hrt h1 h2]
        by_cases hμR : μ = R
        · subst hμR
          interval_cases ℓ
          · right; left
            simp [hsdef, Nat.mod_eq_of_lt hR]
          · right; right
            simp [hsdef, hval, hsucc_ne]
        · left
          refine ⟨(μ + ℓ) % M, Nat.mod_lt _ hM0, ?_⟩
          simp [hsdef, hμR]
    · rintro (⟨ν, hν, rfl⟩ | rfl | rfl)
      · by_cases hνR : ν = R
        · refine Or.inr ⟨⟨1, (R + M - 1) % M⟩, ⟨by norm_num, Nat.mod_lt _ hM0⟩, ?_⟩
          rw [hνR]
          rw [ncKey_top_cross b M R k r r 1 ((R + M - 1) % M) (Nat.mod_lt _ hM0) hrt h1 h2]
          have hne : (R + M - 1) % M ≠ R := by
            have hlt : (R + M - 1) % M < M := Nat.mod_lt _ hM0
            by_contra hcon
            by_cases hR0 : R = 0
            · subst hR0
              have h1e : (0 + M - 1) % M = M - 1 := by
                rw [show (0 : ℕ) + M - 1 = M - 1 by omega]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1e] at hcon; omega
            · by_cases hR1 : R + 1 < M
              · have hRM : R + M - 1 = (R - 1) + M := by omega
                rw [hRM, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcon
                omega
              · have hRM : R + 1 = M := by omega
                have h1e : (R + M - 1) % M = M - 2 := by
                  have hR' : R = M - 1 := by omega
                  have h2e : R + M - 1 = (M - 2) + M := by
                    rw [hR']; omega
                  rw [h2e, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [h1e] at hcon; omega
          have heff : ((R + M - 1) % M + 1) % M = R := eff_pred_succ R M hM hR
          have heff2 : ((((R + M - 1) % M) + 1) % M + 1) % M = (R + 1) % M := by
            rw [heff]
          simp [hsdef, hne, heff, heff2]
        · refine Or.inr ⟨⟨0, ν⟩, ⟨by norm_num, hν⟩, ?_⟩
          rw [ncKey_top_cross b M R k r r 0 ν hν hrt h1 h2]
          simp [hsdef, hνR, Nat.mod_eq_of_lt hν]
      · refine Or.inr ⟨⟨0, R⟩, ⟨by norm_num, hR⟩, ?_⟩
        rw [ncKey_top_cross b M R k r r 0 R hR hrt h1 h2]
        simp [hsdef, Nat.mod_eq_of_lt hR]
      · refine Or.inr ⟨⟨1, R⟩, ⟨by norm_num, hR⟩, ?_⟩
        rw [ncKey_top_cross b M R k r r 1 R hR hrt h1 h2]
        simp [hsdef, hval, hsucc_ne]
  have hdisj : Disjoint ((Finset.range M).image (fun ν => ((s, 0, (ν + 1) % M, 0,
        (if succHits b k r s = true then (if ν = R then 1 else 0) else 0)) :
        ℕ × ℕ × ℕ × ℕ × ℕ)))
      ({(s, 0, (R + 1) % M, 1,
        (if succHits b k r s = true then 1 else 0)),
       (s, 0, (R + 2) % M, 1,
        (if succHits b k r s = true then (if (R + 1) % M = R then 1 else 0) else 0))} :
        Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hy1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
    rcases hy2 with h | h <;> simp at h
  have hinj0 : Set.InjOn (fun ν => ((s, 0, (ν + 1) % M, 0,
        (if succHits b k r s = true then (if ν = R then 1 else 0) else 0)) :
        ℕ × ℕ × ℕ × ℕ × ℕ)) (Finset.range M) := by
    intro ν1 hν1 ν2 hν2 hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hν1 hν2
    have h1 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hEq
    simp only [Prod.fst, Prod.snd] at h1
    exact succ_mod_inj M ν1 ν2 hM0 hν1 hν2 h1
  have hcard2 : ({(s, 0, (R + 1) % M, 1,
        (if succHits b k r s = true then 1 else 0)),
       (s, 0, (R + 2) % M, 1,
        (if succHits b k r s = true then (if (R + 1) % M = R then 1 else 0) else 0))} :
      Finset (ℕ × ℕ × ℕ × ℕ × ℕ)).card = 2 := by
    rw [Finset.card_pair]
    intro hcon
    have h2' : (R + 1) % M = (R + 2) % M :=
      congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) hcon
    exact hdistinct h2'
  rw [hE, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj0, hcard2]
  simp


/-- 逐层基数（proof.md:462-485 计数第一步）：在忽略 `acc/nxt` 前的五元组值域基数。
注意此处计数的是**含 acc/nxt 的完整键在该层的像**，与 `eNCTD` 的四子句总和对齐由
`ncKey_card` 给出；本条逐层数按分支：`β<t` 时 M（`acc` 在 `β=r` 层把 M 中的两个
`ν∈{R,R+1}` 类各二分、`nxt` 在 `s∈C_r` 时再二分）、`β=t` 时 `L1=1` 给 2M、
`L1>1` 给 `M`（合并）+`M`（孤儿）（`acc` 分裂计在 `ncKey_card` 的 e 里）、
`β>t` 时 `s=s*` 隔离层 M、其余 M（crossed/merged 都是 M）。骨架签名取
`layerKeysNC` 基数 = M 或 2M 的上界形限制在 `r` 分裂外：
此处直接写**基础值**（不含 e 的额外分裂）：`β=t∧L1=1` 时 `2*M`，否则 `M`。
填充轮若发现 `acc/nxt` 分裂需并入逐层基数，改写本条陈述（蓝图已注）。
M。 -/
lemma layerKeysNC_card (b M R k r β : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (hβ : β < k) :
    (layerKeysNC b M R k r β).card =
      (if β = TD.thresh b k then 2 * M
       else if β = r ∧ TD.thresh b k < r then M + 2 else M) := by
  by_cases hβt : β = TD.thresh b k
  · subst hβt
    rw [if_pos rfl]
    by_cases hL : L1nc b k = 1
    · exact card_t_full b M R k r hM hR hL
    · exact card_t_split b M R k r hM hR hL
  · rw [if_neg hβt]
    by_cases hrt : β = r ∧ TD.thresh b k < r
    · obtain ⟨hβr, hgt⟩ := hrt
      rw [hβr]
      rw [if_pos ⟨rfl, hgt⟩]
      by_cases hB1 : L1nc b k > 1
      · by_cases hs : r % (k / Bpart b k) = sStar b k
        · exact card_r_iso b M R k r hM hR hgt hB1 hs
        · have hnot : ¬ (L1nc b k > 1 ∧ r % (k / Bpart b k) = sStar b k) :=
            fun hh => hs hh.2
          by_cases hs2 : sStar b k < r % (k / Bpart b k)
          · exact card_r_cross b M R k r hM hR hgt hnot hs2
          · exact card_r_merged b M R k r hM hR hgt hnot hs2
      · have hnot : ¬ (L1nc b k > 1 ∧ r % (k / Bpart b k) = sStar b k) :=
          fun hh => hB1 hh.1
        by_cases hs : sStar b k < r % (k / Bpart b k)
        · exact card_r_cross b M R k r hM hR hgt hnot hs
        · exact card_r_merged b M R k r hM hR hgt hnot hs
    · rw [if_neg hrt]
      rcases lt_trichotomy β (TD.thresh b k) with h | h | h
      · exact card_lt b M R k r β hM hR h
      · exact absurd h hβt
      · have hβr : β ≠ r := fun hh => hrt ⟨hh, by omega⟩
        by_cases hB1 : L1nc b k > 1
        · by_cases hs : β % (k / Bpart b k) = sStar b k
          · exact card_top_iso b M R k r β hM hR h hB1 hs hβr
          · have hnot : ¬ (L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k) :=
              fun hh => hs hh.2
            by_cases hs2 : sStar b k < β % (k / Bpart b k)
            · exact card_top_cross b M R k r β hM hR h hnot hs2 hβr
            · exact card_top_merged b M R k r β hM hR h hnot hs2 hβr
        · have hnot : ¬ (L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k) :=
            fun hh => hB1 hh.1
          by_cases hs2 : sStar b k < β % (k / Bpart b k)
          · exact card_top_cross b M R k r β hM hR h hnot hs2 hβr
          · exact card_top_merged b M R k r β hM hR h hnot hs2 hβr


/-- dip（proof.md:515-570，子句 2 恰当性）：`B=2 ∧ α_r=0 ∧ s_r=s*` 时合并键类
`(s_r,(0,R),acc=1)` 的 `acc` 与 `nxt` 恒定（类内态全在 `β=r<t`、`μ=R`），故不分裂，
`e=0`。本条签名：该情形下键计数中该类 contributes 1（在 `ncKey_card` 中以子句 2 实现；
此处独立条目只记 dip 的 acc/nxt 恒定性，供填充 `ncKey_card` 用）。M。 -/
lemma dip_const (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (hB : Bpart b k = 2) (hα : r / (k / Bpart b k) = 0)
    (hs : r % (k / Bpart b k) = sStar b k) (β : ℕ) (xs : ℕ × ℕ × ℕ)
    (hβ : β % (k / Bpart b k) = sStar b k) (hβlt : β < TD.thresh b k)
    (hxs : ncKey b M R k r β xs = ncKey b M R k r r (1, 0, R)) :
    accNC R r β xs = 1 := by
  have h4 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) hxs
  simp only [ncKey] at h4
  split_ifs at h4 <;> simp [accNC, cntOf] at h4 ⊢ <;> exact h4

/-- crossed 前向纯算术核心：sp 命中 ⇒ B-1≤α ∧ s4≤σ。 -/
lemma cross_fwd (b k B K0 Q1 L1 L2 r sp d : ℕ)
    (hb : 0 < b) (hk : 0 < k) (hB : 2 ≤ B) (hK0 : 0 < K0) (hQ1 : 0 < Q1)
    (hkB : k = B * K0) (hbB : b = B * Q1)
    (hL1K0 : L1 ≤ K0) (hL1pos : 0 < L1)
    (hL2eq : L2 - 1 = (L1 - 1) / b)
    (hsp : K0 - L2 < sp) (hspK : sp < K0) (hd : d < b)
    (hr : r < k) (hhit : (b * sp + d) % k = r) :
    B - 1 ≤ r / K0 ∧ K0 - b * (L2 - 1) ≤ r % K0 := by
  have hdm1 : k * ((b * sp + d) / k) + (b * sp + d) % k = b * sp + d :=
    Nat.div_add_mod _ _
  have hdm2 : K0 * (r / K0) + r % K0 = r := Nat.div_add_mod r K0
  have hrlt : r % K0 < K0 := Nat.mod_lt r hK0
  have hbK0 : b * K0 = Q1 * k := by
    calc b * K0 = (B * Q1) * K0 := by rw [hbB]
      _ = Q1 * (B * K0) := by ring
      _ = Q1 * k := by rw [hkB]
  set j := (b * sp + d) / k with hjdef
  have hjle : b * sp + d < Q1 * k := by
    have h1 : b * sp ≤ b * (K0 - 1) := Nat.mul_le_mul_left b (by omega)
    have h2 : b * (K0 - 1) = b * K0 - b := by rw [Nat.mul_sub, Nat.mul_one]
    have h3 : d < b := hd
    calc b * sp + d ≤ b * (K0 - 1) + (b - 1) := by omega
      _ = b * K0 - 1 := by
        have e : b ≤ b * K0 := by
          calc b = b * 1 := by rw [Nat.mul_one]
            _ ≤ b * K0 := Nat.mul_le_mul_left b hK0
        omega
      _ < Q1 * k := by
        have hpos : 0 < Q1 * k := Nat.mul_pos hQ1 hk
        omega
  have hjQ : j + 1 ≤ Q1 := by
    rw [hjdef, Nat.add_one_le_iff]
    rw [Nat.div_lt_iff_lt_mul hk]
    have e : Q1 * k = k * Q1 := Nat.mul_comm _ _
    omega
  have hjEq : j = Q1 - 1 := by
    by_contra hjne
    have hj1 : j + 1 ≤ Q1 - 1 := by omega
    have hle : b * sp + d ≤ k * (Q1 - 2) + r := by
      have h1 : k * j + r = b * sp + d := by
        rw [hhit] at hdm1
        omega
      have h2 : j ≤ Q1 - 2 := by omega
      have h3 : k * j ≤ k * (Q1 - 2) := Nat.mul_le_mul_left k h2
      omega
    have hge : Q1 * k - b * (L2 - 1) ≤ b * sp + d := by
      have h1 : sp ≥ K0 - L2 + 1 := by omega
      have h2 : b * (K0 - L2 + 1) ≤ b * sp := Nat.mul_le_mul_left b h1
      have e1 : b * (K0 - L2 + 1) = b * K0 - b * (L2 - 1) := by
        have hq : K0 - L2 + 1 = 1 + (K0 - L2) := by omega
        have e2 : b * (K0 - L2) = b * K0 - b * L2 := by rw [Nat.mul_sub]
        have e3 : b * L2 = b * (L2 - 1) + b := by
          have hq2 : L2 - 1 + 1 = L2 := by omega
          calc b * L2 = b * (L2 - 1 + 1) := by rw [hq2]
            _ = b * (L2 - 1) + b := by ring
        have e4 : b ≤ b * K0 := by
          calc b = b * 1 := by rw [Nat.mul_one]
            _ ≤ b * K0 := Nat.mul_le_mul_left b hK0
        rw [hq]
        have e5 : b * (1 + (K0 - L2)) = b + b * (K0 - L2) := by ring
        rw [e5, e2, e3]
        have e6 : b * (L2 - 1) + b ≤ b * K0 := by
          have h1 : b * (L2 - 1) + b = b * L2 := by
            have hq2 : L2 - 1 + 1 = L2 := by omega
            calc b * (L2 - 1) + b = b * (L2 - 1) + b * 1 := by rw [Nat.mul_one]
              _ = b * (L2 - 1 + 1) := by ring
              _ = b * L2 := by rw [hq2]
          rw [h1]
          have hL2le : L2 ≤ K0 := by
            have h3 : L2 - 1 = (L1 - 1) / b := hL2eq
            have h4 : (L1 - 1) / b ≤ L1 - 1 := Nat.div_le_self _ _
            have h5 : 1 ≤ L2 := by omega
            omega
          exact Nat.mul_le_mul_left b hL2le
        omega
      have hge2 : b * K0 - b * (L2 - 1) ≤ b * sp + d := by omega
      have hbK0' : b * K0 = Q1 * k := hbK0
      omega
    have hQ1ge2 : 2 ≤ Q1 := by
      have hj1' : j + 1 ≤ Q1 - 1 := hj1
      have hj0 : 0 ≤ j := Nat.zero_le j
      omega
    have hlt : k * (Q1 - 2) + r < Q1 * k - b * (L2 - 1) := by
      have e1 : k * (Q1 - 2) = Q1 * k - 2 * k := by
        have hq : Q1 - 2 + 2 = Q1 := by omega
        have e : k * (Q1 - 2) = k * Q1 - 2 * k := by
          rw [Nat.mul_sub]
          ring
        have e2 : k * Q1 = Q1 * k := Nat.mul_comm _ _
        omega
      have hble : b * (L2 - 1) ≤ K0 := by
        have h1 : b * (L2 - 1) = b * ((L1 - 1) / b) := by rw [hL2eq]
        have h2 : b * ((L1 - 1) / b) ≤ L1 - 1 := by
          have h := Nat.mul_div_le (L1 - 1) b
          have e : b * ((L1 - 1) / b) = ((L1 - 1) / b) * b := Nat.mul_comm _ _
          omega
        omega
      have hkB2 : K0 ≤ k := by
        calc K0 = 1 * K0 := by rw [Nat.one_mul]
          _ ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega : 1 ≤ B)
          _ = k := hkB.symm
      have e2 : Q1 * k = (Q1 - 2) * k + 2 * k := by
        have hq : Q1 - 2 + 2 = Q1 := by omega
        calc Q1 * k = (Q1 - 2 + 2) * k := by rw [hq]
          _ = (Q1 - 2) * k + 2 * k := by ring
      have hrk : r < k := hr
      have hcomm : k * (Q1 - 2) = (Q1 - 2) * k := Nat.mul_comm _ _
      have hcomm2 : Q1 * k = k * Q1 := Nat.mul_comm _ _
      have hbleK : b * (L2 - 1) ≤ K0 := hble
      have hkBK : k = B * K0 := hkB
      have hfinal : k * (Q1 - 2) + r < Q1 * k - b * (L2 - 1) := by
        have hble' : b * (L2 - 1) ≤ K0 - 1 := by
          have h1 : b * (L2 - 1) = b * ((L1 - 1) / b) := by rw [hL2eq]
          have h2 : b * ((L1 - 1) / b) ≤ L1 - 1 := by
            have h := Nat.mul_div_le (L1 - 1) b
            have e : b * ((L1 - 1) / b) = ((L1 - 1) / b) * b := Nat.mul_comm _ _
            omega
          have h3 : L1 - 1 ≤ K0 - 1 := by omega
          omega
        have e2' : Q1 * k = (Q1 - 2) * k + 2 * k := e2
        have hcomm' : k * (Q1 - 2) = (Q1 - 2) * k := hcomm
        have hrk2 : r < k := hr
        have hkK : K0 ≤ k := hkB2
        omega
      exact hfinal
    have hcontra : b * sp + d < Q1 * k - b * (L2 - 1) := lt_of_le_of_lt hle hlt
    exact absurd hcontra (not_lt.mpr hge)
  have hbs : b * sp + d = r + (Q1 - 1) * k := by
    have h1 : k * j + r = b * sp + d := by
      rw [hhit] at hdm1
      omega
    rw [hjEq] at h1
    have e : k * (Q1 - 1) = (Q1 - 1) * k := Nat.mul_comm _ _
    omega
  have hge1 : Q1 * k - b * (L2 - 1) ≤ b * sp + d := by
    have h1 : sp ≥ K0 - L2 + 1 := by omega
    have h2 : b * (K0 - L2 + 1) ≤ b * sp := Nat.mul_le_mul_left b h1
    have e1 : b * (K0 - L2 + 1) = b * K0 - b * (L2 - 1) := by
      have hq : K0 - L2 + 1 = 1 + (K0 - L2) := by omega
      have e2 : b * (K0 - L2) = b * K0 - b * L2 := by rw [Nat.mul_sub]
      have e3 : b * L2 = b * (L2 - 1) + b := by
        have hq2 : L2 - 1 + 1 = L2 := by omega
        calc b * L2 = b * (L2 - 1 + 1) := by rw [hq2]
          _ = b * (L2 - 1) + b := by ring
      have e4 : b ≤ b * K0 := by
        calc b = b * 1 := by rw [Nat.mul_one]
          _ ≤ b * K0 := Nat.mul_le_mul_left b hK0
      rw [hq]
      have e5 : b * (1 + (K0 - L2)) = b + b * (K0 - L2) := by ring
      rw [e5, e2, e3]
      have e6 : b * (L2 - 1) + b ≤ b * K0 := by
        have h1 : b * (L2 - 1) + b = b * L2 := by
          have hq2 : L2 - 1 + 1 = L2 := by omega
          calc b * (L2 - 1) + b = b * (L2 - 1) + b * 1 := by rw [Nat.mul_one]
            _ = b * (L2 - 1 + 1) := by ring
            _ = b * L2 := by rw [hq2]
        rw [h1]
        have hL2le : L2 ≤ K0 := by
          have h3 : L2 - 1 = (L1 - 1) / b := hL2eq
          have h4 : (L1 - 1) / b ≤ L1 - 1 := Nat.div_le_self _ _
          have h5 : 1 ≤ L2 := by omega
          omega
        exact Nat.mul_le_mul_left b hL2le
      omega
    omega
  have hαK : (r / K0) * K0 + r % K0 = r := by
    have h := Nat.div_add_mod r K0
    have e : (r / K0) * K0 = K0 * (r / K0) := Nat.mul_comm _ _
    omega
  have hQk : Q1 * k = (Q1 - 1) * k + k := by
    have hq : Q1 - 1 + 1 = Q1 := by omega
    calc Q1 * k = (Q1 - 1 + 1) * k := by rw [hq]
      _ = (Q1 - 1) * k + k := by ring
  have hkBK : k = B * K0 := hkB
  have hble : b * (L2 - 1) ≤ K0 := by
    have h1 : b * (L2 - 1) = b * ((L1 - 1) / b) := by rw [hL2eq]
    have h2 : b * ((L1 - 1) / b) ≤ L1 - 1 := by
      have h := Nat.mul_div_le (L1 - 1) b
      have e : b * ((L1 - 1) / b) = ((L1 - 1) / b) * b := Nat.mul_comm _ _
      omega
    omega
  have hspd : b * sp + d = (r / K0) * K0 + r % K0 + (Q1 - 1) * (B * K0) := by
    have e : (Q1 - 1) * (B * K0) = (Q1 - 1) * k := by rw [hkB]
    omega
  constructor
  · by_contra hα
    push_neg at hα
    have hα1 : r / K0 ≤ B - 2 := by omega
    have hle : (r / K0) * K0 + r % K0 + (Q1 - 1) * (B * K0) ≤
        (B - 2) * K0 + (K0 - 1) + (Q1 - 1) * (B * K0) := by
      have h1 : (r / K0) * K0 ≤ (B - 2) * K0 := Nat.mul_le_mul_right K0 hα1
      have h2 : r % K0 ≤ K0 - 1 := by omega
      omega
    have hcontra : b * sp + d < Q1 * k - b * (L2 - 1) := by
      have hble' : b * (L2 - 1) ≤ K0 - 1 := by
        have h1 : b * (L2 - 1) = b * ((L1 - 1) / b) := by rw [hL2eq]
        have h2 : b * ((L1 - 1) / b) ≤ L1 - 1 := by
          have h := Nat.mul_div_le (L1 - 1) b
          have e : b * ((L1 - 1) / b) = ((L1 - 1) / b) * b := Nat.mul_comm _ _
          omega
        have h3 : L1 - 1 ≤ K0 - 1 := by omega
        omega
      have e1 : Q1 * k = (Q1 - 1) * k + k := hQk
      have e2 : (Q1 - 1) * k = (Q1 - 1) * (B * K0) := by rw [hkB]
      have e3 : k = B * K0 := hkB
      have hcomm : (Q1 - 1) * (B * K0) = (B * K0) * (Q1 - 1) := Nat.mul_comm _ _
      have hge : (B - 1) * K0 = B * K0 - K0 := by rw [Nat.sub_mul, Nat.one_mul]
      have hge2 : (B - 2) * K0 = (B - 1) * K0 - K0 := by
        have hq : B - 2 + 1 = B - 1 := by omega
        have e : (B - 2) * K0 + K0 = (B - 1) * K0 := by
          calc (B - 2) * K0 + K0 = (B - 2) * K0 + 1 * K0 := by rw [Nat.one_mul]
            _ = (B - 2 + 1) * K0 := by ring
            _ = (B - 1) * K0 := by rw [hq]
        omega
      have hle' : (B - 2) * K0 + (K0 - 1) + (Q1 - 1) * (B * K0) <
          Q1 * k - b * (L2 - 1) := by
        have hsum : (B - 2) * K0 + (K0 - 1) + (Q1 - 1) * (B * K0) + b * (L2 - 1) < Q1 * k := by
          have e4 : (Q1 - 1) * (B * K0) + (B - 1) * K0 = Q1 * k - K0 := by
            have e5 : (Q1 - 1) * (B * K0) + B * K0 = Q1 * k := by
              have hq : Q1 - 1 + 1 = Q1 := by omega
              calc (Q1 - 1) * (B * K0) + B * K0 = (Q1 - 1) * (B * K0) + 1 * (B * K0) := by rw [Nat.one_mul]
                _ = (Q1 - 1 + 1) * (B * K0) := by ring
                _ = Q1 * (B * K0) := by rw [hq]
                _ = Q1 * k := by rw [hkB]
            have e6 : (B - 1) * K0 = B * K0 - K0 := hge
            have e7 : Q1 * k - K0 = (Q1 - 1) * (B * K0) + (B * K0 - K0) := by
              have e5' : (Q1 - 1) * (B * K0) + B * K0 = Q1 * k := e5
              have e8 : K0 ≤ Q1 * k := by
                have hKk : K0 ≤ k := by
                  calc K0 = 1 * K0 := by rw [Nat.one_mul]
                    _ ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega : 1 ≤ B)
                    _ = k := hkB.symm
                calc K0 ≤ k := hKk
                  _ ≤ Q1 * k := Nat.le_mul_of_pos_left k hQ1
              have e9 : (Q1 - 1) * (B * K0) + (B * K0 - K0) = Q1 * k - K0 := by
                have e10 : B * K0 - K0 + K0 = B * K0 := by
                  have hge10 : K0 ≤ B * K0 := Nat.le_mul_of_pos_left K0 (by omega : 0 < B)
                  omega
                omega
              exact e9.symm
            omega
          have hble'' : b * (L2 - 1) ≤ K0 - 1 := hble'
          have hge2' : (B - 2) * K0 = (B - 1) * K0 - K0 := hge2
          have e4' : (Q1 - 1) * (B * K0) + (B - 1) * K0 = Q1 * k - K0 := e4
          have hK1 : 1 ≤ K0 := hK0
          have hB1 : (B - 1) * K0 ≥ K0 := by
            calc (B - 1) * K0 ≥ 1 * K0 := Nat.mul_le_mul_right K0 (by omega)
              _ = K0 := Nat.one_mul K0
          omega
        omega
      exact lt_of_le_of_lt (hspd ▸ hle) hle'
    exact absurd hcontra (not_lt.mpr hge1)
  · by_contra hσ
    push_neg at hσ
    have hσ1 : r % K0 < K0 - b * (L2 - 1) := hσ
    have hαge : B - 1 ≤ r / K0 := by
      by_contra hα
      push_neg at hα
      have hα1 : r / K0 ≤ B - 2 := by omega
      have hle : (r / K0) * K0 + r % K0 + (Q1 - 1) * (B * K0) ≤
          (B - 2) * K0 + (K0 - 1) + (Q1 - 1) * (B * K0) := by
        have h1 : (r / K0) * K0 ≤ (B - 2) * K0 := Nat.mul_le_mul_right K0 hα1
        have h2 : r % K0 ≤ K0 - 1 := by omega
        omega
      have hcontra : b * sp + d < Q1 * k - b * (L2 - 1) := by
        have hble' : b * (L2 - 1) ≤ K0 - 1 := by
          have h1 : b * (L2 - 1) = b * ((L1 - 1) / b) := by rw [hL2eq]
          have h2 : b * ((L1 - 1) / b) ≤ L1 - 1 := by
            have h := Nat.mul_div_le (L1 - 1) b
            have e : b * ((L1 - 1) / b) = ((L1 - 1) / b) * b := Nat.mul_comm _ _
            omega
          have h3 : L1 - 1 ≤ K0 - 1 := by omega
          omega
        have e1 : Q1 * k = (Q1 - 1) * k + k := hQk
        have e2 : (Q1 - 1) * k = (Q1 - 1) * (B * K0) := by rw [hkB]
        have e3 : k = B * K0 := hkB
        have hcomm : (Q1 - 1) * (B * K0) = (B * K0) * (Q1 - 1) := Nat.mul_comm _ _
        have hge : (B - 1) * K0 = B * K0 - K0 := by rw [Nat.sub_mul, Nat.one_mul]
        have hge2 : (B - 2) * K0 = (B - 1) * K0 - K0 := by
          have hq : B - 2 + 1 = B - 1 := by omega
          have e : (B - 2) * K0 + K0 = (B - 1) * K0 := by
            calc (B - 2) * K0 + K0 = (B - 2) * K0 + 1 * K0 := by rw [Nat.one_mul]
              _ = (B - 2 + 1) * K0 := by ring
              _ = (B - 1) * K0 := by rw [hq]
          omega
        have hle' : (B - 2) * K0 + (K0 - 1) + (Q1 - 1) * (B * K0) <
            Q1 * k - b * (L2 - 1) := by
          have hsum : (B - 2) * K0 + (K0 - 1) + (Q1 - 1) * (B * K0) + b * (L2 - 1) < Q1 * k := by
            have e4 : (Q1 - 1) * (B * K0) + (B - 1) * K0 = Q1 * k - K0 := by
              have e5 : (Q1 - 1) * (B * K0) + B * K0 = Q1 * k := by
                have hq : Q1 - 1 + 1 = Q1 := by omega
                calc (Q1 - 1) * (B * K0) + B * K0 = (Q1 - 1) * (B * K0) + 1 * (B * K0) := by rw [Nat.one_mul]
                  _ = (Q1 - 1 + 1) * (B * K0) := by ring
                  _ = Q1 * (B * K0) := by rw [hq]
                  _ = Q1 * k := by rw [hkB]
              have e6 : (B - 1) * K0 = B * K0 - K0 := hge
              have e7 : Q1 * k - K0 = (Q1 - 1) * (B * K0) + (B * K0 - K0) := by
                have e5' : (Q1 - 1) * (B * K0) + B * K0 = Q1 * k := e5
                have e8 : K0 ≤ Q1 * k := by
                  have hKk : K0 ≤ k := by
                    calc K0 = 1 * K0 := by rw [Nat.one_mul]
                      _ ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega : 1 ≤ B)
                      _ = k := hkB.symm
                  calc K0 ≤ k := hKk
                    _ ≤ Q1 * k := Nat.le_mul_of_pos_left k hQ1
                have e9 : (Q1 - 1) * (B * K0) + (B * K0 - K0) = Q1 * k - K0 := by
                  have e10 : B * K0 - K0 + K0 = B * K0 := by
                    have hge10 : K0 ≤ B * K0 := Nat.le_mul_of_pos_left K0 (by omega : 0 < B)
                    omega
                  omega
                exact e9.symm
              omega
            have hble'' : b * (L2 - 1) ≤ K0 - 1 := hble'
            have hge2' : (B - 2) * K0 = (B - 1) * K0 - K0 := hge2
            have e4' : (Q1 - 1) * (B * K0) + (B - 1) * K0 = Q1 * k - K0 := e4
            have hK1 : 1 ≤ K0 := hK0
            have hB1 : (B - 1) * K0 ≥ K0 := by
              calc (B - 1) * K0 ≥ 1 * K0 := Nat.mul_le_mul_right K0 (by omega)
                _ = K0 := Nat.one_mul K0
            omega
          omega
        exact lt_of_le_of_lt (hspd ▸ hle) hle'
      exact absurd hcontra (not_lt.mpr hge1)
    have hdecomp : (r / K0) * K0 = (B - 1) * K0 + ((r / K0) - (B - 1)) * K0 := by
      have hq : B - 1 + ((r / K0) - (B - 1)) = r / K0 := by omega
      have hstep : (r / K0) * K0 = (B - 1 + ((r / K0) - (B - 1))) * K0 :=
        congrArg (fun x : ℕ => x * K0) hq.symm
      calc (r / K0) * K0 = (B - 1 + ((r / K0) - (B - 1))) * K0 := hstep
        _ = (B - 1) * K0 + ((r / K0) - (B - 1)) * K0 := by ring
    have hle2 : b * sp + d < Q1 * k - b * (L2 - 1) := by
      have e1 : Q1 * k = (Q1 - 1) * k + k := hQk
      have e2 : (Q1 - 1) * k = (Q1 - 1) * (B * K0) := by rw [hkB]
      have e3 : k = (B - 1) * K0 + K0 := by
        have hq : B - 1 + 1 = B := by omega
        have hstep : B * K0 = (B - 1 + 1) * K0 := congrArg (fun x : ℕ => x * K0) hq.symm
        calc k = B * K0 := hkB
          _ = (B - 1 + 1) * K0 := hstep
          _ = (B - 1) * K0 + K0 := by ring
      have hcomm : (Q1 - 1) * (B * K0) = (B * K0) * (Q1 - 1) := Nat.mul_comm _ _
      have hdeg : ((r / K0) - (B - 1)) * K0 ≥ 0 := Nat.zero_le _
      have hspd' : b * sp + d = (B - 1) * K0 + ((r / K0) - (B - 1)) * K0 + r % K0 + (Q1 - 1) * (B * K0) := by
        omega
      have hsum : (B - 1) * K0 + ((r / K0) - (B - 1)) * K0 + r % K0 + (Q1 - 1) * (B * K0) + b * (L2 - 1) < Q1 * k := by
        have e4 : (Q1 - 1) * (B * K0) + (B - 1) * K0 = Q1 * k - K0 := by
          have e5 : (Q1 - 1) * (B * K0) + B * K0 = Q1 * k := by
            have hq : Q1 - 1 + 1 = Q1 := by omega
            calc (Q1 - 1) * (B * K0) + B * K0 = (Q1 - 1) * (B * K0) + 1 * (B * K0) := by rw [Nat.one_mul]
              _ = (Q1 - 1 + 1) * (B * K0) := by ring
              _ = Q1 * (B * K0) := by rw [hq]
              _ = Q1 * k := by rw [hkB]
          have e6 : (B - 1) * K0 = B * K0 - K0 := by rw [Nat.sub_mul, Nat.one_mul]
          have e7 : Q1 * k - K0 = (Q1 - 1) * (B * K0) + (B * K0 - K0) := by
            have e5' : (Q1 - 1) * (B * K0) + B * K0 = Q1 * k := e5
            have e8 : K0 ≤ Q1 * k := by
              have hKk : K0 ≤ k := by
                calc K0 = 1 * K0 := by rw [Nat.one_mul]
                  _ ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega : 1 ≤ B)
                  _ = k := hkB.symm
              calc K0 ≤ k := hKk
                _ ≤ Q1 * k := Nat.le_mul_of_pos_left k hQ1
            have e9 : (Q1 - 1) * (B * K0) + (B * K0 - K0) = Q1 * k - K0 := by
              have e10 : B * K0 - K0 + K0 = B * K0 := by
                have hge10 : K0 ≤ B * K0 := Nat.le_mul_of_pos_left K0 (by omega : 0 < B)
                omega
              omega
            exact e9.symm
          omega
        have hσ2 : r % K0 + b * (L2 - 1) < K0 := by omega
        have hdeg2 : ((r / K0) - (B - 1)) * K0 ≥ 0 := Nat.zero_le _
        have e4' : (Q1 - 1) * (B * K0) + (B - 1) * K0 = Q1 * k - K0 := e4
        have hcomm2 : (Q1 - 1) * (B * K0) = (B * K0) * (Q1 - 1) := Nat.mul_comm _ _
        have hαle : r / K0 ≤ B - 1 := by
          have h1 : r / K0 * K0 ≤ r := by
            have h := Nat.div_add_mod r K0
            have e : (r / K0) * K0 = K0 * (r / K0) := Nat.mul_comm _ _
            omega
          have h2 : r < B * K0 := by rw [← hkB]; exact hr
          by_contra hgt
          push_neg at hgt
          have h3 : B * K0 ≤ (r / K0) * K0 := Nat.mul_le_mul_right K0 (by omega)
          omega
        have hdeg0 : ((r / K0) - (B - 1)) * K0 = 0 := by
          have h1 : (r / K0) - (B - 1) = 0 := by omega
          rw [h1, Nat.zero_mul]
        omega
      omega
    exact absurd hle2 (not_lt.mpr hge1)

/-- crossed 后向核心（同 Scratch15 的 cross_bwd15，移植入本文件并改名）。 -/
lemma cross_bwd (b k B K0 Q1 L1 L2 r : ℕ)
    (hb : 0 < b) (hk : 0 < k) (hB : 2 ≤ B) (hK0 : 0 < K0) (hQ1 : 0 < Q1)
    (hkB : k = B * K0) (hbB : b = B * Q1)
    (hL1K0 : L1 ≤ K0) (hL1pos : 0 < L1) (hL2pos : 0 < L2)
    (hL2eq : L2 - 1 = (L1 - 1) / b)
    (hr : r < k)
    (hα : B - 1 ≤ r / K0) (hσ : K0 - b * (L2 - 1) ≤ r % K0) :
    ∃ sp d, K0 - L2 < sp ∧ sp < K0 ∧ d < b ∧ (b * sp + d) % k = r := by
  have hbK0 : b * K0 = Q1 * k := by
    calc b * K0 = (B * Q1) * K0 := by rw [hbB]
      _ = Q1 * (B * K0) := by ring
      _ = Q1 * k := by rw [hkB]
  have hL2pos' : 0 < L2 := hL2pos
  have hble : b * (L2 - 1) ≤ K0 := by
    have h1 : b * (L2 - 1) = b * ((L1 - 1) / b) := by rw [hL2eq]
    have h2 : b * ((L1 - 1) / b) ≤ L1 - 1 := by
      have h := Nat.mul_div_le (L1 - 1) b
      have e : b * ((L1 - 1) / b) = ((L1 - 1) / b) * b := Nat.mul_comm _ _
      omega
    omega
  set N := r + (Q1 - 1) * k with hNdef
  set sp := N / b with hspdef
  set d := N % b with hddef
  have hNdecomp : b * sp + d = N := by
    have h := Nat.div_add_mod N b
    have e2 : b * sp = sp * b := Nat.mul_comm _ _
    omega
  have hdlt : d < b := Nat.mod_lt N hb
  have hspK : sp < K0 := by
    rw [hspdef, Nat.div_lt_iff_lt_mul hb]
    have h1 : N < Q1 * k := by
      have h2 : (Q1 - 1) * k + k = Q1 * k := by
        have hq : Q1 - 1 + 1 = Q1 := by omega
        calc (Q1 - 1) * k + k = (Q1 - 1) * k + 1 * k := by rw [Nat.one_mul]
          _ = (Q1 - 1 + 1) * k := by ring
          _ = Q1 * k := by rw [hq]
      have hrk : r < k := hr
      omega
    have e : Q1 * k = K0 * b := by
      calc Q1 * k = b * K0 := hbK0.symm
        _ = K0 * b := Nat.mul_comm _ _
    omega
  have hspgt : K0 - L2 < sp := by
    have hspge : K0 - L2 + 1 ≤ sp := by
      rw [hspdef]
      exact Nat.le_div_iff_mul_le hb |>.mpr (by
        have hge0 : b * (K0 - L2 + 1) ≤ N := by
          have e1 : b * (K0 - L2 + 1) = b * K0 - b * (L2 - 1) := by
            have hq : K0 - L2 + 1 = 1 + (K0 - L2) := by omega
            have e2 : b * (K0 - L2) = b * K0 - b * L2 := by rw [Nat.mul_sub]
            have e3 : b * L2 = b * (L2 - 1) + b := by
              have hq2 : L2 - 1 + 1 = L2 := by omega
              calc b * L2 = b * (L2 - 1 + 1) := by rw [hq2]
                _ = b * (L2 - 1) + b := by ring
            have e4 : b ≤ b * K0 := by
              calc b = b * 1 := by rw [Nat.mul_one]
                _ ≤ b * K0 := Nat.mul_le_mul_left b hK0
            rw [hq]
            have e5 : b * (1 + (K0 - L2)) = b + b * (K0 - L2) := by ring
            rw [e5, e2, e3]
            have e6 : b * (L2 - 1) + b ≤ b * K0 := by
              have h1 : b * (L2 - 1) + b = b * L2 := by
                have hq2 : L2 - 1 + 1 = L2 := by omega
                calc b * (L2 - 1) + b = b * (L2 - 1) + b * 1 := by rw [Nat.mul_one]
                  _ = b * (L2 - 1 + 1) := by ring
                  _ = b * L2 := by rw [hq2]
              rw [h1]
              have hL2le : L2 ≤ K0 := by
                have h3 : L2 - 1 = (L1 - 1) / b := hL2eq
                have h4 : (L1 - 1) / b ≤ L1 - 1 := Nat.div_le_self _ _
                have h5 : 1 ≤ L2 := by omega
                omega
              exact Nat.mul_le_mul_left b hL2le
            omega
          have hαK : (r / K0) * K0 + r % K0 = r := by
            have h := Nat.div_add_mod r K0
            have e : (r / K0) * K0 = K0 * (r / K0) := Nat.mul_comm _ _
            omega
          have hσ' : K0 - b * (L2 - 1) ≤ r % K0 := hσ
          have hα' : B - 1 ≤ r / K0 := hα
          have hQk : Q1 * k = (Q1 - 1) * k + k := by
            have hq : Q1 - 1 + 1 = Q1 := by omega
            calc Q1 * k = (Q1 - 1 + 1) * k := by rw [hq]
              _ = (Q1 - 1) * k + k := by ring
          have hkBK : k = B * K0 := hkB
          have hbK0' : b * K0 = Q1 * k := hbK0
          have hcomm : (Q1 - 1) * k = k * (Q1 - 1) := Nat.mul_comm _ _
          have hcomm2 : Q1 * k = k * Q1 := Nat.mul_comm _ _
          have hαK' : K0 * (r / K0) + r % K0 = r := Nat.div_add_mod r K0
          have hαmul : (B - 1) * K0 ≤ (r / K0) * K0 := Nat.mul_le_mul_right K0 hα'
          have hαcomm : (r / K0) * K0 = K0 * (r / K0) := Nat.mul_comm _ _
          have hBk : (B - 1) * K0 + K0 = B * K0 := by
            have hq : B - 1 + 1 = B := by omega
            calc (B - 1) * K0 + K0 = (B - 1) * K0 + 1 * K0 := by rw [Nat.one_mul]
              _ = (B - 1 + 1) * K0 := by ring
              _ = B * K0 := by rw [hq]
          have hσmul : K0 ≤ r % K0 + b * (L2 - 1) := by omega
          calc b * (K0 - L2 + 1) = b * K0 - b * (L2 - 1) := e1
            _ ≤ (Q1 - 1) * k + r := by omega
            _ ≤ N := by omega
        calc (K0 - L2 + 1) * b = b * (K0 - L2 + 1) := Nat.mul_comm _ _
          _ ≤ N := hge0)
    omega
  have hhit : (b * sp + d) % k = r := by
    rw [hNdecomp, hNdef]
    have e : (r + (Q1 - 1) * k) % k = r % k := by
      rw [Nat.add_comm, Nat.mul_comm (Q1 - 1) k, Nat.mul_add_mod k]
    rw [Nat.mod_eq_of_lt hr] at e
    exact e
  exact ⟨sp, d, hspgt, hspK, hdlt, hhit⟩

/-- s4 前驱方程（proof.md:643-665）：交叉前驱存在性（有界 `sp < K0` 形）。
`inCr` 含上界 `s < K0`（见 NCTD_Key 的 `inCr` 注释，Round 3 补）。 -/
lemma crossed_predecessor (b k r : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) :
    (∃ sp, inCr b k r sp) ↔
      (let B := Bpart b k
       let K0 := k / B
       let t := TD.thresh b k
       let s2 := t + 1 - (B - 1) * K0
       let s4 := if s2 < K0 then s2 + (K0 - s2) % b else K0
       B - 1 ≤ r / K0 ∧ s4 ≤ r % K0) := by
  have hkpos : 0 < k := by
    by_contra h
    push Not at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  obtain ⟨hfloor, hL1pos, hL1leK0⟩ := t_eq b k hb hk1 hk2 hk3
  have hK0pos : 0 < k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  have hkB : k = Bpart b k * (k / Bpart b k) := hk_eq.symm
  have hbB : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
  have hQ1pos : 0 < b / Bpart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos
  set B := Bpart b k with hBdef
  set K0 := k / B with hK0def
  set Q1 := b / B with hQ1def
  have hL1nc : L1nc b k = ((K0 + Q1 - 1) / Q1) := rfl
  have hL2nc : L2nc b k = ((K0 + Q1 - 1) / Q1 + b - 1) / b := rfl
  have hL1pos' : 0 < L1nc b k := hL1pos
  have hL2pos : 0 < L2nc b k := by
    have h1 : 0 < (L1nc b k + b - 1) / b :=
      Nat.div_pos (by omega) (by omega)
    exact h1
  have hL2eq : L2nc b k - 1 = (L1nc b k - 1) / b := by
    have hn : (L1nc b k + b - 1) = (L1nc b k - 1) + b := by omega
    have hstep : ((L1nc b k - 1) + b) / b = (L1nc b k - 1) / b + 1 := by
      have hcomm2 : (L1nc b k - 1) + b = b * 1 + (L1nc b k - 1) := by ring
      rw [hcomm2, Nat.add_comm (b * 1) _, Nat.add_mul_div_left _ _ (by omega : 0 < b)]
    have hn2 : (L1nc b k + b - 1) / b = (L1nc b k - 1) / b + 1 := by
      have h1 : (L1nc b k + b - 1) / b = ((L1nc b k - 1) + b) / b := by rw [hn]
      rw [h1]; exact hstep
    have hL2r : L2nc b k = (L1nc b k + b - 1) / b := rfl
    rw [hL2r]
    omega
  have hsStar : sStar b k = K0 - L2nc b k := rfl
  have hs2eq : TD.thresh b k + 1 - (B - 1) * K0 = K0 - L1nc b k + 1 := by
    have h1 : TD.thresh b k = (B - 1) * K0 + (K0 - L1nc b k) := by
      have h2 : B * K0 = (B - 1) * K0 + K0 := by
        have hq : B - 1 + 1 = B := by omega
        have hstep : B * K0 = (B - 1 + 1) * K0 := congrArg (fun x : ℕ => x * K0) hq.symm
        calc B * K0 = (B - 1 + 1) * K0 := hstep
          _ = (B - 1) * K0 + K0 := by ring
      have hf : TD.thresh b k = B * K0 - L1nc b k := hfloor
      omega
    omega
  have hs4eq : (if TD.thresh b k + 1 - (B - 1) * K0 < K0 then
        (TD.thresh b k + 1 - (B - 1) * K0) + (K0 - (TD.thresh b k + 1 - (B - 1) * K0)) % b
      else K0) = K0 - b * (L2nc b k - 1) := by
    have hs4c := s4_closed b k hb hk1 hk2 hk3
    have hL1r : L1nc b k = ((K0 + Q1 - 1) / Q1) := rfl
    have hL2r : L2nc b k - 1 =
        ((((K0 + Q1 - 1) / Q1 + b - 1) / b) - 1) := rfl
    by_cases hlt : TD.thresh b k + 1 - (B - 1) * K0 < K0
    · rw [if_pos hlt, hs2eq]
      have hs4c' : K0 - b * (L2nc b k - 1) = (K0 - L1nc b k + 1) + (L1nc b k - 1) % b := by
        have e1 : K0 - b * (L2nc b k - 1) =
            K0 - b * ((((K0 + Q1 - 1) / Q1 + b - 1) / b) - 1) := by rw [hL2r]
        rw [e1]
        have h1 : ((((K0 + Q1 - 1) / Q1 + b - 1) / b) - 1) =
            ((K0 + Q1 - 1) / Q1 - 1) / b := by
          have hn : ((K0 + Q1 - 1) / Q1 + b - 1) = (((K0 + Q1 - 1) / Q1 - 1) + b) := by
            have hge : 1 ≤ (K0 + Q1 - 1) / Q1 := hL1pos
            omega
          have hstep : ((((K0 + Q1 - 1) / Q1 - 1) + b) / b) =
              ((K0 + Q1 - 1) / Q1 - 1) / b + 1 := by
            have hcomm2 : (((K0 + Q1 - 1) / Q1 - 1) + b) =
                b * 1 + ((K0 + Q1 - 1) / Q1 - 1) := by ring
            rw [hcomm2, Nat.add_comm (b * 1) _, Nat.add_mul_div_left _ _ (by omega : 0 < b)]
          have hn2 : (((K0 + Q1 - 1) / Q1 + b - 1) / b) =
              ((K0 + Q1 - 1) / Q1 - 1) / b + 1 := by
            have hh1 : (((K0 + Q1 - 1) / Q1 + b - 1) / b) =
                ((((K0 + Q1 - 1) / Q1 - 1) + b) / b) :=
              congrArg (fun x : ℕ => x / b) hn
            rw [hh1]; exact hstep
          omega
        rw [h1]
        have hdm := Nat.div_add_mod ((K0 + Q1 - 1) / Q1 - 1) b
        have hcomm : b * (((K0 + Q1 - 1) / Q1 - 1) / b) =
            (((K0 + Q1 - 1) / Q1 - 1) / b) * b := Nat.mul_comm _ _
        have hge1 : (K0 + Q1 - 1) / Q1 ≤ K0 := hL1leK0
        have hL1r' : L1nc b k = (K0 + Q1 - 1) / Q1 := hL1r
        have hdm' : b * (((K0 + Q1 - 1) / Q1 - 1) / b) + ((K0 + Q1 - 1) / Q1 - 1) % b =
            (K0 + Q1 - 1) / Q1 - 1 := hdm
        rw [hL1r']
        omega
      have hL1ge2 : 2 ≤ L1nc b k := by
        have h1 : K0 - L1nc b k + 1 < K0 := by
          have hh : TD.thresh b k + 1 - (B - 1) * K0 < K0 := hlt
          rw [hs2eq] at hh
          exact hh
        omega
      have hsub : K0 - (K0 - L1nc b k + 1) = L1nc b k - 1 := by omega
      rw [hsub]
      omega
    · rw [if_neg hlt]
      have hL1eq1 : L1nc b k = 1 := by
        have h1 : ¬ TD.thresh b k + 1 - (B - 1) * K0 < K0 := hlt
        rw [hs2eq] at h1
        have h2 : L1nc b k ≤ K0 := hL1leK0
        have h3 : 1 ≤ L1nc b k := hL1pos
        omega
      have hL2eq1 : L2nc b k = 1 := by
        have h1 : L2nc b k - 1 = (L1nc b k - 1) / b := hL2eq
        rw [hL1eq1] at h1
        have h2 : (1 - 1) / b = 0 := by simp
        omega
      rw [hL2eq1]
      simp
  have hgoal : (∃ sp, inCr b k r sp) ↔ (B - 1 ≤ r / K0 ∧ K0 - b * (L2nc b k - 1) ≤ r % K0) := by
    constructor
    · rintro ⟨sp, hsp1, hspK, d, hd1, hhit1⟩
      have hspS : K0 - L2nc b k < sp := by
        rw [← hsStar]
        exact hsp1
      exact cross_fwd b k B K0 Q1 (L1nc b k) (L2nc b k) r sp d
        (by omega) hkpos hBge2 hK0pos hQ1pos hkB hbB hL1leK0 hL1pos' hL2eq
        hspS hspK hd1 hr hhit1
    · intro hcon
      obtain ⟨hα, hσ⟩ := hcon
      obtain ⟨sp, d, hspgt, hspK, hdlt, hhit⟩ := cross_bwd b k B K0 Q1 (L1nc b k) (L2nc b k) r
        (by omega) hkpos hBge2 hK0pos hQ1pos hkB hbB hL1leK0 hL1pos' hL2pos hL2eq
        hr hα hσ
      refine ⟨sp, ?_, hspK, d, hdlt, hhit⟩
      rw [hsStar]
      exact hspgt
  show (∃ sp, inCr b k r sp) ↔ (B - 1 ≤ r / K0 ∧
    (if TD.thresh b k + 1 - (B - 1) * K0 < K0 then
      (TD.thresh b k + 1 - (B - 1) * K0) + (K0 - (TD.thresh b k + 1 - (B - 1) * K0)) % b
    else K0) ≤ r % K0)
  rw [hs4eq]
  exact hgoal

end NCTD
