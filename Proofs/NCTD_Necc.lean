import Proofs.NCTD_Sem

/-!
# r41 NCTD：必要性（proof.md Lemma C，同商 ⟹ 同键）

- `necc_s_eq`：同商 ⟹ 同 s（`β ≠ t` 一侧用命中构造与 mod-K0 消去，另一侧对称）。
- `necc_t_eq`：两侧都在 t 时 `(cnt, kmp)` 相等（`hit_upper`/`hit_lower` 控制商首位）。
- `necc_step`：读同一位数后两侧同层，按后继所在层分离记录值；跨层情形
  （`necc_lt_t`、`necc_lt_gt`）都化成一步后继的同层比较。
- `necc_nxt_s`：nxt 分量由一位数后缀读出。
- `ncKey_necc`：总必要性。
-/

namespace NCTD

open EJC28P12

lemma necc_s_eq_ne (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (hne : N % k ≠ TD.thresh b k)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    (N % k) % (k / Bpart b k) = (N' % k) % (k / Bpart b k) := by
  have hkpos : 0 < k := by
    by_contra hc
    push_neg at hc
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hM0 : 0 < M := by omega
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hK0pos : 0 < k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  have hβlt : N % k < k := Nat.mod_lt _ hkpos
  have hβ'lt : N' % k < k := Nat.mod_lt _ hkpos
  by_cases hβh : (N % k) ≠ TD.thresh b k
  · -- β≠t: 取 N 侧命中 (s,u) 使 N 接受, v∈qTD N' 给 mod-k 等式,
    -- eq_of_mod_eq_K0 于 j=(N%k)%K0, j'=(N'%k)%K0, u 同.
    -- 注意 hmod 于 N' 侧是 ((N'%k)·b^s+u)%k=r, 非 (j'·b^s+u)%k=r;
    -- 由 succ_mod_k_of_s: ((N'%k)·b^s+u)%k = (j'·b^s+u)%k 当 s≥1
    -- (b^s 作为一位以后的乘积: (β·b^s+u)%k 展开为 βψ+u, ψ=b^s,
    -- 用 b·β ≡ b·s [MOD k] 的 s 步迭代). 此处用 mem_cons 归纳的形式:
    -- accept_of_coord 给 ((N'%k)·b^s+u)%k=r 直接; 再_mod_K0:
    -- j·b^s ≡ (N%k)·b^s [MOD K0] (b^s·(β-j) 中 β-j=K0·α, K0∣k).
    obtain ⟨yv, hyvM, hyvEq⟩ := TD.exists_yv_add
      (effNC b M k (N % k) (TD.xsOf b M (N / k))) R M hM0 hR
    obtain ⟨s, u, hu, hmod, hocc, hsge, hεgt, hεlt⟩ :=
      hitting_eps b k r (N % k) yv M hb hk1 hk2 hk3 hr hβlt hM hyvM
    have hspos : 0 < s := by omega
    obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = EJC28P12.wordOfLen (by omega : (2:ℕ) ≤ b) s u := ⟨_, rfl⟩
    have hvval : EJC28P12.val b v = u := by rw [hv]; exact EJC28P12.val_wordOfLen (by omega) s u
    have hvlen : v.length = s := by rw [hv]; exact EJC28P12.wordOfLen_length (by omega) hu
    have hoccN : TD.occTD b (((N % k) * b ^ s + u) / k) % M = yv := hocc
    have haccN : ∀ w : List (Fin b), w.length = s → EJC28P12.val b w = u →
        w ∈ TD.qTD b M R k r N := by
      intro w hwlen hwval
      rw [TD.accept_of_coord b M R k r N (by omega) hkpos w, hwlen, hwval]
      refine ⟨hmod, ?_⟩
      have hdig := digit_eq_c_iff_nc b k (N % k) s u hb hkpos hβlt hspos hu hβh
      have hbnd : (if (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 ∧
            (TD.xsOf b M (N / k)).2.1 = 1 then 1 else 0) =
          (TD.xsOf b M (N / k)).2.1 * (if TD.thresh b k < (N % k) then 1 else 0) := by
        by_cases hgt : TD.thresh b k < (N % k)
        · have hdigc : (((N % k) * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 := hdig.2 hgt
          rw [if_pos hgt]
          by_cases hk1' : (TD.xsOf b M (N / k)).2.1 = 1
          · rw [if_pos ⟨hdigc, hk1'⟩, hk1']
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
          M * (TD.occTD b (((N % k) * b ^ s + u) / k) / M) + yv := by
        have hdm := Nat.div_add_mod (TD.occTD b (((N % k) * b ^ s + u) / k)) M
        rw [hoccN] at hdm; omega
      rw [heq]
      have h3 : (TD.xsOf b M (N / k)).2.2 +
          (M * (TD.occTD b (((N % k) * b ^ s + u) / k) / M) + yv) +
          (TD.xsOf b M (N / k)).2.1 * (if TD.thresh b k < (N % k) then 1 else 0) =
          (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
            (if TD.thresh b k < (N % k) then 1 else 0)) + yv) +
            M * (TD.occTD b (((N % k) * b ^ s + u) / k) / M) := by ring
      rw [h3, Nat.add_mul_mod_self_left]
      have hmod_eq : (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
            (if TD.thresh b k < (N % k) then 1 else 0)) + yv) % M =
          (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1 *
            (if TD.thresh b k < (N % k) then 1 else 0)) % M + yv) % M := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hyvM]
      rw [hmod_eq, ← heffN]
      exact hyvEq
    have hvN : v ∈ TD.qTD b M R k r N := haccN v hvlen hvval
    have hvN' : v ∈ TD.qTD b M R k r N' := by rw [← h]; exact hvN
    rw [TD.accept_of_coord b M R k r N' (by omega) hkpos v, hvlen, hvval] at hvN'
    obtain ⟨hmodP, -⟩ := hvN'
    -- (j·b^s+u)%k = r 需要 j 侧: ((N%k)%K0)·b^s+u ≡ (N%k)·b^s+u [MOD k]:
    -- 差 = ((N%k)-(N%k)%K0)·b^s = α·K0·b^s, 而 K0·b^s ≡0 [MOD k] 当 s≥1
    -- (k=B·K0, b^s=B·(b^(s-1)·Q1) 于 s≥1 由 B∣b). Lean:
    have hK0bs : ∀ (β : ℕ) (s : ℕ) (hs : 0 < s) (u : ℕ),
        ((β % (k / Bpart b k)) * b ^ s + u) % k = (β * b ^ s + u) % k := by
      intro β s hs u
      have hBpos2 : 0 < Bpart b k := hBpos
      have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
      have hdecomp : β = (β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k) := by
        have hdm := Nat.div_add_mod β (k / Bpart b k)
        have hcomm : (β / (k / Bpart b k)) * (k / Bpart b k) =
            (k / Bpart b k) * (β / (k / Bpart b k)) := Nat.mul_comm _ _
        omega
      have hdvd2 : Bpart b k ∣ b ^ s := by
        have e1 : b ^ s = b * b ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 from by omega]
          rw [pow_succ, Nat.mul_comm]
        rw [e1]
        exact Dvd.dvd.mul_right hk3 _
      obtain ⟨w, hw⟩ := hdvd2
      have hdiff : (β * b ^ s + u) = ((β % (k / Bpart b k)) * b ^ s + u) +
          k * ((β / (k / Bpart b k)) * w) := by
        have h2 : β * b ^ s = (β % (k / Bpart b k)) * b ^ s +
            k * ((β / (k / Bpart b k)) * w) := by
          have e1 : β * b ^ s = ((β / (k / Bpart b k)) * (k / Bpart b k) +
              β % (k / Bpart b k)) * b ^ s := by rw [← hdecomp]
          rw [e1]
          have e2 : ((β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k)) * b ^ s =
              (β % (k / Bpart b k)) * b ^ s + ((β / (k / Bpart b k)) * (k / Bpart b k)) * b ^ s := by ring
          rw [e2]
          have e3 : ((β / (k / Bpart b k)) * (k / Bpart b k)) * b ^ s =
              k * ((β / (k / Bpart b k)) * w) := by
            have e4 : ((β / (k / Bpart b k)) * (k / Bpart b k)) * b ^ s =
                (β / (k / Bpart b k)) * ((k / Bpart b k) * b ^ s) := by ring
            rw [e4]
            have e5 : (k / Bpart b k) * b ^ s = k * w := by
              calc (k / Bpart b k) * b ^ s = (k / Bpart b k) * (Bpart b k * w) := by rw [hw]
                _ = (Bpart b k * (k / Bpart b k)) * w := by ring
                _ = k * w := by rw [hk_eq]
            rw [e5]; ring
          rw [e3]
        omega
      have e6 : ((β % (k / Bpart b k)) * b ^ s + u) % k = (β * b ^ s + u) % k := by
        rw [hdiff]
        have e7 : ((β % (k / Bpart b k)) * b ^ s + u + k * ((β / (k / Bpart b k)) * w)) % k =
            ((β % (k / Bpart b k)) * b ^ s + u) % k := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        exact e7.symm
      exact e6
    have hmodj : (((N % k) % (k / Bpart b k)) * b ^ s + u) % k = r := by
      rw [hK0bs (N % k) s hspos u]; exact hmod
    have hmodj' : (((N' % k) % (k / Bpart b k)) * b ^ s + u) % k = r := by
      rw [hK0bs (N' % k) s hspos u]; exact hmodP
    have heq := eq_of_mod_eq_K0 b k u ((N % k) % (k / Bpart b k)) ((N' % k) % (k / Bpart b k)) r
      hb hk1 hk2 hk3 hkpos hK0pos (Nat.mod_lt _ hK0pos) (Nat.mod_lt _ hK0pos) s hmodj hmodj'
    simpa [Nat.mod_mod] using heq
  · exact absurd hne hβh

lemma necc_s_eq (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    (N % k) % (k / Bpart b k) = (N' % k) % (k / Bpart b k) := by
  by_cases hβh : N % k = TD.thresh b k
  · by_cases hβh' : N' % k = TD.thresh b k
    · rw [hβh, hβh']
    · exact (necc_s_eq_ne b M R k r hb hM hR hk1 hk2 hk3 hr N' N hβh' h.symm).symm
  · exact necc_s_eq_ne b M R k r hb hM hR hk1 hk2 hk3 hr N N' hβh h

/-- t 层低位命中（`u < b^(s−1)`）时商首位不是 c（用 `δ ≥ 1`）。 -/
lemma t_top_lo (b k s u : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hs : 0 < s) (hu : u < b ^ (s - 1)) :
    ((TD.thresh b k * b ^ s + u) / k / b ^ (s - 1)) % b ≠ b - 1 := by
  have hkpos := kpos_nc b k hk1
  obtain ⟨h1, -⟩ := thresh_bounds_nc b k hb hkpos
  obtain ⟨hδ1, -⟩ := delta_pos_nc b k hb hk1 hk2 hk3
  have hP : b ^ s = b ^ (s - 1) * b := by
    rw [← pow_succ]; congr 1; omega
  apply top_digit_ne_c b s _ (by omega) hs
  rw [Nat.div_lt_iff_lt_mul hkpos]
  have e1 : TD.thresh b k * b ^ s = (b * TD.thresh b k) * b ^ (s - 1) := by rw [hP]; ring
  have e2 : (b * TD.thresh b k + 1) * b ^ (s - 1) =
      (b * TD.thresh b k) * b ^ (s - 1) + b ^ (s - 1) := by ring
  have e3 : (b * TD.thresh b k + 1) * b ^ (s - 1) ≤ (k * (b - 1)) * b ^ (s - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have e4 : (k * (b - 1)) * b ^ (s - 1) = (b - 1) * b ^ (s - 1) * k := by ring
  omega

/-- t 层高位命中（`u ≥ (b−1)·b^(s−1)`）时商首位是 c（用 `δ < b`）。 -/
lemma t_top_hi (b k s u : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hs : 0 < s) (hu : u < b ^ s) (hlo : (b - 1) * b ^ (s - 1) ≤ u) :
    ((TD.thresh b k * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 := by
  have hkpos := kpos_nc b k hk1
  obtain ⟨h1, -⟩ := thresh_bounds_nc b k hb hkpos
  obtain ⟨-, hδ2⟩ := delta_pos_nc b k hb hk1 hk2 hk3
  have htk := thresh_lt_k_nc b k hb hk1 hk2 hk3
  have hP : b ^ s = b ^ (s - 1) * b := by
    rw [← pow_succ]; congr 1; omega
  have hPpos : 0 < b ^ (s - 1) := by positivity
  have hge : (b - 1) * b ^ (s - 1) ≤ (TD.thresh b k * b ^ s + u) / k := by
    rw [Nat.le_div_iff_mul_le hkpos]
    have e1 : TD.thresh b k * b ^ s = (b * TD.thresh b k) * b ^ (s - 1) := by rw [hP]; ring
    have e2 : (b * TD.thresh b k + (b - 1)) * b ^ (s - 1) =
        (b * TD.thresh b k) * b ^ (s - 1) + (b - 1) * b ^ (s - 1) := by ring
    have e3 : (k * (b - 1)) * b ^ (s - 1) ≤ (b * TD.thresh b k + (b - 1)) * b ^ (s - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : (k * (b - 1)) * b ^ (s - 1) = (b - 1) * b ^ (s - 1) * k := by ring
    omega
  have hlt : (TD.thresh b k * b ^ s + u) / k < b ^ (s - 1) * b := by
    rw [Nat.div_lt_iff_lt_mul hkpos]
    have e1 : (TD.thresh b k + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ htk
    have e2 : (TD.thresh b k + 1) * b ^ s = TD.thresh b k * b ^ s + b ^ s := by ring
    have e3 : b ^ (s - 1) * b * k = k * b ^ s := by rw [hP]; ring
    omega
  have hd1 : b - 1 ≤ (TD.thresh b k * b ^ s + u) / k / b ^ (s - 1) := by
    rw [Nat.le_div_iff_mul_le hPpos]; exact hge
  have hd2 : (TD.thresh b k * b ^ s + u) / k / b ^ (s - 1) < b := by
    rw [Nat.div_lt_iff_lt_mul hPpos]
    have e : b * b ^ (s - 1) = b ^ (s - 1) * b := Nat.mul_comm _ _
    omega
  rw [Nat.mod_eq_of_lt hd2]
  omega

/-- t 层分离：两侧都在 t 时 `(cnt, kmp)` 相等。cnt 用 `hit_upper`（首位非 c），
kmp 用 `hit_lower`（首位为 c）。 -/
lemma necc_t_eq (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (hβ : N % k = TD.thresh b k) (hβ' : N' % k = TD.thresh b k)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    (TD.xsOf b M (N / k)).2.2 = (TD.xsOf b M (N' / k)).2.2 ∧
      (TD.xsOf b M (N / k)).2.1 = (TD.xsOf b M (N' / k)).2.1 := by
  have hkpos := kpos_nc b k hk1
  have hM0 : 0 < M := by omega
  have hb2 : 2 ≤ b := by omega
  have htk := thresh_lt_k_nc b k hb hk1 hk2 hk3
  have hμlt : (TD.xsOf b M (N / k)).2.2 < M := TD.xsOf_cnt_lt b M _ hM0
  have hμlt' : (TD.xsOf b M (N' / k)).2.2 < M := TD.xsOf_cnt_lt b M _ hM0
  have hℓlt : (TD.xsOf b M (N / k)).2.1 < 2 := TD.xsOf_kmp_lt b M _
  have hℓlt' : (TD.xsOf b M (N' / k)).2.1 < 2 := TD.xsOf_kmp_lt b M _
  have hacc : ∀ (Nx : ℕ), Nx % k = TD.thresh b k → ∀ (v : List (Fin b)),
      v ∈ TD.qTD b M R k r Nx ↔
        (TD.thresh b k * b ^ v.length + val b v) % k = r ∧
        ((TD.xsOf b M (Nx / k)).2.2 +
          TD.occTD b ((TD.thresh b k * b ^ v.length + val b v) / k) +
          (if ((TD.thresh b k * b ^ v.length + val b v) / k / b ^ (v.length - 1)) % b = b - 1 ∧
            (TD.xsOf b M (Nx / k)).2.1 = 1 then 1 else 0)) % M = R := by
    intro Nx hNx v
    rw [TD.accept_of_coord b M R k r Nx hb2 hkpos v, hNx]
  have hcnt : (TD.xsOf b M (N / k)).2.2 = (TD.xsOf b M (N' / k)).2.2 := by
    obtain ⟨s, u, hu, hmod, hocc, hsge, hulo⟩ :=
      hit_upper b k r (TD.thresh b k) ((R + M - (TD.xsOf b M (N / k)).2.2) % M) M
        hb hkpos htk hr hM (Nat.mod_lt _ hM0)
    have hspos : 0 < s := by omega
    obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen hb2 s u := ⟨_, rfl⟩
    have hvval : val b v = u := by rw [hv]; exact val_wordOfLen hb2 s u
    have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length hb2 hu
    have hdig := t_top_lo b k s u hb hk1 hk2 hk3 hspos hulo
    have hNacc := mod_target M R _ _ hμlt hR hocc
    have hN : v ∈ TD.qTD b M R k r N := by
      rw [hacc N hβ v, hvlen, hvval]
      refine ⟨hmod, ?_⟩
      rw [if_neg (fun hc => hdig hc.1), Nat.add_zero]
      exact hNacc
    have hN' : v ∈ TD.qTD b M R k r N' := by rw [← h]; exact hN
    rw [hacc N' hβ' v, hvlen, hvval] at hN'
    obtain ⟨-, hN'2⟩ := hN'
    rw [if_neg (fun hc => hdig hc.1), Nat.add_zero] at hN'2
    have hc := mod_cancel M R _ _ _ hNacc hN'2
    rwa [Nat.mod_eq_of_lt hμlt, Nat.mod_eq_of_lt hμlt'] at hc
  refine ⟨hcnt, ?_⟩
  obtain ⟨s, u, hu, hmod, hocc, hsge, huhi⟩ :=
    hit_lower b k r (TD.thresh b k)
      ((R + M - ((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1) % M) % M) M
      hb hkpos htk hr hM (Nat.mod_lt _ hM0)
  have hspos : 0 < s := by omega
  obtain ⟨v, hv⟩ : ∃ v : List (Fin b), v = wordOfLen hb2 s u := ⟨_, rfl⟩
  have hvval : val b v = u := by rw [hv]; exact val_wordOfLen hb2 s u
  have hvlen : v.length = s := by rw [hv]; exact wordOfLen_length hb2 hu
  have hdig := t_top_hi b k s u hb hk1 hk2 hk3 hspos hu huhi
  have hbr : ∀ ℓx : ℕ, ℓx < 2 →
      (if ((TD.thresh b k * b ^ s + u) / k / b ^ (s - 1)) % b = b - 1 ∧ ℓx = 1
        then 1 else 0) = ℓx := by
    intro ℓx hx
    by_cases h1 : ℓx = 1
    · rw [if_pos ⟨hdig, h1⟩, h1]
    · rw [if_neg (fun hc => h1 hc.2)]; omega
  have hform : ∀ (μx o ℓx : ℕ), μx + o + ℓx = (μx + ℓx) + o := by intros; ring
  have hNacc : (((TD.xsOf b M (N / k)).2.2 + (TD.xsOf b M (N / k)).2.1) +
      TD.occTD b ((TD.thresh b k * b ^ s + u) / k)) % M = R := by
    rw [← Nat.mod_add_mod]
    exact mod_target M R _ _ (Nat.mod_lt _ hM0) hR hocc
  have hN : v ∈ TD.qTD b M R k r N := by
    rw [hacc N hβ v, hvlen, hvval]
    refine ⟨hmod, ?_⟩
    rw [hbr _ hℓlt, hform]
    exact hNacc
  have hN' : v ∈ TD.qTD b M R k r N' := by rw [← h]; exact hN
  rw [hacc N' hβ' v, hvlen, hvval] at hN'
  obtain ⟨-, hN'2⟩ := hN'
  rw [hbr _ hℓlt', hform, ← hcnt] at hN'2
  have hc := mod_cancel M R _ _ _ hNacc hN'2
  have hc2 : (TD.xsOf b M (N / k)).2.1 % M = (TD.xsOf b M (N' / k)).2.1 % M :=
    Nat.ModEq.add_left_cancel' _ hc
  rwa [Nat.mod_eq_of_lt (show (TD.xsOf b M (N / k)).2.1 < M by omega),
    Nat.mod_eq_of_lt (show (TD.xsOf b M (N' / k)).2.1 < M by omega)] at hc2

/-- 同层两态的记录值分离（`necc_val_eq` 与 `necc_t_eq` 的语义形）。 -/
lemma necc_sem (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ) (hlay : N % k = N' % k)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    (N % k ≤ TD.thresh b k → TD.occTD b (N / k) % M = TD.occTD b (N' / k) % M) ∧
    (N % k = TD.thresh b k → ((N / k) % b = b - 1 ↔ (N' / k) % b = b - 1)) ∧
    (TD.thresh b k < N % k →
      (TD.occTD b (N / k) % M + (if (N / k) % b = b - 1 then 1 else 0)) % M =
      (TD.occTD b (N' / k) % M + (if (N' / k) % b = b - 1 then 1 else 0)) % M) := by
  have hb2 : 2 ≤ b := by omega
  refine ⟨fun hle => ?_, fun heq => ?_, fun hgt => ?_⟩
  · rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have he := necc_val_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' (by omega) hlay h
      have hn : ¬ TD.thresh b k < N % k := by omega
      have hn' : ¬ TD.thresh b k < N' % k := by omega
      rw [effNC_xsOf, effNC_xsOf, if_neg hn, if_neg hn', Nat.mul_zero, Nat.mul_zero,
        Nat.add_zero, Nat.add_zero, xsOf_cnt, xsOf_cnt, Nat.mod_mod, Nat.mod_mod] at he
      exact he
    · have heq' : N' % k = TD.thresh b k := by rw [← hlay]; exact heq
      have h1 := (necc_t_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' heq heq' h).1
      rwa [xsOf_cnt, xsOf_cnt] at h1
  · have heq' : N' % k = TD.thresh b k := by rw [← hlay]; exact heq
    have h1 := (necc_t_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' heq heq' h).2
    rw [xsOf_kmp b M _ hb2, xsOf_kmp b M _ hb2] at h1
    constructor
    · intro hc
      by_contra hc2
      rw [if_pos hc, if_neg hc2] at h1
      exact absurd h1 one_ne_zero
    · intro hc
      by_contra hc2
      rw [if_neg hc2, if_pos hc] at h1
      exact absurd h1 zero_ne_one
  · have he := necc_val_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' (by omega) hlay h
    have hp' : TD.thresh b k < N' % k := by omega
    rw [effNC_xsOf, effNC_xsOf, if_pos hgt, if_pos hp', Nat.mul_one, Nat.mul_one,
      xsOf_cnt, xsOf_cnt, xsOf_kmp b M _ hb2, xsOf_kmp b M _ hb2] at he
    exact he

/-- 读同一位数后，两侧后继同层，记录值按后继所在层分离。 -/
lemma necc_step (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' d : ℕ) (hd : d < b)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N')
    (hs : (N % k) % (k / Bpart b k) = (N' % k) % (k / Bpart b k)) :
    ((b * (N % k) + d) % k ≤ TD.thresh b k → muStep b M k N d = muStep b M k N' d) ∧
    ((b * (N % k) + d) % k = TD.thresh b k →
      ((b * (N % k) + d) / k = b - 1 ↔ (b * (N' % k) + d) / k = b - 1)) ∧
    (TD.thresh b k < (b * (N % k) + d) % k →
      (muStep b M k N d + (if (b * (N % k) + d) / k = b - 1 then 1 else 0)) % M =
      (muStep b M k N' d + (if (b * (N' % k) + d) / k = b - 1 then 1 else 0)) % M) := by
  have hkpos := kpos_nc b k hk1
  have hq : TD.qTD b M R k r (N * b + d) = TD.qTD b M R k r (N' * b + d) := by
    ext w
    rw [← mem_cons_qTD b M R k r N d hd w, ← mem_cons_qTD b M R k r N' d hd w, h]
  obtain ⟨hm, -⟩ := succ_split b k N d hkpos
  obtain ⟨hm', -⟩ := succ_split b k N' d hkpos
  have hsame : (b * (N % k) + d) % k = (b * (N' % k) + d) % k :=
    succ_same b k (N % k) (N' % k) d hk3 hkpos hs
  have hlay : (N * b + d) % k = (N' * b + d) % k := by rw [hm, hm', hsame]
  obtain ⟨o1, m1⟩ := succ_sem b M k N d hb hkpos hd
  obtain ⟨o2, m2⟩ := succ_sem b M k N' d hb hkpos hd
  obtain ⟨c1, c2, c3⟩ := necc_sem b M R k r hb hM hR hk1 hk2 hk3 hr _ _ hlay hq
  rw [hm, o1, o2] at c1
  rw [hm, m1, m2] at c2
  rw [hm, o1, o2, m1, m2] at c3
  exact ⟨c1, c2, c3⟩

/-- 读 d 时两侧进位都不是 c：`μ` 相等。 -/
lemma necc_nonc (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' d : ℕ) (hd : d < b)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N')
    (hs : (N % k) % (k / Bpart b k) = (N' % k) % (k / Bpart b k))
    (hn : ¬ (b * (N % k) + d) / k = b - 1) (hn' : ¬ (b * (N' % k) + d) / k = b - 1) :
    TD.occTD b (N / k) % M = TD.occTD b (N' / k) % M := by
  obtain ⟨c1, -, c3⟩ := necc_step b M R k r hb hM hR hk1 hk2 hk3 hr N N' d hd h hs
  rw [muStep_nonc b M k N d hn, muStep_nonc b M k N' d hn'] at c1 c3
  rw [if_neg hn, if_neg hn', Nat.add_zero, Nat.add_zero, Nat.mod_mod, Nat.mod_mod] at c3
  by_cases hle : (b * (N % k) + d) % k ≤ TD.thresh b k
  · exact c1 hle
  · exact c3 (by omega)

lemma necc_acc (b M R k r N N' : ℕ) (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    (N % k = r ∧ TD.occTD b (N / k) % M = R) ↔
      (N' % k = r ∧ TD.occTD b (N' / k) % M = R) := by
  rw [← TD.qTD_nil_mem, ← TD.qTD_nil_mem, h]

/-- nxt 分离（同 s、`s > s*` 且 `s` 能一步命中 r）：一位数后缀读出 `μnext = R` 与否。 -/
lemma necc_nxt_s (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N')
    (hs : (N % k) % (k / Bpart b k) = (N' % k) % (k / Bpart b k))
    (hstar : sStar b k < (N % k) % (k / Bpart b k))
    (hhit : succHits b k r ((N % k) % (k / Bpart b k)) = true) :
    ((TD.occTD b (N / k) % M +
        (if TD.thresh b k < N % k ∧ (N / k) % b = b - 1 then 1 else 0)) % M = R ↔
      (TD.occTD b (N' / k) % M +
        (if TD.thresh b k < N' % k ∧ (N' / k) % b = b - 1 then 1 else 0)) % M = R) := by
  have hkpos := kpos_nc b k hk1
  unfold succHits at hhit
  rw [List.any_eq_true] at hhit
  obtain ⟨d, hdmem, hdr⟩ := hhit
  rw [List.mem_range] at hdmem
  have hdr' : (b * ((N % k) % (k / Bpart b k)) + d) % k = r := of_decide_eq_true hdr
  have hnt : ∀ Nx : ℕ, (Nx % k) % (k / Bpart b k) = (N % k) % (k / Bpart b k) →
      Nx % k ≠ TD.thresh b k := by
    intro Nx hx heq
    have h1 := (t_div_mod b k hb hk1 hk2 hk3).2
    rw [heq] at hx
    have hle := sT_le_sStar b k hb
    omega
  have key : ∀ Nx : ℕ, (Nx % k) % (k / Bpart b k) = (N % k) % (k / Bpart b k) →
      (((⟨d, hdmem⟩ : Fin b) :: []) ∈ TD.qTD b M R k r Nx ↔
        (TD.occTD b (Nx / k) % M +
          (if TD.thresh b k < Nx % k ∧ (Nx / k) % b = b - 1 then 1 else 0)) % M = R) := by
    intro Nx hx
    rw [mem_cons_qTD b M R k r Nx d hdmem [], TD.qTD_nil_mem]
    obtain ⟨hm, -⟩ := succ_split b k Nx d hkpos
    obtain ⟨hocc, -⟩ := succ_sem b M k Nx d hb hkpos hdmem
    have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
    have hmr : (Nx * b + d) % k = r := by
      rw [hm, succ_mod_k_of_s b k (Nx % k) d hk3 (Nat.div_mul_cancel hBdk), hx]
      exact hdr'
    have hβk : Nx % k < k := Nat.mod_lt _ hkpos
    have hcar : ((b * (Nx % k) + d) / k = b - 1) ↔ TD.thresh b k < Nx % k := by
      rw [carry_c_iff b k (Nx % k) d hb hkpos hβk hdmem]
      have hne := hnt Nx hx
      constructor
      · rintro (h1 | ⟨h1, -⟩)
        · exact h1
        · exact absurd h1 hne
      · intro h1; exact Or.inl h1
    rw [hocc]
    unfold muStep
    have hif : (if (b * (Nx % k) + d) / k = b - 1 ∧ (Nx / k) % b = b - 1 then 1 else 0) =
        (if TD.thresh b k < Nx % k ∧ (Nx / k) % b = b - 1 then 1 else 0) := by
      by_cases hc : TD.thresh b k < Nx % k ∧ (Nx / k) % b = b - 1
      · rw [if_pos hc, if_pos ⟨hcar.2 hc.1, hc.2⟩]
      · rw [if_neg hc, if_neg (fun hc2 => hc ⟨hcar.1 hc2.1, hc2.2⟩)]
    rw [hif]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨hmr, h1⟩⟩
  rw [← key N rfl, ← key N' hs.symm, h]

/-- 跨层（`β < t`，`β' = t`）：`L1 ≠ 1`、`ℓ' = 0`、`μ = μ'`。 -/
lemma necc_lt_t (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N')
    (hlt : N % k < TD.thresh b k) (ht : N' % k = TD.thresh b k) :
    L1nc b k ≠ 1 ∧ (N' / k) % b ≠ b - 1 ∧
      TD.occTD b (N / k) % M = TD.occTD b (N' / k) % M := by
  have hkpos := kpos_nc b k hk1
  have hM0 : 0 < M := by omega
  have hs := necc_s_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' h
  have hβk : N % k < k := Nat.mod_lt _ hkpos
  have htk := thresh_lt_k_nc b k hb hk1 hk2 hk3
  obtain ⟨hδ1, hδ2⟩ := delta_pos_nc b k hb hk1 hk2 hk3
  have hnc : ∀ d, d < b → ¬ (b * (N % k) + d) / k = b - 1 :=
    fun d hd => carry_nonc_lt b k (N % k) d hb hkpos hβk hd hlt
  have hct : ∀ d, d < b → ((b * (N' % k) + d) / k = b - 1 ↔
      k * (b - 1) - b * TD.thresh b k ≤ d) := by
    intro d hd
    rw [ht]
    exact carry_t b k d hb hkpos htk hd
  have hμ : TD.occTD b (N / k) % M = TD.occTD b (N' / k) % M := by
    have hn' : ¬ (b * (N' % k) + 0) / k = b - 1 := by
      rw [hct 0 (by omega)]; omega
    exact necc_nonc b M R k r hb hM hR hk1 hk2 hk3 hr N N' 0 (by omega) h hs
      (hnc 0 (by omega)) hn'
  have hℓ : (N' / k) % b ≠ b - 1 := by
    intro hq
    obtain ⟨c1, -, -⟩ := necc_step b M R k r hb hM hR hk1 hk2 hk3 hr N N'
      (k * (b - 1) - b * TD.thresh b k) hδ2 h hs
    have hsucc : (b * (N % k) + (k * (b - 1) - b * TD.thresh b k)) % k = 0 := by
      rw [succ_same b k (N % k) (N' % k) _ hk3 hkpos hs, ht]
      exact t_succ_delta b k hb hk1 hk2 hk3
    have h1 := c1 (by rw [hsucc]; exact Nat.zero_le _)
    rw [muStep_nonc b M k N _ (hnc _ hδ2), muStep_c b M k N' _ ((hct _ hδ2).2 le_rfl),
      if_pos hq, hμ] at h1
    have hx : TD.occTD b (N' / k) % M < M := Nat.mod_lt _ hM0
    rcases Nat.lt_or_ge (TD.occTD b (N' / k) % M + 1) M with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1; omega
    · have h3 : TD.occTD b (N' / k) % M + 1 = M := by omega
      rw [h3, Nat.mod_self] at h1; omega
  refine ⟨?_, hℓ, hμ⟩
  intro hL
  obtain ⟨htop, hδle⟩ := t_succ_top b k hb hk1 hk2 hk3 hL
  obtain ⟨-, c2, -⟩ := necc_step b M R k r hb hM hR hk1 hk2 hk3 hr N N' (b - 1) (by omega) h hs
  have hsucc : (b * (N % k) + (b - 1)) % k = TD.thresh b k := by
    rw [succ_same b k (N % k) (N' % k) (b - 1) hk3 hkpos hs, ht]
    exact htop
  have h1 := (c2 hsucc).2 ((hct (b - 1) (by omega)).2 hδle)
  exact hnc (b - 1) (by omega) h1

/-- 跨层（`β < t < β'`）：`s ≠ s*`；`s < s*` 时 `μ = eff'`；`s > s*` 时 `μ = eff'+1`。 -/
lemma necc_lt_gt (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N')
    (hlt : N % k < TD.thresh b k) (hgt : TD.thresh b k < N' % k) :
    (N' % k) % (k / Bpart b k) ≠ sStar b k ∧
    (¬ sStar b k < (N' % k) % (k / Bpart b k) →
      TD.occTD b (N / k) % M =
        (TD.occTD b (N' / k) % M + (if (N' / k) % b = b - 1 then 1 else 0)) % M) ∧
    (sStar b k < (N' % k) % (k / Bpart b k) →
      TD.occTD b (N / k) % M =
        ((TD.occTD b (N' / k) % M + (if (N' / k) % b = b - 1 then 1 else 0)) % M + 1) % M) := by
  have hkpos := kpos_nc b k hk1
  have hs := necc_s_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' h
  have hβk : N % k < k := Nat.mod_lt _ hkpos
  have hβk' : N' % k < k := Nat.mod_lt _ hkpos
  have hst := (gt_div b k (N' % k) hb hk1 hk2 hk3 hβk' hgt).2
  have hnc : ∀ d, d < b → ¬ (b * (N % k) + d) / k = b - 1 :=
    fun d hd => carry_nonc_lt b k (N % k) d hb hkpos hβk hd hlt
  have hc : ∀ d, d < b → (b * (N' % k) + d) / k = b - 1 :=
    fun d hd => carry_c_gt b k (N' % k) d hb hkpos hβk' hd hgt
  have hsucc : ∀ d, (b * (N % k) + d) % k = (b * (N' % k) + d) % k :=
    fun d => succ_same b k (N % k) (N' % k) d hk3 hkpos hs
  have hiso : (N' % k) % (k / Bpart b k) ≠ sStar b k := by
    intro hss
    have hd := dstar_lt b k hb
    have ht := ((top_succ b k (N' % k) (b * L2nc b k - L1nc b k) hb hk1 hk2 hk3 hβk' hd hgt
      hst).2.1 hss).1.2 rfl
    obtain ⟨-, c2, -⟩ := necc_step b M R k r hb hM hR hk1 hk2 hk3 hr N N' _ hd h hs
    have h1 := (c2 (by rw [hsucc]; exact ht)).2 (hc _ hd)
    exact hnc _ hd h1
  refine ⟨hiso, fun hns => ?_, fun hcr => ?_⟩
  · have hlt' : (N' % k) % (k / Bpart b k) < sStar b k := by
      rcases lt_trichotomy ((N' % k) % (k / Bpart b k)) (sStar b k) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hiso
      · exact absurd h1 hns
    have hlow := (top_succ b k (N' % k) 0 hb hk1 hk2 hk3 hβk' (by omega) hgt hst).1 hlt'
    obtain ⟨c1, -, -⟩ := necc_step b M R k r hb hM hR hk1 hk2 hk3 hr N N' 0 (by omega) h hs
    have h1 := c1 (by rw [hsucc]; omega)
    rw [muStep_nonc b M k N 0 (hnc 0 (by omega)), muStep_c b M k N' 0 (hc 0 (by omega))] at h1
    exact h1
  · have hhigh := (top_succ b k (N' % k) 0 hb hk1 hk2 hk3 hβk' (by omega) hgt hst).2.2 hcr
    obtain ⟨-, -, c3⟩ := necc_step b M R k r hb hM hR hk1 hk2 hk3 hr N N' 0 (by omega) h hs
    have h1 := c3 (by rw [hsucc]; exact hhigh)
    rw [muStep_nonc b M k N 0 (hnc 0 (by omega)), muStep_c b M k N' 0 (hc 0 (by omega)),
      if_neg (hnc 0 (by omega)), if_pos (hc 0 (by omega)), Nat.add_zero, Nat.mod_mod] at h1
    exact h1

/-- 总必要性（层序受限版）：排除 `(gt, ≤t)` 与 `(t, lt)` 两种次序，由对称性补齐。 -/
theorem ncKey_necc_aux (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N')
    (hord : ¬ (TD.thresh b k < N % k ∧ N' % k ≤ TD.thresh b k) ∧
      ¬ (N % k = TD.thresh b k ∧ N' % k < TD.thresh b k)) :
    ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
      ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k)) := by
  have hkpos := kpos_nc b k hk1
  have hM0 : 0 < M := by omega
  have hb2 : 2 ≤ b := by omega
  have hβk : N % k < k := Nat.mod_lt _ hkpos
  have hβk' : N' % k < k := Nat.mod_lt _ hkpos
  rw [ncKey_xsOf b M R k r _ _ hb2, ncKey_xsOf b M R k r _ _ hb2]
  have hμ : TD.occTD b (N / k) % M < M := Nat.mod_lt _ hM0
  have hμ' : TD.occTD b (N' / k) % M < M := Nat.mod_lt _ hM0
  have hs := necc_s_eq b M R k r hb hM hR hk1 hk2 hk3 hr N N' h
  have hacc := necc_acc b M R k r N N' h
  have hA : (if N % k = r ∧ TD.occTD b (N / k) % M = R then 1 else 0) =
      (if N' % k = r ∧ TD.occTD b (N' / k) % M = R then 1 else 0) := by
    by_cases hc : N % k = r ∧ TD.occTD b (N / k) % M = R
    · rw [if_pos hc, if_pos (hacc.1 hc)]
    · rw [if_neg hc, if_neg (fun hc2 => hc (hacc.2 hc2))]
  rcases lt_trichotomy (N % k) (TD.thresh b k) with h1 | h1 | h1 <;>
    rcases lt_trichotomy (N' % k) (TD.thresh b k) with h2 | h2 | h2
  · -- lt, lt
    have hμμ := necc_nonc b M R k r hb hM hR hk1 hk2 hk3 hr N N' 0 (by omega) h hs
      (carry_nonc_lt b k _ 0 hb hkpos hβk (by omega) h1)
      (carry_nonc_lt b k _ 0 hb hkpos hβk' (by omega) h2)
    rw [ncKey_lt b M R k r _ _ _ hμ h1, ncKey_lt b M R k r _ _ _ hμ' h2, hA, hs, hμμ]
  · -- lt, t
    obtain ⟨hL, hℓ, hμμ⟩ := necc_lt_t b M R k r hb hM hR hk1 hk2 hk3 hr N N' h h1 h2
    rw [ncKey_lt b M R k r _ _ _ hμ h1, hA, hs, if_neg hℓ, h2,
      ncKey_eq_t b M R k r _ _ hμ' hL, hμμ, if_pos rfl]
  · -- lt, gt
    obtain ⟨hiso, hmer, hcro⟩ := necc_lt_gt b M R k r hb hM hR hk1 hk2 hk3 hr N N' h h1 h2
    have hiso' : ¬ (L1nc b k > 1 ∧ (N' % k) % (k / Bpart b k) = sStar b k) :=
      fun hh => hiso hh.2
    by_cases hcr : sStar b k < (N' % k) % (k / Bpart b k)
    · have hX : (if sStar b k < (N' % k) % (k / Bpart b k) ∧
            succHits b k r ((N' % k) % (k / Bpart b k)) = true
            then (if TD.occTD b (N / k) % M = R then 1 else 0) else 0) =
          (if succHits b k r ((N' % k) % (k / Bpart b k)) = true then
            (if (TD.occTD b (N' / k) % M + (if (N' / k) % b = b - 1 then 1 else 0)) % M = R
              then 1 else 0) else 0) := by
        by_cases hh : succHits b k r ((N' % k) % (k / Bpart b k)) = true
        · rw [if_pos ⟨hcr, hh⟩, if_pos hh]
          have hn := necc_nxt_s b M R k r hb hM hR hk1 hk2 hk3 hr N N' h hs (hs ▸ hcr) (hs ▸ hh)
          rw [if_neg (fun hc => absurd hc.1 (by omega)), Nat.add_zero, Nat.mod_mod] at hn
          have hif : (if (N' / k) % b = b - 1 then 1 else 0) =
              (if TD.thresh b k < N' % k ∧ (N' / k) % b = b - 1 then 1 else 0) := by
            by_cases hq : (N' / k) % b = b - 1
            · rw [if_pos hq, if_pos ⟨h2, hq⟩]
            · rw [if_neg hq, if_neg (fun hc => hq hc.2)]
          rw [hif]
          by_cases hc : TD.occTD b (N / k) % M = R
          · rw [if_pos hc, if_pos (hn.1 hc)]
          · rw [if_neg hc, if_neg (fun hc2 => hc (hn.2 hc2))]
        · rw [if_neg (fun hc => hh hc.2), if_neg hh]
      rw [ncKey_lt b M R k r _ _ _ hμ h1,
        ncKey_top_cross b M R k r _ _ _ hμ' h2 hiso' hcr, hA, hs, hX, hcro hcr]
    · rw [ncKey_lt b M R k r _ _ _ hμ h1,
        ncKey_top_merged b M R k r _ _ _ hμ' h2 hiso' hcr, hA, hs,
        if_neg (show ¬ (sStar b k < (N' % k) % (k / Bpart b k) ∧
          succHits b k r ((N' % k) % (k / Bpart b k)) = true) from fun hc => hcr hc.1),
        hmer hcr]
  · -- t, lt
    exact absurd ⟨h1, h2⟩ hord.2
  · -- t, t
    have hlay : N % k = N' % k := h1.trans h2.symm
    obtain ⟨c1, c2, -⟩ := necc_sem b M R k r hb hM hR hk1 hk2 hk3 hr N N' hlay h
    have hμμ := c1 (le_of_eq h1)
    have hℓ := c2 h1
    have hℓeq : (if (N / k) % b = b - 1 then 1 else 0) =
        (if (N' / k) % b = b - 1 then 1 else 0) := by
      by_cases hq : (N / k) % b = b - 1
      · rw [if_pos hq, if_pos (hℓ.1 hq)]
      · rw [if_neg hq, if_neg (fun hq2 => hq (hℓ.2 hq2))]
    rw [hℓeq, hμμ, hlay]
  · -- t, gt
    exfalso
    have ht := (t_div_mod b k hb hk1 hk2 hk3).2
    have hst := (gt_div b k (N' % k) hb hk1 hk2 hk3 hβk' h2).2
    rw [h1] at hs
    omega
  · exact absurd ⟨h1, le_of_lt h2⟩ hord.1
  · exact absurd ⟨h1, le_of_eq h2⟩ hord.1
  · -- gt, gt
    have hlay := gt_unique b k _ _ hb hk1 hk2 hk3 hβk hβk' h1 h2 hs
    obtain ⟨-, -, c3⟩ := necc_sem b M R k r hb hM hR hk1 hk2 hk3 hr N N' hlay h
    have he := c3 h1
    rw [hlay]
    refine key_gt_congr b M R k r _ _ _ _ _ hμ hμ' h2 he ?_
    rw [hlay] at hacc
    exact hacc

/-- Lemma B/C 总必要性：同商 ⟹ 同键 `ncKey`。 -/
theorem ncKey_necc (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) (N N' : ℕ)
    (h : TD.qTD b M R k r N = TD.qTD b M R k r N') :
    ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) =
      ncKey b M R k r (N' % k) (TD.xsOf b M (N' / k)) := by
  by_cases hx : (TD.thresh b k < N % k ∧ N' % k ≤ TD.thresh b k) ∨
      (N % k = TD.thresh b k ∧ N' % k < TD.thresh b k)
  · have hord : ¬ (TD.thresh b k < N' % k ∧ N % k ≤ TD.thresh b k) ∧
        ¬ (N' % k = TD.thresh b k ∧ N % k < TD.thresh b k) := by
      constructor <;> (intro hc; rcases hx with hx | hx <;> omega)
    exact (ncKey_necc_aux b M R k r hb hM hR hk1 hk2 hk3 hr N' N h.symm hord).symm
  · exact ncKey_necc_aux b M R k r hb hM hR hk1 hk2 hk3 hr N N' h
      ⟨fun hc => hx (Or.inl hc), fun hc => hx (Or.inr hc)⟩

end NCTD
