import Proofs.RS_Odd
import Proofs.EJC_28_3_P12_Long_M2

/-!
# r36 RS：乘子步（paper Lemma 5 的步进恒等式与 δ 分类）

`qRS` 版的 `eq:pairs`：`Q'_N = {ε if N∈T'} ⊎ {v·d0 : v∈Q_N}`。
`sc_step`：`sc(T(2m,r')) = sc(T(m,r)) + δ`，δ 由 m 的奇偶与 r' 位置分类
（奇 m：r'=h 时 0、r'<m 且 ≠h 时 1、r'≥m 时 2；偶 m：r'<m 时 1、≥m 时 2）。
本模块证明这两条引理。
-/

namespace RS

open EJC28P12

/- `(step)` 的集合层恒等式（纯算术，仿 Long_M2 `mem_qT_snoc`/`inT_shift`，
本模块用 `RS` 的 `occ11` 版 `qRS` 重证或直接调 `shift_mod`/`shift_div`）。 -/
/-- `occ11` 版的 `inT_shift`：末位数字与模数/商同步提升。 -/
lemma inRS_shift (M R m r d0 u : ℕ) (hm : 0 < m) (hr : r < m) (hd0 : d0 < 2) :
    ((2 * u + d0) % (m * 2) = 2 * r + d0 ∧ occ11 ((2 * u + d0) / (m * 2)) % M = R) ↔
      (u % m = r ∧ occ11 (u / m) % M = R) := by
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  constructor
  · rintro ⟨hres, hchi⟩
    have hval : 2 * u + d0 = 2 * (m * (u / m) + u % m) + d0 :=
      congrArg (fun z : ℕ => 2 * z + d0) hu
    rw [hval, shift_mod 2 m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hres
    have hval' : 2 * u + d0 = 2 * (m * (u / m) + u % m) + d0 := hval
    rw [hval', shift_div 2 m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hchi
    have hs : u % m = r := by
      have h2 : (2 : ℕ) * (u % m) = 2 * r := Nat.add_right_cancel hres
      omega
    exact ⟨hs, hchi⟩
  · rintro ⟨hres, hchi⟩
    have hurew : u = m * (u / m) + r := by omega
    have h1 : 2 * u + d0 = 2 * (m * (u / m) + r) + d0 := congrArg (fun z : ℕ => 2 * z + d0) hurew
    constructor
    · rw [h1, shift_mod 2 m (u / m) r d0 hm hr hd0]
    · rw [h1, shift_div 2 m (u / m) r d0 hm hr hd0, hchi]

/-- `occ11` 版的 `mem_qT_snoc`。 -/
lemma mem_qRS_snoc (M R m r d0 N : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < 2) (v : List (Fin 2)) :
    v ++ [⟨d0, hd0⟩] ∈ qRS M R (m * 2) (2 * r + d0) N ↔
      v ∈ qRS M R m r N := by
  rw [mem_qRS_iff, mem_qRS_iff, List.length_append, List.length_singleton,
    val_append_singleton, pow_succ]
  have h1 : N * (2 ^ v.length * 2) + (val 2 v * 2 + (⟨d0, hd0⟩ : Fin 2).val) =
      2 * (N * 2 ^ v.length + val 2 v) + d0 := by simp; ring
  rw [h1]
  exact inRS_shift M R m r d0 (N * 2 ^ v.length + val 2 v) hm hr hd0

lemma qRS_step_mem (M R m r d0 N : ℕ) (hm : 0 < m) (hr : r < m) (hd0 : d0 < 2)
    (w : List (Fin 2)) :
    w ∈ qRS M R (m * 2) (2 * r + d0) N ↔
      (w = [] ∧ (N % (2 * m) = 2 * r + d0 ∧ occ11 (N / (2 * m)) % M = R)) ∨
      (∃ v, w = v ++ [⟨d0, hd0⟩] ∧ v ∈ qRS M R m r N) := by
  have h2m : (2 : ℕ) * m = m * 2 := by ring
  constructor
  · intro hw
    by_cases hnil : w = []
    · subst hnil
      refine Or.inl ⟨rfl, ?_⟩
      have h := (qRS_nil_mem M R (m * 2) (2 * r + d0) N).1 hw
      have h2m' : m * 2 = 2 * m := by ring
      rw [h2m'] at h
      exact h
    · obtain ⟨v, d, rfl⟩ := exists_append_singleton w hnil
      have hmod : (N * 2 ^ (v ++ [d]).length + val 2 (v ++ [d])) % (m * 2) = 2 * r + d0 :=
        hw.1
      have hlast : d.val = d0 := by
        have hdvd : (2 : ℕ) ∣ m * 2 := ⟨m, by ring⟩
        have h := Nat.mod_mod_of_dvd (N * 2 ^ (v ++ [d]).length + val 2 (v ++ [d])) hdvd
        rw [hmod] at h
        have hshape : (N * 2 ^ (v ++ [d]).length + val 2 (v ++ [d])) % 2 = d.val := by
          rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ,
            show N * (2 ^ v.length * 2) + (val 2 v * 2 + d.val) =
              2 * (N * 2 ^ v.length + val 2 v) + d.val by ring]
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
        rw [hshape] at h
        have h2 : (2 * r + d0) % 2 = d0 := by
          rw [Nat.add_comm (2 * r) d0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
        rw [h2] at h
        exact h.symm
      have hdEq : d = ⟨d0, hd0⟩ := Fin.ext hlast
      subst d
      apply Or.inr
      refine ⟨v, rfl, ?_⟩
      exact (mem_qRS_snoc M R m r d0 N hm hr hd0 v).1 hw
  · rintro (⟨rfl, hN⟩ | ⟨v, rfl, hv⟩)
    · apply (qRS_nil_mem M R (m * 2) (2 * r + d0) N).2
      have h2m' : m * 2 = 2 * m := by ring
      rw [h2m']
      exact hN
    · exact (mem_qRS_snoc M R m r d0 N hm hr hd0 v).2 hv

/-- RS 版 `qT_lift_iff`：大模同商 ⟺ 小模同商 ∧ 空词成员（t 位）同。 -/
lemma qRS_lift_iff (M R m r d0 N N' : ℕ) (hm : 0 < m) (hr : r < m) (hd0 : d0 < 2) :
    qRS M R (m * 2) (2 * r + d0) N = qRS M R (m * 2) (2 * r + d0) N' ↔
      qRS M R m r N = qRS M R m r N' ∧
        (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N ↔
          ([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N') := by
  constructor
  · intro h
    have hempty := eq_iff_iff.mp (congrArg (fun S : Set (List (Fin 2)) => [] ∈ S) h)
    have ht : ([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N ↔
        ([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N' := hempty
    refine ⟨?_, ht⟩
    ext v
    have hsnoc := eq_iff_iff.mp (congrArg
      (fun S : Set (List (Fin 2)) => v ++ [⟨d0, hd0⟩] ∈ S) h)
    rw [mem_qRS_snoc M R m r d0 N hm hr hd0,
      mem_qRS_snoc M R m r d0 N' hm hr hd0] at hsnoc
    exact hsnoc
  · rintro ⟨hq, ht⟩
    ext w
    rw [qRS_step_mem M R m r d0 N hm hr hd0,
      qRS_step_mem M R m r d0 N' hm hr hd0]
    have ht' : (N % (2 * m) = 2 * r + d0 ∧ occ11 (N / (2 * m)) % M = R) ↔
        (N' % (2 * m) = 2 * r + d0 ∧ occ11 (N' / (2 * m)) % M = R) := by
      have hnilN := qRS_nil_mem M R (m * 2) (2 * r + d0) N
      have hnilN' := qRS_nil_mem M R (m * 2) (2 * r + d0) N'
      have hswap : m * 2 = 2 * m := by ring
      rw [hswap] at hnilN hnilN' ht
      exact hnilN.symm.trans (ht.trans hnilN')
    have hqv : ∀ v, v ∈ qRS M R m r N ↔ v ∈ qRS M R m r N' :=
      fun v => eq_iff_iff.mp (congrArg (fun S : Set (List (Fin 2)) => v ∈ S) hq)
    constructor
    · rintro (⟨rfl, hcond⟩ | ⟨v, rfl, hv⟩)
      · exact Or.inl ⟨rfl, ht'.1 hcond⟩
      · exact Or.inr ⟨v, rfl, (hqv v).1 hv⟩
    · rintro (⟨rfl, hcond⟩ | ⟨v, rfl, hv⟩)
      · exact Or.inl ⟨rfl, ht'.2 hcond⟩
      · exact Or.inr ⟨v, rfl, (hqv v).2 hv⟩

/-- t(N) 的数值刻画：N = r' + 2m·y 且 occ(y)≡R。 -/
lemma tmem_iff (M R m r d0 N : ℕ) (hm : 0 < m) (hrp : 2 * r + d0 < 2 * m) :
    ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N ↔
      ∃ y, N = (2 * r + d0) + (2 * m) * y ∧ occ11 y % M = R := by
  have h2m : (0:ℕ) < 2 * m := by omega
  rw [qRS_nil_mem]
  constructor
  · rintro ⟨hmod, hocc⟩
    refine ⟨N / (2 * m), ?_, hocc⟩
    have hd := Nat.div_add_mod N (2 * m)
    rw [hmod] at hd
    omega
  · rintro ⟨y, rfl, hocc⟩
    constructor
    · have h1 : ((2 * r + d0) + (2 * m) * y) % (2 * m) = (2 * r + d0) % (2 * m) := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
      rw [h1, Nat.mod_eq_of_lt hrp]
    · have h1 : ((2 * r + d0) + (2 * m) * y) / (2 * m) = y := by
        rw [Nat.add_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hrp, add_zero]
      rw [h1]
      exact hocc

/-- 成员的商分解：q0=0 时 v=2y、q0=1 时 v=2y+1（r'=2r+d0，s0=r'%m，q0=r'/m）。 -/
lemma mem_div {m r d0 y q0 s0 : ℕ} (hm : 0 < m)
    (hs0lt : s0 < m) (hdecomp : 2 * r + d0 = m * q0 + s0) :
    ((2 * r + d0) + (2 * m) * y) / m = 2 * y + q0 ∧
      ((2 * r + d0) + (2 * m) * y) % m = s0 := by
  have hN : (2 * r + d0) + (2 * m) * y = m * (2 * y + q0) + s0 := by
    rw [hdecomp]; ring
  constructor
  · rw [hN, Nat.mul_add_div hm, Nat.div_eq_of_lt hs0lt, add_zero]
  · rw [hN, Nat.add_comm (m * (2 * y + q0)) s0, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs0lt]

/-- accept 公式决商：两商 accept 逐字相等 ⟹ 同 qRS（coord DFA 的数值形）。
partner 同商的后继归纳中，IH 保持 accept 形状：调用方给出
(xsCnt + bitstep) 的逐 ℓ,e 一致性。 -/
lemma qRS_eq_of_accept {M R m r : ℕ} (hm : 0 < m) {N N' : ℕ}
    (hβ : N % m = N' % m)
    (hsum : ∀ (ℓ e : ℕ), e < 2 ^ ℓ →
      ((xsOf M (N / m)).2.2 + occ11 (((N % m) * 2 ^ ℓ + e) / m) +
        (if (xsOf M (N / m)).2.1 = 1 ∧
          Nat.testBit (((N % m) * 2 ^ ℓ + e) / m) (ℓ - 1) = true then 1 else 0)) % M =
      ((xsOf M (N' / m)).2.2 + occ11 (((N % m) * 2 ^ ℓ + e) / m) +
        (if (xsOf M (N' / m)).2.1 = 1 ∧
          Nat.testBit (((N % m) * 2 ^ ℓ + e) / m) (ℓ - 1) = true then 1 else 0)) % M) :
    qRS M R m r N = qRS M R m r N' := by
  ext w
  rw [accept_of_coord M R m r N hm w, accept_of_coord M R m r N' hm w]
  have h := hsum w.length (val 2 w) (val_lt_base_pow_length (by norm_num) w)
  rw [hβ] at h ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h.symm ▸ h2⟩

/-- coord 一步后继的数值形：前置数字 d 后商 = 后继数商。
`d :: w ∈ qRS N ↔ w ∈ qRS (N*2+d)`。 -/
lemma mem_cons_iff (M R m r N d : ℕ) (hm : 0 < m) (hd : d < 2) (w : List (Fin 2)) :
    (⟨d, hd⟩ : Fin 2) :: w ∈ qRS M R m r N ↔ w ∈ qRS M R m r (N * 2 + d) := by
  have hlen : ((⟨d, hd⟩ : Fin 2) :: w).length = w.length + 1 := by simp
  have hval : val 2 ((⟨d, hd⟩ : Fin 2) :: w) = d * 2 ^ w.length + val 2 w := by
    have h := val_append 2 [(⟨d, hd⟩ : Fin 2)] w
    have hval1 : val 2 [(⟨d, hd⟩ : Fin 2)] = d := by simp [val, List.foldl]
    rw [hval1] at h
    simpa [List.cons_append] using h
  rw [mem_qRS_iff, mem_qRS_iff, hlen, hval]
  have heq : N * 2 ^ (w.length + 1) + (d * 2 ^ w.length + val 2 w) =
      (N * 2 + d) * 2 ^ w.length + val 2 w := by
    rw [pow_succ]; ring
  rw [heq]

/-- 成员坐标：y≥1 时 xsOf(2y)=(1,0,cnt)，xsOf(2y+1)=(1,1,cnt+b)（cnt=occ y %M）。 -/
lemma xsOf_mem_coords {M y c : ℕ} (hM : 0 < M) (hy : 0 < y) (hc : occ11 y % M = c) :
    xsOf M (2 * y) = (1, 0, c) ∧
      xsOf M (2 * y + 1) = (1, 1, (c + (if y % 2 = 1 then 1 else 0)) % M) := by
  constructor
  · have hne : 2 * y ≠ 0 := by omega
    simp [xsOf, hne, occ11_two_mul, hc]
  · have hne : 2 * y + 1 ≠ 0 := by omega
    have hmod : (2 * y + 1) % 2 = 1 := by omega
    have hocc : occ11 (2 * y + 1) = occ11 y + (if y % 2 = 1 then 1 else 0) := by
      rw [occ11_two_mul_add y 1 (by norm_num)]
      by_cases hy1 : y % 2 = 1
      · rw [if_pos hy1, if_pos ⟨rfl, hy1⟩]
      · rw [if_neg hy1, if_neg (by simp [hy1])]
    simp [xsOf, hne, hmod, hocc, hc, Nat.add_mod]

/-- 字段决商（数值形）：同层 β、xsOf 字段 (cnt,kmp) 任意、但 accept 总和逐
(ℓ,e) 相等 ⟹ 同 qRS。`qRS_eq_of_accept` 的别名入口，供 partner 归纳的
一步情形（ℓ=0 空词）先行。 -/
lemma q_empty_accept_iff {M R m r N N' : ℕ} (hm : 0 < m) :
    qRS M R m r N = qRS M R m r N' →
    (([] : List (Fin 2)) ∈ qRS M R m r N ↔ ([] : List (Fin 2)) ∈ qRS M R m r N') := by
  intro h
  exact ⟨fun hh => h ▸ hh, fun hh => h.symm ▸ hh⟩

/-- (1,0,0)-商与 U-商：代表 N₁=β（U 层 β，商 v=0）与 N₂=β+m·q（xsOf q=(1,0,0)）
accept 字段逐字同 ⟹ 同商。 -/
lemma qRS_U_eq {M R m r β : ℕ} (hm : 0 < m) (hM : 0 < M) (hβ : β < m)
    (q : ℕ) (hqpos : 0 < q) (hq : xsOf M q = (1, 0, 0)) :
    qRS M R m r β = qRS M R m r (β + m * q) := by
  have hmod2 : (β + m * q) % m = β := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  have hdiv2 : (β + m * q) / m = q := by
    rw [Nat.add_mul_div_left β q hm, Nat.div_eq_of_lt hβ, zero_add]
  apply qRS_eq_of_accept hm
  · rw [Nat.mod_eq_of_lt hβ, hmod2]
  · intro ℓ e he
    have hβ1 : β % m = β := Nat.mod_eq_of_lt hβ
    rw [hβ1]
    have hxs1 : xsOf M (β / m) = (0, 0, 0) := by
      rw [Nat.div_eq_of_lt hβ]; exact xsOf_zero M
    rw [hxs1, hdiv2, hq]

/-- 后继商保持：同 coord 的两数，读同数 d 后商仍同（coord_step + qRS_det 形）。
partner 归纳的一步：N,N' 同 β=s0 且当前 xs 对 feedDigit 后仍同层同 xs。 -/
lemma qRS_step_of_coord_eq {M R m r : ℕ} (hm : 0 < m) (hr : r < m) {N N' : ℕ}
    (h : coord M m N = coord M m N') (d : ℕ) (hd : d < 2) :
    coord M m (N * 2 + d) = coord M m (N' * 2 + d) := by
  rw [coord_step M m N d hm hd, coord_step M m N' d hm hd]
  have hβ : N % m = N' % m := congrArg Prod.fst h
  have hxs : xsOf M (N / m) = xsOf M (N' / m) := congrArg Prod.snd h
  rw [hβ, hxs]

/-- feedDigit 验算（partner 后继）：started 两态喂同 carry 后比较。
member (1,0,R)：carry 0 → (1,0,R)；carry 1 → (1,1,R)。
partner (1,1,c)：carry 0 → (1,0,c)；carry 1 → (1,1,(c+1)%M)。 -/
lemma feedDigit_partner {M R c carry : ℕ} (hM : 0 < M) (hR : R < M) (hc : c < M) :
    feedDigit M (1, 0, R) carry = (1, carry, (R + (if carry = 1 then 0 else 0)) % M) ∧
      feedDigit M (1, 1, c) carry = (1, carry, (c + (if carry = 1 then 1 else 0)) % M) := by
  constructor
  · simp only [feedDigit]
    by_cases h0 : carry = 0
    · simp [h0]
    · have h1 : carry = 1 ∨ 1 < carry := by omega
      rcases h1 with h1 | h1
      · simp [h1, Nat.mod_eq_of_lt hR]
      · simp only [show ¬((1:ℕ) = 0) by norm_num, ↓reduceIte]
  · simp only [feedDigit]
    by_cases h0 : carry = 0
    · simp [h0, Nat.mod_eq_of_lt hc]
    · have h1 : carry = 1 ∨ 1 < carry := by omega
      rcases h1 with h1 | h1
      · simp [h1]
      · simp only [show ¬((1:ℕ) = 0) by norm_num, ↓reduceIte]

/-- 后继归纳决商（数值形）：谓词 P 保持「同商」。
对 w 长度归纳：空词由 hP_nil 给（accbit 一致），cons 步由
mem_cons_iff 化到后继数 (N*2+d)，再由 hP_step（coord 后继满足 P）
与 IH 得一致。 -/
lemma qRS_eq_of_succ_rel {M R m r : ℕ} (hm : 0 < m) (hr : r < m)
    (P : ℕ → ℕ → Prop)
    (hP_nil : ∀ N N', P N N' →
      (([] : List (Fin 2)) ∈ qRS M R m r N ↔ ([] : List (Fin 2)) ∈ qRS M R m r N'))
    (hP_step : ∀ N N' d, d < 2 → P N N' → P (N * 2 + d) (N' * 2 + d))
    {N₀ N₀' : ℕ} (hP0 : P N₀ N₀') :
    qRS M R m r N₀ = qRS M R m r N₀' := by
  ext w
  induction w generalizing N₀ N₀' with
  | nil =>
    exact hP_nil N₀ N₀' hP0
  | cons a w ih =>
    obtain ⟨d, hd⟩ := a
    rw [mem_cons_iff M R m r N₀ d hm hd w, mem_cons_iff M R m r N₀' d hm hd w]
    exact ih (hP_step N₀ N₀' d hd hP0)

/-- 空词 accbit 一致（partner 归纳的 nil 步）：同层 s0，
cnt 两侧同为 R（2s0<m 支 xs_p cnt=R）或 s0≠r（2s0≥m 支由 s0=r' 推出）。
以「(s0=r → cnt₁=R ↔ cnt₂=R)」为假设形态，调用方按支验算。 -/
lemma nil_accept_of_partner {M R m r : ℕ} {N N' : ℕ}
    (hβ : N % m = N' % m)
    (hcnt : (N % m = r → ((xsOf M (N / m)).2.2 = R ↔ (xsOf M (N' / m)).2.2 = R))) :
    (([] : List (Fin 2)) ∈ qRS M R m r N ↔ ([] : List (Fin 2)) ∈ qRS M R m r N') := by
  rw [qRS_nil_mem, qRS_nil_mem]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← hβ]; exact h1, ?_⟩
    have h2' : (xsOf M (N / m)).2.2 = R := by
      by_cases hq : N / m = 0
      · rw [hq, xsOf_zero]
        simp only []
        rw [hq, occ11_zero] at h2
        simp at h2
        exact h2
      · have hx : (xsOf M (N / m)).2.2 = occ11 (N / m) % M := by simp [xsOf, hq]
        rw [hx]; exact h2
    have h3' : (xsOf M (N' / m)).2.2 = R := (hcnt h1).1 h2'
    by_cases hq' : N' / m = 0
    · rw [hq'] at h3'
      rw [hq', occ11_zero]; simp [xsOf_zero] at h3' ⊢; exact h3'
    · have hx' : (xsOf M (N' / m)).2.2 = occ11 (N' / m) % M := by simp [xsOf, hq']
      rw [hx'] at h3'; exact h3'
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hβ]; exact h1, ?_⟩
    have h2' : (xsOf M (N' / m)).2.2 = R := by
      by_cases hq : N' / m = 0
      · rw [hq, xsOf_zero]
        simp only []
        rw [hq, occ11_zero] at h2
        simp at h2
        exact h2
      · have hx : (xsOf M (N' / m)).2.2 = occ11 (N' / m) % M := by simp [xsOf, hq]
        rw [hx]; exact h2
    have h1' : N % m = r := by rw [hβ]; exact h1
    have h3' : (xsOf M (N / m)).2.2 = R := (hcnt h1').2 h2'
    by_cases hq' : N / m = 0
    · rw [hq'] at h3'
      rw [hq', occ11_zero]; simp [xsOf_zero] at h3' ⊢; exact h3'
    · have hx' : (xsOf M (N / m)).2.2 = occ11 (N / m) % M := by simp [xsOf, hq']
      rw [hx'] at h3'; exact h3'

/-- 偶模一步后继 coord 相等：N₁,N₂ 同层 s0、xs 分别 (1,0,R),(1,1,c)，
c 按 2s0 与 m 取（2s0<m 时 c=R；2s0≥m 时 (c+1)%M=R）。
读任意 d<2：carry 同（只依赖 s0,d,m），feedDigit 后两 xs 相等。 -/
lemma coord_step_partner {M R m s0 c : ℕ} (hm : 0 < m) (hM : 0 < M) (hs0 : s0 < m)
    (hm_even : m % 2 = 0)
    (hc_eq : (2 * s0 < m → c = R) ∧ (m ≤ 2 * s0 → (c + 1) % M = R))
    (hR : R < M) (hc : c < M)
    {N₁ N₂ : ℕ} (hβ₁ : N₁ % m = s0) (hβ₂ : N₂ % m = s0)
    (hxs₁ : xsOf M (N₁ / m) = (1, 0, R)) (hxs₂ : xsOf M (N₂ / m) = (1, 1, c))
    (d : ℕ) (hd : d < 2) :
    coord M m (N₁ * 2 + d) = coord M m (N₂ * 2 + d) := by
  have hcarry : (2 * s0 + d) / m = (2 * s0 + d) / m := rfl
  rw [coord_step M m N₁ d hm hd, coord_step M m N₂ d hm hd, hβ₁, hβ₂, hxs₁, hxs₂]
  have hfd : feedDigit M (1, 0, R) ((2 * s0 + d) / m) =
      feedDigit M (1, 1, c) ((2 * s0 + d) / m) := by
    have hlt : (2 * s0 + d) / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have h1 : 2 * s0 + d < 2 * m := by omega
      exact h1
    have hcarry01 : (2 * s0 + d) / m = 0 ∨ (2 * s0 + d) / m = 1 := by
      interval_cases h : (2 * s0 + d) / m
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨hfd1, hfd2⟩ := feedDigit_partner (M := M) (R := R) (c := c)
      (carry := (2 * s0 + d) / m) hM hR hc
    rcases hcarry01 with h0 | h1
    · -- carry=0 ⟹ 2s0<m ⟹ c=R；两侧 (1,0,R)
      have hlt2 : 2 * s0 < m := by
        have h1' : 2 * s0 + d < m := by
          have := (Nat.div_lt_iff_lt_mul hm).1 (by rw [h0]; norm_num : (2 * s0 + d) / m < 1)
          simpa using this
        omega
      rw [h0] at hfd1 hfd2 ⊢
      rw [hfd1, hfd2, hc_eq.1 hlt2]
      simp [Nat.mod_eq_of_lt hR]
    · rw [h1] at hfd1 hfd2 ⊢
      simp only [↓reduceIte] at hfd1 hfd2
      by_cases hlt2 : 2 * s0 < m
      · -- carry=1 且 2s0<m：m even ⟹ 2s0+1<m ⟹ carry=0，矛盾（h1 排除）
        exfalso
        have hge : m ≤ 2 * s0 + d := by
          have h2' : m * 1 ≤ 2 * s0 + d := by
            rw [← h1]
            exact Nat.mul_div_le _ _
          simpa using h2'
        have hm2 : m % 2 = 0 := hm_even
        omega
      · have hge : m ≤ 2 * s0 := by omega
        have hce := hc_eq.2 hge
        rw [hfd1, hfd2]
        have hcm : (c + 1) % M = R := hce
        rw [hcm]
        simp [Nat.mod_eq_of_lt hR]
  rw [hfd]

/-- 偶模 partner 同商：N₁（xs=(1,0,R)）、N₂（xs=(1,1,c)）同层 s0 ⟹ 同 qRS。
w 归纳：nil 由 nil_accept_of_partner；cons 首步由 coord_step_partner
化到 coord 相等，余由 qRS_det。 -/
lemma qRS_even_partner_eq {M R m r s0 c : ℕ} (hm : 0 < m) (hM : 2 ≤ M) (hr : r < m)
    (hm_even : m % 2 = 0) (hs0 : s0 < m)
    (hc_eq : (2 * s0 < m → c = R) ∧ (m ≤ 2 * s0 → (c + 1) % M = R))
    (hRlt : R < M) (hc : c < M)
    {N₁ N₂ : ℕ} (hβ₁ : N₁ % m = s0) (hβ₂ : N₂ % m = s0)
    (hxs₁ : xsOf M (N₁ / m) = (1, 0, R)) (hxs₂ : xsOf M (N₂ / m) = (1, 1, c))
    (hacc : s0 = r → (R = R ↔ c = R)) :
    qRS M R m r N₁ = qRS M R m r N₂ := by
  ext w
  induction w with
  | nil =>
    have hβ : N₁ % m = N₂ % m := by rw [hβ₁, hβ₂]
    apply nil_accept_of_partner hβ
    intro hs0r
    have hsr : s0 = r := by rw [← hβ₁]; exact hs0r
    have hacc' := hacc hsr
    rw [hxs₁, hxs₂] at *
    exact hacc'
  | cons a w ih =>
    obtain ⟨d, hd⟩ := a
    rw [mem_cons_iff M R m r N₁ d hm hd w, mem_cons_iff M R m r N₂ d hm hd w]
    have hcoord : coord M m (N₁ * 2 + d) = coord M m (N₂ * 2 + d) :=
      coord_step_partner hm (by omega) hs0 hm_even hc_eq hRlt hc hβ₁ hβ₂ hxs₁ hxs₂ d hd
    have hdet : qRS M R m r (N₁ * 2 + d) = qRS M R m r (N₂ * 2 + d) :=
      qRS_det M R m r _ _ hm hr hcoord
    rw [hdet]

/-- 纤维 t ≡ 1：坐标 (s0,(1,0,R))（q0=0）的每个 N 都是成员。
N%m=s0、N/m=2y（even）、occ(N/m)%M=R ⟹ N=r'+2m·y。 -/
lemma t_of_fiber10 {M R m r d0 s0 : ℕ} (hm : 0 < m) (hM : 0 < M) (hRlt : R < M) (hrp : 2 * r + d0 < 2 * m)
    (hdecomp : 2 * r + d0 = s0) (hs0lt : s0 < m) {N : ℕ}
    (hmod : N % m = s0) (hxs : xsOf M (N / m) = (1, 0, R)) :
    ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N := by
  rw [tmem_iff M R m r d0 N hm hrp]
  have hv : N / m % 2 = 0 := by
    have h2 : (xsOf M (N / m)).2.1 = 0 := by rw [hxs]
    by_cases hq0 : N / m = 0
    · rw [hq0]
    · have hx : (xsOf M (N / m)).2.1 = (N / m) % 2 := by simp [xsOf, hq0]
      rw [hx] at h2; exact h2
  have hoccv : occ11 (N / m) % M = R := by
    have h3 : (xsOf M (N / m)).2.2 = R := by rw [hxs]
    by_cases hq0 : N / m = 0
    · rw [hq0, xsOf_zero] at h3
      simp only [Prod.snd] at h3
      rw [hq0, occ11_zero]
      simp [h3, Nat.mod_eq_of_lt hRlt]
    · have hx : (xsOf M (N / m)).2.2 = occ11 (N / m) % M := by simp [xsOf, hq0]
      rw [hx] at h3; exact h3
  refine ⟨(N / m) / 2, ?_, ?_⟩
  · have hN : N = m * (N / m) + s0 := by
      have hd := Nat.div_add_mod N m
      rw [hmod] at hd; omega
    have h2y : N / m = 2 * ((N / m) / 2) := by omega
    have heq : N = (2 * r + d0) + (2 * m) * ((N / m) / 2) := by
      calc N = m * (N / m) + s0 := hN
        _ = m * (2 * ((N / m) / 2)) + s0 := congrArg (fun z => m * z + s0) h2y
        _ = s0 + (2 * m) * ((N / m) / 2) := by ring
        _ = (2 * r + d0) + (2 * m) * ((N / m) / 2) := by rw [hdecomp]
    exact heq
  · have h2y : N / m = 2 * ((N / m) / 2) := by omega
    rw [h2y, occ11_two_mul] at hoccv
    exact hoccv

/-- 纤维 t 排除：坐标 (s0,U) 的 N 唯一为 s0，t ⟺ R=0。 -/
lemma t_of_fiberU {M R m r d0 s0 : ℕ} (hm : 0 < m) (hrp : 2 * r + d0 < 2 * m)
    (hdecomp : 2 * r + d0 = s0) (hs0lt : s0 < m) {N : ℕ}
    (hmod : N % m = s0) (hxs : xsOf M (N / m) = (0, 0, 0)) :
    (([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N) ↔ R = 0 := by
  have hN : N = s0 := by
    have hdiv0 : N / m = 0 := by
      by_contra hne
      have hx : (xsOf M (N / m)).1 = 1 := by simp [xsOf, hne]
      rw [hxs] at hx; simp at hx
    have hdecompN : N = N % m := by
      have hd := Nat.div_add_mod N m
      rw [hdiv0] at hd; simp at hd; omega
    rw [hdecompN, hmod]
  rw [hN, tmem_iff M R m r d0 s0 hm hrp]
  constructor
  · rintro ⟨y, hy, hocc⟩
    have hy0 : y = 0 := by
      have h1 : s0 = (2 * r + d0) + (2 * m) * y := hy
      rw [hdecomp] at h1
      have h2 : (2 * m) * y = 0 := by omega
      have h3 : y = 0 := by
        by_cases hy' : y = 0
        · exact hy'
        · have : 0 < (2 * m) * y := by positivity
          omega
      exact h3
    rw [hy0, occ11_zero] at hocc
    simp at hocc
    exact hocc.symm
  · intro hR0
    refine ⟨0, by rw [hdecomp]; simp, ?_⟩
    rw [hR0, occ11_zero]; simp

/-- partner 纤维 t=0：v odd 的纤维（(s0,(1,1,c)) 任意 c）在 q0=0 时 t≡0。
N%m=s0、N/m odd ⟹ N mod 2m = s0+m ≠ s0=r'。 -/
lemma t_not_of_odd {M R m r d0 s0 : ℕ} (hm : 0 < m) (hrp : 2 * r + d0 < 2 * m)
    (hdecomp : 2 * r + d0 = s0) (hs0lt : s0 < m) {N : ℕ}
    (hmod : N % m = s0) (hodd : (N / m) % 2 = 1) :
    ¬(([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N) := by
  rw [tmem_iff M R m r d0 N hm hrp]
  rintro ⟨y, hy, -⟩
  have hdiv : N / m = 2 * y := by
    have hdecomp2 : (2 * r + d0) + (2 * m) * y = m * (2 * y) + s0 := by
      rw [hdecomp]; ring
    have hN2 : N = m * (2 * y) + s0 := by rw [hy]; exact hdecomp2
    have hN : N = m * (N / m) + s0 := by
      have hd := Nat.div_add_mod N m
      rw [hmod] at hd; omega
    have h4 : m * (2 * y) + s0 = m * (N / m) + s0 := hN2.symm.trans hN
    exact (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h4)).symm
  rw [hdiv] at hodd
  simp at hodd

/-- q0=1 纤维内 t 两值（存在形）：坐标 (s0,(1,1,c)) 内存在代表 N_A（y 偶）与
N_B（y 奇），同坐标、xs 均为 (1,1,c)，而 t 在二者间取两值（无序）。
c=R 时 A 是成员、B 非；c=(R+1)%M 时 B 是成员、A 非。 -/
lemma fiber11_split {M R m r d0 s0 c : ℕ} (hm : 0 < m) (hM : 2 ≤ M) (hR : R < M)
    (hrp : 2 * r + d0 < 2 * m) (hdecomp : 2 * r + d0 = m + s0) (hs0lt : s0 < m)
    (hc_form : c = R ∨ c = (R + 1) % M) :
    ∃ N₁ N₂, N₁ % m = s0 ∧ N₂ % m = s0 ∧
      xsOf M (N₁ / m) = (1, 1, c) ∧ xsOf M (N₂ / m) = (1, 1, c) ∧
      ((([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N₁ ∧
        ¬(([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N₂)) ∨
       (([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N₂ ∧
        ¬(([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N₁))) := by
  have hM0 : 0 < M := by omega
  have hclt : c < M := by
    rcases hc_form with rfl | rfl
    · exact hR
    · exact Nat.mod_lt _ hM0
  obtain ⟨yA, hyApos, hyA⟩ := exists_q_state M hM0 0 c (by norm_num) hclt
  obtain ⟨yB, hyBpos, hyB⟩ := exists_q_state M hM0 1 ((c + M - 1) % M) (by norm_num)
    (Nat.mod_lt _ hM0)
  have hyAocc : occ11 yA % M = c := by
    have h3 : (xsOf M yA).2.2 = c := by rw [hyA]
    simp [xsOf, Nat.ne_of_gt hyApos] at h3
    exact h3
  have hyBocc : occ11 yB % M = (c + M - 1) % M := by
    have h3 : (xsOf M yB).2.2 = (c + M - 1) % M := by rw [hyB]
    simp [xsOf, Nat.ne_of_gt hyBpos] at h3
    exact h3
  have hyAeven : yA % 2 = 0 := by
    have h2 : (xsOf M yA).2.1 = 0 := by rw [hyA]
    simp [xsOf, Nat.ne_of_gt hyApos] at h2
    exact h2
  have hyBodd : yB % 2 = 1 := by
    have h2 : (xsOf M yB).2.1 = 1 := by rw [hyB]
    simp [xsOf, Nat.ne_of_gt hyBpos] at h2
    exact h2
  have hxsA : xsOf M (2 * yA + 1) = (1, 1, c) := by
    have hne : (2 * yA + 1) ≠ 0 := by omega
    have hmod1 : (2 * yA + 1) % 2 = 1 := by omega
    have hocc : occ11 (2 * yA + 1) = occ11 yA := by
      rw [occ11_two_mul_add yA 1 (by norm_num)]; simp [hyAeven]
    simp [xsOf, hne, hmod1, hocc, hyAocc]
  have hxsB : xsOf M (2 * yB + 1) = (1, 1, c) := by
    have hne : (2 * yB + 1) ≠ 0 := by omega
    have hmod1 : (2 * yB + 1) % 2 = 1 := by omega
    have hocc : occ11 (2 * yB + 1) = occ11 yB + 1 := by
      rw [occ11_two_mul_add yB 1 (by norm_num)]; simp [hyBodd]
    simp only [xsOf, if_neg hne, hmod1]
    have hsum : (occ11 yB + 1) % M = c := by
      have h1 : occ11 yB = M * (occ11 yB / M) + ((c + M - 1) % M) := by
        have hdm := Nat.div_add_mod (occ11 yB) M
        rw [hyBocc] at hdm; omega
      rw [h1]
      have h2 : (M * (occ11 yB / M) + ((c + M - 1) % M) + 1) % M =
          (((c + M - 1) % M) + 1) % M := by
        rw [show M * (occ11 yB / M) + ((c + M - 1) % M) + 1 =
            (((c + M - 1) % M) + 1) + M * (occ11 yB / M) by ring,
          Nat.add_mul_mod_self_left]
      rw [h2]
      by_cases hc0 : c = 0
      · rw [hc0]
        have h3 : (0 + M - 1) % M = M - 1 := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
        rw [h3]
        have h4 : M - 1 + 1 = M := by omega
        rw [h4, Nat.mod_self]
      · have h4 : (c + M - 1) % M = c - 1 := by
          rw [show c + M - 1 = (c - 1) + M by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h4]
        have h5 : c - 1 + 1 = c := by omega
        rw [h5]; exact Nat.mod_eq_of_lt hclt
    rw [hocc, hsum]
  refine ⟨s0 + m * (2 * yA + 1), s0 + m * (2 * yB + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
  · rw [Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]; exact hxsA
  · rw [Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]; exact hxsB
  · have hNA : s0 + m * (2 * yA + 1) = (2 * r + d0) + (2 * m) * yA := by
      rw [hdecomp]; ring
    have hNB : s0 + m * (2 * yB + 1) = (2 * r + d0) + (2 * m) * yB := by
      rw [hdecomp]; ring
    rcases hc_form with hcR | hcR
    · left
      constructor
      · rw [tmem_iff M R m r d0 _ hm hrp]
        exact ⟨yA, hNA, by rw [hyAocc]; exact hcR⟩
      · rw [tmem_iff M R m r d0 _ hm hrp]
        rintro ⟨y, hy, hocc⟩
        have hyB' : y = yB := by
          have h1 : (2 * r + d0) + (2 * m) * y = (2 * r + d0) + (2 * m) * yB := by
            rw [← hy, hNB]
          have h2 : (2 * m) * y = (2 * m) * yB := Nat.add_left_cancel h1
          exact Nat.eq_of_mul_eq_mul_left (by omega) h2
        rw [hyB'] at hocc
        rw [hyBocc] at hocc
        have hne : (c + M - 1) % M ≠ R := by
          rw [hcR]
          by_cases hR0 : R = 0
          · rw [hR0]
            have h3 : (0 + M - 1) % M = M - 1 := by
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
            rw [h3]; omega
          · have h4 : (R + M - 1) % M = R - 1 := by
              rw [show R + M - 1 = (R - 1) + M by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h4]; omega
        exact absurd hocc hne
    · right
      constructor
      · rw [tmem_iff M R m r d0 _ hm hrp]
        refine ⟨yB, hNB, ?_⟩
        rw [hyBocc]
        rw [hcR]
        have h1 : ((R + 1) % M + M - 1) % M = R := by
          by_cases hlt : R + 1 < M
          · rw [Nat.mod_eq_of_lt hlt]
            have h2 : R + 1 + M - 1 = R + M := by omega
            rw [h2, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hR
          · have h3 : R + 1 = M := by omega
            rw [h3, Nat.mod_self]
            have h4 : (0 + M - 1) % M = M - 1 := by
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
            rw [h4]; omega
        exact h1
      · rw [tmem_iff M R m r d0 _ hm hrp]
        rintro ⟨y, hy, hocc⟩
        have hyA' : y = yA := by
          have h1 : (2 * r + d0) + (2 * m) * y = (2 * r + d0) + (2 * m) * yA := by
            rw [← hy, hNA]
          have h2 : (2 * m) * y = (2 * m) * yA := Nat.add_left_cancel h1
          exact Nat.eq_of_mul_eq_mul_left (by omega) h2
        rw [hyA'] at hocc
        rw [hyAocc, hcR] at hocc
        have hne : (R + 1) % M ≠ R := by
          by_cases hlt : R + 1 < M
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have h3 : R + 1 = M := by omega
            rw [h3, Nat.mod_self]; omega
        exact absurd hocc hne

/-- 对齐块窗口：块起点 L=A·2^P（A≥1）时，块内取 occ 命中 d。 -/
lemma window_occ_block (M A y : ℕ) (hM : 0 < M) (hA : 0 < A) (hy : y < M) :
    ∃ d, A * 2 ^ (4 * M + 2) ≤ d ∧ d < (A + 1) * 2 ^ (4 * M + 2) ∧ occ11 d % M = y := by
  set P := 4 * M + 2 with hPdef
  have hP : 0 < P := by positivity
  obtain ⟨t, htM, htEq⟩ : ∃ t, t < M ∧ (occ11 A + t) % M = y := by
    by_cases hle : occ11 A % M ≤ y
    · refine ⟨y - occ11 A % M, by omega, ?_⟩
      have h1 : (occ11 A + (y - occ11 A % M)) % M = y := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y - occ11 A % M < M)]
        have h2 : occ11 A % M + (y - occ11 A % M) = y := by omega
        rw [h2]; exact Nat.mod_eq_of_lt hy
      exact h1
    · refine ⟨y + M - occ11 A % M, by omega, ?_⟩
      have h1 : (occ11 A + (y + M - occ11 A % M)) % M = y := by
        have h2 : (occ11 A + (y + M - occ11 A % M)) % M = (y + M) % M := by
          have h3 : occ11 A + (y + M - occ11 A % M) =
              (occ11 A % M + (y + M - occ11 A % M)) + M * (occ11 A / M) := by
            have hdm := Nat.div_add_mod (occ11 A) M
            omega
          rw [h3]
          have hmodlt : occ11 A % M < M := Nat.mod_lt _ hM
          have h4 : occ11 A % M + (y + M - occ11 A % M) = y + M := by omega
          rw [h4, Nat.add_mul_mod_self_left]
        rw [h2, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hy
      exact h1
  have hBlt : Bfam t < 2 ^ P := by
    have h1 := Bfam_lt t
    have h2 : 4 * t + 2 ≤ P := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hBlt2 : Bfam t < 2 ^ (P - 1) := by
    have h1 := Bfam_lt t
    have h2 : 4 * t + 2 ≤ P - 1 := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  refine ⟨A * 2 ^ P + Bfam t, by omega, ?_, ?_⟩
  · have h3 : A * 2 ^ P + Bfam t < (A + 1) * 2 ^ P := by
      have h4 : (A + 1) * 2 ^ P = A * 2 ^ P + 2 ^ P := by ring
      rw [h4]; omega
    exact h3
  · rw [occ11_block A (Bfam t) P hA hBlt hP]
    have hbit : Nat.testBit (Bfam t) (P - 1) = false :=
      Nat.testBit_eq_false_of_lt hBlt2
    rw [hbit]
    simp [occ11_Bfam t]
    exact htEq

/-- hitting（aligned 版）：存在块 A 与 ε_b（与 y 无关地选），块内任意 y<M
都有后缀 (s,u) 使 mod 命中 r、occ 命中 y，且 bst=((β·2^s+u)/m 的 bit(s−1))
在整块恒为 ε_b。块在 [lo, lo+3·2^P) 内，s 同 hitting_core。 -/
lemma hitting_aligned (m r β : ℕ) (hm : 0 < m) (hβ : β < m) (hr : r < m)
    (M : ℕ) (hM : 2 ≤ M) :
    ∃ s A εb, m + 1 ≤ s ∧ A * 2 ^ (4 * M + 2) ≤ (A + 1) * 2 ^ (4 * M + 2) ∧
      (∀ d, A * 2 ^ (4 * M + 2) ≤ d → d < (A + 1) * 2 ^ (4 * M + 2) →
        Nat.testBit d (s - 1) = (εb == 1)) ∧
      ∀ y, y < M → ∃ u, u < 2 ^ s ∧ (β * 2 ^ s + u) % m = r ∧
        occ11 ((β * 2 ^ s + u) / m) % M = y ∧
        A * 2 ^ (4 * M + 2) ≤ (β * 2 ^ s + u) / m ∧
        (β * 2 ^ s + u) / m < (A + 1) * 2 ^ (4 * M + 2) := by
  have hM0 : 0 < M := by omega
  set P := 4 * M + 2 with hPdef
  have hP : 0 < P := by positivity
  set s := P + 4 * (m * 2 ^ P) + 2 * m with hsdef
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ s := ⟨_, rfl⟩
  have hsB : s < B := by rw [hB]; exact Nat.lt_pow_self (by norm_num)
  obtain ⟨lo, hlo1, hlo2⟩ := exists_block (β * B) m hm
  -- lo 满足 β·B ≤ m·lo（exists_block 的 hlo1 形：β*B ≤ m * lo）
  obtain ⟨A0, hA01, hA02⟩ := exists_block lo (2 ^ P) (pow_pos (by norm_num) P)
  -- hA01 : lo ≤ 2^P * A0，hA02 : 2^P * A0 < lo + 2^P
  have hA0ge : lo ≤ A0 * 2 ^ P := by rw [Nat.mul_comm]; exact hA01
  have hA0lt : A0 * 2 ^ P < lo + 2 ^ P := by rw [Nat.mul_comm]; exact hA02
  -- 候选块 A0 与 A0+1。testBit · (s-1) 在 2^P-块内恒定当且仅当块不跨
  -- 2^(s-1) 的倍数界。s-1 ≥ P+1 ⟹ 块宽 2^P ≤ 2^(s-1)/2，两块至多一跨界。
  have hs1 : P + 1 ≤ s - 1 := by omega
  -- 界点：testBit d (s-1) 由 d / 2^(s-1) 的奇偶定。块跨界 ⟺ ∃ j, 块跨 j·2^(s-1)。
  -- 判据：块 X 不跨界 ⟺ (X·2^P)/2^(s-1) = (X·2^P + (2^P-1))/2^(s-1)（同商）。
  -- 两相邻块 A0,A0+1：若 A0 块跨界（商在块内变化），界落在 (A0·2^P,(A0+1)·2^P) 内，
  -- 则 A0+1 块商恒定（其后 2^P 内无界，因界间距 2^(s-1) ≥ 2·2^P）。
  by_cases hcross : ((A0 * 2 ^ P) / 2 ^ (s - 1)) = ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1))
  · -- 块 A0 不跨界
    refine ⟨s, A0, (A0 * 2 ^ P) / 2 ^ (s - 1) % 2, by omega, by
      apply Nat.mul_le_mul_right; omega, ?_, ?_⟩
    · intro d hd1 hd2
      have hdiv : d / 2 ^ (s - 1) = (A0 * 2 ^ P) / 2 ^ (s - 1) := by
        have h1 : A0 * 2 ^ P ≤ d := hd1
        have hle1 : (A0 * 2 ^ P) / 2 ^ (s - 1) ≤ d / 2 ^ (s - 1) :=
          Nat.div_le_div_right h1
        have h2 : d < (A0 + 1) * 2 ^ P := hd2
        have h3 : (A0 + 1) * 2 ^ P = A0 * 2 ^ P + 2 ^ P := by ring
        have h5 : d ≤ A0 * 2 ^ P + (2 ^ P - 1) := by omega
        have hle2 : d / 2 ^ (s - 1) ≤ (A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1) :=
          Nat.div_le_div_right h5
        rw [← hcross] at hle2
        exact le_antisymm hle2 hle1
      have htest : Nat.testBit d (s - 1) = ((d / 2 ^ (s - 1)) % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [htest, hdiv]
    · intro y hy
      by_cases hA0pos : 0 < A0
      · obtain ⟨d, hd1, hd2, hdocc⟩ := window_occ_block M A0 y hM0 hA0pos hy
        have hdlo : lo ≤ d := le_trans hA0ge hd1
        have hβB : β * B ≤ m * d + r := by
          have h1 : β * B ≤ m * lo := by
            have h2 : β * B ≤ m * lo := hlo1
            exact h2
          have h2 : m * lo ≤ m * d := Nat.mul_le_mul_left m hdlo
          omega
        obtain ⟨u, hu⟩ : ∃ u, u = m * d + r - β * B := ⟨_, rfl⟩
        have hsum : β * B + u = m * d + r := by omega
        have hu' : u < B := by
          have hkd : m * lo ≤ m * d := Nat.mul_le_mul_left m hdlo
          have hkd1 : m * (d + 1) ≤ m * lo + 3 * (m * 2 ^ P) + m := by
            have hd2' : d < lo + 3 * 2 ^ P := by
              have h3 : d < (A0 + 1) * 2 ^ P := hd2
              have h4 : (A0 + 1) * 2 ^ P = A0 * 2 ^ P + 2 ^ P := by ring
              omega
            have hd1' : d + 1 ≤ lo + 3 * 2 ^ P + 1 := by omega
            have h := Nat.mul_le_mul_left m hd1'
            have e : m * (lo + 3 * 2 ^ P + 1) = m * lo + 3 * (m * 2 ^ P) + m := by ring
            rw [e] at h; exact h
          have hkd2 : m * (d + 1) = m * d + m := by ring
          have hsdef' : s = P + 4 * (m * 2 ^ P) + 2 * m := rfl
          have hBpos : 0 < B := by rw [hB]; positivity
          have hβB' : β * B ≤ m * lo := hlo1
          have hloB : m * lo < β * B + m := hlo2
          omega
        refine ⟨u, by rw [hB] at hu'; exact hu', ?_, ?_, ?_, ?_⟩
        · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
          exact hdocc
        · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
          exact hd1
        · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
          exact hd2
      · -- A0=0：块 [0,2^P)，lo=0，β=0。d=Bfam y。
        have hA00 : A0 = 0 := by omega
        subst hA00
        have hβ0 : β = 0 := by
          have h1 : β * B ≤ m * lo := hlo1
          have h3 : lo = 0 := by
            have h5 : lo ≤ 2 ^ P * 0 := hA01
            rw [Nat.mul_zero] at h5
            omega
          rw [h3] at h1
          simp at h1
          have hBpos : 0 < B := by rw [hB]; positivity
          by_cases hβ' : β = 0
          · exact hβ'
          · have h4 : 0 < β * B := by positivity
            omega
        obtain ⟨d, hdlt, hdocc⟩ : ∃ d, d < 2 ^ P ∧ occ11 d % M = y := by
          refine ⟨Bfam y, ?_, ?_⟩
          · have h1 := Bfam_lt y
            have h2 : 4 * y + 2 ≤ P := by omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
          · rw [occ11_Bfam y]
            exact Nat.mod_eq_of_lt hy
        have hβB : β * B ≤ m * d + r := by rw [hβ0]; simp
        obtain ⟨u, hu⟩ : ∃ u, u = m * d + r - β * B := ⟨_, rfl⟩
        have hsum : β * B + u = m * d + r := by omega
        have hu' : u < B := by
          have h1 : m * d + r < B := by
            have h3 : m * d + r < m * 2 ^ P + 2 ^ P := by
              have h4 : m * d ≤ m * (2 ^ P - 1) := Nat.mul_le_mul_left m (by omega)
              have h5 : r < m := hr
              nlinarith
            have hBdef : B = 2 ^ s := by rw [hB]
            have hs4 : s = P + 4 * (m * 2 ^ P) + 2 * m := rfl
            have h5 : m * 2 ^ P + 2 ^ P ≤ 2 ^ s := by
              rw [hs4]
              have h6 : (2:ℕ) ^ (P + 4 * (m * 2 ^ P) + 2 * m) =
                  2 ^ P * 2 ^ (4 * (m * 2 ^ P) + 2 * m) := by
                rw [pow_add]; ring
              rw [h6]
              have h7 : (2:ℕ) ^ (4 * (m * 2 ^ P) + 2 * m) ≥ m + 1 := by
                have h8 : m + 1 ≤ 2 ^ m := by
                  have h9 : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
                  omega
                have h10 : m ≤ 4 * (m * 2 ^ P) + 2 * m := by
                  have h11 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
                  nlinarith
                exact le_trans h8 (Nat.pow_le_pow_right (by norm_num) h10)
              have h8 : m * 2 ^ P + 2 ^ P ≤ (m + 1) * 2 ^ P := by
                have h9 : m ≤ m + 1 := by omega
                calc m * 2 ^ P + 2 ^ P = (m + 1) * 2 ^ P := by ring
                  _ ≤ (m + 1) * 2 ^ P := le_rfl
              calc m * 2 ^ P + 2 ^ P ≤ (m + 1) * 2 ^ P := h8
                _ ≤ 2 ^ P * 2 ^ (4 * (m * 2 ^ P) + 2 * m) := by
                  rw [Nat.mul_comm (2 ^ P) (2 ^ (4 * (m * 2 ^ P) + 2 * m))]
                  exact Nat.mul_le_mul_right _ h7
            have h9 : m * 2 ^ P + 2 ^ P ≤ B := by
              rw [← hB] at h5
              exact h5
            omega
          have hβB0 : β * B = 0 := by rw [hβ0]; simp
          omega
        refine ⟨u, by rw [hB] at hu'; exact hu', ?_, ?_, ?_, ?_⟩
        · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
          exact hdocc
        · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
          simp [Nat.zero_le, hdlt]
        · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
          simp
          omega
  · -- 块 A0 跨界：界在 (A0·2^P,(A0+1)·2^P) 内且唯一（间距 2^(s-1) ≥ 2·2^P），
    -- 块 A0+1 不跨界。
    have hcross1 : ((A0 + 1) * 2 ^ P) / 2 ^ (s - 1) =
        (((A0 + 1) * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) := by
      have hQ : 0 < 2 ^ (s - 1) := by positivity
      have hWQ : 2 * 2 ^ P ≤ 2 ^ (s - 1) := by
        have h1 : P + 1 ≤ s - 1 := hs1
        calc 2 * 2 ^ P = 2 ^ (P + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) h1
      have hL1 : (A0 * 2 ^ P) / 2 ^ (s - 1) < ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) := by
        have hle : (A0 * 2 ^ P) / 2 ^ (s - 1) ≤ ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) :=
          Nat.div_le_div_right (by omega)
        omega
      have hge : ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) * 2 ^ (s - 1) ≤
          A0 * 2 ^ P + (2 ^ P - 1) := Nat.div_mul_le_self _ _
      have hlt1 : A0 * 2 ^ P < (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) * 2 ^ (s - 1) := by
        have h1 : A0 * 2 ^ P < ((A0 * 2 ^ P) / 2 ^ (s - 1) + 1) * 2 ^ (s - 1) := by
          have h2 : A0 * 2 ^ P %
              2 ^ (s - 1) < 2 ^ (s - 1) := Nat.mod_lt _ (by positivity)
          have h3 := Nat.div_add_mod (A0 * 2 ^ P) (2 ^ (s - 1))
          have h4 : (0:ℕ) < 2 ^ (s - 1) := by positivity
          nlinarith
        omega
      -- 下界：(L+W) 的商 ≥ q1+1
      have hstart : (A0 + 1) * 2 ^ P = A0 * 2 ^ P + 2 ^ P := by ring
      have hge2 : ((A0 * 2 ^ P) / 2 ^ (s - 1) + 1) * 2 ^ (s - 1) ≤ (A0 + 1) * 2 ^ P := by
        have h1 : ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) * 2 ^ (s - 1) ≤
            A0 * 2 ^ P + (2 ^ P - 1) := hge
        have h2 : ((A0 * 2 ^ P) / 2 ^ (s - 1) + 1) ≤
            ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) := by omega
        have h3 : (((A0 * 2 ^ P) / 2 ^ (s - 1) + 1)) * 2 ^ (s - 1) ≤
            ((A0 * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1)) * 2 ^ (s - 1) :=
          Nat.mul_le_mul_right _ h2
        rw [hstart]; omega
      have hdiv_start : ((A0 + 1) * 2 ^ P) / 2 ^ (s - 1) =
          (A0 * 2 ^ P) / 2 ^ (s - 1) + 1 := by
        apply le_antisymm
        · rw [Nat.div_le_iff_le_mul_add_pred hQ]
          have h1 : A0 * 2 ^ P < (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) * 2 ^ (s - 1) := hlt1
          have h2 : (2:ℕ) * 2 ^ P ≤ 2 ^ (s - 1) := hWQ
          have h4 : (A0 + 1) * 2 ^ P = A0 * 2 ^ P + 2 ^ P := by ring
          have hcomm : (2 ^ (s - 1)) * (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) =
              (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) * 2 ^ (s - 1) := Nat.mul_comm _ _
          omega
        · rw [Nat.le_div_iff_mul_le hQ]
          have h1 : ((A0 * 2 ^ P) / 2 ^ (s - 1) + 1) * 2 ^ (s - 1) ≤
              (A0 + 1) * 2 ^ P := hge2
          exact h1
      have hdiv_end : ((A0 + 1) * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1) =
          (A0 * 2 ^ P) / 2 ^ (s - 1) + 1 := by
        apply le_antisymm
        · rw [Nat.div_le_iff_le_mul_add_pred hQ]
          have h1 : A0 * 2 ^ P < (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) * 2 ^ (s - 1) := hlt1
          have h2 : (2:ℕ) * 2 ^ P ≤ 2 ^ (s - 1) := hWQ
          have h4 : (A0 + 1) * 2 ^ P = A0 * 2 ^ P + 2 ^ P := by ring
          have hcomm : (2 ^ (s - 1)) * (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) =
              (((A0 * 2 ^ P) / 2 ^ (s - 1)) + 1) * 2 ^ (s - 1) := Nat.mul_comm _ _
          omega
        · rw [Nat.le_div_iff_mul_le hQ]
          have h1 : ((A0 * 2 ^ P) / 2 ^ (s - 1) + 1) * 2 ^ (s - 1) ≤
              (A0 + 1) * 2 ^ P := hge2
          have h2 : (A0 + 1) * 2 ^ P ≤ (A0 + 1) * 2 ^ P + (2 ^ P - 1) := by omega
          omega
      rw [hdiv_start, hdiv_end]
    refine ⟨s, A0 + 1, ((A0 + 1) * 2 ^ P) / 2 ^ (s - 1) % 2, by omega, by
      apply Nat.mul_le_mul_right; omega, ?_, ?_⟩
    · intro d hd1 hd2
      have hdiv : d / 2 ^ (s - 1) = ((A0 + 1) * 2 ^ P) / 2 ^ (s - 1) := by
        have h1 : (A0 + 1) * 2 ^ P ≤ d := hd1
        have hle1 : ((A0 + 1) * 2 ^ P) / 2 ^ (s - 1) ≤ d / 2 ^ (s - 1) :=
          Nat.div_le_div_right h1
        have h2 : d < (A0 + 1 + 1) * 2 ^ P := hd2
        have h3 : (A0 + 1 + 1) * 2 ^ P = (A0 + 1) * 2 ^ P + 2 ^ P := by ring
        have h5 : d ≤ (A0 + 1) * 2 ^ P + (2 ^ P - 1) := by omega
        have hle2 : d / 2 ^ (s - 1) ≤ ((A0 + 1) * 2 ^ P + (2 ^ P - 1)) / 2 ^ (s - 1) :=
          Nat.div_le_div_right h5
        rw [← hcross1] at hle2
        exact le_antisymm hle2 hle1
      have htest : Nat.testBit d (s - 1) = ((d / 2 ^ (s - 1)) % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [htest, hdiv]
    · intro y hy
      have hApos : 0 < A0 + 1 := by omega
      obtain ⟨d, hd1, hd2, hdocc⟩ := window_occ_block M (A0 + 1) y hM0 hApos hy
      have hdlo : lo ≤ d := by
        have h1 : lo ≤ A0 * 2 ^ P := hA0ge
        have h2 : A0 * 2 ^ P ≤ (A0 + 1) * 2 ^ P :=
          Nat.mul_le_mul_right _ (by omega : A0 ≤ A0 + 1)
        have hPeq : (2:ℕ) ^ P = 2 ^ (4 * M + 2) := by rw [hPdef]
        rw [hPeq] at h2
        exact le_trans h1 (le_trans h2 hd1)
      have hβB : β * B ≤ m * d + r := by
        have h1 : β * B ≤ m * lo := hlo1
        have h2 : m * lo ≤ m * d := Nat.mul_le_mul_left m hdlo
        omega
      obtain ⟨u, hu⟩ : ∃ u, u = m * d + r - β * B := ⟨_, rfl⟩
      have hsum : β * B + u = m * d + r := by omega
      have hu' : u < B := by
        have hkd : m * lo ≤ m * d := Nat.mul_le_mul_left m hdlo
        have hkd1 : m * (d + 1) ≤ m * lo + 4 * (m * 2 ^ P) + m := by
          have hd2' : d < lo + 4 * 2 ^ P := by
            have h3 : d < (A0 + 1 + 1) * 2 ^ P := hd2
            have h4 : (A0 + 1 + 1) * 2 ^ P = (A0 + 1) * 2 ^ P + 2 ^ P := by ring
            have h6 : (A0 + 1) * 2 ^ P = A0 * 2 ^ P + 2 ^ P := by ring
            have h5 : A0 * 2 ^ P < lo + 2 ^ P := hA0lt
            omega
          have hd1' : d + 1 ≤ lo + 4 * 2 ^ P + 1 := by omega
          have h := Nat.mul_le_mul_left m hd1'
          have e : m * (lo + 4 * 2 ^ P + 1) = m * lo + 4 * (m * 2 ^ P) + m := by ring
          rw [e] at h; exact h
        have hkd2 : m * (d + 1) = m * d + m := by ring
        have hsdef' : s = P + 4 * (m * 2 ^ P) + 2 * m := rfl
        have hBpos : 0 < B := by rw [hB]; positivity
        have hβB' : β * B ≤ m * lo := hlo1
        have hloB : m * lo < β * B + m := hlo2
        omega
      refine ⟨u, by rw [hB] at hu'; exact hu', ?_, ?_, ?_, ?_⟩
      · rw [← hB, hsum, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
        exact hdocc
      · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
        exact hd1
      · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
        exact hd2

/-- 同层 cnt 差 1 分离：N₁(xs=(1,1,c))、N₂(xs=(1,1,(c+1)%M)) 同层 s0 ⟹
不同商。用 hitting_aligned 的块：bst 由块恒定 ε_b 预知，选 y 使
(c+y+bst)%M=R，一侧接受、另一侧总和差 1。 -/
lemma qRS_ne_of_cnt_succ {M R m r s0 c : ℕ} (hm : 0 < m) (hM : 2 ≤ M) (hR : R < M)
    (hr : r < m) (hs0 : s0 < m) (hc : c < M)
    {N₁ N₂ : ℕ} (hβ₁ : N₁ % m = s0) (hβ₂ : N₂ % m = s0)
    (hxs₁ : xsOf M (N₁ / m) = (1, 1, c)) (hxs₂ : xsOf M (N₂ / m) = (1, 1, (c + 1) % M)) :
    qRS M R m r N₁ ≠ qRS M R m r N₂ := by
  intro hEq
  have hM0 : 0 < M := by omega
  obtain ⟨s, A, εb, hsge, -, hblockbit, hhit⟩ := hitting_aligned m r s0 hm hs0 hr M hM
  -- bst 的数值：εb==1 为真时 1 否则 0（由 hblockbit εb 已在 {0,1} 构造内）
  set bst : ℕ := if εb = 1 then 1 else 0 with hbstdef
  have hbst01 : bst = 0 ∨ bst = 1 := by
    rw [hbstdef]; split_ifs <;> simp_all
  -- 选 y 使 (c+y+bst)%M=R
  obtain ⟨y0, hy0M, hy0Eq⟩ : ∃ y0, y0 < M ∧ (c + y0 + bst) % M = R := by
    by_cases hle : (c + bst) % M ≤ R
    · refine ⟨R - (c + bst) % M, by omega, ?_⟩
      have h1 : (c + (R - (c + bst) % M) + bst) % M = R := by
        have h2 : c + (R - (c + bst) % M) + bst =
            ((c + bst) % M + (R - (c + bst) % M)) + M * ((c + bst) / M) := by
          have hdm := Nat.div_add_mod (c + bst) M
          omega
        rw [h2, Nat.add_mul_mod_self_left]
        have h3 : (c + bst) % M + (R - (c + bst) % M) = R := by omega
        rw [h3]; exact Nat.mod_eq_of_lt hR
      exact h1
    · refine ⟨R + M - (c + bst) % M, by omega, ?_⟩
      have h1 : (c + (R + M - (c + bst) % M) + bst) % M = R := by
        have h2 : c + (R + M - (c + bst) % M) + bst =
            ((c + bst) % M + (R + M - (c + bst) % M)) + M * ((c + bst) / M) := by
          have hdm := Nat.div_add_mod (c + bst) M
          omega
        rw [h2, Nat.add_mul_mod_self_left]
        have h3 : (c + bst) % M + (R + M - (c + bst) % M) = R + M := by omega
        rw [h3, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hR
      exact h1
  obtain ⟨u, hu, hmod, hocc, hd1, hd2⟩ := hhit y0 hy0M
  set v := wordOfLen (by norm_num : (2:ℕ) ≤ 2) s u with hvdef
  have hvlen : v.length = s := wordOfLen_length (by norm_num) hu
  have hvval : val 2 v = u := val_wordOfLen (by norm_num) s u
  have hbit_eq : Nat.testBit ((s0 * 2 ^ s + u) / m) (s - 1) = (εb == 1) := by
    have hd_eq : (s0 * 2 ^ s + u) / m = (s0 * 2 ^ s + u) / m := rfl
    have h1 := hblockbit ((s0 * 2 ^ s + u) / m) hd1 hd2
    exact h1
  have hbst_if : (if Nat.testBit ((s0 * 2 ^ s + u) / m) (s - 1) = true then 1 else 0) = bst := by
    rw [hbit_eq]
    by_cases hε : εb = 1
    · simp [hbstdef, hε]
    · simp [hbstdef, hε]
  have hacc1 : v ∈ qRS M R m r N₁ := by
    rw [accept_of_coord M R m r N₁ hm v, hvlen, hvval, hβ₁, hxs₁]
    refine ⟨hmod, ?_⟩
    have heq : occ11 ((s0 * 2 ^ s + u) / m) =
        M * (occ11 ((s0 * 2 ^ s + u) / m) / M) + y0 := by
      have hdm := Nat.div_add_mod (occ11 ((s0 * 2 ^ s + u) / m)) M
      rw [hocc] at hdm; omega
    rw [heq]
    have hstep : (if (1:ℕ) = 1 ∧ Nat.testBit ((s0 * 2 ^ s + u) / m) (s - 1) = true then 1 else 0) = bst := by
      by_cases hb : Nat.testBit ((s0 * 2 ^ s + u) / m) (s - 1) = true
      · rw [if_pos ⟨rfl, hb⟩]
        have hb2 : (εb == 1) = true := by rw [← hbit_eq]; exact hb
        have hε1 : εb = 1 := by
          by_cases hε : εb = 1
          · exact hε
          · simp [hε] at hb2
        simp [hbstdef, hε1]
      · rw [if_neg (by simp [hb])]
        have hb2 : (εb == 1) = false := by
          rw [← hbit_eq]
          exact Bool.eq_false_iff.mpr hb
        have hε0 : εb ≠ 1 := by
          by_cases hε : εb = 1
          · simp [hε] at hb2
          · exact hε
        simp [hbstdef, hε0]
    rw [hstep]
    have h3 : c + (M * (occ11 ((s0 * 2 ^ s + u) / m) / M) + y0) + bst =
        (c + y0 + bst) + M * (occ11 ((s0 * 2 ^ s + u) / m) / M) := by ring
    rw [h3, Nat.add_mul_mod_self_left]
    exact hy0Eq
  have hacc2 : v ∈ qRS M R m r N₂ := by rw [← hEq]; exact hacc1
  rw [accept_of_coord M R m r N₂ hm v, hvlen, hvval, hβ₂, hxs₂] at hacc2
  obtain ⟨-, hocc2⟩ := hacc2
  have heq2 : occ11 ((s0 * 2 ^ s + u) / m) =
      M * (occ11 ((s0 * 2 ^ s + u) / m) / M) + y0 := by
    have hdm := Nat.div_add_mod (occ11 ((s0 * 2 ^ s + u) / m)) M
    rw [hocc] at hdm; omega
  have hstep2 : (if (1:ℕ) = 1 ∧ Nat.testBit ((s0 * 2 ^ s + u) / m) (s - 1) = true then 1 else 0) = bst := by
    by_cases hb : Nat.testBit ((s0 * 2 ^ s + u) / m) (s - 1) = true
    · rw [if_pos ⟨rfl, hb⟩]
      have hb2 : (εb == 1) = true := by rw [← hbit_eq]; exact hb
      have hε1 : εb = 1 := by
        by_cases hε : εb = 1
        · exact hε
        · simp [hε] at hb2
      simp [hbstdef, hε1]
    · rw [if_neg (by simp [hb])]
      have hb2 : (εb == 1) = false := by
        rw [← hbit_eq]
        exact Bool.eq_false_iff.mpr hb
      have hε0 : εb ≠ 1 := by
        by_cases hε : εb = 1
        · simp [hε] at hb2
        · exact hε
      simp [hbstdef, hε0]
  rw [heq2, hstep2] at hocc2
  have h3 : (c + 1) % M + (M * (occ11 ((s0 * 2 ^ s + u) / m) / M) + y0) + bst =
      ((c + 1) % M + y0 + bst) + M * (occ11 ((s0 * 2 ^ s + u) / m) / M) := by ring
  rw [h3, Nat.add_mul_mod_self_left] at hocc2
  -- hocc2: ((c+1)%M+y0+bst)%M=R；hy0Eq: (c+y0+bst)%M=R ⟹ 差 1 ≡ 0 (mod M)，M≥2 矛盾
  have hmodeq : ((c + 1) % M + y0 + bst) % M = (c + y0 + bst + 1) % M := by
    have h1 : ((c + 1) % M + y0 + bst) % M = ((c + 1) + y0 + bst) % M := by
      have hme := Nat.ModEq.add_right (y0 + bst) (Nat.mod_modEq (c + 1) M)
      have hassoc1 : (c + 1) % M + y0 + bst = (c + 1) % M + (y0 + bst) := by ring
      have hassoc2 : (c + 1) + y0 + bst = (c + 1) + (y0 + bst) := by ring
      rw [hassoc1, hassoc2]
      exact hme
    rw [h1]
    have h2 : (c + 1) + y0 + bst = (c + y0 + bst) + 1 := by ring
    rw [h2]
  rw [hmodeq] at hocc2
  have hcontra : (c + y0 + bst + 1) % M ≠ R := by
    have h1 : (c + y0 + bst) % M = R := hy0Eq
    have h2 : (c + y0 + bst + 1) % M = ((c + y0 + bst) % M + 1) % M := by
      have hme := Nat.ModEq.add_right 1 (Nat.mod_modEq (c + y0 + bst) M)
      unfold Nat.ModEq at hme
      omega
    rw [h2, h1]
    by_cases hR1 : R + 1 < M
    · rw [Nat.mod_eq_of_lt hR1]; omega
    · have h3 : R + 1 = M := by omega
      rw [h3, Nat.mod_self]; omega
  exact hcontra hocc2

/-- 成员坐标刻画：t(N)=1 ⟹ N 的 coord 为成员形。
q0=0（r'=s0<m）：y≥1 时 (s0,(1,0,R))，y=0 时 (s0,U) 且 R=0。
q0=1（r'=m+s0）：y≥1 时 (s0,(1,1,(R+[y odd])%M))，y=0 时 (s0,(1,1,0)) 且 R=0。 -/
lemma tmem_coord {M R m r d0 s0 q0 : ℕ} (hm : 0 < m) (hM : 0 < M) (hRlt : R < M) (hrp : 2 * r + d0 < 2 * m)
    (hs0lt : s0 < m) (hdecomp : 2 * r + d0 = m * q0 + s0) (hq0 : q0 = 0 ∨ q0 = 1)
    {N : ℕ} (ht : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N) :
    N % m = s0 ∧
    ((q0 = 0 ∧ ((xsOf M (N / m) = (1, 0, R) ∧ ¬(N / m = 0)) ∨
        (xsOf M (N / m) = (0, 0, 0) ∧ R = 0))) ∨
     (q0 = 1 ∧ ((∃ b : ℕ, b ≤ 1 ∧ xsOf M (N / m) = (1, 1, (R + b) % M))))) := by
  rw [tmem_iff M R m r d0 N hm hrp] at ht
  obtain ⟨y, rfl, hocc⟩ := ht
  obtain ⟨hdiv, hmod⟩ := mem_div (m := m) (r := r) (d0 := d0) (y := y) (q0 := q0) (s0 := s0) hm hs0lt hdecomp
  refine ⟨hmod, ?_⟩
  rcases hq0 with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    by_cases hy0 : y = 0
    · right
      subst hy0
      rw [hdiv]
      simp only [mul_zero, zero_add]
      exact ⟨xsOf_zero M, by rw [occ11_zero] at hocc; simpa using hocc.symm⟩
    · left
      have hypos : 0 < y := Nat.pos_of_ne_zero hy0
      have h2y : 2 * y + 0 ≠ 0 := by omega
      have hodd : (2 * y + 0) % 2 = 0 := by simp
      have hocc2 : occ11 (2 * y + 0) % M = R := by
        simp only [add_zero]
        rw [occ11_two_mul]
        exact hocc
      rw [hdiv]
      simp only [xsOf, if_neg (by omega : ¬(2 * y + 0 = 0))]
      exact ⟨by simpa using hocc2, by omega⟩
  · right
    refine ⟨rfl, ?_⟩
    by_cases hy0 : y = 0
    · subst hy0
      rw [hdiv]
      simp only [mul_zero, zero_add]
      refine ⟨0, by norm_num, ?_⟩
      have hR0 : R = 0 := by
        rw [occ11_zero] at hocc
        simp at hocc
        exact hocc.symm
      rw [hR0]
      simp [xsOf, occ11_one]
    · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
      by_cases hyodd : y % 2 = 1
      · refine ⟨1, by norm_num, ?_⟩
        have hne : 2 * y + 1 ≠ 0 := by omega
        have hmod1 : (2 * y + 1) % 2 = 1 := by omega
        have hocc2 : occ11 (2 * y + 1) = occ11 y + 1 := by
          rw [occ11_two_mul_add y 1 (by norm_num)]
          simp [hyodd]
        rw [hdiv]
        simp [xsOf, hne, hmod1, hocc2, hocc, Nat.add_mod]
      · refine ⟨0, by norm_num, ?_⟩
        have hy2 : y % 2 = 0 := by omega
        have hne : 2 * y + 1 ≠ 0 := by omega
        have hmod1 : (2 * y + 1) % 2 = 1 := by omega
        have hocc2 : occ11 (2 * y + 1) = occ11 y := by
          rw [occ11_two_mul_add y 1 (by norm_num)]
          simp [hy2]
        rw [hdiv]
        simp [xsOf, hne, hmod1, hocc2, hocc, Nat.mod_eq_of_lt hRlt]

/-- Lemma 5：乘 2 步的增量 δ。 -/
theorem sc_step (M R m r d0 : ℕ) (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m)
    (hr : r < m) (hd0 : d0 < 2) :
    sc (LRS M R (2 * m) (2 * r + d0)) = sc (LRS M R m r) +
      (if m % 2 = 1 then
        (if 2 * r + d0 = (m - 1) / 2 then 0 else if 2 * r + d0 < m then 1 else 2)
       else
        (if 2 * r + d0 < m then 1 else 2)) := by
  classical
  have h2m : (0:ℕ) < 2 * m := by omega
  have hrp : 2 * r + d0 < 2 * m := by omega
  rw [sc_eq_card_qRS M R (2 * m) (2 * r + d0) h2m hrp,
    sc_eq_card_qRS M R m r hm hr]
  -- B' → B0 × Bool（base, tval）：lift_iff 给出良定性与单射。
  -- t(N) := ([] ∈ qRS' N) 的真值。
  set B' := Set.range (qRS M R (2 * m) (2 * r + d0)) with hB'def
  set B0 := Set.range (qRS M R m r) with hB0def
  -- B0 有限：coord 值域有限（β<m，xs 分量有界），注入到 Fin 型。
  have hcoordbnd : ∀ N : ℕ, coord M m N =
      (N % m, (xsOf M (N / m)).1, (xsOf M (N / m)).2.1, (xsOf M (N / m)).2.2) ∧
        (N % m) < m ∧ (xsOf M (N / m)).1 < 2 ∧ (xsOf M (N / m)).2.1 < 2 ∧
          (xsOf M (N / m)).2.2 < M := by
    intro N
    refine ⟨rfl, Nat.mod_lt _ hm, ?_, ?_, ?_⟩
    · by_cases hq0 : N / m = 0
      · simp [xsOf, hq0]
      · simp [xsOf, hq0]
    · by_cases hq0 : N / m = 0
      · simp [xsOf, hq0]
      · simp only [xsOf, if_neg hq0]
        omega
    · by_cases hq0 : N / m = 0
      · simp only [xsOf, if_pos hq0]
        omega
      · simp only [xsOf, if_neg hq0]
        exact Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hM)
  have hfinB0 : Finite B0 := by
    let φ : B0 → Fin m × Fin 2 × Fin 2 × Fin M := fun S =>
      let c := coord M m (Classical.choose S.2)
      (⟨c.1, (hcoordbnd (Classical.choose S.2)).2.1⟩,
        ⟨c.2.1, (hcoordbnd (Classical.choose S.2)).2.2.1⟩,
        ⟨c.2.2.1, (hcoordbnd (Classical.choose S.2)).2.2.2.1⟩,
        ⟨c.2.2.2, (hcoordbnd (Classical.choose S.2)).2.2.2.2⟩)
    apply Finite.of_injective (f := φ)
    intro S T hST
    apply Subtype.ext
    have hS := Classical.choose_spec S.2
    have hT := Classical.choose_spec T.2
    rw [← hS, ← hT]
    apply qRS_det M R m r _ _ hm hr
    have h1 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.1.1) hST
    have h2 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.1.1) hST
    have h3 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.1.1) hST
    have h4 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.2.1) hST
    simp only [φ] at h1 h2 h3 h4
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  haveI : Finite B0 := hfinB0
  -- ψ : B' → B0 × Bool，base 与 tval
  let ψ : B' → B0 × Bool := fun S =>
    (⟨qRS M R m r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩,
      decide (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) (Classical.choose S.2)))
  have hψ : Function.Injective ψ := by
    intro S T hST
    apply Subtype.ext
    have hbase : qRS M R m r (Classical.choose S.2) = qRS M R m r (Classical.choose T.2) :=
      congrArg Subtype.val (congrArg Prod.fst hST)
    have ht : (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) (Classical.choose S.2)) ↔
        (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) (Classical.choose T.2)) := by
      have h2 := congrArg Prod.snd hST
      simp only [ψ] at h2
      exact decide_eq_decide.1 h2
    have hlift := (qRS_lift_iff M R m r d0 (Classical.choose S.2) (Classical.choose T.2) hm hr hd0).2
      ⟨hbase, ht⟩
    have hswap : m * 2 = 2 * m := by ring
    rw [hswap] at hlift
    rw [← Classical.choose_spec S.2, ← Classical.choose_spec T.2]
    exact hlift
  -- 分裂类：B0 中存在 t=0 与 t=1 两个代表的类
  let splitCls : Set B0 := {Q | ∃ N N', qRS M R m r N = Q.1 ∧ qRS M R m r N' = Q.1 ∧
      (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N) ∧
      ¬(([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N')}
  -- ψ 像集：(Q,b) 可达 ⟺ 存在代表 N（qRS N = Q.1）使 t(N)=b
  have hψrange : ∀ p : B0 × Bool, p ∈ Set.range ψ ↔
      ∃ N, qRS M R m r N = p.1.1 ∧
        decide (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N) = p.2 := by
    intro p
    constructor
    · rintro ⟨S, hS⟩
      have hbase : qRS M R m r (Classical.choose S.2) = p.1.1 := by
        have h1 := congrArg (fun q : B0 × Bool => q.1.1) hS
        simp only [ψ] at h1
        exact h1
      refine ⟨Classical.choose S.2, hbase, ?_⟩
      have h2 := congrArg Prod.snd hS
      simp only [ψ] at h2
      exact h2
    · rintro ⟨N, hN, hb⟩
      have hswap : (2:ℕ) * m = m * 2 := by ring
      have hmem : qRS M R (m * 2) (2 * r + d0) N ∈ B' := by
        rw [hB'def, hswap]
        exact ⟨N, rfl⟩
      refine ⟨⟨qRS M R (m * 2) (2 * r + d0) N, hmem⟩, ?_⟩
      have hchoose : qRS M R (2 * m) (2 * r + d0)
          (Classical.choose hmem) = qRS M R (m * 2) (2 * r + d0) N :=
        Classical.choose_spec hmem
      have hchoose2 : qRS M R (m * 2) (2 * r + d0)
          (Classical.choose hmem) = qRS M R (m * 2) (2 * r + d0) N := by
        have hswap : (2:ℕ) * m = m * 2 := by ring
        simpa only [hswap] using hchoose
      have hlift := (qRS_lift_iff M R m r d0 (Classical.choose hmem) N hm hr hd0).1 hchoose2
      apply Prod.ext
      · apply Subtype.ext
        simp only [ψ]
        exact hlift.1.trans hN
      · simp only [ψ]
        have ht2 : ([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) (Classical.choose hmem) ↔
            ([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N := hlift.2
        rw [decide_eq_decide.mpr ht2]
        exact hb
  -- 计数：|B'| = |range ψ|，range ψ = {(Q,false) : Q 有 t=0 代表} ∪ {(Q,true) : Q 有 t=1 代表}
  have hcard : Nat.card B' = Nat.card B0 + Nat.card splitCls := by
    classical
    -- E0/E1：有 t=0 / t=1 代表的类（Set 形，B0 有限故有 Finset）
    let E0 : Set B0 := {Q | ∃ N, qRS M R m r N = Q.1 ∧
      ¬(([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N)}
    let E1 : Set B0 := {Q | ∃ N, qRS M R m r N = Q.1 ∧
      (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N)}
    have hall : ∀ Q : B0, Q ∈ E0 ∪ E1 := by
      intro Q
      obtain ⟨N, hN⟩ := Q.2
      by_cases ht : ([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N
      · exact Or.inr ⟨N, hN, ht⟩
      · exact Or.inl ⟨N, hN, ht⟩
    have hsplitEq : (splitCls : Set B0) = E0 ∩ E1 := by
      ext Q
      constructor
      · rintro ⟨N, N', hN, hN', htN, htN'⟩
        exact ⟨⟨N', hN', htN'⟩, ⟨N, hN, htN⟩⟩
      · rintro ⟨⟨N', hN', htN'⟩, ⟨N, hN, htN⟩⟩
        exact ⟨N, N', hN, hN', htN, htN'⟩
    have hrangeEq : Set.range ψ =
        (fun Q : B0 => (Q, false)) '' E0 ∪ (fun Q : B0 => (Q, true)) '' E1 := by
      ext p
      rw [hψrange p]
      constructor
      · rintro ⟨N, hN, hb⟩
        have hQmem : qRS M R m r N ∈ B0 := ⟨N, rfl⟩
        -- hb : decide(t N) = p.2；按 p.2 二分两侧
        rcases hb2 : p.2 with _ | _
        · -- p.2 = false
          refine Or.inl ⟨⟨qRS M R m r N, ⟨N, rfl⟩⟩, ⟨N, rfl, ?_⟩, ?_⟩
          · have hdec : decide (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N) = false := by
              rw [hb, hb2]
            exact of_decide_eq_false hdec
          · obtain ⟨b1, b2⟩ := p
            simp only [Prod.fst, Prod.snd] at hb2 hN ⊢
            subst hb2
            congr 1
            exact Subtype.ext hN
        · -- p.2 = true
          refine Or.inr ⟨⟨qRS M R m r N, ⟨N, rfl⟩⟩, ⟨N, rfl, ?_⟩, ?_⟩
          · have hdec : decide (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N) = true := by
              rw [hb, hb2]
            exact of_decide_eq_true hdec
          · obtain ⟨a, b⟩ := p
            simp only [Prod.fst, Prod.snd] at hb2 hN ⊢
            subst hb2
            congr 1
            exact Subtype.ext hN
      · rintro (⟨Q, hQe, rfl⟩ | ⟨Q, hQe, rfl⟩)
        · obtain ⟨N, hN, htN⟩ := hQe
          refine ⟨N, hN, ?_⟩
          simp [decide_eq_false htN]
        · obtain ⟨N, hN, htN⟩ := hQe
          refine ⟨N, hN, ?_⟩
          simp [decide_eq_true htN]
    -- Finset 化计数（全用 Set.Finite.toFinset 显式，有限性走 hfinB0）
    have hfin0 : E0.Finite := Set.Finite.subset (Set.finite_univ) (Set.subset_univ _)
    have hfin1 : E1.Finite := Set.Finite.subset (Set.finite_univ) (Set.subset_univ _)
    have hfinU : (E0 ∪ E1 : Set B0).Finite := hfin0.union hfin1
    have hfinU2 : (Set.univ : Set B0).Finite := Set.finite_univ
    have hfinU1 : ((fun Q : B0 => (Q, false)) '' E0).Finite :=
      hfin0.image _
    have hfinU2' : ((fun Q : B0 => (Q, true)) '' E1).Finite :=
      hfin1.image _
    have hfinR0 : ((fun Q : B0 => (Q, false)) '' E0 ∪
        (fun Q : B0 => (Q, true)) '' E1).Finite := hfinU1.union hfinU2'
    have hfinR : (Set.range ψ).Finite := by
      rw [hrangeEq]
      exact hfinR0
    have hcardB' : Nat.card B' = (Set.range ψ).ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofInjective ψ hψ)
    have hU : (E0 ∪ E1 : Set B0) = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      exact hall Q
    have hrangeCard : (hfinR.toFinset).card =
        (hfin0.toFinset).card + (hfin1.toFinset).card := by
      have hdisjf : Disjoint (hfinU1.toFinset) (hfinU2'.toFinset) := by
        rw [Finset.disjoint_left]
        intro p hp hp1
        simp only [Set.Finite.mem_toFinset, Set.mem_image] at hp hp1
        obtain ⟨Q, -, rfl⟩ := hp
        obtain ⟨Q', -, hEq⟩ := hp1
        simp at hEq
      have hRfin : hfinR.toFinset = hfinR0.toFinset := by
        rw [Set.Finite.toFinset_inj]
        exact hrangeEq
      rw [hRfin, hfinU1.toFinset_union hfinU2' hfinR0]
      rw [Finset.card_union_of_disjoint hdisjf]
      rw [hfin0.toFinset_image _ hfinU1, hfin1.toFinset_image _ hfinU2']
      rw [Finset.card_image_of_injective _ (fun a b h => by
        simpa using congrArg Prod.fst h),
        Finset.card_image_of_injective _ (fun a b h => by
        simpa using congrArg Prod.fst h)]
    -- B0 card = univ card = (E0∪E1) card；splitCls card = (E0∩E1) card
    have hunivC : Nat.card B0 = (hfinU.toFinset).card := by
      have h1 : (Set.univ : Set B0).ncard = Nat.card B0 := Set.ncard_univ B0
      have h2 : (Set.univ : Set B0).ncard = (E0 ∪ E1 : Set B0).ncard := by rw [hU]
      rw [← h1, h2, Set.ncard_eq_toFinset_card _ hfinU]
    have hsplitC : Nat.card splitCls =
        ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      have hfinI : (E0 ∩ E1 : Set B0).Finite := hfin0.subset Set.inter_subset_left
      have h1 : Nat.card splitCls = (E0 ∩ E1 : Set B0).ncard := by
        rw [Nat.card_coe_set_eq, hsplitEq]
      rw [h1, Set.ncard_eq_toFinset_card _ hfinI]
      congr 1
      have := hfin0.toFinset_inter hfin1 hfinI
      rw [this]
    have hB0C : (hfinU.toFinset).card = (hfin0.toFinset).card + (hfin1.toFinset).card -
        ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      have h := Finset.card_union_add_card_inter hfin0.toFinset hfin1.toFinset
      rw [← hfin0.toFinset_union hfin1 hfinU] at h
      omega
    rw [hcardB', hsplitC, hunivC]
    rw [Set.ncard_eq_toFinset_card _ hfinR] at hcardB'
    -- 目标经 hcardB'：(range).ncard = B0card + splitcard
    have hgoal : (Set.range ψ).ncard =
        (hfinU.toFinset).card + ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      rw [Set.ncard_eq_toFinset_card _ hfinR, hrangeCard, hB0C]
      have hle : ((hfin0.toFinset) ∩ (hfin1.toFinset)).card ≤
          (hfin0.toFinset).card + (hfin1.toFinset).card := by
        have hsub := Finset.card_le_card (s := hfin0.toFinset ∩ hfin1.toFinset)
          (t := hfin0.toFinset) (by intro x hx; simp at hx ⊢; exact hx.1)
        omega
      omega
    exact hgoal
  -- δ 分类：Nat.card splitCls = if 值。按 q0=(2r+d0)/m 与 m 奇偶四支。
  have hrp' : 2 * r + d0 < 2 * m := hrp
  set s0 : ℕ := (2 * r + d0) % m with hs0def
  set q0 : ℕ := (2 * r + d0) / m with hq0def
  have hs0lt : s0 < m := Nat.mod_lt _ hm
  have hdecomp : 2 * r + d0 = m * q0 + s0 := (Nat.div_add_mod (2 * r + d0) m).symm
  have hq01 : q0 = 0 ∨ q0 = 1 := by
    have h1 : q0 < 2 := (Nat.div_lt_iff_lt_mul hm).2 hrp'
    interval_cases q0
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hδ : Nat.card splitCls =
      (if m % 2 = 1 then
        (if 2 * r + d0 = (m - 1) / 2 then 0 else if 2 * r + d0 < m then 1 else 2)
       else
        (if 2 * r + d0 < m then 1 else 2)) := by
    have hM0 : 0 < M := by omega
    -- t 的两种模形态等价桥：qRS (m*2) 与 qRS (2*m)
    have ht_bridge : ∀ N : ℕ,
        (([] : List (Fin 2)) ∈ qRS M R (m * 2) (2 * r + d0) N) ↔
          (([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N) := by
      intro N
      have hswap : m * 2 = 2 * m := by ring
      rw [hswap]
    -- 成员类的刻画：Q∈splitCls ⟹ Q 含 t=1 代表（成员坐标由 tmem_coord 定）
    have hmem_coord : ∀ (Q : B0), Q ∈ splitCls →
        ∃ N, qRS M R m r N = Q.1 ∧ ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N ∧
          N % m = s0 := by
      intro Q hQ
      obtain ⟨N, N', hN, -, htN, -⟩ := hQ
      exact ⟨N, hN, (ht_bridge N).1 htN, by
        have htc := tmem_coord hm hM0 hR hrp' hs0lt hdecomp hq01 ((ht_bridge N).1 htN)
        exact htc.1⟩
    rcases hq01 with hq0z | hq0o
    · -- q0=0 支：2r+d0=s0<m。δ：odd 时 s0=h→0、否则 1；even 时 1。
      have hq0v : q0 = 0 := hq0z
      have hdecomp0 : 2 * r + d0 = s0 := by
        rw [hq0v] at hdecomp; simpa using hdecomp
      by_cases hmodd : m % 2 = 1
      · -- odd 支：s0=h 时 δ=0；s0≠h 时 δ=1（partner 同键）。
        have hodd1 : m % 2 = 1 := hmodd
        rw [if_pos hmodd]
        have hlt' : 2 * r + d0 < m := by rw [hdecomp0]; exact hs0lt
        rw [if_pos hlt']
        have hodd_eq : m = 2 * ((m - 1) / 2) + 1 := by omega
        -- 成员代表 xM
        obtain ⟨qM, hqMpos, hqM⟩ := exists_q_state M hM0 0 R (by norm_num) hR
        set xM : ℕ := s0 + m * qM with hxMdef
        have hxMmod : xM % m = s0 := by
          rw [hxMdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
        have hxMdiv : xM / m = qM := by
          rw [hxMdef, Nat.add_mul_div_left s0 qM hm, Nat.div_eq_of_lt hs0lt, zero_add]
        have hxMxs : xsOf M (xM / m) = (1, 0, R) := by rw [hxMdiv]; exact hqM
        have htM : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) xM :=
          t_of_fiber10 hm hM0 hR hrp' hdecomp0 hs0lt hxMmod hxMxs
        set QM : B0 := ⟨qRS M R m r xM, ⟨xM, rfl⟩⟩ with hQMdef
        -- oddKey 在 xM：(s0, eff, acc, 0) 形由层定；计算分量
        have hkeyM : oddKey M R m r s0 (1, 0, R) =
            (if s0 = (m - 1) / 2 then (s0, R, 0, 0)
             else if s0 = r ∧ (m - 1) / 2 < r then (s0, R, (if s0 = r ∧ R = R then 1 else 0), 0)
             else (s0, R, 0, 0)) := by
          unfold oddKey effCnt accBit
          by_cases hh : s0 = (m - 1) / 2
          · simp [hh]
          · by_cases hrh : s0 = r ∧ (m - 1) / 2 < r
            · simp [hh, hrh, Nat.mod_eq_of_lt hR]
            · simp [hh, hrh, Nat.mod_eq_of_lt hR]
        by_cases hsh : s0 = (m - 1) / 2
        · -- s0=h：δ=0，splitCls=∅
          rw [if_pos (by rw [hdecomp0]; exact hsh)]
          have hset0 : splitCls = (∅ : Set B0) := by
            ext Q
            constructor
            · intro hQ
              obtain ⟨N, N', hN, hN', htN, htN'⟩ := hQ
              have htN2 : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N :=
                (ht_bridge N).1 htN
              have htN'2 : ¬(([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N') := by
                intro hh
                exact htN' ((ht_bridge N').2 hh)
              -- N' 与 N 同商 ⟹ oddKey_necc：键同；N 键由 tmem_coord 三形算
              have hdecomp' : 2 * r + d0 = m * q0 + s0 := by rw [hq0z]; simpa using hdecomp0
              have htc := tmem_coord hm hM0 hR hrp' hs0lt hdecomp' (Or.inl hq0z) htN2
              have hkeyN : oddKey M R m r (N % m) (xsOf M (N / m)) =
                  oddKey M R m r s0 (1, 0, R) := by
                rcases htc.2 with ⟨-, ⟨hxsN, -⟩ | ⟨hxsN, hR0⟩⟩ | ⟨hq0oo, -⟩
                · rw [htc.1, hxsN]
                · rw [htc.1, hxsN, hR0]
                  simp [oddKey, hsh]
                · rw [hq0z] at hq0oo; omega
              have hsame : qRS M R m r N = qRS M R m r N' := by rw [hN, hN']
              have hkeyEq := oddKey_necc M R m r hM hR hodd1 hr N N' hsame
              rw [hkeyN] at hkeyEq
              -- N' 键 = (s0,R,0,0) 的 h 层键：N' 的 cnt/kmp 由键分量读出
              have hkeyN' : oddKey M R m r (N' % m) (xsOf M (N' / m)) =
                  oddKey M R m r s0 (1, 0, R) := hkeyEq.symm
              -- N' 层 = s0（键第一分量）
              have hlayer : N' % m = s0 := by
                have e := congrArg Prod.fst hkeyN'
                simp only [oddKey] at e
                split_ifs at e <;> omega
              -- N' 的 cnt/kmp：键的 2、3 分量（h 层形）给出
              have hcntkmp : (if (xsOf M (N' / m)).1 = 0 then 0 else (xsOf M (N' / m)).2.2) = R ∧
                  (if (xsOf M (N' / m)).1 = 0 then 0 else (xsOf M (N' / m)).2.1) = 0 := by
                have e2 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) hkeyN'
                have e3 := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) hkeyN'
                simp only [oddKey, hlayer, hsh] at e2 e3
                exact ⟨e2, e3⟩
              -- N' 在两纤维之一：cnt=R,kmp=0 的 started 态，或 U（须 R=0）
              have htN'1 : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N' := by
                by_cases hst : (xsOf M (N' / m)).1 = 0
                · have hxU : xsOf M (N' / m) = (0, 0, 0) := by
                    by_cases hq0 : N' / m = 0
                    · rw [hq0]; exact xsOf_zero M
                    · simp [xsOf, hq0] at hst
                  have hR0 : R = 0 := by
                    have h1 := hcntkmp.1
                    rw [if_pos hst] at h1
                    exact h1.symm
                  have htU := (t_of_fiberU hm hrp' hdecomp0 hs0lt hlayer hxU).2 hR0
                  exact htU
                · have hx10 : xsOf M (N' / m) = (1, 0, R) := by
                    have hst1 : (xsOf M (N' / m)).1 = 1 := by
                      have h2 : (xsOf M (N' / m)).1 < 2 := by
                        by_cases hq0 : N' / m = 0
                        · rw [hq0]; simp [xsOf]
                        · simp [xsOf, hq0]
                      omega
                    have hcnt : (xsOf M (N' / m)).2.2 = R := by
                      have h1 := hcntkmp.1
                      rw [if_neg hst] at h1
                      exact h1
                    have hkmp : (xsOf M (N' / m)).2.1 = 0 := by
                      have h1 := hcntkmp.2
                      rw [if_neg hst] at h1
                      exact h1
                    exact Prod.ext hst1 (Prod.ext hkmp hcnt)
                  exact t_of_fiber10 hm hM0 hR hrp' hdecomp0 hs0lt hlayer hx10
              exact absurd htN'1 htN'2
            · intro hQ
              simp at hQ
          rw [hset0]
          simp
        · -- s0≠h：δ=1，splitCls={QM}（partner 同键分裂 + 穷尽）
          have hnot_h : ¬(2 * r + d0 = (m - 1) / 2) := by
            rw [hdecomp0]; exact hsh
          rw [if_neg hnot_h]
          -- partner 参数：δ_β 支。h<s0 时 eff=cnt+kmp，partner cnt=R-1；
          -- s0<h（δ=0）时 partner cnt=R。
          set hh : ℕ := (m - 1) / 2 with hhdef
          set c : ℕ := if hh < s0 then (R + M - 1) % M else R with hcdef
          have hclt : c < M := by
            simp [hcdef]; split_ifs
            · exact Nat.mod_lt _ hM0
            · exact hR
          have hcR : (c + (if hh < s0 then 1 else 0)) % M = R := by
            by_cases hlt : hh < s0
            · simp only [hcdef, if_pos hlt, if_pos hlt]
              by_cases hR0 : R = 0
              · rw [hR0]
                have h1 : (0 + M - 1) % M = M - 1 := by
                  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
                rw [h1]
                have h2 : M - 1 + 1 = M := by omega
                rw [h2, Nat.mod_self]
              · have h1 : (R + M - 1) % M = R - 1 := by
                  rw [show R + M - 1 = (R - 1) + M by omega, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [h1]
                have h2 : R - 1 + 1 = R := by omega
                rw [h2]; exact Nat.mod_eq_of_lt hR
            · simp only [hcdef, if_neg hlt, if_neg hlt]
              simp [Nat.mod_eq_of_lt hR]
          -- partner 代表 xP，xs=(1,1,c)
          obtain ⟨qP, hqPpos, hqP⟩ := exists_q_state M hM0 1 c (by norm_num) hclt
          set xP : ℕ := s0 + m * qP with hxPdef
          have hxPmod : xP % m = s0 := by
            rw [hxPdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
          have hxPdiv : xP / m = qP := by
            rw [hxPdef, Nat.add_mul_div_left s0 qP hm, Nat.div_eq_of_lt hs0lt, zero_add]
          have hxPxs : xsOf M (xP / m) = (1, 1, c) := by rw [hxPdiv]; exact hqP
          -- eff 两侧同为 R
          have heffM : effCnt M m s0 (1, 0, R) = R := by
            unfold effCnt
            simp [Nat.mod_eq_of_lt hR]
          have heffP : effCnt M m s0 (1, 1, c) = R := by
            unfold effCnt
            by_cases hlt : hh < s0
            · have hlt' : (m - 1) / 2 < s0 := by rw [hhdef] at hlt; exact hlt
              simp only [if_pos hlt']
              have h1 : (c + 1 * 1) % M = R := by
                have h2 : c + 1 * 1 = c + 1 := by ring
                rw [h2]
                have h3 := hcR
                rw [if_pos hlt] at h3
                exact h3
              simpa using h1
            · have hlt' : ¬((m - 1) / 2 < s0) := by
                rw [← hhdef]; exact hlt
              simp only [if_neg hlt']
              have h1 : c = R := by simp [hcdef, hlt]
              rw [h1]
              simp [Nat.mod_eq_of_lt hR]
          -- accbit 两侧：s0≠r 时同为 0（s0>h 支由 s0≠r 论证；s0<h 支非 rh 支键第3分量恒 0 不用 accbit）
          have hkeyMP : oddKey M R m r s0 (1, 1, c) = oddKey M R m r s0 (1, 0, R) := by
            by_cases hrh : s0 = r ∧ hh < r
            · -- rh 支不可达：s0=r 与 s0=2r+d0 给 r=0,d0=0，与 hh<r 矛盾。
              exfalso
              have hs0eq : s0 = 2 * r + d0 := hdecomp0.symm
              rw [hrh.1] at hs0eq
              omega
            · unfold oddKey
              rw [if_neg hsh, if_neg hrh, if_neg hsh, if_neg hrh, heffM, heffP]
          have hsameMP : qRS M R m r xM = qRS M R m r xP := by
            apply oddKey_suff M R m r hM hR hodd1 hr xM xP
            rw [hxMmod, hxMxs, hxPmod, hxPxs]
            exact hkeyMP.symm
          have htP : ¬(([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) xP) :=
            t_not_of_odd hm hrp' hdecomp0 hs0lt hxPmod (by
              have h2 : (xsOf M (xP / m)).2.1 = 1 := by rw [hxPxs]
              by_cases hq0 : xP / m = 0
              · rw [hq0] at h2; simp [xsOf] at h2
              · have hx : (xsOf M (xP / m)).2.1 = (xP / m) % 2 := by simp [xsOf, hq0]
                rw [hx] at h2; exact h2)
          have hQM : QM ∈ splitCls :=
            ⟨xM, xP, rfl, hsameMP.symm, (ht_bridge xM).2 htM, fun h => htP ((ht_bridge xP).1 h)⟩
          have hset1 : splitCls = ({QM} : Set B0) := by
            ext Q
            constructor
            · intro hQ
              obtain ⟨N, -, hN, -, htN, -⟩ := hQ
              have htN2 : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N :=
                (ht_bridge N).1 htN
              have hdecomp' : 2 * r + d0 = m * q0 + s0 := by rw [hq0z]; simpa using hdecomp0
              have htc := tmem_coord hm hM0 hR hrp' hs0lt hdecomp' (Or.inl hq0z) htN2
              simp only [Set.mem_singleton_iff]
              apply Subtype.ext
              show Q.1 = qRS M R m r xM
              rw [← hN]
              have hkeyN : oddKey M R m r (N % m) (xsOf M (N / m)) =
                  oddKey M R m r s0 (1, 0, R) := by
                rcases htc.2 with ⟨-, ⟨hxsN, -⟩ | ⟨hxsN, hR0⟩⟩ | ⟨hq0oo, -⟩
                · rw [htc.1, hxsN]
                · rw [htc.1, hxsN, hR0]
                  unfold oddKey effCnt accBit
                  simp [hsh]
                · rw [hq0z] at hq0oo; omega
              have hkeyxM : oddKey M R m r (xM % m) (xsOf M (xM / m)) =
                  oddKey M R m r s0 (1, 0, R) := by rw [hxMmod, hxMxs]
              exact oddKey_suff M R m r hM hR hodd1 hr N xM (hkeyN.trans hkeyxM.symm)
            · intro hQQ
              rw [hQQ]
              exact hQM
          rw [hset1]
          simp [Set.ncard_singleton]
      · -- even 支：δ=1，唯一分裂类 = 成员类 (s0,(1,0,R))
        have hmeven : m % 2 = 0 := by omega
        rw [if_neg hmodd]
        have hlt' : 2 * r + d0 < m := by rw [hdecomp0]; exact hs0lt
        rw [if_pos hlt']
        -- partner 参数 c：2s0<m 时 R，2s0≥m 时 (R+M-1)%M
        set c : ℕ := if 2 * s0 < m then R else (R + M - 1) % M with hcdef
        have hclt : c < M := by
          simp [hcdef]; split_ifs
          · exact hR
          · exact Nat.mod_lt _ hM0
        have hc_eq : (2 * s0 < m → c = R) ∧ (m ≤ 2 * s0 → (c + 1) % M = R) := by
          constructor
          · intro hlt
            simp [hcdef, hlt]
          · intro hge
            have hnot : ¬(2 * s0 < m) := by omega
            simp only [hcdef, if_neg hnot]
            by_cases hR0 : R = 0
            · rw [hR0]
              have h1 : (0 + M - 1) % M = M - 1 := by
                rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
              rw [h1]
              have h2 : M - 1 + 1 = M := by omega
              rw [h2, Nat.mod_self]
            · have h1 : (R + M - 1) % M = R - 1 := by
                rw [show R + M - 1 = (R - 1) + M by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1]
              have h2 : R - 1 + 1 = R := by omega
              rw [h2]; exact Nat.mod_eq_of_lt hR
        have hacc : s0 = r → (R = R ↔ c = R) := by
          intro hsr
          by_cases hlt : 2 * s0 < m
          · rw [hc_eq.1 hlt]
          · have hge : m ≤ 2 * s0 := by omega
            have hcm : (c + 1) % M = R := hc_eq.2 hge
            have hs0r : s0 = r := hsr
            have hrp0 : 2 * r + d0 = s0 := hdecomp0
            have hcontra : s0 ≠ r := by
              intro hsreq
              have h1 : s0 = 2 * r + d0 := hrp0.symm
              rw [← hsreq] at h1
              omega
            exact absurd hsr hcontra
        -- 代表：xM（成员，xs=(1,0,R)）、xP（partner，xs=(1,1,c)）
        obtain ⟨qM, hqMpos, hqM⟩ := exists_q_state M hM0 0 R (by norm_num) hR
        obtain ⟨qP, hqPpos, hqP⟩ := exists_q_state M hM0 1 c (by norm_num) hclt
        set xM : ℕ := s0 + m * qM with hxMdef
        set xP : ℕ := s0 + m * qP with hxPdef
        have hxMmod : xM % m = s0 := by
          rw [hxMdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
        have hxPmod : xP % m = s0 := by
          rw [hxPdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
        have hxMdiv : xM / m = qM := by
          rw [hxMdef, Nat.add_mul_div_left s0 qM hm, Nat.div_eq_of_lt hs0lt, zero_add]
        have hxPdiv : xP / m = qP := by
          rw [hxPdef, Nat.add_mul_div_left s0 qP hm, Nat.div_eq_of_lt hs0lt, zero_add]
        have hxPxs : xsOf M (xP / m) = (1, 1, c) := by rw [hxPdiv]; exact hqP
        have hxMxs : xsOf M (xM / m) = (1, 0, R) := by rw [hxMdiv]; exact hqM
        have heqMP : qRS M R m r xM = qRS M R m r xP :=
          qRS_even_partner_eq hm hM hr hmeven hs0lt hc_eq hR hclt hxMmod hxPmod hxMxs hxPxs hacc
        have htM : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) xM :=
          t_of_fiber10 hm hM0 hR hrp' hdecomp0 hs0lt hxMmod hxMxs
        have htP : ¬(([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) xP) :=
          t_not_of_odd hm hrp' hdecomp0 hs0lt hxPmod (by
            have h2 : (xsOf M (xP / m)).2.1 = 1 := by rw [hxPxs]
            by_cases hq0 : xP / m = 0
            · rw [hq0] at h2; simp [xsOf] at h2
            · have hx : (xsOf M (xP / m)).2.1 = (xP / m) % 2 := by simp [xsOf, hq0]
              rw [hx] at h2; exact h2)
        set QM : B0 := ⟨qRS M R m r xM, ⟨xM, rfl⟩⟩ with hQMdef
        have hQM : QM ∈ splitCls :=
          ⟨xM, xP, rfl, heqMP.symm, (ht_bridge xM).2 htM, fun h => htP ((ht_bridge xP).1 h)⟩
        have hset : splitCls = ({QM} : Set B0) := by
          ext Q
          constructor
          · intro hQ
            obtain ⟨N, -, hN, -, htN, -⟩ := hQ
            have htN2 : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N := (ht_bridge N).1 htN
            have hdecomp' : 2 * r + d0 = m * q0 + s0 := by rw [hq0z]; simpa using hdecomp0
            have htc := tmem_coord hm hM0 hR hrp' hs0lt hdecomp' (Or.inl hq0z) htN2
            simp only [Set.mem_singleton_iff]
            apply Subtype.ext
            show Q.1 = qRS M R m r xM
            rw [← hN]
            rcases htc.2 with ⟨hq0zz, hsub⟩ | ⟨hq0oo, -⟩
            · rcases hsub with ⟨hxsN, -⟩ | ⟨hxsN, hR0⟩
              · apply qRS_det M R m r N xM hm hr
                show coord M m N = coord M m xM
                unfold coord
                rw [htc.1, hxsN, hxMmod, hxMxs]
              · have hR0' : R = 0 := hR0
                have hxMxs0 : xsOf M (xM / m) = (1, 0, 0) := by rw [hxMxs, hR0']
                have hNval : N = s0 := by
                  have hdiv0 : N / m = 0 := by
                    by_contra hne
                    have hx : (xsOf M (N / m)).1 = 1 := by simp [xsOf, hne]
                    rw [hxsN] at hx; simp at hx
                  have hd := Nat.div_add_mod N m
                  rw [hdiv0, htc.1] at hd
                  simp at hd
                  omega
                obtain ⟨q0v, hq0vpos, hq0vxs⟩ := exists_q_state M hM0 0 0 (by norm_num) hM0
                have hUe : qRS M R m r s0 = qRS M R m r (s0 + m * q0v) :=
                  qRS_U_eq hm hM0 hs0lt q0v hq0vpos hq0vxs
                have hdet2 : qRS M R m r (s0 + m * q0v) = qRS M R m r xM := by
                  apply qRS_det M R m r _ xM hm hr
                  have hmod2 : (s0 + m * q0v) % m = s0 := by
                    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
                  have hdiv2 : (s0 + m * q0v) / m = q0v := by
                    rw [Nat.add_mul_div_left s0 q0v hm, Nat.div_eq_of_lt hs0lt, zero_add]
                  show coord M m (s0 + m * q0v) = coord M m xM
                  unfold coord
                  rw [hmod2, hdiv2, hq0vxs, hxMmod, hxMxs0]
                rw [hNval, hUe, hdet2]
            · exfalso
              rw [hq0z] at hq0oo
              omega
          · intro hQQ
            rw [hQQ]
            exact hQM
        rw [hset]
        simp [Set.ncard_singleton]
    · -- q0=1 支：δ=2（odd/even 同一计数结论）
      have hq0v : q0 = 1 := hq0o
      have hdecomp1 : 2 * r + d0 = m + s0 := by rw [hq0v] at hdecomp; simpa using hdecomp
      have hrp2 : 2 * r + d0 < 2 * m := hrp'
      have hcard2 : Nat.card splitCls = 2 := by
        have hdecomp1' : 2 * r + d0 = m + s0 := hdecomp1
        obtain ⟨NA1, NA2, hAmod1, hAmod2, hAxs1, hAxs2, hAt⟩ :=
          fiber11_split hm hM hR hrp2 hdecomp1' hs0lt (show R = R ∨ R = (R + 1) % M from Or.inl rfl)
        obtain ⟨NB1, NB2, hBmod1, hBmod2, hBxs1, hBxs2, hBt⟩ :=
          fiber11_split hm hM hR hrp2 hdecomp1' hs0lt (show (R + 1) % M = R ∨ (R + 1) % M = (R + 1) % M from Or.inr rfl)
        obtain ⟨xA, hxAmod, hxAxs, hxAt⟩ : ∃ x, x % m = s0 ∧ xsOf M (x / m) = (1, 1, R) ∧
            ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) x := by
          rcases hAt with ⟨ht1, -⟩ | ⟨ht2, -⟩
          · exact ⟨NA1, hAmod1, hAxs1, ht1⟩
          · exact ⟨NA2, hAmod2, hAxs2, ht2⟩
        obtain ⟨xB, hxBmod, hxBxs, hxBt⟩ : ∃ x, x % m = s0 ∧ xsOf M (x / m) = (1, 1, (R + 1) % M) ∧
            ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) x := by
          rcases hBt with ⟨ht1, -⟩ | ⟨ht2, -⟩
          · exact ⟨NB1, hBmod1, hBxs1, ht1⟩
          · exact ⟨NB2, hBmod2, hBxs2, ht2⟩
        have hdet11 : ∀ (c N x : ℕ), N % m = s0 → xsOf M (N / m) = (1, 1, c) →
            x % m = s0 → xsOf M (x / m) = (1, 1, c) →
            qRS M R m r N = qRS M R m r x := by
          intro c N x hNm hNxs hxm hxxs
          apply qRS_det M R m r N x hm hr
          simp [coord, hNm, hNxs, hxm, hxxs]
        set QA : B0 := ⟨qRS M R m r xA, ⟨xA, rfl⟩⟩ with hQAdef
        set QB : B0 := ⟨qRS M R m r xB, ⟨xB, rfl⟩⟩ with hQBdef
        have hQA : QA ∈ splitCls := by
          rcases hAt with ⟨ht1, ht2⟩ | ⟨ht2, ht1⟩
          · exact ⟨NA1, NA2, hdet11 R NA1 xA hAmod1 hAxs1 hxAmod hxAxs,
              hdet11 R NA2 xA hAmod2 hAxs2 hxAmod hxAxs,
              (ht_bridge NA1).2 ht1, fun h => ht2 ((ht_bridge NA2).1 h)⟩
          · exact ⟨NA2, NA1, hdet11 R NA2 xA hAmod2 hAxs2 hxAmod hxAxs,
              hdet11 R NA1 xA hAmod1 hAxs1 hxAmod hxAxs,
              (ht_bridge NA2).2 ht2, fun h => ht1 ((ht_bridge NA1).1 h)⟩
        have hQB : QB ∈ splitCls := by
          rcases hBt with ⟨ht1, ht2⟩ | ⟨ht2, ht1⟩
          · exact ⟨NB1, NB2, hdet11 ((R + 1) % M) NB1 xB hBmod1 hBxs1 hxBmod hxBxs,
              hdet11 ((R + 1) % M) NB2 xB hBmod2 hBxs2 hxBmod hxBxs,
              (ht_bridge NB1).2 ht1, fun h => ht2 ((ht_bridge NB2).1 h)⟩
          · exact ⟨NB2, NB1, hdet11 ((R + 1) % M) NB2 xB hBmod2 hBxs2 hxBmod hxBxs,
              hdet11 ((R + 1) % M) NB1 xB hBmod1 hBxs1 hxBmod hxBxs,
              (ht_bridge NB2).2 ht2, fun h => ht1 ((ht_bridge NB1).1 h)⟩
        have hne : QA ≠ QB := by
          intro hEqAB
          have hval : qRS M R m r xA = qRS M R m r xB := congrArg Subtype.val hEqAB
          exact qRS_ne_of_cnt_succ hm hM hR hr hs0lt hR hxAmod hxBmod hxAxs hxBxs hval
        have hset : splitCls = ({QA, QB} : Set B0) := by
          ext Q
          constructor
          · intro hQ
            obtain ⟨N, -, hN, -, htN, -⟩ := hQ
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            have htN2 : ([] : List (Fin 2)) ∈ qRS M R (2 * m) (2 * r + d0) N := (ht_bridge N).1 htN
            have hdecomp' : 2 * r + d0 = m * q0 + s0 := by
              rw [hq0o]; simpa using hdecomp1
            have htc := tmem_coord hm hM0 hR hrp' hs0lt hdecomp' (Or.inr hq0o) htN2
            rcases htc.2 with ⟨hq0z, -⟩ | ⟨-, b, hb1, hbxs⟩
            · rw [hq0o] at hq0z; omega
            · interval_cases b
              · left
                apply Subtype.ext
                have hNxs : xsOf M (N / m) = (1, 1, R) := by
                  rw [hbxs]; simp [Nat.mod_eq_of_lt hR]
                show Q.1 = qRS M R m r xA
                rw [← hN]
                exact hdet11 R N xA htc.1 hNxs hxAmod hxAxs
              · right
                apply Subtype.ext
                show Q.1 = qRS M R m r xB
                rw [← hN]
                exact hdet11 ((R + 1) % M) N xB htc.1 hbxs hxBmod hxBxs
          · rintro (rfl | rfl)
            · exact hQA
            · exact hQB
        rw [hset]
        exact Set.ncard_pair hne
      by_cases hmodd : m % 2 = 1
      · rw [if_pos hmodd]
        have hnot_h : ¬(2 * r + d0 = (m - 1) / 2) := by
          rw [hdecomp1]
          have h1 : m ≤ 2 * r + d0 := by omega
          have h2 : (m - 1) / 2 < m := by omega
          omega
        rw [if_neg hnot_h]
        have hnot_lt : ¬(2 * r + d0 < m) := by omega
        rw [if_neg hnot_lt]
        exact hcard2
      · have hmodev : ¬(m % 2 = 1) := hmodd
        rw [if_neg hmodev]
        have hnot_lt : ¬(2 * r + d0 < m) := by omega
        rw [if_neg hnot_lt]
        exact hcard2
  rw [hcard, hδ]

end RS
