import Proofs.GroupSC_Iter

/-!
# r28 B 组：cor:gD(c) 联合计数（冻结陈述，仿单计数推论模板组装）

- `phiJ` 为 `phiInd` 对写，`LJ_eq_LG` 用分量求和桥接到 `LG`；
- `Hgen_phiJ = ⊤`：两个生成元 `(1, 0)`、`（0, 1)` 由 `phiJ c1`、`phiJ c2` 给出；
- 对齐公式套 `sc_LG_singleton`（基数 `Nat.card (ZMod M1 × ZMod M2) = M1 * M2`），
  乘底步套 `sc_LG_mul_base`（`tCnt = 1` 仿 `sc_mul_base_of_group`）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

/-- 联合计数的权：`φ_J(a) = (phiInd M1 c1 a, phiInd M2 c2 a)`
（论文 L693：`φ(c1) = (1,0)`、`φ(c2) = (0,1)`，其余数字映到 `(0,0)`；
在 `c1 ≠ c2` 时与该逐点定义一致）。 -/
def phiJ (M1 M2 c1 c2 : ℕ) : ℕ → ZMod M1 × ZMod M2 :=
  fun a => (phiInd M1 c1 a, phiInd M2 c2 a)

/-- 联合计数语言的计数集（论文 `cor:gD(c)`，L440）：
`n` 的 `b` 进制表示中数字 `c1` 出现次数 `≡ R1 [MOD M1]`
且数字 `c2` 出现次数 `≡ R2 [MOD M2]`。
（单计数版为 `EJC28P12.X`，此处写 `% M = R % M` 是因为论文 (c)
不要求 `R < M`，同余对任意 `R` 都成立。） -/
def XJ (b c1 c2 M1 M2 R1 R2 : ℕ) : Set ℕ :=
  {n | (Nat.digits b n).count c1 % M1 = R1 % M1 ∧
        (Nat.digits b n).count c2 % M2 = R2 % M2}

/-- 联合计数的词集 `{w : val_b(w) ∈ m * XJ + r}`，
与单计数的 `EJC28P12.L` 同形。 -/
def LJ (b c1 c2 M1 M2 R1 R2 m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XJ b c1 c2 M1 M2 R1 R2, val b w = m * n + r}

/-- 分量求和：`phiJ` 的列表和等于两个 `phiInd` 和的对（由 `sum_phiInd` 得计数铸入）。 -/
lemma sum_phiJ (M1 M2 c1 c2 : ℕ) (l : List ℕ) :
    (l.map (phiJ M1 M2 c1 c2)).sum =
      ((((l.count c1 : ℕ) : ZMod M1), ((l.count c2 : ℕ) : ZMod M2))) := by
  induction l with
  | nil => apply Prod.ext <;> simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h1 : a = c1 <;> by_cases h2 : a = c2 <;>
      simp [phiJ, phiInd, h1, h2, List.count_cons, add_comm]

/-- 接口：`LJ` 即 `G = ZMod M1 × ZMod M2`、`φ = phiJ`、单点目标在
`((R1 : ZMod M1), (R2 : ZMod M2))` 的 `LG`。 -/
lemma LJ_eq_LG (b c1 c2 M1 M2 R1 R2 m r : ℕ) :
    LJ b c1 c2 M1 M2 R1 R2 m r =
      LG b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))} m r := by
  ext w
  have key : ∀ n, n ∈ XJ b c1 c2 M1 M2 R1 R2 ↔
      n ∈ XG b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))} := by
    intro n
    simp only [XJ, XG, Set.mem_setOf_eq, Set.mem_singleton_iff, Phi]
    rw [sum_phiJ]
    simp [Prod.mk.injEq, ZMod.natCast_eq_natCast_iff']
  simp only [LJ, LG, Set.mem_setOf_eq]
  exact exists_congr fun n => by rw [key n]

/-- 接口：`c1, c2 < b`、`c1 ≠ c2` 时 `(1, 0)`、`（0, 1)` 均在 `Hgen` 中，故 `H = ⊤`。 -/
lemma Hgen_phiJ (b c1 c2 M1 M2 : ℕ) (hc1b : c1 < b) (hc2b : c2 < b)
    (hcc : c1 ≠ c2) :
    Hgen b (phiJ M1 M2 c1 c2) = ⊤ := by
  have hcc' : c2 ≠ c1 := Ne.symm hcc
  have h10 : (1, 0) ∈ Hgen b (phiJ M1 M2 c1 c2) :=
    AddSubgroup.subset_closure ⟨c1, hc1b, by simp [phiJ, phiInd, hcc]⟩
  have h01 : (0, 1) ∈ Hgen b (phiJ M1 M2 c1 c2) :=
    AddSubgroup.subset_closure ⟨c2, hc2b, by simp [phiJ, phiInd, hcc']⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨x1, x2⟩ := x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x1
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x2
  have hx : ((n : ZMod M1), (m : ZMod M2)) =
      n • ((1 : ZMod M1), (0 : ZMod M2)) + m • ((0 : ZMod M1), (1 : ZMod M2)) := by
    apply Prod.ext <;> simp
  rw [hx]
  exact add_mem (AddSubgroup.zsmul_mem _ h10 n) (AddSubgroup.zsmul_mem _ h01 m)

/-- 联合计数对齐公式（论文 `cor:gD(c)`，L440；公共前提 L425：
`k ≥ 1`、`gcd(k, b) = 1`、`m = k * b^z`、`r < m`）：
`sc_b(mX + r) = M1 * M2 * k + z`。 -/
theorem sc_joint_of_group (b c1 c2 M1 M2 R1 R2 k z r : ℕ)
    (hb : 2 ≤ b) (hc1 : 0 < c1) (hc1b : c1 < b)
    (hc2 : 0 < c2) (hc2b : c2 < b) (hcc : c1 ≠ c2)
    (hM1 : 2 ≤ M1) (hM2 : 2 ≤ M2)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ z) :
    sc (LJ b c1 c2 M1 M2 R1 R2 (k * b ^ z) r) = M1 * M2 * k + z := by
  haveI : NeZero M1 := ⟨by omega⟩
  haveI : NeZero M2 := ⟨by omega⟩
  have hφ0 : phiJ M1 M2 c1 c2 0 = 0 := by
    apply Prod.ext <;>
      simp [phiJ, phiInd, show (0 : ℕ) ≠ c1 by omega, show (0 : ℕ) ≠ c2 by omega]
  have hH := Hgen_phiJ b c1 c2 M1 M2 hc1b hc2b hcc
  have hs : ((R1 : ZMod M1), (R2 : ZMod M2)) ∈ Hgen b (phiJ M1 M2 c1 c2) := by
    rw [hH]; trivial
  rw [LJ_eq_LG b c1 c2 M1 M2 R1 R2 (k * b ^ z) r,
    sc_LG_singleton b (phiJ M1 M2 c1 c2) ((R1 : ZMod M1), (R2 : ZMod M2)) k z r
      hb hφ0 hk hkb hr hs, hH]
  simp [Nat.card_prod, Nat.card_zmod, mul_assoc]

/-- 联合计数乘底步（论文 `cor:gD(c)`，L440「the multiplier step
adds 1」；写法同单计数版 `sc_mul_base_of_group`）：
`sc_b(mbX + (br + d0)) = sc_b(mX + r) + 1`。 -/
theorem sc_joint_mul_base_of_group (b c1 c2 M1 M2 R1 R2 m r d0 : ℕ)
    (hb : 2 ≤ b) (hc1 : 0 < c1) (hc1b : c1 < b)
    (hc2 : 0 < c2) (hc2b : c2 < b) (hcc : c1 ≠ c2)
    (hM1 : 2 ≤ M1) (hM2 : 2 ≤ M2)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LJ b c1 c2 M1 M2 R1 R2 (m * b) (b * r + d0)) =
      sc (LJ b c1 c2 M1 M2 R1 R2 m r) + 1 := by
  haveI : NeZero M1 := ⟨by omega⟩
  haveI : NeZero M2 := ⟨by omega⟩
  have hφ0 : phiJ M1 M2 c1 c2 0 = 0 := by
    apply Prod.ext <;>
      simp [phiJ, phiInd, show (0 : ℕ) ≠ c1 by omega, show (0 : ℕ) ≠ c2 by omega]
  have hH : Hgen b (phiJ M1 M2 c1 c2) = ⊤ := Hgen_phiJ b c1 c2 M1 M2 hc1b hc2b hcc
  have hU : Utar b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))} =
      {((R1 : ZMod M1), (R2 : ZMod M2))} := by
    unfold Utar
    rw [hH]
    simp
  have hK : Kstab b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))} = ⊥ := by
    ext h
    rw [mem_Kstab_iff, AddSubgroup.mem_bot]
    constructor
    · intro hh
      have hRmem : ((R1 : ZMod M1), (R2 : ZMod M2)) ∈
          Utar b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))} := by
        rw [hU]; exact Set.mem_singleton _
      have hmem := (hh.2 ((R1 : ZMod M1), (R2 : ZMod M2))).2 hRmem
      rw [hU, Set.mem_singleton_iff] at hmem
      have h0 : h + ((R1 : ZMod M1), (R2 : ZMod M2)) =
          0 + ((R1 : ZMod M1), (R2 : ZMod M2)) := by rw [hmem]; simp
      exact add_right_cancel h0
    · intro hh
      rw [hh]
      exact ⟨zero_mem _, fun g => by simp⟩
  have ht : tCnt b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))} = 1 := by
    refine (tCnt_eq_one_iff b (phiJ M1 M2 c1 c2)
      {((R1 : ZMod M1), (R2 : ZMod M2))}).2 ⟨((R1 : ZMod M1), (R2 : ZMod M2)), ?_⟩
    rw [hU, hK]
    ext x
    simp
  rw [LJ_eq_LG b c1 c2 M1 M2 R1 R2 (m * b) (b * r + d0),
    LJ_eq_LG b c1 c2 M1 M2 R1 R2 m r]
  have h := sc_LG_mul_base b (phiJ M1 M2 c1 c2) {((R1 : ZMod M1), (R2 : ZMod M2))}
    m r d0 hb hφ0 hm hr hd0
  rwa [ht] at h

end GroupSC
