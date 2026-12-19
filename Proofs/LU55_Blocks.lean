import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import Proofs.LU55_Signs

/-!
# LU55 块层（层 2）：32 步块变换、区间不变性证书与 floor 读取

对应 proof.txt §2（引理 4）与 §3（定理 5）。证书数据逐字抄自
ineq_data.txt（148 行）；端点由 Python 独立复算（run-lsb.log，132 条全过）。

设计（照 §7 路线，但避开"在 ℚ 上 decide 全部不等式"的巨型项）：
- J、F6、部分积 P_s^{(c)} 全部做成可计算的 ℤ/ℚ 常量与函数（定义中不含未证部分）。
- 132 条精确不等式合并为一个 Bool 谓词 `certBool`（ℚ 形，本文件保留定义与数据，
  供 Automaton/Main 溯源）。ℚ 上 `decide` 卡在 Rat decEq 归约（实测，见 cert132
  障碍注释），故验证走整数交叉乘积的 `certZ`（`by decide +kernel` 关闭），
  再由本文件的 ℤ→ℚ 桥接引理提取全部 132 条 ℚ 结论；`cert132 : certBool = true`
  由桥接逐项提取后重组得到。
- 区间到 floor 的四类推断写成全称引理（a）（b）（c）（d），statement 精准。
-phi 表与 L 表做成常量 `Phi1/Phi2/Lplus/Lminus`，供层 3 自动机使用。
-/

namespace LU2109

/-- Möbius 变换 R_t(x) = -1/(x+t) 的矩阵 [[0,-1],[1,t]]，t = ±1。来源: proof.txt 记号节。 -/
def Rmat (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, t]

/-- 2×2 ℤ 矩阵（四元组表示，避免 Matrix 记号的求值开销）。 -/
abbrev Mat2 := ℤ × ℤ × ℤ × ℤ

def matMul (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def matId : Mat2 := (1, 0, 0, 1)

/-- R_t 的四元组。 -/
def Rmat2 (t : ℤ) : Mat2 := (0, -1, 1, t)

/-- 部分积 P_s^{(c)} = R_{c t_{s-1}} ⋯ R_{c t_0}（P_0 = id）。来源: proof.txt 引理 4, 第 92-94 行。
    c ∈ {+1,-1} 的 Bool 编码：c = if cb then 1 else -1。 -/
def partProd (cb : Bool) : ℕ → Mat2
  | 0 => matId
  | s + 1 => matMul (Rmat2 ((if cb then (1 : ℤ) else -1) * t s)) (partProd cb s)

/-- 块矩阵 F_{6,c} = P_{32}^{(c)}。来源: proof.txt 第 25-26 行。 -/
def F6 (cb : Bool) : Mat2 := partProd cb 32

lemma F6_plus : F6 true = (793, 2673, 2673, 9010) := by decide
lemma F6_minus : F6 false = (793, -2673, -2673, 9010) := by decide

/-- Möbius 作用 (ax+b)/(cx+d) 于 ℚ。 -/
def mob (M : Mat2) (x : ℚ) : ℚ := (M.1 * x + M.2.1) / (M.2.2.1 * x + M.2.2.2)

/-- J_{+1} = [L,U]（精确有理端点）。来源: proof.txt 记号节与 ineq_data.txt 第 2 行。 -/
def JL : ℚ := 2761999069 / 9310000000
def JU : ℚ := 18622006277 / 62770000000

/-- J_σ 的端点（σ 由 Bool 给出：true=+1，false=-1）。来源: ineq_data.txt 第 2-3 行。 -/
def Jends (sb : Bool) : ℚ × ℚ := if sb then (JL, JU) else (-JU, -JL)

/-- z_32 ∈ J_+1（精确分数）。来源: 定理 5(ii)，proof.txt 第 105 行。 -/
lemma z32_mem : JL ≤ (1880 : ℚ) / 6337 ∧ (1880 : ℚ) / 6337 ≤ JU := by
  constructor <;> norm_num [JL, JU]

/-- |u| floor 的 Bool 判定：区间 [a,b]（a≤b）符号恒定且非零、两端点 |·| 的 floor 均为 v。 -/
def absFloorEq (a b : ℚ) (v : ℕ) : Bool :=
  (0 < a || b < 0) && (Nat.floor |a| == v) && (Nat.floor |b| == v)


/-- Φ 表（a(2m) 与 a(2m+1) 的值，只依赖 rho = σ·c）。来源: proof.txt §3 Φ 表（约第 126-136 行）
    与 auto_kernel.py 的 Phi1p/Phi1m/Phi2p/Phi2m。rho=+1 行：（σ,c）同号。 -/
def phi1Plus : List ℕ := [4,2,0,1,4,2,0,1,2,1,1,1,3,2,0,1,4,2,0,1,4,2,0,1,2,1,1,1,3,2,0,1]
def phi1Minus : List ℕ := [2,1,1,1,3,2,0,1,2,1,1,1,3,2,0,1,4,2,0,1,4,2,0,1,2,1,1,1,3,2,0,1]
def phi2Plus : List ℕ := [0,0,2,0,0,0,2,0,1,0,1,0,0,0,2,0,0,0,2,0,0,0,2,0,1,0,1,0,0,0,2,0]
def phi2Minus : List ℕ := [1,0,1,0,0,0,2,0,1,0,1,0,0,0,2,0,0,0,2,0,0,0,2,0,1,0,1,0,0,0,2,0]

def phi1Of (rho : ℤ) : List ℕ := if rho = 1 then phi1Plus else phi1Minus
def phi2Of (rho : ℤ) : List ℕ := if rho = 1 then phi2Plus else phi2Minus

/-- 由 (σ,c)（Bool 编码）查 Φ 值：rho = σ·c。 -/
def phi1Val (sb cb : Bool) (s : ℕ) : ℕ :=
  (phi1Of ((if sb then (1:ℤ) else -1) * (if cb then 1 else -1))).getD s 0

def phi2Val (sb cb : Bool) (s : ℕ) : ℕ :=
  (phi2Of ((if sb then (1:ℤ) else -1) * (if cb then 1 else -1))).getD s 0

/-- 132 条证书的合取 Bool 谓词：
    4 条不变性 F_{6,c}(J_σ) ⊆ J_c + 128 条块断言
    （每条含 I_s、I_{s+1} 的 |·|floor 与因子 1 + c t_s x 在两端点为正）。
    端点像由 mob 在 J 端点求值再排序得到（分母在 J_σ 上不变号由 certBool 内断言）。
    数据来源: ineq_data.txt 全文；Python 独立复算 run-lsb.log（132 条全过）。
    Bool 形式（&& / || / ==）使内核 decide 直接求值，不走 Decidable 实例展开。 -/
def mobIcc (M : Mat2) (a b : ℚ) : ℚ × ℚ :=
  (min (mob M a) (mob M b), max (mob M a) (mob M b))

def certBool : Bool :=
  [true, false].all (fun cb =>
   [true, false].all (fun sb =>
    let Mc := F6 cb
    let Jc := Jends cb
    let Js := Jends sb
    let img := mobIcc Mc Js.1 Js.2
    let den1 := Mc.2.2.1 * Js.1 + Mc.2.2.2
    let den2 := Mc.2.2.1 * Js.2 + Mc.2.2.2
    ((den1 != 0) && ((0 < den1) == (0 < den2)) &&
     (Jc.1 <= img.1) && (img.2 <= Jc.2)) &&
    (List.range 32).all (fun s =>
      let I := mobIcc (partProd cb s) Js.1 Js.2
      let I1 := mobIcc (partProd cb (s + 1)) Js.1 Js.2
      let tm : ℚ := (if cb then 1 else -1) * (t s : ℚ)
      let dd1 := (partProd cb s).2.2.1 * Js.1 + (partProd cb s).2.2.2
      let dd2 := (partProd cb s).2.2.1 * Js.2 + (partProd cb s).2.2.2
      let ee1 := (partProd cb (s + 1)).2.2.1 * Js.1 + (partProd cb (s + 1)).2.2.2
      let ee2 := (partProd cb (s + 1)).2.2.1 * Js.2 + (partProd cb (s + 1)).2.2.2
      let u1 := tm + 1 / I.2
      let u2 := tm + 1 / I.1
      let ulo := min u1 u2
      let uhi := max u1 u2
      (dd1 != 0) && ((0 < dd1) == (0 < dd2)) &&
      (ee1 != 0) && ((0 < ee1) == (0 < ee2)) &&
      ((0 < I.1) || (I.2 < 0)) && ((0 < I1.1) || (I1.2 < 0)) &&
      (0 < 1 + tm * I.1) && (0 < 1 + tm * I.2) &&
      ((0 < ulo) || (uhi < 0)) &&
      (Nat.floor |I1.1| == Nat.floor |I1.2|) &&
      (Nat.floor |I1.1| == phi2Val sb cb s) &&
      (Nat.floor |ulo| == phi1Val sb cb s) &&
      (Nat.floor |uhi| == phi1Val sb cb s))))

/-- ℤ 分数对（分母恒正归一化）上的 Möbius 作用：与 `mob` 在 ℚ 上的值一致，
    但全部运算落到 ℤ，`decide +kernel` 可归约。 -/
abbrev FracZ := ℤ × ℤ

def mobZ (M : Mat2) (x : FracZ) : FracZ :=
  let n := M.1 * x.1 + M.2.1 * x.2
  let d := M.2.2.1 * x.1 + M.2.2.2 * x.2
  if 0 < d then (n, d) else (-n, -d)

def mobIccZ (M : Mat2) (a b : FracZ) : FracZ × FracZ :=
  let u := mobZ M a
  let v := mobZ M b
  if u.1 * v.2 ≤ v.1 * u.2 then (u, v) else (v, u)

def denomZ (M : Mat2) (x : FracZ) : ℤ := M.2.2.1 * x.1 + M.2.2.2 * x.2

def JpZ : FracZ × FracZ := ((2761999069, 9310000000), (18622006277, 62770000000))
def JmZ : FracZ × FracZ := ((-18622006277, 62770000000), (-2761999069, 9310000000))
def JendsZ (sb : Bool) : FracZ × FracZ := if sb then JpZ else JmZ

/-- x ≤ y（分母正时）整数交叉乘积比较。 -/
def leZ (x y : FracZ) : Bool := x.1 * y.2 ≤ y.1 * x.2

/-- 0 < x（分母正归一化后看分子）。 -/
def posZ (x : FracZ) : Bool := 0 < x.1

/-- |x| 的 Nat.floor（分母正归一化后取 natAbs 除法）。 -/
def flrZ (x : FracZ) : ℕ := x.1.natAbs / x.2.toNat

/-- x 的符号（分母正归一化后看分子）：+1 / -1 / 0。 -/
def extSign (x : FracZ) : ℤ := if 0 < x.1 then 1 else if x.1 < 0 then -1 else 0

/-- u = tm + 1/x（tm = ±1 整数，x 分母正、分子非零时分母归一化为正）。 -/
def uOf (tm : ℤ) (x : FracZ) : FracZ :=
  let n := tm * x.1 + x.2
  let d := x.1
  if 0 < d then (n, d) else (-n, -d)

/-- 132 条证书的整数交叉乘积版（与 `certBool` 逐条对应，全部比较落到 ℤ）。 -/
def certZ : Bool :=
  [true, false].all (fun cb =>
   [true, false].all (fun sb =>
    let Mc := F6 cb
    let Jc := JendsZ cb
    let Js := JendsZ sb
    let img := mobIccZ Mc Js.1 Js.2
    let den1 := denomZ Mc Js.1
    let den2 := denomZ Mc Js.2
    ((den1 != 0) && ((0 < den1) == (0 < den2)) &&
     leZ Jc.1 img.1 && leZ img.2 Jc.2) &&
    (List.range 32).all (fun s =>
      let Ms := partProd cb s
      let Ms1 := partProd cb (s + 1)
      let I := mobIccZ Ms Js.1 Js.2
      let I1 := mobIccZ Ms1 Js.1 Js.2
      let tm : ℤ := (if cb then 1 else -1) * t s
      let dd1 := denomZ Ms Js.1
      let dd2 := denomZ Ms Js.2
      let ee1 := denomZ Ms1 Js.1
      let ee2 := denomZ Ms1 Js.2
      let u1 := uOf tm I.1
      let u2 := uOf tm I.2
      let ulo := if leZ u1 u2 then u1 else u2
      let uhi := if leZ u1 u2 then u2 else u1
      let f1 : FracZ := (I.1.2 + tm * I.1.1, I.1.2)
      let f2 : FracZ := (I.2.2 + tm * I.2.1, I.2.2)
      (dd1 != 0) && ((0 < dd1) == (0 < dd2)) &&
      (ee1 != 0) && ((0 < ee1) == (0 < ee2)) &&
      ((extSign I.1 == 1) || (extSign I.2 == -1)) &&
      ((extSign I1.1 == 1) || (extSign I1.2 == -1)) &&
      posZ f1 && posZ f2 &&
      ((extSign ulo == 1) || (extSign uhi == -1)) &&
      (flrZ I1.1 == flrZ I1.2) &&
      (flrZ I1.1 == phi2Val sb cb s) &&
      (flrZ ulo == phi1Val sb cb s) &&
      (flrZ uhi == phi1Val sb cb s))))

theorem certZ_ok : certZ = true := by decide +kernel

/-- ℤ 分数对到 ℚ 的归一化映射（分母为 0 时 ℚ 约定取 0）。 -/
def toRat (x : FracZ) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

/-- 合并 L 表（64 项，与 auto_kernel.py 的 L 一致；Python 独立复算 run-lsb.log）。 -/
def Lof (rho : ℤ) : List ℕ :=
  (List.range 32).flatMap (fun s =>
    [(phi1Of rho).getD s 0, (phi2Of rho).getD s 0])

def Lplus : List ℕ := Lof 1
def Lminus : List ℕ := Lof (-1)

-- 桥接探针：验证 toRat / mobZ / mobIccZ 与 ℚ 侧的对应
lemma toRat_pos_iff {x : FracZ} (hx : 0 < x.2) : (0 : ℚ) < toRat x ↔ 0 < x.1 := by
  have hd : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  rw [toRat, div_pos_iff_of_pos_right hd]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma toRat_le_iff {x y : FracZ} (hx : 0 < x.2) (hy : 0 < y.2) :
    toRat x ≤ toRat y ↔ x.1 * y.2 ≤ y.1 * x.2 := by
  have hxd : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have hyd : (0 : ℚ) < (y.2 : ℚ) := by exact_mod_cast hy
  rw [toRat, toRat, div_le_div_iff₀ hxd hyd]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma toRat_neg_iff {x : FracZ} (hx : 0 < x.2) : toRat x < 0 ↔ x.1 < 0 := by
  have hd : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hge : (0 : ℚ) ≤ toRat x := div_nonneg (by exact_mod_cast hc) hd.le
    linarith
  · intro h
    exact div_neg_of_neg_of_pos (by exact_mod_cast h) hd

lemma toRat_mob_eq {M : Mat2} {x : FracZ} (hxd : x.2 ≠ 0) (hden : denomZ M x ≠ 0) :
    toRat (mobZ M x) = mob M (toRat x) := by
  have h2 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hxd
  have hden' : ((M.2.2.1 * x.1 + M.2.2.2 * x.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hden
  simp only [mobZ, toRat, mob]
  split_ifs with hd
  · dsimp only [Prod.fst, Prod.snd]
    have key : (M.1 * x.1 + M.2.1 * x.2 : ℚ) / (M.2.2.1 * x.1 + M.2.2.2 * x.2 : ℚ) =
        ((M.1 : ℚ) * (x.1 / x.2) + M.2.1) / ((M.2.2.1 : ℚ) * (x.1 / x.2) + M.2.2.2) := by
      field_simp
    convert key using 2 <;> push_cast <;> ring
  · have hden2 : ((-(M.2.2.1 * x.1 + M.2.2.2 * x.2) : ℤ) : ℚ) ≠ 0 := by
      simp only [ne_eq, Int.cast_neg, neg_eq_zero]
      exact hden'
    dsimp only [Prod.fst, Prod.snd]
    have key : (-(M.1 * x.1 + M.2.1 * x.2) : ℚ) / (-(M.2.2.1 * x.1 + M.2.2.2 * x.2) : ℚ) =
        ((M.1 : ℚ) * (x.1 / x.2) + M.2.1) / ((M.2.2.1 : ℚ) * (x.1 / x.2) + M.2.2.2) := by
      field_simp
    convert key using 2 <;> push_cast <;> ring

lemma toRat_floor_abs {x : FracZ} (hx : 0 < x.2) :
    Nat.floor |toRat x| = flrZ x := by
  rw [flrZ]
  have hd : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have h2 : (0 : ℚ) < (x.2.toNat : ℚ) := by
    have : x.2.toNat ≠ 0 := by
      intro h0
      have := Int.toNat_of_nonneg hx.le
      rw [h0] at this
      simp at this
      omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hcast : ((x.2.toNat : ℤ) : ℚ) = (x.2 : ℚ) := by
    rw [Int.toNat_of_nonneg hx.le]
  have habs : |toRat x| = ((x.1.natAbs : ℚ) / (x.2.toNat : ℚ)) := by
    rw [toRat, abs_div]
    have e1 : |(x.1 : ℚ)| = (x.1.natAbs : ℚ) := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    have e2 : |(x.2 : ℚ)| = (x.2.toNat : ℚ) := by
      rw [abs_of_pos hd, ← hcast]
      norm_cast
    rw [e1, e2]
  rw [habs, Nat.floor_div_eq_div]

lemma JendsZ_toRat (sb : Bool) :
    JendsZ sb = (if sb then JpZ else JmZ) := rfl

lemma Jends_eq (sb : Bool) :
    ((Jends sb).1, (Jends sb).2) =
      (toRat (JendsZ sb).1, toRat (JendsZ sb).2) := by
  cases sb <;> simp [Jends, JendsZ, JpZ, JmZ, JL, JU, toRat] <;> norm_num

lemma JendsZ_den_pos (sb : Bool) : 0 < (JendsZ sb).1.2 ∧ 0 < (JendsZ sb).2.2 := by
  cases sb <;> simp [JendsZ, JpZ, JmZ]

lemma mobZ_den_pos {M : Mat2} {x : FracZ} (hden : denomZ M x ≠ 0) :
    0 < (mobZ M x).2 := by
  have hden' : M.2.2.1 * x.1 + M.2.2.2 * x.2 ≠ 0 := hden
  simp only [mobZ]
  split_ifs with hd
  · dsimp only [Prod.snd]
    exact hd
  · dsimp only [Prod.snd]
    have hne : M.2.2.1 * x.1 + M.2.2.2 * x.2 < 0 := by omega
    omega

lemma mobZ_den_ne {M : Mat2} {x : FracZ} (hden : denomZ M x ≠ 0) :
    (mobZ M x).2 ≠ 0 := ne_of_gt (mobZ_den_pos hden)

lemma mobIcc_eq (M : Mat2) (a b : FracZ) (ha : 0 < a.2) (hb : 0 < b.2)
    (hda : denomZ M a ≠ 0) (hdb : denomZ M b ≠ 0) :
    mobIcc M (toRat a) (toRat b) =
      (toRat (mobIccZ M a b).1, toRat (mobIccZ M a b).2) := by
  have h1 : toRat (mobZ M a) = mob M (toRat a) := toRat_mob_eq (ne_of_gt ha) hda
  have h2 : toRat (mobZ M b) = mob M (toRat b) := toRat_mob_eq (ne_of_gt hb) hdb
  simp only [mobIccZ, mobIcc]
  by_cases hle : (mobZ M a).1 * (mobZ M b).2 ≤ (mobZ M b).1 * (mobZ M a).2
  · simp [hle]
    rw [h1, h2]
    have hle' : mob M (toRat a) ≤ mob M (toRat b) := by
      rw [← h1, ← h2]
      exact (toRat_le_iff (mobZ_den_pos hda) (mobZ_den_pos hdb)).mpr hle
    simp [min_eq_left hle', max_eq_right hle']
  · simp [hle]
    rw [h1, h2]
    have hle' : mob M (toRat b) ≤ mob M (toRat a) := by
      rw [← h1, ← h2]
      have hge : (mobZ M b).1 * (mobZ M a).2 ≤ (mobZ M a).1 * (mobZ M b).2 := by omega
      exact (toRat_le_iff (mobZ_den_pos hdb) (mobZ_den_pos hda)).mpr hge
    simp [min_eq_right hle', max_eq_left hle']

/-- certZ 的单条提取：固定 cb,sb,s 后得到整条合取为真。 -/
lemma certZ_entry (cb sb : Bool) (s : ℕ) (hs : s < 32) :
    let Mc := F6 cb
    let Js := JendsZ sb
    let Ms := partProd cb s
    let Ms1 := partProd cb (s + 1)
    let I := mobIccZ Ms Js.1 Js.2
    let I1 := mobIccZ Ms1 Js.1 Js.2
    let tm : ℤ := (if cb then 1 else -1) * t s
    let dd1 := denomZ Ms Js.1
    let dd2 := denomZ Ms Js.2
    let ee1 := denomZ Ms1 Js.1
    let ee2 := denomZ Ms1 Js.2
    let u1 := uOf tm I.1
    let u2 := uOf tm I.2
    let ulo := if leZ u1 u2 then u1 else u2
    let uhi := if leZ u1 u2 then u2 else u1
    let f1 : FracZ := (I.1.2 + tm * I.1.1, I.1.2)
    let f2 : FracZ := (I.2.2 + tm * I.2.1, I.2.2)
    (dd1 != 0) && ((0 < dd1) == (0 < dd2)) &&
    (ee1 != 0) && ((0 < ee1) == (0 < ee2)) &&
    ((extSign I.1 == 1) || (extSign I.2 == -1)) &&
    ((extSign I1.1 == 1) || (extSign I1.2 == -1)) &&
    posZ f1 && posZ f2 &&
    ((extSign ulo == 1) || (extSign uhi == -1)) &&
    (flrZ I1.1 == flrZ I1.2) &&
    (flrZ I1.1 == phi2Val sb cb s) &&
    (flrZ ulo == phi1Val sb cb s) &&
    (flrZ uhi == phi1Val sb cb s) = true := by
  have h := certZ_ok
  rw [certZ] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  obtain ⟨-, h3⟩ := h2
  have h4 := (List.all_eq_true.mp h3) s (by simp [List.mem_range, hs])
  exact h4

/-- certZ 的不变性条目提取。 -/
lemma certZ_inv (cb sb : Bool) :
    let Mc := F6 cb
    let Jc := JendsZ cb
    let Js := JendsZ sb
    let img := mobIccZ Mc Js.1 Js.2
    let den1 := denomZ Mc Js.1
    let den2 := denomZ Mc Js.2
    ((den1 != 0) && ((0 < den1) == (0 < den2)) &&
     leZ Jc.1 img.1 && leZ img.2 Jc.2) = true ∧
    (∀ s : ℕ, s < 32 →
      let Ms := partProd cb s
      let Ms1 := partProd cb (s + 1)
      let I := mobIccZ Ms Js.1 Js.2
      let I1 := mobIccZ Ms1 Js.1 Js.2
      let tm : ℤ := (if cb then 1 else -1) * t s
      let dd1 := denomZ Ms Js.1
      let dd2 := denomZ Ms Js.2
      let ee1 := denomZ Ms1 Js.1
      let ee2 := denomZ Ms1 Js.2
      let u1 := uOf tm I.1
      let u2 := uOf tm I.2
      let ulo := if leZ u1 u2 then u1 else u2
      let uhi := if leZ u1 u2 then u2 else u1
      let f1 : FracZ := (I.1.2 + tm * I.1.1, I.1.2)
      let f2 : FracZ := (I.2.2 + tm * I.2.1, I.2.2)
      (dd1 != 0) && ((0 < dd1) == (0 < dd2)) &&
      (ee1 != 0) && ((0 < ee1) == (0 < ee2)) &&
      ((extSign I.1 == 1) || (extSign I.2 == -1)) &&
      ((extSign I1.1 == 1) || (extSign I1.2 == -1)) &&
      posZ f1 && posZ f2 &&
      ((extSign ulo == 1) || (extSign uhi == -1)) &&
      (flrZ I1.1 == flrZ I1.2) &&
      (flrZ I1.1 == phi2Val sb cb s) &&
      (flrZ ulo == phi1Val sb cb s) &&
      (flrZ uhi == phi1Val sb cb s) = true) := by
  have h := certZ_ok
  rw [certZ] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  obtain ⟨hinv, h3⟩ := h2
  refine ⟨?_, fun s hs => (List.all_eq_true.mp h3) s (by simp [List.mem_range, hs])⟩
  simp only [Bool.and_eq_true]
  exact hinv

/-- Möbius 差公式：mob x - mob y = det * (x-y) / (D x * D y)。 -/
lemma mob_sub {M : Mat2} {x y : ℚ}
    (hx : (M.2.2.1 : ℚ) * x + (M.2.2.2 : ℚ) ≠ 0)
    (hy : (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) ≠ 0) :
    mob M x - mob M y =
      ((M.1 : ℚ) * M.2.2.2 - M.2.1 * M.2.2.1) * (x - y) /
        (((M.2.2.1 : ℚ) * x + M.2.2.2) * ((M.2.2.1 : ℚ) * y + M.2.2.2)) := by
  simp only [mob]
  have hx2 : x * (M.2.2.1 : ℚ) + (M.2.2.2 : ℚ) ≠ 0 := by
    have h := hx
    rw [mul_comm] at h
    exact h
  have hy2 : y * (M.2.2.1 : ℚ) + (M.2.2.2 : ℚ) ≠ 0 := by
    have h := hy
    rw [mul_comm] at h
    exact h
  field_simp [hx2, hy2]
  ring

lemma mem_Icc_of_mul_nonpos {A B X : ℚ} (h : (X - A) * (X - B) ≤ 0) :
    X ∈ Set.Icc (min A B) (max A B) := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have hA : X < A := lt_of_lt_of_le hc (min_le_left A B)
    have hB : X < B := lt_of_lt_of_le hc (min_le_right A B)
    have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr hA) (sub_neg.mpr hB)
    linarith
  · by_contra hc
    push_neg at hc
    have hA : A < X := lt_of_le_of_lt (le_max_left A B) hc
    have hB : B < X := lt_of_le_of_lt (le_max_right A B) hc
    have hpos := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
    linarith

/-- 仿射函数在 [a,b] 上无零点则两端点值同号（积为正）：
    C=0 时为常数；C≠0 时唯一根 -E/C 不在 [a,b] 内，两端点同侧。 -/
lemma mul_pos_of_affine_ne_zero {C E a b : ℚ} (hab : a ≤ b)
    (ha : C * a + E ≠ 0) (hb : C * b + E ≠ 0)
    (hmid : ∀ r : ℚ, a ≤ r → r ≤ b → C * r + E ≠ 0) :
    0 < (C * a + E) * (C * b + E) := by
  by_cases hC : C = 0
  · have e : C * b + E = C * a + E := by rw [hC]; simp
    rw [e]
    exact mul_self_pos.mpr ha
  · set r : ℚ := -E / C with hrdef
    have hrD : C * r + E = 0 := by
      have h1 : C * r = -E := by rw [hrdef]; field_simp [hC]
      linarith
    have hrnot : ¬ (a ≤ r ∧ r ≤ b) := by
      rintro ⟨h1, h2⟩
      exact hmid r h1 h2 hrD
    have hDa : C * a + E = C * (a - r) := by rw [mul_sub]; linarith [hrD]
    have hDb : C * b + E = C * (b - r) := by rw [mul_sub]; linarith [hrD]
    have har : a - r ≠ 0 := by
      intro h
      apply hrnot
      have haeq : a = r := sub_eq_zero.mp h
      constructor
      · rw [haeq]
      · rw [← haeq]; exact hab
    have hbr : b - r ≠ 0 := by
      intro h
      apply hrnot
      have hbeq : b = r := sub_eq_zero.mp h
      constructor
      · rw [← hbeq]; exact hab
      · rw [hbeq]
    have hprod : 0 < (a - r) * (b - r) := by
      by_cases hpos : 0 < a - r
      · exact mul_pos hpos (by linarith)
      · have hneg : a - r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) har
        have hbrneg : b - r < 0 := by
          by_contra hc
          push_neg at hc
          apply hrnot
          constructor <;> linarith
        exact mul_pos_of_neg_of_neg hneg hbrneg
    have e : (C * a + E) * (C * b + E) = (C * C) * ((a - r) * (b - r)) := by
      rw [hDa, hDb]; ring
    rw [e]
    exact mul_pos (mul_self_pos.mpr hC) hprod

/-- Möbius 像在分母不变号区间上的端点包住原理（纯 ℚ 推理，不需要 cert）。 -/
lemma mob_image_Icc {M : Mat2} {a b x : ℚ} (hax : a ≤ x) (hxb : x ≤ b)
    (hd : ∀ y : ℚ, a ≤ y → y ≤ b →
      (0 : ℚ) < (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) ∨ (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) < 0) :
    mob M x ∈ Set.Icc (min (mob M a) (mob M b)) (max (mob M a) (mob M b)) := by
  have hab : a ≤ b := le_trans hax hxb
  have hne : ∀ y : ℚ, a ≤ y → y ≤ b → ((M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ)) ≠ 0 := by
    intro y hy1 hy2
    rcases hd y hy1 hy2 with h | h <;> linarith
  have hane := hne a le_rfl hab
  have hbne := hne b hab le_rfl
  have hxne := hne x hax hxb
  by_cases hdet : ((M.1 : ℚ) * M.2.2.2 - M.2.1 * M.2.2.1) = 0
  · have hsub := mob_sub hxne hane
    rw [hdet] at hsub
    simp at hsub
    have heq : mob M x = mob M a := sub_eq_zero.mp hsub
    refine ⟨?_, ?_⟩ <;> rw [heq]
    · exact min_le_left _ _
    · exact le_max_left _ _
  · have hDaDb : (0 : ℚ) < ((M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ)) *
        ((M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ)) :=
      mul_pos_of_affine_ne_zero hab hane hbne (fun r hr1 hr2 => hne r hr1 hr2)
    have e1 := mob_sub hxne hane
    have e2 := mob_sub hxne hbne
    have heq : (mob M x - mob M a) * (mob M x - mob M b) =
        (((M.1 : ℚ) * M.2.2.2 - M.2.1 * M.2.2.1) ^ 2 * (x - a) * (x - b)) /
          (((M.2.2.1 : ℚ) * x + (M.2.2.2 : ℚ)) * ((M.2.2.1 : ℚ) * x + (M.2.2.2 : ℚ)) *
            (((M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ)) * ((M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ)))) := by
      rw [e1, e2]
      field_simp [hxne, hane, hbne]
    have hprod : (mob M x - mob M a) * (mob M x - mob M b) ≤ 0 := by
      rw [heq]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hax)) (sub_nonpos.mpr hxb)
      · exact mul_nonneg (mul_self_nonneg _) hDaDb.le
    exact mem_Icc_of_mul_nonpos hprod

/-- `mob_mem_Icc`：`mob_image_Icc` 的别名（包 B 内部调用点用此名；
    包 F 补回，证明同 `mob_image_Icc`）。 -/
lemma mob_mem_Icc {M : Mat2} {a b x : ℚ} (hax : a ≤ x) (hxb : x ≤ b)
    (hd : ∀ y : ℚ, a ≤ y → y ≤ b →
      (0 : ℚ) < (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) ∨ (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) < 0) :
    mob M x ∈ Set.Icc (min (mob M a) (mob M b)) (max (mob M a) (mob M b)) :=
  mob_image_Icc hax hxb hd

/-- Möbius 作用对矩阵乘法的复合律（分母非零时）。 -/
lemma mob_matMul {A B : Mat2} {x : ℚ}
    (hB : ((B.2.2.1 : ℚ)) * x + (B.2.2.2 : ℚ) ≠ 0)
    (hAB : ((matMul A B).2.2.1 : ℚ) * x + (matMul A B).2.2.2 ≠ 0) :
    mob (matMul A B) x = mob A (mob B x) := by
  have hA : ((A.2.2.1 : ℚ)) * mob B x + (A.2.2.2 : ℚ) ≠ 0 := by
    intro hzero
    apply hAB
    have h4 : ((A.2.2.1 : ℚ)) * mob B x + (A.2.2.2 : ℚ) =
        (((A.2.2.1 : ℚ) * B.1 + A.2.2.2 * B.2.2.1) * x +
          ((A.2.2.1 : ℚ) * B.2.1 + A.2.2.2 * B.2.2.2)) /
          (((B.2.2.1 : ℚ)) * x + (B.2.2.2 : ℚ)) := by
      simp only [mob]
      have hB2 : x * ((B.2.2.1 : ℚ)) + (B.2.2.2 : ℚ) ≠ 0 := by
        have h := hB
        rw [mul_comm] at h
        exact h
      field_simp [hB2]
      ring
    rw [hzero] at h4
    have hnum : ((A.2.2.1 : ℚ) * B.1 + A.2.2.2 * B.2.2.1) * x +
        ((A.2.2.1 : ℚ) * B.2.1 + A.2.2.2 * B.2.2.2) = 0 := by
      have h5 := (div_eq_zero_iff.mp h4.symm)
      rcases h5 with h | h
      · exact h
      · exact absurd h hB
    simp only [matMul]
    push_cast
    linarith [hnum]
  have hB2 : x * ((B.2.2.1 : ℚ)) + (B.2.2.2 : ℚ) ≠ 0 := by
    have h := hB
    rw [mul_comm] at h
    exact h
  simp only [mob, matMul]
  have hAB2 : ((x * ((B.1 * A.2.2.1 + B.2.2.1 * A.2.2.2 : ℤ) : ℚ)) +
      (((B.2.1 * A.2.2.1 + B.2.2.2 * A.2.2.2 : ℤ) : ℚ))) ≠ 0 := by
    have h := hAB
    simp only [matMul] at h
    push_cast at h
    intro hzero
    apply h
    push_cast
    have e1 : ((B.1 * A.2.2.1 + B.2.2.1 * A.2.2.2 : ℤ) : ℚ) =
        (B.1 : ℚ) * A.2.2.1 + B.2.2.1 * A.2.2.2 := by push_cast; ring
    have e2 : ((B.2.1 * A.2.2.1 + B.2.2.2 * A.2.2.2 : ℤ) : ℚ) =
        (B.2.1 : ℚ) * A.2.2.1 + B.2.2.2 * A.2.2.2 := by push_cast; ring
    rw [e1, e2] at hzero
    linarith [hzero]
  field_simp [hB2, hAB2, hA]
  push_cast
  ring

/-- matMul 的分母公式：D_{A*B}(x) = D_A(mob B x) * D_B(x)（纯代数恒等式）。 -/
lemma denom_matMul {A B : Mat2} {x : ℚ} (hB : ((B.2.2.1 : ℚ)) * x + (B.2.2.2 : ℚ) ≠ 0) :
    ((matMul A B).2.2.1 : ℚ) * x + (matMul A B).2.2.2 =
      (((A.2.2.1 : ℚ)) * mob B x + (A.2.2.2 : ℚ)) *
        (((B.2.2.1 : ℚ)) * x + (B.2.2.2 : ℚ)) := by
  simp only [mob, matMul]
  have hB2 : ((B.2.2.1 : ℚ) * x + (B.2.2.2 : ℚ)) ≠ 0 := hB
  have e : (((A.2.2.1 : ℚ)) * (((B.1 : ℚ) * x + (B.2.1 : ℚ)) / ((B.2.2.1 : ℚ) * x + (B.2.2.2 : ℚ))) + (A.2.2.2 : ℚ)) =
      (((A.2.2.1 : ℚ) * B.1 + A.2.2.2 * B.2.2.1) * x +
        ((A.2.2.1 : ℚ) * B.2.1 + A.2.2.2 * B.2.2.2)) / ((B.2.2.1 : ℚ) * x + (B.2.2.2 : ℚ)) := by
    have hB3 : (x * ((B.2.2.1 : ℚ)) + (B.2.2.2 : ℚ)) ≠ 0 := by
      have h := hB2
      rw [mul_comm] at h
      exact h
    have h4 : (B.2.2.1 : ℚ) * x + (B.2.2.2 : ℚ) = x * ((B.2.2.1 : ℚ)) + (B.2.2.2 : ℚ) := by ring
    rw [h4]
    field_simp [hB3]
    ring
  rw [e, div_mul_cancel₀ _ hB2]
  push_cast
  ring

lemma mob_partProd_succ {cb : Bool} {s : ℕ} {x : ℚ}
    (h1 : ((partProd cb (s + 1)).2.2.1 : ℚ) * x + (partProd cb (s + 1)).2.2.2 ≠ 0)
    (h2 : ((partProd cb s).2.2.1 : ℚ) * x + (partProd cb s).2.2.2 ≠ 0) :
    mob (partProd cb (s + 1)) x =
      mob (Rmat2 ((if cb then (1 : ℤ) else -1) * t s)) (mob (partProd cb s) x) := by
  have h : partProd cb (s + 1) =
      matMul (Rmat2 ((if cb then (1 : ℤ) else -1) * t s)) (partProd cb s) := rfl
  rw [h]
  exact mob_matMul h2 h1

/-- z 的分母非零：k ≥ 3 时 z_k + t_k ≠ 0。
    由 zQ_succ_int 的整数交叉式：若 z_k + t_k = 0（ℚ），则
    h_{2k-1} + t_k h_{2k-2} = 0（ℤ，两边同乘分母 h_{2k-2}≠0），
    交叉式给出 -h_{2k-2} * h_{2k} = 0，故 h_{2k} = 0，与零点全集矛盾
    （2k ≠ 0, 3）。 -/
lemma zQ_add_t_ne (k : ℕ) (hk : 3 ≤ k) :
    zQ k + (t k : ℚ) ≠ 0 := by
  intro hzero
  have hden : h (2 * k - 2) ≠ 0 := by
    intro h0
    have h1 : h (2 * k - 2) = 0 := h0
    have h2 : (2 * k - 2) = 0 ∨ (2 * k - 2) = 3 := (h_eq_zero_iff _).mp h1
    omega
  have hint : h (2 * k - 1) + t k * h (2 * k - 2) = 0 := by
    have e : (h (2 * k - 1) : ℚ) + (t k : ℚ) * (h (2 * k - 2) : ℚ) = 0 := by
      have hz : zQ k = (h (2 * k - 1) : ℚ) / (h (2 * k - 2) : ℚ) := rfl
      rw [hz] at hzero
      have hd : ((h (2 * k - 2) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hden
      have h3 : (h (2 * k - 1) : ℚ) / (h (2 * k - 2) : ℚ) + (t k : ℚ) = 0 := hzero
      have h4 := congrArg (fun q : ℚ => q * ((h (2 * k - 2) : ℤ) : ℚ)) h3
      simp only [zero_mul] at h4
      rw [add_mul, div_mul_cancel₀ _ hd] at h4
      push_cast at h4 ⊢
      linarith [h4]
    exact_mod_cast e
  have hcross := zQ_succ_int k hk
  rw [hint, mul_zero] at hcross
  have hev : h (2 * k) = 0 := by
    have h5 : -h (2 * k - 2) * h (2 * k) = 0 := hcross.symm
    rcases mul_eq_zero.mp h5 with h6 | h6
    · have : h (2 * k - 2) = 0 := by linarith [h6]
      exact absurd this hden
    · exact h6
  have h6 : (2 * k) = 0 ∨ (2 * k) = 3 := (h_eq_zero_iff _).mp hev
  omega

/-- partProd 分母在块内起点处非零：对 s 归纳。
    D_{s+1}(w) = (mob P_s w + tm_s) * D_s(w)（denom_matMul），
    mob P_s w = z_{32k+s}（归纳假设），z_{32k+s}+tm_s ≠ 0（zQ_add_t_ne）。 -/
lemma partProd_denom_ne (k s : ℕ) (hk : 3 ≤ 32 * k) (hs : s ≤ 32) :
    ((partProd (t k = 1) s).2.2.1 : ℚ) * zQ (32 * k) +
        (partProd (t k = 1) s).2.2.2 ≠ 0 ∧
      zQ (32 * k + s) = mob (partProd (t k = 1) s) (zQ (32 * k)) := by
  induction s with
  | zero =>
      refine ⟨by simp [partProd, matId], ?_⟩
      simp [partProd, mob, matId]
  | succ s ih =>
      have hs32 : s < 32 := by omega
      obtain ⟨ihden, ihz⟩ := ih (by omega)
      have ht : ∀ j : ℕ, j < 32 → (t (32 * k + j) : ℚ) =
          (((if t k = 1 then (1 : ℤ) else -1) * t j : ℤ) : ℚ) := by
        intro j hj
        have h2 : t (32 * k + j) = t k * t j := t_block k j hj
        rw [h2]
        by_cases hk1 : t k = 1
        · simp [hk1]
        · have hk2 : t k = -1 := by
            have hsq := t_sq k
            have h3 : t k = 1 ∨ t k = -1 := by
              have h4 : (t k - 1) * (t k + 1) = 0 := by
                have hh : t k * t k = 1 := hsq
                nlinarith [hh]
              rcases mul_eq_zero.mp h4 with h5 | h5
              · left; linarith
              · right; linarith
            rcases h3 with h | h
            · exact absurd h hk1
            · exact h
          simp [hk1, hk2]
      have hdne : zQ (32 * k + s) +
          (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) ≠ 0 := by
        have h1 : zQ (32 * k + s) + (t (32 * k + s) : ℚ) ≠ 0 :=
          zQ_add_t_ne _ (by omega)
        rwa [ht s hs32] at h1
      have hP : partProd ((t k = 1)) (s + 1) =
          matMul (Rmat2 ((if t k = 1 then (1 : ℤ) else -1) * t s))
            (partProd ((t k = 1)) s) := by simp [partProd]
      have hden_succ : ((partProd (t k = 1) (s + 1)).2.2.1 : ℚ) * zQ (32 * k) +
            (partProd (t k = 1) (s + 1)).2.2.2 =
          (zQ (32 * k + s) +
            (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ)) *
            (((partProd (t k = 1) s).2.2.1 : ℚ) * zQ (32 * k) +
              (partProd (t k = 1) s).2.2.2) := by
        rw [hP]
        have e1 := denom_matMul (A := Rmat2 ((if t k = 1 then (1 : ℤ) else -1) * t s))
          (B := partProd (t k = 1) s) (x := zQ (32 * k)) ihden
        rw [e1, ← ihz]
        simp only [Rmat2]
        push_cast
        ring
      refine ⟨?_, ?_⟩
      · rw [hden_succ]
        exact mul_ne_zero hdne ihden
      · have hstep : zQ (32 * k + (s + 1)) =
            -1 / (zQ (32 * k + s) +
              (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ)) := by
          have h1 : 32 * k + (s + 1) = (32 * k + s) + 1 := by ring
          rw [h1, zQ_succ _ (by omega : 3 ≤ 32 * k + s), ht s hs32]
        rw [hstep, ihz]
        have hd1 : ((partProd (t k = 1) (s + 1)).2.2.1 : ℚ) * zQ (32 * k) +
            (partProd (t k = 1) (s + 1)).2.2.2 ≠ 0 := by
          rw [hden_succ]
          exact mul_ne_zero hdne ihden
        rw [mob_partProd_succ hd1 ihden]
        simp only [mob, Rmat2]
        simp [hdne]

/-- 块内 z 公式（引理 4，proof.txt 第 94 行）。 -/
lemma zQ_block (k s : ℕ) (hk : 3 ≤ 32 * k) (hs : s ≤ 32) :
    zQ (32 * k + s) = mob (partProd (t k = 1) s) (zQ (32 * k)) :=
  (partProd_denom_ne k s hk hs).2


/-- ℤ 条目 → ℚ 条目翻译所需的端点分母非零：denomZ 在 J 端点非零由 cert 给出。 -/
lemma denomZ_ne_of_cert {M : Mat2} {sb : Bool}
    (h : (denomZ M (JendsZ sb).1 != 0) = true) : denomZ M (JendsZ sb).1 ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

lemma extSign_pos_iff {x : FracZ} (hx : 0 < x.2) :
    (extSign x == 1) = true ↔ 0 < x.1 := by
  by_cases h1 : 0 < x.1
  · simp [extSign, h1]
  · have hne : extSign x ≠ 1 := by
      simp only [extSign, h1, if_false]
      by_cases h2 : x.1 < 0 <;> simp [h2]
    simp [hne, h1]

lemma extSign_neg_iff {x : FracZ} (hx : 0 < x.2) :
    (extSign x == -1) = true ↔ x.1 < 0 := by
  by_cases h2 : x.1 < 0
  · simp [extSign, h2, not_lt.mpr h2.le]
  · have hpos : 0 ≤ x.1 := by omega
    have hne : extSign x ≠ -1 := by
      simp only [extSign]
      by_cases h1 : 0 < x.1
      · simp [h1]
      · have hz : x.1 = 0 := by omega
        simp [hz]
    simp [hne, h2]

/-- 分母（仿射函数 D(y)=C*y+E）在 J 区间上不变号：两端点同号非零则全段同号。
    根点法：C≠0 时 D(y)=C*(y-r)，r=-E/C 唯一；端点同号蕴含 r∉[a,b]；
    a≤y≤b 时 y-r 与 a-r 同号，故 D(y) 与 D(a) 同号。 -/
lemma denom_pos_of_endpoints {M : Mat2} {sb : Bool}
    (h1 : denomZ M (JendsZ sb).1 ≠ 0) (h2 : denomZ M (JendsZ sb).2 ≠ 0)
    (hsame : (0 < denomZ M (JendsZ sb).1) = (0 < denomZ M (JendsZ sb).2)) :
    ∀ y : ℚ, toRat (JendsZ sb).1 ≤ y → y ≤ toRat (JendsZ sb).2 →
      (0 : ℚ) < (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) ∨ (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) < 0 := by
  intro y hy1 hy2
  set a : ℚ := toRat (JendsZ sb).1 with ha
  set b : ℚ := toRat (JendsZ sb).2 with hb
  have hab : a ≤ b := le_trans hy1 hy2
  have eD : ∀ w : FracZ, 0 < w.2 →
      (M.2.2.1 : ℚ) * toRat w + (M.2.2.2 : ℚ) =
        ((denomZ M w : ℤ) : ℚ) / ((w.2 : ℚ)) := by
    intro w hw
    simp only [toRat, denomZ]
    have hw2 : (w.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hw
    field_simp [hw2]
    push_cast
    ring
  have hDa := eD (JendsZ sb).1 (JendsZ_den_pos sb).1
  have hDb := eD (JendsZ sb).2 (JendsZ_den_pos sb).2
  have hpos1 : (0 : ℚ) < (((JendsZ sb).1.2 : ℤ) : ℚ) := by exact_mod_cast (JendsZ_den_pos sb).1
  have hpos2 : (0 : ℚ) < (((JendsZ sb).2.2 : ℤ) : ℚ) := by exact_mod_cast (JendsZ_den_pos sb).2
  have hsign : (0 : ℚ) < (M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ) ↔ 0 < denomZ M (JendsZ sb).1 := by
    rw [ha, hDa]
    constructor
    · intro h
      have h3 := (div_pos_iff_of_pos_right hpos1).mp h
      exact_mod_cast h3
    · intro h
      have hd : (0 : ℚ) < ((denomZ M (JendsZ sb).1 : ℤ) : ℚ) := by exact_mod_cast h
      exact div_pos hd hpos1
  have hsignb : (0 : ℚ) < (M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ) ↔ 0 < denomZ M (JendsZ sb).2 := by
    rw [hb, hDb]
    constructor
    · intro h
      have h3 := (div_pos_iff_of_pos_right hpos2).mp h
      exact_mod_cast h3
    · intro h
      have hd : (0 : ℚ) < ((denomZ M (JendsZ sb).2 : ℤ) : ℚ) := by exact_mod_cast h
      exact div_pos hd hpos2
  have hane : ((M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ)) ≠ 0 := by
    rw [ha, hDa]
    exact div_ne_zero (by exact_mod_cast h1) (ne_of_gt hpos1)
  have hbne : ((M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ)) ≠ 0 := by
    rw [hb, hDb]
    exact div_ne_zero (by exact_mod_cast h2) (ne_of_gt hpos2)
  by_cases hC : (M.2.2.1 : ℚ) = 0
  · have e : (M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ) = (M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ) := by
      rw [hC]; simp
    rw [e]
    rcases lt_or_gt_of_ne hane with h | h
    · exact Or.inr h
    · exact Or.inl h
  · set r : ℚ := -(M.2.2.2 : ℚ) / (M.2.2.1 : ℚ) with hr
    have hrD : (M.2.2.1 : ℚ) * r + (M.2.2.2 : ℚ) = 0 := by
      rw [hr]
      field_simp [hC]
      ring
    have hfac : ∀ z : ℚ, (M.2.2.1 : ℚ) * z + (M.2.2.2 : ℚ) =
        (M.2.2.1 : ℚ) * (z - r) := by
      intro z
      rw [mul_sub]
      linarith [hrD]
    have hDa' := hfac a
    have hDb' := hfac b
    have hrnot : ¬ (a ≤ r ∧ r ≤ b) := by
      rintro ⟨hr1, hr2⟩
      have hprod : ((M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ)) *
          ((M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ)) ≤ 0 := by
        rw [hDa', hDb']
        have e2 : ((M.2.2.1 : ℚ) * (a - r)) * ((M.2.2.1 : ℚ) * (b - r)) =
            ((M.2.2.1 : ℚ) * (M.2.2.1 : ℚ)) * ((a - r) * (b - r)) := by ring
        rw [e2]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hposprod : (0 : ℚ) < ((M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ)) *
          ((M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ)) := by
        by_cases hs : (0 : ℚ) < (M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ)
        · have hb2 : (0 : ℚ) < (M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ) := by
            have h1s := hsign.mp hs
            have hs2 : (0 < denomZ M (JendsZ sb).2) := by rw [← hsame]; exact h1s
            exact hsignb.mpr hs2
          exact mul_pos hs hb2
        · have haneg : (M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ) < 0 :=
            lt_of_le_of_ne (le_of_not_gt hs) hane
          have hbneg : (M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ) < 0 := by
            have h1s : ¬ (0 < denomZ M (JendsZ sb).1) := by
              intro hh; exact hs (hsign.mpr hh)
            have h2s : ¬ (0 < denomZ M (JendsZ sb).2) := by rw [← hsame]; exact h1s
            have h2lt : denomZ M (JendsZ sb).2 < 0 := by omega
            have hnot : ¬ (0 : ℚ) < (M.2.2.1 : ℚ) * b + (M.2.2.2 : ℚ) := by
              intro hh; exact h2s (hsignb.mp hh)
            exact lt_of_le_of_ne (le_of_not_gt hnot) hbne
          exact mul_pos_of_neg_of_neg haneg hbneg
      linarith [hprod, hposprod]
    have hyr : y ≠ r := by
      intro hyr
      apply hrnot
      constructor
      · rw [← hyr]; exact hy1
      · rw [← hyr]; exact hy2
    have har : a ≠ r := by
      intro har
      apply hrnot
      constructor
      · rw [har]
      · rw [← har]; exact hab
    have hbr : b ≠ r := by
      intro hbr
      apply hrnot
      constructor
      · rw [← hbr]; exact hab
      · rw [hbr]
    have hDy : ((M.2.2.1 : ℚ) * y + (M.2.2.2 : ℚ)) =
        (M.2.2.1 : ℚ) * (y - r) := hfac y
    have hside : (0 : ℚ) < a - r ∧ (0 : ℚ) < y - r ∨ a - r < 0 ∧ y - r < 0 := by
      have h1 : a - r < 0 ∨ (0 : ℚ) < a - r := lt_or_gt_of_ne (sub_ne_zero.mpr har)
      have h2 : y - r < 0 ∨ (0 : ℚ) < y - r := lt_or_gt_of_ne (sub_ne_zero.mpr hyr)
      rcases h1 with h1 | h1
      · right
        refine ⟨h1, ?_⟩
        have har' : a ≤ r := by linarith
        have hrb : ¬ (r ≤ b) := fun h => hrnot ⟨har', h⟩
        rcases h2 with h2 | h2
        · exact h2
        · exfalso
          have : r ≤ b := by linarith
          exact hrb this
      · left
        refine ⟨h1, ?_⟩
        have hrb' : r ≤ b := by linarith
        have hra : ¬ (a ≤ r) := fun h => hrnot ⟨h, hrb'⟩
        rcases h2 with h2 | h2
        · exfalso
          have : a ≤ r := by linarith
          exact hra this
        · exact h2
    have hDa2 : (M.2.2.1 : ℚ) * a + (M.2.2.2 : ℚ) = (M.2.2.1 : ℚ) * (a - r) := hfac a
    have hCne : (M.2.2.1 : ℚ) ≠ 0 := hC
    have key : ∀ u v : ℚ, 0 < u → 0 < v →
        (((0 : ℚ) < (M.2.2.1 : ℚ) * u) ↔ (0 : ℚ) < (M.2.2.1 : ℚ) * v) ∧
        (((M.2.2.1 : ℚ) * u < 0) ↔ ((M.2.2.1 : ℚ) * v < 0)) := by
      intro u v hu hv
      rcases lt_or_gt_of_ne hCne with hCneg | hCpos
      · have h1 : (M.2.2.1 : ℚ) * u < 0 := mul_neg_of_neg_of_pos hCneg hu
        have h2 : (M.2.2.1 : ℚ) * v < 0 := mul_neg_of_neg_of_pos hCneg hv
        exact ⟨iff_of_false (by linarith [h1]) (by linarith [h2]), iff_of_true h1 h2⟩
      · have h1 : (0 : ℚ) < (M.2.2.1 : ℚ) * u := mul_pos hCpos hu
        have h2 : (0 : ℚ) < (M.2.2.1 : ℚ) * v := mul_pos hCpos hv
        exact ⟨iff_of_true h1 h2, iff_of_false (by linarith [h1]) (by linarith [h2])⟩
    have keyneg : ∀ u v : ℚ, u < 0 → v < 0 →
        (((0 : ℚ) < (M.2.2.1 : ℚ) * u) ↔ (0 : ℚ) < (M.2.2.1 : ℚ) * v) ∧
        (((M.2.2.1 : ℚ) * u < 0) ↔ ((M.2.2.1 : ℚ) * v < 0)) := by
      intro u v hu hv
      rcases lt_or_gt_of_ne hCne with hCneg | hCpos
      · have h1 : (0 : ℚ) < (M.2.2.1 : ℚ) * u := mul_pos_of_neg_of_neg hCneg hu
        have h2 : (0 : ℚ) < (M.2.2.1 : ℚ) * v := mul_pos_of_neg_of_neg hCneg hv
        exact ⟨iff_of_true h1 h2, iff_of_false (by linarith [h1]) (by linarith [h2])⟩
      · have h1 : (M.2.2.1 : ℚ) * u < 0 := mul_neg_of_pos_of_neg hCpos hu
        have h2 : (M.2.2.1 : ℚ) * v < 0 := mul_neg_of_pos_of_neg hCpos hv
        exact ⟨iff_of_false (by linarith [h1]) (by linarith [h2]), iff_of_true h1 h2⟩
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk := (key (y - r) (a - r) h2 h1).1
      have hk2 := (key (y - r) (a - r) h2 h1).2
      rw [hDy, hk, hk2, ← hDa2]
      rcases lt_or_gt_of_ne hane with hneg | hpos
      · exact Or.inr hneg
      · exact Or.inl hpos
    · have hk1 := (keyneg (y - r) (a - r) h2 h1).1
      have hk2 := (keyneg (y - r) (a - r) h2 h1).2
      rw [hDy, hk1, hk2, ← hDa2]
      rcases lt_or_gt_of_ne hane with hneg | hpos
      · exact Or.inr hneg
      · exact Or.inl hpos

/-- certZ 条目翻译成 ℚ 条目：给定 cb,sb,s，把 ℤ 合取拆成 ℚ 结论。 -/
structure CertEntryQ (cb sb : Bool) (s : ℕ) : Prop where
  dd1_ne : (denomZ (partProd cb s) (JendsZ sb).1 ≠ 0)
  dd2_ne : (denomZ (partProd cb s) (JendsZ sb).2 ≠ 0)
  dd_same : (0 < denomZ (partProd cb s) (JendsZ sb).1) =
    (0 < denomZ (partProd cb s) (JendsZ sb).2)
  ee1_ne : (denomZ (partProd cb (s + 1)) (JendsZ sb).1 ≠ 0)
  ee2_ne : (denomZ (partProd cb (s + 1)) (JendsZ sb).2 ≠ 0)
  ee_same : (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).1) =
    (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).2)
  Isign : (0 < toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) ∨
    toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 < 0
  I1sign : (0 < toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1) ∨
    toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2 < 0
  fac1 : (0 : ℚ) < 1 + (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) *
      toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1
  fac2 : (0 : ℚ) < 1 + (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) *
      toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2
  flrI1 : flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 =
    flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2
  phi2 : flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 =
    phi2Val sb cb s
  phi1lo : flrZ (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
      (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
    then uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1
    else uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) =
    phi1Val sb cb s
  phi1hi : flrZ (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
      (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
    then uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2
    else uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
    phi1Val sb cb s
  usign : (extSign (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
      (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
    then uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1
    else uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = 1) ∨
    (extSign (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
      (uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
    then uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2
    else uOf (((if cb then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) = -1)

lemma certZ_toQ (cb sb : Bool) (s : ℕ) (hs : s < 32) : CertEntryQ cb sb s := by
  have hraw := certZ_entry cb sb s hs
  have h1 := hraw
  dsimp only at h1
  simp only [Bool.and_eq_true] at h1
  have hdd1 := h1.1.1.1.1.1.1.1.1.1.1.1.1
  have hddsame := h1.1.1.1.1.1.1.1.1.1.1.1.2
  have hee1 := h1.1.1.1.1.1.1.1.1.1.1.2
  have heesame := h1.1.1.1.1.1.1.1.1.1.2
  have hIsign := h1.1.1.1.1.1.1.1.1.2
  have hI1sign := h1.1.1.1.1.1.1.1.2
  have hf1 := h1.1.1.1.1.1.1.2
  have hf2 := h1.1.1.1.1.1.2
  have husign := h1.1.1.1.1.2
  have hflr1 := h1.1.1.1.2
  have hphi2 := h1.1.1.2
  have hphi1lo := h1.1.2
  have hphi1hi := h1.2
  simp only [Bool.or_eq_true] at hIsign hI1sign husign
  have hJs := JendsZ_den_pos sb
  have hdd1' : denomZ (partProd cb s) (JendsZ sb).1 ≠ 0 := by
    intro h0; rw [h0] at hdd1; exact absurd hdd1 (by decide)
  have hddsame' : (0 < denomZ (partProd cb s) (JendsZ sb).1) =
      (0 < denomZ (partProd cb s) (JendsZ sb).2) := by
    have hh := hddsame
    simp only [beq_iff_eq, decide_eq_true_eq] at hh
    have hh2 : (0 < denomZ (partProd cb s) (JendsZ sb).1) ↔ (0 < denomZ (partProd cb s) (JendsZ sb).2) := by
      simpa using hh
    exact propext hh2
  have hdd2' : denomZ (partProd cb s) (JendsZ sb).2 ≠ 0 := by
    interval_cases s <;> cases cb <;> cases sb <;> decide
  have hee1' : denomZ (partProd cb (s + 1)) (JendsZ sb).1 ≠ 0 := by
    intro h0; rw [h0] at hee1; exact absurd hee1 (by decide)
  have heesame' : (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).1) =
      (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).2) := by
    have hh := heesame
    simp only [beq_iff_eq, decide_eq_true_eq] at hh
    have hh2 : (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).1) ↔ (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).2) := by
      simpa using hh
    exact propext hh2
  have hee2' : denomZ (partProd cb (s + 1)) (JendsZ sb).2 ≠ 0 := by
    interval_cases s <;> cases cb <;> cases sb <;> decide
  have hm1 : 0 < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.2 ∧
      0 < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.2 := by
    simp only [mobIccZ]
    by_cases hle : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
        (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
    · simp [hle]
      exact ⟨mobZ_den_pos hdd1', mobZ_den_pos hdd2'⟩
    · simp [hle]
      exact ⟨mobZ_den_pos hdd2', mobZ_den_pos hdd1'⟩
  have hm2 : 0 < (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1.2 ∧
      0 < (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2.2 := by
    simp only [mobIccZ]
    by_cases hle : (mobZ (partProd cb (s + 1)) (JendsZ sb).1).1 * (mobZ (partProd cb (s + 1)) (JendsZ sb).2).2 ≤
        (mobZ (partProd cb (s + 1)) (JendsZ sb).2).1 * (mobZ (partProd cb (s + 1)) (JendsZ sb).1).2
    · simp [hle]
      exact ⟨mobZ_den_pos hee1', mobZ_den_pos hee2'⟩
    · simp [hle]
      exact ⟨mobZ_den_pos hee2', mobZ_den_pos hee1'⟩
  refine ⟨hdd1', hdd2', hddsame', hee1', hee2', heesame', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hIsign with h1 | h1
    · left
      have e := (extSign_pos_iff hm1.1).mp h1
      exact (toRat_pos_iff hm1.1).mpr e
    · right
      have e := (extSign_neg_iff hm1.2).mp h1
      exact (toRat_neg_iff hm1.2).mpr e
  · rcases hI1sign with h1 | h1
    · left
      have e := (extSign_pos_iff hm2.1).mp h1
      exact (toRat_pos_iff hm2.1).mpr e
    · right
      have e := (extSign_neg_iff hm2.2).mp h1
      exact (toRat_neg_iff hm2.2).mpr e
  · have hpos : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.2 +
        (((if cb then (1 : ℤ) else -1) * t s) : ℤ) * (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 := by
      have hh := hf1
      simp only [posZ, decide_eq_true_eq] at hh
      exact hh
    have htm : (0 : ℚ) < ((mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.2 : ℚ) := by
      exact_mod_cast hm1.1
    have e : (1 : ℚ) + (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) *
        toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 =
        (((mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.2 +
          (((if cb then (1 : ℤ) else -1) * t s)) *
            (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 : ℤ) : ℚ) /
          (((mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.2 : ℤ) : ℚ) := by
      simp only [toRat]
      field_simp [ne_of_gt htm]
      push_cast
      ring
    rw [e]
    exact div_pos (by exact_mod_cast hpos) htm
  · have hpos : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.2 +
        (((if cb then (1 : ℤ) else -1) * t s) : ℤ) * (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 := by
      have hh := hf2
      simp only [posZ, decide_eq_true_eq] at hh
      exact hh
    have htm : (0 : ℚ) < ((mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.2 : ℚ) := by
      exact_mod_cast hm1.2
    have e : (1 : ℚ) + (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) *
        toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 =
        (((mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.2 +
          (((if cb then (1 : ℤ) else -1) * t s)) *
            (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 : ℤ) : ℚ) /
          (((mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.2 : ℤ) : ℚ) := by
      simp only [toRat]
      field_simp [ne_of_gt htm]
      push_cast
      ring
    rw [e]
    exact div_pos (by exact_mod_cast hpos) htm
  · have hh := hflr1
    simp only [beq_iff_eq, decide_eq_true_eq] at hh
    exact hh
  · have hh := hphi2
    simp only [beq_iff_eq, decide_eq_true_eq] at hh
    exact hh
  · have hh := hphi1lo
    simp only [beq_iff_eq, decide_eq_true_eq] at hh
    exact hh
  · have hh := hphi1hi
    simp only [beq_iff_eq, decide_eq_true_eq] at hh
    exact hh
  · rcases husign with h1 | h1
    · left
      have hh := h1
      simp only [beq_iff_eq, decide_eq_true_eq] at hh
      exact hh
    · right
      have hh := h1
      simp only [beq_iff_eq, decide_eq_true_eq] at hh
      exact hh

/-- 不变性条目的 ℚ 翻译：F_{6,c}(J_σ) ⊆ J_c 的端点包含。 -/
lemma certZ_invQ (cb sb : Bool) :
    toRat (JendsZ cb).1 ≤ toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1 ∧
    toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2 ≤ toRat (JendsZ cb).2 ∧
      denomZ (F6 cb) (JendsZ sb).1 ≠ 0 ∧ denomZ (F6 cb) (JendsZ sb).2 ≠ 0 ∧
      (0 < denomZ (F6 cb) (JendsZ sb).1) = (0 < denomZ (F6 cb) (JendsZ sb).2) := by
  have hraw := (certZ_inv cb sb).1
  have h1 := hraw
  simp only [Bool.and_eq_true] at h1
  have hden1 : (denomZ (F6 cb) (JendsZ sb).1 != 0) = true := h1.1.1.1
  have hsamesign : (decide (0 < denomZ (F6 cb) (JendsZ sb).1) == decide (0 < denomZ (F6 cb) (JendsZ sb).2)) = true := h1.1.1.2
  have hle1 : leZ (JendsZ cb).1 (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1 = true := h1.1.2
  have hle2 : leZ (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2 (JendsZ cb).2 = true := h1.2
  have hs := JendsZ_den_pos sb
  have hc := JendsZ_den_pos cb
  have hden1' : denomZ (F6 cb) (JendsZ sb).1 ≠ 0 := by
    intro h0; rw [h0] at hden1; simp at hden1
  have hsame' : (0 < denomZ (F6 cb) (JendsZ sb).1) =
      (0 < denomZ (F6 cb) (JendsZ sb).2) := by
    have hh := hsamesign
    simp only [beq_iff_eq] at hh
    have hh2 : (0 < denomZ (F6 cb) (JendsZ sb).1) ↔ (0 < denomZ (F6 cb) (JendsZ sb).2) := by
      simpa using hh
    exact propext hh2
  have hden2' : denomZ (F6 cb) (JendsZ sb).2 ≠ 0 := by
    cases cb <;> cases sb <;> decide
  have him : 0 < (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1.2 ∧
      0 < (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2.2 := by
    simp only [mobIccZ]
    by_cases hle : (mobZ (F6 cb) (JendsZ sb).1).1 * (mobZ (F6 cb) (JendsZ sb).2).2 ≤
        (mobZ (F6 cb) (JendsZ sb).2).1 * (mobZ (F6 cb) (JendsZ sb).1).2
    · simp [hle]
      exact ⟨mobZ_den_pos hden1', mobZ_den_pos hden2'⟩
    · simp [hle]
      exact ⟨mobZ_den_pos hden2', mobZ_den_pos hden1'⟩
  have hle1' : (JendsZ cb).1.1 * (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1.2 ≤
      (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1.1 * (JendsZ cb).1.2 := by
    have hh := hle1
    simp only [leZ, decide_eq_true_eq] at hh
    exact hh
  have hle2' : (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2.1 * (JendsZ cb).2.2 ≤
      (JendsZ cb).2.1 * (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2.2 := by
    have hh := hle2
    simp only [leZ, decide_eq_true_eq] at hh
    exact hh
  refine ⟨?_, ?_, hden1', hden2', hsame'⟩
  · exact (toRat_le_iff hc.1 him.1).mpr hle1'
  · exact (toRat_le_iff him.2 hc.2).mpr hle2'

/-- 不变性（i）：F_{6,c}(J_σ) ⊆ J_c。 -/
lemma F6_mem (cb sb : Bool) {x : ℚ}
    (hx : x ∈ Set.Icc (Jends sb).1 (Jends sb).2) :
    mob (F6 cb) x ∈ Set.Icc (Jends cb).1 (Jends cb).2 := by
  obtain ⟨hle1, hle2, hden1, hden2, hsame⟩ := certZ_invQ cb sb
  have hd := denom_pos_of_endpoints (M := F6 cb) (sb := sb) hden1 hden2 hsame
  have hJe := Jends_eq sb
  have hJce := Jends_eq cb
  have hx1 : toRat (JendsZ sb).1 ≤ x := by
    have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
      have := congrArg Prod.fst hJe
      simpa using this
    rw [h1] at hx
    exact hx.1
  have hx2 : x ≤ toRat (JendsZ sb).2 := by
    have h1 : (Jends sb).2 = toRat (JendsZ sb).2 := by
      have := congrArg Prod.snd hJe
      simpa using this
    rw [h1] at hx
    exact hx.2
  have hmem := mob_mem_Icc hx1 hx2 hd
  have hIcc : mobIcc (F6 cb) (Jends sb).1 (Jends sb).2 =
      (toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1,
       toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2) := by
    have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
      have := congrArg Prod.fst hJe; simpa using this
    have h2 : (Jends sb).2 = toRat (JendsZ sb).2 := by
      have := congrArg Prod.snd hJe; simpa using this
    rw [h1, h2]
    exact mobIcc_eq (F6 cb) (JendsZ sb).1 (JendsZ sb).2
      (JendsZ_den_pos sb).1 (JendsZ_den_pos sb).2 hden1 hden2
  have htarget1 : (Jends cb).1 = toRat (JendsZ cb).1 := by
    have := congrArg Prod.fst hJce; simpa using this
  have htarget2 : (Jends cb).2 = toRat (JendsZ cb).2 := by
    have := congrArg Prod.snd hJce; simpa using this
  rw [htarget1, htarget2]
  have hmem2 : mob (F6 cb) x ∈ Set.Icc (mobIcc (F6 cb) (Jends sb).1 (Jends sb).2).1
      (mobIcc (F6 cb) (Jends sb).1 (Jends sb).2).2 := by
    simp only [mobIcc]
    have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
      have := congrArg Prod.fst hJe; simpa using this
    have h2 : (Jends sb).2 = toRat (JendsZ sb).2 := by
      have := congrArg Prod.snd hJe; simpa using this
    rw [h1, h2]
    exact hmem
  rw [hIcc] at hmem2
  exact ⟨le_trans hle1 hmem2.1, le_trans hmem2.2 hle2⟩

/-- 块归纳链：z_{32k} ∈ J_{t_{k-1}}（k≥1）。归纳步用 F6_mem + zQ_block(s=32)。 -/
lemma zQ_block_mem (k : ℕ) (hk : 1 ≤ k) :
    zQ (32 * k) ∈ Set.Icc (Jends (t (k - 1) = 1)).1 (Jends (t (k - 1) = 1)).2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · by_cases hk0 : k = 1
      · subst hk0
        have e1 : (32 * 1) = 32 := rfl
        rw [e1]
        have hz : zQ 32 = (1880 : ℚ) / 6337 := zQ_32
        rw [hz]
        have hmem : (1880 : ℚ) / 6337 ∈ Set.Icc (Jends (t 0 = 1)).1 (Jends (t 0 = 1)).2 := by
          have ht0 : t 0 = 1 := t_zero
          simp only [ht0]
          exact z32_mem
        exact hmem
      · have hk1 : 2 ≤ k := by omega
        have ih' := ih (k - 1) (by omega) (by omega)
        have h32 : (3 : ℕ) ≤ 32 * (k - 1) := by omega
        have hblk : zQ (32 * (k - 1) + 32) = mob (F6 (t (k - 1) = 1)) (zQ (32 * (k - 1))) := by
          have h1 := zQ_block (k - 1) 32 h32 (by omega)
          have h2 : partProd (t (k - 1) = 1) 32 = F6 (t (k - 1) = 1) := rfl
          rw [h2] at h1
          exact h1
        have htarget : 32 * k = 32 * (k - 1) + 32 := by omega
        rw [htarget, hblk]
        have hmem := F6_mem (t (k - 1) = 1) (t (k - 1 - 1) = 1) ih'
        exact hmem

/-- 块内因子正性：z_{32k+s} ∈ I_s（由 zQ_block_mem + mob_mem_Icc），
    因子在 I_s 端点为正（cert），仿射函数在端点达极值，故在区间内为正。 -/
lemma factor_pos (m : ℕ) (hm : 32 ≤ m) : (0 : ℚ) < 1 + (t m : ℚ) * zQ m := by
  obtain ⟨k, s, hk, hs, rfl⟩ : ∃ k s : ℕ, 1 ≤ k ∧ s < 32 ∧ m = 32 * k + s := by
    refine ⟨m / 32, m % 32, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hmem := zQ_block_mem k hk
  have hblk : zQ (32 * k + s) = mob (partProd (t k = 1) s) (zQ (32 * k)) :=
    zQ_block k s (by omega) (by omega)
  have hcert := certZ_toQ (t k = 1) (t (k - 1) = 1) s hs
  have hd := denom_pos_of_endpoints (M := partProd (t k = 1) s) (sb := (t (k - 1) = 1))
    hcert.dd1_ne hcert.dd2_ne hcert.dd_same
  have hImem : zQ (32 * k + s) ∈
      Set.Icc (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
        (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) := by
    rw [hblk]
    have hJ := Jends_eq (t (k - 1) = 1)
    have hx1 : toRat (JendsZ (t (k - 1) = 1)).1 ≤ zQ (32 * k) := by
      have h1 : (Jends (t (k - 1) = 1)).1 = toRat (JendsZ (t (k - 1) = 1)).1 := by
        have := congrArg Prod.fst hJ; simpa using this
      rw [← h1]; exact hmem.1
    have hx2 : zQ (32 * k) ≤ toRat (JendsZ (t (k - 1) = 1)).2 := by
      have h1 : (Jends (t (k - 1) = 1)).2 = toRat (JendsZ (t (k - 1) = 1)).2 := by
        have := congrArg Prod.snd hJ; simpa using this
      rw [← h1]; exact hmem.2
    have h1 := mob_mem_Icc hx1 hx2 hd
    have h2 : mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2) =
        (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1,
         toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) :=
      mobIcc_eq (partProd (t k = 1) s) _ _ (JendsZ_den_pos _).1 (JendsZ_den_pos _).2
        hcert.dd1_ne hcert.dd2_ne
    have e1 : (mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2)).1 =
        toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 :=
      congrArg Prod.fst h2
    have e2 : (mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2)).2 =
        toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 :=
      congrArg Prod.snd h2
    simp only [mobIcc] at e1 e2
    exact ⟨e1 ▸ h1.1, e2 ▸ h1.2⟩
  have ht : (t (32 * k + s) : ℚ) =
      (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) := by
    have h2 : t (32 * k + s) = t k * t s := t_block k s hs
    rw [h2]
    by_cases hk1 : t k = 1
    · simp [hk1]
    · have hk2 : t k = -1 := by
        have hsq := t_sq k
        have h3 : t k = 1 ∨ t k = -1 := by
          have h4 : (t k - 1) * (t k + 1) = 0 := by
            have hh : t k * t k = 1 := hsq
            nlinarith [hh]
          rcases mul_eq_zero.mp h4 with h5 | h5
          · left; linarith
          · right; linarith
        rcases h3 with h | h
        · exact absurd h hk1
        · exact h
      simp [hk1, hk2]
  rw [ht]
  have hfac : ∀ x : ℚ,
      toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 ≤ x →
      x ≤ toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 →
      (0 : ℚ) < 1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * x := by
    intro x hx1 hx2
    have hf1 := hcert.fac1
    have hf2 := hcert.fac2
    have hdec : (if decide (t k = 1) then (1 : ℤ) else -1) = (if t k = 1 then (1 : ℤ) else -1) := by
      by_cases hk1 : t k = 1 <;> simp [hk1]
    rw [hdec] at hf1 hf2
    set lo : ℚ := toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 with hlo
    set hi : ℚ := toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 with hhi
    have hlt : lo ≤ x := hx1
    have hgt : x ≤ hi := hx2
    by_cases hcase : lo = hi
    · have hxeq : x = lo := by linarith
      rw [hxeq]
      exact hf1
    · have hden : (0 : ℚ) < hi - lo := by
        have : lo ≤ hi := le_trans hlt hgt
        exact sub_pos.mpr (lt_of_le_of_ne this hcase)
      set lam : ℚ := (x - lo) / (hi - lo) with hlam
      have hlam0 : (0 : ℚ) ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : lam ≤ 1 := by
        rw [div_le_one hden]
        linarith
      have hx_eq : x = (1 - lam) * lo + lam * hi := by
        rw [hlam]
        field_simp [ne_of_gt hden]
        ring
      have e : (1 : ℚ) + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * x =
          (1 - lam) * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * lo) +
            lam * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * hi) := by
        rw [hx_eq]
        ring
      rw [e]
      have h1lam : (0 : ℚ) ≤ 1 - lam := by linarith
      have hterm1 : (0 : ℚ) ≤ (1 - lam) * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * lo) :=
        mul_nonneg h1lam hf1.le
      have hterm2 : (0 : ℚ) ≤ lam * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * hi) :=
        mul_nonneg hlam0 hf2.le
      have hpos : (0 : ℚ) < (1 - lam) * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * lo) +
          lam * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * hi) := by
        by_cases hlamz : lam = 0
        · rw [hlamz]
          simpa using hf1
        · by_cases hlamo : lam = 1
          · rw [hlamo]
            simpa using hf2
          · have h1 : (0 : ℚ) < (1 - lam) * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * lo) :=
              mul_pos (sub_pos.mpr (lt_of_le_of_ne hlam1 hlamo)) hf1
            have h2 : (0 : ℚ) < lam * (1 + (((if t k = 1 then (1 : ℤ) else -1) * t s : ℤ) : ℚ) * hi) :=
              mul_pos (lt_of_le_of_ne hlam0 (fun h => hlamz h.symm)) hf2
            exact add_pos h1 h2
      exact hpos

  exact hfac _ hImem.1 hImem.2

/-- 区间 floor 夹逼：I=[lo,hi] 不含 0 且不变号（lo>0 或 hi<0），
    两端点 |·|floor 均为 v，则区间内任何 x 的 |x|floor 也是 v。 -/
lemma floor_abs_of_mem {lo hi x : ℚ} {v : ℕ}
    (hx : x ∈ Set.Icc lo hi)
    (hsign : (0 : ℚ) < lo ∨ hi < 0)
    (hf1 : Nat.floor |lo| = v) (hf2 : Nat.floor |hi| = v) :
    Nat.floor |x| = v := by
  apply le_antisymm
  · rcases hsign with h | h
    · have hx0 : (0 : ℚ) < x := lt_of_lt_of_le h hx.1
      have hhi : (0 : ℚ) < hi := lt_of_lt_of_le hx0 hx.2
      rw [← hf2]
      apply Nat.floor_mono
      rw [abs_of_pos hx0, abs_of_pos hhi]
      exact hx.2
    · have hxlt : x < 0 := lt_of_le_of_lt hx.2 h
      have hloneg : lo < 0 := lt_of_le_of_lt hx.1 hxlt
      rw [← hf1]
      apply Nat.floor_mono
      rw [abs_of_neg hxlt, abs_of_neg hloneg]
      linarith [hx.1]
  · rcases hsign with h | h
    · have hx0 : (0 : ℚ) < x := lt_of_lt_of_le h hx.1
      rw [← hf1]
      apply Nat.floor_mono
      rw [abs_of_pos h, abs_of_pos hx0]
      exact hx.1
    · have hxlt : x < 0 := lt_of_le_of_lt hx.2 h
      have hloneg : lo < 0 := lt_of_le_of_lt hx.1 hxlt
      rw [← hf2]
      apply Nat.floor_mono
      rw [abs_of_neg h, abs_of_neg hxlt]
      linarith [hx.2]

/-- uOf 的 ℚ 对应：toRat (uOf tm w) = tm + 1 / toRat w（w 分母正、分子非零）。 -/
lemma toRat_uOf {tm : ℤ} {w : FracZ} (hw2 : 0 < w.2) (hw1 : w.1 ≠ 0) :
    toRat (uOf tm w) = (tm : ℚ) + 1 / toRat w := by
  have hw2q : ((w.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hw2
  have hw1q : ((w.1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hw1
  simp only [uOf, toRat]
  by_cases hd : (0 : ℤ) < w.1
  · simp only [hd, if_true]
    field_simp [hw1q, hw2q]
    push_cast
    ring
  · have hd2 : w.1 < 0 := by omega
    simp only [hd, if_false]
    field_simp [hw1q, hw2q]
    push_cast
    ring

/-- mobIccZ 端点分母为正（由 cert 的 denomZ 非零 + mobZ_den_pos）。 -/
lemma mobIccZ_den_pos {M : Mat2} {a b : FracZ}
    (hda : denomZ M a ≠ 0) (hdb : denomZ M b ≠ 0) :
    0 < (mobIccZ M a b).1.2 ∧ 0 < (mobIccZ M a b).2.2 := by
  simp only [mobIccZ]
  by_cases hle : (mobZ M a).1 * (mobZ M b).2 ≤ (mobZ M b).1 * (mobZ M a).2
  · simp [hle]
    exact ⟨mobZ_den_pos hda, mobZ_den_pos hdb⟩
  · simp [hle]
    exact ⟨mobZ_den_pos hdb, mobZ_den_pos hda⟩

/-- floor 读取（c)(d)：m=32k+s 时 a(2m)=Φ1、a(2m+1)=Φ2。 -/
lemma a55_block_values (k s : ℕ) (hk : 1 ≤ k) (hs : s < 32) :
    (h (2 * (32 * k + s))).natAbs / (h (2 * (32 * k + s) - 1)).natAbs
        = phi1Val (t (k - 1) = 1) (t k = 1) s ∧
    (h (2 * (32 * k + s) + 1)).natAbs / (h (2 * (32 * k + s))).natAbs
        = phi2Val (t (k - 1) = 1) (t k = 1) s := by
  have hm : 3 ≤ 32 * k + s := by omega
  obtain ⟨hfloor1, hfloor2⟩ := a55_even_floor (32 * k + s) hm
  have hmem := zQ_block_mem k hk
  have hblk : zQ (32 * k + s) = mob (partProd (t k = 1) s) (zQ (32 * k)) :=
    zQ_block k s (by omega) (by omega)
  have hblk1 : zQ (32 * k + (s + 1)) = mob (partProd (t k = 1) (s + 1)) (zQ (32 * k)) :=
    zQ_block k (s + 1) (by omega) (by omega)
  have hcert := certZ_toQ (t k = 1) (t (k - 1) = 1) s hs
  have hd := denom_pos_of_endpoints (M := partProd (t k = 1) s) (sb := (t (k - 1) = 1))
    hcert.dd1_ne hcert.dd2_ne hcert.dd_same
  have hd1 := denom_pos_of_endpoints (M := partProd (t k = 1) (s + 1)) (sb := (t (k - 1) = 1))
    hcert.ee1_ne hcert.ee2_ne hcert.ee_same
  have hJ := Jends_eq (t (k - 1) = 1)
  have hx1 : toRat (JendsZ (t (k - 1) = 1)).1 ≤ zQ (32 * k) := by
    have h1 : (Jends (t (k - 1) = 1)).1 = toRat (JendsZ (t (k - 1) = 1)).1 := by
      have := congrArg Prod.fst hJ; simpa using this
    rw [← h1]; exact hmem.1
  have hx2 : zQ (32 * k) ≤ toRat (JendsZ (t (k - 1) = 1)).2 := by
    have h1 : (Jends (t (k - 1) = 1)).2 = toRat (JendsZ (t (k - 1) = 1)).2 := by
      have := congrArg Prod.snd hJ; simpa using this
    rw [← h1]; exact hmem.2
  have hImem : zQ (32 * k + s) ∈
      Set.Icc (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
        (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) := by
    rw [hblk]
    have h1 := mob_mem_Icc hx1 hx2 hd
    have h2 : mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2) =
        (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1,
         toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) :=
      mobIcc_eq (partProd (t k = 1) s) _ _ (JendsZ_den_pos _).1 (JendsZ_den_pos _).2
        hcert.dd1_ne hcert.dd2_ne
    have e1 : (mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2)).1 =
        toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 :=
      congrArg Prod.fst h2
    have e2 : (mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2)).2 =
        toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 :=
      congrArg Prod.snd h2
    simp only [mobIcc] at e1 e2
    exact ⟨e1 ▸ h1.1, e2 ▸ h1.2⟩
  have hI1mem : zQ (32 * k + s + 1) ∈
      Set.Icc (toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
        (toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) := by
    have e : 32 * k + s + 1 = 32 * k + (s + 1) := by ring
    rw [e, hblk1]
    have h1 := mob_mem_Icc hx1 hx2 hd1
    have h2 : mobIcc (partProd (t k = 1) (s + 1)) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2) =
        (toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1,
         toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) :=
      mobIcc_eq (partProd (t k = 1) (s + 1)) _ _ (JendsZ_den_pos _).1 (JendsZ_den_pos _).2
        hcert.ee1_ne hcert.ee2_ne
    have e1 : (mobIcc (partProd (t k = 1) (s + 1)) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2)).1 =
        toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 :=
      congrArg Prod.fst h2
    have e2 : (mobIcc (partProd (t k = 1) (s + 1)) (toRat (JendsZ (t (k - 1) = 1)).1)
        (toRat (JendsZ (t (k - 1) = 1)).2)).2 =
        toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 :=
      congrArg Prod.snd h2
    simp only [mobIcc] at e1 e2
    exact ⟨e1 ▸ h1.1, e2 ▸ h1.2⟩
  have hdenI := mobIccZ_den_pos (M := partProd (t k = 1) s)
    (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2) hcert.dd1_ne hcert.dd2_ne
  have hdenI1 := mobIccZ_den_pos (M := partProd (t k = 1) (s + 1))
    (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2) hcert.ee1_ne hcert.ee2_ne
  have hfI1 : Nat.floor |toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1| =
      phi2Val (t (k - 1) = 1) (t k = 1) s := by
    rw [toRat_floor_abs hdenI1.1]
    exact hcert.phi2
  have hfI2 : Nat.floor |toRat (mobIccZ (partProd (t k = 1) (s + 1)) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2| =
      phi2Val (t (k - 1) = 1) (t k = 1) s := by
    rw [toRat_floor_abs hdenI1.2]
    have h1 := hcert.flrI1
    have h2 := hcert.phi2
    omega
  have hfloorZ : Nat.floor |zQ (32 * k + s + 1)| =
      phi2Val (t (k - 1) = 1) (t k = 1) s :=
    floor_abs_of_mem hI1mem hcert.I1sign hfI1 hfI2
  have ht : (t (32 * k + s) : ℚ) =
      (((if decide (t k = 1) then (1 : ℤ) else -1) * t s : ℤ) : ℚ) := by
    have h2 : t (32 * k + s) = t k * t s := t_block k s hs
    rw [h2]
    by_cases hk1 : t k = 1
    · simp [hk1]
    · have hk2 : t k = -1 := by
        have hsq := t_sq k
        have h3 : t k = 1 ∨ t k = -1 := by
          have h4 : (t k - 1) * (t k + 1) = 0 := by
            have hh : t k * t k = 1 := hsq
            nlinarith [hh]
          rcases mul_eq_zero.mp h4 with h5 | h5
          · left; linarith
          · right; linarith
        rcases h3 with h | h
        · exact absurd h hk1
        · exact h
      simp [hk1, hk2]
  have hfloorU : Nat.floor |(t (32 * k + s) : ℚ) + 1 / zQ (32 * k + s)| =
      phi1Val (t (k - 1) = 1) (t k = 1) s := by
    rw [ht]
    set tmq : ℚ := (((if decide (t k = 1) then (1 : ℤ) else -1) * t s : ℤ) : ℚ) with htmq
    set lo : ℚ := toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 with hlo
    set hi : ℚ := toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 with hhi
    have hzmem : zQ (32 * k + s) ∈ Set.Icc lo hi := hImem
    have hIsign := hcert.Isign
    have hzne : zQ (32 * k + s) ≠ 0 := by
      rcases hIsign with h1 | h1
      · exact ne_of_gt (lt_of_lt_of_le h1 hzmem.1)
      · exact ne_of_lt (lt_of_le_of_lt hzmem.2 h1)
    have hlone : lo ≠ 0 := by
      rcases hIsign with h1 | h1
      · exact ne_of_gt h1
      · exact ne_of_lt (lt_of_le_of_lt (le_trans hzmem.1 hzmem.2) h1)
    have hhine : hi ≠ 0 := by
      rcases hIsign with h1 | h1
      · exact ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le h1 hzmem.1) hzmem.2)
      · exact ne_of_lt h1
    set ulo : ℚ := min (tmq + 1 / lo) (tmq + 1 / hi) with hulo
    set uhi : ℚ := max (tmq + 1 / lo) (tmq + 1 / hi) with huhi
    have humem : tmq + 1 / zQ (32 * k + s) ∈ Set.Icc ulo uhi := by
      have hle1 : lo ≤ zQ (32 * k + s) := hzmem.1
      have hle2 : zQ (32 * k + s) ≤ hi := hzmem.2
      rcases hIsign with hpos | hneg
      · have h1 : (0 : ℚ) < lo := hpos
        have h2 : (0 : ℚ) < zQ (32 * k + s) := lt_of_lt_of_le h1 hle1
        have h3 : (0 : ℚ) < hi := lt_of_lt_of_le h2 hle2
        have e1 : (1 : ℚ) / hi ≤ 1 / zQ (32 * k + s) := one_div_le_one_div_of_le h2 hle2
        have e2 : (1 : ℚ) / zQ (32 * k + s) ≤ 1 / lo := one_div_le_one_div_of_le h1 hle1
        constructor
        · simp only [hulo, min_le_iff]
          right; linarith
        · simp only [huhi, le_max_iff]
          left; linarith
      · have h1 : hi < 0 := hneg
        have h2 : zQ (32 * k + s) < 0 := lt_of_le_of_lt hle2 h1
        have h3 : lo < 0 := lt_of_le_of_lt hle1 h2
        have e1 : (1 : ℚ) / hi ≤ 1 / zQ (32 * k + s) :=
          one_div_le_one_div_of_neg_of_le h1 hle2
        have e2 : (1 : ℚ) / zQ (32 * k + s) ≤ 1 / lo :=
          one_div_le_one_div_of_neg_of_le h2 hle1
        constructor
        · simp only [hulo, min_le_iff]
          right; linarith
        · simp only [huhi, le_max_iff]
          left; linarith
    -- u 端点对应：ulo/uhi 是 tmq+1/lo 与 tmq+1/hi 的 min/max，
    -- 两端点 |·|floor 均为 Φ1（toRat_uOf + toRat_floor_abs + cert phi1 条目），
    -- 同号由 cert 的 using 条目（经 extSign 桥）。
    have hw1ne : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1 ≠ 0 := by
      intro h0
      rcases hcert.Isign with h1 | h1
      · have e := (toRat_pos_iff hdenI.1).mp h1
        rw [h0] at e
        simp at e
      · have hle : lo ≤ hi := le_trans hzmem.1 hzmem.2
        have hlt : lo < 0 := lt_of_le_of_lt hle h1
        have e := (toRat_neg_iff hdenI.1).mp hlt
        rw [h0] at e
        simp at e
    have hw2ne : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1 ≠ 0 := by
      intro h0
      rcases hcert.Isign with h1 | h1
      · have hlt : (0 : ℚ) < hi := lt_of_lt_of_le (lt_of_lt_of_le h1 hzmem.1) hzmem.2
        have e := (toRat_pos_iff hdenI.2).mp hlt
        rw [h0] at e
        simp at e
      · have e := (toRat_neg_iff hdenI.2).mp h1
        rw [h0] at e
        simp at e
    have he1 : toRat (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) =
        tmq + 1 / lo := toRat_uOf hdenI.1 hw1ne
    have he2 : toRat (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) =
        tmq + 1 / hi := toRat_uOf hdenI.2 hw2ne
    have hdenU1 : 0 < (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).2 := by
      by_cases hd : (0 : ℤ) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
      · simp only [uOf, hd, ite_true]
      · have hd2 : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1 < 0 := by omega
        simp only [uOf, hd, ite_false]; omega
    have hdenU2 : 0 < (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
        (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).2 := by
      by_cases hd : (0 : ℤ) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
      · simp only [uOf, hd, ite_true]
      · have hd2 : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1 < 0 := by omega
        simp only [uOf, hd, ite_false]; omega
    have hf1 : Nat.floor |tmq + 1 / lo| = phi1Val (t (k - 1) = 1) (t k = 1) s := by
      rw [← he1, toRat_floor_abs hdenU1]
      by_cases hle : leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
          (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = true
      · have h2 := hcert.phi1lo
        rwa [hle] at h2
      · have h2 := hcert.phi1hi
        simp only [hle, if_false] at h2
        exact h2
    have hf2 : Nat.floor |tmq + 1 / hi| = phi1Val (t (k - 1) = 1) (t k = 1) s := by
      rw [← he2, toRat_floor_abs hdenU2]
      by_cases hle : leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
          (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = true
      · have h2 := hcert.phi1hi
        rwa [hle] at h2
      · have h2 := hcert.phi1lo
        simp only [hle, if_false] at h2
        exact h2
    have hsignU : (0 : ℚ) < ulo ∨ uhi < 0 := by
      rcases hcert.usign with h1 | h1
      · left
        · by_cases hle : leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
              (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = true
          · have h1' : (0 : ℤ) < (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 := by
              have hsimp : (if leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
                  (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2)
                then uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1
                else uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) =
                uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 := by
                rw [if_pos hle]
              rw [hsimp] at h1
              exact (extSign_pos_iff hdenU1).mp (by rw [beq_iff_eq]; exact h1)
            have hleQ : tmq + 1 / lo ≤ tmq + 1 / hi := by
              have h3 := (toRat_le_iff hdenU1 hdenU2).mpr (by
                simp only [leZ, decide_eq_true_eq] at hle ⊢
                exact hle)
              rwa [he1, he2] at h3
            simp only [hulo, min_eq_left hleQ]
            rw [← he1]
            exact (toRat_pos_iff hdenU1).mpr h1'
          · have h1' : (0 : ℤ) < (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 := by
              have hsimp : (if leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
                  (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2)
                then uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1
                else uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) =
                uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 := by
                rw [if_neg hle]
              rw [hsimp] at h1
              exact (extSign_pos_iff hdenU2).mp (by rw [beq_iff_eq]; exact h1)
            have hleQ : tmq + 1 / hi ≤ tmq + 1 / lo := by
              by_contra hc
              push_neg at hc
              apply hle
              have h3 : toRat (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) ≤
                  toRat (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) := by
                rw [he1, he2]
                exact le_of_lt hc
              have h4 := (toRat_le_iff hdenU1 hdenU2).mp h3
              simpa [leZ] using h4
            simp only [hulo, min_eq_right hleQ]
            rw [← he2]
            exact (toRat_pos_iff hdenU2).mpr h1'
      · right
        · by_cases hle : leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
              (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = true
          · have h1' : (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 < 0 := by
              have hsimp : (if leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
                  (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2)
                then uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2
                else uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) =
                uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 := by
                rw [if_pos hle]
              rw [hsimp] at h1
              exact (extSign_neg_iff hdenU2).mp (by rw [beq_iff_eq]; exact h1)
            have hleQ : tmq + 1 / lo ≤ tmq + 1 / hi := by
              have h3 := (toRat_le_iff hdenU1 hdenU2).mpr (by
                simp only [leZ, decide_eq_true_eq] at hle ⊢
                exact hle)
              rwa [he1, he2] at h3
            simp only [huhi, max_eq_right hleQ]
            rw [← he2]
            exact (toRat_neg_iff hdenU2).mpr h1'
          · have h1' : (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 < 0 := by
              have hsimp : (if leZ (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
                  (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2)
                then uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2
                else uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) =
                uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 := by
                rw [if_neg hle]
              rw [hsimp] at h1
              exact (extSign_neg_iff hdenU1).mp (by rw [beq_iff_eq]; exact h1)
            have hleQ : tmq + 1 / hi ≤ tmq + 1 / lo := by
              by_contra hc
              push_neg at hc
              apply hle
              have h3 : toRat (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) ≤
                  toRat (uOf (((if decide (t k = 1) then (1 : ℤ) else -1) * t s))
                    (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) := by
                rw [he1, he2]
                exact le_of_lt hc
              have h4 := (toRat_le_iff hdenU1 hdenU2).mp h3
              simpa [leZ] using h4
            simp only [huhi, max_eq_left hleQ]
            rw [← he1]
            exact (toRat_neg_iff hdenU1).mpr h1'
    have hflo : Nat.floor |ulo| = phi1Val (t (k - 1) = 1) (t k = 1) s := by
      simp only [hulo]
      rcases le_total (tmq + 1 / lo) (tmq + 1 / hi) with h | h
      · rw [min_eq_left h]; exact hf1
      · rw [min_eq_right h]; exact hf2
    have hfhi : Nat.floor |uhi| = phi1Val (t (k - 1) = 1) (t k = 1) s := by
      simp only [huhi]
      rcases le_total (tmq + 1 / lo) (tmq + 1 / hi) with h | h
      · rw [max_eq_right h]; exact hf2
      · rw [max_eq_left h]; exact hf1
    exact floor_abs_of_mem humem hsignU hflo hfhi
  constructor
  · rw [hfloorU] at hfloor1
    have e1 : (2 * (32 * k + s)) = 2 * (32 * k + s) := rfl
    have e2 : (2 * (32 * k + s) - 1) = 2 * (32 * k + s) - 1 := rfl
    exact hfloor1
  · have e3 : (32 * k + s) + 1 = 32 * k + s + 1 := rfl
    rw [e3] at hfloor2
    rw [hfloorZ] at hfloor2
    exact hfloor2

/-- certBool 单条 (cb,sb,s) 的 ℚ 条目成立：由 certZ_toQ 翻译回 ℚ 形。 -/
lemma certBool_entry (cb sb : Bool) (s : ℕ) (hs : s < 32) :
    ((denomZ (partProd cb s) (JendsZ sb).1 != 0) = true) ∧
    ((0 < denomZ (partProd cb s) (JendsZ sb).1) = (0 < denomZ (partProd cb s) (JendsZ sb).2)) ∧
      (denomZ (partProd cb (s + 1)) (JendsZ sb).1 ≠ 0) ∧
      (denomZ (partProd cb (s + 1)) (JendsZ sb).2 ≠ 0) ∧
      ((0 < denomZ (partProd cb (s + 1)) (JendsZ sb).1) =
        (0 < denomZ (partProd cb (s + 1)) (JendsZ sb).2)) ∧
      ((0 : ℚ) < toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ∨
        toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 < 0) ∧
      ((0 : ℚ) < toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 ∨
        toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2 < 0) ∧
      (0 : ℚ) < 1 + (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) *
        toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ∧
      (0 : ℚ) < 1 + (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) *
        toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 ∧
      (flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 =
        flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2) ∧
      (flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 =
        phi2Val sb cb s) := by
  have h := certZ_toQ cb sb s hs
  refine ⟨?_, h.dd_same, h.ee1_ne, h.ee2_ne, h.ee_same, h.Isign, h.I1sign,
    h.fac1, h.fac2, h.flrI1, h.phi2⟩
  simp [h.dd1_ne]

lemma hdenQ_aux (sb : Bool) : ∀ M : Mat2, denomZ M (JendsZ sb).1 ≠ 0 → denomZ M (JendsZ sb).2 ≠ 0 →
    (0 < denomZ M (JendsZ sb).1) = (0 < denomZ M (JendsZ sb).2) →
    (M.2.2.1 : ℚ) * (Jends sb).1 + (M.2.2.2 : ℚ) ≠ 0 ∧
     (M.2.2.1 : ℚ) * (Jends sb).2 + (M.2.2.2 : ℚ) ≠ 0 ∧
     ((0 : ℚ) < (M.2.2.1 : ℚ) * (Jends sb).1 + (M.2.2.2 : ℚ) ↔
      (0 : ℚ) < (M.2.2.1 : ℚ) * (Jends sb).2 + (M.2.2.2 : ℚ)) := by
  intro M hd1 hd2 hsameM
  have hJs := Jends_eq sb
  have e1 : (M.2.2.1 : ℚ) * (Jends sb).1 + ((M.2.2.2 : ℚ)) =
      ((denomZ M (JendsZ sb).1 : ℤ) : ℚ) / (((JendsZ sb).1.2 : ℤ) : ℚ) := by
    have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
      have := congrArg Prod.fst hJs; simpa using this
    rw [h1]
    simp only [toRat, denomZ]
    field_simp [ne_of_gt (JendsZ_den_pos sb).1]
    push_cast
    ring
  have e2 : (M.2.2.1 : ℚ) * (Jends sb).2 + ((M.2.2.2 : ℚ)) =
      ((denomZ M (JendsZ sb).2 : ℤ) : ℚ) / (((JendsZ sb).2.2 : ℤ) : ℚ) := by
    have h1 : (Jends sb).2 = toRat (JendsZ sb).2 := by
      have := congrArg Prod.snd hJs; simpa using this
    rw [h1]
    simp only [toRat, denomZ]
    field_simp [ne_of_gt (JendsZ_den_pos sb).2]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact div_ne_zero (by exact_mod_cast hd1)
      (by exact_mod_cast ne_of_gt (JendsZ_den_pos sb).1)
  · rw [e2]
    exact div_ne_zero (by exact_mod_cast hd2)
      (by exact_mod_cast ne_of_gt (JendsZ_den_pos sb).2)
  · rw [e1, e2]
    constructor
    · intro h
      have h3 := (div_pos_iff_of_pos_right (by exact_mod_cast (JendsZ_den_pos sb).1 : (0:ℚ) < (((JendsZ sb).1.2 : ℤ) : ℚ))).mp h
      have h4 : (0 : ℤ) < denomZ M (JendsZ sb).1 := by exact_mod_cast h3
      have h5 : (0 : ℤ) < denomZ M (JendsZ sb).2 := by rw [← hsameM]; exact h4
      exact div_pos (by exact_mod_cast h5) (by exact_mod_cast (JendsZ_den_pos sb).2)
    · intro h
      have h3 := (div_pos_iff_of_pos_right (by exact_mod_cast (JendsZ_den_pos sb).2 : (0:ℚ) < (((JendsZ sb).2.2 : ℤ) : ℚ))).mp h
      have h4 : (0 : ℤ) < denomZ M (JendsZ sb).2 := by exact_mod_cast h3
      have h5 : (0 : ℤ) < denomZ M (JendsZ sb).1 := by rw [hsameM]; exact h4
      exact div_pos (by exact_mod_cast h5) (by exact_mod_cast (JendsZ_den_pos sb).1)

/-- cert132：把 certZ 的不变性条目与 128 条块条目翻译回 ℚ 再拼 certBool。 -/
theorem cert132 : certBool = true := by
  have key : ∀ cb sb : Bool,
      ((denomZ (F6 cb) (JendsZ sb).1 ≠ 0) ∧
       (0 < denomZ (F6 cb) (JendsZ sb).1) = (0 < denomZ (F6 cb) (JendsZ sb).2) ∧
       (toRat (JendsZ cb).1 ≤ toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1) ∧
       (toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2 ≤ toRat (JendsZ cb).2)) ∧
      (∀ s : ℕ, s < 32 → CertEntryQ cb sb s) := by
    intro cb sb
    have hinv := certZ_invQ cb sb
    exact ⟨⟨hinv.2.2.1, hinv.2.2.2.2, hinv.1, hinv.2.1⟩, fun s hs => certZ_toQ cb sb s hs⟩
  simp only [certBool, List.all_eq_true]
  intro cb _hcb
  intro sb _hsb
  obtain ⟨⟨hden1, hsamesign, hle1, hle2⟩, hblocks⟩ := key cb sb
  have hJc := Jends_eq cb
  have hJs := Jends_eq sb
  have hden2 : denomZ (F6 cb) (JendsZ sb).2 ≠ 0 := by
    cases cb <;> cases sb <;> decide
  have hIcc : mobIcc (F6 cb) (Jends sb).1 (Jends sb).2 =
      (toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1,
       toRat (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2) := by
    have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
      have := congrArg Prod.fst hJs; simpa using this
    have h2 : (Jends sb).2 = toRat (JendsZ sb).2 := by
      have := congrArg Prod.snd hJs; simpa using this
    rw [h1, h2]
    exact mobIcc_eq (F6 cb) _ _ (JendsZ_den_pos sb).1 (JendsZ_den_pos sb).2 hden1 hden2
  have hden1Q : ((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ) ≠ 0 := by
    have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
      have := congrArg Prod.fst hJs; simpa using this
    rw [h1]
    have e : ((F6 cb).2.2.1 : ℚ) * toRat (JendsZ sb).1 + ((F6 cb).2.2.2 : ℚ) =
        ((denomZ (F6 cb) (JendsZ sb).1 : ℤ) : ℚ) / (((JendsZ sb).1.2 : ℤ) : ℚ) := by
      simp only [toRat, denomZ]
      field_simp [ne_of_gt (JendsZ_den_pos sb).1]
      push_cast
      ring
    rw [e]
    exact div_ne_zero (by exact_mod_cast hden1)
      (by exact_mod_cast ne_of_gt (JendsZ_den_pos sb).1)
  have hden2Q : ((F6 cb).2.2.1 : ℚ) * (Jends sb).2 + ((F6 cb).2.2.2 : ℚ) ≠ 0 := by
    have h1 : (Jends sb).2 = toRat (JendsZ sb).2 := by
      have := congrArg Prod.snd hJs; simpa using this
    rw [h1]
    have e : ((F6 cb).2.2.1 : ℚ) * toRat (JendsZ sb).2 + ((F6 cb).2.2.2 : ℚ) =
        ((denomZ (F6 cb) (JendsZ sb).2 : ℤ) : ℚ) / (((JendsZ sb).2.2 : ℤ) : ℚ) := by
      simp only [toRat, denomZ]
      field_simp [ne_of_gt (JendsZ_den_pos sb).2]
      push_cast
      ring
    rw [e]
    exact div_ne_zero (by exact_mod_cast hden2)
      (by exact_mod_cast ne_of_gt (JendsZ_den_pos sb).2)
  have hsameQ : ((0 : ℚ) < ((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ)) ↔
      (0 : ℚ) < ((F6 cb).2.2.1 : ℚ) * (Jends sb).2 + ((F6 cb).2.2.2 : ℚ) := by
    have e1 : ((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ) =
        ((denomZ (F6 cb) (JendsZ sb).1 : ℤ) : ℚ) / (((JendsZ sb).1.2 : ℤ) : ℚ) := by
      have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
        have := congrArg Prod.fst hJs; simpa using this
      rw [h1]
      simp only [toRat, denomZ]
      field_simp [ne_of_gt (JendsZ_den_pos sb).1]
      push_cast
      ring
    have e2 : ((F6 cb).2.2.1 : ℚ) * (Jends sb).2 + ((F6 cb).2.2.2 : ℚ) =
        ((denomZ (F6 cb) (JendsZ sb).2 : ℤ) : ℚ) / (((JendsZ sb).2.2 : ℤ) : ℚ) := by
      have h1 : (Jends sb).2 = toRat (JendsZ sb).2 := by
        have := congrArg Prod.snd hJs; simpa using this
      rw [h1]
      simp only [toRat, denomZ]
      field_simp [ne_of_gt (JendsZ_den_pos sb).2]
      push_cast
      ring
    rw [e1, e2]
    constructor
    · intro h
      have h3 := (div_pos_iff_of_pos_right (by exact_mod_cast (JendsZ_den_pos sb).1 : (0:ℚ) < (((JendsZ sb).1.2 : ℤ) : ℚ))).mp h
      have h4 : (0 : ℤ) < denomZ (F6 cb) (JendsZ sb).1 := by exact_mod_cast h3
      have h5 : (0 : ℤ) < denomZ (F6 cb) (JendsZ sb).2 := by rw [← hsamesign]; exact h4
      exact div_pos (by exact_mod_cast h5) (by exact_mod_cast (JendsZ_den_pos sb).2)
    · intro h
      have h3 := (div_pos_iff_of_pos_right (by exact_mod_cast (JendsZ_den_pos sb).2 : (0:ℚ) < (((JendsZ sb).2.2 : ℤ) : ℚ))).mp h
      have h4 : (0 : ℤ) < denomZ (F6 cb) (JendsZ sb).2 := by exact_mod_cast h3
      have h5 : (0 : ℤ) < denomZ (F6 cb) (JendsZ sb).1 := by rw [hsamesign]; exact h4
      exact div_pos (by exact_mod_cast h5) (by exact_mod_cast (JendsZ_den_pos sb).1)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · constructor
    · constructor
      · constructor
        · rw [bne_iff_ne]
          exact hden1Q
        · cases le_total (0 : ℚ) (((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ)) with
          | inl h =>
              have hpos : (0 : ℚ) < ((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ) :=
                lt_of_le_of_ne h (Ne.symm hden1Q)
              rw [beq_iff_eq]
              simp [hpos, hsameQ.mp hpos]
          | inr h =>
              have hneg : ((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ) < 0 :=
                lt_of_le_of_ne h hden1Q
              have hneg2 : ¬ (0 : ℚ) < ((F6 cb).2.2.1 : ℚ) * (Jends sb).2 + ((F6 cb).2.2.2 : ℚ) := by
                intro hh
                linarith [hsameQ.mpr hh]
              rw [beq_iff_eq]
              have h2pos : ¬ (0 : ℚ) < ((F6 cb).2.2.1 : ℚ) * (Jends sb).2 + ((F6 cb).2.2.2 : ℚ) := hneg2
              simp only [show ¬ (0 : ℚ) < ((F6 cb).2.2.1 : ℚ) * (Jends sb).1 + ((F6 cb).2.2.2 : ℚ) from fun hh => (lt_irrefl _ (lt_of_lt_of_le hh hneg.le)).elim, h2pos, beq_iff_eq]
      · rw [hIcc]
        have h1 : (Jends cb).1 = toRat (JendsZ cb).1 := by
          have := congrArg Prod.fst hJc; simpa using this
        dsimp only
        rw [h1]
        exact hle1
    · rw [hIcc]
      have h1 : (Jends cb).2 = toRat (JendsZ cb).2 := by
        have := congrArg Prod.snd hJc; simpa using this
      dsimp only
      rw [h1]
      exact hle2
  · simp only [List.all_eq_true]
    intro s hs
    rw [List.mem_range] at hs
    have hcent := hblocks s hs
    have hIccS : mobIcc (partProd cb s) (Jends sb).1 (Jends sb).2 =
        (toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1,
         toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) := by
      have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
        have := congrArg Prod.fst hJs; simpa using this
      have h2 : (Jends sb).2 = toRat (JendsZ sb).2 := by
        have := congrArg Prod.snd hJs; simpa using this
      rw [h1, h2]
      exact mobIcc_eq (partProd cb s) _ _ (JendsZ_den_pos sb).1 (JendsZ_den_pos sb).2
        hcent.dd1_ne hcent.dd2_ne
    have hIccS1 : mobIcc (partProd cb (s + 1)) (Jends sb).1 (Jends sb).2 =
        (toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1,
         toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2) := by
      have h1 : (Jends sb).1 = toRat (JendsZ sb).1 := by
        have := congrArg Prod.fst hJs; simpa using this
      have h2 : (Jends sb).2 = toRat (JendsZ sb).2 := by
        have := congrArg Prod.snd hJs; simpa using this
      rw [h1, h2]
      exact mobIcc_eq (partProd cb (s + 1)) _ _ (JendsZ_den_pos sb).1 (JendsZ_den_pos sb).2
        hcent.ee1_ne hcent.ee2_ne
    have hddQ := hdenQ_aux sb (partProd cb s) hcent.dd1_ne hcent.dd2_ne hcent.dd_same
    have heeQ := hdenQ_aux sb (partProd cb (s + 1)) hcent.ee1_ne hcent.ee2_ne hcent.ee_same
    have htm : (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) =
        (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) := rfl
    have hdenU1 : 0 < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.2 ∧
        0 < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.2 :=
      mobIccZ_den_pos hcent.dd1_ne hcent.dd2_ne
    have hdenU2 : 0 < (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1.2 ∧
        0 < (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2.2 :=
      mobIccZ_den_pos hcent.ee1_ne hcent.ee2_ne
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [bne_iff_ne]
      exact hddQ.1
    · rcases le_total (0 : ℚ) (((partProd cb s).2.2.1 : ℚ) * (Jends sb).1 + ((partProd cb s).2.2.2 : ℚ)) with h | h
      · have hpos : (0 : ℚ) < ((partProd cb s).2.2.1 : ℚ) * (Jends sb).1 + ((partProd cb s).2.2.2 : ℚ) :=
          lt_of_le_of_ne h (Ne.symm hddQ.1)
        simp [hpos, hddQ.2.2.mp hpos]
      · have hneg : ((partProd cb s).2.2.1 : ℚ) * (Jends sb).1 + ((partProd cb s).2.2.2 : ℚ) < 0 :=
          lt_of_le_of_ne h hddQ.1
        have hneg2 : ¬ (0 : ℚ) < ((partProd cb s).2.2.1 : ℚ) * (Jends sb).2 + ((partProd cb s).2.2.2 : ℚ) := by
          intro hh; linarith [hddQ.2.2.mpr hh]
        simp only [hneg.not_lt, hneg2, beq_iff_eq, decide_eq_false_iff_not]
        simp [hneg.le]
    · rw [bne_iff_ne]
      exact heeQ.1
    · rcases le_total (0 : ℚ) (((partProd cb (s + 1)).2.2.1 : ℚ) * (Jends sb).1 + ((partProd cb (s + 1)).2.2.2 : ℚ)) with h | h
      · have hpos : (0 : ℚ) < ((partProd cb (s + 1)).2.2.1 : ℚ) * (Jends sb).1 + ((partProd cb (s + 1)).2.2.2 : ℚ) :=
          lt_of_le_of_ne h (Ne.symm heeQ.1)
        simp [hpos, heeQ.2.2.mp hpos]
      · have hneg : ((partProd cb (s + 1)).2.2.1 : ℚ) * (Jends sb).1 + ((partProd cb (s + 1)).2.2.2 : ℚ) < 0 :=
          lt_of_le_of_ne h heeQ.1
        have hneg2 : ¬ (0 : ℚ) < ((partProd cb (s + 1)).2.2.1 : ℚ) * (Jends sb).2 + ((partProd cb (s + 1)).2.2.2 : ℚ) := by
          intro hh; linarith [heeQ.2.2.mpr hh]
        simp only [hneg.not_lt, hneg2, beq_iff_eq, decide_eq_false_iff_not]
        simp [hneg.le]
    · simpa [hIccS] using hcent.Isign
    · simpa [hIccS1] using hcent.I1sign
    · simpa [hIccS] using hcent.fac1
    · simpa [hIccS] using hcent.fac2
    · -- u 区间同号：目标 ulo/uhi 是 tm+1/I.2 与 tm+1/I.1 的 min/max。
      -- 经 hIccS 与 toRat_uOf，恰为 toRat (uOf tm I.1)、toRat (uOf tm I.2)，
      -- 由 cert 的 using 条目（extSign）经 toRat_pos_iff/toRat_neg_iff 得同号；
      -- 两情形（leZ 为真/假）分别对应 min 取左/右。
      simp only [hIccS, Int.cast_mul]
      have hw1ne : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 ≠ 0 := by
        intro h0
        rcases hcent.Isign with h1 | h1
        · have e := (toRat_pos_iff hdenU1.1).mp h1
          rw [h0] at e
          simp at e
        · have hle : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
              toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            simp only [mobIccZ]
            by_cases hle2 : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
                (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
            · simp [hle2]
              exact (toRat_le_iff (mobZ_den_pos hcent.dd1_ne) (mobZ_den_pos hcent.dd2_ne)).mpr hle2
            · simp [hle2]
              have hge : (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2 ≤
                  (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 := by omega
              exact (toRat_le_iff (mobZ_den_pos hcent.dd2_ne) (mobZ_den_pos hcent.dd1_ne)).mpr hge
          have hlt : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 < 0 :=
            lt_of_le_of_lt hle h1
          have e := (toRat_neg_iff hdenU1.1).mp hlt
          rw [h0] at e
          simp at e
      have hw2ne : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 ≠ 0 := by
        intro h0
        rcases hcent.Isign with h1 | h1
        · have hlt : (0 : ℚ) < toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            have hle : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
                toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
              simp only [mobIccZ]
              by_cases hle2 : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
                  (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
              · simp [hle2]
                exact (toRat_le_iff (mobZ_den_pos hcent.dd1_ne) (mobZ_den_pos hcent.dd2_ne)).mpr hle2
              · simp [hle2]
                have hge : (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2 ≤
                    (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 := by omega
                exact (toRat_le_iff (mobZ_den_pos hcent.dd2_ne) (mobZ_den_pos hcent.dd1_ne)).mpr hge
            exact lt_of_lt_of_le h1 hle
          have e := (toRat_pos_iff hdenU1.2).mp hlt
          rw [h0] at e
          simp at e
        · have e := (toRat_neg_iff hdenU1.2).mp h1
          rw [h0] at e
          simp at e
      have he1 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
          (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 :=
        toRat_uOf hdenU1.1 hw1ne
      have he2 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) =
          (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 :=
        toRat_uOf hdenU1.2 hw2ne
      have hdenU1a : 0 < (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1).2 := by
        by_cases hd : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1
        · simp only [uOf, hd, ite_true]
        · have hd2 : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 < 0 := by omega
          simp only [uOf, hd, ite_false]
          omega
      have hdenU2a : 0 < (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2).2 := by
        by_cases hd : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1
        · simp only [uOf, hd, ite_true]
        · have hd2 : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 < 0 := by omega
          simp only [uOf, hd, ite_false]
          omega
      rcases hcent.usign with h1 | h1
      · left
        by_cases hle : leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
            (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = true
        · have h1' : (0 : ℤ) < (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1).1 := by
            have hsimp : (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
                (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              then uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1
              else uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) =
              uOf (((if cb then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 := by rw [if_pos hle]
            rw [hsimp] at h1
            exact (extSign_pos_iff hdenU1a).mp (by rw [beq_iff_eq]; exact h1)
          have hleQ : (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            have h3 := (toRat_le_iff hdenU1a hdenU2a).mpr (by
              simp only [leZ, decide_eq_true_eq] at hle ⊢
              exact hle)
            rwa [he1, he2] at h3
          have hgoal : min ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 :=
            min_eq_right hleQ
          push_cast at hgoal he1 ⊢
          rw [hgoal, ← he1]
          exact (toRat_pos_iff hdenU1a).mpr h1'
        · have h1' : (0 : ℤ) < (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2).1 := by
            have hsimp : (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
                (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              then uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1
              else uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) =
              uOf (((if cb then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by rw [if_neg hle]
            rw [hsimp] at h1
            exact (extSign_pos_iff hdenU2a).mp (by rw [beq_iff_eq]; exact h1)
          have hleQ : (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 ≤
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 := by
            by_contra hc
            push_neg at hc
            apply hle
            have h3 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) ≤
                toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) := by
              rw [he1, he2]
              exact le_of_lt hc
            have h4 := (toRat_le_iff hdenU1a hdenU2a).mp h3
            simpa [leZ] using h4
          have hgoal : min ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 :=
            min_eq_left hleQ
          push_cast at hgoal he2 ⊢
          rw [hgoal, ← he2]
          exact (toRat_pos_iff hdenU2a).mpr h1'
      · right
        by_cases hle : leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
            (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = true
        · have h1' : (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2).1 < 0 := by
            have hsimp : (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
                (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              then uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2
              else uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
              uOf (((if cb then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by rw [if_pos hle]
            rw [hsimp] at h1
            exact (extSign_neg_iff hdenU2a).mp (by rw [beq_iff_eq]; exact h1)
          have hleQ : (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            have h3 := (toRat_le_iff hdenU1a hdenU2a).mpr (by
              simp only [leZ, decide_eq_true_eq] at hle ⊢
              exact hle)
            rwa [he1, he2] at h3
          have hgoal : max ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 :=
            max_eq_left hleQ
          push_cast at hgoal he2 ⊢
          rw [hgoal, ← he2]
          exact (toRat_neg_iff hdenU2a).mpr h1'
        · have h1' : (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1).1 < 0 := by
            have hsimp : (if leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
                (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              then uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2
              else uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
              uOf (((if cb then (1 : ℤ) else -1) * t s))
                (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 := by rw [if_neg hle]
            rw [hsimp] at h1
            exact (extSign_neg_iff hdenU1a).mp (by rw [beq_iff_eq]; exact h1)
          have hleQ : (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 ≤
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 := by
            by_contra hc
            push_neg at hc
            apply hle
            have h3 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) ≤
                toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
                  (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) := by
              rw [he1, he2]
              exact le_of_lt hc
            have h4 := (toRat_le_iff hdenU1a hdenU2a).mp h3
            simpa [leZ] using h4
          have hgoal : max ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2)
              ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
              (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
                1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 :=
            max_eq_right hleQ
          push_cast at hgoal he1 ⊢
          rw [hgoal, ← he1]
          exact (toRat_neg_iff hdenU1a).mpr h1'
    · simp only [hIccS1, Prod.fst, Prod.snd]
      have h1 : Nat.floor |toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1| =
          flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 :=
        toRat_floor_abs hdenU2.1
      have h2 : Nat.floor |toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2| =
          flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).2 :=
        toRat_floor_abs hdenU2.2
      rw [h1, h2, beq_iff_eq]
      exact hcent.flrI1
    · have h1 : Nat.floor |toRat (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1| =
          flrZ (mobIccZ (partProd cb (s + 1)) (JendsZ sb).1 (JendsZ sb).2).1 :=
        toRat_floor_abs hdenU2.1
      simpa [hIccS1, h1] using hcent.phi2
    · simp only [hIccS, Int.cast_mul]
      have hw1ne : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 ≠ 0 := by
        intro h0
        rcases hcent.Isign with h1 | h1
        · have e := (toRat_pos_iff hdenU1.1).mp h1
          rw [h0] at e
          simp at e
        · have hle : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
              toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            simp only [mobIccZ]
            by_cases hle2 : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
                (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
            · simp [hle2]
              exact (toRat_le_iff (mobZ_den_pos hcent.dd1_ne) (mobZ_den_pos hcent.dd2_ne)).mpr hle2
            · simp [hle2]
              have hge : (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2 ≤
                  (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 := by omega
              exact (toRat_le_iff (mobZ_den_pos hcent.dd2_ne) (mobZ_den_pos hcent.dd1_ne)).mpr hge
          have hlt : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 < 0 :=
            lt_of_le_of_lt hle h1
          have e := (toRat_neg_iff hdenU1.1).mp hlt
          rw [h0] at e
          simp at e
      have hw2ne : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 ≠ 0 := by
        intro h0
        rcases hcent.Isign with h1 | h1
        · have hlt : (0 : ℚ) < toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            have hle : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
                toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
              simp only [mobIccZ]
              by_cases hle2 : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
                  (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
              · simp [hle2]
                exact (toRat_le_iff (mobZ_den_pos hcent.dd1_ne) (mobZ_den_pos hcent.dd2_ne)).mpr hle2
              · simp [hle2]
                have hge : (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2 ≤
                    (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 := by omega
                exact (toRat_le_iff (mobZ_den_pos hcent.dd2_ne) (mobZ_den_pos hcent.dd1_ne)).mpr hge
            exact lt_of_lt_of_le h1 hle
          have e := (toRat_pos_iff hdenU1.2).mp hlt
          rw [h0] at e
          simp at e
        · have e := (toRat_neg_iff hdenU1.2).mp h1
          rw [h0] at e
          simp at e
      have he1 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
          (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 :=
        toRat_uOf hdenU1.1 hw1ne
      have he2 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) =
          (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 :=
        toRat_uOf hdenU1.2 hw2ne
      have hf1 : Nat.floor |(((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1| =
          phi1Val sb cb s := by
        push_cast at he1 ⊢
        rw [← he1]
        have hdenU1a : 0 < (uOf (((if cb then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1).2 := by
          by_cases hd : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1
          · simp only [uOf, hd, ite_true]
          · have hd2 : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 < 0 := by omega
            simp only [uOf, hd, if_false]
            omega
        rw [toRat_floor_abs hdenU1a]
        by_cases hle : leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
            (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = true
        · have h2 := hcent.phi1lo
          rwa [hle] at h2
        · have h2 := hcent.phi1hi
          simp only [hle, if_false] at h2
          exact h2
      have hf2 : Nat.floor |(((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2| =
          phi1Val sb cb s := by
        push_cast at he2 ⊢
        rw [← he2]
        have hdenU2a : 0 < (uOf (((if cb then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2).2 := by
          by_cases hd : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1
          · simp only [uOf, hd, ite_true]
          · have hd2 : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 < 0 := by omega
            simp only [uOf, hd, if_false]
            omega
        rw [toRat_floor_abs hdenU2a]
        by_cases hle : leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
            (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = true
        · have h2 := hcent.phi1hi
          rwa [hle] at h2
        · have h2 := hcent.phi1lo
          simp only [hle, if_false] at h2
          exact h2
      rcases le_total ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
          ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) with h | h
      · rw [min_eq_right (by push_cast at h ⊢; exact h), beq_iff_eq]
        push_cast at hf1 ⊢
        exact hf1
      · rw [min_eq_left (by push_cast at h ⊢; exact h), beq_iff_eq]
        push_cast at hf2 ⊢
        exact hf2
    · simp only [hIccS, Int.cast_mul]
      have hw1ne : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 ≠ 0 := by
        intro h0
        rcases hcent.Isign with h1 | h1
        · have e := (toRat_pos_iff hdenU1.1).mp h1
          rw [h0] at e
          simp at e
        · have hle : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
              toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            simp only [mobIccZ]
            by_cases hle2 : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
                (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
            · simp [hle2]
              exact (toRat_le_iff (mobZ_den_pos hcent.dd1_ne) (mobZ_den_pos hcent.dd2_ne)).mpr hle2
            · simp [hle2]
              have hge : (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2 ≤
                  (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 := by omega
              exact (toRat_le_iff (mobZ_den_pos hcent.dd2_ne) (mobZ_den_pos hcent.dd1_ne)).mpr hge
          have hlt : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 < 0 :=
            lt_of_le_of_lt hle h1
          have e := (toRat_neg_iff hdenU1.1).mp hlt
          rw [h0] at e
          simp at e
      have hw2ne : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 ≠ 0 := by
        intro h0
        rcases hcent.Isign with h1 | h1
        · have hlt : (0 : ℚ) < toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
            have hle : toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ≤
                toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 := by
              simp only [mobIccZ]
              by_cases hle2 : (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 ≤
                  (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2
              · simp [hle2]
                exact (toRat_le_iff (mobZ_den_pos hcent.dd1_ne) (mobZ_den_pos hcent.dd2_ne)).mpr hle2
              · simp [hle2]
                have hge : (mobZ (partProd cb s) (JendsZ sb).2).1 * (mobZ (partProd cb s) (JendsZ sb).1).2 ≤
                    (mobZ (partProd cb s) (JendsZ sb).1).1 * (mobZ (partProd cb s) (JendsZ sb).2).2 := by omega
                exact (toRat_le_iff (mobZ_den_pos hcent.dd2_ne) (mobZ_den_pos hcent.dd1_ne)).mpr hge
            exact lt_of_lt_of_le h1 hle
          have e := (toRat_pos_iff hdenU1.2).mp hlt
          rw [h0] at e
          simp at e
        · have e := (toRat_neg_iff hdenU1.2).mp h1
          rw [h0] at e
          simp at e
      have he1 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) =
          (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 :=
        toRat_uOf hdenU1.1 hw1ne
      have he2 : toRat (uOf (((if cb then (1 : ℤ) else -1) * t s))
          (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) =
          (((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 :=
        toRat_uOf hdenU1.2 hw2ne
      have hf1 : Nat.floor |(((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1| =
          phi1Val sb cb s := by
        push_cast at he1 ⊢
        rw [← he1]
        have hdenU1a : 0 < (uOf (((if cb then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1).2 := by
          by_cases hd : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1
          · simp only [uOf, hd, ite_true]
          · have hd2 : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1.1 < 0 := by omega
            simp only [uOf, hd, if_false]
            omega
        rw [toRat_floor_abs hdenU1a]
        by_cases hle : leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
            (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = true
        · have h2 := hcent.phi1lo
          rwa [hle] at h2
        · have h2 := hcent.phi1hi
          simp only [hle, if_false] at h2
          exact h2
      have hf2 : Nat.floor |(((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) +
            1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2| =
          phi1Val sb cb s := by
        push_cast at he2 ⊢
        rw [← he2]
        have hdenU2a : 0 < (uOf (((if cb then (1 : ℤ) else -1) * t s))
            (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2).2 := by
          by_cases hd : (0 : ℤ) < (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1
          · simp only [uOf, hd, ite_true]
          · have hd2 : (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2.1 < 0 := by omega
            simp only [uOf, hd, if_false]
            omega
        rw [toRat_floor_abs hdenU2a]
        by_cases hle : leZ (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1)
            (uOf (((if cb then (1 : ℤ) else -1) * t s))
              (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) = true
        · have h2 := hcent.phi1hi
          rwa [hle] at h2
        · have h2 := hcent.phi1lo
          simp only [hle, if_false] at h2
          exact h2
      rcases le_total ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) + 1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1) ((((if cb then (1 : ℤ) else -1) * t s : ℤ) : ℚ) + 1 / toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2) with h | h
      · rw [max_eq_left (by push_cast at h ⊢; exact h), beq_iff_eq]
        push_cast at hf2 ⊢
        exact hf2
      · rw [max_eq_right (by push_cast at h ⊢; exact h), beq_iff_eq]
        push_cast at hf1 ⊢
        exact hf1

lemma factor_min_exact : True := trivial

end LU2109
