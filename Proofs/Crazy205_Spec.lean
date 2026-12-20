/-!
Mella-Pasotti, "A Conjecture on the Crazy Knight's Tour Problem"
(arXiv:2311.09054v2; 本地提取文本 crazy.txt). k=205 残留的冻结规格
(gate-0 修复版, 替换 r135 被驳回的 frozen.lean 草案, 见 r135 judge 报告第 2 节).

口径声明 (对原文 Conjecture 2.3 的弱化, 不是 Conjecture 2.3 本身):
* k 固定为 205: 定义按一般 k 写以便逐句对应原文, 目标陈述 Crazy205Target 中 k=205;
* 只冻结充分性 (⇐) 方向: 一切奇 n>=205 存在 E 型解. 必要性 (原文 Prop 2.1:
  有解则 |F(A)| 为奇) 不在证明负担内, 不在此陈述;
* 目标取 E 型 (C≡1, R 由 E 决定) 形式, 与归约 Prop 3.1/Cor 3.2 及传播 Thm 2.4
  的组装路径一致; Conjecture 2.3 (⇐) 的一般解存在性是其推论, 不另立陈述.
* 原文 sr/sc 复用字母 k 表示步长, 本文件步长一律用列表下标位移, 不与参数 k 混淆.
本文件只有定义与 Prop 陈述, 无定理; crazyStep 为可计算函数, 实例核查在 Crazy_Probe 的 decide 中.
-/

namespace Crazy205Spec

/-- 原文 Sec.2: "for every i ∈[1, n] we define the i-th diagonal D_i as the set of
cells: D_i = {(i, 1), (i + 1, 2), . . . , (i −1, n)}" 及 "F(A) = ∪_{i=1}^k D_i".
格 (i,j)∈D_d 当且仅当 (i-j) mod n = d-1 (1≤d≤k), 故并集 iff (i-j) mod n < k;
1≤i,j≤n 时以 (i+n-j)%n 计算该余数 (论文口径, 非镜像). -/
def filledB (n k i j : Nat) : Bool := decide ((i + n - j) % n < k)

def Filled (n k i j : Nat) : Prop := filledB n k i j = true

/-- D_d 的公式形 (d∈[1,n]): (i-j) mod n = d-1. D_1 即主对角线. -/
def Di (n d i j : Nat) : Prop := (i + n - j) % n = d - 1

def OnD1 (n i j : Nat) : Prop := Di n 1 i j

/-- 原文 Sec.1: "we define the row successor sr((i, j)) to be (i, j + k) where
k ≥1 is the minimum integer such that (i, j + k) ∈F(A)" (原文 k 此处为步长).
行 i 的 filled 列 (1..n 增序); rowStep 取 r_i 方向的下一 filled 列. -/
def filledInRow (n k i : Nat) : List Nat :=
  (List.range' 1 n).filter fun j => filledB n k i j

def rowStep (n k : Nat) (R : Nat → Int) (i j : Nat) : Nat :=
  let cols := filledInRow n k i
  if R i = -1 then
    cols.getD ((cols.idxOf j + cols.length - 1) % cols.length) j
  else
    cols.getD ((cols.idxOf j + 1) % cols.length) j

/-- 原文 Sec.1: "Similarly we define the column successor sc((i, j)) to be
(i + k, j) where k ≥1 is the minimum integer such that (i + k, j) ∈F(A)".
列 j 的 filled 行 (1..n 增序); colStep 取 c_j 方向的下一 filled 行. -/
def filledInCol (n k j : Nat) : List Nat :=
  (List.range' 1 n).filter fun i => filledB n k i j

def colStep (n k : Nat) (C : Nat → Int) (i j : Nat) : Nat :=
  let rows := filledInCol n k j
  if C j = -1 then
    rows.getD ((rows.idxOf i + rows.length - 1) % rows.length) i
  else
    rows.getD ((rows.idxOf i + 1) % rows.length) i

/-- 原文 Sec.1: "Given two vectors R = (r1, . . . , rm) ∈{−1, 1}^m and
C = (c1, . . . , cn) ∈{−1, 1}^n" (方置情形 m:=n). 本文件 R,C : Nat → Int,
只在 [1,n] 上要求取 ±1, 域外取值不进入陈述. -/
def IsSign (n : Nat) (R : Nat → Int) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → R i = 1 ∨ R i = -1

/-- 原文 Sec.1, S_{R,C} 四式 ((i,j)∈F(A), 行步到达 (i,j′)):
sc(sr((i,j))) if ri=1, cj′=1; sc(sr⁻¹((i,j))) if ri=−1, cj′=1;
sc⁻¹(sr((i,j))) if ri=1, cj′=−1; sc⁻¹(sr⁻¹((i,j))) if ri=−1, cj′=−1.
解释句: "from the position (i, j) we move first in the i-th row following the
direction of ri and then, from the arrival position (i, j′), we move in the
j′-th column in direction of cj′". 先行后列, 列方向由到达列 j′ 的 c_{j′} 决定.
函数在全部 Nat×Nat 上有公式值; 在 Filled 格 (±1 向量下) 上才是 F(A) 上的置换. -/
def crazyStep (n k : Nat) (R C : Nat → Int) (p : Nat × Nat) : Nat × Nat :=
  let j' := rowStep n k R p.1 p.2
  (colStep n k C p.1 j', j')

/-- 原文 Sec.1: "For any (i, j) ∈F(A), let L(i, j) := ((i, j), S_{R,C}((i, j)),
S^2_{R,C}((i, j)), . . . , S^p_{R,C}((i, j))), where p is the minimum positive
integer such that S^{p+1}_{R,C}((i, j)) = (i, j), namely L(i, j) is the orbit
of (i, j) with respect to S_{R,C}." 以及解定义 "if there exist R, C such that
for any (i, j) ∈F(A), L(i, j) covers F(A)" (全称口径).
Covers: 每个 filled 格都出现在 (i,j) 的迭代轨道中. -/
def orbitIter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => f (orbitIter f t x)

def Covers (n k : Nat) (R C : Nat → Int) (i j : Nat) : Prop :=
  ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Filled n k a b →
    ∃ t, orbitIter (crazyStep n k R C) t (i, j) = (a, b)

/-- 原文 Sec.1 解定义 (全称式): "determine if there exist R ∈{−1, 1}^m and
C ∈{−1, 1}^n such that for any (i, j) ∈F(A), L(i, j) covers F(A)". -/
def IsSolution (n k : Nat) (R C : Nat → Int) : Prop :=
  IsSign n R ∧ IsSign n C ∧
    ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → Filled n k i j →
      Covers n k R C i j

/-- 原文 Sec.3: "given a set of indexes E = {e1, . . . , ew} ⊂[1, n], with
e1 < e2 < . . . < ew, we choose R such that ri = −1 if i ∈E, 1 if i ∉E, and
C = (1, . . . , 1). If E is a set of indexes such that the corresponding
sequence R and C ≡1 solve P(A), then we say that E solves P(A)."
E 以 List Nat 表示, 成员判定用 contains. -/
def rFromE (E : List Nat) (i : Nat) : Int :=
  if E.contains i then -1 else 1

def SolvesE (n k : Nat) (E : List Nat) : Prop :=
  IsSolution n k (rFromE E) (fun _ => 1)

/-- 原文 Conjecture 2.3: "Let A be a cyclically k-diagonal array of order n.
There exists a solution to P(A) if and only if n and k are odd integers with
n ≥k ≥3." 本文件只冻 k=205 的 (⇐) 充分性 E 型形式 (见文件头弱化声明):
g=1 由 Thm 5.1、每 g 的 n≡g (mod 204) 类由 Prop 6.3、其余 35 类由初段基例经
Thm 2.4 传播的证明路线见 r136 修复报告, 不写进陈述本身. -/
def Crazy205Target : Prop :=
  ∀ n : Nat, n % 2 = 1 → 205 ≤ n → ∃ E : List Nat, SolvesE n 205 E

end Crazy205Spec
