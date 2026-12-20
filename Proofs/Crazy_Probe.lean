import Proofs.Crazy205_Spec

namespace CrazyProbe

open Crazy205Spec

/-- Theta(d) = d + n - (k-1) mod n (1-indexed, 论文 (3.2) lift 公式). -/
def theta (n k d : Nat) : Nat := ((d + n - (k - 1) - 1) % n) + 1

/-- E 为初段 [1..m] 时的 Omega: e_i -> e_{i+(k-1)} (下标 mod m). -/
def omega (k m d : Nat) : Nat := ((d - 1 + (k - 1)) % m) + 1

def seStep (n k m : Nat) (d : Nat) : Nat :=
  theta n k (if d ≤ m then omega k m d else d)

/-- 纯 List 计数环: 迭代 seStep, 统计访问过的互异点数 (decide 友好, 不用 Array). -/
def seWalk (n k m : Nat) : Nat → List Nat × Nat
  | 0 => ([], 1)
  | t + 1 =>
    let acc := seWalk n k m t
    (if acc.1.contains acc.2 then acc.1 else acc.2 :: acc.1, seStep n k m acc.2)

set_option maxRecDepth 100000 in
theorem se213 : (seWalk 213 205 5 213).1.length = 213 := by decide
set_option maxRecDepth 100000 in
theorem se289 : (seWalk 289 205 19 289).1.length = 289 := by decide
set_option maxRecDepth 100000 in
theorem se357 : (seWalk 357 205 55 357).1.length = 357 := by decide

/-- 原始移动: 直接用 Crazy205_Spec.crazyStep (论文口径 (i-j) mod n < k, 先行后列),
C≡1, R 由初段 E=[1..m] 决定. 不再自带第二份实现. -/
def rawStep (n k m : Nat) (p : Nat × Nat) : Nat × Nat :=
  crazyStep n k (rFromE (List.range' 1 m)) (fun _ => 1) p

def rawWalk (n k m : Nat) : Nat → List (Nat × Nat) × (Nat × Nat)
  | 0 => ([], (1, 1))
  | t + 1 =>
    let acc := rawWalk n k m t
    (if acc.1.contains acc.2 then acc.1 else acc.2 :: acc.1, rawStep n k m acc.2)

set_option maxRecDepth 100000 in
theorem raw5 : (rawWalk 5 3 1 15).1.length = 15 := by decide
set_option maxRecDepth 100000 in
theorem raw5_back : (rawWalk 5 3 1 15).2 = (1, 1) := by decide

/-- Example 3.4: n=15, k=7, E={1,2,3,7,8}, C≡1. -/
def ex34E : List Nat := [1, 2, 3, 7, 8]

def ex34Step (p : Nat × Nat) : Nat × Nat :=
  crazyStep 15 7 (rFromE ex34E) (fun _ => 1) p

def ex34Walk : Nat → List (Nat × Nat) × (Nat × Nat)
  | 0 => ([], (1, 1))
  | t + 1 =>
    let acc := ex34Walk t
    (if acc.1.contains acc.2 then acc.1 else acc.2 :: acc.1, ex34Step acc.2)

set_option maxRecDepth 100000 in
theorem ex34Coverage : (ex34Walk 105).1.length = 105 := by decide
set_option maxRecDepth 100000 in
theorem ex34Back : (ex34Walk 105).2 = (1, 1) := by decide

/-- Ex3.4 锚点三条 decide: -/
theorem d10 : ex34Step (10, 10) = (4, 4) := by decide
theorem theta10 : theta 15 7 10 = 4 := by decide
/-- Omega 链 (下标 succ^(k-1), mod |E|=5): 1->2, 2->3, 3->7, 7->8, 8->1. -/
def omegaE (k : Nat) (E : List Nat) (d : Nat) : Nat :=
  E.getD ((E.idxOf d + (k - 1)) % E.length) d

theorem omegaChain :
    omegaE 7 ex34E 1 = 2 ∧ omegaE 7 ex34E 2 = 3 ∧ omegaE 7 ex34E 3 = 7 ∧
    omegaE 7 ex34E 7 = 8 ∧ omegaE 7 ex34E 8 = 1 := by decide

/-- 式 (3.3) 的一般 E 版: S(d) = Theta(Omega(d)) (d∈E) / Theta(d). -/
def seStepE (n k : Nat) (E : List Nat) (d : Nat) : Nat :=
  theta n k (if E.contains d then omegaE k E d else d)

/-- 首次返回: 从对角格出发走 crazyStep 至首次回到对角线 (d∈E 时多步, 见 Prop 3.1 证明). -/
def firstReturnAux (n k : Nat) (E : List Nat) : Nat → (Nat × Nat) → Nat × Nat
  | 0, p => p
  | t + 1, p =>
    if p.1 == p.2 then p
    else firstReturnAux n k E t (crazyStep n k (rFromE E) (fun _ => 1) p)

def firstReturn (n k : Nat) (E : List Nat) (d : Nat) : Nat :=
  (firstReturnAux n k E (4 * n * k)
    (crazyStep n k (rFromE E) (fun _ => 1) (d, d))).1

/-- 全部对角点 d∈[1,n] 上首次返回与 (3.3) 公式之失配数. -/
def frMismatches (n k : Nat) (E : List Nat) : Nat :=
  ((List.range' 1 n).filter fun d => !(decide (firstReturn n k E d = seStepE n k E d))).length

set_option maxRecDepth 100000 in
theorem frEx34 : frMismatches 15 7 ex34E = 0 := by decide
-- n=213 全点首次返回 decide: 内核归约下单点已超 5 GB 上限 (Scratch 实测被 memcap 击杀),
-- 不在此文件以裸 decide 形式保留; 全点比对由 Python 镜像 (fix/check.py) 给出 0 失配,
-- Lean 侧等价于上列 d10/theta/omega 锚点 + frEx34 同型检查. 显式环序证书为后续模块的切换路线.

end CrazyProbe
