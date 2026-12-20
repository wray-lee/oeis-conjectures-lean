import Proofs.Crazy205_Spec

/-!
Mella-Pasotti, "A Conjecture on the Crazy Knight's Tour Problem" (arXiv:2311.09054v2),
(6.1): 对 k ≤ 245, k ∉ {205, 211, 217, 221, 225, 229, 237, 241} 已有解;
本文件冻结这八个残留 k 的目标陈述. 定义全部沿用 Crazy205_Spec (按一般 k 写).

口径与 Crazy205Target 相同: 只冻充分性 (⇐) 的 E 型形式 (C ≡ 1, R 由 E 决定);
必要性 (原文 Prop 2.1) 不在此陈述. CrazyKTarget 205 与 Crazy205Target 逐字同形.
本文件只有定义, 无定理.
-/

namespace CrazyResidualSpec
open Crazy205Spec

/-- 对固定奇数 k: 一切奇 n ≥ k 存在 E 型解. -/
def CrazyKTarget (k : Nat) : Prop :=
  ∀ n : Nat, n % 2 = 1 → k ≤ n → ∃ E : List Nat, SolvesE n k E

/-- 原文 (6.1) 排除的八个 k 全部成立. -/
def CrazyResidualTarget : Prop :=
  ∀ k ∈ [205, 211, 217, 221, 225, 229, 237, 241], CrazyKTarget k

end CrazyResidualSpec
