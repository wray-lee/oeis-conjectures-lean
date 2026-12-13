import Proofs.EJC_28_3_P12
import Proofs.TD_Defs

/-!
# r40 定理 DD：冻结定义（逐字照冻结件 `.scratch/r40-dd/stmt-frozen.lean`）

`occDD`、`XDD`、`LDD`、`scDD` 与冻结件逐字相同（compare.py 核对）。
主定理 `sc_dd` 在 `DD_Main`，此处不含。`mem_LDD_iff` 为 paper (mem)。
-/

namespace DD

open EJC28P12

/-- `occDD b d n`：`rep_b(n)` 中块 `dd` 的可重叠出现次数，取
`Nat.digits b n` 的相邻对计数：`TD.occTDList d (Nat.digits b n)`。
复用 `TD.occTDList`：它已对任意数字 `c` 参数化（相邻数字对均为 `c` 的
可重叠出现次数，如 `[d, d, d]` 计 2 次），从 MSD-first 或 LSD-first
看相邻对集合相同，故计数与方向无关。对应 `verify2.py` 的
`occ_dd_direct(q, b, d)`：`q = 0` 时 `Nat.digits b 0 = []`、计数 0，
与 `occ_dd_direct` 的 `q == 0` 支一致。 -/
def occDD (b d n : ℕ) : ℕ :=
  TD.occTDList d (Nat.digits b n)

/-- `XDD b d M R = {n | occDD b d n % M = R}`：`occDD` 计数模 `M` 的
集合，对应 `TASK-proof.md` 的 `X_{b,d,M,R}`。 -/
def XDD (b d M R : ℕ) : Set ℕ := {n | occDD b d n % M = R}

/-- `LDD b d M R m r`：语言 `0* · rep_b(mX + r)`，照 `TD.LTD` 的写法以
`XDD b d M R` 代入。成员即存在 `n ∈ XDD b d M R` 使 `val b w = m * n + r`。
`d = b − 1` 时 `LDD b (b − 1) M R m r = TD.LTD b M R m r`（见
`LDD_b_sub_one`），因为此时 `occDD b (b − 1) = TD.occTD b`。 -/
def LDD (b d M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XDD b d M R, val b w = m * n + r}

/-- `scDD b d M k z r`：定理 DD 右端公式，与 `verify2.py` 的
`candidate(b, d, k, z, M, r)` 逐支对应（签名参数顺序按任务书
`scDD b d M k z r`），其中 `t1 = k * d / b`、`t2 = k * (d + 1) / b`：

- `z = 0` 支：`M * (k + 1) + M·[t1 < t2 < k] + 2·[t1 < r < t2]`；
- `z ≥ 1` 支：`a = r / b ^ (z − 1)`、`r0 = r / b ^ z`，返回
  `M * (k + 1) + M·[t1 < t2 < k] + 2·[t1 < r0 < t2] +
  z * (1 + [k * d ≤ a < k * (d + 1)])`。

`[t1 < t2 < k]` 项只有在 `t1 < t2` 且 `t2 < k` 时才加 `M`；`1 ≤ d ≤ b − 2`
时 `t2 < k` 恒成立，与 `candidate` 的 `[t2 > t1]` 等价；`d = b − 1` 时
`t2 = k`，该项为 0，与定理 TD 一致（见模块说明）。公式与 `R` 无关，
故签名不含 `R`。只用自然数除法/`if` 等可计算构造。 -/
def scDD (b d M k z r : ℕ) : ℕ :=
  let t1 := k * d / b
  let t2 := k * (d + 1) / b
  let base := M * (k + 1) + (if t1 < t2 ∧ t2 < k then M else 0)
  if z = 0 then
    base + (if t1 < r ∧ r < t2 then 2 else 0)
  else
    let a := r / b ^ (z - 1)
    let r0 := r / b ^ z
    base + (if t1 < r0 ∧ r0 < t2 then 2 else 0) +
      z * (1 + (if k * d ≤ a ∧ a < k * (d + 1) then 1 else 0))

/-- 成员判定（paper (mem)）：`n ∈ mX+r` 当且仅当两条件。 -/
theorem mem_LDD_iff (b d M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ LDD b d M R m r ↔ val b w % m = r ∧ occDD b d (val b w / m) % M = R := by
  constructor
  · rintro ⟨n, hn, hval⟩
    constructor
    · rw [hval, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hr
    · have hvdiv : val b w / m = n := by
        rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
      rw [hvdiv, hn]
  · rintro ⟨hmod, hcnt⟩
    refine ⟨val b w / m, ?_, ?_⟩
    · exact hcnt
    · conv_lhs => rw [← Nat.mod_add_div (val b w) m]
      omega

end DD
