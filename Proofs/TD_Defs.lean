import Proofs.EJC_28_3_P12

/-!
# r38 定理 TD：冻结定义（逐字照冻结件）

`occTDList`、`occTD`、`XTD`、`LTD`、`scTD` 与 `.scratch/r38-td/stmt-frozen.lean`
逐字相同（compare.py 核对）。主定理 `sc_td` 在 `TD_Main`，此处不含。
`mem_LTD_iff` 为成员判定（paper (mem)），仿 `RS.mem_LRS_iff`。
-/

namespace TD

open EJC28P12

/-- `occTDList c l`：`Nat` 数位列表 `l` 中相邻数字对均为 `c` 的可重叠
出现次数（如 `[c, c, c]` 计 2 次）。从 MSD-first 或 LSD-first 看相邻对
集合相同，故计数与方向无关。 -/
def occTDList (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if x = c ∧ y = c then 1 else 0) + occTDList c (y :: rest)

/-- `occTD b n`：`rep_b(n)` 中块 `(b-1)(b-1)` 的可重叠出现次数，取
`Nat.digits b n` 的相邻对计数（`occTDList (b-1)`）。对应 `indep.py` 的
`occ_b(q, b, w)`（`w = (b-1, b-1)`，数位串中与 `w` 相等的滑动子串个数）：
`n = 0` 时 `Nat.digits b 0 = []`、计数 0，与 `occ_b` 的 `q == 0` 支一致。
另一写法（数满足 `n / b ^ j % (b * b) = b * b - 1` 的 `j`）只放检查模块，
在 `b ∈ {3, 4, 5}`、`n < 3000` 上以 `#eval` 核对两种写法相等（不进本冻结件）。 -/
def occTD (b n : ℕ) : ℕ :=
  occTDList (b - 1) (Nat.digits b n)

/-- `XTD b M R = {n | occTD b n % M = R}`：`occTD` 计数模 `M` 的集合，
对应 `indep.py` 中 `occ_b(x, b, (b-1, b-1)) % M == R` 的集合 X。 -/
def XTD (b M R : ℕ) : Set ℕ := {n | occTD b n % M = R}

/-- `LTD b M R m r`：语言 `0* · rep_b(mX + r)`，照 `EJC28P12.L` 的写法以
`XTD b M R` 代入。成员即存在 `n ∈ XTD b M R` 使 `val b w = m * n + r`。 -/
def LTD (b M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XTD b M R, val b w = m * n + r}

/-- `scTD b M k z r`：定理 TD 右端公式，与 `indep.py` 的
`pred(b, k, z, M, r)` 逐支对应（签名参数顺序按任务书 `scTD b M k z r`），
其中 `t = k * (b - 1) / b`：

- `z = 0` 支：`M * (k + 1) + (2 if r > t else 0)`，Lean 侧写为
  `if t < r then 2 else 0`（`>` 与翻转的 `<` 同义）；
- `z ≥ 1` 支：`a = r / b ^ (z - 1)`，修正项
  `z * (1 + (1 if a ≥ k * (b - 1) else 0)) + (2 if a ≥ b * (t + 1) else 0)`，
  Lean 侧把 `≥` 写成翻转的 `≤`，返回 `M * (k + 1) + e`。

公式与 `R` 无关，故签名不含 `R`。只用自然数除法/`if` 等可计算构造。 -/
def scTD (b M k z r : ℕ) : ℕ :=
  let t := k * (b - 1) / b
  if z = 0 then
    M * (k + 1) + (if t < r then 2 else 0)
  else
    let a := r / b ^ (z - 1)
    M * (k + 1) +
      (z * (1 + (if k * (b - 1) ≤ a then 1 else 0)) +
        (if b * (t + 1) ≤ a then 2 else 0))

/-- 成员判定（paper (mem)）：`n ∈ mX+r` 当且仅当两条件。 -/
theorem mem_LTD_iff (b M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ LTD b M R m r ↔ val b w % m = r ∧ occTD b (val b w / m) % M = R := by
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

end TD
