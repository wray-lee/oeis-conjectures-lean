import Proofs.EJC_28_3_P12_NcA_Defs

/-!
# r32 定理 I 冻结定义（c ≠ 0、gcd(k, b) > 1 且 B_b(k) ∣ b）

定义 `dSetI`、`epsI`、`scI` 与 `.scratch/r32-nc-cne0/stmt-frozen.lean`
逐字相同（不含主定理；主定理在 `EJC_28_3_P12_NcI_Main`）。
复用 `EJC_28_3_P12_NcA_Defs` 的 `bPart`。
-/

namespace EJC28P12

/-- `dSetI b c k`：集合 `D = {β < K0 : g_β 非恒定且取到 c0}`，其中
`B = bPart b k`、`K0 = k / B`、`Q1 = b / B`、`c0 = c % Q1`，
`g_β(d) = ⌊(βb + d) / k⌋`。与 `stmt.py` 的 `Dset(b, k, c)` 中 D 的构造
逐分支对应：记 `lo = g_β(0) = (β * b) / k`、
`hi = g_β(b - 1) = (β * b + b - 1) / k`，β 入选当且仅当
`lo ≤ c0 ≤ hi ∧ lo < hi`（对应 Python 的 `lo <= c0 <= hi and lo < hi`；
`lo < hi` 即 g_β 在 0 ≤ d < b 上非恒定）。域外（k = 0、Q1 = 0 等）时
自然数除法与取模给出垃圾值，主定理假设（2 ≤ b、0 < k、B ∣ b 蕴含
Q1 ≥ 1）已排除。 -/
def dSetI (b c k : ℕ) : Finset ℕ :=
  let B := bPart b k
  let K0 := k / B
  let Q1 := b / B
  let c0 := c % Q1
  (Finset.range K0).filter fun beta =>
    (beta * b) / k ≤ c0 ∧ c0 ≤ (beta * b + b - 1) / k ∧
      (beta * b) / k < (beta * b + b - 1) / k

/-- `epsI b c k a0`：修正项 ε'，与 `stmt.py` 的 `predict` 中 ε' 行
逐分支对应。记 `a0 = r0`、`ar = a0 / K0`、`br = a0 % K0`（即 Python 的
`ar, br = divmod(r0, K0)`）、`c1 = c / Q1`；ε' = 1 当且仅当
`br ∉ D`，或（`ar ≠ c1` 且 `B ≥ 3`），否则为 0。`a0` 是
`scI` 在调用处传入的 `r / b ^ j`。 -/
def epsI (b c k a0 : ℕ) : ℕ :=
  let B := bPart b k
  let K0 := k / B
  let Q1 := b / B
  let c1 := c / Q1
  let ar := a0 / K0
  let br := a0 % K0
  if br ∉ dSetI b c k ∨ (ar ≠ c1 ∧ 3 ≤ B) then 1 else 0

/-- `scI b c M k j r`：定理 I 的右端公式 `M * (K0 + |D|) + ε' + j`，
与 `stmt.py` 的 `predict(b, c, M, k, j, r)` 返回值逐项对应，其中
`a0 = r / b ^ j = ⌊r / b^j⌋`、`|D| = (dSetI b c k).card` 在调用处展开。
公式与 R 无关，故签名不含 R。 -/
def scI (b c M k j r : ℕ) : ℕ :=
  let B := bPart b k
  let K0 := k / B
  let a0 := r / b ^ j
  M * (K0 + (dSetI b c k).card) + epsI b c k a0 + j

end EJC28P12
