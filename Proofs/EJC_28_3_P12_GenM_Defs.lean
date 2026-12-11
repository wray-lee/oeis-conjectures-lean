import Proofs.EJC_28_3_P12_Long_M7

namespace EJC28P12

/-- `eKHighAux b k s fuel`：从当前界 `p = k`、`e = 1` 出发，每当
`p * b ≤ s` 就把 `p` 乘一个 `b`、`e` 加一，fuel 用尽即停。纯结构递归
（递减参数为 fuel），无需终止性证明。 -/
def eKHighAux (b k s : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel + 1 => if k * b ≤ s then eKHighAux b (k * b) s fuel + 1 else 1

/-- `eKHigh b k s`：s ≥ k 时的 e。fuel 取 s；b ≥ 2、k ≥ 1、s ≥ 1 时
每步 p 至少翻倍，所需步数 ≤ s，fuel 不先用尽。 -/
def eKHigh (b k s : ℕ) : ℕ :=
  eKHighAux b k s s

/-- `eKLowAux b k s fuel`：从 `p = s`、`t0 = 0` 出发，每当 `p * b < k`
就把 `p` 与 `t0` 各进一位，fuel 用尽即停。纯结构递归。 -/
def eKLowAux (b k s : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if s * b < k then eKLowAux b k (s * b) fuel + 1 else 0

/-- `eKLow b k s`：1 ≤ s < k 时的 `t0 = -e`。fuel 取 k；此时循环停在
`s * b ^ t0 < k ≤ s * b ^ (t0 + 1)`，步数 < k，fuel 不先用尽。 -/
def eKLow (b k s : ℕ) : ℕ :=
  eKLowAux b k s k

/-- `eK b k s`：对 s ≥ 1，满足 `k * b ^ (e - 1) ≤ s < k * b ^ e` 的唯一
整数 e（NOTES 记号 `e_k(s)`）。s ≥ k 时为正的 `eKHigh`，s < k 时为负的
`-eKLow`（非正，可为 0），故返回值取 ℤ。s = 0 时未定义（取 0 占位），调用方须保证 s ≥ 1；
k = 0、b < 2 时同样是垃圾值。源码与 `f_reduce.py` 的 `_e_k` 逐分支对应。 -/
def eK (b k s : ℕ) : ℤ :=
  if s = 0 then 0
  else if k ≤ s then (eKHigh b k s : ℤ)
  else -(eKLow b k s : ℤ)

/-- `isProperPrefix b k s`：s 是否为 k 的真非零前缀，即 1 ≤ s < k 且
`s = ⌊k / b ^ t⌋` 对某个 `1 ≤ t < len_b(k)` 成立。判据用 NOTES 的等价
写法 `(s + 1) * b ^ t0 > k`，其中 `t0 = -e_K(s) = eKLow b k s`，与
`f_reduce.py` 的 `_is_proper_prefix` 逐行对应。判据与 floor 定义的等价
需 `Nat.Coprime k b`（反例 b = 2、k = 2、s = 1），主定理带 `hkb`。
`eKLow` 在 s = 0 时 fuel 耗尽返回 k、在 s ≥ k 时返回 0，都被
`1 ≤ s`、`s < k` 两个合取项挡掉。 -/
def isProperPrefix (b k s : ℕ) : Bool :=
  decide (1 ≤ s) && decide (s < k) &&
    decide (k < (s + 1) * b ^ eKLow b k s)

/-- `phiCondG`：NOTES 的 Φ_R(d, s)。R ≠ 0 时为
`(d - j) + e_K(s) ≡ R (mod M)`；R = 0 时为 `j - d - e_K(s) ≢ 0 (mod M)`。
全程在 ℤ 中取模，无自然数截断减法。M = 0 时为垃圾值（调用域 M ≥ 2）。 -/
def phiCondG (b M R k j d s : ℕ) : Bool :=
  if R = 0 then
    decide (((j : ℤ) - (d : ℤ) - eK b k s) % (M : ℤ) ≠ 0)
  else
    decide (((d : ℤ) - (j : ℤ) + eK b k s) % (M : ℤ) = (R : ℤ))

/-- `extraG`：NOTES 中 `#{d : d_min ≤ d ≤ len_b(m) - 1, s_d ≥ 1,
s_d 不是 k 的真非零前缀, Φ_R(d, s_d)}`，其中 `m = k * b ^ j`、
`s_d = r / b ^ d`、`d_min = 0`（R = 0）或 `j`（R ≠ 0）。`List.range lm`
给出 `d < lm`，即 `d ≤ len_b(m) - 1`。与 `f_reduce.py` 的计数循环对应。 -/
def extraG (b M R k j r : ℕ) : ℕ :=
  let lm := (Nat.digits b (k * b ^ j)).length
  let dmin := if R = 0 then 0 else j
  ((List.range lm).filter (fun d =>
    decide (dmin ≤ d) &&
    decide (1 ≤ r / b ^ d) &&
    (!isProperPrefix b k (r / b ^ d)) &&
    phiCondG b M R k j d (r / b ^ d))).length

end EJC28P12
