import Proofs.TD_Defs

/-!
# r41 NCTD：冻结定义（逐字照冻结件）

`Bpart`、`eNCTD`、`scNCTD` 与 `.scratch/r41-nctd/stmt-frozen.lean`
逐字相同（compare.py 核对）。主定理 `sc_nctd` 在 `NCTD_Main`，此处不含。
-/

namespace NCTD

open EJC28P12

/-- `Bpart b k`：B_b(k) = ∏_{p∣b} p^{v_p(k)}，写成可计算的
`Nat.gcd k (b ^ k)`（k ≥ 1 时等于上式：p ∣ b 时 v_p(b) ≥ 1，
故 v_p(b^k) ≥ k > v_p(k)，gcd 取 min 后只剩 v_p(k)；
p ∤ b 时 v_p(b^k) = 0，不贡献；k = 0 时为 1，无意义，主定理由 ¬ b ∣ k 排除）。对应 `final_probe.py` 的 `B_of(k, b)`
（参数顺序互换：Python 为 `B_of(k, b)`，此处为 `Bpart b k`）。 -/
def Bpart (b k : ℕ) : ℕ :=
  Nat.gcd k (b ^ k)

/-- `eNCTD b k r0`：误差项 e(r0) ∈ {0,1,2,4}，按 `TASK-proof.md` 四条
子句的顺序取第一条成立的，只用可计算构造（`if`、Nat 除法与取模）。
其中 B = `Bpart b k`，K0 = k/B，Q1 = b/B，t = ⌊k(b−1)/b⌋，
t0 = ⌊K0(b−1)/b⌋，α = r0/K0，s = r0 % K0：

1. α = B−1 且 r0 = t 且 s = t0：e = 0；
2. B = 2，α = 0，s = K0 − ⌈K0/(b·Q1)⌉：e = 0。Lean 侧把向上取整
   ⌈K0/(b·Q1)⌉ 写成 `(K0 + b * Q1 - 1) / (b * Q1)`（分母 ≥ 1 的域内成立）；
3. α = B−1：令 s2 = max(0, t+1−(B−1)·K0)（Nat 截断减法即 max(0,·)），
   s2 < K0 时 s4 = s2 + ((K0−s2) mod b)，否则 s4 = K0；
   r0 > t 且 s4 < K0 且 s ≥ s4 时 e = 4；否则 r0 > t 时 e = 2；
   否则 e = 1；
4. 其余情形：e = 1。

与 `final_probe.py` 的 `cand_e` 的关系：该函数子句 1 带 δ>0 条件、
子句 3 用 r ≤ t / r > t 的变体（δ 分支），本设定下 δ ≥ 1
（Lemma A(ii)），两式逐例相等（#eval 核对）；子句 2 的
`K0 - ceil(K0/(b*(b//B)))` 与此处 dip 写法对应。 -/
def eNCTD (b k r0 : ℕ) : ℕ :=
  let B := Bpart b k
  let K0 := k / B
  let Q1 := b / B
  let t := k * (b - 1) / b
  let t0 := K0 * (b - 1) / b
  let alpha := r0 / K0
  let s := r0 % K0
  let denom := b * Q1
  let dip := K0 - (K0 + denom - 1) / denom
  let s2 := t + 1 - (B - 1) * K0
  let s4 := if s2 < K0 then s2 + (K0 - s2) % b else K0
  if alpha = B - 1 ∧ r0 = t ∧ s = t0 then 0
  else if B = 2 ∧ alpha = 0 ∧ s = dip then 0
  else if alpha = B - 1 then
    if t < r0 ∧ s4 < K0 ∧ s4 ≤ s then 4
    else if t < r0 then 2
    else 1
  else 1

/-- `scNCTD b M k z r`：定理 NCTD 右端公式：
`M * (K0 + 2) + eNCTD b k (r / b ^ z) +
(if z = 0 then 0 else z * (1 + if r / b ^ (z - 1) ≥ k * (b - 1) then 1 else 0))`，
其中 K0 = k / `Bpart b k`。Lean 侧把 `≥` 写成翻转的 `≤`
（与 `TD.scTD` 的写法一致）。对应 `final_probe.py` 的 `cand_sc`
（z = 0 支 `M * (K0 + 1 + [B < b]) + cand_e`，对齐设定下 B < b 故
K0 + 1 + 1 = K0 + 2）再加 z ≥ 1 的修正项。公式与 R 无关，故签名不含 R。 -/
def scNCTD (b M k z r : ℕ) : ℕ :=
  let K0 := k / Bpart b k
  M * (K0 + 2) + eNCTD b k (r / b ^ z) +
    (if z = 0 then 0
     else z * (1 + (if k * (b - 1) ≤ r / b ^ (z - 1) then 1 else 0)))

end NCTD
