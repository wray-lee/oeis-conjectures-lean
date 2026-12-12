import Proofs.EJC_28_3_P12_Long_M7

namespace EJC28P12

/-- `stripAux p n B fuel`：反复除掉 `n` 中的因子 `p`（仅当 `p ∣ b` 的
分支调用，见 `bPartLoop`），每除一次 `B` 乘一个 `p`，fuel 用尽即停，
返回 (n, B)。纯结构递归（递减参数为 fuel）。`n ≠ 0` 守卫只在域外
(n = 0) 生效：此时 Python 的 `_bpart` 不停机，本定义取 fuel 耗尽的
任意值（调用方保证 k ≥ 1）。 -/
def stripAux (p n B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, B)
  | fuel + 1 =>
      if n ≠ 0 ∧ n % p = 0 then stripAux p (n / p) (B * p) fuel else (n, B)

/-- `stripDivisors b p n B fuel`：只有 `p ∣ b` 时才调用 `stripAux`
除尽 `n` 中的因子 `p`（fuel 取 n，不影响外层燃料的按步递减），否则
原样返回。与 `stmt.py` 的 `_bpart` 中 `if b % p == 0` 逐行对应。 -/
def stripDivisors (b p n B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, B)
  | _ + 1 => if b % p = 0 then stripAux p n B n else (n, B)

/-- `bPartLoop b p n B fuel`：从当前候选因子 `p` 起逐个处理到 `b`，
每步先用 `stripAux` 除尽 `n` 中的因子 `p`（fuel 取 n；p ≥ 2、n ≥ 1 时
所需步数 v_p(n) ≤ n），再把 `p` 加一；`p > b` 即停。与 `stmt.py` 的
`_bpart` 外层循环逐行对应：`p` 取遍 2..b，只有整除 `b` 的 `p` 才进内层；
合数 `p` 整除 `b` 时其素因子已在更早步骤除尽，不再有贡献。注意燃料必须
按步数递减：`p` 从 2 走到 b+1 共 `b - 1` 步，入口 fuel 取 `b + 1`，
每步恰好减一，燃料不会先于 `p > b` 耗尽。 -/
def bPartLoop (b p n B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, B)
  | fuel + 1 =>
      if p ≤ b then
        let (n', B') := stripDivisors b p n B (n + 1)
        bPartLoop b (p + 1) n' B' fuel
      else
        (n, B)

/-- `bPart b k`：即 `B_b(k) = ∏_{p | b} p^{v_p(k)}`（`p` 取素数），
`stmt.py` 的 `_bpart(k, b)`。fuel 取 `b + 1`，覆盖 `p = 2..b` 的
`b - 1` 步与最后一次停机判定。k = 0 时为垃圾值（见 `stripAux`），
主定理假设已排除。 -/
def bPart (b k : ℕ) : ℕ :=
  (bPartLoop b 2 k 1 (b + 1)).2

/-- `stairAux b res kk s p fuel`：`_stair` 内层循环的 fuel 版。当前界为
`p = b^s`；每当 `res * p * b < kk` 就把 `s` 与 `p` 进一位，fuel 用尽
即按最终判据返回（仅域外可达，见 `stairH`）。 -/
def stairAux (b res kk s p : ℕ) : ℕ → Option ℕ
  | 0 => if (res + 1) * p ≤ kk then some s else none
  | fuel + 1 =>
      if res * p * b < kk then stairAux b res kk (s + 1) (p * b) fuel
      else if (res + 1) * p ≤ kk then some s else none

/-- `stairH b res kk`：唯一的 `s ≥ 0` 使 `(res + 1) * b^s ≤ kk ≤
res * b^(s+1)`，不存在时返回 `none`，即 `stmt.py` 的 `_stair(res, kk, b)`。
fuel 取 `kk`：b ≥ 2、res ≥ 1 时循环在约 log_b(kk) 步内停机，fuel 不先
用尽。返回 `Option ℕ` 而非拆两函数，便于 `eCountH`、`epsH` 直接对接。 -/
def stairH (b res kk : ℕ) : Option ℕ :=
  if res = 0 ∨ kk ≤ res then none else stairAux b res kk 0 1 kk

/-- `eCountH b M R k rr`：即 `stmt.py` 的 `_E(b, M, R, k, rr)`。数
`ell = 0..L-2`（L = len_b(k)）中满足下列者：`res = rr / b^ell > 0`、
`s = stairH b res k` 存在，且 R = 0 时 `(ell - s) % M ≠ 0`，R ≠ 0 时
`(ell - s - R) % M = 0`；两支模运算均在 ℤ 中做（M ≥ 2 时与 Python 的
正模数取模一致）。Python 在 `res = 0` 处 break；因 `rr / b^ell` 随 ell
递减到 0 后恒为 0，用滤波条件 `res ≠ 0` 等价。 -/
def eCountH (b M R k rr : ℕ) : ℕ :=
  let L := (Nat.digits b k).length
  ((List.range (L - 1)).filter (fun ell : ℕ =>
    let res := rr / b ^ ell
    decide (res ≠ 0) &&
      (match stairH b res k with
       | none => false
       | some s =>
           if R = 0 then decide (((ell : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0)
           else decide (((ell : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)))).length

/-- `baseH b M R k a0`：底块公式（j = 0、模数 k、余数 a0），与
`stmt.py` 的 `base_j0` 逐分支对应。记 `B = bPart b k`、`K0 = k / B`
（定理假设下 B 整除 k，故为精确商）、`L = len_b(k)`：
- L = 1 支：`M * (K0 + 1) + 2 - [a0 = 0] - [B = 2 ∧ 2 * a0 = k]`；
- L ≥ 2 支：记 `e = eCountH b M R k a0`、`val = M * (K0 + 1) + L + e`；
  R = 0 时返回 `val`；R ≠ 0 时减去 a0 是否属于 Spec 的指示项，其中
  Spec = {k / b} ∪ ({k / b + K0} 若 B = 2 且 k / b + K0 < k)
  ∪ ({a0} 若 e ≥ 1)，故 e ≥ 1 时指示项恒为 1。
自然数减法在主定理假设下不截断：L ≥ 2 支 val ≥ M * (K0 + 1) ≥ 4
（M ≥ 2、B ≤ k 故 K0 ≥ 1），L = 1 支基数为 M * (K0 + 1) + 2 ≥ 6，
减去至多 2。 -/
def baseH (b M R k a0 : ℕ) : ℕ :=
  let B := bPart b k
  let K0 := k / B
  let L := (Nat.digits b k).length
  if L = 1 then
    M * (K0 + 1) + 2 - (if a0 = 0 then 1 else 0) -
      (if B = 2 ∧ 2 * a0 = k then 1 else 0)
  else
    let e := eCountH b M R k a0
    let val := M * (K0 + 1) + L + e
    if R = 0 then val
    else
      val - (if (decide (a0 = k / b) ||
                  (decide (B = 2) && decide (k / b + K0 < k) &&
                    decide (a0 = k / b + K0)) ||
                  decide (1 ≤ e)) then 1 else 0)

/-- `epsH b M k j r i`：链项 eps_i（R = 0 时的一般 j 修正项），与
`stmt.py` 的 `sc_stmt` 内层循环逐行对应（i 取 1..j）。记
`ri = r / b^(j - i)`、`m0 = k * b^(i - 1)`：当 `0 < ri < m0` 且
（`stairH b ri m0` 存在且 `s % M ≠ M - 1`，或 `ri = k / b`）时返回 1，
否则返回 0。两处自然数减法在 `1 ≤ i ≤ j` 时精确。 -/
def epsH (b M k j r i : ℕ) : ℕ :=
  let ri := r / b ^ (j - i)
  let m0 := k * b ^ (i - 1)
  if (decide (0 < ri) && decide (ri < m0) &&
        ((match stairH b ri m0 with
          | some s => decide (s % M ≠ M - 1)
          | none => false) ||
          decide (ri = k / b))) then 1 else 0

/-- `scH b M R k j r`：定理 H 的右端公式，与 `stmt.py` 的 `sc_stmt`
对应。记 `a0 = r / b^j`：R ≠ 0 时为 `baseH b M R k a0 + j`；R = 0 时
再加上链和 `Σ_{i=1..j} epsH b M k j r i`（t = i - 1 遍历 0..j-1）。 -/
def scH (b M R k j r : ℕ) : ℕ :=
  let a0 := r / b ^ j
  let chain :=
    if R = 0 then
      (List.range j).foldl (fun acc t => acc + epsH b M k j r (t + 1)) 0
    else 0
  baseH b M R k a0 + j + chain

end EJC28P12
