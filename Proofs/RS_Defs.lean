import Proofs.EJC_28_3_P12

/-!
# r36 定理 RS：冻结定义（逐字照冻结件）

`occ11`、`XRS`、`LRS`、`scRS` 与 `.scratch/r36-rs/stmt-frozen.lean` 逐字相同
（compare.py 核对）。主定理 `sc_rs` 在 `RS_Main`，此处不含。
-/

namespace RS

open EJC28P12

/-- `occ11 n`：`rep_2(n)` 中子串 `11` 的可重叠出现次数（MSD-first 或
LSD-first 计数相同，可重叠如 `111` 计 2 次）。定义取 `rs_check.py` 的
`occ` 字面写法：`bin(n & (n >> 1)).count('1')`，即
`(Nat.digits 2 (Nat.land n (n / 2))).count 1`（`n >> 1 = n / 2`，
`Nat.land` 即按位与，`Nat.digits 2` 的 `1` 计数即二进制 1 的个数）。
与 `Nat.digits 2 n` 相邻对计数的等价性在检查模块中以 `decide`
核对到 `n < 4096`（不进本冻结件）。 -/
def occ11 (n : ℕ) : ℕ :=
  (Nat.digits 2 (Nat.land n (n / 2))).count 1

/-- `XRS M R = {n | occ11 n % M = R}`：计数模 M 的 Rudin–Shapiro 型集合
（`M = 2, R = 0` 即通常的 Rudin–Shapiro 集）。对应 `rs_check.py` 中
`occ(x) % M == R` 的集合 X。 -/
def XRS (M R : ℕ) : Set ℕ := {n | occ11 n % M = R}

/-- `LRS M R m r`：语言 `0* · rep_2(mX + r)`，照 `EJC28P12.L` 的写法
以底 2、`XRS M R` 代入。成员即存在 `n ∈ XRS M R` 使 `val 2 w = m * n + r`。 -/
def LRS (M R m r : ℕ) : Set (List (Fin 2)) :=
  {w | ∃ n ∈ XRS M R, val 2 w = m * n + r}

/-- `scRS M k z r`：定理 RS 右端公式，与 `rs_check.py` 的
`formula(k, z, M, r)` 逐支对应（签名参数顺序按任务书 `scRS M k z r`）：

- `z = 0` 支：`M * (k + 1) + (2 if r > (k - 1) / 2 else 0)`；
- `z ≥ 1` 支：`a = r / 2 ^ (z - 1)`（Python 的 `r >> (z - 1)`）、
  `h = (k - 1) / 2`，修正项 `e(a)` 依次为
  `z - 1`（`a = h`）、`z`（`a < k`）、`2 * z`（`a = k`）、
  `2 * z + 2`（`a > k`，即其余情形），返回 `M * (k + 1) + e(a)`。

公式与 R 无关，故签名不含 R。只用自然数除法/`if` 等可计算构造。 -/
def scRS (M k z r : ℕ) : ℕ :=
  if z = 0 then
    M * (k + 1) + (if (k - 1) / 2 < r then 2 else 0)
  else
    let a := r / 2 ^ (z - 1)
    let h := (k - 1) / 2
    M * (k + 1) +
      (if a = h then z - 1
       else if a < k then z
       else if a = k then 2 * z
       else 2 * z + 2)

/-- 成员判定（paper (mem)）：`n ∈ mX+r` 当且仅当两条件。 -/
theorem mem_LRS_iff (M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w : List (Fin 2)) :
    w ∈ LRS M R m r ↔ val 2 w % m = r ∧ occ11 (val 2 w / m) % M = R := by
  constructor
  · rintro ⟨n, hn, hval⟩
    constructor
    · rw [hval, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hr
    · have hvdiv : val 2 w / m = n := by
        rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
      rw [hvdiv, hn]
  · rintro ⟨hmod, hcnt⟩
    refine ⟨val 2 w / m, ?_, ?_⟩
    · exact hcnt
    · conv_lhs => rw [← Nat.mod_add_div (val 2 w) m]
      omega

end RS
