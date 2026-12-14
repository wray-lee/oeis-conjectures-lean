import Proofs.EJC_28_3_P12

/-!
# Theorem DE: definitions

`occDEList`, `occDE`, `XDE`, `LDE` and `scDE` are defined here; the main theorem `sc_de` is in `DE_Main`.
`mem_LDE_iff` is the membership criterion (mem) below. All definitions are computable.
-/

namespace DE

open EJC28P12

/-- `occDEList d e l`: in the digit list `l` (LSD-first order, as in `Nat.digits`),
the number of adjacent pairs whose lower digit is `e` and whose higher digit is `d`,
that is, the number of occurrences of the block `de` read MSD-first. When `d ≠ e` these
occurrences cannot overlap, so overlapping and non-overlapping counts agree. Adjacent pairs
`(x, y)` with `x` first (the lower digit) are counted when `x = e ∧ y = d`. In MSD-first
terms, position `i` holds `d` and position `i+1` holds `e`.

Example (base 10, `d = 1`, `e = 2`): in `1212` read MSD-first the block `12` occurs twice
(positions 1-2 and 3-4), and `occDEList 1 2 [2, 1, 2, 1] = 2`. -/
def occDEList (d e : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if x = e ∧ y = d then 1 else 0) + occDEList d e (y :: rest)

/-- `occDE b d e n`: the number of occurrences of the block `de` in `rep_b(n)`, namely
the adjacent-pair count `occDEList d e (Nat.digits b n)`. For `n = 0`,
`Nat.digits b 0 = []` and the count is 0, as for the one-digit expansion `[0]`,
which also has no adjacent pair and count 0. -/
def occDE (b d e n : ℕ) : ℕ :=
  occDEList d e (Nat.digits b n)

/-- `XDE b d e M R = {n | occDE b d e n % M = R}`: the set of `n` whose `occDE` count
is `R` modulo `M`, that is `X_{b,d,e,M,R} = {x ≥ 0 : occ(x) ≡ R (mod M)}`. -/
def XDE (b d e M R : ℕ) : Set ℕ := {n | occDE b d e n % M = R}

/-- `LDE b d e M R m r`: the language `0* · rep_b(mX + r)`, written as for `TD.LTD` with
`XDE b d e M R` in place of the digit-count set. Membership means that some
`n ∈ XDE b d e M R` satisfies `val b w = m * n + r`. -/
def LDE (b d e M R m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XDE b d e M R, val b w = m * n + r}

/-- `scDE b d e M k z r`: the right-hand side of Theorem DE.
The branches below follow the statement of the theorem branch by branch.

The sum `∑_{j=1}^{z} Δ_j` is present only for `z ≥ 1` and is written with the
computable `Finset.sum (Finset.range z)`. Write `j = i + 1` (`i ∈ [0, z)`): the step index `j`
corresponds to `r_j = r / b ^ (z - j)`, `m_{j-1} = k * b ^ (j - 1)`, `q0 = r_j / m_{j-1}`,
`s0 = r_j % m_{j-1}`. Each step contributes `1 + [q0 = e]`, except that `corr_1` occurs only at
`j = 1` (that is, `i = 0`):

- for `e ≥ 1`: `corr_1 = 1` if and only if `q0 = d` and `s0 ∈ {u_1, u_2}`,
  where `u_1 = k * e / b` and `u_2 = k * (e + 1) / b`;
- for `e = 0`: `corr'_1 = 1` if and only if `q0 = d` and `s0 = s`,
  where `s = k / b`.

Base term:

- `e ≥ 1`: `M * (k + 1) + M·[u_1 < u_2 < k] + 2·[u_1 < r_0 < u_2]`,
  where `r_0 = r` if `z = 0` and `r_0 = r / b ^ z` if `z ≥ 1`;
- for `e = 0`: `M * (k + 1) + 2·[r_0 < s]`, with `r_0` as above.

The formula does not involve `R`, so the signature has no `R`. Only natural-number
division, `if` and `Finset.sum` are used. -/
def scDE (b d e M k z r : ℕ) : ℕ :=
  let step : ℕ → ℕ := fun i =>
    let j := i + 1
    let rj := r / b ^ (z - j)
    let mj := k * b ^ (j - 1)
    let q0 := rj / mj
    let s0 := rj % mj
    let corr : ℕ :=
      if j = 1 ∧ q0 = d ∧
          (if e ≥ 1 then s0 = k * e / b ∨ s0 = k * (e + 1) / b
           else s0 = k / b)
        then 1 else 0
    1 + (if q0 = e then 1 else 0) - corr
  let steps : ℕ := if z = 0 then 0 else ∑ i ∈ Finset.range z, step i
  let r0 : ℕ := if z = 0 then r else r / b ^ z
  if e ≥ 1 then
    let u1 := k * e / b
    let u2 := k * (e + 1) / b
    M * (k + 1) + (if u1 < u2 ∧ u2 < k then M else 0) +
      (if u1 < r0 ∧ r0 < u2 then 2 else 0) + steps
  else
    let s := k / b
    M * (k + 1) + (if r0 < s then 2 else 0) + steps

/-- Membership criterion (mem): `w` lies in the language if and only if both conditions hold. -/
theorem mem_LDE_iff (b d e M R m r : ℕ) (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ LDE b d e M R m r ↔ val b w % m = r ∧ occDE b d e (val b w / m) % M = R := by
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

end DE
