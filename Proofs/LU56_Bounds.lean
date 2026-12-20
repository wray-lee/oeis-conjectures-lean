import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import Proofs.LU55_Blocks

/-!
Integer cross-product certificates for the pointwise lower bounds.
The loose intervals are the images of the block intervals under the
partial products. The tight interval uses the smaller image of a block
interval under one full block step. Absolute value comparisons between
rational numbers with positive denominators are checked after clearing
denominators, which reduces every check to an integer inequality that
the kernel can decide.
-/

namespace LU2109

/-- Absolute value comparison for a nonnegative rational bound given as
an integer fraction pair with positive denominator. -/
def geAbs (B : ℤ × ℤ) (x : FracZ) : Bool :=
  B.1.natAbs * x.2.natAbs ≤ x.1.natAbs * B.2.natAbs

/-- The loose intervals satisfy the strong odd bound away from residue
zero, and the endpoint bound at residue zero in the tight form. -/
def cert56Z : Bool :=
  [true, false].all (fun cb =>
   [true, false].all (fun sb =>
    let Js := JendsZ sb
    let Ms := fun s => partProd cb s
    (List.range 32).all (fun s =>
      let iv := mobIccZ (Ms s) Js.1 Js.2
      let tm : ℤ := (if cb then 1 else -1) * t s
      let u1 := uOf tm iv.1
      let u2 := uOf tm iv.2
      (s = 0 || geAbs (153016959022339, 515781077221579) iv.1) &&
      (s = 0 || geAbs (153016959022339, 515781077221579) iv.2) &&
      geAbs (153016959022339, 209747159176901) u1 &&
      geAbs (153016959022339, 209747159176901) u2) &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 1) Js.1 Js.2).1 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 1) Js.1 Js.2).2 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 17) Js.1 Js.2).1 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 17) Js.1 Js.2).2 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 9) Js.1 Js.2).1 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 9) Js.1 Js.2).2 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 25) Js.1 Js.2).1 &&
    geAbs (5209275830521, 6755089780305) (mobIccZ (Ms 25) Js.1 Js.2).2 &&
    (List.range 16).all (fun i =>
      geAbs (153016959022339, 209747159176901) (mobIccZ (Ms (2 * i + 1)) Js.1 Js.2).1 &&
      geAbs (153016959022339, 209747159176901) (mobIccZ (Ms (2 * i + 1)) Js.1 Js.2).2) &&
    geAbs (153016959022339, 515781077221579) (mobIccZ (F6 cb) Js.1 Js.2).1 &&
    geAbs (153016959022339, 515781077221579) (mobIccZ (F6 cb) Js.1 Js.2).2))

theorem cert56Z_ok : cert56Z = true := by decide +kernel

/-- The two-step composite matrices satisfy the strongest tail bound. -/
def cert56TwoZ : Bool :=
  [true, false].all (fun tb =>
   [true, false].all (fun sb =>
    let tm : ℤ := if tb then 1 else -1
    let Mc := matMul (Rmat2 tm) (matMul (F6 tb) (F6 (!tb)))
    let iv := mobIccZ Mc (JendsZ sb).1 (JendsZ sb).2
    geAbs (4238173174299714643, 5495513545208280483) iv.1 &&
    geAbs (4238173174299714643, 5495513545208280483) iv.2))

theorem cert56TwoZ_ok : cert56TwoZ = true := by decide +kernel

/-- Denominator sign constancy for partial products on the block intervals. -/
def cert56DenZ : Bool :=
  [true, false].all (fun cb =>
   [true, false].all (fun sb =>
    (List.range 33).all (fun s =>
      let d1 := denomZ (partProd cb s) (JendsZ sb).1
      let d2 := denomZ (partProd cb s) (JendsZ sb).2
      (d1 != 0) && ((0 < d1) == (0 < d2))) &&
    (let d1 := denomZ (F6 cb) (JendsZ sb).1
     let d2 := denomZ (F6 cb) (JendsZ sb).2
     (d1 != 0) && ((0 < d1) == (0 < d2))) &&
    [true, false].all (fun tb =>
      let tm : ℤ := if tb then 1 else -1
      let Mc := matMul (Rmat2 tm) (matMul (F6 tb) (F6 (!tb)))
      let d1 := denomZ Mc (JendsZ sb).1
      let d2 := denomZ Mc (JendsZ sb).2
      (d1 != 0) && ((0 < d1) == (0 < d2)))))

theorem cert56DenZ_ok : cert56DenZ = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Finite segment check for the global bound on small indices, in integer form. -/
theorem small_global_int (n : Nat) (h4 : 4 <= n) (hn : n < 64) :
    2 * (h (n - 1)).natAbs <= 7 * (h n).natAbs ∧
    (2 * (h (n - 1)).natAbs = 7 * (h n).natAbs -> n = 15) := by
  interval_cases n <;> decide

set_option maxRecDepth 100000 in
/-- Finite segment check for the listed pointwise bounds, in integer form. -/
theorem small_pointwise_int (k n : Nat) (hk : 1 <= k) (hk7 : k <= 7)
    (hn : 2 ^ k * n < 128) (hne : Not (k = 1 ∧ n = 1)) :
    (if k = 1 then 2 * (h (2 ^ k * n)).natAbs <= 7 * (h (2 ^ k * n + 1)).natAbs
     else if k = 2 ∨ k = 3 then 2 * (h (2 ^ k * n)).natAbs <= 3 * (h (2 ^ k * n + 1)).natAbs
     else if k = 4 ∨ k = 5 then 64 * (h (2 ^ k * n)).natAbs <= 83 * (h (2 ^ k * n + 1)).natAbs
     else 52071130 * (h (2 ^ k * n)).natAbs <= 67519091 * (h (2 ^ k * n + 1)).natAbs) := by
  interval_cases k
  · have hn2 : n < 64 := by
      have h2 : (2 : Nat) ^ 1 = 2 := by norm_num
      rw [h2] at hn; omega
    have hn1 : n ≠ 1 := fun hh => hne ⟨rfl, hh⟩
    interval_cases n <;> first | decide | exact absurd rfl hn1
  · have hn2 : n < 32 := by
      have h2 : (2 : Nat) ^ 2 = 4 := by norm_num
      rw [h2] at hn; omega
    interval_cases n <;> decide
  · have hn2 : n < 16 := by
      have h2 : (2 : Nat) ^ 3 = 8 := by norm_num
      rw [h2] at hn; omega
    interval_cases n <;> decide
  · have hn2 : n < 8 := by
      have h2 : (2 : Nat) ^ 4 = 16 := by norm_num
      rw [h2] at hn; omega
    interval_cases n <;> decide
  · have hn2 : n < 4 := by
      have h2 : (2 : Nat) ^ 5 = 32 := by norm_num
      rw [h2] at hn; omega
    interval_cases n <;> decide
  · have hn2 : n < 2 := by
      have h2 : (2 : Nat) ^ 6 = 64 := by norm_num
      rw [h2] at hn; omega
    interval_cases n <;> decide
  · have hn2 : n < 1 := by
      have h2 : (2 : Nat) ^ 7 = 128 := by norm_num
      rw [h2] at hn; omega
    interval_cases n <;> decide

set_option maxRecDepth 100000 in
/-- Finite segment check for the strict tail bounds, in integer form. -/
theorem small_tail_int (k n : Nat) (hk : 1 <= k) (hk7 : k <= 7)
    (hn : 2 ^ k * n < 128) (hge : 64 <= 2 ^ k * n) :
    (if k = 1 then 153016959022339 * (h (2 ^ k * n)).natAbs <= 515781077221579 * (h (2 ^ k * n + 1)).natAbs
     else if k = 2 ∨ k = 3 then 153016959022339 * (h (2 ^ k * n)).natAbs <= 209747159176901 * (h (2 ^ k * n + 1)).natAbs
     else if k = 4 ∨ k = 5 then 5209275830521 * (h (2 ^ k * n)).natAbs <= 6755089780305 * (h (2 ^ k * n + 1)).natAbs
     else 4238173174299714643 * (h (2 ^ k * n)).natAbs <= 5495513545208280483 * (h (2 ^ k * n + 1)).natAbs) := by
  interval_cases k
  · have hn2 : n < 64 := by
      have h2 : (2 : Nat) ^ 1 = 2 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 32 <= n := by
      have h2 : (2 : Nat) ^ 1 = 2 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide
  · have hn2 : n < 32 := by
      have h2 : (2 : Nat) ^ 2 = 4 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 16 <= n := by
      have h2 : (2 : Nat) ^ 2 = 4 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide
  · have hn2 : n < 16 := by
      have h2 : (2 : Nat) ^ 3 = 8 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 8 <= n := by
      have h2 : (2 : Nat) ^ 3 = 8 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide
  · have hn2 : n < 8 := by
      have h2 : (2 : Nat) ^ 4 = 16 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 4 <= n := by
      have h2 : (2 : Nat) ^ 4 = 16 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide
  · have hn2 : n < 4 := by
      have h2 : (2 : Nat) ^ 5 = 32 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 2 <= n := by
      have h2 : (2 : Nat) ^ 5 = 32 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide
  · have hn2 : n < 2 := by
      have h2 : (2 : Nat) ^ 6 = 64 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 1 <= n := by
      have h2 : (2 : Nat) ^ 6 = 64 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide
  · have hn2 : n < 1 := by
      have h2 : (2 : Nat) ^ 7 = 128 := by norm_num
      rw [h2] at hn; omega
    have hn1 : 1 <= n := by
      have h2 : (2 : Nat) ^ 7 = 128 := by norm_num
      rw [h2] at hge; omega
    interval_cases n <;> decide

end LU2109
