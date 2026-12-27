import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Bitwise

/-!
# Finite tables for the counterexample

Sets of vertices are bit masks below `128`; a function on them is stored as one natural number
with one byte for each mask.
-/

namespace CutMono

/-- The weighted pairs of the example; the pair `{0, 1}` has weight `t`. -/
def pairs (t : ℕ) : List (Fin 7 × Fin 7 × ℕ) :=
  (0, 1, t) :: [(0, 2, 2), (0, 3, 2), (0, 4, 0), (0, 5, 2), (0, 6, 2), (1, 2, 2), (1, 3, 1), (1, 4, 1), (1, 5,
  1), (1, 6, 1), (2, 3, 1), (2, 4, 0), (2, 5, 1), (2, 6, 1), (3, 4, 2), (3, 5, 2), (3, 6, 2),
  (4, 5, 2), (4, 6, 2), (5, 6, 2)]

/-- The cut function of the example on bit masks. -/
def cutN (t x : ℕ) : ℕ :=
  ((pairs t).map fun p ↦ if x.testBit p.1 = x.testBit p.2.1 then 0 else p.2.2).sum

/-- The entry with index `x` of a packed table. -/
def ent (T x : ℕ) : ℕ := (T >>> (8 * x)) % 256

/-- An optimal increasing submodular function for `t = 1`. -/
def tab1 : ℕ :=
  0x13131313131312121313131313131210131313131313121213131313131312101313131313131210131213121310120d13131313131312101211100f120f0f0a1313131313131210131213121310120d13131313131312101211100f120f0f0a131213121310120d1310130e130c10071211100f120f0f0a0e0b0c070e070900

/-- Four times an optimal increasing submodular function for `t = 0`. -/
def tab0 : ℕ :=
  0x4d4d4d4d4d4d48484d4d4d4d4d4846414d4d4d4d4d4d48484d4d4c4c4d4845404d4d4d4d4d4846414d484d484d3d44344d4d4c4c4d4845404843413c483838284d4d4d4d4d4846414d484d484d3d44344d4d4c4c4d4845404843413c483838284d484d484d3d44344d3d48384c2c3c1c4843413c4838382839292c1c38182000

/-- The table of `cutN 1`. -/
def cut1 : ℕ :=
  0x9070e070c0a0d0a0f0f120f10100f07100c130e130f120d121013121311100a0f0f120f10100f101113121310120d0d121013121311100f10100f120f0f0a0a0f0f120f10100f101113121310120d0d121013121311100f10100f120f0f0a101113121310120d120f130e130c10070f10100f120f0f0a0d0a0c070e070900

/-- The table of `4 * cutN 0`. -/
def cut0 : ℕ :=
  0x2018381c2c2434283838483c3c3c3c1c3c2c4c3848384834443c4c48484040283838483c3c3c3c404048484c3c443434443c4c484840403c3c3c3c48383828283838483c3c3c3c404048484c3c443434443c4c484840403c3c3c3c48383828404048484c3c4434483848384c2c3c1c3c3c3c3c4838382834242c1c38182000

/-- The inequalities at a pair of masks. -/
def chk (T C x y : ℕ) : Bool :=
  (!Nat.beq (x &&& y) x || (Nat.ble (ent T x) (ent T y) &&
    Nat.ble (ent C y + ent T x) (ent C x + ent T y))) &&
  (Nat.ble (ent T (x ||| y) + ent T (x &&& y)) (ent T x + ent T y) &&
    Nat.ble (ent C (x ||| y) + ent C (x &&& y) + ent T x + ent T y)
      (ent C x + ent C y + ent T (x ||| y) + ent T (x &&& y)))

/-- All inequalities. -/
def chkAll (T C : ℕ) : Bool :=
  (List.range 128).all fun x ↦ (List.range 128).all fun y ↦ chk T C x y

theorem chk1 : chkAll tab1 cut1 = true := by decide +kernel

theorem chk0 : chkAll tab0 cut0 = true := by decide +kernel

theorem cut1_eq : ∀ x < 128, ent cut1 x = 1 * cutN 1 x := by decide +kernel

theorem cut0_eq : ∀ x < 128, ent cut0 x = 4 * cutN 0 x := by decide +kernel

/-- The finite statement behind an upper bound: `T / D` and `cutN t - T / D` form a monotonic
sum-decomposition. -/
def Good (t D T : ℕ) : Prop :=
  ent T 0 = 0 ∧ (∀ x < 128, ∀ y < 128, x &&& y = x →
    ent T x ≤ ent T y ∧ D * cutN t y + ent T x ≤ D * cutN t x + ent T y) ∧
  ∀ x < 128, ∀ y < 128,
    ent T (x ||| y) + ent T (x &&& y) ≤ ent T x + ent T y ∧
    D * cutN t (x ||| y) + D * cutN t (x &&& y) + ent T x + ent T y ≤
      D * cutN t x + D * cutN t y + ent T (x ||| y) + ent T (x &&& y)

theorem good_of_chk {t D T C : ℕ} (h0 : ent T 0 = 0) (h : chkAll T C = true)
    (hC : ∀ x < 128, ent C x = D * cutN t x) : Good t D T := by
  have key : ∀ x < 128, ∀ y < 128, chk T C x y = true := fun x hx y hy ↦
    List.all_eq_true.1 (List.all_eq_true.1 h x (List.mem_range.2 hx)) y (List.mem_range.2 hy)
  refine ⟨h0, fun x hx y hy hxy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have := key x hx y hy
    simp only [chk, hxy, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_refl, Bool.not_true,
      Bool.false_eq_true, false_or] at this
    rw [← hC x hx, ← hC y hy]
    exact this.1
  · have := key x hx y hy
    simp only [chk, Bool.and_eq_true, Nat.ble_eq] at this
    rw [← hC x hx, ← hC y hy, ← hC _ (Nat.or_lt_two_pow (n := 7) hx hy),
      ← hC _ (Nat.and_lt_two_pow (n := 7) x hy)]
    exact this.2

theorem good1 : Good 1 1 tab1 := good_of_chk (by decide +kernel) chk1 cut1_eq

theorem good0 : Good 0 4 tab0 := good_of_chk (by decide +kernel) chk0 cut0_eq

/-- Complements of masks. -/
theorem compl_mask : ∀ x < 128, ∀ i : Fin 7, (127 - x).testBit i = !x.testBit i := by
  decide +kernel

end CutMono
