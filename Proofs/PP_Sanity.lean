import Proofs.PP_Main

/-!
# r24 pp: Sanity (small examples, complete window, noncommuting action, aligned degeneration)

The 12 theorems and 3 private defs of section Sanity in the frozen statement
file PP-stmt-frozen.lean are copied verbatim (statements and proofs unchanged),
in the same namespace PPSpec as PP_Main. This self-check pins the direction of
the definitions: the complete window keeps its first coordinate, the reading
convention for a noncommuting presenter, the aligned window length being
constantly 1, and the definitional unfolding of nBeta. All checks use decide
or rfl or endpoint bounds; no native_decide.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

/-! ## Sanity：最小例子、完整窗口、非交换作用与对齐退化（均不用 native_decide） -/

section Sanity

/-- `b=4, s=1, q=p=2, k=1`：`m=2`，像集为 `{0,1}`，完整窗口是 `[0,2)`、长度 2。
（旧草稿把这里写成 `I_0=[0,1)`，是错的。） -/
theorem sanity_gd_0 : gd 4 2 0 0 = 0 := by decide
theorem sanity_gd_1 : gd 4 2 0 1 = 0 := by decide
theorem sanity_gd_2 : gd 4 2 0 2 = 1 := by decide
theorem sanity_gd_3 : gd 4 2 0 3 = 1 := by decide
theorem sanity_window_4 :
    (window 4 2 1 1 0 (by decide)).U - (window 4 2 1 1 0 (by decide)).L = 2 := by
  decide

/-- 三状态非交换 presenter：数字 1、2 是对换，数字 3 是它们的一个乘积。 -/
private def transOnThree : Equiv.Perm (Fin 3) :=
  Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
private def swapOnThree : Equiv.Perm (Fin 3) :=
  Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩

private def noncomm : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => transOnThree
  | 2 => swapOnThree
  | 3 => transOnThree * swapOnThree
  | _ => 1

/-- 非交换性检查：`swap (0 1)` 与 `swap (1 2)` 不交换。
注意 `(f * g) x = f (g x)`，故 `noncomm 3` 先作用 `swap(1 2)` 再作用 `swap(0 1)`。 -/
theorem sanity_noncomm_1 :
    PermSC.run 4 noncomm 1 ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
theorem sanity_noncomm_2 :
    PermSC.run 4 noncomm 2 ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
theorem sanity_noncomm_3 :
    PermSC.run 4 noncomm 3 ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
theorem sanity_noncomm_0 :
    PermSC.run 4 noncomm 0 ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
theorem sanity_noncomm_ne :
    (noncomm 1).trans (noncomm 2) ≠ (noncomm 2).trans (noncomm 1) := by decide

/-- 对齐 `s=p`：`m = k*b`，故 `β*b+d < k*b`、所有 `gd=0`，像集是单点，窗口长度恒为 1。
不能靠 `decide`（参数一般）；直接用 `windowL`、`windowU` 的上下界证明。 -/
theorem sanity_window_aligned (q p k β : ℕ) (hq : 2 ≤ q) (hβ : β < k) :
    (window (q ^ p) q p k β (pow_pos (by omega) p)).U -
      (window (q ^ p) q p k β (pow_pos (by omega) p)).L = 1 := by
  have hb : 0 < q ^ p := pow_pos (by omega) p
  have hconst : ∀ d ∈ Finset.range (q ^ p), gd (q ^ p) (k * q ^ p) β d = 0 := by
    intro d hd
    unfold gd
    rw [Nat.div_eq_of_lt]
    have hd' : d < q ^ p := Finset.mem_range.1 hd
    have h1 : β * q ^ p + d < β * q ^ p + q ^ p := by omega
    have h2 : β * q ^ p + q ^ p = (β + 1) * q ^ p := by ring
    have h3 : (β + 1) * q ^ p ≤ k * q ^ p :=
      Nat.mul_le_mul_right _ (by omega : β + 1 ≤ k)
    omega
  have hL : windowL (q ^ p) q p k β hb = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    have h0 : 0 ∈ Finset.range (q ^ p) := Finset.mem_range.2 hb
    exact (Finset.inf'_le _ h0).trans (by rw [hconst 0 h0])
  have hU : windowU (q ^ p) q p k β hb = 1 := by
    dsimp [windowU]
    have hsup : (Finset.range (q ^ p)).sup' ⟨0, Finset.mem_range.2 hb⟩
        (fun d => gd (q ^ p) (k * q ^ p) β d) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.sup'_le
      intro d hd
      rw [hconst d hd]
    omega
  dsimp [window]
  omega

/-- 定义展开 sanity：标签数就是该层标签集的基数。 -/
theorem sanity_nBeta_def (δ : ℕ → Equiv.Perm Bool) (F : Set Bool) :
    nBeta 4 2 2 1 1 0 (by decide) δ F 0 =
      ((labels 4 2 2 1 1 0 (window 4 2 1 1 0 (by decide)) δ F 0).card) := by
  rfl

end Sanity

#print axioms sanity_gd_0
#print axioms sanity_gd_1
#print axioms sanity_gd_2
#print axioms sanity_gd_3
#print axioms sanity_window_4
#print axioms sanity_noncomm_1
#print axioms sanity_noncomm_2
#print axioms sanity_noncomm_3
#print axioms sanity_noncomm_0
#print axioms sanity_noncomm_ne
#print axioms sanity_window_aligned
#print axioms sanity_nBeta_def

end PPSpec
