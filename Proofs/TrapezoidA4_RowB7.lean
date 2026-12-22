import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB7_0 : checkSlice 7 7 termsB 7 0 = true := by decide +kernel
theorem checkB7_1 : checkSlice 7 7 termsB 7 1 = true := by decide +kernel
theorem checkB7_2 : checkSlice 7 7 termsB 7 2 = true := by decide +kernel
theorem checkB7_3 : checkSlice 7 7 termsB 7 3 = true := by decide +kernel
theorem checkB7_4 : checkSlice 7 7 termsB 7 4 = true := by decide +kernel
theorem checkB7_5 : checkSlice 7 7 termsB 7 5 = true := by decide +kernel
theorem checkB7_6 : checkSlice 7 7 termsB 7 6 = true := by decide +kernel
theorem checkB7_7 : checkSlice 7 7 termsB 7 7 = true := by decide +kernel

theorem checkB7 : checkRow 7 7 termsB 7 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB7_0
  · exact checkB7_1
  · exact checkB7_2
  · exact checkB7_3
  · exact checkB7_4
  · exact checkB7_5
  · exact checkB7_6
  · exact checkB7_7

end TrapezoidA4
