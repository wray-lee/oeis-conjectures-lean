import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB0_0 : checkSlice 7 7 termsB 0 0 = true := by decide +kernel
theorem checkB0_1 : checkSlice 7 7 termsB 0 1 = true := by decide +kernel
theorem checkB0_2 : checkSlice 7 7 termsB 0 2 = true := by decide +kernel
theorem checkB0_3 : checkSlice 7 7 termsB 0 3 = true := by decide +kernel
theorem checkB0_4 : checkSlice 7 7 termsB 0 4 = true := by decide +kernel
theorem checkB0_5 : checkSlice 7 7 termsB 0 5 = true := by decide +kernel
theorem checkB0_6 : checkSlice 7 7 termsB 0 6 = true := by decide +kernel
theorem checkB0_7 : checkSlice 7 7 termsB 0 7 = true := by decide +kernel

theorem checkB0 : checkRow 7 7 termsB 0 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB0_0
  · exact checkB0_1
  · exact checkB0_2
  · exact checkB0_3
  · exact checkB0_4
  · exact checkB0_5
  · exact checkB0_6
  · exact checkB0_7

end TrapezoidA4
