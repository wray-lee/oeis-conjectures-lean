import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB4_0 : checkSlice 7 7 termsB 4 0 = true := by decide +kernel
theorem checkB4_1 : checkSlice 7 7 termsB 4 1 = true := by decide +kernel
theorem checkB4_2 : checkSlice 7 7 termsB 4 2 = true := by decide +kernel
theorem checkB4_3 : checkSlice 7 7 termsB 4 3 = true := by decide +kernel
theorem checkB4_4 : checkSlice 7 7 termsB 4 4 = true := by decide +kernel
theorem checkB4_5 : checkSlice 7 7 termsB 4 5 = true := by decide +kernel
theorem checkB4_6 : checkSlice 7 7 termsB 4 6 = true := by decide +kernel
theorem checkB4_7 : checkSlice 7 7 termsB 4 7 = true := by decide +kernel

theorem checkB4 : checkRow 7 7 termsB 4 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB4_0
  · exact checkB4_1
  · exact checkB4_2
  · exact checkB4_3
  · exact checkB4_4
  · exact checkB4_5
  · exact checkB4_6
  · exact checkB4_7

end TrapezoidA4
