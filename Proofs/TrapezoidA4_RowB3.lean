import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB3_0 : checkSlice 7 7 termsB 3 0 = true := by decide +kernel
theorem checkB3_1 : checkSlice 7 7 termsB 3 1 = true := by decide +kernel
theorem checkB3_2 : checkSlice 7 7 termsB 3 2 = true := by decide +kernel
theorem checkB3_3 : checkSlice 7 7 termsB 3 3 = true := by decide +kernel
theorem checkB3_4 : checkSlice 7 7 termsB 3 4 = true := by decide +kernel
theorem checkB3_5 : checkSlice 7 7 termsB 3 5 = true := by decide +kernel
theorem checkB3_6 : checkSlice 7 7 termsB 3 6 = true := by decide +kernel
theorem checkB3_7 : checkSlice 7 7 termsB 3 7 = true := by decide +kernel

theorem checkB3 : checkRow 7 7 termsB 3 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB3_0
  · exact checkB3_1
  · exact checkB3_2
  · exact checkB3_3
  · exact checkB3_4
  · exact checkB3_5
  · exact checkB3_6
  · exact checkB3_7

end TrapezoidA4
