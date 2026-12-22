import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB1_0 : checkSlice 7 7 termsB 1 0 = true := by decide +kernel
theorem checkB1_1 : checkSlice 7 7 termsB 1 1 = true := by decide +kernel
theorem checkB1_2 : checkSlice 7 7 termsB 1 2 = true := by decide +kernel
theorem checkB1_3 : checkSlice 7 7 termsB 1 3 = true := by decide +kernel
theorem checkB1_4 : checkSlice 7 7 termsB 1 4 = true := by decide +kernel
theorem checkB1_5 : checkSlice 7 7 termsB 1 5 = true := by decide +kernel
theorem checkB1_6 : checkSlice 7 7 termsB 1 6 = true := by decide +kernel
theorem checkB1_7 : checkSlice 7 7 termsB 1 7 = true := by decide +kernel

theorem checkB1 : checkRow 7 7 termsB 1 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB1_0
  · exact checkB1_1
  · exact checkB1_2
  · exact checkB1_3
  · exact checkB1_4
  · exact checkB1_5
  · exact checkB1_6
  · exact checkB1_7

end TrapezoidA4
