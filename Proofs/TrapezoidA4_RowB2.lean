import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB2_0 : checkSlice 7 7 termsB 2 0 = true := by decide +kernel
theorem checkB2_1 : checkSlice 7 7 termsB 2 1 = true := by decide +kernel
theorem checkB2_2 : checkSlice 7 7 termsB 2 2 = true := by decide +kernel
theorem checkB2_3 : checkSlice 7 7 termsB 2 3 = true := by decide +kernel
theorem checkB2_4 : checkSlice 7 7 termsB 2 4 = true := by decide +kernel
theorem checkB2_5 : checkSlice 7 7 termsB 2 5 = true := by decide +kernel
theorem checkB2_6 : checkSlice 7 7 termsB 2 6 = true := by decide +kernel
theorem checkB2_7 : checkSlice 7 7 termsB 2 7 = true := by decide +kernel

theorem checkB2 : checkRow 7 7 termsB 2 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB2_0
  · exact checkB2_1
  · exact checkB2_2
  · exact checkB2_3
  · exact checkB2_4
  · exact checkB2_5
  · exact checkB2_6
  · exact checkB2_7

end TrapezoidA4
