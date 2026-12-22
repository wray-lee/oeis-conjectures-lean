import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB6_0 : checkSlice 7 7 termsB 6 0 = true := by decide +kernel
theorem checkB6_1 : checkSlice 7 7 termsB 6 1 = true := by decide +kernel
theorem checkB6_2 : checkSlice 7 7 termsB 6 2 = true := by decide +kernel
theorem checkB6_3 : checkSlice 7 7 termsB 6 3 = true := by decide +kernel
theorem checkB6_4 : checkSlice 7 7 termsB 6 4 = true := by decide +kernel
theorem checkB6_5 : checkSlice 7 7 termsB 6 5 = true := by decide +kernel
theorem checkB6_6 : checkSlice 7 7 termsB 6 6 = true := by decide +kernel
theorem checkB6_7 : checkSlice 7 7 termsB 6 7 = true := by decide +kernel

theorem checkB6 : checkRow 7 7 termsB 6 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB6_0
  · exact checkB6_1
  · exact checkB6_2
  · exact checkB6_3
  · exact checkB6_4
  · exact checkB6_5
  · exact checkB6_6
  · exact checkB6_7

end TrapezoidA4
