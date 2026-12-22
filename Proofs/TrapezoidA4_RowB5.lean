import Proofs.TrapezoidA4_Slice
import Mathlib.Tactic.IntervalCases

/-! Kernel evaluation of one row of the finite check, slice by slice. -/

set_option Elab.async false

namespace TrapezoidA4

theorem checkB5_0 : checkSlice 7 7 termsB 5 0 = true := by decide +kernel
theorem checkB5_1 : checkSlice 7 7 termsB 5 1 = true := by decide +kernel
theorem checkB5_2 : checkSlice 7 7 termsB 5 2 = true := by decide +kernel
theorem checkB5_3 : checkSlice 7 7 termsB 5 3 = true := by decide +kernel
theorem checkB5_4 : checkSlice 7 7 termsB 5 4 = true := by decide +kernel
theorem checkB5_5 : checkSlice 7 7 termsB 5 5 = true := by decide +kernel
theorem checkB5_6 : checkSlice 7 7 termsB 5 6 = true := by decide +kernel
theorem checkB5_7 : checkSlice 7 7 termsB 5 7 = true := by decide +kernel

theorem checkB5 : checkRow 7 7 termsB 5 = true := by
  refine checkRow_of_slices fun b hb => ?_
  interval_cases b
  · exact checkB5_0
  · exact checkB5_1
  · exact checkB5_2
  · exact checkB5_3
  · exact checkB5_4
  · exact checkB5_5
  · exact checkB5_6
  · exact checkB5_7

end TrapezoidA4
