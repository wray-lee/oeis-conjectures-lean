import Proofs.TrapezoidA4_Engine

/-! Kernel evaluation of one row of the finite check. -/

namespace TrapezoidA4

theorem checkA1 : checkRow 6 8 termsA 1 = true := by decide +kernel

end TrapezoidA4
