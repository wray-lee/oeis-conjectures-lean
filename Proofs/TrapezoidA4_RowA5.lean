import Proofs.TrapezoidA4_Engine

/-! Kernel evaluation of one row of the finite check. -/

namespace TrapezoidA4

theorem checkA5 : checkRow 6 8 termsA 5 = true := by decide +kernel

end TrapezoidA4
