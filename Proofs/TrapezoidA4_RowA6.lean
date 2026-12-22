import Proofs.TrapezoidA4_Engine

/-! Kernel evaluation of one row of the finite check. -/

namespace TrapezoidA4

theorem checkA6 : checkRow 6 8 termsA 6 = true := by decide +kernel

end TrapezoidA4
