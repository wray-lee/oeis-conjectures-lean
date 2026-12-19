import Proofs.Leaper_MuVarUp
import Proofs.Leaper_MuVarLowUniq

/-! Beluhov 猜想 2：由阈值处的上界和阈值以下的唯一性确定 `muVar`。 -/

namespace Leaper

theorem muVar_conj2 (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hcop : Nat.Coprime a b) :
    muVar a b = ((2 * (a + b) : ℕ) : WithTop ℕ) :=
  le_antisymm (muVar_le_conj2 a b ha hab hcop)
    (le_muVar_of_unique_below (conj2_unique_below a b ha hab hcop))

end Leaper
