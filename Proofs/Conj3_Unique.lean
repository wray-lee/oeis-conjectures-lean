import Proofs.Conj3UK_TightAll
import Proofs.Conj3U_Main

/-!
# Beluhov Conjecture 3: uniqueness

`b / (b - a) = 2` is `unique_tour_k1`; `b / (b - a) ≥ 4` is `unique_tour_K`.
-/

namespace Leaper

theorem unique_tour_conj3 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E := by
  by_cases h2 : b / (b - a) = 2
  · exact unique_tour_k1 a b hab hb2 hcop hev hr h2
  · have hpos : 0 < b / (b - a) := Nat.div_pos (Nat.sub_le b a) (by omega)
    exact unique_tour_K a b hab hb2 hcop hev hr (by omega)

end Leaper
