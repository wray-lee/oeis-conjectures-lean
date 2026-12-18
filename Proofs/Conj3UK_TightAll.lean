import Proofs.Conj3UK_TightSBm
import Proofs.Conj3UK_TightSAm
import Proofs.Conj3UK_TightPBp
import Proofs.Conj3UK_TightApLo
import Proofs.Conj3UK_TightApHi
import Proofs.Conj3UK_Uniq

/-!
# Beluhov Conjecture 3 uniqueness, `alpha = 2k ≥ 4`: table tightness and the unconditional result

The five branch theorems (`S`-row `Bm`, `S`-row `Am`, `Bp` rows, default `Ap` with `q < Z` and
`q ≥ Z`) cover every move chosen by `kmvT`, so `kTabTight` holds for all admissible `(k, d, r)`.
Plugging it into `unique_tour_K_of_tight` removes the tightness hypothesis.
-/

namespace Leaper

theorem kTabTight_all {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d) : kTabTight k d r :=
  kTabTight_of_parts (kTight_SBm hk hd hr hmr hcop) (kTight_SAm hk hd hr hmr hcop)
    (kTight_PBp hk hd hr hmr hcop)
    (fun w hw c hc hS hP => by
      by_cases hq : kbq k d r w < kbZ k
      · exact kTight_ApLo hk hd hr hmr hcop w hw c hc hS hP hq
      · exact kTight_ApHi hk hd hr hmr hcop w hw c hc hS hP (by omega))

/-- Uniqueness of the tour for even `alpha = b / (b - a) ≥ 4`. -/
theorem unique_tour_K (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) (hk4 : 4 ≤ b / (b - a)) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E :=
  unique_tour_K_of_tight a b hab hb2 hcop hev hr hk4
    (fun _ _ _ hk hd hr hmr hcop => kTabTight_all hk hd hr hmr hcop)

end Leaper
