import Proofs.Conj3UK_FlowTab
import Proofs.Conj3UK_ArcsG9A

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: tightness interface

`kTabTight` split along the four branches of the move choice `kmvT`
(`S`+`Bm`, `S`+`Am`, `Bp` rows, default `Ap`).
-/

namespace Leaper

/-- Tightness of move `m` at state `(w, c)`: `wt + want(far, -c) ≤ want(w, c)`. -/
def kTightAt (k d r w : ℕ) (c : ℤ) (m : KMove) : Prop :=
  kwt k d r c m w +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0) (knext k d r m w) ≤
    kwantT k d r w c

theorem kTabTight_of_parts {k d r : ℕ}
    (hSBm : ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      kSRowT k d r w c → kSBmT k d r w c → kTightAt k d r w c KMove.Bm)
    (hSAm : ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      kSRowT k d r w c → ¬ kSBmT k d r w c → kTightAt k d r w c KMove.Am)
    (hPBp : ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      ¬ kSRowT k d r w c → kPBpT k d r w c → kTightAt k d r w c KMove.Bp)
    (hAp : ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      ¬ kSRowT k d r w c → ¬ kPBpT k d r w c → kTightAt k d r w c KMove.Ap) :
    kTabTight k d r := by
  intro w hw c hc
  unfold kmvT
  by_cases h1 : kSRowT k d r w c
  · by_cases h2 : kSBmT k d r w c
    · rw [if_pos h1, if_pos h2]; exact hSBm w hw c hc h1 h2
    · rw [if_pos h1, if_neg h2]; exact hSAm w hw c hc h1 h2
  · by_cases h3 : kPBpT k d r w c
    · rw [if_neg h1, if_pos h3]; exact hPBp w hw c hc h1 h3
    · rw [if_neg h1, if_neg h3]; exact hAp w hw c hc h1 h3

end Leaper
