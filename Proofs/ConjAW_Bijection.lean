import Proofs.ConjAW_GlueExt
import Proofs.ConjAW_DefsG

namespace ConjAW
open Leaper

-- After `param_eq` restores `a` and `b`, use `bijW`.
theorem tour_words (a b : ℕ) (hc : Nat.Coprime a b) (ha : 2 ≤ b/(b-a)) (hd : 2 < b-a) :
    Nonempty (↥{E : Finset (Sym2 (Fin (2*(b/(b-a))*b-(b-a)))) |
      IsTour (piGraph a b (2*(b/(b-a))*b-(b-a))) E} ≃ ↥(Words (b/(b-a)) (b-a) (a%(b-a)))) := by
  -- param_eq restores a=(A-1)d+r, b=Ad+r with A=b/(b-a), d=b-a, r=a%d.
  obtain ⟨hea, heb, -, hr0, hrd, hcoprd⟩ := param_eq hc rfl hd
  have haA : aA (b/(b-a)) (b-a) (a%(b-a)) = a := hea.symm
  have hbA : bA (b/(b-a)) (b-a) (a%(b-a)) = b := heb.symm
  have hn : nVert (b/(b-a)) (b-a) (a%(b-a)) = 2*(b/(b-a))*b-(b-a) := by
    unfold nVert
    rw [show bA (b/(b-a)) (b-a) (a%(b-a)) = b/(b-a) * (b-a) + a%(b-a) from rfl, ← heb]
  -- graphW/edgesW at (A,d,r) are piGraph a b N on Finset (Sym2 (Fin N)) once hn/haA/hbA rewrite.
  have h1 : {E : edgesW (b/(b-a)) (b-a) (a%(b-a)) // IsTour (graphW (b/(b-a)) (b-a) (a%(b-a))) E}
      = ↥{E : Finset (Sym2 (Fin (2*(b/(b-a))*b-(b-a)))) |
          IsTour (piGraph a b (2*(b/(b-a))*b-(b-a))) E} := by
    unfold edgesW graphW
    rw [hn, haA, hbA]
    rfl
  obtain ⟨e⟩ := bijW (A := b/(b-a)) (d := b-a) (r := a%(b-a)) ha hd hr0 hrd hcoprd
  -- transport the graphW/legalW equivalence to the set-form tour type and Words subtype.
  exact ⟨(Equiv.cast h1).symm.trans (e.trans (Equiv.subtypeEquivRight (fun W => legalW_iff_mem_words W)))⟩

#print axioms tour_words
end ConjAW
