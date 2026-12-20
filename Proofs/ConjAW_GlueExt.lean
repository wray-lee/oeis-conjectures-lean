import Proofs.ConjAW_Join
import Proofs.ConjAW_Codec

namespace ConjAW

/-!
Gluing (the A-parametrised form of `w5_bij`, in `tour_words` shape). The source gives the
mutual inverse via `Subtype`; here A is parametrised, with tours on `graphW` and words on
`legalW`/`shapeW`. The set form of `tour_words` is bridged in the Bijection file via
`Set.ncard`/`Nat.card` with `param_eq`.
-/

open Finset SimpleGraph
open Leaper

variable {A d r : ℕ}

/-- Equivalence between tour edge sets and legal words (corresponding to `w5_bij`): a tour
gives, via `cycleW`, a two-factor; `noGhostW` gives the cut all-ones property; `decodeW` gives
the unique word; `joinW` turns monochromaticity into legality; and `encodeW` with `enc_eqW`
gives the unique edge set. -/
theorem bijW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) :
    Nonempty ({E : edgesW A d r // IsTour (graphW A d r) E} ≃
      {W : WordW A d // legalW r W}) := by
  let Atype := {E : edgesW A d r // IsTour (graphW A d r) E}
  let Btype := {W : WordW A d // legalW r W}
  have dec (e : Atype) := decodeW hA hd hp hr hc e.val
    ((cycleW hA hd hp hr hc e.val).mp e.property).1
    (noGhostW hA hd hp hr hc e.val e.property)
  have enc (w : Btype) := encodeW hA hd hp hr hc w.val w.property.1
  have fwd (e : Atype) : ∃ w : Btype, repW w.val (masksW A) e.val := by
    obtain ⟨w, ⟨hs, he⟩, _⟩ := dec e
    exact ⟨⟨w, (joinW hA hd hp hr hc w e.val hs he).mp
      ((cycleW hA hd hp hr hc e.val).mp e.property).2⟩, he⟩
  have rev (w : Btype) : ∃ e : Atype, repW w.val (masksW A) e.val := by
    obtain ⟨e, ⟨he, ht, _⟩, _⟩ := enc w
    exact ⟨⟨e, (cycleW hA hd hp hr hc e).mpr ⟨ht,
      (joinW hA hd hp hr hc w.val e w.property.1 he).mpr w.property⟩⟩, he⟩
  choose f hf using fwd
  choose g hg using rev
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · intro e
    have ok (a : Atype) := (cycleW hA hd hp hr hc a.val).mp a.property
    have clean (a : Atype) := noGhostW hA hd hp hr hc a.val a.property
    exact Subtype.ext ((enc (f e)).unique ⟨hg (f e), (ok _).1, clean (g (f e))⟩
      ⟨hf e, (ok e).1, clean e⟩)
  · intro w
    exact Subtype.ext ((dec (g w)).unique ⟨(f (g w)).property.1, hf (g w)⟩ ⟨w.property.1, hg w⟩)

#print axioms bijW
end ConjAW
