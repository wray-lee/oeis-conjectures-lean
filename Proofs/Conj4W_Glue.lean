import Proofs.Conj4W_Cycle
import Proofs.Conj4W_Ghost
import Proofs.Conj4W_Codec
import Proofs.Conj4W_Join

/-!
# r99 α=4 组 G 汇合：tour 边集 ≃ 合法词

镜像 Conj3W_Glue，谓词换名 w4RepE（见 Conj4W_Graph）。
-/

namespace Leaper
open Finset
variable {d r : ℕ}

theorem w4_bij (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) :
    Nonempty ({E : w4Edges d r // IsTour (w4Graph d r) E} ≃
      {W : w4Word d // w4Legal r W}) := by
  let A := {E : w4Edges d r // IsTour (w4Graph d r) E}
  let B := {W : w4Word d // w4Legal r W}
  have dec (e : A) := w4_decode hd hp hr hc e.val
    ((w4_cycle hd hp hr hc e.val).mp e.property).1 (w4_noGhost hd hp hr hc e.val e.property)
  have enc (w : B) := w4_encode hd hp hr hc w.val w.property.1
  have fwd (e : A) : ∃ w : B, w4RepE r w.val e.val := by
    obtain ⟨w,⟨hs,he⟩,_⟩ := dec e
    exact ⟨⟨w,(w4_join hd hp hr hc w e.val hs he).mp
      ((w4_cycle hd hp hr hc e.val).mp e.property).2⟩,he⟩
  have rev (w : B) : ∃ e : A, w4RepE r w.val e.val := by
    obtain ⟨e,⟨he,ht,_⟩,_⟩ := enc w
    exact ⟨⟨e,(w4_cycle hd hp hr hc e).mpr ⟨ht,
      (w4_join hd hp hr hc w.val e w.property.1 he).mpr w.property⟩⟩,he⟩
  choose f hf using fwd
  choose g hg using rev
  refine ⟨⟨f,g,?_,?_⟩⟩
  · intro e
    have ok (a : A) := (w4_cycle hd hp hr hc a.val).mp a.property
    have clean (a : A) := w4_noGhost hd hp hr hc a.val a.property
    exact Subtype.ext ((enc (f e)).unique ⟨hg (f e),(ok _).1,clean (g (f e))⟩
      ⟨hf e,(ok e).1,clean e⟩)
  · intro w
    exact Subtype.ext ((dec (g w)).unique ⟨(f (g w)).property.1,hf (g w)⟩ ⟨w.property.1,hg w⟩)

#print axioms w4_bij
end Leaper
