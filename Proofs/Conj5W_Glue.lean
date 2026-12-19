import Proofs.Conj5W_Cycle
import Proofs.Conj5W_Ghost
import Proofs.Conj5W_Codec
import Proofs.Conj5W_Join

/-!
# r106 α=5 组 G 汇合：tour 边集 ≃ 合法词

镜像 Conj4W_Glue，谓词换名 w5RepE（见 Conj5W_Graph）。
-/

namespace Leaper
open Finset
variable {d r : ℕ}

theorem w5_bij (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) :
    Nonempty ({E : w5Edges d r // IsTour (w5Graph d r) E} ≃
      {W : w5Word d // w5Legal r W}) := by
  let A := {E : w5Edges d r // IsTour (w5Graph d r) E}
  let B := {W : w5Word d // w5Legal r W}
  have dec (e : A) := w5_decode hd hp hr hc e.val
    ((w5_cycle hd hp hr hc e.val).mp e.property).1 (w5_noGhost hd hp hr hc e.val e.property)
  have enc (w : B) := w5_encode hd hp hr hc w.val w.property.1
  have fwd (e : A) : ∃ w : B, w5RepE r w.val e.val := by
    obtain ⟨w,⟨hs,he⟩,_⟩ := dec e
    exact ⟨⟨w,(w5_join hd hp hr hc w e.val hs he).mp
      ((w5_cycle hd hp hr hc e.val).mp e.property).2⟩,he⟩
  have rev (w : B) : ∃ e : A, w5RepE r w.val e.val := by
    obtain ⟨e,⟨he,ht,_⟩,_⟩ := enc w
    exact ⟨⟨e,(w5_cycle hd hp hr hc e).mpr ⟨ht,
      (w5_join hd hp hr hc w.val e w.property.1 he).mpr w.property⟩⟩,he⟩
  choose f hf using fwd
  choose g hg using rev
  refine ⟨⟨f,g,?_,?_⟩⟩
  · intro e
    have ok (a : A) := (w5_cycle hd hp hr hc a.val).mp a.property
    have clean (a : A) := w5_noGhost hd hp hr hc a.val a.property
    exact Subtype.ext ((enc (f e)).unique ⟨hg (f e),(ok _).1,clean (g (f e))⟩
      ⟨hf e,(ok e).1,clean e⟩)
  · intro w
    exact Subtype.ext ((dec (g w)).unique ⟨(f (g w)).property.1,hf (g w)⟩ ⟨w.property.1,hg w⟩)

#print axioms w5_bij
end Leaper
