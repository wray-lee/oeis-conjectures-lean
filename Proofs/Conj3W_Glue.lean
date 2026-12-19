import Proofs.Conj3W_Cycle
import Proofs.Conj3W_Ghost
import Proofs.Conj3W_Codec
import Proofs.Conj3W_Join

/-!
# r94 α=3 组 G 汇合：tour 边集 ≃ 合法词

证明照抄 .scratch/r94-a3/arch/plan2.txt:104-129（arch 已用占位骨架编译检查过，骨架不在 Proofs/ 中）。
-/

namespace Leaper
open Finset
variable {d r : ℕ}

theorem w3_bij (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) :
    Nonempty ({E : w3Edges d r // IsTour (w3Graph d r) E} ≃
      {W : w3Word d // w3Legal r W}) := by
  let A := {E : w3Edges d r // IsTour (w3Graph d r) E}
  let B := {W : w3Word d // w3Legal r W}
  have dec (e : A) := w3_decode hd hp hr hc e.val
    ((w3_cycle hd hp hr hc e.val).mp e.property).1 (w3_noGhost hd hp hr hc e.val e.property)
  have enc (w : B) := w3_encode hd hp hr hc w.val w.property.1
  have fwd (e : A) : ∃ w : B, w3Rep r w.val e.val := by
    obtain ⟨w,⟨hs,he⟩,_⟩ := dec e
    exact ⟨⟨w,(w3_join hd hp hr hc w e.val hs he).mp
      ((w3_cycle hd hp hr hc e.val).mp e.property).2⟩,he⟩
  have rev (w : B) : ∃ e : A, w3Rep r w.val e.val := by
    obtain ⟨e,⟨he,ht,_⟩,_⟩ := enc w
    exact ⟨⟨e,(w3_cycle hd hp hr hc e).mpr ⟨ht,
      (w3_join hd hp hr hc w.val e w.property.1 he).mpr w.property⟩⟩,he⟩
  choose f hf using fwd
  choose g hg using rev
  refine ⟨⟨f,g,?_,?_⟩⟩
  · intro e
    have ok (a : A) := (w3_cycle hd hp hr hc a.val).mp a.property
    have clean (a : A) := w3_noGhost hd hp hr hc a.val a.property
    exact Subtype.ext ((enc (f e)).unique ⟨hg (f e),(ok _).1,clean (g (f e))⟩
      ⟨hf e,(ok e).1,clean e⟩)
  · intro w
    exact Subtype.ext ((dec (g w)).unique ⟨(f (g w)).property.1,hf (g w)⟩ ⟨w.property.1,hg w⟩)

#print axioms w3_bij
end Leaper
