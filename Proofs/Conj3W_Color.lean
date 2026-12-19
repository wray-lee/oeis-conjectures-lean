import Proofs.Conj3W_Graph
import Proofs.Conj3W_Local

namespace Leaper
variable {d r : ℕ}

def w3Patch (d r : ℕ) (t : Bool) (M : ℕ → List ℕ) (F : ℕ → ℕ → ℕ → Bool) :=
  ∀ x < d, w3Flat (w3Specs t d r x) (M x) (F x) ∧ F x (M x).length = F ((x+r)%d) 0

def w3Solid (d r : ℕ) (t : Bool) (F : ℕ → ℕ → ℕ → Bool) :=
  ∃ c, ∀ x < d, ∀ k p, (w3Specs t d r x)[k]? = some p → ∀ i < p.1, F x k i = c

private theorem w3ColorLift (hp : 0 < r) (hr : r < d) {t : Bool} {M : ℕ → List ℕ}
    (hl : ∀ x < d, (M x).length = (w3Specs t d r x).length)
    {F : ℕ → ℕ → ℕ → Bool} (h : w3Patch d r t M F) :
    ∃ g : ℕ → Bool, ∀ x < d, ∀ k ≤ (w3Specs t d r x).length, ∀ i,
      g (w3Cols t d r x k + (5*d+2*r)*i) = F x k i := by
  classical
  let H := 5*d+2*r
  have hH : 0 < H := by unfold H; omega
  let q (u : ℕ) := Classical.choose (w3_sources hp hr t (Nat.mod_lt u hH))
  let g (u : ℕ) := F (q u).1 (q u).2 (u/H)
  have src : ∀ x < d, ∀ k < (w3Specs t d r x).length, ∀ i,
      g (w3Cols t d r x k + H*i) = F x k i := by
    intro x hx k hk i
    have hu := ((w3_template hp hr t hx).2 k hk).1
    have eq : q (w3Cols t d r x k + H*i) = (x,k) := by
      apply Eq.symm
      apply (Classical.choose_spec (w3_sources hp hr t (Nat.mod_lt (w3Cols t d r x k + H*i) hH))).2
      refine ⟨hx,hk,?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    unfold g
    rw [eq, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hu, Nat.zero_add]
  refine ⟨g, ?_⟩
  intro x hx k hk i
  rcases hk.eq_or_lt with e | lt
  · subst k
    have endpt := (h x hx).2
    rw [hl x hx] at endpt
    rw [(w3_template hp hr t hx).1, endpt]
    have hy := Nat.mod_lt (x+r) (show 0 < d by omega)
    exact src _ hy 0 (by rw [w3_specs_len t hy]; split <;> decide) i
  · exact src x hx k lt i

private theorem w3ColorSrc (hp : 0 < r) (hr : r < d) (t : Bool) (v : Fin (w3N d r)) :
    ∃ x < d, ∃ k < (w3Specs t d r x).length, ∃ i,
      v.val = w3Cols t d r x k + (5*d+2*r)*i ∧ i < (w3SpecAt d r (w3Cols t d r x k)).1 := by
  have hu := Nat.mod_lt v.val (show 0 < 5*d+2*r by omega)
  obtain ⟨⟨x,k⟩,⟨hx,hk,he⟩,_⟩ := w3_sources hp hr t hu
  refine ⟨x,hx,k,hk,v.val/(5*d+2*r),?_⟩
  change w3Cols t d r x k = _ at he
  rw [he]
  exact ⟨(Nat.mod_add_div _ _).symm, (w3_height hu).mp (by rw [Nat.mod_add_div]; exact v.isLt)⟩

theorem w3_color (hp : 0 < r) (hr : r < d) {E : w3Edges d r}
    (he : E ⊆ (w3Graph d r).edgeFinset) {t : Bool} {M : ℕ → List ℕ}
    (hm : ∀ x < d, (M x).length = (w3Specs t d r x).length ∧
      ∀ k m, (M x)[k]? = some m →
        w3OK (w3SpecAt d r (w3Cols t d r x k)) m ∧
        ∀ i s, w3Use (d:=d) (r:=r) E (w3Cols t d r x k) i s ↔
          s < 2 ∧ m.testBit (2*i+s) = true) :
    w3Mono d r E ↔ ∀ F, w3Patch d r t M F → w3Solid d r t F := by
  constructor
  · intro mono F patch
    obtain ⟨g,hg⟩ := w3ColorLift hp hr (fun x hx => (hm x hx).1) patch
    have arc : ∀ v w : Fin (w3N d r), ∀ s, w3Arc (2*d+r) (3*d+r) v.val w.val s →
        s(v,w) ∈ E → g v.val = g w.val := by
      intro v w s ha hw
      obtain ⟨x,hx,k,hk,i,hv,hi⟩ := w3ColorSrc hp hr t v
      obtain ⟨hu,hs,hn⟩ := (w3_template hp hr t hx).2 k hk
      have km : k < (M x).length := by rw [(hm x hx).1]; exact hk
      have em := List.getElem?_eq_getElem km
      obtain ⟨ok,read⟩ := (hm x hx).2 k _ em
      rw [hv] at ha ⊢
      obtain ⟨hb,bit⟩ := (read i s).mp ⟨w.val,ha,v,w,hv,rfl,hw⟩
      let j := i+(w3SpecAt d r (w3Cols t d r x k)).2.2-s
      have hj := (ok.2 i hi s hb bit).1
      have ha' := (w3_layer hp hr (i:=i) (j:=j) (s:=s) hu).mpr ⟨hb,(Nat.sub_add_cancel hj).symm⟩
      have ew : w.val = w3Cols t d r x (k+1) + (5*d+2*r)*j := by
        rw [hn]
        unfold w3Arc at ha ha'
        omega
      rw [ew,hg x hx k hk.le,hg x hx (k+1) hk]
      exact (patch x hx).1 k _ _ hs em i hi s hb bit
    have allg := mono (fun v => g v.val) (by
      intro v w h
      have adj := he h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at adj
      obtain ⟨⟨b,s⟩,ha,_⟩ := (w3_orient hp hr v w).mp adj
      cases b
      · exact (arc w v s ha (by rw [Sym2.eq_swap]; exact h)).symm
      · exact arc v w s ha h)
    refine ⟨g 0, ?_⟩
    intro x hx k p ep i hi
    have hk := (List.getElem?_eq_some_iff.mp ep).1
    obtain ⟨hu,hs,_⟩ := (w3_template hp hr t hx).2 k hk
    have eq := Option.some.inj (ep.symm.trans hs)
    subst p
    rw [← hg x hx k hk.le]
    exact allg ⟨_,(w3_height hu).mpr hi⟩ ⟨0,by unfold w3N; omega⟩
  · intro solid f hf
    let g (u : ℕ) := if h : u < w3N d r then f ⟨u,h⟩ else false
    have gf (v : Fin (w3N d r)) : g v.val = f v := dif_pos v.isLt
    let F (x k i : ℕ) := g (w3Cols t d r x k + (5*d+2*r)*i)
    have patch : w3Patch d r t M F := by
      intro x hx
      constructor
      · intro k p m ep em i hi s hb bit
        have hk := (List.getElem?_eq_some_iff.mp ep).1
        obtain ⟨hu,hs,hn⟩ := (w3_template hp hr t hx).2 k hk
        have eq := Option.some.inj (ep.symm.trans hs)
        subst p
        obtain ⟨ok,read⟩ := (hm x hx).2 k m em
        obtain ⟨w,ha,v,z,hv,hz,he'⟩ := (read i s).mpr ⟨hb,bit⟩
        have hj := (ok.2 i hi s hb bit).1
        have ha' := (w3_layer hp hr (i:=i) (j:=i+(w3SpecAt d r (w3Cols t d r x k)).2.2-s)
          (s:=s) hu).mpr ⟨hb,(Nat.sub_add_cancel hj).symm⟩
        unfold F
        rw [hn,← hv,gf, hf v z he',← gf z]
        congr 1
        unfold w3Arc at ha ha'
        omega
      · unfold F
        rw [(hm x hx).1,(w3_template hp hr t hx).1]
    obtain ⟨c,hc⟩ := solid F patch
    have same (v : Fin (w3N d r)) : f v = c := by
      obtain ⟨x,hx,k,hk,i,hv,hi⟩ := w3ColorSrc hp hr t v
      rw [← gf v,hv]
      exact hc x hx k _ ((w3_template hp hr t hx).2 k hk).2.1 i hi
    exact fun v w => (same v).trans (same w).symm

#print axioms w3_color
end Leaper
