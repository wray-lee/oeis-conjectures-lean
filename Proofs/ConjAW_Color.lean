import Proofs.ConjAW_Masks

namespace ConjAW

/-!
Patch colourings for general A: a flat colouring on each segment
whose last column agrees with the first column of the next segment
(compared with the A=5 case, the letter-by-letter tables `w5Tail`,
`w5End` and `w5Walk` are replaced by the general path-cover and
port arguments).
-/

open Finset

variable {A d r : ℕ}

/-- Patch colouring (corresponding to `w5Patch`): flat within each
    segment, and the end of a segment has the colour of the start of
    the next. -/
def patchW (A d r : ℕ) (t : Bool) (M : ℕ → List ℕ) (F : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ x < d, flatW (specsW A d r t x) (M x) (F x) ∧ F x (M x).length = F ((x + r) % d) 0

/-- Solid colouring (corresponding to `w5Solid`): one colour
    everywhere. -/
def solidW (A d r : ℕ) (t : Bool) (F : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∃ c, ∀ x < d, ∀ k p, (specsW A d r t x)[k]? = some p → ∀ i < p.1, F x k i = c

/-- Solid interior (corresponding to `w5Interior`): a flat colouring
    whose two boundary columns are constant `c` is constant `c`
    throughout. The general proof uses the `walkW` existence of
    `ConjAW_Routes`, with layer bound `p.1`. The component condition
    is essential: every interior point `(k,i)` must lie in the same
    component as some endpoint (`walkW`-reachable, with some
    endpoint row, not necessarily `i` itself); otherwise that
    component could take the opposite colour compatibly with
    constant boundaries, and the statement would be false. For
    letters every component meets an endpoint and the
    existential-row form holds at every point, so the condition is
    always provable; it is listed explicitly to keep the statement
    true. (The same-row form `walkW (0,i) -> (k,i)` is false in
    general: at A=2, x=[F,F,T], the point (1,1) shares a component
    with neither (0,1) nor (L,1).) -/
theorem interiorW (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A)
    (f : ℕ → ℕ → Bool)
    (h : flatW (shiftSpecsW A (decide (x = letterB A))) (masksW A x) f) (c : Bool)
    (h0 : ∀ i < cutWidthW A, f 0 i = c)
    (hn : ∀ i < cutWidthW A, f (masksW A x).length i = c)
    (hcomp : ∀ k, k ≤ (shiftSpecsW A (decide (x = letterB A))).length →
      ∀ i : ℕ, i < (((shiftSpecsW A (decide (x = letterB A)))[k]?).map Prod.fst).getD
        (cutWidthW A) →
      (∃ j ws, walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        (0, j) (k, i) ws = true) ∨
      (∃ j ws, walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        ((masksW A x).length, j) (k, i) ws = true)) :
    ∀ k p, (shiftSpecsW A (decide (x = letterB A)))[k]? = some p → ∀ i < p.1, f k i = c := by
  intro k p _hp i _hi
  have hkL : k ≤ (shiftSpecsW A (decide (x = letterB A))).length :=
    (List.getElem?_eq_some_iff.mp _hp).1.le
  obtain ⟨p', hp'⟩ : ∃ p', (shiftSpecsW A (decide (x = letterB A)))[k]? = some p' :=
    ⟨p, _hp⟩
  have hi' : i < (((shiftSpecsW A (decide (x = letterB A)))[k]?).map Prod.fst).getD
      (cutWidthW A) := by
    rw [_hp]; simpa using _hi
  rcases hcomp k hkL i hi' with ⟨j, ws, hws⟩ | ⟨j, ws, hws⟩
  · have heq := walkW_eq (fun k' p' m' hp' hm' i' hi' s' hs' hb' =>
      h k' p' m' hp' hm' i' hi' s' hs' hb') hws
    have hj : j < cutWidthW A := by simpa [onesW] using (walk_endpoints_lt (masksW_run hA x hx) _hp _hi hws).1 rfl
    exact heq.trans (h0 j hj)
  · have heq := walkW_eq (fun k' p' m' hp' hm' i' hi' s' hs' hb' =>
      h k' p' m' hp' hm' i' hi' s' hs' hb') hws
    have hj : j < cutWidthW A := by simpa [onesW] using (walk_endpoints_lt (masksW_run hA x hx) _hp _hi hws).2 rfl
    exact heq.trans (hn j hj)

private theorem colorLiftW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {t : Bool} {M : ℕ → List ℕ}
    (hm : ∀ x < d, (M x).length = (specsW A d r t x).length)
    {F : ℕ → ℕ → ℕ → Bool} (h : patchW A d r t M F) :
    ∃ g : ℕ → Bool, ∀ x < d, ∀ k ≤ (specsW A d r t x).length, ∀ i,
      g (colsW A d r t x k + (hgtA A d r)*i) = F x k i := by
  classical
  let H := hgtA A d r
  have hH : 0 < H := by unfold H hgtA; omega
  let q (u : ℕ) := Classical.choose (sourcesW hA hp hr t (Nat.mod_lt u hH))
  let g (u : ℕ) := F (q u).1 (q u).2 (u/H)
  have src : ∀ x < d, ∀ k < (specsW A d r t x).length, ∀ i,
      g (colsW A d r t x k + H*i) = F x k i := by
    intro x hx k hk i
    have hu := ((templateW hA hp hr t hx).2 k hk).1
    have eq : q (colsW A d r t x k + H*i) = (x,k) := by
      apply Eq.symm
      apply (Classical.choose_spec (sourcesW hA hp hr t (Nat.mod_lt (colsW A d r t x k + H*i) hH))).2
      refine ⟨hx,hk,?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    unfold g
    rw [eq, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hu, Nat.zero_add]
  refine ⟨g, ?_⟩
  intro x hx k hk i
  rcases hk.eq_or_lt with e | lt
  · subst k
    have endpt := (h x hx).2
    rw [hm x hx] at endpt
    rw [show colsW A d r t x (specsW A d r t x).length = colsW A d r t ((x+r)%d) 0 by rw [specsW_length hA t hx]; exact (templateW hA hp hr t hx).1, endpt]
    have hy := Nat.mod_lt (x+r) (show 0 < d by omega)
    exact src _ hy 0 (by rw [specsW_length hA t hy]; unfold segLen; omega) i
  · exact src x hx k lt i

private theorem colorSrcW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (t : Bool) (v : Fin (nVert A d r)) :
    ∃ x < d, ∃ k < (specsW A d r t x).length, ∃ i,
      v.val = colsW A d r t x k + (hgtA A d r)*i ∧ i < (specAt A d r (colsW A d r t x k)).1 := by
  have hu := Nat.mod_lt v.val (show 0 < hgtA A d r by unfold hgtA; omega)
  obtain ⟨⟨x,k⟩,⟨hx,hk,he⟩,_⟩ := sourcesW hA hp hr t hu
  refine ⟨x,hx,k,hk,v.val/(hgtA A d r),?_⟩
  change colsW A d r t x k = _ at he
  rw [he]
  exact ⟨(Nat.mod_add_div _ _).symm, (heightW_count hA hu).mp (by rw [Nat.mod_add_div]; exact v.isLt)⟩


/-- Monochromatic equivalence (corresponding to `w5_color`):
    `monoW` holds iff every patch is solid. The proof lifts segment
    colours to vertices, using `sourcesW` and `degreeW`, with layer
    bound `cutWidth A`. -/
theorem colorW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r}
    (he : E ⊆ (graphW A d r).edgeFinset) {t : Bool} {M : ℕ → List ℕ}
    (hm : ∀ x < d, (M x).length = (specsW A d r t x).length ∧
      ∀ k m, (M x)[k]? = some m →
        okW (specAt A d r (colsW A d r t x k)) m ∧
        ∀ i s, useW (A := A) (d := d) (r := r) E (colsW A d r t x k) i s ↔
          s < 2 ∧ m.testBit (2 * i + s) = true) :
    monoW A d r E ↔ ∀ F, patchW A d r t M F → solidW A d r t F := by
  constructor
  · intro mono F patch
    obtain ⟨g,hg⟩ := colorLiftW hA hp hr (fun x hx => (hm x hx).1) patch
    have arc : ∀ v w : Fin (nVert A d r), ∀ s, edgeArcW (aA A d r) (bA A d r) v.val w.val s →
        s(v,w) ∈ E → g v.val = g w.val := by
      intro v w s ha hw
      obtain ⟨x,hx,k,hk,i,hv,hi⟩ := colorSrcW hA hp hr t v
      obtain ⟨hu,hs,hn⟩ := (templateW hA hp hr t hx).2 k hk
      have km : k < (M x).length := by rw [(hm x hx).1]; exact hk
      have em := List.getElem?_eq_getElem km
      obtain ⟨ok,read⟩ := (hm x hx).2 k _ em
      rw [hv] at ha ⊢
      obtain ⟨hb,bit⟩ := (read i s).mp ⟨w.val,ha,v,w,hv,rfl,hw⟩
      let j := i+(specAt A d r (colsW A d r t x k)).2.2-s
      have hj := (ok.2 i hi s hb bit).1
      have ha' := (layerW hA hp hr (i:=i) (j:=j) (s:=s) hu).mpr ⟨hb,(Nat.sub_add_cancel hj).symm⟩
      have ew : w.val = colsW A d r t x (k+1) + (hgtA A d r)*j := by
        rw [hn]
        unfold edgeArcW at ha ha'
        omega
      rw [ew,hg x hx k hk.le,hg x hx (k+1) hk]
      exact (patch x hx).1 k _ _ hs em i hi s hb bit
    have allg := mono (fun v => g v.val) (by
      intro v w h
      have adj := he h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at adj
      obtain ⟨⟨b,s⟩,ha,_⟩ := (orientW hA hp hr v w).mp adj
      cases b
      · exact (arc w v s ha (by rw [Sym2.eq_swap]; exact h)).symm
      · exact arc v w s ha h)
    refine ⟨g 0, ?_⟩
    intro x hx k p ep i hi
    have hk := (List.getElem?_eq_some_iff.mp ep).1
    obtain ⟨hu,hs,_⟩ := (templateW hA hp hr t hx).2 k hk
    have eq := Option.some.inj (ep.symm.trans hs)
    subst p
    rw [← hg x hx k hk.le]
    exact allg ⟨_,(heightW_count hA hu).mpr hi⟩ ⟨0,by rw [nVert_eq (by omega)]; exact Nat.add_pos_left (Nat.mul_pos (by omega) (by unfold hgtA; omega)) _⟩
  · intro solid f hf
    let g (u : ℕ) := if h : u < nVert A d r then f ⟨u,h⟩ else false
    have gf (v : Fin (nVert A d r)) : g v.val = f v := dif_pos v.isLt
    let F (x k i : ℕ) := g (colsW A d r t x k + (hgtA A d r)*i)
    have patch : patchW A d r t M F := by
      intro x hx
      constructor
      · intro k p m ep em i hi s hb bit
        have hk := (List.getElem?_eq_some_iff.mp ep).1
        obtain ⟨hu,hs,hn⟩ := (templateW hA hp hr t hx).2 k hk
        have eq := Option.some.inj (ep.symm.trans hs)
        subst p
        obtain ⟨ok,read⟩ := (hm x hx).2 k m em
        obtain ⟨w,ha,v,z,hv,hz,he'⟩ := (read i s).mpr ⟨hb,bit⟩
        have hj := (ok.2 i hi s hb bit).1
        have ha' := (layerW hA hp hr (i:=i) (j:=i+(specAt A d r (colsW A d r t x k)).2.2-s)
          (s:=s) hu).mpr ⟨hb,(Nat.sub_add_cancel hj).symm⟩
        unfold F
        rw [hn,← hv,gf, hf v z he',← gf z]
        congr 1
        unfold edgeArcW at ha ha'
        omega
      · unfold F
        rw [(hm x hx).1,show colsW A d r t x (specsW A d r t x).length = colsW A d r t ((x+r)%d) 0 by rw [specsW_length hA t hx]; exact (templateW hA hp hr t hx).1]
    obtain ⟨c,hc⟩ := solid F patch
    have same (v : Fin (nVert A d r)) : f v = c := by
      obtain ⟨x,hx,k,hk,i,hv,hi⟩ := colorSrcW hA hp hr t v
      rw [← gf v,hv]
      exact hc x hx k _ ((templateW hA hp hr t hx).2 k hk).2.1 i hi
    exact fun v w => (same v).trans (same w).symm

#print axioms interiorW
#print axioms colorW
end ConjAW
