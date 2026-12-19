import Proofs.Conj3W_Graph
import Proofs.Conj3W_Local
namespace Leaper
open Finset
variable {d r : ℕ}

def w3Reads (d r : ℕ) (E : w3Edges d r) (t : Bool) (M : ℕ → List ℕ) : Prop :=
  ∀ x < d, (M x).length = (w3Specs t d r x).length ∧
    ∀ k m, (M x)[k]? = some m →
      w3OK (w3SpecAt d r (w3Cols t d r x k)) m ∧
      ∀ i s, w3Use (d:=d) (r:=r) E (w3Cols t d r x k) i s ↔
        s < 2 ∧ m.testBit (2*i+s) = true

private theorem w3Pack (n : ℕ) (P : ℕ → Prop) :
    ∃ m < 2^n, ∀ k, Nat.testBit m k = true ↔ k < n ∧ P k := by
  classical
  induction n generalizing P with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih (fun k => P (k+1))
    let b := if P 0 then 1 else 0
    have hb : b < 2 := by unfold b; split <;> decide
    refine ⟨2*m+b, by rw [pow_succ]; omega, ?_⟩
    rintro (_|k)
    · have e : (2*m+b)%2 = b := by omega
      simp [Nat.testBit, e, b]
    · have e : (2*m+b) / 2^(k+1) = m / 2^k := by
        rw [pow_succ, Nat.mul_comm (2^k), ← Nat.div_div_eq_div_mul, show (2*m+b)/2=m by omega]
      simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow, e, Nat.succ_lt_succ_iff] using
        (show (2*m+b).testBit (k+1) = true ↔ k+1 < n+1 ∧ P (k+1) by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, e, Nat.succ_lt_succ_iff]
          simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow] using h k)

variable {E : w3Edges d r} {t : Bool} {M : ℕ → List ℕ}
private theorem w3UseBounds (hp : 0 < r) (hr : r < d) {u i s : ℕ} (hu : u < 5*d+2*r)
    (h : w3Use (d:=d) (r:=r) E u i s) :
    let p := w3SpecAt d r u
    i < p.1 ∧ s < 2 ∧ s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s := by
  intro p
  let H := 5*d+2*r
  let U := (u+(2*d+r))%H
  obtain ⟨w,ha,v,z,hv,hz,_⟩ := h
  have hw : w%H = U := by
    unfold U
    rcases ha with ⟨_,a⟩|⟨_,a⟩
    · rw [← a, Nat.add_right_comm, Nat.add_mul_mod_self_left]
    · rw [show u+(2*d+r) = u+(2*d+r) from rfl]
      calc
        _ = (w+H)%H := (Nat.add_mod_right _ _).symm
        _ = (u+(2*d+r)+H*i)%H := by congr 1; unfold H; omega
        _ = _ := Nat.add_mul_mod_self_left _ _ _
  have ew : w = U + H*(w/H) := by rw [← hw]; exact (Nat.mod_add_div _ _).symm
  have hj : w/H < p.2.1 := (w3_height (u:=U) (d:=d) (r:=r) (Nat.mod_lt _ (by omega))).mp
    (by rw [← ew, ← hz]; exact z.isLt)
  have hl := (w3_layer hp hr (i:=i) (j:=w/H) (s:=s) hu).mp (by rw [← ew]; exact ha)
  refine ⟨(w3_height hu).mp (by rw [← hv]; exact v.isLt), hl.1, ?_⟩
  have eq : i+p.2.2 = w/H+s := hl.2
  rw [eq]
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right hj _⟩

theorem w3_read_exists (hp : 0 < r) (hr : r < d) (E : w3Edges d r) (t : Bool) :
    ∃ M, w3Reads d r E t M := by
  choose f hf hb using fun u => w3Pack (2*(w3SpecAt d r u).1)
    (fun k => w3Use (d:=d) (r:=r) E u (k/2) (k%2))
  refine ⟨fun x => (List.range (w3Specs t d r x).length).map (fun k => f (w3Cols t d r x k)), ?_⟩
  intro x hx
  refine ⟨by simp, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  simp only [List.length_map, List.length_range] at hk
  rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hm
  subst m
  let u := w3Cols t d r x k
  have hu := ((w3_template hp hr t hx).2 k hk).1
  have bit (i s : ℕ) (hs : s < 2) : (f u).testBit (2*i+s) = true ↔
      2*i+s < 2*(w3SpecAt d r u).1 ∧ w3Use (d:=d) (r:=r) E u i s := by
    rw [hb, show (2*i+s)/2=i by omega, show (2*i+s)%2=s by omega]
  refine ⟨⟨hf u, fun i _ s hs h => (w3UseBounds hp hr hu ((bit i s hs).mp h).2).2.2⟩, ?_⟩
  intro i s
  constructor
  · intro h
    obtain ⟨hi,hs,_⟩ := w3UseBounds hp hr hu h
    exact ⟨hs, (bit i s hs).mpr ⟨by change i < (w3SpecAt d r u).1 at hi; omega,h⟩⟩
  · exact fun ⟨hs,h⟩ => ((bit i s hs).mp h).2

theorem w3_read_unique {E : w3Edges d r} {t : Bool} {M N : ℕ → List ℕ}
    (h : w3Reads d r E t M) (g : w3Reads d r E t N) : ∀ x < d, M x = N x := by
  intro x hx
  apply List.ext_getElem ((h x hx).1.trans (g x hx).1.symm)
  intro k hk hl
  have a := ((h x hx).2 k _ (List.getElem?_eq_getElem hk)).2
  have b := ((g x hx).2 k _ (List.getElem?_eq_getElem hl)).2
  apply Nat.eq_of_testBit_eq
  intro n
  have eq := (a (n/2) (n%2)).symm.trans (b (n/2) (n%2))
  apply Bool.eq_iff_iff.mpr
  simpa only [Nat.div_add_mod, Nat.mod_lt n (by decide : 0 < 2), true_and] using eq

private theorem w3RunOK {ps : List w3Spec} {z ms y : List ℕ} (h : w3Run ps z ms y)
    {k m : ℕ} {p : w3Spec} (a : ps[k]? = some p) (b : ms[k]? = some m) : w3OK p m := by
  induction ps generalizing z ms k with
  | nil => simp at a
  | cons p ps ih =>
    cases ms with
    | nil => simp at b
    | cons m ms =>
      rw [w3Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.1.1
      | succ k => exact ih h.2 a b

theorem w3_rep_reads {W : w3Word d} (hp : 0 < r) (hr : r < d) (h : w3Shape r W)
    {E : w3Edges d r} (he : w3Rep r W E) :
    w3Reads d r E true (fun x => w3Masks (w3At W x)) := by
  have shape (x) (hx : x < d) : decide (w3At W x = 10) = decide (d ≤ x+r) := by
    apply Bool.eq_iff_iff.mpr; simpa using h x hx
  have len (x) (hx : x < d) : (w3Masks (w3At W x)).length = (w3Specs true d r x).length := by
    rw [w3_size, shape x hx]; rfl
  intro x hx
  refine ⟨len x hx, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  rw [len x hx] at hk
  obtain ⟨hu,hs,_⟩ := (w3_template hp hr true hx).2 k hk
  have run := (w3_letters (decide (d ≤ x+r)) (w3Masks (w3At W x))).mpr
    ⟨w3At W x, ⟨shape x hx,rfl⟩, fun _ hl => w3_masks_inj hl.2⟩
  have ok := w3RunOK run hs hm
  refine ⟨ok, ?_⟩
  intro i s
  rw [he.2 _ hu]
  constructor
  · rintro ⟨y,hy,l,n,hn,eq,_,hs',hb⟩
    have hl := (List.getElem?_eq_some_iff.mp hn).choose
    rw [len y hy] at hl
    have e := (w3_sources hp hr true hu).unique (y₁:=(y,l)) (y₂:=(x,k))
      ⟨hy,hl,eq⟩ ⟨hx,hk,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have := Option.some.inj (hn.symm.trans hm)
    subst n; exact ⟨hs',hb⟩
  · rintro ⟨hs',hb⟩
    have e := Nat.testBit_mod_two_pow m (2*(w3SpecAt d r (w3Cols true d r x k)).1) (2*i+s)
    rw [Nat.mod_eq_of_lt ok.1, hb] at e
    have ht := of_decide_eq_true (Bool.and_eq_true_iff.mp e.symm).1
    have hi : i < (w3SpecAt d r (w3Cols true d r x k)).1 := by omega
    simp only [w3SpecAt] at hi
    exact ⟨x,hx,k,m,hm,rfl,by split at hi <;> omega,hs',hb⟩

private noncomputable def w3Z (d r : ℕ) (E : w3Edges d r) (u : ℕ) :=
  (List.range (w3SpecAt d r u).1).map (fun i => 2-w3Deg (d:=d) (r:=r) E u i)

private theorem w3Zget {u i : ℕ} (hi : i < (w3SpecAt d r u).1) :
    (w3Z d r E u)[i]?.getD 0 = 2-w3Deg (d:=d) (r:=r) E u i := by
  rw [w3Z, List.getElem?_map, List.getElem?_range hi]; rfl

open scoped Classical
private theorem w3Dle (E : w3Edges d r) (u i : ℕ) : w3Deg (d:=d) (r:=r) E u i ≤ 2 := by
  unfold w3Deg
  exact (card_filter_le _ _).trans (by simp)

private theorem w3Dout {u m : ℕ}
    (h : ∀ i s, w3Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (i : ℕ) :
    w3Deg (d:=d) (r:=r) E u i = w3Out m i := by
  classical
  have e : range 2 = {0,1} := by decide
  unfold w3Deg w3Out
  rw [e]
  cases h0 : m.testBit (2*i) <;> cases h1 : m.testBit (2*i+1) <;>
    simp [filter_insert, filter_singleton, h, h0, h1]

private theorem w3Din {u m : ℕ}
    (h : ∀ i s, w3Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (j : ℕ) :
    w3Incoming (d:=d) (r:=r) E u j = w3In (w3SpecAt d r u) m j := by
  unfold w3Incoming w3In w3Pairs
  apply congrArg Finset.card
  apply filter_congr
  intro e he
  simp only [h, mem_range.mp (mem_product.mp he).2, true_and]

private theorem w3RunMake (ps : List w3Spec) (ms : List ℕ) (Z : ℕ → List ℕ)
    (hl : ms.length = ps.length)
    (h : ∀ k < ps.length, ∃ p m, ps[k]? = some p ∧ ms[k]? = some m ∧
      w3Row p (Z k) m ∧ w3Next p m = Z (k+1)) : w3Run ps (Z 0) ms (Z ps.length) := by
  induction ps generalizing ms Z with
  | nil => simp at hl; subst ms; rfl
  | cons p ps ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      obtain ⟨q,n,a,b,c,e⟩ := h 0 (by simp)
      simp at a b; subst q n
      rw [w3Run, e]
      exact ⟨c, ih ms (fun k => Z (k+1)) (by simpa using hl) (fun k hk => h (k+1) (by simpa))⟩

private theorem w3RunEnd {ps : List w3Spec} {z ms y y' : List ℕ}
    (h : w3Run ps z ms y) (g : w3Run ps z ms y') : y = y' := by
  induction ps generalizing z ms with
  | nil => cases ms <;> simp [w3Run] at *; exact h.symm.trans g
  | cons p ps ih => cases ms <;> simp only [w3Run] at h g; exact ih h.2 g.2

private theorem w3Zrow {u m : ℕ} (ok : w3OK (w3SpecAt d r u) m)
    (h : ∀ i s, w3Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    w3Row (w3SpecAt d r u) (w3Z d r E u) m := by
  refine ⟨ok, by simp [w3Z], ?_⟩
  intro i hi
  rw [w3Zget hi, ← w3Dout h]
  exact Nat.sub_add_cancel (w3Dle E u i)

private theorem w3Zuniq {u m : ℕ} {z : List ℕ}
    (h : w3Row (w3SpecAt d r u) z m) (g : w3Row (w3SpecAt d r u) (w3Z d r E u) m) :
    z = w3Z d r E u := by
  apply List.ext_getElem (h.2.1.trans g.2.1.symm)
  intro i hi hj
  have hi' := hi.trans_eq h.2.1
  have eq := Nat.add_right_cancel ((h.2.2 i hi').trans (g.2.2 i hi').symm)
  simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using eq

private theorem w3NextZ (hp : 0 < r) (hr : r < d) (h : w3Two d r E)
    {u m : ℕ} (hu : u < 5*d+2*r)
    (g : ∀ i s, w3Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    w3Next (w3SpecAt d r u) m = w3Z d r E ((u+(2*d+r))%(5*d+2*r)) := by
  let U := (u+(2*d+r))%(5*d+2*r)
  have hU : U < 5*d+2*r := Nat.mod_lt _ (by omega)
  unfold w3Next w3Z
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  let v : Fin (w3N d r) := ⟨U+(5*d+2*r)*j,(w3_height hU).mpr hj'⟩
  have eq := w3_degree hp hr E h.1 hu hj' v rfl
  rw [h.2, w3Din g] at eq
  exact Nat.eq_sub_of_add_eq eq.symm

private theorem w3Path (hp : 0 < r) (hr : r < d) (h : w3Two d r E)
    (hm : w3Reads d r E t M) {x} (hx : x < d) (ps : List w3Spec) (ms : List ℕ)
    (hl : ms.length = ps.length) (le : ps.length ≤ (w3Specs t d r x).length)
    (a : ∀ k < ps.length, ps[k]? = (w3Specs t d r x)[k]?)
    (b : ∀ k < ps.length, ms[k]? = (M x)[k]?) :
    w3Run ps (w3Z d r E (w3Cols t d r x 0)) ms (w3Z d r E (w3Cols t d r x ps.length)) := by
  apply w3RunMake ps ms (fun k => w3Z d r E (w3Cols t d r x k)) hl
  intro k hk
  obtain ⟨hu,hs,step⟩ := (w3_template hp hr t hx).2 k (hk.trans_le le)
  have em := List.getElem?_eq_getElem (show k < ms.length by omega)
  obtain ⟨ok,g⟩ := (hm x hx).2 k _ ((b k hk).symm.trans em)
  exact ⟨_,_,(a k hk).trans hs,em,w3Zrow ok g,by rw [step]; exact w3NextZ hp hr h hu g⟩

private theorem w3Full (hp : 0 < r) (hr : r < d) (h : w3Two d r E)
    (hm : w3Reads d r E t M) {x} (hx : x < d) :
    w3Run (w3Specs t d r x) (w3Z d r E (w3Cols t d r x 0)) (M x)
      (w3Z d r E (w3Cols t d r ((x+r)%d) 0)) := by
  have a := w3Path hp hr h hm hx _ _ (hm x hx).1 le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rw [(w3_template hp hr t hx).1] at a
  exact a

private theorem w3Zcut {x} (hx : x < d) : w3Z d r E (x+(3*d+r)) = [1,1,1] ↔
    ∀ i < 3, w3Deg (d:=d) (r:=r) E (x+(3*d+r)) i = 1 := by
  unfold w3Z
  rw [w3SpecAt_cut0 hx]
  change [2-w3Deg E (x+(3*d+r)) 0,2-w3Deg E (x+(3*d+r)) 1,2-w3Deg E (x+(3*d+r)) 2] = _ ↔ _
  simp only [List.cons.injEq, and_true]
  constructor
  · intro h i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  · intro h
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
    decide

private theorem w3Zends (hp : 0 < r) (hr : r < d) (h : w3Two d r E) {x} (hx : x < d) :
    w3Ends (w3Z d r E x) := by
  let u := x+(3*d+r)
  have hu : u < 5*d+2*r := by unfold u; omega
  have ex : (u+(2*d+r))%(5*d+2*r) = x := w3Cut0_step (by omega : x < 5*d+2*r)
  have outer (i : ℕ) (hi : i = 0 ∨ i = 3) : 2-w3Deg (d:=d) (r:=r) E x i = 1 := by
    have out : w3Deg (d:=d) (r:=r) E x i ≤ 1 := by
      unfold w3Deg
      apply card_le_one.mpr
      intro a ha b hb
      have A := w3UseBounds hp hr (show x < 5*d+2*r by omega) (mem_filter.mp ha).2
      have B := w3UseBounds hp hr (show x < 5*d+2*r by omega) (mem_filter.mp hb).2
      simp only [w3SpecAt_lt hx] at A B
      omega
    have inc : w3Incoming (d:=d) (r:=r) E u i ≤ 1 := by
      unfold w3Incoming
      apply card_le_one.mpr
      rintro ⟨a,b⟩ ha ⟨c,e⟩ hb
      obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,_,eb⟩ := mem_filter.mp hb
      have A := mem_product.mp ha
      have B := mem_product.mp hb
      simp only [mem_range,u,w3SpecAt_cut0 hx] at A B ea eb
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hj : i < (w3SpecAt d r u).2.1 := by unfold u; rw [w3SpecAt_cut0 hx]; dsimp; omega
    let v : Fin (w3N d r) := ⟨x+(5*d+2*r)*i, (w3_height (by omega : x < 5*d+2*r)).mpr
      (by change i < (w3SpecAt d r x).1; rw [w3SpecAt_lt hx]; dsimp; omega)⟩
    have eq := w3_degree hp hr E h.1 hu hj v (by rw [ex])
    rw [h.2, ex] at eq
    omega
  unfold w3Z
  rw [w3SpecAt_lt hx]
  let f := fun i => 2-w3Deg (d:=d) (r:=r) E x i
  change w3Ends [f 0,f 1,f 2,f 3]
  exact ⟨f 1,Nat.sub_le _ _,f 2,Nat.sub_le _ _,by unfold f; rw [outer 0 (.inl rfl),outer 3 (.inr rfl)]⟩

theorem w3_runs (hp : 0 < r) (hr : r < d) {E : w3Edges d r} (h : w3Two d r E)
    {M : ℕ → List ℕ} (hm : w3Reads d r E false M) :
    ∃ Z : ℕ → List ℕ, ∀ x < d, w3Ends (Z x) ∧
      w3Run (w3Steps (decide (d ≤ x+r))) (Z x) (M x) (Z ((x+r)%d)) ∧
      (w3Run (w3Steps (decide (d ≤ x+r))).dropLast (Z x) (M x).dropLast [1,1,1] →
        ∀ i < 3, w3Deg (d:=d) (r:=r) E (((x+r)%d)+(3*d+r)) i = 1) := by
  refine ⟨w3Z d r E, ?_⟩
  intro x hx
  refine ⟨w3Zends hp hr h hx,w3Full hp hr h hm hx,?_⟩
  intro g
  have hl := (hm x hx).1
  have a := w3Path hp hr h hm hx (w3Specs false d r x).dropLast (M x).dropLast
    (by simp [hl]) (by simp) (fun k hk => by rw [List.getElem?_dropLast, if_pos (by simpa using hk)])
    (fun k hk => by rw [List.getElem?_dropLast, if_pos (by simpa [hl] using hk)])
  apply (w3Zcut (E:=E) (Nat.mod_lt (x+r) (by omega : 0 < d))).mp
  have eq := w3RunEnd a g
  have wrap := w3_cols_wrap hr hx true
  rw [List.length_dropLast,w3_specs_len false hx]
    at eq
  obtain ⟨_,_,_,_,e5,_,e7⟩ := w3Cut_col hr hx
  change w3Cut d r x _ = (x+r)%d+(3*d+r) at wrap
  rw [← wrap]
  change w3Z d r E (w3Col d r x _) = _ at eq
  by_cases big : d ≤ x+r
  · rw [if_pos big] at eq ⊢
    exact (congrArg (w3Z d r E) e7).trans eq
  · rw [if_neg big] at eq ⊢
    exact (congrArg (w3Z d r E) e5).trans eq

private theorem w3Head {ps : List w3Spec} {z ms y : List ℕ} {p : w3Spec} {m : ℕ}
    (h : w3Run ps z ms y) (a : ps[0]? = some p) (b : ms[0]? = some m) : w3Row p z m := by
  cases ps <;> cases ms <;> simp [w3Run] at a b h
  subst_vars; exact h.1

private theorem w3After {ps : List w3Spec} {z ms y : List ℕ} {p : w3Spec} {m k : ℕ}
    (h : w3Run ps z ms y) (a : ps[k]? = some p) (b : ms[k]? = some m) :
    w3Run (ps.drop (k+1)) (w3Next p m) (ms.drop (k+1)) y := by
  induction ps generalizing ms z k with
  | nil => simp at a
  | cons q ps ih =>
    cases ms with
    | nil => simp at b
    | cons n ms =>
      rw [w3Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.2
      | succ k => exact ih h.2 a b

theorem w3_shift_runs (hp : 0 < r) (hr : r < d) {E : w3Edges d r}
    (he : E ⊆ (w3Graph d r).edgeFinset) {M : ℕ → List ℕ} (hm : w3Reads d r E true M) :
    w3Two d r E ∧ w3I d r E ↔ ∀ x < d,
      w3Run (w3Shift (decide (d ≤ x+r))) [1,1,1] (M x) [1,1,1] := by
  constructor
  · rintro ⟨h,g⟩ x hx
    have a := w3Full hp hr h hm hx
    change w3Run _ (w3Z d r E (x+(3*d+r))) _ (w3Z d r E ((x+r)%d+(3*d+r))) at a
    have hy := Nat.mod_lt (x+r) (by omega : 0 < d)
    rw [(w3Zcut hx).mpr (g x hx),(w3Zcut hy).mpr (g _ hy)] at a
    exact a
  intro run
  have start (x) (hx : x < d) : [1,1,1] = w3Z d r E (w3Cols true d r x 0) := by
    have hk : 0 < (w3Specs true d r x).length := by rw [w3_specs_len true hx]; split <;> decide
    have b := List.getElem?_eq_getElem (hk.trans_eq (hm x hx).1.symm)
    obtain ⟨ok,g⟩ := (hm x hx).2 0 _ b
    exact w3Zuniq (w3Head (run x hx) (w3_spec_lookup hr hx true hk) b) (w3Zrow ok g)
  refine ⟨⟨he,?_⟩,fun x hx => (w3Zcut hx).mp (start x hx).symm⟩
  intro v
  let H := 5*d+2*r
  have pos : 0 < H := by unfold H; omega
  let u := (v.val+(3*d+r))%H
  have hu : u < 5*d+2*r := Nat.mod_lt _ pos
  have em : (u+(2*d+r))%H = v.val%H := by
    unfold u
    rw [Nat.mod_add_mod,show v.val+(3*d+r)+(2*d+r) = v.val+H by unfold H; omega,Nat.add_mod_right]
  let j := v.val/H
  have hv : v.val = (u+(2*d+r))%H+H*j := by rw [em]; exact (Nat.mod_add_div _ _).symm
  have hj : j < (w3SpecAt d r u).2.1 := (w3_height (d:=d) (r:=r) (u:=(u+(2*d+r))%H)
    (Nat.mod_lt _ pos)).mp (by rw [← hv]; exact v.isLt)
  rw [w3_degree hp hr E he hu hj v hv]
  obtain ⟨⟨x,k⟩,⟨hx,hk,eu⟩,_⟩ := w3_sources hp hr true hu
  dsimp only at hx hk eu
  have hl := (hm x hx).1
  have b := List.getElem?_eq_getElem (hk.trans_eq hl.symm)
  obtain ⟨ok,g⟩ := (hm x hx).2 k _ b
  have a := w3After (run x hx) (w3_spec_lookup hr hx true hk) b
  have next : w3Next (w3SpecAt d r (w3Cols true d r x k)) (M x)[k] = w3Z d r E (w3Cols true d r x (k+1)) := by
    by_cases hs : k+1 < (w3Specs true d r x).length
    · have b' := List.getElem?_eq_getElem (hs.trans_eq hl.symm)
      obtain ⟨ok',g'⟩ := (hm x hx).2 _ _ b'
      apply w3Zuniq _ (w3Zrow ok' g')
      apply w3Head a
      · rw [List.getElem?_drop, Nat.add_zero]; exact w3_spec_lookup hr hx true hs
      · rw [List.getElem?_drop]; exact b'
    · have e : k+1 = (w3Specs true d r x).length := by omega
      rw [e,(w3_template hp hr true hx).1]
      rw [List.drop_eq_nil_of_le (by exact e.ge),List.drop_eq_nil_of_le (by omega),w3Run] at a
      exact a.trans (start _ (Nat.mod_lt _ (by omega)))
  rw [((w3_template hp hr true hx).2 k hk).2.2,eu] at next
  rw [eu] at g
  rw [w3Din g]
  have eq := congrArg (fun l : List ℕ => l[j]?.getD 0) next
  rw [w3Next,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,
    w3Zget (show j < (w3SpecAt d r ((u+(2*d+r))%H)).1 from hj)] at eq
  rw [eq,Nat.sub_add_cancel (w3Dle E _ _)]

#print axioms w3_read_exists
#print axioms w3_read_unique
#print axioms w3_runs
#print axioms w3_shift_runs
#print axioms w3_rep_reads
end Leaper
