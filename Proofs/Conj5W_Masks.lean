import Proofs.Conj5W_Graph
import Proofs.Conj5W_Local
import Proofs.Conj5W_Extend
import Proofs.Conj5W_Return

namespace Leaper
open Finset

variable {d r : ℕ}

theorem w5InF_eq (p : w5Spec) (m j : ℕ) : w5InF p m j = w5In p m j := by
  rcases p with ⟨n,b,c⟩
  unfold w5InF w5In w5Pairs
  simp only [Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    simp [Finset.sum_range_succ, Nat.add_assoc]

#print axioms w5InF_eq
abbrev w5One : List ℕ := [1, 1, 1, 1, 1]

/-- 从边集 `E` 按模板 `t` 读出每列掩码表 `M`。 -/
def w5Reads (d r : ℕ) (E : w5Edges d r) (t : Bool) (M : ℕ → List ℕ) : Prop :=
  ∀ x < d, (M x).length = (w5Specs t d r x).length ∧
    ∀ k m, (M x)[k]? = some m →
      w5OK (w5SpecAt d r (w5Cols t d r x k)) m ∧
      ∀ i s, w5Use (d:=d) (r:=r) E (w5Cols t d r x k) i s ↔
        s < 2 ∧ m.testBit (2*i+s) = true

private theorem w5Pack (n : ℕ) (P : ℕ → Prop) :
    ∃ m < 2^n, ∀ k, Nat.testBit m k = true ↔ k < n ∧ P k := by
  classical
  induction n generalizing P with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih (fun k => P (k+1))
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

private theorem w5UseBounds (hp : 0 < r) (hr : r < d) {E : w5Edges d r} {u i s : ℕ}
    (hu : u < 9*d+2*r) (h : w5Use (d:=d) (r:=r) E u i s) :
    let p := w5SpecAt d r u
    i < p.1 ∧ s < 2 ∧ s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s := by
  intro p
  let H := 9*d+2*r
  let U := (u+(4*d+r))%H
  obtain ⟨w, ha, v, z, hv, hz, _⟩ := h
  have hw : w%H = U := by
    unfold U
    rcases ha with ⟨_, a⟩ | ⟨_, a⟩
    · rw [← a, Nat.add_right_comm, Nat.add_mul_mod_self_left]
    · calc w%H = (w+H)%H := (Nat.add_mod_right _ _).symm
        _ = (u+(4*d+r)+H*i)%H := by congr 1; unfold H; omega
        _ = _ := Nat.add_mul_mod_self_left _ _ _
  have ew : w = U + H*(w/H) := by rw [← hw]; exact (Nat.mod_add_div _ _).symm
  have hj : w/H < p.2.1 := (w5_height (u:=U) (d:=d) (r:=r) (Nat.mod_lt _ (by omega))).mp
    (by rw [← ew, ← hz]; exact z.isLt)
  have hl := (w5_layer hp hr (i:=i) (j:=w/H) (s:=s) hu).mp (by rw [← ew]; exact ha)
  refine ⟨(w5_height hu).mp (by rw [← hv]; exact v.isLt), hl.1, ?_⟩
  have eq : i+p.2.2 = w/H+s := hl.2
  rw [eq]
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right hj _⟩

theorem w5_read_exists (hp : 0 < r) (hr : r < d) (E : w5Edges d r) (t : Bool) :
    ∃ M, w5Reads d r E t M := by
  choose f hf hb using fun u => w5Pack (2*(w5SpecAt d r u).1)
    (fun k => w5Use (d:=d) (r:=r) E u (k/2) (k%2))
  refine ⟨fun x => (List.range (w5Specs t d r x).length).map (fun k => f (w5Cols t d r x k)), ?_⟩
  intro x hx
  refine ⟨by simp, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  simp only [List.length_map, List.length_range] at hk
  rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hm
  subst m
  let u := w5Cols t d r x k
  have hu := ((w5_template hp hr t hx).2 k hk).1
  have bit (i s : ℕ) (hs : s < 2) : (f u).testBit (2*i+s) = true ↔
      2*i+s < 2*(w5SpecAt d r u).1 ∧ w5Use (d:=d) (r:=r) E u i s := by
    rw [hb, show (2*i+s)/2=i by omega, show (2*i+s)%2=s by omega]
  refine ⟨⟨hf u, fun i _ s hs h => (w5UseBounds hp hr hu ((bit i s hs).mp h).2).2.2⟩, ?_⟩
  intro i s
  constructor
  · intro h
    obtain ⟨hi, hs, _⟩ := w5UseBounds hp hr hu h
    exact ⟨hs, (bit i s hs).mpr ⟨by change i < (w5SpecAt d r u).1 at hi; omega, h⟩⟩
  · exact fun ⟨hs, h⟩ => ((bit i s hs).mp h).2

theorem w5_read_unique {E : w5Edges d r} {t : Bool} {M N : ℕ → List ℕ}
    (h : w5Reads d r E t M) (g : w5Reads d r E t N) : ∀ x < d, M x = N x := by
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

private theorem w5RunOK {ps : List w5Spec} {z ms y : List ℕ} (h : w5Run ps z ms y)
    {k m : ℕ} {p : w5Spec} (a : ps[k]? = some p) (b : ms[k]? = some m) : w5OK p m := by
  induction ps generalizing z ms k with
  | nil => simp at a
  | cons p ps ih =>
    cases ms with
    | nil => simp at b
    | cons m ms =>
      rw [w5Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.1.1
      | succ k => exact ih h.2 a b

theorem w5_rep_reads {W : w5Word d} (hp : 0 < r) (hr : r < d) (h : w5Shape r W)
    {E : w5Edges d r} (he : w5RepE r W E) :
    w5Reads d r E true (fun x => w5Masks (w5At W x)) := by
  have shape (x) (hx : x < d) : decide (w5At W x = 126) = decide (d ≤ x+r) := by
    apply Bool.eq_iff_iff.mpr; simpa using h x hx
  have len (x) (hx : x < d) : (w5Masks (w5At W x)).length = (w5Specs true d r x).length := by
    rw [w5_size, shape x hx]; rfl
  intro x hx
  refine ⟨len x hx, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  rw [len x hx] at hk
  obtain ⟨hu, hs, _⟩ := (w5_template hp hr true hx).2 k hk
  have run := (w5_letters (decide (d ≤ x+r)) (w5Masks (w5At W x))).mpr
    ⟨w5At W x, ⟨shape x hx, rfl⟩, fun _ hl => w5_masks_inj hl.2⟩
  have ok := w5RunOK run hs hm
  refine ⟨ok, ?_⟩
  intro i s
  rw [he.2 _ hu]
  constructor
  · rintro ⟨y, hy, l, n, hn, eq, _, hs', hb⟩
    have hl := (List.getElem?_eq_some_iff.mp hn).choose
    rw [len y hy] at hl
    have e := (w5_sources hp hr true hu).unique (y₁:=(y,l)) (y₂:=(x,k))
      ⟨hy, hl, eq⟩ ⟨hx, hk, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have := Option.some.inj (hn.symm.trans hm)
    subst n; exact ⟨hs', hb⟩
  · rintro ⟨hs', hb⟩
    have e := Nat.testBit_mod_two_pow m (2*(w5SpecAt d r (w5Cols true d r x k)).1) (2*i+s)
    rw [Nat.mod_eq_of_lt ok.1, hb] at e
    have ht := of_decide_eq_true (Bool.and_eq_true_iff.mp e.symm).1
    have hi : i < (w5SpecAt d r (w5Cols true d r x k)).1 := by omega
    simp only [w5SpecAt] at hi
    exact ⟨x, hx, k, m, hm, rfl, by split at hi <;> omega, hs', hb⟩

/-! ### Incoming states `w5Z` of a 2-factor -/

private noncomputable def w5Z (d r : ℕ) (E : w5Edges d r) (u : ℕ) :=
  (List.range (w5SpecAt d r u).1).map (fun i => 2-w5Deg (d:=d) (r:=r) E u i)

private theorem w5Zget {E : w5Edges d r} {u i : ℕ} (hi : i < (w5SpecAt d r u).1) :
    (w5Z d r E u)[i]?.getD 0 = 2-w5Deg (d:=d) (r:=r) E u i := by
  rw [w5Z, List.getElem?_map, List.getElem?_range hi]; rfl

open scoped Classical
private theorem w5Dle {E : w5Edges d r} (u i : ℕ) : w5Deg (d:=d) (r:=r) E u i ≤ 2 := by
  unfold w5Deg
  exact (card_filter_le _ _).trans (by simp)

private theorem w5Dout {E : w5Edges d r} {u m : ℕ}
    (h : ∀ i s, w5Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (i : ℕ) :
    w5Deg (d:=d) (r:=r) E u i = w5Out m i := by
  classical
  have e : range 2 = {0,1} := by decide
  unfold w5Deg w5Out
  rw [e]
  cases h0 : m.testBit (2*i) <;> cases h1 : m.testBit (2*i+1) <;>
    simp [filter_insert, filter_singleton, h, h0, h1]

private theorem w5Din {E : w5Edges d r} {u m : ℕ}
    (h : ∀ i s, w5Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (j : ℕ) :
    w5Incoming (d:=d) (r:=r) E u j = w5In (w5SpecAt d r u) m j := by
  unfold w5Incoming w5In w5Pairs
  apply congrArg Finset.card
  apply filter_congr
  intro e he
  simp only [h, mem_range.mp (mem_product.mp he).2, true_and]

private theorem w5Zrow {E : w5Edges d r} {u m : ℕ} (ok : w5OK (w5SpecAt d r u) m)
    (h : ∀ i s, w5Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    w5Row (w5SpecAt d r u) (w5Z d r E u) m := by
  refine ⟨ok, by simp [w5Z], ?_⟩
  intro i hi
  rw [w5Zget hi, ← w5Dout h]
  exact Nat.sub_add_cancel (w5Dle (E:=E) u i)

private theorem w5NextZ (hp : 0 < r) (hr : r < d) {E : w5Edges d r} (h : w5Two d r E)
    {u m : ℕ} (hu : u < 9*d+2*r)
    (g : ∀ i s, w5Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    w5Next (w5SpecAt d r u) m = w5Z d r E ((u+(4*d+r))%(9*d+2*r)) := by
  let U := (u+(4*d+r))%(9*d+2*r)
  have hU : U < 9*d+2*r := Nat.mod_lt _ (by omega)
  unfold w5Next w5Z
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  let v : Fin (w5N d r) := ⟨U+(9*d+2*r)*j, (w5_height hU).mpr (by
    change j < (w5SpecAt d r u).2.1 at hj'; exact hj')⟩
  have eq := w5_degree hp hr E h.1 hu hj' v rfl
  rw [h.2, w5Din g] at eq
  rw [w5InF_eq]
  exact Nat.eq_sub_of_add_eq eq.symm

private theorem w5RunMake (ps : List w5Spec) (ms : List ℕ) (Z : ℕ → List ℕ)
    (hl : ms.length = ps.length)
    (h : ∀ k < ps.length, ∃ p m, ps[k]? = some p ∧ ms[k]? = some m ∧
      w5Row p (Z k) m ∧ w5Next p m = Z (k+1)) : w5Run ps (Z 0) ms (Z ps.length) := by
  induction ps generalizing ms Z with
  | nil => simp at hl; subst ms; rfl
  | cons p ps ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      obtain ⟨q, n, a, b, c, e⟩ := h 0 (by simp)
      simp at a b; subst q n
      rw [w5Run, e]
      exact ⟨c, ih ms (fun k => Z (k+1)) (by simpa using hl) (fun k hk => h (k+1) (by simpa))⟩

private theorem w5RunEnd {ps : List w5Spec} {z ms y y' : List ℕ}
    (h : w5Run ps z ms y) (g : w5Run ps z ms y') : y = y' := by
  induction ps generalizing z ms with
  | nil => cases ms <;> simp [w5Run] at *; exact h.symm.trans g
  | cons p ps ih => cases ms <;> simp only [w5Run] at h g; exact ih h.2 g.2

private theorem w5Zuniq {E : w5Edges d r} {u m : ℕ} {z : List ℕ}
    (h : w5Row (w5SpecAt d r u) z m) (g : w5Row (w5SpecAt d r u) (w5Z d r E u) m) :
    z = w5Z d r E u := by
  apply List.ext_getElem (h.2.1.trans g.2.1.symm)
  intro i hi hj
  have hi' := hi.trans_eq h.2.1
  have eq := Nat.add_right_cancel ((h.2.2 i hi').trans (g.2.2 i hi').symm)
  simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using eq

private theorem w5Path (hp : 0 < r) (hr : r < d) {E : w5Edges d r} (h : w5Two d r E)
    {t : Bool} {M : ℕ → List ℕ} (hm : w5Reads d r E t M) {x} (hx : x < d)
    (ps : List w5Spec) (ms : List ℕ)
    (hl : ms.length = ps.length) (le : ps.length ≤ (w5Specs t d r x).length)
    (a : ∀ k < ps.length, ps[k]? = (w5Specs t d r x)[k]?)
    (b : ∀ k < ps.length, ms[k]? = (M x)[k]?) :
    w5Run ps (w5Z d r E (w5Cols t d r x 0)) ms (w5Z d r E (w5Cols t d r x ps.length)) := by
  apply w5RunMake ps ms (fun k => w5Z d r E (w5Cols t d r x k)) hl
  intro k hk
  obtain ⟨hu, hs, step⟩ := (w5_template hp hr t hx).2 k (hk.trans_le le)
  have em := List.getElem?_eq_getElem (show k < ms.length by omega)
  obtain ⟨ok, g⟩ := (hm x hx).2 k _ ((b k hk).symm.trans em)
  exact ⟨_, _, (a k hk).trans hs, em, w5Zrow ok g, by rw [step]; exact w5NextZ hp hr h hu g⟩

private theorem w5Full (hp : 0 < r) (hr : r < d) {E : w5Edges d r} (h : w5Two d r E)
    {t : Bool} {M : ℕ → List ℕ} (hm : w5Reads d r E t M) {x} (hx : x < d) :
    w5Run (w5Specs t d r x) (w5Z d r E (w5Cols t d r x 0)) (M x)
      (w5Z d r E (w5Cols t d r ((x+r)%d) 0)) := by
  have a := w5Path hp hr h hm hx _ _ (hm x hx).1 le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rw [(w5_template hp hr t hx).1] at a
  exact a

private theorem w5Zcut (hr : r < d) {E : w5Edges d r} {x} (hx : x < d) :
    w5Z d r E (x+(6*d+r)) = w5One ↔ ∀ i < 5, w5Deg (d:=d) (r:=r) E (x+(6*d+r)) i = 1 := by
  have hs : (w5SpecAt d r (x+(6*d+r))).1 = 5 := if_neg (by omega)
  unfold w5Z
  rw [hs]
  have r5 : List.range 5 = [0,1,2,3,4] := by decide
  rw [r5]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, List.nil_eq, and_true, w5One]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · intro h
    exact ⟨by have := h 0 (by decide); omega, by have := h 1 (by decide); omega,
      by have := h 2 (by decide); omega, by have := h 3 (by decide); omega,
      by have := h 4 (by decide); omega⟩

private theorem w5Zends (hp : 0 < r) (hr : r < d) {E : w5Edges d r} (h : w5Two d r E) {x}
    (hx : x < d) : w5Ends (w5Z d r E x) := by
  let u := x+(5*d+r)
  have hu : u < 9*d+2*r := by unfold u; omega
  have ex : (u+(4*d+r))%(9*d+2*r) = x := by
    unfold u; rw [show x + (5*d+r) + (4*d+r) = x + (9*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hspec : w5SpecAt d r x = (6,5,0) := by
    unfold w5SpecAt; rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> first | rfl | omega
  have huspec : w5SpecAt d r u = (5,6,1) := by
    unfold w5SpecAt; rw [ex]; unfold u; split_ifs <;> first | rfl | omega

  have outer (i : ℕ) (hi : i = 0 ∨ i = 5) : 2-w5Deg (d:=d) (r:=r) E x i = 1 := by
    have out : w5Deg (d:=d) (r:=r) E x i ≤ 1 := by
      unfold w5Deg
      apply card_le_one.mpr
      intro a ha b hb
      have A := w5UseBounds hp hr (show x < 9*d+2*r by omega) (mem_filter.mp ha).2
      have B := w5UseBounds hp hr (show x < 9*d+2*r by omega) (mem_filter.mp hb).2
      simp only [hspec] at A B
      rcases hi with rfl | rfl <;> omega
    have inc : w5Incoming (d:=d) (r:=r) E u i ≤ 1 := by
      unfold w5Incoming
      apply card_le_one.mpr
      rintro ⟨a,b⟩ ha ⟨c,e⟩ hb
      obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,_,eb⟩ := mem_filter.mp hb
      have A := mem_product.mp ha
      have B := mem_product.mp hb
      simp only [mem_range, u, huspec] at A B ea eb
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hj : i < (w5SpecAt d r u).2.1 := by rw [huspec]; dsimp; omega
    let v : Fin (w5N d r) := ⟨x+(9*d+2*r)*i, (w5_height (by omega : x < 9*d+2*r)).mpr
      (by change i < (w5SpecAt d r x).1; rw [hspec]; dsimp; omega)⟩
    have eq := w5_degree hp hr E h.1 hu hj v (by rw [ex])
    rw [h.2, ex] at eq
    omega
  unfold w5Z
  rw [hspec]
  let f := fun i => 2-w5Deg (d:=d) (r:=r) E x i
  change w5Ends [f 0,f 1,f 2,f 3,f 4,f 5]
  exact ⟨f 1, Nat.sub_le _ _, f 2, Nat.sub_le _ _, f 3, Nat.sub_le _ _, f 4, Nat.sub_le _ _,
    by unfold f; rw [outer 0 (.inl rfl), outer 5 (.inr rfl)]⟩

private theorem w5Cols_drop3 (hr : r < d) {x} (hx : x < d) :
    w5Cols false d r x (w5Specs false d r x).dropLast.dropLast.dropLast.length =
      w5Cut d r x (if d ≤ x+r then 11 else 9) := by
  rw [List.length_dropLast, List.length_dropLast, List.length_dropLast, w5_specs_len false hx]
  show w5Col d r x _ = w5Cut d r x _
  by_cases h : d ≤ x+r
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
    rfl

theorem w5_runs (hp : 0 < r) (hr : r < d) {E : w5Edges d r} (h : w5Two d r E)
    {M : ℕ → List ℕ} (hm : w5Reads d r E false M) :
    ∃ Z : ℕ → List ℕ, ∀ x < d, w5Ends (Z x) ∧
      w5Run (w5Steps (decide (d ≤ x+r))) (Z x) (M x) (Z ((x+r)%d)) ∧
      (w5Run (w5Steps (decide (d ≤ x+r))).dropLast.dropLast.dropLast (Z x) (M x).dropLast.dropLast.dropLast w5One →
        ∀ i < 5, w5Deg (d:=d) (r:=r) E (((x+r)%d)+(6*d+r)) i = 1) := by
  refine ⟨w5Z d r E, ?_⟩
  intro x hx
  refine ⟨w5Zends hp hr h hx, ?_, ?_⟩
  · have a := w5Full hp hr h hm hx
    have e0 : w5Cols false d r x 0 = x := rfl
    have e1 : w5Cols false d r ((x+r)%d) 0 = (x+r)%d := rfl
    rw [e0, e1] at a
    exact a
  · intro g
    have hl := (hm x hx).1
    have a := w5Path hp hr h hm hx (w5Specs false d r x).dropLast.dropLast.dropLast (M x).dropLast.dropLast.dropLast
      (by simp [List.length_dropLast, hl])
      (by simp only [List.length_dropLast]; omega)
      (fun k hk => by
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)]
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)]
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)])
      (fun k hk => by
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)]
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)]
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast, hl] at hk ⊢; omega)])
    apply (w5Zcut hr (Nat.mod_lt (x+r) (by omega : 0 < d))).mp
    have eq := w5RunEnd a g
    have wrap := w5_cols_wrap hr hx true
    rw [w5Cols_drop3 hr hx] at eq
    rw [show w5Cut d r x (if d ≤ x+r then 11 else 9) = ((x+r)%d)+(6*d+r) from wrap] at eq
    exact eq

private theorem w5Head {ps : List w5Spec} {z ms y : List ℕ} {p : w5Spec} {m : ℕ}
    (h : w5Run ps z ms y) (a : ps[0]? = some p) (b : ms[0]? = some m) : w5Row p z m := by
  cases ps <;> cases ms <;> simp [w5Run] at a b h
  subst_vars; exact h.1

private theorem w5After {ps : List w5Spec} {z ms y : List ℕ} {p : w5Spec} {m k : ℕ}
    (h : w5Run ps z ms y) (a : ps[k]? = some p) (b : ms[k]? = some m) :
    w5Run (ps.drop (k+1)) (w5Next p m) (ms.drop (k+1)) y := by
  induction ps generalizing ms z k with
  | nil => simp at a
  | cons q ps ih =>
    cases ms with
    | nil => simp at b
    | cons n ms =>
      rw [w5Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.2
      | succ k => exact ih h.2 a b

theorem w5_shift_runs (hp : 0 < r) (hr : r < d) {E : w5Edges d r}
    (he : E ⊆ (w5Graph d r).edgeFinset) {M : ℕ → List ℕ} (hm : w5Reads d r E true M) :
    w5Two d r E ∧ w5I d r E ↔ ∀ x < d,
      w5Run (w5Shift (decide (d ≤ x+r))) w5One (M x) w5One := by
  constructor
  · rintro ⟨h, g⟩ x hx
    have a := w5Full hp hr h hm hx
    change w5Run _ (w5Z d r E (x+(6*d+r))) _ (w5Z d r E (((x+r)%d)+(6*d+r))) at a
    have hy := Nat.mod_lt (x+r) (by omega : 0 < d)
    rw [(w5Zcut hr hx).mpr (g x hx), (w5Zcut hr hy).mpr (g _ hy)] at a
    exact a
  intro run
  have start (x) (hx : x < d) : w5One = w5Z d r E (w5Cols true d r x 0) := by
    have hk : 0 < (w5Specs true d r x).length := by rw [w5_specs_len true hx]; split <;> decide
    have b := List.getElem?_eq_getElem (hk.trans_eq (hm x hx).1.symm)
    obtain ⟨ok, g⟩ := (hm x hx).2 0 _ b
    exact w5Zuniq (w5Head (run x hx) (w5_spec_lookup hr hx true hk) b) (w5Zrow ok g)
  refine ⟨⟨he, ?_⟩, fun x hx => (w5Zcut hr hx).mp (start x hx).symm⟩
  intro v
  let H := 9*d+2*r
  have pos : 0 < H := by unfold H; omega
  let u := (v.val+(5*d+r))%H
  have hu : u < 9*d+2*r := Nat.mod_lt _ pos
  have em : (u+(4*d+r))%H = v.val%H := by
    unfold u
    rw [Nat.mod_add_mod, show v.val+(5*d+r)+(4*d+r) = v.val+H by unfold H; omega, Nat.add_mod_right]
  let j := v.val/H
  have hv : v.val = (u+(4*d+r))%H+H*j := by rw [em]; exact (Nat.mod_add_div _ _).symm
  have hj : j < (w5SpecAt d r u).2.1 := (w5_height (d:=d) (r:=r) (u:=(u+(4*d+r))%H)
    (Nat.mod_lt _ pos)).mp (by rw [← hv]; exact v.isLt)
  rw [w5_degree hp hr E he hu hj v hv]
  obtain ⟨⟨x,k⟩, ⟨hx,hk,eu⟩, _⟩ := w5_sources hp hr true hu
  dsimp only at hx hk eu
  have hl := (hm x hx).1
  have b := List.getElem?_eq_getElem (hk.trans_eq hl.symm)
  obtain ⟨ok, g⟩ := (hm x hx).2 k _ b
  have a := w5After (run x hx) (w5_spec_lookup hr hx true hk) b
  have next : w5Next (w5SpecAt d r (w5Cols true d r x k)) (M x)[k] =
      w5Z d r E (w5Cols true d r x (k+1)) := by
    by_cases hs : k+1 < (w5Specs true d r x).length
    · have b' := List.getElem?_eq_getElem (hs.trans_eq hl.symm)
      obtain ⟨ok', g'⟩ := (hm x hx).2 _ _ b'
      apply w5Zuniq _ (w5Zrow ok' g')
      apply w5Head a
      · rw [List.getElem?_drop, Nat.add_zero]; exact w5_spec_lookup hr hx true hs
      · rw [List.getElem?_drop]; exact b'
    · have e : k+1 = (w5Specs true d r x).length := by omega
      rw [e, (w5_template hp hr true hx).1]
      rw [List.drop_eq_nil_of_le (by exact e.ge), List.drop_eq_nil_of_le (by omega), w5Run] at a
      exact a.trans (start _ (Nat.mod_lt _ (by omega)))
  rw [((w5_template hp hr true hx).2 k hk).2.2, eu] at next
  rw [eu] at g
  rw [w5Din g]
  have eq := congrArg (fun l : List ℕ => l[j]?.getD 0) next
  rw [w5Next, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, w5InF_eq,
    w5Zget (show j < (w5SpecAt d r ((u+(4*d+r))%H)).1 from hj)] at eq
  rw [eq, Nat.sub_add_cancel (w5Dle (E:=E) _ _)]

#print axioms w5_read_exists
#print axioms w5_read_unique
#print axioms w5_rep_reads
#print axioms w5_runs
#print axioms w5_shift_runs
end Leaper
