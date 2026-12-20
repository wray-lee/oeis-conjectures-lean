import Proofs.ConjAW_Return
import Proofs.ConjAW_Extend
import Proofs.ConjAW_Cycle

namespace ConjAW

open Finset

variable {A d r : ℕ}

/-- All-ones cut vector (corresponding to `w5One`). -/
abbrev oneW (A : ℕ) : List ℕ := onesW A

theorem inFW_eq (p : specAW) (m j : ℕ) : inFW p m j = inW p m j := by
  rcases p with ⟨n,b,c⟩
  unfold inFW inW pairsW
  simp only [Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero,
      Bool.and_eq_true, decide_eq_true_eq, Nat.add_assoc]
/-- Reading column masks from an edge set (corresponding to
    `w5Reads`). -/
def readsW (A d r : ℕ) (E : edgesW A d r) (t : Bool) (M : ℕ → List ℕ) : Prop :=
  ∀ x < d, (M x).length = (specsW A d r t x).length ∧
    ∀ k m, (M x)[k]? = some m →
      okW (specAt A d r (colsW A d r t x k)) m ∧
      ∀ i s, useW (A := A) (d := d) (r := r) E (colsW A d r t x k) i s ↔
        s < 2 ∧ m.testBit (2 * i + s) = true

private theorem maskPack (n : ℕ) (P : ℕ → Prop) :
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

private theorem maskBounds (hp : 0 < r) (hr : r < d) {E : edgesW A d r} {u i s : ℕ}
    (h : useW E u i s) :
    let p := specAt A d r u
    i < p.1 ∧ s < 2 ∧ s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s := by
  intro p
  by_cases h0 : A = 0
  · subst A; obtain ⟨_,_,v,_⟩ := h; simpa [nVert] using v.isLt
  have hH := hgtA_eq_add (A:=A) (by omega) d r
  have ht : (A-1)*d < hgtA A d r := by unfold aA at hH; omega
  have bound (x j : ℕ) (hj : x + hgtA A d r * j < nVert A d r) : j < heightW A d r x := by
    rw [nVert_eq (by omega : 1 ≤ A)] at hj
    unfold heightW; split <;> by_contra! hn <;> have hh := Nat.mul_le_mul_left (hgtA A d r) hn <;>
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm (hgtA A d r) A] at hh <;> omega
  obtain ⟨w, ha, v, z, hv, hz, _⟩ := h
  let H := hgtA A d r
  let U := (u+aA A d r)%H
  let c := p.2.2
  have hc : H*c ≤ u+aA A d r := by
    change H*(if bA A d r ≤ u then 1 else 0) ≤ _
    unfold H; split <;> omega
  have low : s ≤ i+c := by
    change s ≤ i+(if bA A d r ≤ u then 1 else 0)
    unfold edgeArcW at ha; split <;> by_contra! hn <;> have : i = 0 := by omega
    all_goals subst i; simp at ha; omega
  have hw : U + H*(i+c-s) ≤ w := by
    have hm : U + H*c ≤ u+aA A d r := by
      have := Nat.mod_add_div (u+aA A d r) H
      have hh := Nat.mul_le_mul_left H ((Nat.le_div_iff_mul_le (by unfold H; omega : 0 < H)).mpr
        (show c*H ≤ u+aA A d r by rw [Nat.mul_comm]; exact hc))
      unfold U; omega
    have hh := Nat.mul_le_mul_left H low
    rw [Nat.mul_add] at hh
    rw [Nat.mul_sub, Nat.mul_add]
    change H = _ at hH
    change edgeArcW _ _ (u+H*i) w s at ha
    rcases ha with ⟨rfl,e⟩|⟨rfl,e⟩ <;> simp <;> omega
  have hj : i+c-s < p.2.1 := bound U _ (hw.trans_lt (hz ▸ z.isLt))
  exact ⟨bound u i (hv ▸ v.isLt), by unfold edgeArcW at ha; omega, low, by unfold c at *; omega⟩

theorem useBoundsW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r} {u i s : ℕ}
    (hu : u < hgtA A d r) (h : useW (A := A) (d := d) (r := r) E u i s) :
    i < (specAt A d r u).1 ∧ s < 2 ∧ i + (specAt A d r u).2.2 < (specAt A d r u).2.1 + s := by
  obtain ⟨a,b,_,c⟩ := maskBounds hp hr h
  exact ⟨a,b,c⟩

theorem reads_exists (hp : 0 < r) (hr : r < d) (E : edgesW A d r) (t : Bool) :
    ∃ M, readsW A d r E t M := by
  choose f hf hb using fun u => maskPack (2*(specAt A d r u).1)
    (fun k => useW (A:=A) (d:=d) (r:=r) E u (k/2) (k%2))
  refine ⟨fun x => (List.range (specsW A d r t x).length).map (fun k => f (colsW A d r t x k)), ?_⟩
  intro x hx
  refine ⟨by simp, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  simp only [List.length_map, List.length_range] at hk
  rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hm
  subst m
  let u := colsW A d r t x k
  have bit (i s : ℕ) (hs : s < 2) : (f u).testBit (2*i+s) = true ↔
      2*i+s < 2*(specAt A d r u).1 ∧ useW (A:=A) (d:=d) (r:=r) E u i s := by
    rw [hb, show (2*i+s)/2=i by omega, show (2*i+s)%2=s by omega]
  refine ⟨⟨hf u, fun i _ s hs h => (maskBounds hp hr ((bit i s hs).mp h).2).2.2⟩, ?_⟩
  intro i s
  constructor
  · intro h
    obtain ⟨hi, hs, _⟩ := maskBounds hp hr h
    exact ⟨hs, (bit i s hs).mpr ⟨by change i < (specAt A d r u).1 at hi; omega, h⟩⟩
  · exact fun ⟨hs, h⟩ => ((bit i s hs).mp h).2

/-- Uniqueness of readings (corresponding to `w5_read_unique`):
    two readings agree bit by bit, since both are determined by
    `useW` (via `Nat.eq_of_testBit_eq`). -/
theorem reads_unique {E : edgesW A d r} {t : Bool} {M N : ℕ → List ℕ}
    (h : readsW A d r E t M) (g : readsW A d r E t N) : ∀ x < d, M x = N x := by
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

private theorem maskRunOK {ps : List specAW} {z ms y : List ℕ} (h : runW ps z ms y)
    {k m : ℕ} {p : specAW} (a : ps[k]? = some p) (b : ms[k]? = some m) : okW p m := by
  induction ps generalizing z ms k with
  | nil => simp at a
  | cons p ps ih =>
    cases ms with
    | nil => simp at b
    | cons m ms =>
      rw [runW] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.1.1
      | succ k => exact ih h.2 a b

theorem rep_reads {W : WordW A d} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (h : shapeW r W)
    {E : edgesW A d r} (he : repW W (masksW A) E) :
    readsW A d r E true (fun x => masksW A (atW2 W x)) := by
  have runs (x) (hx : x < d) : runW (specsW A d r true x) (onesW A) (masksW A (atW2 W x)) (onesW A) := by
    obtain ⟨a,b⟩ := h x hx
    by_cases e : x < d-r
    · have g := masksW_run hA _ (.inl (a e))
      rw [decide_eq_false (not_letterB_of_isS hA (a e))] at g
      change runW (shiftSpecsW A (decide (d ≤ x+r))) _ _ _
      rw [decide_eq_false (by omega : ¬d ≤ x+r)]; exact g
    · have g := masksW_run hA _ (.inr (b e))
      rw [decide_eq_true (b e)] at g
      change runW (shiftSpecsW A (decide (d ≤ x+r))) _ _ _
      rw [decide_eq_true (by omega : d ≤ x+r)]; exact g
  have len (x) (hx : x < d) := runW_lengthW _ _ _ _ (runs x hx)
  intro x hx
  refine ⟨len x hx, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  rw [len x hx] at hk
  obtain ⟨hu, hs, _⟩ := (templateW hA hp hr true hx).2 k hk
  have run := runs x hx
  have ok := maskRunOK run hs hm
  refine ⟨ok, ?_⟩
  intro i s
  rw [he.2 _ hu]
  constructor
  · rintro ⟨y, hy, l, n, hn, eq, _, hs', hb⟩
    have hl := (List.getElem?_eq_some_iff.mp hn).choose
    rw [len y hy] at hl
    have e := (sourcesW hA hp hr true hu).unique (y₁:=(y,l)) (y₂:=(x,k))
      ⟨hy, hl, eq⟩ ⟨hx, hk, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have := Option.some.inj (hn.symm.trans hm)
    subst n; exact ⟨hs', hb⟩
  · rintro ⟨hs', hb⟩
    have e := Nat.testBit_mod_two_pow m (2*(specAt A d r (colsW A d r true x k)).1) (2*i+s)
    rw [Nat.mod_eq_of_lt ok.1, hb] at e
    have ht := of_decide_eq_true (Bool.and_eq_true_iff.mp e.symm).1
    have hi : i < (specAt A d r (colsW A d r true x k)).1 := by omega
    change i < heightW A d r _ at hi
    unfold heightW at hi
    exact ⟨x, hx, k, m, hm, rfl, by split at hi <;> omega, hs', hb⟩
/-- Indegree vector (corresponding to `w5Z`): `z_u[i] = 2 - degW E u i`. -/
noncomputable def zOfW {A d r : ℕ} (E : edgesW A d r) (u : ℕ) : List ℕ :=
  (List.range (specAt A d r u).1).map (fun i => 2 - degW (A := A) (d := d) (r := r) E u i)

private theorem maskZget {E : edgesW A d r} {u i : ℕ} (hi : i < (specAt A d r u).1) :
    (zOfW E u)[i]?.getD 0 = 2-degW (A:=A) (d:=d) (r:=r) E u i := by
  rw [zOfW, List.getElem?_map, List.getElem?_range hi]; rfl

open scoped Classical
private theorem maskDle {E : edgesW A d r} (u i : ℕ) : degW (A:=A) (d:=d) (r:=r) E u i ≤ 2 := by
  unfold degW
  exact (card_filter_le _ _).trans (by simp)

private theorem maskDout {E : edgesW A d r} {u m : ℕ}
    (h : ∀ i s, useW (A:=A) (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (i : ℕ) :
    degW (A:=A) (d:=d) (r:=r) E u i = outW m i := by
  classical
  have e : range 2 = {0,1} := by decide
  unfold degW outW
  rw [e]
  cases h0 : m.testBit (2*i) <;> cases h1 : m.testBit (2*i+1) <;>
    simp [filter_insert, filter_singleton, h, h0, h1]

private theorem maskDin {E : edgesW A d r} {u m : ℕ}
    (h : ∀ i s, useW (A:=A) (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (j : ℕ) :
    incomingW (A:=A) (d:=d) (r:=r) E u j = inW (specAt A d r u) m j := by
  unfold incomingW inW pairsW
  apply congrArg Finset.card
  apply filter_congr
  intro e he
  simp only [h, mem_range.mp (mem_product.mp he).2, true_and]

private theorem maskZrow {E : edgesW A d r} {u m : ℕ} (ok : okW (specAt A d r u) m)
    (h : ∀ i s, useW (A:=A) (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    rowW (specAt A d r u) (zOfW E u) m := by
  refine ⟨ok, by simp [zOfW], ?_⟩
  intro i hi
  rw [maskZget hi, ← maskDout h]
  exact Nat.sub_add_cancel (maskDle (E:=E) u i)

private theorem nextZ (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r} (h : twoW A d r E)
    {u m : ℕ} (hu : u < hgtA A d r)
    (g : ∀ i s, useW (A:=A) (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    nxW (specAt A d r u) m = zOfW E ((u+aA A d r)%(hgtA A d r)) := by
  let U := (u+aA A d r)%(hgtA A d r)
  have hU : U < hgtA A d r := Nat.mod_lt _ (by unfold hgtA; omega)
  unfold nxW zOfW
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  let v : Fin (nVert A d r) := ⟨U+(hgtA A d r)*j, (heightW_count hA hU).mpr (by
    change j < (specAt A d r u).2.1 at hj'; exact hj')⟩
  have eq := degreeW hA hp hr E h.1 hu hj' v rfl
  rw [h.2, maskDin g] at eq
  rw [inFW_eq]
  exact Nat.eq_sub_of_add_eq eq.symm

private theorem maskRunMake (ps : List specAW) (ms : List ℕ) (Z : ℕ → List ℕ)
    (hl : ms.length = ps.length)
    (h : ∀ k < ps.length, ∃ p m, ps[k]? = some p ∧ ms[k]? = some m ∧
      rowW p (Z k) m ∧ nxW p m = Z (k+1)) : runW ps (Z 0) ms (Z ps.length) := by
  induction ps generalizing ms Z with
  | nil => simp at hl; subst ms; rfl
  | cons p ps ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      obtain ⟨q, n, a, b, c, e⟩ := h 0 (by simp)
      simp at a b; subst q n
      rw [runW, e]
      exact ⟨c, ih ms (fun k => Z (k+1)) (by simpa using hl) (fun k hk => h (k+1) (by simpa))⟩

private theorem maskRunEnd {ps : List specAW} {z ms y y' : List ℕ}
    (h : runW ps z ms y) (g : runW ps z ms y') : y = y' := by
  induction ps generalizing z ms with
  | nil => cases ms <;> simp [runW] at *; exact h.symm.trans g
  | cons p ps ih => cases ms <;> simp only [runW] at h g; exact ih h.2 g.2

private theorem maskZuniq {E : edgesW A d r} {u m : ℕ} {z : List ℕ}
    (h : rowW (specAt A d r u) z m) (g : rowW (specAt A d r u) (zOfW E u) m) :
    z = zOfW E u := by
  apply List.ext_getElem (h.2.1.trans g.2.1.symm)
  intro i hi hj
  have hi' := hi.trans_eq h.2.1
  have eq := Nat.add_right_cancel ((h.2.2 i hi').trans (g.2.2 i hi').symm)
  simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using eq

private theorem maskPath (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r} (h : twoW A d r E)
    {t : Bool} {M : ℕ → List ℕ} (hm : readsW A d r E t M) {x} (hx : x < d)
    (ps : List specAW) (ms : List ℕ)
    (hl : ms.length = ps.length) (le : ps.length ≤ (specsW A d r t x).length)
    (a : ∀ k < ps.length, ps[k]? = (specsW A d r t x)[k]?)
    (b : ∀ k < ps.length, ms[k]? = (M x)[k]?) :
    runW ps (zOfW E (colsW A d r t x 0)) ms (zOfW E (colsW A d r t x ps.length)) := by
  apply maskRunMake ps ms (fun k => zOfW E (colsW A d r t x k)) hl
  intro k hk
  obtain ⟨hu, hs, step⟩ := (templateW hA hp hr t hx).2 k (hk.trans_le le)
  have em := List.getElem?_eq_getElem (show k < ms.length by omega)
  obtain ⟨ok, g⟩ := (hm x hx).2 k _ ((b k hk).symm.trans em)
  exact ⟨_, _, (a k hk).trans hs, em, maskZrow ok g, by rw [step]; exact nextZ hA hp hr h hu g⟩

private theorem maskFull (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r} (h : twoW A d r E)
    {t : Bool} {M : ℕ → List ℕ} (hm : readsW A d r E t M) {x} (hx : x < d) :
    runW (specsW A d r t x) (zOfW E (colsW A d r t x 0)) (M x)
      (zOfW E (colsW A d r t ((x+r)%d) 0)) := by
  have a := maskPath hA hp hr h hm hx _ _ (hm x hx).1 le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rw [specsW_length hA t hx, (templateW hA hp hr t hx).1] at a
  exact a

private theorem maskCutHeight (hA : 2 ≤ A) (hr : r < d) {x} (hx : x < d) :
    (specAt A d r (shiftCol A d r x 0)).1 = cutWidth A := by
  change heightW A d r _ = _
  unfold cutWidth
  by_cases h : A = 2
  · subst A; exact congrArg Prod.fst (specAtW_zero (by decide : 2 ≤ 2) hx hr)
  rw [shiftCol_head (show 0 < A-2 by omega), Nat.add_zero]
  let y := predRet d r x
  have hy : y < d := predRet_lt (by omega)
  obtain ⟨ev,od⟩ := walkCol_even_odd hA hy hr
  let j := (segLen A d r y - (A-2))/2
  have hl : segLen A d r y = 2*A-1+2*(if d ≤ y+r then 1 else 0) := rfl
  change heightW A d r (walkCol _ _ _ y _) = _
  by_cases e : A%2 = 0
  · rw [show segLen A d r y - (A-2) = 2*j+1 by unfold j; omega,
        od j (by unfold j; omega), hodd_h hA hy hr (by unfold j; omega)]; omega
  · rw [show segLen A d r y - (A-2) = 2*j by unfold j; omega,
        ev j (by unfold j; omega) (by unfold j; omega), heven_h hA hy hr (by unfold j; omega)]; omega

private theorem maskZcut (hA : 2 ≤ A) (hr : r < d) {E : edgesW A d r} {x} (hx : x < d) :
    zOfW E (shiftCol A d r x 0) = onesW A ↔ ∀ i < cutWidth A, degW E (shiftCol A d r x 0) i = 1 := by
  unfold zOfW onesW
  rw [maskCutHeight hA hr hx]
  change _ = List.replicate (cutWidth A) 1 ↔ _
  constructor
  · intro e i hi
    have hh := congrArg (fun l : List ℕ => l[i]?) e
    simp [hi] at hh
    omega
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map,List.length_range] at hi
    simp [h i hi]

private theorem maskHead {ps : List specAW} {z ms y : List ℕ} {p : specAW} {m : ℕ}
    (h : runW ps z ms y) (a : ps[0]? = some p) (b : ms[0]? = some m) : rowW p z m := by
  cases ps <;> cases ms <;> simp [runW] at a b h
  subst_vars; exact h.1

private theorem maskAfter {ps : List specAW} {z ms y : List ℕ} {p : specAW} {m k : ℕ}
    (h : runW ps z ms y) (a : ps[k]? = some p) (b : ms[k]? = some m) :
    runW (ps.drop (k+1)) (nxW p m) (ms.drop (k+1)) y := by
  induction ps generalizing ms z k with
  | nil => simp at a
  | cons q ps ih =>
    cases ms with
    | nil => simp at b
    | cons n ms =>
      rw [runW] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.2
      | succ k => exact ih h.2 a b

/-- Shift-segment run criterion (corresponding to
    `w5_shift_runs`): `twoW` and `IW` together are equivalent to an
    ones->ones run on every segment. The equality of the z-vector
    at the cut column `shiftCol 0` with `onesW` is the unfolding of
    `IW` (Graph.IW). -/
theorem shift_runsW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r}
    (he : E ⊆ (graphW A d r).edgeFinset) {M : ℕ → List ℕ} (hm : readsW A d r E true M) :
    twoW A d r E ∧ IW A d r E ↔ ∀ x < d,
      runW (shiftSpecs A (decide (d ≤ x + r))) (onesW A) (M x) (onesW A) := by
  constructor
  · rintro ⟨h, g⟩ x hx
    have a := maskFull hA hp hr h hm hx
    change runW _ (zOfW E (shiftCol A d r x 0)) _ (zOfW E (shiftCol A d r ((x+r)%d) 0)) at a
    have hy := Nat.mod_lt (x+r) (by omega : 0 < d)
    rw [(maskZcut hA hr hx).mpr (g x hx), (maskZcut hA hr hy).mpr (g _ hy)] at a
    exact a
  intro run
  have start (x) (hx : x < d) : (onesW A) = zOfW E (colsW A d r true x 0) := by
    have hk : 0 < (specsW A d r true x).length := by rw [specsW_length hA true hx]; unfold segLen; omega
    have b := List.getElem?_eq_getElem (hk.trans_eq (hm x hx).1.symm)
    obtain ⟨ok, g⟩ := (hm x hx).2 0 _ b
    exact maskZuniq (maskHead (run x hx) (spec_lookup hA hr hx true hk) b) (maskZrow ok g)
  refine ⟨⟨he, ?_⟩, fun x hx => (maskZcut hA hr hx).mp (start x hx).symm⟩
  intro v
  let H := hgtA A d r
  have pos : 0 < H := by unfold H hgtA; omega
  let u := (v.val+bA A d r)%H
  have hu : u < hgtA A d r := Nat.mod_lt _ pos
  have em : (u+aA A d r)%H = v.val%H := by
    unfold u
    rw [Nat.mod_add_mod, show v.val+bA A d r+aA A d r = v.val+H by unfold H; rw [hgtA_eq_add (by omega)]; omega, Nat.add_mod_right]
  let j := v.val/H
  have hv : v.val = (u+aA A d r)%H+H*j := by rw [em]; exact (Nat.mod_add_div _ _).symm
  have hj : j < (specAt A d r u).2.1 := (heightW_count (A:=A) (d:=d) (r:=r) (u:=(u+aA A d r)%H) hA
    (Nat.mod_lt _ pos)).mp (by rw [← hv]; exact v.isLt)
  rw [degreeW hA hp hr E he hu hj v hv]
  obtain ⟨⟨x,k⟩, ⟨hx,hk,eu⟩, _⟩ := sourcesW hA hp hr true hu
  dsimp only at hx hk eu
  have hl := (hm x hx).1
  have b := List.getElem?_eq_getElem (hk.trans_eq hl.symm)
  obtain ⟨ok, g⟩ := (hm x hx).2 k _ b
  have a := maskAfter (run x hx) (spec_lookup hA hr hx true hk) b
  have next : nxW (specAt A d r (colsW A d r true x k)) (M x)[k] =
      zOfW E (colsW A d r true x (k+1)) := by
    by_cases hs : k+1 < (specsW A d r true x).length
    · have b' := List.getElem?_eq_getElem (hs.trans_eq hl.symm)
      obtain ⟨ok', g'⟩ := (hm x hx).2 _ _ b'
      apply maskZuniq _ (maskZrow ok' g')
      apply maskHead a
      · rw [List.getElem?_drop, Nat.add_zero]; exact spec_lookup hA hr hx true hs
      · rw [List.getElem?_drop]; exact b'
    · have e : k+1 = (specsW A d r true x).length := by omega
      rw [e, specsW_length hA true hx, (templateW hA hp hr true hx).1]
      rw [List.drop_eq_nil_of_le (by exact e.ge), List.drop_eq_nil_of_le (by omega), runW] at a
      exact a.trans (start _ (Nat.mod_lt _ (by omega)))
  rw [((templateW hA hp hr true hx).2 k hk).2.2, eu] at next
  rw [eu] at g
  rw [maskDin g]
  have eq := congrArg (fun l : List ℕ => l[j]?.getD 0) next
  rw [nxW, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, inFW_eq,
    maskZget (show j < (specAt A d r ((u+aA A d r)%H)).1 from hj)] at eq
  rw [eq, Nat.sub_add_cancel (maskDle (E:=E) _ _)]

private theorem maskSuffix {n k : ℕ} {z ms y : List ℕ} (hk : k ≤ 2*n+1)
    (h : runW ((edPairs A n ++ [specE A]).drop k) z ms y)
    (hz : z.sum = A + k%2) : y.sum + 2*n + 1 = A + k + 1 := by
  induction n generalizing k z ms with
  | zero =>
    rcases k with _|_|k
    · have := bandTotalW (n:=0) (A:=A) h; omega
    · simp [edPairs] at h; have := (runW_finish h).2; subst y; omega
    · omega
  | succ n ih =>
    rcases k with _|_|k
    · have := bandTotalW (n:=n+1) (A:=A) h; omega
    · rw [edPairs_succ, List.append_assoc] at h
      change runW (specD A :: (edPairs A n ++ [specE A])) z ms y at h
      cases ms with
      | nil => simp [runW] at h
      | cons m t =>
        rw [runW] at h
        have a := step_sum h.1 rfl
        have b := bandTotalW h.2
        simp only [specD] at a b
        omega
    · rw [edPairs_succ, List.append_assoc] at h
      exact (show y.sum + 2*(n+1) + 1 = A + (k+2) + 1 by
        have := ih (k:=k) (z:=z) (ms:=ms) (by omega) h (by omega)
        omega)

private theorem maskEnds (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r}
    (h : twoW A d r E) {x} (hx : x < d) : endsW A (zOfW E x) := by
  let u := x+bA A d r
  have hd : d ≤ (A-1)*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ A-1 by omega)
  have hH := hgtA_eq_add (A:=A) (by omega) d r
  have ha : d ≤ aA A d r := by unfold aA; omega
  have hu : u < hgtA A d r := by unfold u; omega
  have ex : (u+aA A d r)%hgtA A d r = x := by
    rw [show u+aA A d r = x+hgtA A d r by unfold u; omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (hxH' hA hx)]
  have hspec : specAt A d r x = (A+1,A,0) := specAtW_zero hA hx hr
  have huspec : specAt A d r u = (A,A+1,1) := by
    have hb : (A-1)*d ≤ bA A d r := by unfold bA; have := hAd'' A d hA; omega
    unfold specAt specAtW; rw [ex]; unfold heightW u; split_ifs <;> first | rfl | omega
  have outer (i : ℕ) (hi : i = 0 ∨ i = A) : 2-degW E x i = 1 := by
    have out : degW E x i ≤ 1 := by
      unfold degW
      apply card_le_one.mpr
      intro a ha b hb
      have aa := maskBounds hp hr (E:=E) (u:=x) (i:=i) (s:=a) (mem_filter.mp ha).2
      have bb := maskBounds hp hr (E:=E) (u:=x) (i:=i) (s:=b) (mem_filter.mp hb).2
      simp only [hspec] at aa bb
      omega
    have inc : incomingW E u i ≤ 1 := by
      unfold incomingW
      apply card_le_one.mpr
      rintro ⟨a,b⟩ ha ⟨c,e⟩ hb
      obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,_,eb⟩ := mem_filter.mp hb
      have aa := mem_product.mp ha
      have bb := mem_product.mp hb
      simp only [mem_range, huspec] at aa bb ea eb
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hj : i < (specAt A d r u).2.1 := by rw [huspec]; dsimp; omega
    let v : Fin (nVert A d r) := ⟨x+hgtA A d r*i, (heightW_count hA (hxH' hA hx)).mpr
      (by change i < (specAt A d r x).1; rw [hspec]; dsimp; omega)⟩
    have eq := degreeW hA hp hr E h.1 hu hj v (by rw [ex])
    rw [h.2, ex] at eq
    omega
  have get (i) (hi : i < A+1) := maskZget (E:=E) (u:=x) (i:=i) (by rw [hspec]; exact hi)
  refine ⟨by simp [zOfW,hspec], (get 0 (by omega)).trans (outer _ (.inl rfl)),
    (get A (by omega)).trans (outer _ (.inr rfl)), fun i hi => ?_⟩
  rw [get i hi]; exact Nat.sub_le _ _

/-- Original-segment run (corresponding to `w5_runs`): a 2-factor
    gives ends and a run, and an all-ones middle segment implies
    cut degree 1. The middle segment ends at `take (L-(A-2))` (the
    triple dropLast at A=5); the cut column is `shiftCol A d r x 0`
    (`x+(6d+r)` at A=5), with layer bound `cutWidth A`. -/
theorem runsW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r} (h : twoW A d r E)
    {M : ℕ → List ℕ} (hm : readsW A d r E false M) :
    ∃ Z : ℕ → List ℕ, ∀ x < d, endsW A (Z x) ∧
      runW (segSpecs A (decide (d ≤ x + r))) (Z x) (M x) (Z ((x + r) % d)) ∧
      (runW ((segSpecs A (decide (d ≤ x + r))).take
        ((segSpecs A (decide (d ≤ x + r))).length - (A - 2)))
        (Z x) ((M x).take ((segSpecs A (decide (d ≤ x + r))).length - (A - 2))) (onesW A) →
        ∀ i < cutWidth A, degW (A := A) (d := d) (r := r) E (shiftCol A d r x 0) i = 1) := by
  let Z := zOfW E
  have full (x) (hx : x < d) : runW (segSpecs A (decide (d ≤ x+r))) (Z x) (M x) (Z ((x+r)%d)) :=
    maskFull hA hp hr h hm hx
  have ends (x) (hx : x < d) : endsW A (Z x) := maskEnds hA hp hr h hx
  let L := fun x => (specsW A d r false x).length - (A-2)
  have mid (x) (hx : x < d) : runW ((specsW A d r false x).take (L x)) (Z x)
      ((M x).take (L x)) (Z (shiftCol A d r ((x+r)%d) 0)) := by
    have hl := (hm x hx).1
    have le : L x ≤ (specsW A d r false x).length := Nat.sub_le _ _
    have a := maskPath hA hp hr h hm hx ((specsW A d r false x).take (L x)) ((M x).take (L x))
      (by simp [hl]) (by simp) (fun k hk => List.getElem?_take_of_lt (by rw [List.length_take] at hk; omega))
      (fun k hk => List.getElem?_take_of_lt (by rw [List.length_take] at hk; omega))
    have e : L x = segLen A d r x - (A-2) := by unfold L; rw [specsW_length hA false hx]
    rw [List.length_take, min_eq_left le] at a
    have col : colsW A d r false x (L x) = shiftCol A d r ((x+r)%d) 0 := by
      have w := colsW_wrap hA hr hx true
      change shiftCol _ _ _ _ _ = shiftCol _ _ _ _ _ at w
      rw [shiftCol_tail (by unfold segLen; omega : A-2 ≤ segLen A d r x)] at w
      rw [e]; exact w
    rw [col] at a; exact a
  refine ⟨Z, fun x hx => ⟨ends x hx, full x hx, ?_⟩⟩
  intro g
  have he := maskRunEnd (mid x hx) g
  have hy := Nat.mod_lt (x+r) (by omega : 0 < d)
  let y := predRet d r x
  have hyl : y < d := predRet_lt (by omega)
  have fy := full y hyl
  rw [show (y+r)%d = x from predRet_ret hx hr] at fy
  have sx : (Z x).sum = 3 := by
    obtain ⟨w,hw,hs⟩ := runW_take (k:=L x) (full x hx)
    have ew := maskRunEnd hw g
    subst w
    have el : L x = A+1+2*(if decide (d ≤ x+r) then 1 else 0) := by
      change (segSpecs A _).length - _ = _
      rw [segSpecs_length A hA]; omega
    have ed : (segSpecs A (decide (d ≤ x+r))).drop (L x) =
        (edPairs A (A-2) ++ [specE A]).drop (A-1) := by
      rw [el]; cases decide (d ≤ x+r) with
      | false =>
        rw [show A+1+2*(if false then 1 else 0) = (A-1)+2 by simp; omega]
        rfl
      | true =>
        rw [show A+1+2*(if true then 1 else 0) = (A-1)+4 by simp; omega]
        rfl
    rw [ed] at hs
    have a := maskSuffix (n:=A-2) (k:=A-1) (by omega) hs (by simp [onesW,cutWidthW]; omega)
    have b := segTotalW hA (full x hx)
    omega
  have sy : (Z y).sum = 3 := by have := segTotalW hA fy; omega
  have gy := (returnW hA (ends y hyl) (ends x hx) fy).2.2 sy
  have ey := maskRunEnd (mid y hyl) gy
  rw [show (y+r)%d = x from predRet_ret hx hr] at ey
  exact (maskZcut hA hr hx).mp ey

#print axioms useBoundsW
#print axioms inFW_eq
#print axioms reads_exists
#print axioms reads_unique
#print axioms rep_reads
#print axioms runsW
#print axioms shift_runsW
end ConjAW
