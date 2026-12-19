import Proofs.Conj4W_Graph
import Proofs.Conj4W_Local

/-!
# α=4 组 G 的掩码读取（计划 §10）

镜像 `Conj3W_Masks.lean`：读出存在唯一、由词读出掩码、由 2-因子读出各列的入态
`w4Z` 与未移位运行 `w4_runs`，以及切口 `x+d` 的移位运行判定 `w4_shift_runs`。
-/

namespace Leaper
open Finset

variable {d r : ℕ}

abbrev one : List ℕ := [1, 1, 1, 1, 1]

/-- 从边集 `E` 按模板 `t` 读出每列掩码表 `M`。 -/
def w4Reads (d r : ℕ) (E : w4Edges d r) (t : Bool) (M : ℕ → List ℕ) : Prop :=
  ∀ x < d, (M x).length = (w4Specs t d r x).length ∧
    ∀ k m, (M x)[k]? = some m →
      w4OK (w4SpecAt d r (w4Cols t d r x k)) m ∧
      ∀ i s, w4Use (d:=d) (r:=r) E (w4Cols t d r x k) i s ↔
        s < 2 ∧ m.testBit (2*i+s) = true

private theorem w4Pack (n : ℕ) (P : ℕ → Prop) :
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

private theorem w4UseBounds (hp : 0 < r) (hr : r < d) {E : w4Edges d r} {u i s : ℕ}
    (hu : u < 7*d+2*r) (h : w4Use (d:=d) (r:=r) E u i s) :
    let p := w4SpecAt d r u
    i < p.1 ∧ s < 2 ∧ s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s := by
  intro p
  let H := 7*d+2*r
  let U := (u+(3*d+r))%H
  obtain ⟨w, ha, v, z, hv, hz, _⟩ := h
  have hw : w%H = U := by
    unfold U
    rcases ha with ⟨_, a⟩ | ⟨_, a⟩
    · rw [← a, Nat.add_right_comm, Nat.add_mul_mod_self_left]
    · calc w%H = (w+H)%H := (Nat.add_mod_right _ _).symm
        _ = (u+(3*d+r)+H*i)%H := by congr 1; unfold H; omega
        _ = _ := Nat.add_mul_mod_self_left _ _ _
  have ew : w = U + H*(w/H) := by rw [← hw]; exact (Nat.mod_add_div _ _).symm
  have hj : w/H < p.2.1 := (w4_height (u:=U) (d:=d) (r:=r) (Nat.mod_lt _ (by omega))).mp
    (by rw [← ew, ← hz]; exact z.isLt)
  have hl := (w4_layer hp hr (i:=i) (j:=w/H) (s:=s) hu).mp (by rw [← ew]; exact ha)
  refine ⟨(w4_height hu).mp (by rw [← hv]; exact v.isLt), hl.1, ?_⟩
  have eq : i+p.2.2 = w/H+s := hl.2
  rw [eq]
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right hj _⟩

theorem w4_read_exists (hp : 0 < r) (hr : r < d) (E : w4Edges d r) (t : Bool) :
    ∃ M, w4Reads d r E t M := by
  choose f hf hb using fun u => w4Pack (2*(w4SpecAt d r u).1)
    (fun k => w4Use (d:=d) (r:=r) E u (k/2) (k%2))
  refine ⟨fun x => (List.range (w4Specs t d r x).length).map (fun k => f (w4Cols t d r x k)), ?_⟩
  intro x hx
  refine ⟨by simp, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  simp only [List.length_map, List.length_range] at hk
  rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hm
  subst m
  let u := w4Cols t d r x k
  have hu := ((w4_template hp hr t hx).2 k hk).1
  have bit (i s : ℕ) (hs : s < 2) : (f u).testBit (2*i+s) = true ↔
      2*i+s < 2*(w4SpecAt d r u).1 ∧ w4Use (d:=d) (r:=r) E u i s := by
    rw [hb, show (2*i+s)/2=i by omega, show (2*i+s)%2=s by omega]
  refine ⟨⟨hf u, fun i _ s hs h => (w4UseBounds hp hr hu ((bit i s hs).mp h).2).2.2⟩, ?_⟩
  intro i s
  constructor
  · intro h
    obtain ⟨hi, hs, _⟩ := w4UseBounds hp hr hu h
    exact ⟨hs, (bit i s hs).mpr ⟨by change i < (w4SpecAt d r u).1 at hi; omega, h⟩⟩
  · exact fun ⟨hs, h⟩ => ((bit i s hs).mp h).2

theorem w4_read_unique {E : w4Edges d r} {t : Bool} {M N : ℕ → List ℕ}
    (h : w4Reads d r E t M) (g : w4Reads d r E t N) : ∀ x < d, M x = N x := by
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

private theorem w4RunOK {ps : List w4Spec} {z ms y : List ℕ} (h : w4Run ps z ms y)
    {k m : ℕ} {p : w4Spec} (a : ps[k]? = some p) (b : ms[k]? = some m) : w4OK p m := by
  induction ps generalizing z ms k with
  | nil => simp at a
  | cons p ps ih =>
    cases ms with
    | nil => simp at b
    | cons m ms =>
      rw [w4Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.1.1
      | succ k => exact ih h.2 a b

theorem w4_rep_reads {W : w4Word d} (hp : 0 < r) (hr : r < d) (h : w4Shape r W)
    {E : w4Edges d r} (he : w4RepE r W E) :
    w4Reads d r E true (fun x => w4Masks (w4At W x)) := by
  have shape (x) (hx : x < d) : decide (w4At W x = 35) = decide (d ≤ x+r) := by
    apply Bool.eq_iff_iff.mpr; simpa using h x hx
  have len (x) (hx : x < d) : (w4Masks (w4At W x)).length = (w4Specs true d r x).length := by
    rw [w4_size, shape x hx]; rfl
  intro x hx
  refine ⟨len x hx, ?_⟩
  intro k m hm
  have hk := (List.getElem?_eq_some_iff.mp hm).choose
  rw [len x hx] at hk
  obtain ⟨hu, hs, _⟩ := (w4_template hp hr true hx).2 k hk
  have run := (w4_letters (decide (d ≤ x+r)) (w4Masks (w4At W x))).mpr
    ⟨w4At W x, ⟨shape x hx, rfl⟩, fun _ hl => w4_masks_inj hl.2⟩
  have ok := w4RunOK run hs hm
  refine ⟨ok, ?_⟩
  intro i s
  rw [he.2 _ hu]
  constructor
  · rintro ⟨y, hy, l, n, hn, eq, _, hs', hb⟩
    have hl := (List.getElem?_eq_some_iff.mp hn).choose
    rw [len y hy] at hl
    have e := (w4_sources hp hr true hu).unique (y₁:=(y,l)) (y₂:=(x,k))
      ⟨hy, hl, eq⟩ ⟨hx, hk, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have := Option.some.inj (hn.symm.trans hm)
    subst n; exact ⟨hs', hb⟩
  · rintro ⟨hs', hb⟩
    have e := Nat.testBit_mod_two_pow m (2*(w4SpecAt d r (w4Cols true d r x k)).1) (2*i+s)
    rw [Nat.mod_eq_of_lt ok.1, hb] at e
    have ht := of_decide_eq_true (Bool.and_eq_true_iff.mp e.symm).1
    have hi : i < (w4SpecAt d r (w4Cols true d r x k)).1 := by omega
    simp only [w4SpecAt] at hi
    exact ⟨x, hx, k, m, hm, rfl, by split at hi <;> omega, hs', hb⟩

/-! ### Incoming states `w4Z` of a 2-factor -/

private noncomputable def w4Z (d r : ℕ) (E : w4Edges d r) (u : ℕ) :=
  (List.range (w4SpecAt d r u).1).map (fun i => 2-w4Deg (d:=d) (r:=r) E u i)

private theorem w4Zget {E : w4Edges d r} {u i : ℕ} (hi : i < (w4SpecAt d r u).1) :
    (w4Z d r E u)[i]?.getD 0 = 2-w4Deg (d:=d) (r:=r) E u i := by
  rw [w4Z, List.getElem?_map, List.getElem?_range hi]; rfl

open scoped Classical
private theorem w4Dle {E : w4Edges d r} (u i : ℕ) : w4Deg (d:=d) (r:=r) E u i ≤ 2 := by
  unfold w4Deg
  exact (card_filter_le _ _).trans (by simp)

private theorem w4Dout {E : w4Edges d r} {u m : ℕ}
    (h : ∀ i s, w4Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (i : ℕ) :
    w4Deg (d:=d) (r:=r) E u i = w4Out m i := by
  classical
  have e : range 2 = {0,1} := by decide
  unfold w4Deg w4Out
  rw [e]
  cases h0 : m.testBit (2*i) <;> cases h1 : m.testBit (2*i+1) <;>
    simp [filter_insert, filter_singleton, h, h0, h1]

private theorem w4Din {E : w4Edges d r} {u m : ℕ}
    (h : ∀ i s, w4Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) (j : ℕ) :
    w4Incoming (d:=d) (r:=r) E u j = w4In (w4SpecAt d r u) m j := by
  unfold w4Incoming w4In w4Pairs
  apply congrArg Finset.card
  apply filter_congr
  intro e he
  simp only [h, mem_range.mp (mem_product.mp he).2, true_and]

private theorem w4Zrow {E : w4Edges d r} {u m : ℕ} (ok : w4OK (w4SpecAt d r u) m)
    (h : ∀ i s, w4Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    w4Row (w4SpecAt d r u) (w4Z d r E u) m := by
  refine ⟨ok, by simp [w4Z], ?_⟩
  intro i hi
  rw [w4Zget hi, ← w4Dout h]
  exact Nat.sub_add_cancel (w4Dle (E:=E) u i)

private theorem w4NextZ (hp : 0 < r) (hr : r < d) {E : w4Edges d r} (h : w4Two d r E)
    {u m : ℕ} (hu : u < 7*d+2*r)
    (g : ∀ i s, w4Use (d:=d) (r:=r) E u i s ↔ s < 2 ∧ m.testBit (2*i+s) = true) :
    w4Next (w4SpecAt d r u) m = w4Z d r E ((u+(3*d+r))%(7*d+2*r)) := by
  let U := (u+(3*d+r))%(7*d+2*r)
  have hU : U < 7*d+2*r := Nat.mod_lt _ (by omega)
  unfold w4Next w4Z
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  let v : Fin (w4N d r) := ⟨U+(7*d+2*r)*j, (w4_height hU).mpr (by
    change j < (w4SpecAt d r u).2.1 at hj'; exact hj')⟩
  have eq := w4_degree hp hr E h.1 hu hj' v rfl
  rw [h.2, w4Din g] at eq
  exact Nat.eq_sub_of_add_eq eq.symm

private theorem w4RunMake (ps : List w4Spec) (ms : List ℕ) (Z : ℕ → List ℕ)
    (hl : ms.length = ps.length)
    (h : ∀ k < ps.length, ∃ p m, ps[k]? = some p ∧ ms[k]? = some m ∧
      w4Row p (Z k) m ∧ w4Next p m = Z (k+1)) : w4Run ps (Z 0) ms (Z ps.length) := by
  induction ps generalizing ms Z with
  | nil => simp at hl; subst ms; rfl
  | cons p ps ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      obtain ⟨q, n, a, b, c, e⟩ := h 0 (by simp)
      simp at a b; subst q n
      rw [w4Run, e]
      exact ⟨c, ih ms (fun k => Z (k+1)) (by simpa using hl) (fun k hk => h (k+1) (by simpa))⟩

private theorem w4RunEnd {ps : List w4Spec} {z ms y y' : List ℕ}
    (h : w4Run ps z ms y) (g : w4Run ps z ms y') : y = y' := by
  induction ps generalizing z ms with
  | nil => cases ms <;> simp [w4Run] at *; exact h.symm.trans g
  | cons p ps ih => cases ms <;> simp only [w4Run] at h g; exact ih h.2 g.2

private theorem w4Zuniq {E : w4Edges d r} {u m : ℕ} {z : List ℕ}
    (h : w4Row (w4SpecAt d r u) z m) (g : w4Row (w4SpecAt d r u) (w4Z d r E u) m) :
    z = w4Z d r E u := by
  apply List.ext_getElem (h.2.1.trans g.2.1.symm)
  intro i hi hj
  have hi' := hi.trans_eq h.2.1
  have eq := Nat.add_right_cancel ((h.2.2 i hi').trans (g.2.2 i hi').symm)
  simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using eq

private theorem w4Path (hp : 0 < r) (hr : r < d) {E : w4Edges d r} (h : w4Two d r E)
    {t : Bool} {M : ℕ → List ℕ} (hm : w4Reads d r E t M) {x} (hx : x < d)
    (ps : List w4Spec) (ms : List ℕ)
    (hl : ms.length = ps.length) (le : ps.length ≤ (w4Specs t d r x).length)
    (a : ∀ k < ps.length, ps[k]? = (w4Specs t d r x)[k]?)
    (b : ∀ k < ps.length, ms[k]? = (M x)[k]?) :
    w4Run ps (w4Z d r E (w4Cols t d r x 0)) ms (w4Z d r E (w4Cols t d r x ps.length)) := by
  apply w4RunMake ps ms (fun k => w4Z d r E (w4Cols t d r x k)) hl
  intro k hk
  obtain ⟨hu, hs, step⟩ := (w4_template hp hr t hx).2 k (hk.trans_le le)
  have em := List.getElem?_eq_getElem (show k < ms.length by omega)
  obtain ⟨ok, g⟩ := (hm x hx).2 k _ ((b k hk).symm.trans em)
  exact ⟨_, _, (a k hk).trans hs, em, w4Zrow ok g, by rw [step]; exact w4NextZ hp hr h hu g⟩

private theorem w4Full (hp : 0 < r) (hr : r < d) {E : w4Edges d r} (h : w4Two d r E)
    {t : Bool} {M : ℕ → List ℕ} (hm : w4Reads d r E t M) {x} (hx : x < d) :
    w4Run (w4Specs t d r x) (w4Z d r E (w4Cols t d r x 0)) (M x)
      (w4Z d r E (w4Cols t d r ((x+r)%d) 0)) := by
  have a := w4Path hp hr h hm hx _ _ (hm x hx).1 le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rw [(w4_template hp hr t hx).1] at a
  exact a

private theorem w4SpecAt_lt {d r y : ℕ} (hr : r < d) (hy : y < d) : w4SpecAt d r y = (5,4,0) := by
  have hs : w4SpecAt d r (w4Col d r y 0) = (5,4,0) := by
    by_cases h : y + r < d
    · exact (w4_specAt_small hr hy h).1
    · exact (w4_specAt_big hr hy (by omega)).1
  have e0 : w4Col d r y 0 = y := rfl
  rwa [e0] at hs

private theorem w4Zcut (hr : r < d) {E : w4Edges d r} {x} (hx : x < d) :
    w4Z d r E (x+d) = one ↔ ∀ i < 5, w4Deg (d:=d) (r:=r) E (x+d) i = 1 := by
  have hs : w4SpecAt d r (x+d) = (5,4,0) := (w4_specAt_cut (d:=d) (r:=r) hr hx true).1
  unfold w4Z
  rw [hs]
  have r5 : List.range 5 = [0,1,2,3,4] := by decide
  rw [r5]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, List.nil_eq, and_true, one]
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

private theorem w4Zends (hp : 0 < r) (hr : r < d) {E : w4Edges d r} (h : w4Two d r E) {x}
    (hx : x < d) : w4Ends (w4Z d r E x) := by
  let u := x+(4*d+r)
  have hu : u < 7*d+2*r := by unfold u; omega
  have ex : (u+(3*d+r))%(7*d+2*r) = x := by
    unfold u; rw [show x + (4*d+r) + (3*d+r) = x + (7*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hspec : w4SpecAt d r x = (5,4,0) := w4SpecAt_lt hr hx
  have huspec : w4SpecAt d r u = (4,5,1) := by
    unfold u; exact (w4_specAt_cut (d:=d) (r:=r) hr hx true).2.1
  have outer (i : ℕ) (hi : i = 0 ∨ i = 4) : 2-w4Deg (d:=d) (r:=r) E x i = 1 := by
    have out : w4Deg (d:=d) (r:=r) E x i ≤ 1 := by
      unfold w4Deg
      apply card_le_one.mpr
      intro a ha b hb
      have A := w4UseBounds hp hr (show x < 7*d+2*r by omega) (mem_filter.mp ha).2
      have B := w4UseBounds hp hr (show x < 7*d+2*r by omega) (mem_filter.mp hb).2
      simp only [hspec] at A B
      rcases hi with rfl | rfl <;> omega
    have inc : w4Incoming (d:=d) (r:=r) E u i ≤ 1 := by
      unfold w4Incoming
      apply card_le_one.mpr
      rintro ⟨a,b⟩ ha ⟨c,e⟩ hb
      obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,_,eb⟩ := mem_filter.mp hb
      have A := mem_product.mp ha
      have B := mem_product.mp hb
      simp only [mem_range, u, huspec] at A B ea eb
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hj : i < (w4SpecAt d r u).2.1 := by rw [huspec]; dsimp; omega
    let v : Fin (w4N d r) := ⟨x+(7*d+2*r)*i, (w4_height (by omega : x < 7*d+2*r)).mpr
      (by change i < (w4SpecAt d r x).1; rw [hspec]; dsimp; omega)⟩
    have eq := w4_degree hp hr E h.1 hu hj v (by rw [ex])
    rw [h.2, ex] at eq
    omega
  unfold w4Z
  rw [hspec]
  let f := fun i => 2-w4Deg (d:=d) (r:=r) E x i
  change w4Ends [f 0,f 1,f 2,f 3,f 4]
  exact ⟨f 1, Nat.sub_le _ _, f 2, Nat.sub_le _ _, f 3, Nat.sub_le _ _,
    by unfold f; rw [outer 0 (.inl rfl), outer 4 (.inr rfl)]⟩

private theorem w4Cols_drop2 (hr : r < d) {x} (hx : x < d) :
    w4Cols false d r x (w4Specs false d r x).dropLast.dropLast.length =
      w4Cut d r x (if d ≤ x+r then 9 else 7) := by
  rw [List.length_dropLast, List.length_dropLast, w4_specs_len false hx]
  show w4Col d r x _ = w4Cut d r x _
  by_cases h : d ≤ x+r
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
    rfl

theorem w4_runs (hp : 0 < r) (hr : r < d) {E : w4Edges d r} (h : w4Two d r E)
    {M : ℕ → List ℕ} (hm : w4Reads d r E false M) :
    ∃ Z : ℕ → List ℕ, ∀ x < d, w4Ends (Z x) ∧
      w4Run (w4Steps (decide (d ≤ x+r))) (Z x) (M x) (Z ((x+r)%d)) ∧
      (w4Run (w4Steps (decide (d ≤ x+r))).dropLast.dropLast (Z x) (M x).dropLast.dropLast one →
        ∀ i < 5, w4Deg (d:=d) (r:=r) E (((x+r)%d)+d) i = 1) := by
  refine ⟨w4Z d r E, ?_⟩
  intro x hx
  refine ⟨w4Zends hp hr h hx, ?_, ?_⟩
  · have a := w4Full hp hr h hm hx
    have e0 : w4Cols false d r x 0 = x := rfl
    have e1 : w4Cols false d r ((x+r)%d) 0 = (x+r)%d := rfl
    rw [e0, e1] at a
    exact a
  · intro g
    have hl := (hm x hx).1
    have a := w4Path hp hr h hm hx (w4Specs false d r x).dropLast.dropLast (M x).dropLast.dropLast
      (by simp [List.length_dropLast, hl])
      (by simp only [List.length_dropLast]; omega)
      (fun k hk => by
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)]
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)])
      (fun k hk => by
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast] at hk ⊢; omega)]
        rw [List.getElem?_dropLast, if_pos (by
            simp only [List.length_dropLast, hl] at hk ⊢; omega)])
    apply (w4Zcut hr (Nat.mod_lt (x+r) (by omega : 0 < d))).mp
    have eq := w4RunEnd a g
    have wrap := w4_cols_wrap hr hx true
    rw [w4Cols_drop2 hr hx] at eq
    by_cases big : d ≤ x+r
    · rw [if_pos big] at eq
      have wr : w4Col d r x 7 = ((x+r)%d)+d := by
        have := wrap
        rw [if_pos big] at this
        exact this
      rw [show w4Cut d r x 9 = w4Col d r x 7 from rfl] at eq
      exact (congrArg (w4Z d r E) wr).symm.trans eq
    · rw [if_neg big] at eq
      have wr : w4Col d r x 5 = ((x+r)%d)+d := by
        have := wrap
        rw [if_neg big] at this
        exact this
      rw [show w4Cut d r x 7 = w4Col d r x 5 from rfl] at eq
      exact (congrArg (w4Z d r E) wr).symm.trans eq

private theorem w4Head {ps : List w4Spec} {z ms y : List ℕ} {p : w4Spec} {m : ℕ}
    (h : w4Run ps z ms y) (a : ps[0]? = some p) (b : ms[0]? = some m) : w4Row p z m := by
  cases ps <;> cases ms <;> simp [w4Run] at a b h
  subst_vars; exact h.1

private theorem w4After {ps : List w4Spec} {z ms y : List ℕ} {p : w4Spec} {m k : ℕ}
    (h : w4Run ps z ms y) (a : ps[k]? = some p) (b : ms[k]? = some m) :
    w4Run (ps.drop (k+1)) (w4Next p m) (ms.drop (k+1)) y := by
  induction ps generalizing ms z k with
  | nil => simp at a
  | cons q ps ih =>
    cases ms with
    | nil => simp at b
    | cons n ms =>
      rw [w4Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.2
      | succ k => exact ih h.2 a b

theorem w4_shift_runs (hp : 0 < r) (hr : r < d) {E : w4Edges d r}
    (he : E ⊆ (w4Graph d r).edgeFinset) {M : ℕ → List ℕ} (hm : w4Reads d r E true M) :
    w4Two d r E ∧ w4I d r E ↔ ∀ x < d,
      w4Run (w4Shift (decide (d ≤ x+r))) one (M x) one := by
  constructor
  · rintro ⟨h, g⟩ x hx
    have a := w4Full hp hr h hm hx
    change w4Run _ (w4Z d r E (x+d)) _ (w4Z d r E (((x+r)%d)+d)) at a
    have hy := Nat.mod_lt (x+r) (by omega : 0 < d)
    rw [(w4Zcut hr hx).mpr (g x hx), (w4Zcut hr hy).mpr (g _ hy)] at a
    exact a
  intro run
  have start (x) (hx : x < d) : one = w4Z d r E (w4Cols true d r x 0) := by
    have hk : 0 < (w4Specs true d r x).length := by rw [w4_specs_len true hx]; split <;> decide
    have b := List.getElem?_eq_getElem (hk.trans_eq (hm x hx).1.symm)
    obtain ⟨ok, g⟩ := (hm x hx).2 0 _ b
    exact w4Zuniq (w4Head (run x hx) (w4_spec_lookup hr hx true hk) b) (w4Zrow ok g)
  refine ⟨⟨he, ?_⟩, fun x hx => (w4Zcut hr hx).mp (start x hx).symm⟩
  intro v
  let H := 7*d+2*r
  have pos : 0 < H := by unfold H; omega
  let u := (v.val+(4*d+r))%H
  have hu : u < 7*d+2*r := Nat.mod_lt _ pos
  have em : (u+(3*d+r))%H = v.val%H := by
    unfold u
    rw [Nat.mod_add_mod, show v.val+(4*d+r)+(3*d+r) = v.val+H by unfold H; omega, Nat.add_mod_right]
  let j := v.val/H
  have hv : v.val = (u+(3*d+r))%H+H*j := by rw [em]; exact (Nat.mod_add_div _ _).symm
  have hj : j < (w4SpecAt d r u).2.1 := (w4_height (d:=d) (r:=r) (u:=(u+(3*d+r))%H)
    (Nat.mod_lt _ pos)).mp (by rw [← hv]; exact v.isLt)
  rw [w4_degree hp hr E he hu hj v hv]
  obtain ⟨⟨x,k⟩, ⟨hx,hk,eu⟩, _⟩ := w4_sources hp hr true hu
  dsimp only at hx hk eu
  have hl := (hm x hx).1
  have b := List.getElem?_eq_getElem (hk.trans_eq hl.symm)
  obtain ⟨ok, g⟩ := (hm x hx).2 k _ b
  have a := w4After (run x hx) (w4_spec_lookup hr hx true hk) b
  have next : w4Next (w4SpecAt d r (w4Cols true d r x k)) (M x)[k] =
      w4Z d r E (w4Cols true d r x (k+1)) := by
    by_cases hs : k+1 < (w4Specs true d r x).length
    · have b' := List.getElem?_eq_getElem (hs.trans_eq hl.symm)
      obtain ⟨ok', g'⟩ := (hm x hx).2 _ _ b'
      apply w4Zuniq _ (w4Zrow ok' g')
      apply w4Head a
      · rw [List.getElem?_drop, Nat.add_zero]; exact w4_spec_lookup hr hx true hs
      · rw [List.getElem?_drop]; exact b'
    · have e : k+1 = (w4Specs true d r x).length := by omega
      rw [e, (w4_template hp hr true hx).1]
      rw [List.drop_eq_nil_of_le (by exact e.ge), List.drop_eq_nil_of_le (by omega), w4Run] at a
      exact a.trans (start _ (Nat.mod_lt _ (by omega)))
  rw [((w4_template hp hr true hx).2 k hk).2.2, eu] at next
  rw [eu] at g
  rw [w4Din g]
  have eq := congrArg (fun l : List ℕ => l[j]?.getD 0) next
  rw [w4Next, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
    w4Zget (show j < (w4SpecAt d r ((u+(3*d+r))%H)).1 from hj)] at eq
  rw [eq, Nat.sub_add_cancel (w4Dle (E:=E) _ _)]

#print axioms w4_read_exists
#print axioms w4_read_unique
#print axioms w4_rep_reads
#print axioms w4_runs
#print axioms w4_shift_runs
end Leaper
