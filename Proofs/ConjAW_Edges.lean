import Proofs.ConjAW_Model
import Proofs.Leaper_Bridge
import Proofs.Leaper_Defs

namespace ConjAW

/-!
Edge orientation and degrees for general A (ported from the A=5 development, with the vertex
number `nVert`, the column period `hgtA`, and the step lengths `aA`/`bA` all parametrised).
Templates uniformly use `specAtW`/`segSpecs`/`shiftSpecs` from Cols (with the column-height
law in the quantified form of `ConjAW_Defs.spec`), not fixed numerical tables.
-/

open Finset SimpleGraph
open Leaper

variable {A d r : ℕ}

/-- Alias for the edge-set type parametrised by `(a,b,n)` for general A (corresponding to
`w5Edges`). The step lengths of the graph are given by Cols: `a=aA A d r`, `b=bA A d r`,
`n=nVert A d r`. -/
abbrev edgesW (A d r : ℕ) := Finset (Sym2 (Fin (nVert A d r)))

/-- Directed edge arc: `s=0` means `+a`, and `s=1` means `-b` (corresponding to `w5EdgeArc`, parameter-independent). -/
def edgeArcW (a b v w s : ℕ) : Prop := (s = 0 ∧ v + a = w) ∨ (s = 1 ∧ w + b = v)

/-- Edge existence (natural-number endpoint version, corresponding to `w5Has`). -/
def hasW {A d r : ℕ} (E : edgesW A d r) (v w : ℕ) : Prop :=
  ∃ i : Fin (nVert A d r), ∃ j : Fin (nVert A d r),
    i.val = v ∧ j.val = w ∧ s(i, j) ∈ E

/-- Read the edge at source column `u`, layer `i`, direction `s` (corresponding to `w5Use`). -/
def useW {A d r : ℕ} (E : edgesW A d r) (u i s : ℕ) : Prop :=
  let v := u + hgtA A d r * i
  ∃ w, edgeArcW (aA A d r) (bA A d r) v w s ∧ hasW (A := A) (d := d) (r := r) E v w

/-- Unique directed edge (corresponding to `w5_orient`): every undirected edge corresponds to
exactly one directed arc `Bool × ℕ`. The parameter-independent part transports directly from
the A=5 proof, with the step lengths substituted. -/
theorem orientW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (v w : Fin (nVert A d r)) :
    (piGraph (aA A d r) (bA A d r) (nVert A d r)).Adj v w ↔
    ∃! e : Bool × ℕ,
      if e.1 then edgeArcW (aA A d r) (bA A d r) v.val w.val e.2
      else edgeArcW (aA A d r) (bA A d r) w.val v.val e.2 := by
  have ha0 : 0 < aA A d r := by unfold aA; omega
  have hb0 : 0 < bA A d r := by unfold bA; omega
  have hab : aA A d r ≠ bA A d r := by
    have hAd : A * d = (A - 1) * d + d := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    unfold aA bA
    omega
  have back : ∀ (bb : Bool) (ss : ℕ),
      (if bb then edgeArcW (aA A d r) (bA A d r) v.val w.val ss
        else edgeArcW (aA A d r) (bA A d r) w.val v.val ss) →
      v.val ≠ w.val ∧
      (v.val + aA A d r = w.val ∨ w.val + aA A d r = v.val ∨
        v.val + bA A d r = w.val ∨ w.val + bA A d r = v.val) := by
    intro bb ss he
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte, edgeArcW] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inr (Or.inl e)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl e))⟩
    · simp only [↓reduceIte, edgeArcW] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inl e⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr e))⟩
  constructor
  · intro h
    rw [piGraph_adj] at h
    obtain ⟨hvw, h1 | h1 | h1 | h1⟩ := h
    · refine ⟨(true, 0), by simp [edgeArcW]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
    · refine ⟨(false, 0), by simp [edgeArcW]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
      · simp only [↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(false, 1), by simp [edgeArcW]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
      · simp only [↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(true, 1), by simp [edgeArcW]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, edgeArcW] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
  · rintro ⟨⟨bb, ss⟩, he, _⟩
    rw [piGraph_adj]
    obtain ⟨hne', h4⟩ := back bb ss he
    exact ⟨Fin.val_ne_iff.mp hne', h4⟩

/-- Column specification function (corresponding to `w5SpecAt`; the implementation is
`Cols.specAtW`, in quantified form): the first component is `heightW`, and the carry is `[b≤u]`. -/
def specAt (A d r u : ℕ) : ℕ × ℕ × ℕ := specAtW A d r u

/-- Segment-column function: the shift segment or the original segment (corresponding to `w5Cols`).
Cols already provides `walkCol`/`shiftCol`. -/
def colsW (A d r : ℕ) (shift : Bool) (x k : ℕ) : ℕ :=
  if shift then shiftCol A d r x k else walkCol A d r x k

/-- Choice of the segment specification word (corresponding to `w5Specs`): `shiftSpecs` for a
shift segment, and `segSpecs` otherwise. -/
def specsW (A d r : ℕ) (shift : Bool) (x : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if shift then shiftSpecs A else segSpecs A) (decide (d ≤ x + r))

theorem hxH'' {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) : x < hgtA A d r := by
  unfold hgtA
  have h1 : d ≤ (2 * A - 1) * d := by
    have := Nat.mul_le_mul_right d (show 1 ≤ 2 * A - 1 by omega)
    simpa using this
  omega

theorem hAd'' (A d : ℕ) (hA : 2 ≤ A) : A * d = (A - 1) * d + d := by
  conv_lhs => rw [show A = (A - 1) + 1 by omega]
  rw [Nat.add_mul, Nat.one_mul]

def offColW (A d r x k : ℕ) : ℕ := walkCol A d r x k - x

theorem specsW_length {A d r x : ℕ} (hA : 2 ≤ A) (shift : Bool) (hx : x < d) :
    (specsW A d r shift x).length = segLen A d r x := by
  unfold specsW segLen
  cases shift with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [segSpecs_length A hA]
    by_cases h : d ≤ x + r <;> simp [h]
  | true =>
    simp only [↓reduceIte]
    rw [shiftSpecs_length hA]
    by_cases h : d ≤ x + r <;> simp [h]

theorem walk_ge {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d)
    (hk : k < segLen A d r x) : x ≤ walkCol A d r x k := by
  obtain ⟨hE, hO⟩ := walkCol_even_odd hA hx hr
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  have hHeq : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
  by_cases hk0 : k = 0
  · subst hk0; exact le_refl x
  by_cases hke : Even k
  · obtain ⟨j, hjk⟩ := hke
    have hkj : k = 2 * j := by omega
    subst hkj
    have hj1 : 1 ≤ j := by omega
    have hjb : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
      unfold segLen at hk; omega
    rw [hE j hj1 hjb]
    have hb2 : j * d ≤ (A - 1) * d + (x + r) := by
      by_cases hβ : d ≤ x + r
      · rw [if_pos hβ] at hjb
        have h1 := Nat.mul_le_mul_right d hjb
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      · rw [if_neg hβ] at hjb
        have h1 := Nat.mul_le_mul_right d hjb
        simp only [Nat.add_zero] at h1
        omega
    have hsplit : (2 * A - 1) * d = A * d + (A - 1) * d := by
      conv_lhs => rw [show (2 * A - 1) = A + (A - 1) by omega]
      rw [Nat.add_mul]
    have hge : d ≤ (A - 1) * d := by
      have h1 := Nat.mul_le_mul_right d (show 1 ≤ A - 1 by omega)
      simpa using h1
    have hjdle : j * d ≤ hgtA A d r := by
      have hxle : x ≤ A * d := by
        have h1 := Nat.le_mul_of_pos_left d (show 0 < A by omega)
        omega
      rw [hHeq, hsplit]; omega
    exact Nat.le_sub_of_add_le (by omega : x + j * d ≤ (hgtA A d r + x))
  · obtain ⟨j, hjk⟩ : ∃ j, k = 2 * j + 1 := by
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
      exact ⟨j, by omega⟩
    subst hjk
    rw [hO j (by omega)]
    have hjA : j ≤ A - 1 := by
      have hc1 : (if d ≤ x + r then 1 else 0) ≤ 1 := by split <;> omega
      unfold segLen at hk; omega
    have hajd : j * d ≤ aA A d r := by
      rw [ha]
      have h1 := Nat.mul_le_mul_right d hjA
      omega
    rw [ha]
    omega

theorem colsW_val_false {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d)
    (hk : k < segLen A d r x) :
    colsW A d r false x k = x + offColW A d r x k ∧ x ≤ colsW A d r false x k := by
  have hge := walk_ge hA hr hx hk
  unfold colsW offColW
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨by omega, hge⟩

theorem predRet_lt {d r x : ℕ} (hd : 0 < d) : predRet d r x < d := by
  unfold predRet
  exact Nat.mod_lt _ hd

theorem shift_ge {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d)
    (hk : k < segLen A d r x) : x ≤ shiftCol A d r x k := by
  by_cases hkt : A - 2 ≤ k
  · rw [shiftCol_tail hkt]
    apply walk_ge hA hr hx
    unfold segLen at hk ⊢
    omega
  · rw [shiftCol_head (by omega : k < A - 2)]
    set y := predRet d r x with hy
    have hd : 0 < d := by omega
    have hy_lt : y < d := predRet_lt hd
    have hLy : segLen A d r y = 2 * A - 1 + 2 * (if d ≤ y + r then 1 else 0) := rfl
    have hidx_pos : 0 < segLen A d r y - (A - 2) + k := by
      rw [hLy]; omega
    have hidx_lt : segLen A d r y - (A - 2) + k < segLen A d r y := by
      rw [hLy]; omega
    have hge := (first_return hA hy_lt hr).1 _ hidx_pos hidx_lt
    omega

/-- Offset of a shift segment: the offset of `shiftCol` relative to `x` (kept separate from
`offColW`; the original-segment branch has no such notion). -/

def offColShiftW (A d r x k : ℕ) : ℕ := shiftCol A d r x k - x

theorem colsW_val_true {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d)
    (hk : k < segLen A d r x) :
    colsW A d r true x k = x + offColShiftW A d r x k ∧ x ≤ colsW A d r true x k := by
  have hge := shift_ge hA hr hx hk
  unfold colsW offColShiftW
  simp only [↓reduceIte]
  exact ⟨by omega, hge⟩

theorem colsW_val_pair {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (specsW A d r shift x).length) :
    colsW A d r shift x k = x + (if shift then offColShiftW A d r x k else offColW A d r x k) ∧
      x ≤ colsW A d r shift x k := by
  have hkL : k < segLen A d r x := by rwa [specsW_length hA shift hx] at hk
  cases shift with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact colsW_val_false hA hr hx hkL
  | true =>
    simp only [↓reduceIte]
    exact colsW_val_true hA hr hx hkL




/-- Segment-end wrap (corresponding to `w5_cols_wrap`): the `L`-th column returns to the head of
the segment at the return column `(x+r)%d`. The original-segment branch is given by
`Cols.first_return`; the shift-segment branch needs the module-boundary identity at the cut. -/
theorem predRet_ret' {d r x : ℕ} (hx : x < d) (hr : r < d) :
    predRet d r ((x + r) % d) = x := by
  unfold predRet
  by_cases h : x + r < d
  · rw [Nat.mod_eq_of_lt h]
    have e : x + r + d - r = x + d := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hdle : d ≤ x + r := by omega
    have e1 : (x + r) % d = x + r - d := by
      rw [Nat.mod_eq_sub_mod hdle, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    have e2 : x + r - d + d - r = x := by omega
    rw [e2, Nat.mod_eq_of_lt hx]

theorem colsW_wrap {A d r x : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d) (shift : Bool) :
    colsW A d r shift x (segLen A d r x) =
      colsW A d r shift ((x + r) % d) 0 := by
  cases shift with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, colsW]
    rw [(first_return hA hx hr).2]
    rfl
  | true =>
    simp only [↓reduceIte, colsW]
    by_cases hA2 : A = 2
    · subst hA2
      rw [shiftCol_tail (by omega : 2 - 2 ≤ segLen 2 d r x)]
      simp only [show ((2 : ℕ) - 2) = 0 from rfl, Nat.sub_zero, Nat.zero_sub]
      rw [(first_return (by omega) hx hr).2]
      rw [shiftCol_tail (by omega : (2:ℕ) - 2 ≤ 0)]
      simp only [show ((2 : ℕ) - 2) = 0 from rfl, Nat.sub_zero]
      rw [show walkCol 2 d r ((x + r) % d) 0 = (x + r) % d from rfl]
    · have hs : 0 < A - 2 := by omega
      rw [shiftCol_tail (by unfold segLen; omega : A - 2 ≤ segLen A d r x)]
      rw [shiftCol_head (show 0 < A - 2 by omega)]
      have e1 : predRet d r ((x + r) % d) = x := predRet_ret' hx hr
      rw [e1]
      have e2 : segLen A d r x - (A - 2) + 0 = segLen A d r x - (A - 2) := by omega
      rw [e2]

/-- Entrywise inspection of segment specifications (corresponding to `w5_spec_lookup`): the
original-segment branch is `Cols.segSpecs_apply`; the shift-segment branch follows from the
cyclic shift of the specification word after the cut. -/
theorem shiftSpecs_get {A : ℕ} {big : Bool} {k : ℕ} (hA : 2 ≤ A)
    (hk : k < (segSpecs A big).length) :
    (shiftSpecs A big)[k]? =
      (segSpecs A big)[(k + ((segSpecs A big).length - (A - 2))) % (segSpecs A big).length]? := by
  have hL : (segSpecs A big).length = 2 * A - 1 + 2 * (if big then 1 else 0) :=
    segSpecs_length A hA big
  set L := (segSpecs A big).length with hLdef
  set m := L - (A - 2) with hmdef
  unfold shiftSpecs
  rw [← hLdef, ← hmdef]
  have hdrop : ((segSpecs A big).drop m).length = L - m := List.length_drop
  have htake_len : ((segSpecs A big).take m).length = m := by
    rw [List.length_take]; omega
  rcases lt_or_ge k ((segSpecs A big).drop m).length with hk1 | hk1
  · rw [List.getElem?_append_left hk1, List.getElem?_drop]
    have hkm : k + m < L := by omega
    rw [Nat.mod_eq_of_lt hkm, Nat.add_comm]
  · have hk1' : ((segSpecs A big).drop m).length ≤ k := by rw [hdrop]; omega
    have hk2 : k - ((segSpecs A big).drop m).length < m := by rw [hdrop]; omega
    rw [List.getElem?_append_right hk1', List.getElem?_take_of_lt hk2]
    have hmod : (k + m) % L = k - (L - m) := by
      have h1 : L ≤ k + m := by omega
      have h2 : k + m < 2 * L := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : k + m - L < L)]
      omega
    rw [hmod, hdrop]

theorem segLen_lower {A d r x : ℕ} : 2 * A - 1 ≤ segLen A d r x := by
  unfold segLen
  split_ifs <;> omega

theorem segLen_ge {A d r x k : ℕ} (hA : 2 ≤ A) (hk : k < A - 2) :
    3 ≤ segLen A d r x - (A - 2) + k ∧ segLen A d r x - (A - 2) + k ≠ 0 ∧ segLen A d r x - (A - 2) + k ≠ 1 := by
  have h1 := segLen_lower (A := A) (d := d) (r := r) (x := x)
  refine ⟨by omega, by omega, by omega⟩

theorem spec_lookup {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (specsW A d r shift x).length) :
    (specsW A d r shift x)[k]? = some (specAt A d r (colsW A d r shift x k)) := by
  have hlen := specsW_length (r := r) hA shift hx
  have hkL : k < segLen A d r x := by rwa [hlen] at hk
  cases shift with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, specsW, colsW] at hk ⊢
    exact segSpecs_apply hA hx hr hkL
  | true =>
    simp only [↓reduceIte, specsW, colsW] at hk ⊢
    have hd : 0 < d := by omega
    have hprim : predRet d r x < d := predRet_lt hd
    set L := (segSpecs A (decide (d ≤ x + r))).length with hLdef
    have hL : L = segLen A d r x := by
      rw [hLdef, segSpecs_length A hA]
      unfold segLen
      by_cases h : d ≤ x + r <;> simp [h]
    have hLpos : 0 < L := by rw [hL]; unfold segLen; omega
    by_cases hkt : k < A - 2
    · -- head part: shiftCol from pred segment tail
      have hidx : (k + (L - (A - 2))) % L = L - (A - 2) + k := by
        rw [Nat.add_comm k (L - (A - 2))]
        apply Nat.mod_eq_of_lt
        rw [← hL] at hkL
        rw [hLdef, segSpecs_length A hA] at hkL ⊢
        split at hkL <;> split <;> omega
      rw [shiftSpecs_get hA (by rw [← hLdef, hL]; exact hkL), hidx]
      rw [shiftCol_head hkt]
      have hidx' : segLen A d r (predRet d r x) - (A - 2) + k
          < segLen A d r (predRet d r x) := by
        unfold segLen; omega
      have h1 := segSpecs_apply hA hprim hr hidx'
      have h2 : (segSpecs A (decide (d ≤ predRet d r x + r)))[segLen A d r (predRet d r x) - (A - 2) + k]?
          = (segSpecs A (decide (d ≤ x + r)))[segLen A d r x - (A - 2) + k]? := by
        have hL' : segLen A d r (predRet d r x)
            = 2 * A - 1 + 2 * (if decide (d ≤ predRet d r x + r) then 1 else 0) := by
          unfold segLen
          by_cases h : d ≤ predRet d r x + r <;> simp [h]
        have hLx : segLen A d r x
            = 2 * A - 1 + 2 * (if decide (d ≤ x + r) then 1 else 0) := by
          unfold segLen
          by_cases h : d ≤ x + r <;> simp [h]
        rw [segSpecs_get hA (by by_cases h : d ≤ predRet d r x + r <;> simp [h] <;> unfold segLen <;> simp [h] <;> omega),
          segSpecs_get hA (by by_cases h : d ≤ x + r <;> simp [h] <;> unfold segLen <;> simp [h] <;> omega)]
        have e1 : (if decide (d ≤ x + r) then (1 : ℕ) else 0)
            = (if d ≤ x + r then 1 else 0) := by by_cases h : d ≤ x + r <;> simp [h]
        have e2 : (if decide (d ≤ predRet d r x + r) then (1 : ℕ) else 0)
            = (if d ≤ predRet d r x + r then 1 else 0) := by
          by_cases h : d ≤ predRet d r x + r <;> simp [h]
        rw [e1, e2]
        have hpar : Even (segLen A d r x - (A - 2) + k - (2 + 2 * (if d ≤ x + r then 1 else 0)))
            ↔ Even (segLen A d r (predRet d r x) - (A - 2) + k
              - (2 + 2 * (if d ≤ predRet d r x + r then 1 else 0))) := by
          have hLx2 : segLen A d r x = 2 * A - 1 + 2 * (if d ≤ x + r then 1 else 0) := rfl
          have hLp2 : segLen A d r (predRet d r x)
              = 2 * A - 1 + 2 * (if d ≤ predRet d r x + r then 1 else 0) := rfl
          rw [hLx2, hLp2]
          split_ifs <;> constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨m, by omega⟩
        have hgep := segLen_ge (d := d) (r := r) (x := predRet d r x) hA hkt
        have hgex := segLen_ge (d := d) (r := r) (x := x) hA hkt
        by_cases hp : Even (segLen A d r x - (A - 2) + k - (2 + 2 * (if d ≤ x + r then 1 else 0)))
        · clear hLdef hLpos hlen hL' hLx e1 e2
          have hp2 := hpar.mp hp
          simp only [hp, hp2, ↓reduceIte, specD, specE, specU, specV,
            show ¬ (segLen A d r (predRet d r x) - (A - 2) + k = 0) by intro hh; unfold segLen at hh; split_ifs at hh <;> omega,
            show ¬ (segLen A d r (predRet d r x) - (A - 2) + k = 1) by intro hh; unfold segLen at hh; split_ifs at hh <;> omega,
            show ¬ (decide (d ≤ predRet d r x + r) = true ∧ segLen A d r (predRet d r x) - (A - 2) + k = 2) by
              rintro ⟨-, hh⟩
              have hge : 3 ≤ segLen A d r (predRet d r x) - (A - 2) + k := by unfold segLen; split_ifs <;> omega
              omega,
            show ¬ (decide (d ≤ predRet d r x + r) = true ∧ segLen A d r (predRet d r x) - (A - 2) + k = 3) by
              rintro ⟨hdec, hh⟩
              have hb : d ≤ predRet d r x + r := of_decide_eq_true hdec
              have hL2 : segLen A d r (predRet d r x) = 2 * A + 1 := by
                unfold segLen; rw [if_pos hb]; omega
              exact absurd hh (by
                intro hh2
                rw [hL2] at hh2
                have e : 2 * A + 1 - (A - 2) + k = A + 3 + k := by omega
                rw [e] at hh2
                omega),
                        show ¬ (segLen A d r x - (A - 2) + k = 0) by intro hh; unfold segLen at hh; split_ifs at hh <;> omega,
            show ¬ (segLen A d r x - (A - 2) + k = 1) by intro hh; unfold segLen at hh; split_ifs at hh <;> omega,
            show ¬ (decide (d ≤ x + r) = true ∧ segLen A d r x - (A - 2) + k = 2) by
              rintro ⟨-, hh⟩
              have hge : 3 ≤ segLen A d r x - (A - 2) + k := by unfold segLen; split_ifs <;> omega
              omega,
            show ¬ (decide (d ≤ x + r) = true ∧ segLen A d r x - (A - 2) + k = 3) by
              rintro ⟨hdec, hh⟩
              have hb : d ≤ x + r := of_decide_eq_true hdec
              have hL2 : segLen A d r x = 2 * A + 1 := by
                unfold segLen; rw [if_pos hb]; omega
              exact absurd hh (by
                intro hh2
                rw [hL2] at hh2
                have e : 2 * A + 1 - (A - 2) + k = A + 3 + k := by omega
                rw [e] at hh2
                omega),
            ]
          split_ifs <;> rfl
        · clear hLdef hLpos hlen hL' hLx e1 e2
          have hnp : ¬ Even (segLen A d r (predRet d r x) - (A - 2) + k - (2 + 2 * (if d ≤ predRet d r x + r then 1 else 0))) :=
            fun hh => hp (hpar.mpr hh)
          have hb1 : d ≤ predRet d r x + r → 5 ≤ segLen A d r (predRet d r x) - (A - 2) + k := by
            intro hb
            have h1 : 2 * A + 1 ≤ segLen A d r (predRet d r x) := by
              unfold segLen
              by_cases hb2 : d ≤ predRet d r x + r
              · rw [if_pos hb2]; omega
              · exact absurd hb hb2
            omega
          have hb2 : d ≤ x + r → 5 ≤ segLen A d r x - (A - 2) + k := by
            intro hb
            have h1 : 2 * A + 1 ≤ segLen A d r x := by
              unfold segLen
              by_cases hb2 : d ≤ x + r
              · rw [if_pos hb2]; omega
              · exact absurd hb hb2
            omega
          simp only [hnp, hp, ↓reduceIte, specD, specE, specU, specV,
            hgep.2.1, hgep.2.2, hgex.2.1, hgex.2.2,
            show ¬ (decide (d ≤ predRet d r x + r) = true ∧ segLen A d r (predRet d r x) - (A - 2) + k = 2) by
              rintro ⟨-, hh⟩; omega,
            show ¬ (decide (d ≤ predRet d r x + r) = true ∧ segLen A d r (predRet d r x) - (A - 2) + k = 3) by
              rintro ⟨hdec, hh⟩; have hb := of_decide_eq_true hdec; have := hb1 hb; omega,
            show ¬ (decide (d ≤ x + r) = true ∧ segLen A d r x - (A - 2) + k = 2) by
              rintro ⟨-, hh⟩; omega,
            show ¬ (decide (d ≤ x + r) = true ∧ segLen A d r x - (A - 2) + k = 3) by
              rintro ⟨hdec, hh⟩; have hb := of_decide_eq_true hdec; have := hb2 hb; omega,
            show ¬ (segLen A d r (predRet d r x) - (A - 2) + k = (2 * A - 1 + 2 * (if d ≤ predRet d r x + r then 1 else 0)) - 1) by
              intro hh
              have hseg : segLen A d r (predRet d r x)
                  = 2 * A - 1 + 2 * (if d ≤ predRet d r x + r then (1 : ℕ) else 0) := rfl
              rw [hseg] at hh
              exact hnp ⟨A - 2, by rw [hseg]; split_ifs at hh <;> split_ifs <;> omega⟩,
            show ¬ (segLen A d r x - (A - 2) + k = (2 * A - 1 + 2 * (if d ≤ x + r then 1 else 0)) - 1) by
              intro hh
              have hseg : segLen A d r x
                  = 2 * A - 1 + 2 * (if d ≤ x + r then (1 : ℕ) else 0) := rfl
              rw [hseg] at hh
              exact hp ⟨A - 2, by rw [hseg]; split_ifs at hh <;> split_ifs <;> omega⟩]
      rw [hL]
      rw [← h2]
      exact h1
    · -- tail part: shiftCol from x segment
      have hidx : (k + (L - (A - 2))) % L = k - (A - 2) := by
        have h1 : L ≤ k + (L - (A - 2)) := by omega
        have h2 : k + (L - (A - 2)) < 2 * L := by
          rw [hL]; omega
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : k + (L - (A - 2)) - L < L)]
        omega
      have hlenx : (segSpecs A (decide (d ≤ x + r))).length = segLen A d r x := by
        rw [segSpecs_length A hA]; unfold segLen
        by_cases h : d ≤ x + r <;> simp [h]
      have hshift_hk : k < (segSpecs A (decide (d ≤ x + r))).length := by
        rw [hlenx]; exact hkL
      rw [shiftSpecs_get hA hshift_hk, hidx, shiftCol_tail (by omega : A - 2 ≤ k)]
      exact segSpecs_apply hA hx hr (by omega)

/-- Stepping in the original segment (corresponding to `w5Col_step`, parameter-independent). -/
theorem col_stepW (A d r x k : ℕ) :
    walkCol A d r x (k + 1) = (walkCol A d r x k + aA A d r) % hgtA A d r :=
  walkCol_succ A d r x k

/-- Stepping in a shift segment (corresponding to `w5Cut_step`): the `k≥1` branch follows
directly from the definition of `Cols.shiftCol`; the `k=0` branch is the consistency of `T` at
the module boundary. -/
theorem cut_stepW {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d) (hk : 1 ≤ k) :
    shiftCol A d r x (k + 1) = (shiftCol A d r x k + aA A d r) % hgtA A d r := by
  by_cases hkt : A - 2 ≤ k
  · rw [shiftCol_tail hkt, shiftCol_tail (by omega : A - 2 ≤ k + 1)]
    have e : k + 1 - (A - 2) = (k - (A - 2)) + 1 := by omega
    rw [e, walkCol_succ]
  · by_cases hkt1 : k + 1 < A - 2
    · rw [shiftCol_head (by omega : k + 1 < A - 2), shiftCol_head (by omega : k < A - 2)]
      have e : segLen A d r (predRet d r x) - (A - 2) + (k + 1)
          = (segLen A d r (predRet d r x) - (A - 2) + k) + 1 := by omega
      rw [e, walkCol_succ]
    · have hkb : k + 1 = A - 2 := by omega
      have hA4 : 4 ≤ A := by omega
      rw [shiftCol_tail (by omega : A - 2 ≤ k + 1)]
      have e0 : k + 1 - (A - 2) = 0 := by omega
      rw [e0, show walkCol A d r x 0 = x from rfl]
      rw [shiftCol_head (by omega : k < A - 2)]
      have e1 : segLen A d r (predRet d r x) - (A - 2) + k + 1 = segLen A d r (predRet d r x) := by
        have hL : segLen A d r (predRet d r x) = 2 * A - 1 + 2 * (if d ≤ predRet d r x + r then 1 else 0) := rfl
        omega
      have hstep := walkCol_succ A d r (predRet d r x) (segLen A d r (predRet d r x) - (A - 2) + k)
      rw [e1] at hstep
      rw [← hstep]
      rw [(first_return hA (predRet_lt (by omega)) hr).2, predRet_ret hx hr]

/-- Column bound inside a segment (corresponding to `w5_col_lt`). -/
theorem col_ltW {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d)
    (hk : k < segLen A d r x) :
    walkCol A d r x k < hgtA A d r := by
  cases k with
  | zero => exact hxH'' hA hx
  | succ k =>
    exact @walkCol_lt A d r x (k + 1) hA (by omega) hx (k + 1) (show 0 < k + 1 by omega)

/-- Column bound inside a shift segment (corresponding to `w5_cut_lt`). -/
theorem cut_ltW {A d r x k : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d)
    (hk : k < segLen A d r x) :
    shiftCol A d r x k < hgtA A d r := by
  by_cases hkt : A - 2 ≤ k
  · rw [shiftCol_tail hkt]
    apply col_ltW hA hr hx
    unfold segLen at hk ⊢
    omega
  · rw [shiftCol_head (by omega : k < A - 2)]
    have hd : 0 < d := by omega
    have hy_lt : predRet d r x < d := predRet_lt hd
    have hidx_pos : 0 < segLen A d r (predRet d r x) - (A - 2) + k := by
      unfold segLen; omega
    exact @walkCol_lt A d r (predRet d r x) (segLen A d r (predRet d r x) - (A - 2) + k) hA hd hy_lt (segLen A d r (predRet d r x) - (A - 2) + k) hidx_pos

/-- Template summary (corresponding to `w5_template`): segment-end wrap, entrywise
specifications, and stepping, stated together. -/
theorem cut_stepW_zero {A d r x : ℕ} (hA : 2 ≤ A) (hr : r < d) (hx : x < d) :
    shiftCol A d r x 1 = (shiftCol A d r x 0 + aA A d r) % hgtA A d r := by
  by_cases hA2 : A = 2
  · subst hA2
    rw [shiftCol_tail (by omega : 2 - 2 ≤ 1), shiftCol_tail (by omega : 2 - 2 ≤ 0)]
    simp only [show ((2 : ℕ) - 2) = 0 from rfl, Nat.sub_zero]
    exact walkCol_succ 2 d r x 0
  by_cases hA3 : A = 3
  · subst hA3
    have hd : 0 < d := by omega
    have hprim : predRet d r x < d := predRet_lt hd
    rw [shiftCol_tail (by omega : 3 - 2 ≤ 1), shiftCol_head (by omega : 0 < 3 - 2)]
    have e0 : (1 : ℕ) - (3 - 2) = 0 := by omega
    rw [e0, show walkCol 3 d r x 0 = x from rfl]
    have hstep := walkCol_succ 3 d r (predRet d r x) (segLen 3 d r (predRet d r x) - (3 - 2) + 0)
    have e1 : segLen 3 d r (predRet d r x) - (3 - 2) + 0 + 1 = segLen 3 d r (predRet d r x) := by
      unfold segLen; omega
    rw [e1, (first_return (by omega) hprim hr).2, predRet_ret hx hr] at hstep
    rw [← hstep]
  · rw [shiftCol_head (by omega : 1 < A - 2), shiftCol_head (by omega : 0 < A - 2)]
    have e : segLen A d r (predRet d r x) - (A - 2) + 1
        = (segLen A d r (predRet d r x) - (A - 2) + 0) + 1 := by omega
    rw [e, walkCol_succ]
    simp

theorem templateW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (shift : Bool)
    {x : ℕ} (hx : x < d) :
    let f := colsW A d r shift x
    let ps := specsW A d r shift x
    f (segLen A d r x) = colsW A d r shift ((x + r) % d) 0 ∧
    ∀ k < ps.length, f k < hgtA A d r ∧ ps[k]? = some (specAt A d r (f k)) ∧
      f (k + 1) = (f k + aA A d r) % hgtA A d r := by
  intro f ps
  refine ⟨colsW_wrap hA hr hx shift, ?_⟩
  intro k hk
  have hkL : k < segLen A d r x := by
    have hlen2 := specsW_length (r := r) hA shift hx
    rwa [hlen2] at hk
  refine ⟨?_, spec_lookup hA hr hx shift hk, ?_⟩
  · cases shift with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, f, colsW]
      exact col_ltW hA hr hx hkL
    | true =>
      simp only [↓reduceIte, f, colsW]
      exact cut_ltW hA hr hx hkL
  · cases shift with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, f, colsW]
      exact walkCol_succ A d r x k
    | true =>
      simp only [↓reduceIte, f, colsW]
      by_cases hk0 : k = 0
      · subst hk0
        exact cut_stepW_zero hA hr hx
      · exact cut_stepW hA hr hx (by omega)

/-- Uniqueness of the return orbit (corresponding to `w5_orbit`, parameter-independent): when
`gcd(r,d)=1`, the map `k↦k*r%d` is a bijection on `[0,d)`. The source proof (injective implies
surjective on `Fin d`) transports verbatim. -/
theorem orbitW {A d r : ℕ} (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) {x : ℕ} (hx : x < d) :
    ∃! k : ℕ, k < d ∧ k * r % d = x := by
  have hd : 0 < d := by omega
  have hc' : Nat.gcd d r = 1 := by
    rw [Nat.gcd_comm]; exact hc.gcd_eq_one
  have hmodlt : ∀ k, k * r % d < d := fun k => Nat.mod_lt _ hd
  let g : Fin d → Fin d := fun k => ⟨k.val * r % d, hmodlt k.val⟩
  have hinj : Function.Injective g := by
    intro a b hab
    apply Fin.ext
    have hv : a.val * r % d = b.val * r % d := congrArg Fin.val hab
    have hmod : a.val * r ≡ b.val * r [MOD d] := by unfold Nat.ModEq; rw [hv]
    have h' := Nat.ModEq.cancel_right_of_coprime hc' hmod
    exact Nat.ModEq.eq_of_lt_of_lt h' a.isLt b.isLt
  have hsurj : Function.Surjective g := (Finite.injective_iff_surjective).mp hinj
  obtain ⟨k, hk⟩ := hsurj ⟨x, hx⟩
  have hkval : k.val * r % d = x := congrArg Fin.val hk
  refine ⟨k.val, ⟨k.isLt, hkval⟩, ?_⟩
  rintro m ⟨hm, hmeq⟩
  have hgm : g ⟨m, hm⟩ = g k := by
    apply Fin.ext; show m * r % d = k.val * r % d; rw [hmeq, hkval]
  exact congrArg Fin.val (hinj hgm)

/-- Carry decomposition (corresponding to `w5_carry`): `u+a = U+H*c` and `U+b = u+H*(1-c)`. -/
theorem carryW {A d r u : ℕ} (hA : 2 ≤ A) (hr : r < d) (hu : u < hgtA A d r) :
    let H := hgtA A d r
    let U := (u + aA A d r) % H
    let c := if bA A d r ≤ u then 1 else 0
    u + aA A d r = U + H * c ∧ U + bA A d r = u + H * (1 - c) ∧ c < 2 := by
  intro H U c
  have hH : H = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
  have hn : (u + aA A d r) % H = if bA A d r ≤ u then u - bA A d r else u + aA A d r := by
    have hlt : u < aA A d r + bA A d r := by omega
    rw [hH, nextW hlt]
  by_cases h : bA A d r ≤ u
  · have hc : c = 1 := by simp only [c, if_pos h]
    have hU : U = u - bA A d r := by
      show (u + aA A d r) % H = u - bA A d r
      rw [hn, if_pos h]
    rw [hc, hU]
    omega
  · have hc : c = 0 := by simp only [c, if_neg h]
    have hU : U = u + aA A d r := by
      show (u + aA A d r) % H = u + aA A d r
      rw [hn, if_neg h]
    rw [hc, hU]
    omega

/-- Layer-difference characterisation (the lemma `setup:layer`): for source layer `i`, target
layer `j` and direction `s`, the edge exists iff `s<2` and `i+c=j+s`. -/
theorem layerW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {u i j s : ℕ}
    (hu : u < hgtA A d r) :
    let H := hgtA A d r
    let p := specAt A d r u
    edgeArcW (aA A d r) (bA A d r) (u + H * i) ((u + aA A d r) % H + H * j) s ↔
      s < 2 ∧ i + p.2.2 = j + s := by
  intro H p
  have hH : 0 < H := by
    have hHr : H = (2 * A - 1) * d + 2 * r := rfl
    have h1 : 1 ≤ 2 * A - 1 := by omega
    have h2 : d ≤ (2 * A - 1) * d := by
      have := Nat.mul_le_mul_right d (show 1 ≤ 2 * A - 1 by omega)
      simpa using this
    omega
  obtain ⟨hc1, hc2, hc3⟩ := carryW hA hr hu
  have hp22 : p.2.2 = (if bA A d r ≤ u then 1 else 0) := rfl
  have hc1' : u + aA A d r = (u + aA A d r) % H + H * (if bA A d r ≤ u then 1 else 0) := hc1
  have hc2' : (u + aA A d r) % H + bA A d r = u + H * (1 - (if bA A d r ≤ u then 1 else 0)) := hc2
  set U := (u + aA A d r) % H
  set c := (if bA A d r ≤ u then 1 else 0)
  have hA2 : u + H * i + aA A d r = U + H * (i + c) := by
    calc u + H * i + aA A d r = (u + aA A d r) + H * i := by omega
      _ = (U + H * c) + H * i := by rw [hc1']
      _ = U + (H * c + H * i) := by rw [Nat.add_assoc]
      _ = U + H * (i + c) := by rw [Nat.mul_add, Nat.add_comm (H * c) (H * i)]
  have hB : U + H * j + bA A d r = u + H * ((1 - c) + j) := by
    calc U + H * j + bA A d r = (U + bA A d r) + H * j := by omega
      _ = (u + H * (1 - c)) + H * j := by rw [hc2']
      _ = u + (H * (1 - c) + H * j) := by rw [Nat.add_assoc]
      _ = u + H * ((1 - c) + j) := by rw [Nat.mul_add]
  unfold edgeArcW
  constructor
  · rintro (⟨rfl, e⟩ | ⟨rfl, e⟩)
    · refine ⟨by omega, ?_⟩
      rw [hA2] at e
      have h4 := Nat.mul_left_cancel hH (Nat.add_left_cancel e)
      omega
    · refine ⟨by omega, ?_⟩
      rw [hB] at e
      have h4 := Nat.mul_left_cancel hH (Nat.add_left_cancel e)
      omega
  · rintro ⟨hs, hi⟩
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have h : i + c = j := by omega
      rw [hA2, h]
    · right
      refine ⟨rfl, ?_⟩
      have h : (1 - c) + j = i := by omega
      rw [hB, h]

theorem walk_injW {A d r x y k l : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d)
    (hx : x < d) (hy : y < d)
    (hk : k < segLen A d r x) (hl : l < segLen A d r y)
    (he : walkCol A d r x k = walkCol A d r y l) : x = y ∧ k = l := by
  obtain ⟨hE, hO⟩ := walkCol_even_odd hA hx hr
  obtain ⟨hE', hO'⟩ := walkCol_even_odd hA hy hr
  have hd : 0 < d := by omega
  have hAd : A * d = (A - 1) * d + d := hAd'' A d hA
  have hHge : (A - 1) * d ≤ hgtA A d r := by
    have h1 := Nat.mul_le_mul_right d (show A - 1 ≤ 2 * A - 1 by omega)
    unfold hgtA
    omega
  have hsplit : (2 * A - 1) * d = A * d + (A - 1) * d := by
    conv_lhs => rw [show (2 * A - 1) = A + (A - 1) by omega]
    rw [Nat.add_mul]
  have hmodEq : ∀ {x y j m : ℕ}, x < d → y < d → x + m * d = y + j * d → x = y := by
    intro x y j m hx hy e
    have e1 : (x + m * d) % d = x % d := by
      rw [Nat.mul_comm m d, Nat.add_mul_mod_self_left]
    have e2 : (y + j * d) % d = y % d := by
      rw [Nat.mul_comm j d, Nat.add_mul_mod_self_left]
    exact Nat.ModEq.eq_of_lt_of_lt (by unfold Nat.ModEq; rw [← e1, ← e2, e]) hx hy
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hl0 : l = 0
    · subst hl0
      simp only [walkCol_zero] at he
      exact ⟨he, rfl⟩
    · have hge := (first_return hA hy hr).1 l (by omega) hl
      simp only [walkCol_zero] at he
      omega
  by_cases hl0 : l = 0
  · subst hl0
    have hge := (first_return hA hx hr).1 k (by omega) hk
    simp only [walkCol_zero] at he
    omega
  by_cases hke : Even k
  · obtain ⟨j, hjk⟩ := hke
    have hkj : k = 2 * j := by omega
    subst hkj
    have hj1 : 1 ≤ j := by omega
    have hjb : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
      unfold segLen at hk; omega
    have hjb2 : j * d ≤ (A - 1) * d + (x + r) := by
      by_cases hβ : d ≤ x + r
      · rw [if_pos hβ] at hjb
        have h1 := Nat.mul_le_mul_right d hjb
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · rw [if_neg hβ] at hjb
        have h1 := Nat.mul_le_mul_right d hjb
        simp only [Nat.add_zero] at h1; omega
    rw [hE j hj1 hjb] at he
    by_cases hle : Even l
    · obtain ⟨m, hlm⟩ := hle
      have hlj : l = 2 * m := by omega
      subst hlj
      have hm1 : 1 ≤ m := by omega
      have hmb : m ≤ A - 1 + (if d ≤ y + r then 1 else 0) := by
        unfold segLen at hl; omega
      have hmb2 : m * d ≤ (A - 1) * d + (y + r) := by
        by_cases hβ : d ≤ y + r
        · rw [if_pos hβ] at hmb
          have h1 := Nat.mul_le_mul_right d hmb
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        · rw [if_neg hβ] at hmb
          have h1 := Nat.mul_le_mul_right d hmb
          simp only [Nat.add_zero] at h1; omega
      rw [hE' m hm1 hmb] at he
      have e : x + m * d = y + j * d := by
        have hH2 : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
        rw [hH2, hsplit] at he
        omega
      have hxy : x = y := hmodEq hx hy e
      subst hxy
      have hjm : j * d = m * d := by omega
      have : j = m := Nat.mul_right_cancel hd hjm
      exact ⟨rfl, by omega⟩
    · obtain ⟨m, hlm⟩ : ∃ m, l = 2 * m + 1 := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hle
        exact ⟨m, by omega⟩
      subst hlm
      rw [hO' m (by omega : 2 * m + 1 ≤ segLen A d r y)] at he
      have hge : bA A d r ≤ hgtA A d r + x - j * d := by
        unfold bA hgtA
        omega
      have hlt : y + aA A d r - m * d < bA A d r := by
        unfold aA bA
        omega
      omega
  · obtain ⟨j, hjk⟩ : ∃ j, k = 2 * j + 1 := by
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
      exact ⟨j, by omega⟩
    subst hjk
    rw [hO j (by omega : 2 * j + 1 ≤ segLen A d r x)] at he
    have hjA : j ≤ A - 1 := by
      unfold segLen at hk
      split at hk <;> omega
    have hjbd : j * d ≤ x + aA A d r := by
      have h1 := Nat.mul_le_mul_right d hjA
      unfold aA
      omega
    by_cases hle : Even l
    · obtain ⟨m, hlm⟩ := hle
      have hlj : l = 2 * m := by omega
      subst hlj
      have hm1 : 1 ≤ m := by omega
      have hmb : m ≤ A - 1 + (if d ≤ y + r then 1 else 0) := by
        unfold segLen at hl; omega
      have hmb2 : m * d ≤ (A - 1) * d + (y + r) := by
        by_cases hβ : d ≤ y + r
        · rw [if_pos hβ] at hmb
          have h1 := Nat.mul_le_mul_right d hmb
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        · rw [if_neg hβ] at hmb
          have h1 := Nat.mul_le_mul_right d hmb
          simp only [Nat.add_zero] at h1; omega
      rw [hE' m hm1 hmb] at he
      have hge : bA A d r ≤ hgtA A d r + y - m * d := by
        unfold bA hgtA
        omega
      have hlt : x + aA A d r - j * d < bA A d r := by
        unfold aA bA
        omega
      omega
    · obtain ⟨m, hlm⟩ : ∃ m, l = 2 * m + 1 := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hle
        exact ⟨m, by omega⟩
      subst hlm
      rw [hO' m (by omega : 2 * m + 1 ≤ segLen A d r y)] at he
      have hmA : m ≤ A - 1 := by
        unfold segLen at hl
        split at hl <;> omega
      have hmbd : m * d ≤ y + aA A d r := by
        have h1 := Nat.mul_le_mul_right d hmA
        unfold aA
        omega
      have e : x + m * d = y + j * d := by omega
      have hxy : x = y := hmodEq hx hy e
      subst hxy
      have hjm : j * d = m * d := by omega
      have : j = m := Nat.mul_right_cancel hd hjm
      exact ⟨rfl, by omega⟩

/-- Injectivity of segment sources (corresponding to `w5_sources_inj`): distinct pairs `(x,k)`
give distinct columns. -/
theorem sources_injW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (shift : Bool)
    {x y k l : ℕ} (hx : x < d) (hy : y < d)
    (hk : k < (specsW A d r shift x).length) (hl : l < (specsW A d r shift y).length) :
    colsW A d r shift x k = colsW A d r shift y l → x = y ∧ k = l := by
  have hd : 0 < d := by omega
  have hkL : k < segLen A d r x := by
    rwa [specsW_length hA shift hx] at hk
  have hlL : l < segLen A d r y := by
    rwa [specsW_length hA shift hy] at hl
  intro he
  cases shift with
  | false =>
    simp only [colsW, Bool.false_eq_true, ↓reduceIte] at he
    exact walk_injW hA hp hr hx hy hkL hlL he
  | true =>
    simp only [colsW, ↓reduceIte] at he
    by_cases hkx : A - 2 ≤ k
    · by_cases hly : A - 2 ≤ l
      · rw [shiftCol_tail hkx, shiftCol_tail hly] at he
        obtain ⟨hxy, hkl⟩ := walk_injW hA hp hr hx hy (by omega) (by omega) he
        exact ⟨hxy, by omega⟩
      · rw [shiftCol_tail hkx, shiftCol_head (by omega : l < A - 2)] at he
        have hy' : predRet d r y < d := predRet_lt hd
        have hl' : segLen A d r (predRet d r y) - (A - 2) + l < segLen A d r (predRet d r y) := by
          have hL := segLen_lower (A := A) (d := d) (r := r) (x := predRet d r y)
          omega
        obtain ⟨h1, h2⟩ := walk_injW hA hp hr hx hy' (by omega) hl' he
        rw [← h1] at h2
        omega
    · by_cases hly : A - 2 ≤ l
      · rw [shiftCol_head (by omega : k < A - 2), shiftCol_tail hly] at he
        have hx' : predRet d r x < d := predRet_lt hd
        have hk' : segLen A d r (predRet d r x) - (A - 2) + k < segLen A d r (predRet d r x) := by
          have hL := segLen_lower (A := A) (d := d) (r := r) (x := predRet d r x)
          omega
        obtain ⟨h1, h2⟩ := walk_injW hA hp hr hx' hy hk' (by omega) he
        rw [h1] at h2
        omega
      · rw [shiftCol_head (by omega : k < A - 2), shiftCol_head (by omega : l < A - 2)] at he
        have hx' : predRet d r x < d := predRet_lt hd
        have hy' : predRet d r y < d := predRet_lt hd
        have hk' : segLen A d r (predRet d r x) - (A - 2) + k < segLen A d r (predRet d r x) := by
          have hL := segLen_lower (A := A) (d := d) (r := r) (x := predRet d r x)
          omega
        have hl' : segLen A d r (predRet d r y) - (A - 2) + l < segLen A d r (predRet d r y) := by
          have hL := segLen_lower (A := A) (d := d) (r := r) (x := predRet d r y)
          omega
        obtain ⟨h1, h2⟩ := walk_injW hA hp hr hx' hy' hk' hl' he
        have hxy : x = y := by
          have e1 := predRet_ret hx hr
          have e2 := predRet_ret hy hr
          rw [h1] at e1
          exact e1.symm.trans e2
        refine ⟨hxy, ?_⟩
        rw [h1] at h2
        omega

/-- Counting of segment sources (corresponding to `w5_sources_count`): `∑_x L(x) = H`. -/
theorem sources_countW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ∑ x ∈ Finset.range d, (specsW A d r shift x).length = hgtA A d r := by
  have hsplit : ∀ x ∈ Finset.range d,
      (specsW A d r shift x).length = (2 * A - 1) + (if d ≤ x + r then 2 else 0) := by
    intro x hx
    rw [specsW_length hA shift (Finset.mem_range.mp hx)]
    by_cases h : d ≤ x + r <;> simp [segLen, h]
  have hcongr : (Finset.sum (Finset.range d) fun x => (specsW A d r shift x).length)
      = Finset.sum (Finset.range d) fun x => ((2 * A - 1) + (if d ≤ x + r then 2 else 0)) :=
    Finset.sum_congr rfl hsplit
  rw [hcongr, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hfilter : (Finset.sum (Finset.range d) fun x => (if d ≤ x + r then 2 else 0))
      = 2 * ((Finset.range d).filter (fun x => d ≤ x + r)).card := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hfilter]
  have hcnt : ((Finset.range d).filter (fun x => d ≤ x + r)).card = r := by
    have heq : (Finset.range d).filter (fun x => d ≤ x + r) = Finset.Ico (d - r) d := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, hle⟩; exact ⟨by omega, hx⟩
      · rintro ⟨hlo, hhi⟩; exact ⟨hhi, by omega⟩
    rw [heq, Nat.card_Ico]
    omega
  rw [hcnt]
  unfold hgtA
  rw [Nat.mul_comm d (2 * A - 1)]

/-- Cardinality of segment sources (corresponding to `w5_sources_card`). -/
theorem sources_cardW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ((Finset.range d).sigma (fun x => Finset.range (specsW A d r shift x).length)).card
      = hgtA A d r := by
  simp only [Finset.card_sigma, Finset.card_range]
  exact sources_countW hA hp hr shift

/-- Existence and uniqueness of segment sources (corresponding to `w5_sources`): every column
belongs to exactly one segment, exactly once. -/
theorem sourcesW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (shift : Bool) {u : ℕ}
    (hu : u < hgtA A d r) :
    ∃! p : ℕ × ℕ, p.1 < d ∧ p.2 < (specsW A d r shift p.1).length ∧
      colsW A d r shift p.1 p.2 = u := by
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range d).sigma (fun x => Finset.range (specsW A d r shift x).length)
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun p => colsW A d r shift p.1 p.2
  have hS : S.card = hgtA A d r := sources_cardW hA hp hr shift
  have hφ_inj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p hpS q hqS he
    rw [Finset.mem_coe, Finset.mem_sigma] at hpS hqS
    have hp1 : p.1 < d := Finset.mem_range.mp hpS.1
    have hp2 : p.2 < (specsW A d r shift p.1).length := Finset.mem_range.mp hpS.2
    have hq1 : q.1 < d := Finset.mem_range.mp hqS.1
    have hq2 : q.2 < (specsW A d r shift q.1).length := Finset.mem_range.mp hqS.2
    have he' : colsW A d r shift p.1 p.2 = colsW A d r shift q.1 q.2 := he
    obtain ⟨h1, h2⟩ := sources_injW hA hp hr shift hp1 hq1 hp2 hq2 he'
    exact Sigma.ext h1 (heq_of_eq h2)
  have himg_sub : S.image φ ⊆ Finset.range (hgtA A d r) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨p, hpS, rfl⟩ := hv
    rw [Finset.mem_sigma] at hpS
    have hp1 : p.1 < d := Finset.mem_range.mp hpS.1
    have hp2 : p.2 < (specsW A d r shift p.1).length := Finset.mem_range.mp hpS.2
    rw [Finset.mem_range]
    show colsW A d r shift p.1 p.2 < _
    exact ((templateW hA hp hr shift hp1).2 p.2 hp2).1
  have himg_card : (S.image φ).card = hgtA A d r := by
    rw [Finset.card_image_of_injOn hφ_inj, hS]
  have himg_eq : S.image φ = Finset.range (hgtA A d r) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, Finset.card_range])
  have hu_mem : u ∈ S.image φ := by rw [himg_eq]; exact Finset.mem_range.mpr hu
  obtain ⟨p, hpS, hpv⟩ := Finset.mem_image.mp hu_mem
  rw [Finset.mem_sigma] at hpS
  have hp1 : p.1 < d := Finset.mem_range.mp hpS.1
  have hp2 : p.2 < (specsW A d r shift p.1).length := Finset.mem_range.mp hpS.2
  have hval : colsW A d r shift p.1 p.2 = u := hpv
  refine ⟨(p.1, p.2), ⟨hp1, hp2, hval⟩, ?_⟩
  rintro q ⟨hq1, hq2, hqv⟩
  let qs : (Σ _ : ℕ, ℕ) := ⟨q.1, q.2⟩
  let ps : (Σ _ : ℕ, ℕ) := ⟨p.1, p.2⟩
  have hqS : qs ∈ S :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq1, Finset.mem_range.mpr hq2⟩
  have hpS' : ps ∈ S :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp1, Finset.mem_range.mpr hp2⟩
  have hφq : φ qs = u := hqv
  have hφp : φ ps = u := hval
  have heq := hφ_inj (Finset.mem_coe.mpr hpS') (Finset.mem_coe.mpr hqS) (by rw [hφp, hφq])
  exact congrArg (fun a : Σ _ : ℕ, ℕ => (a.1, a.2)) heq.symm

/-- Out-degree count (corresponding to `w5Deg`). -/
noncomputable def degW {A d r : ℕ} (E : edgesW A d r) (u i : ℕ) : ℕ := by
  classical
  exact ((Finset.range 2).filter (useW (A := A) (d := d) (r := r) E u i)).card

/-- In-degree count (corresponding to `w5Incoming`). -/
noncomputable def incomingW {A d r : ℕ} (E : edgesW A d r) (u j : ℕ) : ℕ := by
  classical
  let p := specAt A d r u
  exact (((Finset.range p.1).product (Finset.range 2)).filter fun e =>
    useW (A := A) (d := d) (r := r) E u e.1 e.2 ∧ e.1 + p.2.2 = j + e.2).card

/-- Degree decomposition (corresponding to `w5_degree`): the vertex degree equals the in-degree
from the previous column plus the out-degree in the current column. The proof uses `orientW`,
`layerW`, and `heightW_count`. -/
theorem degreeW {A d r : ℕ} (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (E : edgesW A d r)
    (hE : E ⊆ (piGraph (aA A d r) (bA A d r) (nVert A d r)).edgeFinset)
    {u j : ℕ} (hu : u < hgtA A d r) (hj : j < (specAt A d r u).2.1)
    (v : Fin (nVert A d r))
    (hv : v.val = (u + aA A d r) % hgtA A d r + hgtA A d r * j) :
    (E.filter fun e => v ∈ e).card =
      incomingW (A := A) (d := d) (r := r) E u j +
      degW (A := A) (d := d) (r := r) E ((u + aA A d r) % hgtA A d r) j := by
  classical
  let H := hgtA A d r
  let U := (u + aA A d r) % H
  let p := specAt A d r u
  have hH : 0 < H := by
    have h1 : 1 ≤ 2 * A - 1 := by omega
    have h2 : d ≤ (2 * A - 1) * d := by
      have := Nat.mul_le_mul_right d h1
      simpa using this
    unfold H hgtA
    omega
  have ha0 : 0 < aA A d r := by unfold aA; omega
  have hb0 : 0 < bA A d r := by unfold bA; omega
  let arc := edgeArcW (aA A d r) (bA A d r)
  let I := (((Finset.range p.1).product (Finset.range 2)).filter fun e => useW (A := A) (d := d) (r := r) E u e.1 e.2 ∧ e.1 + p.2.2 = j + e.2)
  let O := (Finset.range 2).filter (useW (A := A) (d := d) (r := r) E U j)
  let R : (ℕ × ℕ) ⊕ ℕ → Sym2 (Fin (nVert A d r)) → Prop := fun t e =>
    ∃ w : Fin (nVert A d r), e = s(v,w) ∧ match t with
      | .inl z => w.val = u + H*z.1 ∧ arc w.val v.val z.2
      | .inr l => arc v.val w.val l
  have relcard : ∀ {α β : Type}, ∀ (AA : Finset α) (BB : Finset β) (R : α → β → Prop),
      (∀ a ∈ AA, ∃ b ∈ BB, R a b) → (∀ b ∈ BB, ∃ a ∈ AA, R a b) →
      (∀ a b c e, R a b → R c e → (a = c ↔ b = e)) → AA.card = BB.card := by
    intro α β AA BB R f g uniq
    choose F hF hR using f
    apply Finset.card_bij F hF
    · intro a ha c hc; exact (uniq _ _ _ _ (hR a ha) (hR c hc)).mpr
    · intro b hb
      obtain ⟨a, ha, h⟩ := g b hb
      exact ⟨a, ha, (uniq _ _ _ _ (hR a ha) h).mp rfl⟩
  symm
  change I.card + O.card = _
  rw [← Finset.card_disjSum]
  apply relcard _ _ R
  · intro t ht
    cases t with
    | inl z =>
      rw [Finset.inl_mem_disjSum, Finset.mem_filter] at ht
      replace ht := And.intro (Finset.mem_product.mp ht.1) ht.2
      obtain ⟨⟨_, hs⟩, ⟨b, hb, a, c, ha, hc, he⟩, hz⟩ := ht
      have h : arc a.val v.val z.2 := by
        rw [ha, hv]; exact (layerW hA hp hr hu).mpr ⟨Finset.mem_range.mp hs, hz⟩
      have ec : c = v := by
        apply Fin.ext; unfold arc edgeArcW at h; unfold edgeArcW at hb; omega
      subst c
      rw [Sym2.eq_swap] at he
      exact ⟨s(v,a), Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (.inl rfl)⟩, a, rfl, ha, h⟩
    | inr l =>
      rw [Finset.inr_mem_disjSum, Finset.mem_filter] at ht
      obtain ⟨_, b, hb, a, c, ha, hc, he⟩ := ht
      have ea : a = v := Fin.ext (ha.trans hv.symm)
      subst a
      exact ⟨s(v,c), Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (.inl rfl)⟩, c, rfl, by rw [ha, hc]; exact hb⟩
  · intro e he
    obtain ⟨he, hm⟩ := Finset.mem_filter.mp he
    have rep : ∃ w, e = s(v,w) := by
      obtain ⟨a,b,rfl,_⟩ := Leaper.piGraph_diff_of_mem (hE he)
      rcases Sym2.mem_iff.mp hm with h|h
      · exact ⟨b, by rw [h]⟩
      · exact ⟨a, by rw [h, Sym2.eq_swap]⟩
    obtain ⟨w,rfl⟩ := rep
    have adj := hE he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at adj
    obtain ⟨⟨b,l⟩, h, _⟩ := (orientW hA hp hr v w).mp adj
    cases b
    · change arc w.val v.val l at h
      have hm : (w.val+aA A d r)%H = (u+aA A d r)%H := by
        have eq : v.val%H = U := by rw [hv, Nat.add_mul_mod_self_left, Nat.mod_mod]
        change _ = U
        rcases h with ⟨_, h⟩|⟨_, h⟩
        · rw [h]; exact eq
        · have hH2 : H = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
          rw [show w.val+aA A d r = v.val+H by omega, Nat.add_mod_right]; exact eq
      have hm' : w.val%H = u%H := Nat.ModEq.add_right_cancel' (aA A d r) (show w.val+aA A d r ≡ u+aA A d r [MOD H] from hm)
      have hu' : w.val%H = u := hm'.trans (Nat.mod_eq_of_lt hu)
      let i := w.val/H
      have hw : w.val = u + H*i := by rw [← hu']; exact (Nat.mod_add_div _ _).symm
      have hi : i < p.1 := (heightW_count hA hu).mp (hw ▸ w.isLt)
      have hl := (layerW hA hp hr (i:=i) (j:=j) (s:=l) hu).mp (by rw [← hw, ← hv]; exact h)
      refine ⟨.inl (i,l), Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hl.1⟩, ?_, hl.2⟩), w, rfl, hw, h⟩
      exact ⟨v.val, by change arc (u+H*i) v.val l; rw [← hw]; exact h, w,v,hw,rfl,by rw [Sym2.eq_swap]; exact he⟩
    · change arc v.val w.val l at h
      have hl : l < 2 := by unfold arc edgeArcW at h; omega
      refine ⟨.inr l, Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, ?_⟩), w,rfl,h⟩
      exact ⟨w.val, by rw [← hv]; exact h, v,w,hv,rfl,he⟩
  · rintro a _ c _ ⟨w,rfl,hw⟩ ⟨z,rfl,hz⟩
    have eq : s(v,w) = s(v,z) ↔ w.val = z.val := by
      simp [Sym2.eq, Sym2.rel_iff', Fin.ext_iff]; omega
    rw [eq]
    have hH2 : H = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
    cases a <;> cases c <;> simp only [arc, edgeArcW, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hw hz ⊢
    · rename_i a c
      constructor
      · intro h; subst c; omega
      · intro h
        have hi : a.1 = c.1 := Nat.mul_left_cancel hH (Nat.add_left_cancel (hw.1.symm.trans (h.trans hz.1)))
        exact Prod.ext hi (by omega)
    · have hab : aA A d r < bA A d r := by
        have hAd := hAd'' A d hA
        unfold aA bA
        omega
      have ha0 : 0 < aA A d r := by unfold aA; omega
      simp only [reduceCtorEq, false_iff]
      obtain ⟨-, hw2⟩ := hw
      rcases hw2 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases hz with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
    · have hab : aA A d r < bA A d r := by
        have hAd := hAd'' A d hA
        unfold aA bA
        omega
      have ha0 : 0 < aA A d r := by unfold aA; omega
      simp only [reduceCtorEq, false_iff]
      obtain ⟨-, hz2⟩ := hz
      rcases hz2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases hw with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
    · omega

#print axioms orientW
#print axioms templateW
#print axioms layerW
#print axioms sourcesW
#print axioms degreeW
end ConjAW
