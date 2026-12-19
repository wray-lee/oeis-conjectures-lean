import Proofs.Conj3W_Model
import Proofs.Leaper_Bridge

namespace Leaper
open Finset

variable {d r : ℕ}
abbrev w3N (d r : ℕ) := 6*(3*d+r)-d
abbrev w3Edges (d r : ℕ) := Finset (Sym2 (Fin (w3N d r)))
def w3Arc (a b v w s : ℕ) := (s = 0 ∧ v+a = w) ∨ (s = 1 ∧ w+b = v)
def w3Has {d r : ℕ} (E : w3Edges d r) (v w : ℕ) :=
  ∃ i : Fin (w3N d r), ∃ j : Fin (w3N d r), i.val = v ∧ j.val = w ∧ s(i,j) ∈ E
def w3Use {d r : ℕ} (E : w3Edges d r) (u i s : ℕ) :=
  let v := u+(5*d+2*r)*i
  ∃ w, w3Arc (2*d+r) (3*d+r) v w s ∧ w3Has (d:=d) (r:=r) E v w

theorem w3_orient {d r : ℕ} (hp : 0 < r) (hr : r < d) (v w : Fin (w3N d r)) :
    (piGraph (2*d+r) (3*d+r) (w3N d r)).Adj v w ↔
    ∃! e : Bool × ℕ, if e.1 then w3Arc (2*d+r) (3*d+r) v.val w.val e.2
      else w3Arc (2*d+r) (3*d+r) w.val v.val e.2 := by
  have hpos : 0 < 2*d+r ∧ 0 < 3*d+r := ⟨by omega, by omega⟩
  have hne : 2*d+r ≠ 3*d+r := by omega
  have back : ∀ (bb : Bool) (ss : ℕ),
      (if bb then w3Arc (2*d+r) (3*d+r) v.val w.val ss
        else w3Arc (2*d+r) (3*d+r) w.val v.val ss) →
      v.val ≠ w.val ∧
      (v.val + (2*d+r) = w.val ∨ w.val + (2*d+r) = v.val ∨
        v.val + (3*d+r) = w.val ∨ w.val + (3*d+r) = v.val) := by
    intro bb ss he
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte, w3Arc] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inr (Or.inl e)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl e))⟩
    · simp only [↓reduceIte, w3Arc] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inl e⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr e))⟩
  constructor
  · intro h
    rw [piGraph_adj] at h
    obtain ⟨hvw, h1 | h1 | h1 | h1⟩ := h
    · refine ⟨(true, 0), by simp [w3Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
    · refine ⟨(false, 0), by simp [w3Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
      · simp only [↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(false, 1), by simp [w3Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
      · simp only [↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(true, 1), by simp [w3Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, w3Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
  · rintro ⟨⟨bb, ss⟩, he, _⟩
    rw [piGraph_adj]
    obtain ⟨hne', h4⟩ := back bb ss he
    exact ⟨Fin.val_ne_iff.mp hne', h4⟩


def w3SpecAt (d r u : ℕ) : w3Spec := (if u < 2*d then 4 else 3,
  if (u+(2*d+r))%(5*d+2*r) < 2*d then 4 else 3, if 3*d+r ≤ u then 1 else 0)
def w3Cols (shift : Bool) (d r x : ℕ) := if shift then w3Cut d r x else w3Col d r x
def w3Specs (shift : Bool) (d r x : ℕ) := (if shift then w3Shift else w3Steps) (decide (d ≤ x+r))

theorem w3Col_vals {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w3Col d r x 0 = x ∧
    w3Col d r x 1 = x + (2*d+r) ∧
    w3Col d r x 2 = x + (4*d+2*r) ∧
    w3Col d r x 3 = x + (d+r) ∧
    w3Col d r x 4 = x + (3*d+2*r) ∧
    w3Col d r x 5 = x + r ∧
    w3Col d r x 6 = x + (2*d+2*r) ∧
    w3Col d r x 7 = if x + r < d then x + (4*d+3*r) else x + r - d := by
  have hH : 0 < 5*d+2*r := by omega
  set f := w3Col d r x with hf
  have step : ∀ k, f (k+1) = (f k + (2*d+r)) % (5*d+2*r) := fun k => rfl
  have e0 : f 0 = x := rfl
  have e1 : f 1 = x + (2*d+r) := by
    rw [step 0, e0]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : f 2 = x + (4*d+2*r) := by
    rw [step 1, e1, show x + (2*d+r) + (2*d+r) = x + (4*d+2*r) by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have e3 : f 3 = x + (d+r) := by
    rw [step 2, e2, show x + (4*d+2*r) + (2*d+r) = (x + (d+r)) + (5*d+2*r) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have e4 : f 4 = x + (3*d+2*r) := by
    rw [step 3, e3, show x + (d+r) + (2*d+r) = x + (3*d+2*r) by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have e5 : f 5 = x + r := by
    rw [step 4, e4, show x + (3*d+2*r) + (2*d+r) = (x + r) + (5*d+2*r) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have e6 : f 6 = x + (2*d+2*r) := by
    rw [step 5, e5, show x + r + (2*d+r) = x + (2*d+2*r) by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have e7 : f 7 = if x + r < d then x + (4*d+3*r) else x + r - d := by
    rw [step 6, e6, show x + (2*d+2*r) + (2*d+r) = x + (4*d+3*r) by omega]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rename_i h
      rw [show x + (4*d+3*r) = (x + r - d) + (5*d+2*r) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩

theorem w3Cut_vals {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w3Cut d r x 0 = x + (3*d+r) ∧
    w3Cut d r x 1 = x ∧
    w3Cut d r x 2 = x + (2*d+r) ∧
    w3Cut d r x 3 = x + (4*d+2*r) ∧
    w3Cut d r x 4 = x + (d+r) ∧
    w3Cut d r x 5 = x + (3*d+2*r) ∧
    w3Cut d r x 6 = x + r ∧
    w3Cut d r x 7 = x + (2*d+2*r) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := w3Col_vals (d:=d) (r:=r) (x:=x) hr hx
  exact ⟨rfl, e0, e1, e2, e3, e4, e5, e6⟩



theorem w3_col7 {d r x : ℕ} (hr : r < d) (hx : x < d) (h : d ≤ x+r) :
    w3Col d r x 7 = w3Col d r ((x+r)%d) 0 := by
  obtain ⟨_,_,_,_,_,_,_,e7⟩ := w3Col_vals (x:=x) hr hx
  rw [e7]
  change (if x + r < d then x + (4*d+3*r) else x + r - d) = (x+r)%d
  rw [if_neg (by omega)]
  change x + r - d = (x + r) % d
  have h2 : x + r < 2*d := by omega
  exact (Nat.sub_eq_iff_eq_add (by omega)).mpr (by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)

theorem w3_col5 {d r x : ℕ} (hr : r < d) (hx : x < d) (h : x+r < d) :
    w3Col d r x 5 = (x+r)%d := by
  obtain ⟨_,_,_,_,_,e5,_,_⟩ := w3Col_vals (x:=x) hr hx
  change w3Col d r x 5 = (x+r)%d
  rw [e5, Nat.mod_eq_of_lt (by omega)]


theorem w3SpecAt_lt {d r y : ℕ} (hy : y < d) : w3SpecAt d r y = (4, 3, 0) := by
  have : (y + (2*d+r)) % (5*d+2*r) = y + (2*d+r) := Nat.mod_eq_of_lt (by omega)
  have h1 : y < 2*d := by omega
  simp [w3SpecAt, this, h1, show ¬(y + (2*d+r) < 2*d) by omega, show ¬(3*d+r ≤ y) by omega]

theorem w3SpecAt_mid {d r y : ℕ} (h1 : d ≤ y) (h2 : y < 2*d) : w3SpecAt d r y = (4, 3, 0) := by
  have hm : (y + (2*d+r)) % (5*d+2*r) = y + (2*d+r) := Nat.mod_eq_of_lt (by omega)
  have hlt : y < 2*d := h2
  simp [w3SpecAt, hm, hlt, show ¬(y + (2*d+r) < 2*d) by omega, show ¬(3*d+r ≤ y) by omega]

theorem w3_specAt_small {d r x : ℕ} (hr : r < d) (hx : x < d) (hs : x + r < d) :
    w3SpecAt d r (w3Col d r x 0) = (4, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 1) = (3, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 2) = (3, 4, 1) ∧
    w3SpecAt d r (w3Col d r x 3) = (4, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 4) = (3, 4, 1) ∧
    w3SpecAt d r (w3Col d r x 5) = (4, 3, 0) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := w3Col_vals (x:=x) hr hx
  have s1 : w3SpecAt d r (x + (2*d+r)) = (3,3,0) := by
    simp only [w3SpecAt, Nat.mod_eq_of_lt (by omega : x + (2*d+r) + (2*d+r) < 5*d+2*r)]
    simp [show ¬(x + (2*d+r) < 2*d) by omega, show ¬(x + (2*d+r) + (2*d+r) < 2*d) by omega,
      show ¬(3*d+r ≤ x + (2*d+r)) by omega]
  have s2 : w3SpecAt d r (x + (4*d+2*r)) = (3,4,1) := by
    rw [w3SpecAt]
    have hm : (x + (4*d+2*r) + (2*d+r)) % (5*d+2*r) = x+r+d := by
      rw [show x + (4*d+2*r) + (2*d+r) = (x+r+d) + (5*d+2*r) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp [show ¬(x + (4*d+2*r) < 2*d) by omega, show x+r+d < 2*d by omega,
      show 3*d+r ≤ x + (4*d+2*r) by omega]
  have s3 : w3SpecAt d r (x + (d+r)) = (4,3,0) := by
    simp only [w3SpecAt, Nat.mod_eq_of_lt (by omega : x + (d+r) + (2*d+r) < 5*d+2*r)]
    simp [show x + (d+r) < 2*d by omega, show ¬(x + (d+r) + (2*d+r) < 2*d) by omega,
      show ¬(3*d+r ≤ x + (d+r)) by omega]
  have s4 : w3SpecAt d r (x + (3*d+2*r)) = (3,4,1) := by
    rw [w3SpecAt]
    have hm : (x + (3*d+2*r) + (2*d+r)) % (5*d+2*r) = x+r := by
      rw [show x + (3*d+2*r) + (2*d+r) = (x+r) + (5*d+2*r) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp [show ¬(x + (3*d+2*r) < 2*d) by omega, show x+r < 2*d by omega,
      show 3*d+r ≤ x + (3*d+2*r) by omega]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [e0]; exact w3SpecAt_lt hx
  · rw [e1]; exact s1
  · rw [e2]; exact s2
  · rw [e3]; exact s3
  · rw [e4]; exact s4
  · rw [e5]; exact w3SpecAt_lt (by omega)

theorem w3_specAt_big {d r x : ℕ} (hr : r < d) (hx : x < d) (hb : d ≤ x + r) :
    w3SpecAt d r (w3Col d r x 0) = (4, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 1) = (3, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 2) = (3, 3, 1) ∧
    w3SpecAt d r (w3Col d r x 3) = (3, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 4) = (3, 4, 1) ∧
    w3SpecAt d r (w3Col d r x 5) = (4, 3, 0) ∧
    w3SpecAt d r (w3Col d r x 6) = (3, 4, 1) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := w3Col_vals (x:=x) hr hx
  have s1 : w3SpecAt d r (x + (2*d+r)) = (3,3,0) := by
    simp only [w3SpecAt, Nat.mod_eq_of_lt (by omega : x + (2*d+r) + (2*d+r) < 5*d+2*r)]
    simp [show ¬(x + (2*d+r) < 2*d) by omega, show ¬(x + (2*d+r) + (2*d+r) < 2*d) by omega,
      show ¬(3*d+r ≤ x + (2*d+r)) by omega]
  have s2 : w3SpecAt d r (x + (4*d+2*r)) = (3,3,1) := by
    rw [w3SpecAt]
    have hm : (x + (4*d+2*r) + (2*d+r)) % (5*d+2*r) = x+r+d := by
      rw [show x + (4*d+2*r) + (2*d+r) = (x+r+d) + (5*d+2*r) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp [show ¬(x + (4*d+2*r) < 2*d) by omega, show ¬(x+r+d < 2*d) by omega,
      show 3*d+r ≤ x + (4*d+2*r) by omega]
  have s3 : w3SpecAt d r (x + (d+r)) = (3,3,0) := by
    simp only [w3SpecAt, Nat.mod_eq_of_lt (by omega : x + (d+r) + (2*d+r) < 5*d+2*r)]
    simp [show ¬(x + (d+r) < 2*d) by omega, show ¬(x + (d+r) + (2*d+r) < 2*d) by omega,
      show ¬(3*d+r ≤ x + (d+r)) by omega]
  have s4 : w3SpecAt d r (x + (3*d+2*r)) = (3,4,1) := by
    rw [w3SpecAt]
    have hm : (x + (3*d+2*r) + (2*d+r)) % (5*d+2*r) = x+r := by
      rw [show x + (3*d+2*r) + (2*d+r) = (x+r) + (5*d+2*r) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp [show ¬(x + (3*d+2*r) < 2*d) by omega, show x+r < 2*d by omega,
      show 3*d+r ≤ x + (3*d+2*r) by omega]
  have s6 : w3SpecAt d r (x + (2*d+2*r)) = (3,4,1) := by
    rw [w3SpecAt]
    have hm : (x + (2*d+2*r) + (2*d+r)) % (5*d+2*r) = x+r-d := by
      rw [show x + (2*d+2*r) + (2*d+r) = (x+r-d) + (5*d+2*r) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp [show ¬(x + (2*d+2*r) < 2*d) by omega, show x+r-d < 2*d by omega,
      show 3*d+r ≤ x + (2*d+2*r) by omega]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e0]; exact w3SpecAt_lt hx
  · rw [e1]; exact s1
  · rw [e2]; exact s2
  · rw [e3]; exact s3
  · rw [e4]; exact s4
  · rw [e5]; exact w3SpecAt_mid hb (by omega)
  · rw [e6]; exact s6


theorem w3_specs_len {d r x : ℕ} (shift : Bool) (hx : x < d) :
    (w3Specs shift d r x).length = if d ≤ x + r then 7 else 5 := by
  cases shift
  · change (w3Steps (decide (d ≤ x + r))).length = _
    by_cases h : d ≤ x + r <;> simp [w3Steps, h]
  · change (w3Shift (decide (d ≤ x + r))).length = _
    by_cases h : d ≤ x + r <;> simp [w3Shift, w3Steps, h]

theorem w3_cols_wrap {d r x : ℕ} (hr : r < d) (hx : x < d) (shift : Bool) :
    w3Cols shift d r x (if d ≤ x + r then 7 else 5) =
      w3Cols shift d r ((x+r)%d) 0 := by
  have hd : 0 < d := by omega
  have cv := w3Cut_vals (d:=d) (r:=r) (x:=x) hr hx
  by_cases h : d ≤ x + r
  · rw [if_pos h]
    have hm : (x+r)%d = x+r-d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    cases shift
    · change w3Col d r x 7 = w3Col d r ((x+r)%d) 0
      rw [w3_col7 hr hx h]
    · change w3Cut d r x 7 = w3Cut d r ((x+r)%d) 0
      rw [cv.2.2.2.2.2.2.2, w3Cut, hm]; change x + (2*d+2*r) = (x+r-d) + (3*d+r); omega
  · rw [if_neg h]
    have hs : x + r < d := by omega
    have hm : (x+r)%d = x+r := Nat.mod_eq_of_lt hs
    cases shift
    · change w3Col d r x 5 = w3Col d r ((x+r)%d) 0
      rw [w3_col5 hr hx hs]; rfl
    · change w3Cut d r x 5 = w3Cut d r ((x+r)%d) 0
      rw [cv.2.2.2.2.2.1, w3Cut, hm]; change x + (3*d+2*r) = (x+r) + (3*d+r); omega


theorem w3SpecAt_cut0 {d r x : ℕ} (hx : x < d) :
    w3SpecAt d r (x + (3*d+r)) = (3, 4, 1) := by
  have hm : (x + (3*d+r) + (2*d+r)) % (5*d+2*r) = x := by
    rw [show x + (3*d+r) + (2*d+r) = x + (5*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [w3SpecAt, hm, show ¬(x + (3*d+r) < 2*d) by omega, show x < 2*d by omega,
    show 3*d+r ≤ x + (3*d+r) by omega]

theorem w3Cut0_step {d r x : ℕ} (hx : x < 5*d+2*r) :
    (x + (3*d+r) + (2*d+r)) % (5*d+2*r) = w3Cut d r x 1 := by
  show (x + (3*d+r) + (2*d+r)) % (5*d+2*r) = x
  rw [show x + (3*d+r) + (2*d+r) = x + (5*d+2*r) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hx]


theorem w3Cut_col {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w3Cut d r x 1 = w3Col d r x 0 ∧ w3Cut d r x 2 = w3Col d r x 1 ∧
    w3Cut d r x 3 = w3Col d r x 2 ∧ w3Cut d r x 4 = w3Col d r x 3 ∧
    w3Cut d r x 5 = w3Col d r x 4 ∧ w3Cut d r x 6 = w3Col d r x 5 ∧
    w3Cut d r x 7 = w3Col d r x 6 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := w3Col_vals (x:=x) hr hx
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7⟩ := w3Cut_vals (x:=x) hr hx
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem w3Steps_true_nth :
    (w3Steps true)[0]? = some (4,3,0) ∧ (w3Steps true)[1]? = some (3,3,0) ∧
    (w3Steps true)[2]? = some (3,3,1) ∧ (w3Steps true)[3]? = some (3,3,0) ∧
    (w3Steps true)[4]? = some (3,4,1) ∧ (w3Steps true)[5]? = some (4,3,0) ∧
    (w3Steps true)[6]? = some (3,4,1) := by decide
theorem w3Steps_false_nth :
    (w3Steps false)[0]? = some (4,3,0) ∧ (w3Steps false)[1]? = some (3,3,0) ∧
    (w3Steps false)[2]? = some (3,4,1) ∧ (w3Steps false)[3]? = some (4,3,0) ∧
    (w3Steps false)[4]? = some (3,4,1) := by decide
theorem w3Shift_true_nth :
    (w3Shift true)[0]? = some (3,4,1) ∧ (w3Shift true)[1]? = some (4,3,0) ∧
    (w3Shift true)[2]? = some (3,3,0) ∧ (w3Shift true)[3]? = some (3,3,1) ∧
    (w3Shift true)[4]? = some (3,3,0) ∧ (w3Shift true)[5]? = some (3,4,1) ∧
    (w3Shift true)[6]? = some (4,3,0) := by decide
theorem w3Shift_false_nth :
    (w3Shift false)[0]? = some (3,4,1) ∧ (w3Shift false)[1]? = some (4,3,0) ∧
    (w3Shift false)[2]? = some (3,3,0) ∧ (w3Shift false)[3]? = some (3,4,1) ∧
    (w3Shift false)[4]? = some (4,3,0) := by decide

theorem w3_spec_lookup {d r x k : ℕ} (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (w3Specs shift d r x).length) :
    (w3Specs shift d r x)[k]? = some (w3SpecAt d r (w3Cols shift d r x k)) := by
  have ecol := w3Col_vals (x:=x) hr hx
  have ecut := w3Cut_vals (x:=x) hr hx
  have ccol := w3Cut_col hr hx
  by_cases h : d ≤ x + r
  · have hbig : decide (d ≤ x + r) = true := decide_eq_true h
    have sb := w3_specAt_big hr hx h
    have hk7 : k < 7 := by
      rw [w3_specs_len shift hx] at hk; rw [if_pos h] at hk; exact hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[0]? = _
        rw [hbig]; rw [w3Steps_true_nth.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte, ecol.1]; exact congrArg some (w3SpecAt_lt hx).symm
      · change (w3Shift (decide (d ≤ x + r)))[0]? = _
        rw [hbig]; rw [w3Shift_true_nth.1]; simp only [w3Cols, ↓reduceIte, ecut.1]; exact congrArg some (w3SpecAt_cut0 hx).symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[1]? = _
        rw [hbig]; rw [w3Steps_true_nth.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some sb.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[1]? = _
        rw [hbig]; rw [w3Shift_true_nth.2.1]; simp only [w3Cols, ↓reduceIte, ecut.2.1]; exact congrArg some (w3SpecAt_lt hx).symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[2]? = _
        rw [hbig]; rw [w3Steps_true_nth.2.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some sb.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[2]? = _
        rw [hbig]; rw [w3Shift_true_nth.2.2.1]; simp only [w3Cols, ↓reduceIte, ccol.1]; exact congrArg some sb.2.1.symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[3]? = _
        rw [hbig]; rw [w3Steps_true_nth.2.2.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some sb.2.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[3]? = _
        rw [hbig]; rw [w3Shift_true_nth.2.2.2.1]; simp only [w3Cols, ↓reduceIte, ccol.2.1]; exact congrArg some sb.2.2.1.symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[4]? = _
        rw [hbig]; rw [w3Steps_true_nth.2.2.2.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some sb.2.2.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[4]? = _
        rw [hbig]; rw [w3Shift_true_nth.2.2.2.2.1]; simp only [w3Cols, ↓reduceIte, ccol.2.2.1]; exact congrArg some sb.2.2.2.1.symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[5]? = _
        rw [hbig]; rw [w3Steps_true_nth.2.2.2.2.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some sb.2.2.2.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[5]? = _
        rw [hbig]; rw [w3Shift_true_nth.2.2.2.2.2.1]; simp only [w3Cols, ↓reduceIte, ccol.2.2.2.1]; exact congrArg some sb.2.2.2.2.1.symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[6]? = _
        rw [hbig]; rw [w3Steps_true_nth.2.2.2.2.2.2]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some sb.2.2.2.2.2.2.symm
      · change (w3Shift (decide (d ≤ x + r)))[6]? = _
        rw [hbig]; rw [w3Shift_true_nth.2.2.2.2.2.2]; simp only [w3Cols, ↓reduceIte, ccol.2.2.2.2.1]; exact congrArg some sb.2.2.2.2.2.1.symm
  · have hsm : ¬ d ≤ x + r := h
    have hsmall : decide (d ≤ x + r) = false := decide_eq_false hsm
    have ss := w3_specAt_small hr hx (by omega)
    have hk5 : k < 5 := by
      rw [w3_specs_len shift hx] at hk; rw [if_neg hsm] at hk; exact hk
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[0]? = _
        rw [hsmall]; rw [w3Steps_false_nth.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte, ecol.1]; exact congrArg some (w3SpecAt_lt hx).symm
      · change (w3Shift (decide (d ≤ x + r)))[0]? = _
        rw [hsmall]; rw [w3Shift_false_nth.1]; simp only [w3Cols, ↓reduceIte, ecut.1]; exact congrArg some (w3SpecAt_cut0 hx).symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[1]? = _
        rw [hsmall]; rw [w3Steps_false_nth.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some ss.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[1]? = _
        rw [hsmall]; rw [w3Shift_false_nth.2.1]; simp only [w3Cols, ↓reduceIte, ecut.2.1]; exact congrArg some (w3SpecAt_lt hx).symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[2]? = _
        rw [hsmall]; rw [w3Steps_false_nth.2.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some ss.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[2]? = _
        rw [hsmall]; rw [w3Shift_false_nth.2.2.1]; simp only [w3Cols, ↓reduceIte, ccol.1]; exact congrArg some ss.2.1.symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[3]? = _
        rw [hsmall]; rw [w3Steps_false_nth.2.2.2.1]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some ss.2.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[3]? = _
        rw [hsmall]; rw [w3Shift_false_nth.2.2.2.1]; simp only [w3Cols, ↓reduceIte, ccol.2.1]; exact congrArg some ss.2.2.1.symm
    · cases shift
      · change (w3Steps (decide (d ≤ x + r)))[4]? = _
        rw [hsmall]; rw [w3Steps_false_nth.2.2.2.2]; simp only [w3Cols, Bool.false_eq_true, ↓reduceIte]; exact congrArg some ss.2.2.2.2.1.symm
      · change (w3Shift (decide (d ≤ x + r)))[4]? = _
        rw [hsmall]; rw [w3Shift_false_nth.2.2.2.2]; simp only [w3Cols, ↓reduceIte, ccol.2.2.1]; exact congrArg some ss.2.2.2.1.symm


theorem w3Col_step (d r x k : ℕ) :
    w3Col d r x (k+1) = (w3Col d r x k + (2*d+r)) % (5*d+2*r) := rfl

theorem w3Cut_step {d r x k : ℕ} (hk : 1 ≤ k) :
    w3Cut d r x (k+1) = (w3Cut d r x k + (2*d+r)) % (5*d+2*r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases k with
  | zero =>
    show w3Col d r x 1 = _
    unfold w3Col
    congr 1
  | succ k => rfl

theorem w3_col_lt {d r x k : ℕ} (hr : r < d) (hx : x < d) (hk : k < (if d ≤ x + r then 7 else 5)) :
    w3Col d r x k < 5*d+2*r := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := w3Col_vals (x:=x) hr hx
  by_cases h : d ≤ x + r
  · rw [if_pos h] at hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    · rw [e0]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e3]; omega
    · rw [e4]; omega
    · rw [e5]; omega
    · rw [e6]; omega
  · rw [if_neg h] at hk
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · rw [e0]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e3]; omega
    · rw [e4]; omega

theorem w3_cut_lt {d r x k : ℕ} (hr : r < d) (hx : x < d) (hk : k < (if d ≤ x + r then 7 else 5)) :
    w3Cut d r x k < 5*d+2*r := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := w3Cut_vals (x:=x) hr hx
  by_cases h : d ≤ x + r
  · rw [if_pos h] at hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals omega
  · rw [if_neg h] at hk
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals omega

theorem w3_template {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) {x : ℕ} (hx : x < d) :
    let f := w3Cols shift d r x
    let ps := w3Specs shift d r x
    f ps.length = w3Cols shift d r ((x+r)%d) 0 ∧
    ∀ k < ps.length, f k < 5*d+2*r ∧ ps[k]? = some (w3SpecAt d r (f k)) ∧
      f (k+1) = (f k+(2*d+r))%(5*d+2*r) := by
  intro f ps
  refine ⟨?_, ?_⟩
  · simp only [f, ps]; rw [w3_specs_len shift hx]
    exact w3_cols_wrap hr hx shift
  · intro k hk
    refine ⟨?_, w3_spec_lookup hr hx shift hk, ?_⟩
    · have hk' : k < if d ≤ x + r then 7 else 5 := by rw [← w3_specs_len shift hx]; exact hk
      cases shift
      · exact w3_col_lt hr hx hk'
      · exact w3_cut_lt hr hx hk'
    · rcases (by omega : k = 0 ∨ 1 ≤ k) with hk0 | hk1
      · subst hk0
        cases shift
        · exact w3Col_step d r x 0
        · exact (w3Cut0_step (x:=x) (show x < 5*d+2*r by omega)).symm
      · cases shift
        · exact w3Col_step d r x k
        · exact w3Cut_step hk1


theorem w3_orbit {d r : ℕ} (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) {x : ℕ} (hx : x < d) :
    ∃! k : ℕ, k < d ∧ k*r%d = x := by
  have hd : 0 < d := by omega
  have hc' : Nat.gcd d r = 1 := by
    rw [Nat.gcd_comm]; exact hc.gcd_eq_one
  have hmodlt : ∀ k, k*r % d < d := fun k => Nat.mod_lt _ hd
  let g : Fin d → Fin d := fun k => ⟨k.val*r % d, hmodlt k.val⟩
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


theorem w3_carry {d r u : ℕ} (hu : u < 5*d+2*r) :
    let H := 5*d+2*r
    let U := (u+(2*d+r))%H
    let c := if 3*d+r ≤ u then 1 else 0
    u + (2*d+r) = U + H*c ∧ U + (3*d+r) = u + H*(1-c) ∧ c < 2 := by
  intro H U c
  have hn : (u + (2*d+r)) % (5*d+2*r) = if 3*d+r ≤ u then u - (3*d+r) else u + (2*d+r) := by
    have := w3_next (a:=2*d+r) (b:=3*d+r) (u:=u) (by omega : u < (2*d+r)+(3*d+r))
    rw [show (2*d+r)+(3*d+r) = 5*d+2*r by omega] at this
    exact this
  have hH : 5*d+2*r = H := rfl
  by_cases h : 3*d+r ≤ u
  · have hc : c = 1 := by simp only [c, if_pos h]
    have hU : U = u - (3*d+r) := by
      show (u + (2*d+r)) % H = u - (3*d+r)
      rw [show H = 5*d+2*r from rfl, hn, if_pos h]
    rw [hc, hU]; omega
  · have hc : c = 0 := by simp only [c, if_neg h]
    have hU : U = u + (2*d+r) := by
      show (u + (2*d+r)) % H = u + (2*d+r)
      rw [show H = 5*d+2*r from rfl, hn, if_neg h]
    have : ¬ 3*d+r ≤ u := h
    rw [hc, hU]; omega

theorem w3_layer {d r : ℕ} (hp : 0 < r) (hr : r < d) {u i j s : ℕ} (hu : u < 5*d+2*r) :
    let H := 5*d+2*r
    let p := w3SpecAt d r u
    w3Arc (2*d+r) (3*d+r) (u+H*i) ((u+(2*d+r))%H+H*j) s ↔
      s < 2 ∧ i+p.2.2 = j+s := by
  intro H p
  have hH : 0 < H := by omega
  obtain ⟨hc1, hc2, hc3⟩ := w3_carry (d:=d) (r:=r) (u:=u) hu
  have hp22 : p.2.2 = (if 3*d+r ≤ u then 1 else 0) := rfl
  have hc1' : u + (2*d+r) = (u+(2*d+r))%H + H*(if 3*d+r ≤ u then 1 else 0) := hc1
  have hc2' : (u+(2*d+r))%H + (3*d+r) = u + H*(1 - (if 3*d+r ≤ u then 1 else 0)) := hc2
  set U := (u+(2*d+r))%H
  set c := (if 3*d+r ≤ u then 1 else 0)
  have hA : u + H*i + (2*d+r) = U + H*(i + c) := by
    calc u + H*i + (2*d+r) = (u + (2*d+r)) + H*i := by omega
      _ = (U + H*c) + H*i := by rw [hc1']
      _ = U + (H*c + H*i) := by rw [Nat.add_assoc]
      _ = U + H*(i + c) := by rw [Nat.mul_add, Nat.add_comm (H*c) (H*i)]
  have hB : U + H*j + (3*d+r) = u + H*((1-c) + j) := by
    calc U + H*j + (3*d+r) = (U + (3*d+r)) + H*j := by omega
      _ = (u + H*(1-c)) + H*j := by rw [hc2']
      _ = u + (H*(1-c) + H*j) := by rw [Nat.add_assoc]
      _ = u + H*((1-c) + j) := by rw [Nat.mul_add]
  unfold w3Arc
  constructor
  · rintro (⟨rfl, e⟩ | ⟨rfl, e⟩)
    · refine ⟨by omega, ?_⟩
      rw [hA] at e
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
      rw [hA, h]
    · right
      refine ⟨rfl, ?_⟩
      have h : (1-c) + j = i := by omega
      rw [hB, h]


/-- 列内各格的偏移量（shift 假为 w3Col，真为 w3Cut）。 -/
def w3Off (d r : ℕ) (shift : Bool) (k : ℕ) : ℕ :=
  if shift then
    match k with
    | 0 => 3*d+r | 1 => 0 | 2 => 2*d+r | 3 => 4*d+2*r
    | 4 => d+r | 5 => 3*d+2*r | _ => r
  else
    match k with
    | 0 => 0 | 1 => 2*d+r | 2 => 4*d+2*r | 3 => d+r
    | 4 => 3*d+2*r | 5 => r | _ => 2*d+2*r

theorem w3_cols_val {d r x k : ℕ} (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (w3Specs shift d r x).length) :
    w3Cols shift d r x k = x + w3Off d r shift k := by
  have hlen : (w3Specs shift d r x).length = if d ≤ x + r then 7 else 5 := w3_specs_len shift hx
  rw [hlen] at hk
  have hcol := w3Col_vals (x:=x) hr hx
  have hcut := w3Cut_vals (x:=x) hr hx
  cases shift
  · -- w3Col
    by_cases h : d ≤ x + r
    · rw [if_pos h] at hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      · simp [w3Cols, w3Off, hcol.1]
      · simp [w3Cols, w3Off, hcol.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.2.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.2.2.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.2.2.2.2.1]
    · rw [if_neg h] at hk
      obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      · simp [w3Cols, w3Off, hcol.1]
      · simp [w3Cols, w3Off, hcol.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.2.1]
      · simp [w3Cols, w3Off, hcol.2.2.2.2.1]
  · -- w3Cut
    by_cases h : d ≤ x + r
    · rw [if_pos h] at hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      · simp [w3Cols, w3Off, hcut.1]
      · simp [w3Cols, w3Off, hcut.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.2.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.2.2.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.2.2.2.2.1]
    · rw [if_neg h] at hk
      obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      · simp [w3Cols, w3Off, hcut.1]
      · simp [w3Cols, w3Off, hcut.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.2.1]
      · simp [w3Cols, w3Off, hcut.2.2.2.2.1]


theorem w3_sources_inj {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool)
    {x y k l : ℕ} (hx : x < d) (hy : y < d)
    (hk : k < (w3Specs shift d r x).length) (hl : l < (w3Specs shift d r y).length)
    (he : x + w3Off d r shift k = y + w3Off d r shift l) :
    x = y ∧ k = l := by
  have hln : (w3Specs shift d r x).length = if d ≤ x + r then 7 else 5 := w3_specs_len shift hx
  have hln' : (w3Specs shift d r y).length = if d ≤ y + r then 7 else 5 := w3_specs_len shift hy
  rw [hln] at hk; rw [hln'] at hl
  have hk7 : k < 7 := by split at hk <;> omega
  have hl7 : l < 7 := by split at hl <;> omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
    all_goals
      cases shift
      · simp only [Bool.false_eq_true, ↓reduceIte, w3Off] at he
        split at hk <;> split at hl <;> omega
      · simp only [↓reduceIte, w3Off] at he
        split at hk <;> split at hl <;> omega


theorem w3_sources_count {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ∑ x ∈ Finset.range d, (w3Specs shift d r x).length = 5*d+2*r := by
  have hsplit : ∀ x ∈ Finset.range d,
      (w3Specs shift d r x).length = 5 + (if d ≤ x + r then 2 else 0) := by
    intro x hx
    rw [w3_specs_len shift (Finset.mem_range.mp hx)]
    split <;> omega
  have hcongr : (Finset.sum (Finset.range d) fun x => (w3Specs shift d r x).length)
      = Finset.sum (Finset.range d) fun x => (5 + (if d ≤ x + r then 2 else 0)) :=
    Finset.sum_congr rfl hsplit
  rw [hcongr, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hfilter : (Finset.sum (Finset.range d) fun x => (if d ≤ x + r then 2 else 0))
      = 2 * ((Finset.range d).filter (fun x => d ≤ x + r)).card := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hfilter]
  have hcnt : ((Finset.range d).filter (fun x => d ≤ x + r)).card = r := by
    have heq : (Finset.range d).filter (fun x => d ≤ x + r) = Finset.Ico (d-r) d := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, hle⟩; exact ⟨by omega, hx⟩
      · rintro ⟨hlo, hhi⟩; exact ⟨hhi, by omega⟩
    rw [heq, Nat.card_Ico]
    omega
  rw [hcnt]; omega

theorem w3_sources_card {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ((Finset.range d).sigma (fun x => Finset.range (w3Specs shift d r x).length)).card = 5*d+2*r := by
  simp only [Finset.card_sigma, Finset.card_range]
  exact w3_sources_count hp hr shift

theorem w3_sources {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) {u : ℕ} (hu : u < 5*d+2*r) :
    ∃! p : ℕ × ℕ, p.1 < d ∧ p.2 < (w3Specs shift d r p.1).length ∧ w3Cols shift d r p.1 p.2 = u := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range d).sigma (fun x => Finset.range (w3Specs shift d r x).length)
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 + w3Off d r shift p.2
  have hS : S.card = 5*d+2*r := w3_sources_card hp hr shift
  have hpos := hp
  have hφ_inj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
    have hp1 : p.1 < d := Finset.mem_range.mp hp.1
    have hp2 : p.2 < (w3Specs shift d r p.1).length := Finset.mem_range.mp hp.2
    have hq1 : q.1 < d := Finset.mem_range.mp hq.1
    have hq2 : q.2 < (w3Specs shift d r q.1).length := Finset.mem_range.mp hq.2
    have he' : p.1 + w3Off d r shift p.2 = q.1 + w3Off d r shift q.2 := he
    obtain ⟨h1, h2⟩ := w3_sources_inj hpos hr shift hp1 hq1 hp2 hq2 he'
    exact Sigma.ext h1 (heq_of_eq h2)
  have himg_sub : S.image φ ⊆ Finset.range (5*d+2*r) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    rw [Finset.mem_sigma] at hp
    have hp1 : p.1 < d := Finset.mem_range.mp hp.1
    rw [Finset.mem_range]
    have hp2 := Finset.mem_range.mp hp.2
    change p.1 + w3Off d r shift p.2 < _
    rw [← w3_cols_val hr hp1 shift hp2]
    exact ((w3_template hpos hr shift hp1).2 p.2 hp2).1
  have himg_card : (S.image φ).card = 5*d+2*r := by
    rw [Finset.card_image_of_injOn hφ_inj, hS]
  have himg_eq : S.image φ = Finset.range (5*d+2*r) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, Finset.card_range])
  have hu_mem : u ∈ S.image φ := by rw [himg_eq]; exact Finset.mem_range.mpr hu
  obtain ⟨p, hpS, hpv⟩ := Finset.mem_image.mp hu_mem
  rw [Finset.mem_sigma] at hpS
  have hp1 : p.1 < d := Finset.mem_range.mp hpS.1
  have hp2 : p.2 < (w3Specs shift d r p.1).length := Finset.mem_range.mp hpS.2
  have hval : w3Cols shift d r p.1 p.2 = u := by
    rw [w3_cols_val hr hp1 shift hp2]
    exact hpv
  refine ⟨(p.1, p.2), ⟨hp1, hp2, hval⟩, ?_⟩
  rintro q ⟨hq1, hq2, hqv⟩
  let qs : (Σ _ : ℕ, ℕ) := ⟨q.1, q.2⟩
  let ps : (Σ _ : ℕ, ℕ) := ⟨p.1, p.2⟩
  have hqS : qs ∈ S := Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq1, Finset.mem_range.mpr hq2⟩
  have hpS' : ps ∈ S := Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp1, Finset.mem_range.mpr hp2⟩
  have hφq : φ qs = u := by
    show q.1 + w3Off d r shift q.2 = u
    rw [← hqv, w3_cols_val hr hq1 shift hq2]
  have hφp : φ ps = u := by
    show p.1 + w3Off d r shift p.2 = u
    rw [← hval, w3_cols_val hr hp1 shift hp2]
  have heq := hφ_inj (Finset.mem_coe.mpr hpS') (Finset.mem_coe.mpr hqS) (by rw [hφp, hφq])
  exact congrArg (fun a : Σ _ : ℕ, ℕ => (a.1, a.2)) heq.symm

noncomputable def w3Deg {d r : ℕ} (E : w3Edges d r) (u i : ℕ) : ℕ := by
  classical
  exact ((range 2).filter (w3Use (d:=d) (r:=r) E u i)).card
noncomputable def w3Incoming {d r : ℕ} (E : w3Edges d r) (u j : ℕ) : ℕ := by
  classical
  let p := w3SpecAt d r u
  exact (((range p.1).product (range 2)).filter fun e => w3Use (d:=d) (r:=r) E u e.1 e.2 ∧ e.1+p.2.2 = j+e.2).card

private theorem w3_relcard {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    (f : ∀ a ∈ A, ∃ b ∈ B, R a b) (g : ∀ b ∈ B, ∃ a ∈ A, R a b)
    (uniq : ∀ a b c e, R a b → R c e → (a = c ↔ b = e)) : A.card = B.card := by
  choose F hF hR using f
  apply card_bij F hF
  · intro a ha c hc; exact (uniq _ _ _ _ (hR a ha) (hR c hc)).mpr
  · intro b hb
    obtain ⟨a, ha, h⟩ := g b hb
    exact ⟨a, ha, (uniq _ _ _ _ (hR a ha) h).mp rfl⟩

theorem w3_degree (hp : 0 < r) (hr : r < d) (E : w3Edges d r)
    (hE : E ⊆ (piGraph (2*d+r) (3*d+r) (w3N d r)).edgeFinset)
    {u j : ℕ} (hu : u < 5*d+2*r) (hj : j < (w3SpecAt d r u).2.1)
    (v : Fin (w3N d r)) (hv : v.val = (u+(2*d+r))%(5*d+2*r)+(5*d+2*r)*j) :
    (E.filter fun e => v ∈ e).card = w3Incoming (d:=d) (r:=r) E u j +
      w3Deg (d:=d) (r:=r) E ((u+(2*d+r))%(5*d+2*r)) j := by
  classical
  let H := 5*d+2*r
  let U := (u+(2*d+r))%H
  let p := w3SpecAt d r u
  have hH : 0 < H := by omega
  let arc := w3Arc (2*d+r) (3*d+r)
  let I := (((range p.1).product (range 2)).filter fun e => w3Use (d:=d) (r:=r) E u e.1 e.2 ∧ e.1+p.2.2 = j+e.2)
  let O := (range 2).filter (w3Use (d:=d) (r:=r) E U j)
  let R : (ℕ × ℕ) ⊕ ℕ → Sym2 (Fin (w3N d r)) → Prop := fun t e =>
    ∃ w : Fin (w3N d r), e = s(v,w) ∧ match t with
      | .inl z => w.val = u + H*z.1 ∧ arc w.val v.val z.2
      | .inr l => arc v.val w.val l
  symm
  change I.card + O.card = _
  rw [← card_disjSum]
  apply w3_relcard _ _ R
  · intro t ht
    cases t with
    | inl z =>
      rw [inl_mem_disjSum, mem_filter] at ht
      replace ht := And.intro (mem_product.mp ht.1) ht.2
      obtain ⟨⟨_, hs⟩, ⟨b, hb, a, c, ha, hc, he⟩, hz⟩ := ht
      have h : arc a.val v.val z.2 := by
        rw [ha, hv]; exact (w3_layer hp hr hu).mpr ⟨mem_range.mp hs, hz⟩
      have ec : c = v := by
        apply Fin.ext; unfold arc w3Arc at h; unfold w3Arc at hb; omega
      subst c
      rw [Sym2.eq_swap] at he
      exact ⟨s(v,a), mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (.inl rfl)⟩, a, rfl, ha, h⟩
    | inr l =>
      rw [inr_mem_disjSum, mem_filter] at ht
      obtain ⟨_, b, hb, a, c, ha, hc, he⟩ := ht
      have ea : a = v := Fin.ext (ha.trans hv.symm)
      subst a
      exact ⟨s(v,c), mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (.inl rfl)⟩, c, rfl, by rw [ha, hc]; exact hb⟩
  · intro e he
    obtain ⟨he, hm⟩ := mem_filter.mp he
    have rep : ∃ w, e = s(v,w) := by
      obtain ⟨a,b,rfl,_⟩ := piGraph_diff_of_mem (hE he)
      rcases Sym2.mem_iff.mp hm with h|h
      · exact ⟨b, by rw [h]⟩
      · exact ⟨a, by rw [h, Sym2.eq_swap]⟩
    obtain ⟨w,rfl⟩ := rep
    have adj := hE he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at adj
    obtain ⟨⟨b,l⟩, h, _⟩ := (w3_orient hp hr v w).mp adj
    cases b
    · change arc w.val v.val l at h
      have hm : (w.val+(2*d+r))%H = (u+(2*d+r))%H := by
        have eq : v.val%H = U := by rw [hv, Nat.add_mul_mod_self_left, Nat.mod_mod]
        change _ = U
        rcases h with ⟨_, h⟩|⟨_, h⟩
        · rw [h]; exact eq
        · rw [show w.val+(2*d+r) = v.val+H by omega, Nat.add_mod_right]; exact eq
      have hm' : w.val%H = u%H := Nat.ModEq.add_right_cancel' (2*d+r) (show w.val+(2*d+r) ≡ u+(2*d+r) [MOD H] from hm)
      have hu' : w.val%H = u := hm'.trans (Nat.mod_eq_of_lt hu)
      let i := w.val/H
      have hw : w.val = u + H*i := by rw [← hu']; exact (Nat.mod_add_div _ _).symm
      have hi : i < p.1 := (w3_height hu).mp (hw ▸ w.isLt : u + H*i < w3N d r)
      have hl := (w3_layer hp hr (i:=i) (j:=j) (s:=l) hu).mp (by rw [← hw, ← hv]; exact h)
      refine ⟨.inl (i,l), inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hl.1⟩, ?_, hl.2⟩), w, rfl, hw, h⟩
      exact ⟨v.val, by change arc (u+H*i) v.val l; rw [← hw]; exact h, w,v,hw,rfl,by rw [Sym2.eq_swap]; exact he⟩
    · change arc v.val w.val l at h
      have hl : l < 2 := by unfold arc w3Arc at h; omega
      refine ⟨.inr l, inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr hl, ?_⟩), w,rfl,h⟩
      exact ⟨w.val, by rw [← hv]; exact h, v,w,hv,rfl,he⟩
  · rintro a _ c _ ⟨w,rfl,hw⟩ ⟨z,rfl,hz⟩
    have eq : s(v,w) = s(v,z) ↔ w.val = z.val := by
      simp [Sym2.eq, Sym2.rel_iff', Fin.ext_iff]; omega
    rw [eq]
    cases a <;> cases c <;> simp only [arc, w3Arc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hw hz ⊢
    · rename_i a c
      constructor
      · intro h; subst c; omega
      · intro h
        have hi : a.1 = c.1 := Nat.mul_left_cancel hH (Nat.add_left_cancel (hw.1.symm.trans (h.trans hz.1)))
        exact Prod.ext hi (by omega)
    · simp; omega
    · simp; omega
    · omega

#print axioms w3_degree
#print axioms w3_orient
#print axioms w3_template
#print axioms w3_sources
#print axioms w3_orbit
#print axioms w3_layer
end Leaper
