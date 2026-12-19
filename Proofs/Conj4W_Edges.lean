import Proofs.Conj4W_Model
import Proofs.Leaper_Bridge

namespace Leaper
open Finset

variable {d r : ℕ}

abbrev w4N (d r : ℕ) := 8*(4*d+r)-d
abbrev w4Edges (d r : ℕ) := Finset (Sym2 (Fin (w4N d r)))

def w4Arc (a b v w s : ℕ) := (s = 0 ∧ v+a = w) ∨ (s = 1 ∧ w+b = v)

def w4Has {d r : ℕ} (E : w4Edges d r) (v w : ℕ) :=
  ∃ i : Fin (w4N d r), ∃ j : Fin (w4N d r), i.val = v ∧ j.val = w ∧ s(i,j) ∈ E

/-- 在源列 u、层 i、方向 s 上读边；每层 5 个顶点，步长 a=3d+r、b=4d+r。 -/
def w4Use {d r : ℕ} (E : w4Edges d r) (u i s : ℕ) :=
  let v := u+(7*d+2*r)*i
  ∃ w, w4Arc (3*d+r) (4*d+r) v w s ∧ w4Has (d:=d) (r:=r) E v w

theorem w4_orient {d r : ℕ} (hp : 0 < r) (hr : r < d) (v w : Fin (w4N d r)) :
    (piGraph (3*d+r) (4*d+r) (w4N d r)).Adj v w ↔
    ∃! e : Bool × ℕ, if e.1 then w4Arc (3*d+r) (4*d+r) v.val w.val e.2
      else w4Arc (3*d+r) (4*d+r) w.val v.val e.2 := by
  have back : ∀ (bb : Bool) (ss : ℕ),
      (if bb then w4Arc (3*d+r) (4*d+r) v.val w.val ss
        else w4Arc (3*d+r) (4*d+r) w.val v.val ss) →
      v.val ≠ w.val ∧
      (v.val + (3*d+r) = w.val ∨ w.val + (3*d+r) = v.val ∨
        v.val + (4*d+r) = w.val ∨ w.val + (4*d+r) = v.val) := by
    intro bb ss he
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte, w4Arc] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inr (Or.inl e)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl e))⟩
    · simp only [↓reduceIte, w4Arc] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inl e⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr e))⟩
  constructor
  · intro h
    rw [piGraph_adj] at h
    obtain ⟨hvw, h1 | h1 | h1 | h1⟩ := h
    · refine ⟨(true, 0), by simp [w4Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
    · refine ⟨(false, 0), by simp [w4Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
      · simp only [↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(false, 1), by simp [w4Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
      · simp only [↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(true, 1), by simp [w4Arc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, w4Arc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
  · rintro ⟨⟨bb, ss⟩, he, _⟩
    rw [piGraph_adj]
    obtain ⟨hne', h4⟩ := back bb ss he
    exact ⟨Fin.val_ne_iff.mp hne', h4⟩

/-- 每步的源高、目标高、进位；按列首 u 的固有量读出（层数见 w4_height，阈值 3d）。 -/
def w4SpecAt (d r u : ℕ) : w4Spec := (if u < 3*d then 5 else 4,
  if (u+(3*d+r))%(7*d+2*r) < 3*d then 5 else 4, if 4*d+r ≤ u then 1 else 0)

def w4Cols (shift : Bool) (d r x : ℕ) := if shift then w4Cut d r x else w4Col d r x
def w4Specs (shift : Bool) (d r x : ℕ) := (if shift then w4Shift else w4Steps) (decide (d ≤ x+r))

theorem w4Col_vals {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4Col d r x 0 = x ∧
    w4Col d r x 1 = x + (3*d+r) ∧
    w4Col d r x 2 = x + (6*d+2*r) ∧
    w4Col d r x 3 = x + (2*d+r) ∧
    w4Col d r x 4 = x + (5*d+2*r) ∧
    w4Col d r x 5 = x + (d+r) ∧
    w4Col d r x 6 = x + (4*d+2*r) ∧
    w4Col d r x 7 = x + r ∧
    w4Col d r x 8 = x + (3*d+2*r) := by
  have hH : 0 < 7*d+2*r := by omega
  set f := w4Col d r x with hf
  have step : ∀ k, f (k+1) = (f k + (3*d+r)) % (7*d+2*r) := fun k => rfl
  have step' : ∀ k, f k < 7*d+2*r →
      f (k+1) = if 4*d+r ≤ f k then f k-(4*d+r) else f k+(3*d+r) := by
    intro k hk
    rw [step k, show 7*d+2*r = 3*d+r+(4*d+r) by omega, w4_next (by omega)]
  have e0 : f 0 = x := rfl
  have e1 : f 1 = x + (3*d+r) := by
    rw [step' 0 (by omega), if_neg (by omega)]; omega
  have e2 : f 2 = x + (6*d+2*r) := by
    rw [step' 1 (by omega), if_neg (by omega)]; omega
  have e3 : f 3 = x + (2*d+r) := by
    rw [step' 2 (by omega), if_pos (by omega)]; omega
  have e4 : f 4 = x + (5*d+2*r) := by
    rw [step' 3 (by omega), if_neg (by omega)]; omega
  have e5 : f 5 = x + (d+r) := by
    rw [step' 4 (by omega), if_pos (by omega)]; omega
  have e6 : f 6 = x + (4*d+2*r) := by
    rw [step' 5 (by omega), if_neg (by omega)]; omega
  have e7 : f 7 = x + r := by
    rw [step' 6 (by omega), if_pos (by omega)]; omega
  have e8 : f 8 = x + (3*d+2*r) := by
    rw [step' 7 (by omega), if_neg (by omega)]; omega
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩

theorem w4Cut_vals {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4Cut d r x 0 = x + d ∧
    w4Cut d r x 1 = x + (4*d+r) ∧
    w4Cut d r x 2 = x ∧
    w4Cut d r x 3 = x + (3*d+r) ∧
    w4Cut d r x 4 = x + (6*d+2*r) ∧
    w4Cut d r x 5 = x + (2*d+r) ∧
    w4Cut d r x 6 = x + (5*d+2*r) ∧
    w4Cut d r x 7 = x + (d+r) ∧
    w4Cut d r x 8 = x + (4*d+2*r) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := w4Col_vals (d:=d) (r:=r) (x:=x) hr hx
  exact ⟨rfl, rfl, e0, e1, e2, e3, e4, e5, e6⟩

theorem w4_col9 {d r x : ℕ} (hr : r < d) (hx : x < d) (h : d ≤ x+r) :
    w4Col d r x 9 = (x+r)%d := by
  have h8 := (w4Col_vals (d:=d) (r:=r) (x:=x) hr hx).2.2.2.2.2.2.2.2
  have e : w4Col d r x 9 = (w4Col d r x 8 + (3*d+r)) % (7*d+2*r) := rfl
  have hm : (x+r)%d = x + r - d := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e, h8, hm, show x + (3*d+2*r) + (3*d+r) = (x + r - d) + (7*d+2*r) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem w4_specs_len {d r x : ℕ} (shift : Bool) (hx : x < d) :
    (w4Specs shift d r x).length = if d ≤ x + r then 9 else 7 := by
  cases shift
  · change (w4Steps (decide (d ≤ x + r))).length = _
    by_cases h : d ≤ x + r <;> simp [w4Steps, h]
  · change (w4Shift (decide (d ≤ x + r))).length = _
    by_cases h : d ≤ x + r <;> simp [w4Shift, w4Steps, h]

/-- 列偏移表（shift 假为 w4Col，真为 w4Cut）：每项 x + 偏移。 -/
def w4OffCol (d r : ℕ) (k : ℕ) : ℕ :=
  match k with
  | 0 => 0 | 1 => 3*d+r | 2 => 6*d+2*r | 3 => 2*d+r | 4 => 5*d+2*r
  | 5 => d+r | 6 => 4*d+2*r | 7 => r | _ => 3*d+2*r

def w4Off (d r : ℕ) (shift : Bool) (k : ℕ) : ℕ :=
  if shift then
    match k with
    | 0 => d | 1 => 4*d+r | k+2 => w4OffCol d r k
  else w4OffCol d r k

theorem w4_cols_val {d r x k : ℕ} (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (w4Specs shift d r x).length) :
    w4Cols shift d r x k = x + w4Off d r shift k := by
  have hlen : (w4Specs shift d r x).length = if d ≤ x + r then 9 else 7 := w4_specs_len shift hx
  rw [hlen] at hk
  have hcol := w4Col_vals (x:=x) hr hx
  have hcut := w4Cut_vals (x:=x) hr hx
  cases shift
  · by_cases h : d ≤ x + r
    · rw [if_pos h] at hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      · simp [w4Cols, w4Off, w4OffCol, hcol.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.2.2.2.2]
    · rw [if_neg h] at hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      · simp [w4Cols, w4Off, w4OffCol, hcol.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcol.2.2.2.2.2.2.1]
  · by_cases h : d ≤ x + r
    · rw [if_pos h] at hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      · simp [w4Cols, w4Off, hcut.1]
      · simp [w4Cols, w4Off, hcut.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.2.2.2.2]
    · rw [if_neg h] at hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      · simp [w4Cols, w4Off, hcut.1]
      · simp [w4Cols, w4Off, hcut.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.2.1]
      · simp [w4Cols, w4Off, w4OffCol, hcut.2.2.2.2.2.2.1]

private theorem w4SpecAt_o0 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r x = (5,4,0) := by
  have hm : (x + (3*d+r)) % (7*d+2*r) = x + (3*d+r) := Nat.mod_eq_of_lt (by omega)
  simp [w4SpecAt, hm, show x < 3*d by omega, show ¬(x + (3*d+r) < 3*d) by omega,
    show ¬(4*d+r ≤ x) by omega]

private theorem w4SpecAt_o1 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (3*d+r)) = (4,4,0) := by
  have hm : (x + (3*d+r) + (3*d+r)) % (7*d+2*r) = x + (6*d+2*r) := by
    rw [show x + (3*d+r) + (3*d+r) = x + (6*d+2*r) by omega, Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show ¬(x + (3*d+r) < 3*d) by omega,
    show ¬(x + (6*d+2*r) < 3*d) by omega, show ¬(4*d+r ≤ x + (3*d+r)) by omega]

private theorem w4SpecAt_o2 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (6*d+2*r)) = if x + r < d then (4,5,1) else (4,4,1) := by
  have hm : (x + (6*d+2*r) + (3*d+r)) % (7*d+2*r) = x + (2*d+r) := by
    rw [show x + (6*d+2*r) + (3*d+r) = (x + (2*d+r)) + (7*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  by_cases h : x + r < d
  · simp [w4SpecAt, hm, h, show x + (2*d+r) < 3*d by omega,
      show ¬(x + (6*d+2*r) < 3*d) by omega, show 4*d+r ≤ x + (6*d+2*r) by omega]
  · simp [w4SpecAt, hm, h, show ¬(x + (2*d+r) < 3*d) by omega,
      show ¬(x + (6*d+2*r) < 3*d) by omega, show 4*d+r ≤ x + (6*d+2*r) by omega]

private theorem w4SpecAt_o3 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (2*d+r)) = if x + r < d then (5,4,0) else (4,4,0) := by
  have hm : (x + (2*d+r) + (3*d+r)) % (7*d+2*r) = x + (5*d+2*r) := by
    rw [show x + (2*d+r) + (3*d+r) = x + (5*d+2*r) by omega, Nat.mod_eq_of_lt (by omega)]
  by_cases h : x + r < d
  · simp [w4SpecAt, hm, h, show x + (2*d+r) < 3*d by omega,
      show ¬(x + (5*d+2*r) < 3*d) by omega, show ¬(4*d+r ≤ x + (2*d+r)) by omega]
  · simp [w4SpecAt, hm, h, show ¬(x + (2*d+r) < 3*d) by omega,
      show ¬(x + (5*d+2*r) < 3*d) by omega, show ¬(4*d+r ≤ x + (2*d+r)) by omega]

private theorem w4SpecAt_o4 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (5*d+2*r)) = (4,5,1) := by
  have hm : (x + (5*d+2*r) + (3*d+r)) % (7*d+2*r) = x + (d+r) := by
    rw [show x + (5*d+2*r) + (3*d+r) = (x + (d+r)) + (7*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show ¬(x + (5*d+2*r) < 3*d) by omega,
    show x + (d+r) < 3*d by omega, show 4*d+r ≤ x + (5*d+2*r) by omega]

private theorem w4SpecAt_o5 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (d+r)) = (5,4,0) := by
  have hm : (x + (d+r) + (3*d+r)) % (7*d+2*r) = x + (4*d+2*r) := by
    rw [show x + (d+r) + (3*d+r) = x + (4*d+2*r) by omega, Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show x + (d+r) < 3*d by omega,
    show ¬(x + (4*d+2*r) < 3*d) by omega, show ¬(4*d+r ≤ x + (d+r)) by omega]

private theorem w4SpecAt_o6 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (4*d+2*r)) = (4,5,1) := by
  have hm : (x + (4*d+2*r) + (3*d+r)) % (7*d+2*r) = x + r := by
    rw [show x + (4*d+2*r) + (3*d+r) = (x + r) + (7*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show ¬(x + (4*d+2*r) < 3*d) by omega,
    show x + r < 3*d by omega, show 4*d+r ≤ x + (4*d+2*r) by omega]

private theorem w4SpecAt_o7 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + r) = (5,4,0) := by
  have hm : (x + r + (3*d+r)) % (7*d+2*r) = x + (3*d+2*r) := by
    rw [show x + r + (3*d+r) = x + (3*d+2*r) by omega, Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show x + r < 3*d by omega,
    show ¬(x + (3*d+2*r) < 3*d) by omega, show ¬(4*d+r ≤ x + r) by omega]

private theorem w4SpecAt_o8 {d r x : ℕ} (hr : r < d) (hx : x < d) (h : d ≤ x + r) :
    w4SpecAt d r (x + (3*d+2*r)) = (4,5,1) := by
  have hm : (x + (3*d+2*r) + (3*d+r)) % (7*d+2*r) = x + r - d := by
    rw [show x + (3*d+2*r) + (3*d+r) = (x + r - d) + (7*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show ¬(x + (3*d+2*r) < 3*d) by omega,
    show x + r - d < 3*d by omega, show 4*d+r ≤ x + (3*d+2*r) by omega]

private theorem w4SpecAt_cut1 {d r x : ℕ} (hr : r < d) (hx : x < d) :
    w4SpecAt d r (x + (4*d+r)) = (4,5,1) := by
  have hm : (x + (4*d+r) + (3*d+r)) % (7*d+2*r) = x := by
    rw [show x + (4*d+r) + (3*d+r) = x + (7*d+2*r) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show ¬(x + (4*d+r) < 3*d) by omega,
    show x < 3*d by omega, show 4*d+r ≤ x + (4*d+r) by omega]

private theorem w4SpecAt_cutd {d r x : ℕ} (hx : x < d) :
    w4SpecAt d r (x + d) = (5,4,0) := by
  have hm : (x + d + (3*d+r)) % (7*d+2*r) = x + (4*d+r) := by
    rw [show x + d + (3*d+r) = x + (4*d+r) by omega, Nat.mod_eq_of_lt (by omega)]
  simp [w4SpecAt, hm, show x + d < 3*d by omega,
    show ¬(x + (4*d+r) < 3*d) by omega, show ¬(4*d+r ≤ x + d) by omega]

theorem w4_specAt_small {d r x : ℕ} (hr : r < d) (hx : x < d) (hs : x + r < d) :
    w4SpecAt d r (w4Col d r x 0) = (5,4,0) ∧
    w4SpecAt d r (w4Col d r x 1) = (4,4,0) ∧
    w4SpecAt d r (w4Col d r x 2) = (4,5,1) ∧
    w4SpecAt d r (w4Col d r x 3) = (5,4,0) ∧
    w4SpecAt d r (w4Col d r x 4) = (4,5,1) ∧
    w4SpecAt d r (w4Col d r x 5) = (5,4,0) ∧
    w4SpecAt d r (w4Col d r x 6) = (4,5,1) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := w4Col_vals (x:=x) hr hx
  rw [e0, e1, e2, e3, e4, e5, e6]
  exact ⟨w4SpecAt_o0 hr hx, w4SpecAt_o1 hr hx,
    by rw [w4SpecAt_o2 hr hx, if_pos hs], by rw [w4SpecAt_o3 hr hx, if_pos hs],
    w4SpecAt_o4 hr hx, w4SpecAt_o5 hr hx, w4SpecAt_o6 hr hx⟩

theorem w4_specAt_big {d r x : ℕ} (hr : r < d) (hx : x < d) (hb : d ≤ x + r) :
    w4SpecAt d r (w4Col d r x 0) = (5,4,0) ∧
    w4SpecAt d r (w4Col d r x 1) = (4,4,0) ∧
    w4SpecAt d r (w4Col d r x 2) = (4,4,1) ∧
    w4SpecAt d r (w4Col d r x 3) = (4,4,0) ∧
    w4SpecAt d r (w4Col d r x 4) = (4,5,1) ∧
    w4SpecAt d r (w4Col d r x 5) = (5,4,0) ∧
    w4SpecAt d r (w4Col d r x 6) = (4,5,1) ∧
    w4SpecAt d r (w4Col d r x 7) = (5,4,0) ∧
    w4SpecAt d r (w4Col d r x 8) = (4,5,1) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := w4Col_vals (x:=x) hr hx
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  exact ⟨w4SpecAt_o0 hr hx, w4SpecAt_o1 hr hx, by rw [w4SpecAt_o2 hr hx, if_neg (by omega)],
    by rw [w4SpecAt_o3 hr hx, if_neg (by omega)], w4SpecAt_o4 hr hx,
    w4SpecAt_o5 hr hx, w4SpecAt_o6 hr hx, w4SpecAt_o7 hr hx,
    w4SpecAt_o8 hr hx hb⟩

theorem w4_specAt_cut {d r x : ℕ} (hr : r < d) (hx : x < d) (shift : Bool) :
    w4SpecAt d r (w4Cut d r x 0) = (5,4,0) ∧
    w4SpecAt d r (w4Cut d r x 1) = (4,5,1) ∧
    w4SpecAt d r (w4Cut d r x 2) = (5,4,0) ∧
    w4SpecAt d r (w4Cut d r x 3) = (4,4,0) ∧
    w4SpecAt d r (w4Cut d r x 4) = (if x + r < d then (4,5,1) else (4,4,1)) ∧
    w4SpecAt d r (w4Cut d r x 5) = (if x + r < d then (5,4,0) else (4,4,0)) ∧
    w4SpecAt d r (w4Cut d r x 6) = (4,5,1) ∧
    w4SpecAt d r (w4Cut d r x 7) = (5,4,0) ∧
    w4SpecAt d r (w4Cut d r x 8) = (4,5,1) := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩ := w4Cut_vals (x:=x) hr hx
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]
  exact ⟨w4SpecAt_cutd hx, w4SpecAt_cut1 hr hx, w4SpecAt_o0 hr hx, w4SpecAt_o1 hr hx,
    w4SpecAt_o2 hr hx, w4SpecAt_o3 hr hx, w4SpecAt_o4 hr hx, w4SpecAt_o5 hr hx, w4SpecAt_o6 hr hx⟩

theorem w4_cols_wrap {d r x : ℕ} (hr : r < d) (hx : x < d) (shift : Bool) :
    w4Cols shift d r x (if d ≤ x + r then 9 else 7) =
      w4Cols shift d r ((x+r)%d) 0 := by
  have hd : 0 < d := by omega
  by_cases h : d ≤ x + r
  · rw [if_pos h]
    have hm : (x+r)%d = x+r-d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    cases shift
    · change w4Col d r x 9 = w4Col d r ((x+r)%d) 0
      rw [w4_col9 hr hx h, hm]; rfl
    · change w4Cut d r x 9 = w4Cut d r ((x+r)%d) 0
      change w4Col d r x 7 = (x+r)%d + d
      rw [hm]
      have := (w4Col_vals (x:=x) hr hx).2.2.2.2.2.2.2.1
      omega
  · rw [if_neg h]
    have hs : x + r < d := by omega
    have hm : (x+r)%d = x+r := Nat.mod_eq_of_lt hs
    cases shift
    · change w4Col d r x 7 = w4Col d r ((x+r)%d) 0
      rw [hm]
      exact (w4Col_vals (x:=x) hr hx).2.2.2.2.2.2.2.1
    · change w4Cut d r x 7 = w4Cut d r ((x+r)%d) 0
      rw [hm]
      rw [show w4Cut d r (x + r) 0 = x + r + d from rfl]
      rw [(w4Cut_vals (x:=x) hr hx).2.2.2.2.2.2.2.1]
      omega

theorem w4Steps_true_nth :
    (w4Steps true)[0]? = some (5,4,0) ∧ (w4Steps true)[1]? = some (4,4,0) ∧
    (w4Steps true)[2]? = some (4,4,1) ∧ (w4Steps true)[3]? = some (4,4,0) ∧
    (w4Steps true)[4]? = some (4,5,1) ∧ (w4Steps true)[5]? = some (5,4,0) ∧
    (w4Steps true)[6]? = some (4,5,1) ∧ (w4Steps true)[7]? = some (5,4,0) ∧
    (w4Steps true)[8]? = some (4,5,1) := by decide
theorem w4Steps_false_nth :
    (w4Steps false)[0]? = some (5,4,0) ∧ (w4Steps false)[1]? = some (4,4,0) ∧
    (w4Steps false)[2]? = some (4,5,1) ∧ (w4Steps false)[3]? = some (5,4,0) ∧
    (w4Steps false)[4]? = some (4,5,1) ∧ (w4Steps false)[5]? = some (5,4,0) ∧
    (w4Steps false)[6]? = some (4,5,1) := by decide
theorem w4Shift_true_nth :
    (w4Shift true)[0]? = some (5,4,0) ∧ (w4Shift true)[1]? = some (4,5,1) ∧
    (w4Shift true)[2]? = some (5,4,0) ∧ (w4Shift true)[3]? = some (4,4,0) ∧
    (w4Shift true)[4]? = some (4,4,1) ∧ (w4Shift true)[5]? = some (4,4,0) ∧
    (w4Shift true)[6]? = some (4,5,1) ∧ (w4Shift true)[7]? = some (5,4,0) ∧
    (w4Shift true)[8]? = some (4,5,1) := by decide
theorem w4Shift_false_nth :
    (w4Shift false)[0]? = some (5,4,0) ∧ (w4Shift false)[1]? = some (4,5,1) ∧
    (w4Shift false)[2]? = some (5,4,0) ∧ (w4Shift false)[3]? = some (4,4,0) ∧
    (w4Shift false)[4]? = some (4,5,1) ∧ (w4Shift false)[5]? = some (5,4,0) ∧
    (w4Shift false)[6]? = some (4,5,1) := by decide

private theorem w4Steps_true_lookup {d r x : ℕ} (hr : r < d) (hx : x < d) (hb : d ≤ x + r) :
    ∀ k < 9, (w4Steps true)[k]? = some (w4SpecAt d r (x + w4OffCol d r k)) := by
  intro k hk
  have o0 : (5,4,0) = w4SpecAt d r (x + w4OffCol d r 0) := (w4SpecAt_o0 hr hx).symm
  have o1 : (4,4,0) = w4SpecAt d r (x + w4OffCol d r 1) := (w4SpecAt_o1 hr hx).symm
  have o2 : (4,4,1) = w4SpecAt d r (x + w4OffCol d r 2) := by
    show (4,4,1) = _; rw [show x + w4OffCol d r 2 = x + (6*d+2*r) from rfl, w4SpecAt_o2 hr hx, if_neg (by omega)]
  have o3 : (4,4,0) = w4SpecAt d r (x + w4OffCol d r 3) := by
    show (4,4,0) = _; rw [show x + w4OffCol d r 3 = x + (2*d+r) from rfl, w4SpecAt_o3 hr hx, if_neg (by omega)]
  have o4 : (4,5,1) = w4SpecAt d r (x + w4OffCol d r 4) := (w4SpecAt_o4 hr hx).symm
  have o5 : (5,4,0) = w4SpecAt d r (x + w4OffCol d r 5) := (w4SpecAt_o5 hr hx).symm
  have o6 : (4,5,1) = w4SpecAt d r (x + w4OffCol d r 6) := (w4SpecAt_o6 hr hx).symm
  have o7 : (5,4,0) = w4SpecAt d r (x + w4OffCol d r 7) := (w4SpecAt_o7 hr hx).symm
  have o8 : (4,5,1) = w4SpecAt d r (x + w4OffCol d r 8) := (w4SpecAt_o8 hr hx hb).symm
  match k with
  | 0 => rw [w4Steps_true_nth.1]; exact congrArg some o0
  | 1 => rw [w4Steps_true_nth.2.1]; exact congrArg some o1
  | 2 => rw [w4Steps_true_nth.2.2.1]; exact congrArg some o2
  | 3 => rw [w4Steps_true_nth.2.2.2.1]; exact congrArg some o3
  | 4 => rw [w4Steps_true_nth.2.2.2.2.1]; exact congrArg some o4
  | 5 => rw [w4Steps_true_nth.2.2.2.2.2.1]; exact congrArg some o5
  | 6 => rw [w4Steps_true_nth.2.2.2.2.2.2.1]; exact congrArg some o6
  | 7 => rw [w4Steps_true_nth.2.2.2.2.2.2.2.1]; exact congrArg some o7
  | 8 => rw [w4Steps_true_nth.2.2.2.2.2.2.2.2]; exact congrArg some o8
  | k+9 => omega

private theorem w4Steps_false_lookup {d r x : ℕ} (hr : r < d) (hx : x < d) (hs : x + r < d) :
    ∀ k < 7, (w4Steps false)[k]? = some (w4SpecAt d r (x + w4OffCol d r k)) := by
  intro k hk
  have o0 : (5,4,0) = w4SpecAt d r (x + w4OffCol d r 0) := (w4SpecAt_o0 hr hx).symm
  have o1 : (4,4,0) = w4SpecAt d r (x + w4OffCol d r 1) := (w4SpecAt_o1 hr hx).symm
  have o2 : (4,5,1) = w4SpecAt d r (x + w4OffCol d r 2) := by
    show (4,5,1) = _; rw [show x + w4OffCol d r 2 = x + (6*d+2*r) from rfl, w4SpecAt_o2 hr hx, if_pos hs]
  have o3 : (5,4,0) = w4SpecAt d r (x + w4OffCol d r 3) := by
    show (5,4,0) = _; rw [show x + w4OffCol d r 3 = x + (2*d+r) from rfl, w4SpecAt_o3 hr hx, if_pos hs]
  have o4 : (4,5,1) = w4SpecAt d r (x + w4OffCol d r 4) := (w4SpecAt_o4 hr hx).symm
  have o5 : (5,4,0) = w4SpecAt d r (x + w4OffCol d r 5) := (w4SpecAt_o5 hr hx).symm
  have o6 : (4,5,1) = w4SpecAt d r (x + w4OffCol d r 6) := (w4SpecAt_o6 hr hx).symm
  match k with
  | 0 => rw [w4Steps_false_nth.1]; exact congrArg some o0
  | 1 => rw [w4Steps_false_nth.2.1]; exact congrArg some o1
  | 2 => rw [w4Steps_false_nth.2.2.1]; exact congrArg some o2
  | 3 => rw [w4Steps_false_nth.2.2.2.1]; exact congrArg some o3
  | 4 => rw [w4Steps_false_nth.2.2.2.2.1]; exact congrArg some o4
  | 5 => rw [w4Steps_false_nth.2.2.2.2.2.1]; exact congrArg some o5
  | 6 => rw [w4Steps_false_nth.2.2.2.2.2.2]; exact congrArg some o6
  | k+7 => omega

private theorem w4Shift_true_lookup {d r x : ℕ} (hr : r < d) (hx : x < d) (hb : d ≤ x + r) :
    ∀ k < 9, (w4Shift true)[k]? = some (w4SpecAt d r (w4Cut d r x k)) := by
  intro k hk
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩ := w4Cut_vals (x:=x) hr hx
  match k with
  | 0 => rw [w4Shift_true_nth.1, c0]; exact congrArg some (w4SpecAt_cutd hx).symm
  | 1 => rw [w4Shift_true_nth.2.1, c1]; exact congrArg some (w4SpecAt_cut1 hr hx).symm
  | 2 => rw [w4Shift_true_nth.2.2.1, c2]; exact congrArg some (w4SpecAt_o0 hr hx).symm
  | 3 => rw [w4Shift_true_nth.2.2.2.1, c3]; exact congrArg some (w4SpecAt_o1 hr hx).symm
  | 4 => rw [w4Shift_true_nth.2.2.2.2.1, c4]; exact congrArg some (by rw [w4SpecAt_o2 hr hx, if_neg (by omega)])
  | 5 => rw [w4Shift_true_nth.2.2.2.2.2.1, c5]; exact congrArg some (by rw [w4SpecAt_o3 hr hx, if_neg (by omega)])
  | 6 => rw [w4Shift_true_nth.2.2.2.2.2.2.1, c6]; exact congrArg some (w4SpecAt_o4 hr hx).symm
  | 7 => rw [w4Shift_true_nth.2.2.2.2.2.2.2.1, c7]; exact congrArg some (w4SpecAt_o5 hr hx).symm
  | 8 => rw [w4Shift_true_nth.2.2.2.2.2.2.2.2, c8]; exact congrArg some (w4SpecAt_o6 hr hx).symm
  | k+9 => omega

private theorem w4Shift_false_lookup {d r x : ℕ} (hr : r < d) (hx : x < d) (hs : x + r < d) :
    ∀ k < 7, (w4Shift false)[k]? = some (w4SpecAt d r (w4Cut d r x k)) := by
  intro k hk
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩ := w4Cut_vals (x:=x) hr hx
  match k with
  | 0 => rw [w4Shift_false_nth.1, c0]; exact congrArg some (w4SpecAt_cutd hx).symm
  | 1 => rw [w4Shift_false_nth.2.1, c1]; exact congrArg some (w4SpecAt_cut1 hr hx).symm
  | 2 => rw [w4Shift_false_nth.2.2.1, c2]; exact congrArg some (w4SpecAt_o0 hr hx).symm
  | 3 => rw [w4Shift_false_nth.2.2.2.1, c3]; exact congrArg some (w4SpecAt_o1 hr hx).symm
  | 4 => rw [w4Shift_false_nth.2.2.2.2.1, c4]; exact congrArg some (by rw [w4SpecAt_o2 hr hx, if_pos hs])
  | 5 => rw [w4Shift_false_nth.2.2.2.2.2.1, c5]; exact congrArg some (by rw [w4SpecAt_o3 hr hx, if_pos hs])
  | 6 => rw [w4Shift_false_nth.2.2.2.2.2.2, c6]; exact congrArg some (by rw [w4SpecAt_o4 hr hx])
  | k+7 => omega

theorem w4_spec_lookup {d r x k : ℕ} (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (w4Specs shift d r x).length) :
    (w4Specs shift d r x)[k]? = some (w4SpecAt d r (w4Cols shift d r x k)) := by
  have hlen : (w4Specs shift d r x).length = if d ≤ x + r then 9 else 7 := w4_specs_len shift hx
  by_cases h : d ≤ x + r
  · have hbig : decide (d ≤ x + r) = true := decide_eq_true h
    have hk9 : k < 9 := by rw [hlen, if_pos h] at hk; exact hk
    cases shift
    · change (w4Steps (decide (d ≤ x + r)))[k]? = _
      rw [hbig, w4Steps_true_lookup hr hx h k hk9]
      congr 1
      rw [w4_cols_val hr hx false (hk := by rw [w4_specs_len false hx, if_pos h]; exact hk9)]
      simp [w4Cols, w4Off]
    · change (w4Shift (decide (d ≤ x + r)))[k]? = some (w4SpecAt d r (w4Cols true d r x k))
      rw [hbig, w4Shift_true_lookup hr hx h k hk9]
      rfl
  · have hsm : ¬ d ≤ x + r := h
    have hsmall : decide (d ≤ x + r) = false := decide_eq_false hsm
    have hs : x + r < d := by omega
    have hk7 : k < 7 := by rw [hlen, if_neg h] at hk; exact hk
    cases shift
    · change (w4Steps (decide (d ≤ x + r)))[k]? = _
      rw [hsmall, w4Steps_false_lookup hr hx hs k hk7]
      congr 1
      rw [w4_cols_val hr hx false (hk := by rw [w4_specs_len false hx, if_neg h]; exact hk7)]
      simp [w4Cols, w4Off]
    · change (w4Shift (decide (d ≤ x + r)))[k]? = some (w4SpecAt d r (w4Cols true d r x k))
      rw [hsmall, w4Shift_false_lookup hr hx hs k hk7]
      rfl

theorem w4Col_step (d r x k : ℕ) :
    w4Col d r x (k+1) = (w4Col d r x k + (3*d+r)) % (7*d+2*r) := rfl

theorem w4Cut_step {d r x k : ℕ} (hx : x < d) (hk : 1 ≤ k) :
    w4Cut d r x (k+1) = (w4Cut d r x k + (3*d+r)) % (7*d+2*r) := by
  have hHd : x % (7*d+2*r) = x := Nat.mod_eq_of_lt (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases k with
  | zero =>
    change w4Col d r x 0 = ((x + (4*d+r)) + (3*d+r)) % (7*d+2*r)
    rw [show x + (4*d+r) + (3*d+r) = x + (7*d+2*r) by omega, Nat.add_mod_right, hHd]
    rfl
  | succ k => rfl

theorem w4_col_lt {d r x k : ℕ} (hr : r < d) (hx : x < d) (hk : k < (if d ≤ x + r then 9 else 7)) :
    w4Col d r x k < 7*d+2*r := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := w4Col_vals (x:=x) hr hx
  by_cases h : d ≤ x + r
  · rw [if_pos h] at hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    all_goals omega
  · rw [if_neg h] at hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals omega

theorem w4_cut_lt {d r x k : ℕ} (hr : r < d) (hx : x < d) (hk : k < (if d ≤ x + r then 9 else 7)) :
    w4Cut d r x k < 7*d+2*r := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := w4Cut_vals (x:=x) hr hx
  by_cases h : d ≤ x + r
  · rw [if_pos h] at hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    all_goals omega
  · rw [if_neg h] at hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals omega

theorem w4_template {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) {x : ℕ} (hx : x < d) :
    let f := w4Cols shift d r x
    let ps := w4Specs shift d r x
    f ps.length = w4Cols shift d r ((x+r)%d) 0 ∧
    ∀ k < ps.length, f k < 7*d+2*r ∧ ps[k]? = some (w4SpecAt d r (f k)) ∧
      f (k+1) = (f k+(3*d+r))%(7*d+2*r) := by
  intro f ps
  refine ⟨?_, ?_⟩
  · simp only [f, ps]; rw [w4_specs_len shift hx]
    exact w4_cols_wrap hr hx shift
  · intro k hk
    refine ⟨?_, w4_spec_lookup hr hx shift hk, ?_⟩
    · have hk' : k < if d ≤ x + r then 9 else 7 := by rw [← w4_specs_len shift hx]; exact hk
      cases shift
      · exact w4_col_lt hr hx hk'
      · exact w4_cut_lt hr hx hk'
    · rcases (by omega : k = 0 ∨ 1 ≤ k) with hk0 | hk1
      · subst hk0
        cases shift
        · exact w4Col_step d r x 0
        · change w4Cut d r x 1 = (w4Cut d r x 0 + (3*d+r)) % (7*d+2*r)
          rw [(w4Cut_vals (x:=x) hr hx).2.1, (w4Cut_vals (x:=x) hr hx).1,
            show x + d + (3*d+r) = x + (4*d+r) by omega, Nat.mod_eq_of_lt (by omega)]
      · cases shift
        · exact w4Col_step d r x k
        · exact w4Cut_step hx hk1

theorem w4_orbit {d r : ℕ} (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) {x : ℕ} (hx : x < d) :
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

theorem w4_carry {d r u : ℕ} (hr : r < d) (hu : u < 7*d+2*r) :
    let H := 7*d+2*r
    let U := (u+(3*d+r))%H
    let c := if 4*d+r ≤ u then 1 else 0
    u + (3*d+r) = U + H*c ∧ U + (4*d+r) = u + H*(1-c) ∧ c < 2 := by
  intro H U c
  have hn : (u + (3*d+r)) % (7*d+2*r) = if 4*d+r ≤ u then u - (4*d+r) else u + (3*d+r) := by
    have := w4_next (a:=3*d+r) (b:=4*d+r) (u:=u) (by omega : u < (3*d+r)+(4*d+r))
    rw [show (3*d+r)+(4*d+r) = 7*d+2*r by omega] at this
    exact this
  by_cases h : 4*d+r ≤ u
  · have hc : c = 1 := by simp only [c, if_pos h]
    have hU : U = u - (4*d+r) := by
      show (u + (3*d+r)) % H = u - (4*d+r)
      rw [show H = 7*d+2*r from rfl, hn, if_pos h]
    rw [hc, hU]; omega
  · have hc : c = 0 := by simp only [c, if_neg h]
    have hU : U = u + (3*d+r) := by
      show (u + (3*d+r)) % H = u + (3*d+r)
      rw [show H = 7*d+2*r from rfl, hn, if_neg h]
    have : ¬ 4*d+r ≤ u := h
    rw [hc, hU]; omega

theorem w4_layer {d r : ℕ} (hp : 0 < r) (hr : r < d) {u i j s : ℕ} (hu : u < 7*d+2*r) :
    let H := 7*d+2*r
    let p := w4SpecAt d r u
    w4Arc (3*d+r) (4*d+r) (u+H*i) ((u+(3*d+r))%H+H*j) s ↔
      s < 2 ∧ i+p.2.2 = j+s := by
  intro H p
  have hH : 0 < H := by omega
  obtain ⟨hc1, hc2, hc3⟩ := w4_carry (d:=d) (r:=r) hr hu
  have hp22 : p.2.2 = (if 4*d+r ≤ u then 1 else 0) := rfl
  have hc1' : u + (3*d+r) = (u+(3*d+r))%H + H*(if 4*d+r ≤ u then 1 else 0) := hc1
  have hc2' : (u+(3*d+r))%H + (4*d+r) = u + H*(1 - (if 4*d+r ≤ u then 1 else 0)) := hc2
  set U := (u+(3*d+r))%H
  set c := (if 4*d+r ≤ u then 1 else 0)
  have hA : u + H*i + (3*d+r) = U + H*(i + c) := by
    calc u + H*i + (3*d+r) = (u + (3*d+r)) + H*i := by omega
      _ = (U + H*c) + H*i := by rw [hc1']
      _ = U + (H*c + H*i) := by rw [Nat.add_assoc]
      _ = U + H*(i + c) := by rw [Nat.mul_add, Nat.add_comm (H*c) (H*i)]
  have hB : U + H*j + (4*d+r) = u + H*((1-c) + j) := by
    calc U + H*j + (4*d+r) = (U + (4*d+r)) + H*j := by omega
      _ = (u + H*(1-c)) + H*j := by rw [hc2']
      _ = u + (H*(1-c) + H*j) := by rw [Nat.add_assoc]
      _ = u + H*((1-c) + j) := by rw [Nat.mul_add]
  unfold w4Arc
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

theorem w4_sources_inj {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool)
    {x y k l : ℕ} (hx : x < d) (hy : y < d)
    (hk : k < (w4Specs shift d r x).length) (hl : l < (w4Specs shift d r y).length)
    (he : x + w4Off d r shift k = y + w4Off d r shift l) :
    x = y ∧ k = l := by
  have hln : (w4Specs shift d r x).length = if d ≤ x + r then 9 else 7 := w4_specs_len shift hx
  have hln' : (w4Specs shift d r y).length = if d ≤ y + r then 9 else 7 := w4_specs_len shift hy
  rw [hln] at hk; rw [hln'] at hl
  have hk9 : k < 9 := by split at hk <;> omega
  have hl9 : l < 9 := by split at hl <;> omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 := by omega
    all_goals
      cases shift
      · simp only [Bool.false_eq_true, ↓reduceIte, w4Off, w4OffCol] at he
        split at hk <;> split at hl <;> omega
      · simp only [↓reduceIte, w4Off, w4OffCol] at he
        split at hk <;> split at hl <;> omega

theorem w4_sources_count {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ∑ x ∈ Finset.range d, (w4Specs shift d r x).length = 7*d+2*r := by
  have hsplit : ∀ x ∈ Finset.range d,
      (w4Specs shift d r x).length = 7 + (if d ≤ x + r then 2 else 0) := by
    intro x hx
    rw [w4_specs_len shift (Finset.mem_range.mp hx)]
    split <;> omega
  have hcongr : (Finset.sum (Finset.range d) fun x => (w4Specs shift d r x).length)
      = Finset.sum (Finset.range d) fun x => (7 + (if d ≤ x + r then 2 else 0)) :=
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

theorem w4_sources_card {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ((Finset.range d).sigma (fun x => Finset.range (w4Specs shift d r x).length)).card
      = 7*d+2*r := by
  simp only [Finset.card_sigma, Finset.card_range]
  exact w4_sources_count hp hr shift

theorem w4_sources {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) {u : ℕ}
    (hu : u < 7*d+2*r) :
    ∃! p : ℕ × ℕ, p.1 < d ∧ p.2 < (w4Specs shift d r p.1).length ∧
      w4Cols shift d r p.1 p.2 = u := by
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range d).sigma (fun x => Finset.range (w4Specs shift d r x).length)
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 + w4Off d r shift p.2
  have hS : S.card = 7*d+2*r := w4_sources_card hp hr shift
  have hpos := hp
  have hφ_inj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
    have hp1 : p.1 < d := Finset.mem_range.mp hp.1
    have hp2 : p.2 < (w4Specs shift d r p.1).length := Finset.mem_range.mp hp.2
    have hq1 : q.1 < d := Finset.mem_range.mp hq.1
    have hq2 : q.2 < (w4Specs shift d r q.1).length := Finset.mem_range.mp hq.2
    have he' : p.1 + w4Off d r shift p.2 = q.1 + w4Off d r shift q.2 := he
    obtain ⟨h1, h2⟩ := w4_sources_inj hpos hr shift hp1 hq1 hp2 hq2 he'
    exact Sigma.ext h1 (heq_of_eq h2)
  have himg_sub : S.image φ ⊆ Finset.range (7*d+2*r) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    rw [Finset.mem_sigma] at hp
    have hp1 : p.1 < d := Finset.mem_range.mp hp.1
    rw [Finset.mem_range]
    have hp2 := Finset.mem_range.mp hp.2
    change p.1 + w4Off d r shift p.2 < _
    rw [← w4_cols_val hr hp1 shift hp2]
    exact ((w4_template hpos hr shift hp1).2 p.2 hp2).1
  have himg_card : (S.image φ).card = 7*d+2*r := by
    rw [Finset.card_image_of_injOn hφ_inj, hS]
  have himg_eq : S.image φ = Finset.range (7*d+2*r) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, Finset.card_range])
  have hu_mem : u ∈ S.image φ := by rw [himg_eq]; exact Finset.mem_range.mpr hu
  obtain ⟨p, hpS, hpv⟩ := Finset.mem_image.mp hu_mem
  rw [Finset.mem_sigma] at hpS
  have hp1 : p.1 < d := Finset.mem_range.mp hpS.1
  have hp2 : p.2 < (w4Specs shift d r p.1).length := Finset.mem_range.mp hpS.2
  have hval : w4Cols shift d r p.1 p.2 = u := by
    rw [w4_cols_val hr hp1 shift hp2]
    exact hpv
  refine ⟨(p.1, p.2), ⟨hp1, hp2, hval⟩, ?_⟩
  rintro q ⟨hq1, hq2, hqv⟩
  let qs : (Σ _ : ℕ, ℕ) := ⟨q.1, q.2⟩
  let ps : (Σ _ : ℕ, ℕ) := ⟨p.1, p.2⟩
  have hqS : qs ∈ S :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq1, Finset.mem_range.mpr hq2⟩
  have hpS' : ps ∈ S :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp1, Finset.mem_range.mpr hp2⟩
  have hφq : φ qs = u := by
    show q.1 + w4Off d r shift q.2 = u
    rw [← hqv, w4_cols_val hr hq1 shift hq2]
  have hφp : φ ps = u := by
    show p.1 + w4Off d r shift p.2 = u
    rw [← hval, w4_cols_val hr hp1 shift hp2]
  have heq := hφ_inj (Finset.mem_coe.mpr hpS') (Finset.mem_coe.mpr hqS) (by rw [hφp, hφq])
  exact congrArg (fun a : Σ _ : ℕ, ℕ => (a.1, a.2)) heq.symm

noncomputable def w4Deg {d r : ℕ} (E : w4Edges d r) (u i : ℕ) : ℕ := by
  classical
  exact ((range 2).filter (w4Use (d:=d) (r:=r) E u i)).card
noncomputable def w4Incoming {d r : ℕ} (E : w4Edges d r) (u j : ℕ) : ℕ := by
  classical
  let p := w4SpecAt d r u
  exact (((range p.1).product (range 2)).filter fun e => w4Use (d:=d) (r:=r) E u e.1 e.2 ∧ e.1+p.2.2 = j+e.2).card

private theorem w4_relcard {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    (f : ∀ a ∈ A, ∃ b ∈ B, R a b) (g : ∀ b ∈ B, ∃ a ∈ A, R a b)
    (uniq : ∀ a b c e, R a b → R c e → (a = c ↔ b = e)) : A.card = B.card := by
  choose F hF hR using f
  apply card_bij F hF
  · intro a ha c hc; exact (uniq _ _ _ _ (hR a ha) (hR c hc)).mpr
  · intro b hb
    obtain ⟨a, ha, h⟩ := g b hb
    exact ⟨a, ha, (uniq _ _ _ _ (hR a ha) h).mp rfl⟩

theorem w4_degree (hp : 0 < r) (hr : r < d) (E : w4Edges d r)
    (hE : E ⊆ (piGraph (3*d+r) (4*d+r) (w4N d r)).edgeFinset)
    {u j : ℕ} (hu : u < 7*d+2*r) (hj : j < (w4SpecAt d r u).2.1)
    (v : Fin (w4N d r)) (hv : v.val = (u+(3*d+r))%(7*d+2*r)+(7*d+2*r)*j) :
    (E.filter fun e => v ∈ e).card = w4Incoming (d:=d) (r:=r) E u j +
      w4Deg (d:=d) (r:=r) E ((u+(3*d+r))%(7*d+2*r)) j := by
  classical
  let H := 7*d+2*r
  let U := (u+(3*d+r))%H
  let p := w4SpecAt d r u
  have hH : 0 < H := by omega
  let arc := w4Arc (3*d+r) (4*d+r)
  let I := (((range p.1).product (range 2)).filter fun e => w4Use (d:=d) (r:=r) E u e.1 e.2 ∧ e.1+p.2.2 = j+e.2)
  let O := (range 2).filter (w4Use (d:=d) (r:=r) E U j)
  let R : (ℕ × ℕ) ⊕ ℕ → Sym2 (Fin (w4N d r)) → Prop := fun t e =>
    ∃ w : Fin (w4N d r), e = s(v,w) ∧ match t with
      | .inl z => w.val = u + H*z.1 ∧ arc w.val v.val z.2
      | .inr l => arc v.val w.val l
  symm
  change I.card + O.card = _
  rw [← card_disjSum]
  apply w4_relcard _ _ R
  · intro t ht
    cases t with
    | inl z =>
      rw [inl_mem_disjSum, mem_filter] at ht
      replace ht := And.intro (mem_product.mp ht.1) ht.2
      obtain ⟨⟨_, hs⟩, ⟨b, hb, a, c, ha, hc, he⟩, hz⟩ := ht
      have h : arc a.val v.val z.2 := by
        rw [ha, hv]; exact (w4_layer hp hr hu).mpr ⟨mem_range.mp hs, hz⟩
      have ec : c = v := by
        apply Fin.ext; unfold arc w4Arc at h; unfold w4Arc at hb; omega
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
    obtain ⟨⟨b,l⟩, h, _⟩ := (w4_orient hp hr v w).mp adj
    cases b
    · change arc w.val v.val l at h
      have hm : (w.val+(3*d+r))%H = (u+(3*d+r))%H := by
        have eq : v.val%H = U := by rw [hv, Nat.add_mul_mod_self_left, Nat.mod_mod]
        change _ = U
        rcases h with ⟨_, h⟩|⟨_, h⟩
        · rw [h]; exact eq
        · rw [show w.val+(3*d+r) = v.val+H by omega, Nat.add_mod_right]; exact eq
      have hm' : w.val%H = u%H := Nat.ModEq.add_right_cancel' (3*d+r) (show w.val+(3*d+r) ≡ u+(3*d+r) [MOD H] from hm)
      have hu' : w.val%H = u := hm'.trans (Nat.mod_eq_of_lt hu)
      let i := w.val/H
      have hw : w.val = u + H*i := by rw [← hu']; exact (Nat.mod_add_div _ _).symm
      have hi : i < p.1 := (w4_height hu).mp (hw ▸ w.isLt : u + H*i < w4N d r)
      have hl := (w4_layer hp hr (i:=i) (j:=j) (s:=l) hu).mp (by rw [← hw, ← hv]; exact h)
      refine ⟨.inl (i,l), inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hl.1⟩, ?_, hl.2⟩), w, rfl, hw, h⟩
      exact ⟨v.val, by change arc (u+H*i) v.val l; rw [← hw]; exact h, w,v,hw,rfl,by rw [Sym2.eq_swap]; exact he⟩
    · change arc v.val w.val l at h
      have hl : l < 2 := by unfold arc w4Arc at h; omega
      refine ⟨.inr l, inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr hl, ?_⟩), w,rfl,h⟩
      exact ⟨w.val, by rw [← hv]; exact h, v,w,hv,rfl,he⟩
  · rintro a _ c _ ⟨w,rfl,hw⟩ ⟨z,rfl,hz⟩
    have eq : s(v,w) = s(v,z) ↔ w.val = z.val := by
      simp [Sym2.eq, Sym2.rel_iff', Fin.ext_iff]; omega
    rw [eq]
    cases a <;> cases c <;> simp only [arc, w4Arc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hw hz ⊢
    · rename_i a c
      constructor
      · intro h; subst c; omega
      · intro h
        have hi : a.1 = c.1 := Nat.mul_left_cancel hH (Nat.add_left_cancel (hw.1.symm.trans (h.trans hz.1)))
        exact Prod.ext hi (by omega)
    · simp; omega
    · simp; omega
    · omega


#print axioms w4_orient
#print axioms w4Col_vals
#print axioms w4Cut_vals
#print axioms w4_col9
#print axioms w4_cols_val
#print axioms w4_specs_len
#print axioms w4_specAt_small
#print axioms w4_specAt_big
#print axioms w4_specAt_cut
#print axioms w4_cols_wrap
#print axioms w4_spec_lookup
#print axioms w4Col_step
#print axioms w4Cut_step
#print axioms w4_col_lt
#print axioms w4_cut_lt
#print axioms w4_template
#print axioms w4_orbit
#print axioms w4_carry
#print axioms w4_layer
#print axioms w4_sources_inj
#print axioms w4_sources_count
#print axioms w4_sources_card
#print axioms w4_sources
#print axioms w4_degree
end Leaper
