import Proofs.Conj5W_Model
import Proofs.Leaper_Bridge

namespace Leaper
open Finset

variable {d r : ℕ}

abbrev w5N (d r : ℕ) := 10*(5*d+r)-d
abbrev w5Edges (d r : ℕ) := Finset (Sym2 (Fin (w5N d r)))

def w5EdgeArc (a b v w s : ℕ) := (s = 0 ∧ v+a = w) ∨ (s = 1 ∧ w+b = v)

def w5Has {d r : ℕ} (E : w5Edges d r) (v w : ℕ) :=
  ∃ i : Fin (w5N d r), ∃ j : Fin (w5N d r), i.val = v ∧ j.val = w ∧ s(i,j) ∈ E

/-- 在源列 u、层 i、方向 s 上读边；步长 a=4d+r、b=5d+r。 -/
def w5Use {d r : ℕ} (E : w5Edges d r) (u i s : ℕ) :=
  let v := u+(9*d+2*r)*i
  ∃ w, w5EdgeArc (4*d+r) (5*d+r) v w s ∧ w5Has (d:=d) (r:=r) E v w

theorem w5_orient {d r : ℕ} (hp : 0 < r) (hr : r < d) (v w : Fin (w5N d r)) :
    (piGraph (4*d+r) (5*d+r) (w5N d r)).Adj v w ↔
    ∃! e : Bool × ℕ, if e.1 then w5EdgeArc (4*d+r) (5*d+r) v.val w.val e.2
      else w5EdgeArc (4*d+r) (5*d+r) w.val v.val e.2 := by
  have back : ∀ (bb : Bool) (ss : ℕ),
      (if bb then w5EdgeArc (4*d+r) (5*d+r) v.val w.val ss
        else w5EdgeArc (4*d+r) (5*d+r) w.val v.val ss) →
      v.val ≠ w.val ∧
      (v.val + (4*d+r) = w.val ∨ w.val + (4*d+r) = v.val ∨
        v.val + (5*d+r) = w.val ∨ w.val + (5*d+r) = v.val) := by
    intro bb ss he
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte, w5EdgeArc] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inr (Or.inl e)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl e))⟩
    · simp only [↓reduceIte, w5EdgeArc] at he
      rcases he with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact ⟨by omega, Or.inl e⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr e))⟩
  constructor
  · intro h
    rw [piGraph_adj] at h
    obtain ⟨hvw, h1 | h1 | h1 | h1⟩ := h
    · refine ⟨(true, 0), by simp [w5EdgeArc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
    · refine ⟨(false, 0), by simp [w5EdgeArc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rfl
        · omega
      · simp only [↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(false, 1), by simp [w5EdgeArc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
      · simp only [↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
    · refine ⟨(true, 1), by simp [w5EdgeArc]; omega, ?_⟩
      rintro ⟨bb, ss⟩ hb
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> omega
      · simp only [↓reduceIte, w5EdgeArc] at hb
        rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · omega
        · rfl
  · rintro ⟨⟨bb, ss⟩, he, _⟩
    rw [piGraph_adj]
    obtain ⟨hne', h4⟩ := back bb ss he
    exact ⟨Fin.val_ne_iff.mp hne', h4⟩

/-- 每步的源高、目标高、进位；按列首 u 的固有量读出（层数见 w5_height，阈值 3d）。 -/
def w5SpecAt (d r u : ℕ) : w5Spec := (if u < 4*d then 6 else 5,
  if (u+(4*d+r))%(9*d+2*r) < 4*d then 6 else 5, if 5*d+r ≤ u then 1 else 0)

def w5Cols (shift : Bool) (d r x : ℕ) := if shift then w5Cut d r x else w5Col d r x
def w5Specs (shift : Bool) (d r x : ℕ) := (if shift then w5Shift else w5Steps) (decide (d ≤ x+r))

theorem w5_specs_len {d r x : ℕ} (shift : Bool) (hx : x < d) :
    (w5Specs shift d r x).length = if d ≤ x + r then 11 else 9 := by
  by_cases h : d ≤ x+r <;> cases shift <;> simp [w5Specs,h] <;> rfl

def w5OffCol (d r : ℕ) : ℕ → ℕ
  | 1 => 4*d+r
  | 2 => 8*d+2*r
  | 3 => 3*d+r
  | 4 => 7*d+2*r
  | 5 => 2*d+r
  | 6 => 6*d+2*r
  | 7 => d+r
  | 8 => 5*d+2*r
  | 9 => r
  | 10 => 4*d+2*r
  | _ => 0

def w5Off (d r : ℕ) (shift : Bool) (k : ℕ) :=
  if shift then match k with
    | 0 => 6*d+r
    | 1 => d
    | 2 => 5*d+r
    | j+3 => w5OffCol d r j
  else w5OffCol d r k

theorem w5_cols_val {d r x k : ℕ} (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (w5Specs shift d r x).length) :
    w5Cols shift d r x k = x + w5Off d r shift k := by
  rw [w5_specs_len shift hx] at hk
  have h : k < 11 := by split at hk <;> omega
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := w5_col_vals hx hr
  have e0 : w5Col d r x 0 = x := rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  all_goals cases shift <;> simp only [w5Cols, w5Off, w5OffCol, Bool.false_eq_true, ↓reduceIte, w5Cut, e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10] <;> omega

theorem w5_cols_wrap {d r x : ℕ} (hr : r < d) (hx : x < d) (shift : Bool) :
    w5Cols shift d r x (if d ≤ x + r then 11 else 9) =
      w5Cols shift d r ((x+r)%d) 0 := by
  obtain ⟨_,_,_,_,_,e6,_,e8,e9,_⟩ := w5_col_vals hx hr
  split
  next h =>
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    cases shift
    · exact w5_col11 hx hr h
    · change w5Col d r x 8 = x+r-d+(6*d+r)
      omega
  next h =>
    rw [Nat.mod_eq_of_lt (by omega)]
    cases shift
    · exact e9
    · change w5Col d r x 6 = x+r+(6*d+r)
      omega

private theorem spec_false_true {d r x k : ℕ} (hr : r < d) (hx : x < d) (h : d ≤ x+r) (hk : k < 11) :
    (w5Steps true)[k]? = some (w5SpecAt d r (x+w5Off d r false k)) := by
  have nextCol (u : ℕ) (hu : u < 9*d+2*r) :
      (u+(4*d+r))%(9*d+2*r) = if 5*d+r ≤ u then u-(5*d+r) else u+(4*d+r) := by
    rw [show 9*d+2*r = 4*d+r+(5*d+r) by omega, w5_next (by omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  all_goals
    simp only [w5SpecAt, w5Off, w5OffCol, Bool.false_eq_true, ↓reduceIte]
    rw [nextCol _ (by omega)]
    split_ifs <;> first | rfl | omega

private theorem spec_false_false {d r x k : ℕ} (hr : r < d) (hx : x < d) (h : ¬ d ≤ x+r) (hk : k < 9) :
    (w5Steps false)[k]? = some (w5SpecAt d r (x+w5Off d r false k)) := by
  have nextCol (u : ℕ) (hu : u < 9*d+2*r) :
      (u+(4*d+r))%(9*d+2*r) = if 5*d+r ≤ u then u-(5*d+r) else u+(4*d+r) := by
    rw [show 9*d+2*r = 4*d+r+(5*d+r) by omega, w5_next (by omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  all_goals
    simp only [w5SpecAt, w5Off, w5OffCol, Bool.false_eq_true, ↓reduceIte]
    rw [nextCol _ (by omega)]
    split_ifs <;> first | rfl | omega

private theorem spec_true_true {d r x k : ℕ} (hr : r < d) (hx : x < d) (h : d ≤ x+r) (hk : k < 11) :
    (w5Shift true)[k]? = some (w5SpecAt d r (x+w5Off d r true k)) := by
  have nextCol (u : ℕ) (hu : u < 9*d+2*r) :
      (u+(4*d+r))%(9*d+2*r) = if 5*d+r ≤ u then u-(5*d+r) else u+(4*d+r) := by
    rw [show 9*d+2*r = 4*d+r+(5*d+r) by omega, w5_next (by omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  all_goals
    simp only [w5SpecAt, w5Off, w5OffCol, Bool.false_eq_true, ↓reduceIte]
    rw [nextCol _ (by omega)]
    split_ifs <;> first | rfl | omega

private theorem spec_true_false {d r x k : ℕ} (hr : r < d) (hx : x < d) (h : ¬ d ≤ x+r) (hk : k < 9) :
    (w5Shift false)[k]? = some (w5SpecAt d r (x+w5Off d r true k)) := by
  have nextCol (u : ℕ) (hu : u < 9*d+2*r) :
      (u+(4*d+r))%(9*d+2*r) = if 5*d+r ≤ u then u-(5*d+r) else u+(4*d+r) := by
    rw [show 9*d+2*r = 4*d+r+(5*d+r) by omega, w5_next (by omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  all_goals
    simp only [w5SpecAt, w5Off, w5OffCol, Bool.false_eq_true, ↓reduceIte]
    rw [nextCol _ (by omega)]
    split_ifs <;> first | rfl | omega

theorem w5_spec_lookup {d r x k : ℕ} (hr : r < d) (hx : x < d) (shift : Bool)
    (hk : k < (w5Specs shift d r x).length) :
    (w5Specs shift d r x)[k]? = some (w5SpecAt d r (w5Cols shift d r x k)) := by
  rw [w5_cols_val hr hx shift hk]
  rw [w5_specs_len shift hx] at hk
  by_cases h : d ≤ x+r
  · rw [if_pos h] at hk
    simp only [w5Specs, decide_eq_true h]
    cases shift
    · exact spec_false_true hr hx h hk
    · exact spec_true_true hr hx h hk
  · rw [if_neg h] at hk
    simp only [w5Specs, decide_eq_false h]
    cases shift
    · exact spec_false_false hr hx h hk
    · exact spec_true_false hr hx h hk

theorem w5Col_step (d r x k : ℕ) :
    w5Col d r x (k+1) = (w5Col d r x k + (4*d+r)) % (9*d+2*r) := rfl

theorem w5Cut_step {d r x k : ℕ} (hx : x < d) (hk : 1 ≤ k) :
    w5Cut d r x (k+1) = (w5Cut d r x k + (4*d+r)) % (9*d+2*r) := by
  match k with
  | 0 => omega
  | 1 =>
    change x+(5*d+r) = (x+d+(4*d+r))%(9*d+2*r)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | 2 =>
    change x = (x+(5*d+r)+(4*d+r))%(9*d+2*r)
    rw [show x+(5*d+r)+(4*d+r) = x+(9*d+2*r) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  | _+3 => rfl

theorem w5_col_lt {d r x k : ℕ} (hr : r < d) (hx : x < d) (hk : k < (if d ≤ x + r then 11 else 9)) :
    w5Col d r x k < 9*d+2*r := by
  cases k
  · change x < _; omega
  · rw [w5Col_step]; exact Nat.mod_lt _ (by omega)

theorem w5_cut_lt {d r x k : ℕ} (hr : r < d) (hx : x < d) (hk : k < (if d ≤ x + r then 11 else 9)) :
    w5Cut d r x k < 9*d+2*r := by
  match k with
  | 0 => change x+(6*d+r) < _; omega
  | 1 => change x+d < _; omega
  | 2 => change x+(5*d+r) < _; omega
  | k+3 => exact w5_col_lt hr hx (k:=k) (by omega)

theorem w5_template {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) {x : ℕ} (hx : x < d) :
    let f := w5Cols shift d r x
    let ps := w5Specs shift d r x
    f ps.length = w5Cols shift d r ((x+r)%d) 0 ∧
    ∀ k < ps.length, f k < 9*d+2*r ∧ ps[k]? = some (w5SpecAt d r (f k)) ∧
      f (k+1) = (f k+(4*d+r))%(9*d+2*r) := by
  intro f ps
  refine ⟨?_, ?_⟩
  · simp only [f, ps]; rw [w5_specs_len shift hx]
    exact w5_cols_wrap hr hx shift
  · intro k hk
    refine ⟨?_, w5_spec_lookup hr hx shift hk, ?_⟩
    · have hk' : k < if d ≤ x + r then 11 else 9 := by rw [← w5_specs_len shift hx]; exact hk
      cases shift
      · exact w5_col_lt hr hx hk'
      · exact w5_cut_lt hr hx hk'
    · rcases (by omega : k = 0 ∨ 1 ≤ k) with hk0 | hk1
      · subst hk0
        cases shift
        · exact w5Col_step d r x 0
        · change x+d = (x+(6*d+r)+(4*d+r))%(9*d+2*r)
          rw [show x+(6*d+r)+(4*d+r) = x+d+(9*d+2*r) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · cases shift
        · exact w5Col_step d r x k
        · exact w5Cut_step hx hk1

theorem w5_orbit {d r : ℕ} (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d) {x : ℕ} (hx : x < d) :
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

theorem w5_carry {d r u : ℕ} (hr : r < d) (hu : u < 9*d+2*r) :
    let H := 9*d+2*r
    let U := (u+(4*d+r))%H
    let c := if 5*d+r ≤ u then 1 else 0
    u + (4*d+r) = U + H*c ∧ U + (5*d+r) = u + H*(1-c) ∧ c < 2 := by
  intro H U c
  have hn : (u + (4*d+r)) % (9*d+2*r) = if 5*d+r ≤ u then u - (5*d+r) else u + (4*d+r) := by
    have := w5_next (a:=4*d+r) (b:=5*d+r) (u:=u) (by omega : u < (4*d+r)+(5*d+r))
    rw [show (4*d+r)+(5*d+r) = 9*d+2*r by omega] at this
    exact this
  by_cases h : 5*d+r ≤ u
  · have hc : c = 1 := by simp only [c, if_pos h]
    have hU : U = u - (5*d+r) := by
      show (u + (4*d+r)) % H = u - (5*d+r)
      rw [show H = 9*d+2*r from rfl, hn, if_pos h]
    rw [hc, hU]; omega
  · have hc : c = 0 := by simp only [c, if_neg h]
    have hU : U = u + (4*d+r) := by
      show (u + (4*d+r)) % H = u + (4*d+r)
      rw [show H = 9*d+2*r from rfl, hn, if_neg h]
    have : ¬ 5*d+r ≤ u := h
    rw [hc, hU]; omega

theorem w5_layer {d r : ℕ} (hp : 0 < r) (hr : r < d) {u i j s : ℕ} (hu : u < 9*d+2*r) :
    let H := 9*d+2*r
    let p := w5SpecAt d r u
    w5EdgeArc (4*d+r) (5*d+r) (u+H*i) ((u+(4*d+r))%H+H*j) s ↔
      s < 2 ∧ i+p.2.2 = j+s := by
  intro H p
  have hH : 0 < H := by omega
  obtain ⟨hc1, hc2, hc3⟩ := w5_carry (d:=d) (r:=r) hr hu
  have hp22 : p.2.2 = (if 5*d+r ≤ u then 1 else 0) := rfl
  have hc1' : u + (4*d+r) = (u+(4*d+r))%H + H*(if 5*d+r ≤ u then 1 else 0) := hc1
  have hc2' : (u+(4*d+r))%H + (5*d+r) = u + H*(1 - (if 5*d+r ≤ u then 1 else 0)) := hc2
  set U := (u+(4*d+r))%H
  set c := (if 5*d+r ≤ u then 1 else 0)
  have hA : u + H*i + (4*d+r) = U + H*(i + c) := by
    calc u + H*i + (4*d+r) = (u + (4*d+r)) + H*i := by omega
      _ = (U + H*c) + H*i := by rw [hc1']
      _ = U + (H*c + H*i) := by rw [Nat.add_assoc]
      _ = U + H*(i + c) := by rw [Nat.mul_add, Nat.add_comm (H*c) (H*i)]
  have hB : U + H*j + (5*d+r) = u + H*((1-c) + j) := by
    calc U + H*j + (5*d+r) = (U + (5*d+r)) + H*j := by omega
      _ = (u + H*(1-c)) + H*j := by rw [hc2']
      _ = u + (H*(1-c) + H*j) := by rw [Nat.add_assoc]
      _ = u + H*((1-c) + j) := by rw [Nat.mul_add]
  unfold w5EdgeArc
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

theorem w5_sources_inj {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool)
    {x y k l : ℕ} (hx : x < d) (hy : y < d)
    (hk : k < (w5Specs shift d r x).length) (hl : l < (w5Specs shift d r y).length)
    (he : x + w5Off d r shift k = y + w5Off d r shift l) :
    x = y ∧ k = l := by
  have hln : (w5Specs shift d r x).length = if d ≤ x + r then 11 else 9 := w5_specs_len shift hx
  have hln' : (w5Specs shift d r y).length = if d ≤ y + r then 11 else 9 := w5_specs_len shift hy
  rw [hln] at hk; rw [hln'] at hl
  have hk9 : k < 11 := by split at hk <;> omega
  have hl9 : l < 11 := by split at hl <;> omega
  have h1 : 9 ≤ k → d ≤ x+r := by split at hk <;> omega
  have h2 : 9 ≤ l → d ≤ y+r := by split at hl <;> omega
  clear hk hl hln hln'
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 := by omega
    all_goals
      cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte, w5Off, w5OffCol] at he <;> omega

theorem w5_sources_count {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ∑ x ∈ Finset.range d, (w5Specs shift d r x).length = 9*d+2*r := by
  have hsplit : ∀ x ∈ Finset.range d,
      (w5Specs shift d r x).length = 9 + (if d ≤ x + r then 2 else 0) := by
    intro x hx
    rw [w5_specs_len shift (Finset.mem_range.mp hx)]
    split <;> omega
  have hcongr : (Finset.sum (Finset.range d) fun x => (w5Specs shift d r x).length)
      = Finset.sum (Finset.range d) fun x => (9 + (if d ≤ x + r then 2 else 0)) :=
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

theorem w5_sources_card {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) :
    ((Finset.range d).sigma (fun x => Finset.range (w5Specs shift d r x).length)).card
      = 9*d+2*r := by
  simp only [Finset.card_sigma, Finset.card_range]
  exact w5_sources_count hp hr shift

theorem w5_sources {d r : ℕ} (hp : 0 < r) (hr : r < d) (shift : Bool) {u : ℕ}
    (hu : u < 9*d+2*r) :
    ∃! p : ℕ × ℕ, p.1 < d ∧ p.2 < (w5Specs shift d r p.1).length ∧
      w5Cols shift d r p.1 p.2 = u := by
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range d).sigma (fun x => Finset.range (w5Specs shift d r x).length)
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 + w5Off d r shift p.2
  have hS : S.card = 9*d+2*r := w5_sources_card hp hr shift
  have hpos := hp
  have hφ_inj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
    have hp1 : p.1 < d := Finset.mem_range.mp hp.1
    have hp2 : p.2 < (w5Specs shift d r p.1).length := Finset.mem_range.mp hp.2
    have hq1 : q.1 < d := Finset.mem_range.mp hq.1
    have hq2 : q.2 < (w5Specs shift d r q.1).length := Finset.mem_range.mp hq.2
    have he' : p.1 + w5Off d r shift p.2 = q.1 + w5Off d r shift q.2 := he
    obtain ⟨h1, h2⟩ := w5_sources_inj hpos hr shift hp1 hq1 hp2 hq2 he'
    exact Sigma.ext h1 (heq_of_eq h2)
  have himg_sub : S.image φ ⊆ Finset.range (9*d+2*r) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    rw [Finset.mem_sigma] at hp
    have hp1 : p.1 < d := Finset.mem_range.mp hp.1
    rw [Finset.mem_range]
    have hp2 := Finset.mem_range.mp hp.2
    change p.1 + w5Off d r shift p.2 < _
    rw [← w5_cols_val hr hp1 shift hp2]
    exact ((w5_template hpos hr shift hp1).2 p.2 hp2).1
  have himg_card : (S.image φ).card = 9*d+2*r := by
    rw [Finset.card_image_of_injOn hφ_inj, hS]
  have himg_eq : S.image φ = Finset.range (9*d+2*r) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, Finset.card_range])
  have hu_mem : u ∈ S.image φ := by rw [himg_eq]; exact Finset.mem_range.mpr hu
  obtain ⟨p, hpS, hpv⟩ := Finset.mem_image.mp hu_mem
  rw [Finset.mem_sigma] at hpS
  have hp1 : p.1 < d := Finset.mem_range.mp hpS.1
  have hp2 : p.2 < (w5Specs shift d r p.1).length := Finset.mem_range.mp hpS.2
  have hval : w5Cols shift d r p.1 p.2 = u := by
    rw [w5_cols_val hr hp1 shift hp2]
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
    show q.1 + w5Off d r shift q.2 = u
    rw [← hqv, w5_cols_val hr hq1 shift hq2]
  have hφp : φ ps = u := by
    show p.1 + w5Off d r shift p.2 = u
    rw [← hval, w5_cols_val hr hp1 shift hp2]
  have heq := hφ_inj (Finset.mem_coe.mpr hpS') (Finset.mem_coe.mpr hqS) (by rw [hφp, hφq])
  exact congrArg (fun a : Σ _ : ℕ, ℕ => (a.1, a.2)) heq.symm

noncomputable def w5Deg {d r : ℕ} (E : w5Edges d r) (u i : ℕ) : ℕ := by
  classical
  exact ((range 2).filter (w5Use (d:=d) (r:=r) E u i)).card
noncomputable def w5Incoming {d r : ℕ} (E : w5Edges d r) (u j : ℕ) : ℕ := by
  classical
  let p := w5SpecAt d r u
  exact (((range p.1).product (range 2)).filter fun e => w5Use (d:=d) (r:=r) E u e.1 e.2 ∧ e.1+p.2.2 = j+e.2).card

private theorem w5_relcard {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    (f : ∀ a ∈ A, ∃ b ∈ B, R a b) (g : ∀ b ∈ B, ∃ a ∈ A, R a b)
    (uniq : ∀ a b c e, R a b → R c e → (a = c ↔ b = e)) : A.card = B.card := by
  choose F hF hR using f
  apply card_bij F hF
  · intro a ha c hc; exact (uniq _ _ _ _ (hR a ha) (hR c hc)).mpr
  · intro b hb
    obtain ⟨a, ha, h⟩ := g b hb
    exact ⟨a, ha, (uniq _ _ _ _ (hR a ha) h).mp rfl⟩

theorem w5_degree (hp : 0 < r) (hr : r < d) (E : w5Edges d r)
    (hE : E ⊆ (piGraph (4*d+r) (5*d+r) (w5N d r)).edgeFinset)
    {u j : ℕ} (hu : u < 9*d+2*r) (hj : j < (w5SpecAt d r u).2.1)
    (v : Fin (w5N d r)) (hv : v.val = (u+(4*d+r))%(9*d+2*r)+(9*d+2*r)*j) :
    (E.filter fun e => v ∈ e).card = w5Incoming (d:=d) (r:=r) E u j +
      w5Deg (d:=d) (r:=r) E ((u+(4*d+r))%(9*d+2*r)) j := by
  classical
  let H := 9*d+2*r
  let U := (u+(4*d+r))%H
  let p := w5SpecAt d r u
  have hH : 0 < H := by omega
  let arc := w5EdgeArc (4*d+r) (5*d+r)
  let I := (((range p.1).product (range 2)).filter fun e => w5Use (d:=d) (r:=r) E u e.1 e.2 ∧ e.1+p.2.2 = j+e.2)
  let O := (range 2).filter (w5Use (d:=d) (r:=r) E U j)
  let R : (ℕ × ℕ) ⊕ ℕ → Sym2 (Fin (w5N d r)) → Prop := fun t e =>
    ∃ w : Fin (w5N d r), e = s(v,w) ∧ match t with
      | .inl z => w.val = u + H*z.1 ∧ arc w.val v.val z.2
      | .inr l => arc v.val w.val l
  symm
  change I.card + O.card = _
  rw [← card_disjSum]
  apply w5_relcard _ _ R
  · intro t ht
    cases t with
    | inl z =>
      rw [inl_mem_disjSum, mem_filter] at ht
      replace ht := And.intro (mem_product.mp ht.1) ht.2
      obtain ⟨⟨_, hs⟩, ⟨b, hb, a, c, ha, hc, he⟩, hz⟩ := ht
      have h : arc a.val v.val z.2 := by
        rw [ha, hv]; exact (w5_layer hp hr hu).mpr ⟨mem_range.mp hs, hz⟩
      have ec : c = v := by
        apply Fin.ext; unfold arc w5EdgeArc at h; unfold w5EdgeArc at hb; omega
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
    obtain ⟨⟨b,l⟩, h, _⟩ := (w5_orient hp hr v w).mp adj
    cases b
    · change arc w.val v.val l at h
      have hm : (w.val+(4*d+r))%H = (u+(4*d+r))%H := by
        have eq : v.val%H = U := by rw [hv, Nat.add_mul_mod_self_left, Nat.mod_mod]
        change _ = U
        rcases h with ⟨_, h⟩|⟨_, h⟩
        · rw [h]; exact eq
        · rw [show w.val+(4*d+r) = v.val+H by omega, Nat.add_mod_right]; exact eq
      have hm' : w.val%H = u%H := Nat.ModEq.add_right_cancel' (4*d+r) (show w.val+(4*d+r) ≡ u+(4*d+r) [MOD H] from hm)
      have hu' : w.val%H = u := hm'.trans (Nat.mod_eq_of_lt hu)
      let i := w.val/H
      have hw : w.val = u + H*i := by rw [← hu']; exact (Nat.mod_add_div _ _).symm
      have hi : i < p.1 := (w5_height hu).mp (hw ▸ w.isLt : u + H*i < w5N d r)
      have hl := (w5_layer hp hr (i:=i) (j:=j) (s:=l) hu).mp (by rw [← hw, ← hv]; exact h)
      refine ⟨.inl (i,l), inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hl.1⟩, ?_, hl.2⟩), w, rfl, hw, h⟩
      exact ⟨v.val, by change arc (u+H*i) v.val l; rw [← hw]; exact h, w,v,hw,rfl,by rw [Sym2.eq_swap]; exact he⟩
    · change arc v.val w.val l at h
      have hl : l < 2 := by unfold arc w5EdgeArc at h; omega
      refine ⟨.inr l, inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr hl, ?_⟩), w,rfl,h⟩
      exact ⟨w.val, by rw [← hv]; exact h, v,w,hv,rfl,he⟩
  · rintro a _ c _ ⟨w,rfl,hw⟩ ⟨z,rfl,hz⟩
    have eq : s(v,w) = s(v,z) ↔ w.val = z.val := by
      simp [Sym2.eq, Sym2.rel_iff', Fin.ext_iff]; omega
    rw [eq]
    cases a <;> cases c <;> simp only [arc, w5EdgeArc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hw hz ⊢
    · rename_i a c
      constructor
      · intro h; subst c; omega
      · intro h
        have hi : a.1 = c.1 := Nat.mul_left_cancel hH (Nat.add_left_cancel (hw.1.symm.trans (h.trans hz.1)))
        exact Prod.ext hi (by omega)
    · simp; omega
    · simp; omega
    · omega


#print axioms w5_orient
#print axioms w5_cols_val
#print axioms w5_specs_len
#print axioms w5_cols_wrap
#print axioms w5_spec_lookup
#print axioms w5Col_step
#print axioms w5Cut_step
#print axioms w5_col_lt
#print axioms w5_cut_lt
#print axioms w5_template
#print axioms w5_orbit
#print axioms w5_carry
#print axioms w5_layer
#print axioms w5_sources_inj
#print axioms w5_sources_count
#print axioms w5_sources_card
#print axioms w5_sources
#print axioms w5_degree
end Leaper
