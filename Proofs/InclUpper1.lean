import Proofs.InclUtil
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic

open Incl InclUpperAux

namespace InclUpper

variable {V : Type*} [DecidableEq V] [Fintype V]
/-- The subwalk between positions x and y (x <= y). -/
def seg (w : List V) (x y : Nat) : List V := (w.drop x).take (y - x)

def window (n : Nat) (w : List V) (k : Nat) : List V := (w.drop (k * n)).take n

theorem seg_length {w : List V} {x y : Nat} (hxy : x <= y) (hy : y <= w.length) :
    (seg w x y).length = y - x := by
  unfold seg
  rw [List.length_take, List.length_drop]
  omega

theorem wend_seg_pos {j : V} {w : List V} {x y : Nat} (hxy : x <= y) (hy : y <= w.length) :
    wend (pos j w x) (seg w x y) = pos j w y := by
  have h := pos_gap j w (a := x) (m := y - x) (by omega)
  rw [Nat.add_sub_cancel' hxy] at h
  unfold seg
  exact h.symm

/-- seg w x y is the drop-then-take I use everywhere; keep it as the definition. -/
theorem seg_append {w : List V} {x y z : Nat} (hxy : x <= y) (hyz : y <= z) :
    seg w x y ++ seg w y z = seg w x z := by
  unfold seg
  have h1 : (w.drop x).take ((y - x) + (z - y)) = (w.drop x).take (y - x) ++ ((w.drop x).drop (y - x)).take (z - y) :=
    take_add_eq (y - x) (z - y) (w.drop x)
  have h2 : (z - x) = (y - x) + (z - y) := by omega
  rw [h2, h1, List.drop_drop]
  have e : x + (y - x) = y := by omega
  rw [e]

theorem take_eq_append_seg {w : List V} {x y : Nat} (hxy : x <= y) (hy : y <= w.length) :
    w.take y = w.take x ++ seg w x y := by
  unfold seg
  conv_rhs => rw [← take_add_eq x (y - x) w, Nat.add_sub_cancel' hxy]

theorem drop_eq_append_seg {w : List V} {x y : Nat} (hy : y <= w.length) (hxy : x <= y) :
    w.drop x = seg w x y ++ w.drop y := by
  unfold seg
  conv_lhs => rw [← List.take_append_drop (y - x) (w.drop x)]
  rw [List.drop_drop]
  congr 2; omega

theorem window_length {n : Nat} {w : List V} {k : Nat} (hk : (k + 1) * n <= w.length) :
    (window n w k).length = n := by
  unfold window
  rw [List.length_take, List.length_drop]
  have h2 : (k + 1) * n = k * n + n := by ring
  omega

theorem window_eq_seg {n : Nat} {w : List V} {k : Nat} :
    window n w k = seg w (k * n) (k * n + n) := by
  unfold window seg
  rw [Nat.add_sub_cancel_left]

theorem wend_window {n : Nat} {j : V} {w : List V} {k : Nat} (hk : (k + 1) * n <= w.length) :
    wend (pos j w (k * n)) (window n w k) = pos j w ((k + 1) * n) := by
  rw [window_eq_seg]
  have h2 : (k + 1) * n = k * n + n := by ring
  have h3 : k * n + n <= w.length := by omega
  rw [h2]
  exact wend_seg_pos (by omega) h3

theorem seg_take {w : List V} {x y m : Nat} (h : m <= y - x) :
    (seg w x y).take m = seg w x (x + m) := by
  unfold seg
  rw [List.take_take, min_eq_left h, Nat.add_sub_cancel_left]

theorem pos_window_local {n : Nat} {j : V} {w : List V} {k t : Nat} (ht : t <= n)
    (hk : (k + 1) * n <= w.length) :
    pos (pos j w (k * n)) (window n w k) t = pos j w (k * n + t) := by
  have h2 : (k + 1) * n = k * n + n := by ring
  have hfa : k * n + t <= w.length := by omega
  have ht2 : t <= (k * n + n) - k * n := by omega
  unfold pos
  rw [window_eq_seg, seg_take ht2]
  exact wend_seg_pos (by omega) hfa

theorem seg_drop {w : List V} {x y m : Nat} (h : m <= y - x) :
    (seg w x y).drop m = seg w (x + m) y := by
  unfold seg
  rw [List.drop_take, List.drop_drop]
  congr 1
  omega

theorem seg_drop_eq {w : List V} {x y t : Nat} (h1 : x + t <= y) :
    (seg w x y).drop t = seg w (x + t) y := seg_drop (by omega)

theorem kept_seg_del {j : V} {w : List V} {a b : Nat} (hab : a < b)
    (hb : b <= w.length) (hclosed : pos j w a = pos j w b) :
    Kept j (w.take a ++ w.drop b) w :=
  kept_delSeg (le_of_lt hab) hb hclosed

theorem kept_append_drop {j : V} {w : List V} {a b : Nat} (hab : a <= b)
    (hb : b <= w.length) (hclosed : pos j w a = pos j w b) :
    Kept j (w.take a ++ w.drop b) w :=
  kept_delSeg hab hb hclosed

theorem length_append_drop {w : List V} {a b : Nat} (hab : a <= b) (hb : b <= w.length) :
    (w.take a ++ w.drop b).length = w.length - (b - a) :=
  length_delSeg hab hb

/-- Delete one closed segment from a walk; returns the shortened walk. -/
def delSegList (w : List V) (a b : Nat) : List V := w.take a ++ w.drop b

theorem delSegList_length {w : List V} {a b : Nat} (hab : a <= b) (hb : b <= w.length) :
    (delSegList w a b).length = w.length - (b - a) := length_delSeg hab hb

theorem kept_delSegList {j : V} {w : List V} {a b : Nat} (hab : a <= b)
    (hb : b <= w.length) (hclosed : pos j w a = pos j w b) :
    Kept j (delSegList w a b) w :=
  kept_delSeg hab hb hclosed

/-- Kept of deleting a segment from the middle of a concatenation. -/
theorem seg_drop_self {w : List V} {x t : Nat} :
    (seg w x (x + t)) = (w.drop x).take t := by
  unfold seg
  rw [Nat.add_sub_cancel_left]

theorem seg_zero {w : List V} {x : Nat} : seg w x x = [] := by
  unfold seg
  simp

theorem take_seg_eq {w : List V} {x y m : Nat} (h : m <= y - x) :
    (seg w x y).take m = seg w x (x + m) := seg_take h

theorem pos_succ_eq {j : V} {w : List V} {a : Nat} (ha : a < w.length) :
    pos j w (a + 1) = w[a]'(ha) := pos_succ j w a ha

/-- The vertex after t steps inside the segment starting at x equals global position. -/
theorem pos_seg_local {j : V} {w : List V} {x y t : Nat} (hxy : x <= y)
    (hy : y <= x + t) (ht : t <= y - x) (hy2 : y <= w.length) :
    pos (pos j w x) (seg w x y) t = pos j w (x + t) := by
  unfold pos
  rw [seg_take ht]
  exact wend_seg_pos (by omega) (by omega)

/-- Local segments of a block extracted by mkRep. -/
theorem seg_block_eq {j : V} {w : List V} {x a b : Nat} (ha : a <= b) (hb : b <= w.length) :
    seg w x (x + a) = (seg w x (x + b)).take a := by
  rw [seg_take (by omega : a <= (x + b) - x)]

theorem seg_block_drop {j : V} {w : List V} {x a b : Nat} (ha : a <= b) (hb : b <= w.length) :
    seg w (x + a) (x + b) = (seg w x (x + b)).drop a := by
  rw [seg_drop_self]
  unfold seg
  rw [List.drop_take, List.drop_drop]
  congr 1
  omega


/-- Deleting a closed prefix from a concatenation (kept). -/
theorem kept_del_prefix {s : V} {p t : List V} (h : wend s p = s) :
    Kept s t (p ++ t) := kept_append_closed_left h

/-- Deleting a closed suffix from a concatenation (kept). -/
theorem kept_del_suffix {s : V} {t p : List V} (h : wend (wend s t) p = wend s t) :
    Kept s t (t ++ p) := kept_append_closed_right h

/-- Generic append sublist helper. -/
theorem sublist5 {α : Type*} {a b c d e : List α} :
    (b ++ d).Sublist (a ++ b ++ c ++ d ++ e) := by
  have h1 : (b ++ d).Sublist (b ++ (c ++ d ++ e)) := by
    have t : d.Sublist (c ++ d ++ e) := by
      have t2 := List.sublist_append_left d e
      have t1 := List.sublist_append_right c (d ++ e)
      have e1 : c ++ d ++ e = c ++ (d ++ e) := by rw [List.append_assoc]
      rw [e1]
      exact t2.trans t1
    exact t.append_left b
  have h2 : (b ++ (c ++ d ++ e)).Sublist (a ++ (b ++ (c ++ d ++ e))) :=
    List.sublist_append_right a _
  have h3 : a ++ (b ++ (c ++ d ++ e)) = a ++ b ++ c ++ d ++ e := by simp only [List.append_assoc]
  rw [h3] at h2
  exact h1.trans h2

/-- (c ++ d) is a sublist of (a ++ b ++ c ++ d). -/
theorem sublist4 {α : Type*} {a b c d : List α} :
    (c ++ d).Sublist (a ++ b ++ c ++ d) := by
  have h1 : c.Sublist (b ++ c) := List.sublist_append_right b c
  have h2 : (c ++ d).Sublist (b ++ c ++ d) := by
    have hh : (c ++ d).Sublist ((b ++ c) ++ d) := List.Sublist.append_right h1 d
    have e : (b ++ c) ++ d = b ++ c ++ d := by rw [List.append_assoc]
    rwa [e] at hh
  have h3 : (b ++ c ++ d).Sublist (a ++ (b ++ c ++ d)) := List.sublist_append_right a _
  have e2 : a ++ (b ++ c ++ d) = a ++ b ++ c ++ d := by simp only [List.append_assoc]
  rw [e2] at h3
  exact h2.trans h3

/-- wend of x1++x2 started at u equals started at v, when wend v x1 = u.
    Both are wend u x2. -/
theorem wend_append_u {v u : V} {x1 x2 : List V} (hX1 : wend v x1 = u) :
    wend u (x1 ++ x2) = wend v (x1 ++ x2) := by
  cases x1 with
  | nil =>
    simp only [List.nil_append, wend_nil] at hX1 ⊢
    rw [← hX1]
  | cons y ys =>
    simp only [List.cons_append, wend_cons]

theorem edges_append_u {v u : V} {x1 x2 : List V} (hX1 : wend v x1 = u) :
    edges u (x1 ++ x2) = edges u x1 ++ edges u x2 := by
  have ew : wend u x1 = wend v x1 := by
    cases x1 with
    | nil => simp only [wend_nil] at hX1 ⊢; exact hX1.symm
    | cons y ys => simp only [wend_cons]
  have e1 : edges u (x1 ++ x2) = edges u x1 ++ edges (wend u x1) x2 := edges_append u x1 x2
  rw [e1, ew, hX1]
/-- Edges of a repeated closed walk split per copy. -/
theorem edges_repList {v : V} {X : List V} (hX : wend v X = v) (k : Nat) :
    edges v (repList X k) = (List.replicate k (edges v X)).flatten := by
  induction k with
  | zero => simp [repList]
  | succ k ih =>
    rw [repList_succ, edges_append, hX, ih, List.replicate_succ, List.flatten_cons]

/-- repList of t+2 copies: first, middle t, last. -/
theorem repList_eq {α : Type*} (E : List α) (t : Nat) :
    repList E (t + 2) = E ++ repList E t ++ E := by
  unfold repList
  have h1 : List.replicate (t + 2) E = E :: (List.replicate (t + 1) E) := by
    rw [show t + 2 = (t + 1) + 1 from by omega, List.replicate_succ]
  have h2 : List.replicate (t + 1) E = (List.replicate t E) ++ [E] := by
    rw [List.replicate_succ']
  rw [h1, List.flatten_cons, h2, List.flatten_append]
  simp [List.append_assoc]

/-- Middle-sublist: x2 ++ F ++ x1 sits inside (x1++x2) ++ F ++ (x1++x2). -/
theorem sublist_mid {α : Type*} {x1 x2 F : List α} :
    (x2 ++ F ++ x1).Sublist ((x1 ++ x2) ++ F ++ (x1 ++ x2)) := by
  have h1 : x2.Sublist (x1 ++ x2) := List.sublist_append_right x1 x2
  have h2 : (x2 ++ F).Sublist ((x1 ++ x2) ++ F) := List.Sublist.append_right h1 F
  have h2' : (x2 ++ F ++ x1).Sublist ((x1 ++ x2) ++ F ++ x1) := List.Sublist.append_right h2 x1
  have h3 : ((x1 ++ x2) ++ F ++ x1).Sublist ((x1 ++ x2) ++ F ++ (x1 ++ x2)) := by
    have hh : x1.Sublist (x1 ++ x2) := List.sublist_append_left x1 x2
    exact List.Sublist.append_left hh _
  exact h2'.trans h3

/-- Rotation for t >= 2 copies: keeping x2 ++ X^(t-2) ++ x1 ++ B1
    inside a ++ X^t ++ b ++ B1 (where the prefix before a ends at u). -/
theorem kept_rotate_ge2 {v u : V} {P B1 x1 x2 a b : List V}
    (hX1 : wend v x1 = u) (hX2 : wend u x2 = v)
    (hP : wend v P = u) (ha : wend u a = v) (hb : wend v b = u) (t : Nat) :
    Kept v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1)
      (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) := by
  have hXclosed : wend v (x1 ++ x2) = v := by rw [wend_append, hX1, hX2]
  have hrotclosed : wend u (x2 ++ x1) = u := by rw [wend_append, hX2, hX1]
  have hMidClosed : wend u (x2 ++ repList (x1 ++ x2) t ++ x1) = u := by
    have step1 : wend u (x2 ++ repList (x1 ++ x2) t ++ x1) =
        wend (wend u (x2 ++ repList (x1 ++ x2) t)) x1 := wend_append _ _ _
    have step2 : wend u (x2 ++ repList (x1 ++ x2) t) =
        wend (wend u x2) (repList (x1 ++ x2) t) := wend_append _ _ _
    rw [step1, step2, hX2, wend_repList hXclosed, hX1]
  have hfull : wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) = wend u B1 := by
    have s1 : wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) =
        wend (wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b)) B1 := wend_append _ _ _
    have s2 : wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) =
        wend (wend v (P ++ a ++ repList (x1 ++ x2) (t + 2))) b := wend_append _ _ _
    have s3 : wend v (P ++ a ++ repList (x1 ++ x2) (t + 2)) =
        wend (wend v (P ++ a)) (repList (x1 ++ x2) (t + 2)) := wend_append _ _ _
    have s4 : wend v (P ++ a) = wend (wend v P) a := wend_append _ _ _
    rw [s1, s2, s3, s4, hP, ha, wend_repList hXclosed, hb]
  have hkeep : wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) = wend u B1 := by
    have s1 : wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) =
        wend (wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1))) B1 := wend_append _ _ _
    have s2 : wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) =
        wend (wend v P) (x2 ++ repList (x1 ++ x2) t ++ x1) := wend_append _ _ _
    rw [s1, s2, hP, hMidClosed]
  refine ⟨?_, ?_⟩
  · rw [hkeep, hfull]
  · have e1 : edges v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) =
        edges v P ++ (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1) := by
      have s1 : edges v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) =
          edges v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) ++ edges (wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1))) B1 := edges_append _ _ _
      have s2 : edges v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) =
          edges v P ++ edges (wend v P) (x2 ++ repList (x1 ++ x2) t ++ x1) := edges_append _ _ _
      have s3 : edges u (x2 ++ repList (x1 ++ x2) t ++ x1) =
          edges u (x2 ++ repList (x1 ++ x2) t) ++ edges (wend u (x2 ++ repList (x1 ++ x2) t)) x1 := edges_append _ _ _
      have s4 : edges u (x2 ++ repList (x1 ++ x2) t) =
          edges u x2 ++ edges (wend u x2) (repList (x1 ++ x2) t) := edges_append _ _ _
      have ew1 : wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) = u := by
        calc wend v (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) = wend (wend v P) (x2 ++ repList (x1 ++ x2) t ++ x1) := wend_append _ _ _
          _ = u := by rw [hP, hMidClosed]
      have ew2 : wend u (x2 ++ repList (x1 ++ x2) t) = v := by
        calc wend u (x2 ++ repList (x1 ++ x2) t) = wend (wend u x2) (repList (x1 ++ x2) t) := wend_append _ _ _
          _ = v := by rw [hX2, wend_repList hXclosed]
      rw [s1, s2, ew1, hP, s3, s4, ew2, hX2]
      simp only [List.append_assoc]
    have e2 : edges v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) =
        edges v P ++ (edges u a ++ edges v (repList (x1 ++ x2) (t + 2)) ++ edges v b ++ edges u B1) := by
      have s1 : edges v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) =
          edges v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) ++ edges (wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b)) B1 := edges_append _ _ _
      have s2 : edges v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) =
          edges v (P ++ a ++ repList (x1 ++ x2) (t + 2)) ++ edges (wend v (P ++ a ++ repList (x1 ++ x2) (t + 2))) b := edges_append _ _ _
      have s3 : edges v (P ++ a ++ repList (x1 ++ x2) (t + 2)) =
          edges v (P ++ a) ++ edges (wend v (P ++ a)) (repList (x1 ++ x2) (t + 2)) := edges_append _ _ _
      have s4 : edges v (P ++ a) = edges v P ++ edges (wend v P) a := edges_append _ _ _
      have ew1 : wend v (P ++ a) = v := by
        calc wend v (P ++ a) = wend (wend v P) a := wend_append _ _ _
          _ = v := by rw [hP, ha]
      have ew2 : wend v (P ++ a ++ repList (x1 ++ x2) (t + 2)) = v := by
        calc wend v (P ++ a ++ repList (x1 ++ x2) (t + 2)) = wend (wend v (P ++ a)) (repList (x1 ++ x2) (t + 2)) := wend_append _ _ _
          _ = v := by rw [ew1, wend_repList hXclosed]
      have ew3 : wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) = u := by
        calc wend v (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) = wend (wend v (P ++ a ++ repList (x1 ++ x2) (t + 2))) b := wend_append _ _ _
          _ = u := by rw [ew2, hb]
      rw [s1, s2, s3, s4, ew1, ew2, ew3, hP]
      simp only [List.append_assoc]
    rw [e1, e2]
    have hmain : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1).Sublist
        (edges u a ++ edges v (repList (x1 ++ x2) (t + 2)) ++ edges v b ++ edges u B1) := by
      have hrepE : edges v (repList (x1 ++ x2) (t + 2)) =
          edges v (x1 ++ x2) ++ edges v (repList (x1 ++ x2) t) ++ edges v (x1 ++ x2) := by
        have hr : repList (x1 ++ x2) (t + 2) = (x1 ++ x2) ++ repList (x1 ++ x2) t ++ (x1 ++ x2) := repList_eq _ t
        have s1 : edges v ((x1 ++ x2) ++ repList (x1 ++ x2) t ++ (x1 ++ x2)) =
            edges v ((x1 ++ x2) ++ repList (x1 ++ x2) t) ++ edges (wend v ((x1 ++ x2) ++ repList (x1 ++ x2) t)) (x1 ++ x2) := edges_append _ _ _
        have s2 : edges v ((x1 ++ x2) ++ repList (x1 ++ x2) t) =
            edges v (x1 ++ x2) ++ edges (wend v (x1 ++ x2)) (repList (x1 ++ x2) t) := edges_append _ _ _
        have ew1 : wend v ((x1 ++ x2) ++ repList (x1 ++ x2) t) = v := by
          calc wend v ((x1 ++ x2) ++ repList (x1 ++ x2) t) = wend (wend v (x1 ++ x2)) (repList (x1 ++ x2) t) := wend_append _ _ _
            _ = v := by rw [hXclosed, wend_repList hXclosed]
        rw [hr, s1, s2, ew1, hXclosed]
      have hX1E : edges v (x1 ++ x2) = edges v x1 ++ edges u x2 := by
        rw [edges_append, hX1]
      rw [hrepE, hX1E]
      have hmid : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1).Sublist
          (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) :=
        sublist_mid
      have hstep : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1).Sublist
          (edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) ++ edges v b ++ edges u B1) := by
        have hh : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1).Sublist
            (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1) :=
          List.Sublist.append_right hmid _
        have hh2 : (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1).Sublist
            (edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) ++ edges v b ++ edges u B1) := by
          rw [show edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1 =
              edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges u B1) from rfl]
          have t1 : (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1).Sublist
              (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges v b ++ edges u B1)) :=
            (List.sublist_append_right (edges v b) (edges u B1)).append_left _
          have t2 : (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges v b ++ edges u B1)).Sublist
              (edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) ++ edges v b ++ edges u B1) := by
            rw [show edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) ++ edges v b ++ edges u B1 =
                edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges v b ++ edges u B1)) by simp only [List.append_assoc]]
            exact List.sublist_append_right _ _
          exact t1.trans t2
        exact hh.trans hh2
      exact hstep
    exact List.Sublist.append_left hmain _

/-- Window blocks of A from the front (each length n). -/
def chunksFront (n : Nat) (A : List V) : List (List V) :=
  chunkBlocks n A (A.length / n)

/-- Window blocks of B from the front (each length n). -/
def chunksBack (n : Nat) (B : List V) : List (List V) :=
  chunkBlocks n B (B.length / n)

theorem chunksFront_length (n : Nat) (A : List V) :
    (chunksFront n A).length = A.length / n := chunkBlocks_length n A _

theorem chunksBack_length (n : Nat) (B : List V) :
    (chunksBack n B).length = B.length / n := chunkBlocks_length n B _

theorem flatten_chunksFront (n : Nat) (A : List V) (hn : 0 < n) :
    (chunksFront n A).flatten = A.take ((A.length / n) * n) := by
  unfold chunksFront
  exact flatten_chunkBlocks n A (A.length / n) (Nat.div_mul_le_self A.length n)

theorem flatten_chunksBack (n : Nat) (B : List V) (hn : 0 < n) :
    (chunksBack n B).flatten = B.take ((B.length / n) * n) := by
  unfold chunksBack
  exact flatten_chunkBlocks n B (B.length / n) (Nat.div_mul_le_self B.length n)

theorem mem_chunksFront_length {n : Nat} {A : List V} {b : List V} (hn : 0 < n)
    (hb : b ∈ chunksFront n A) : b.length = n := by
  unfold chunksFront at hb
  apply length_mem_chunkBlocks _ hb
  have h := Nat.div_mul_le_self A.length n
  omega

theorem mem_chunksBack_length {n : Nat} {B : List V} {b : List V} (hn : 0 < n)
    (hb : b ∈ chunksBack n B) : b.length = n := by
  unfold chunksBack at hb
  apply length_mem_chunkBlocks _ hb
  have h := Nat.div_mul_le_self B.length n
  omega

/-- Wrapper of kept_rotate_ge2 with exponent t ≥ 2. -/
theorem kept_rotate {v u : V} {P B1 x1 x2 a b : List V}
    (hX1 : wend v x1 = u) (hX2 : wend u x2 = v)
    (hP : wend v P = u) (ha : wend u a = v) (hb : wend v b = u) (t : Nat) (ht : 2 <= t) :
    Kept v (P ++ (x2 ++ repList (x1 ++ x2) (t - 2) ++ x1) ++ B1)
      (P ++ a ++ repList (x1 ++ x2) t ++ b ++ B1) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact kept_rotate_ge2 hX1 hX2 hP ha hb t'

/-- Transitivity of Kept (Defs has only refl/append). -/
theorem kept_trans {V : Type*} {i : V} {a b c : List V}
    (h₁ : Kept i a b) (h₂ : Kept i b c) : Kept i a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Lens bounds for mkLen over an arbitrary block list (all blocks length n). -/
theorem mkLen_bounds_in {n : Nat} {SA SB : V → List V → Nat}
    (hseg : ∀ t b, b.length = n → SA t b < SB t b ∧ SB t b <= n ∧
      pos t b (SA t b) = pos t b (SB t b) ∧
      (∀ x y : Nat, SA t b <= x → x < y → y < SB t b → pos t b x ≠ pos t b y))
    {s : V} {blocks : List (List V)} (hbl : ∀ b ∈ blocks, b.length = n) :
    ∀ x ∈ blockLens (mkLen SA SB n) s blocks, 1 <= x ∧ x <= n := by
  intro x hx
  obtain ⟨b, hb, t, rfl⟩ := exists_of_mem_blockLens hx
  have hs := mkRep_spec (s := t) (b := b) hseg (hbl b hb)
  exact ⟨hs.2.2.1, hs.2.2.2.1⟩

/-- Rotation at the crossing vertex u: in α₁ ++ X^j ++ β₁ (j ≥ 2) keep
    x₂ ++ X^(j-2) ++ x₁. Same wend/edges argument as kept_rotate_ge2 but
    starting at u (α₁ : u → v). -/
theorem kept_rotate_u {v u : V} {P B1 x1 x2 a b : List V}
    (hX1 : wend v x1 = u) (hX2 : wend u x2 = v)
    (hP : wend u P = u) (ha : wend u a = v) (hb : wend v b = u) (t : Nat) :
    Kept u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1)
      (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) := by
  have hXclosed : wend v (x1 ++ x2) = v := by rw [wend_append, hX1, hX2]
  have hMidClosed : wend u (x2 ++ repList (x1 ++ x2) t ++ x1) = u := by
    have step1 : wend u (x2 ++ repList (x1 ++ x2) t ++ x1) =
        wend (wend u (x2 ++ repList (x1 ++ x2) t)) x1 := wend_append _ _ _
    have step2 : wend u (x2 ++ repList (x1 ++ x2) t) =
        wend (wend u x2) (repList (x1 ++ x2) t) := wend_append _ _ _
    rw [step1, step2, hX2, wend_repList hXclosed, hX1]
  have hfull : wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) = wend u B1 := by
    have s1 : wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) =
        wend (wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b)) B1 := wend_append _ _ _
    have s2 : wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) =
        wend (wend u (P ++ a ++ repList (x1 ++ x2) (t + 2))) b := wend_append _ _ _
    have s3 : wend u (P ++ a ++ repList (x1 ++ x2) (t + 2)) =
        wend (wend u (P ++ a)) (repList (x1 ++ x2) (t + 2)) := wend_append _ _ _
    have s4 : wend u (P ++ a) = wend (wend u P) a := wend_append _ _ _
    rw [s1, s2, s3, s4, hP, ha, wend_repList hXclosed, hb]
  have hkeep : wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) = wend u B1 := by
    have s1 : wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) =
        wend (wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1))) B1 := wend_append _ _ _
    have s2 : wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) =
        wend (wend u P) (x2 ++ repList (x1 ++ x2) t ++ x1) := wend_append _ _ _
    rw [s1, s2, hP, hMidClosed]
  refine ⟨?_, ?_⟩
  · rw [hkeep, hfull]
  · have e1 : edges u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) =
        edges u P ++ (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1) := by
      have s1 : edges u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1) =
          edges u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) ++ edges (wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1))) B1 := edges_append _ _ _
      have s2 : edges u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) =
          edges u P ++ edges (wend u P) (x2 ++ repList (x1 ++ x2) t ++ x1) := edges_append _ _ _
      have s3 : edges u (x2 ++ repList (x1 ++ x2) t ++ x1) =
          edges u (x2 ++ repList (x1 ++ x2) t) ++ edges (wend u (x2 ++ repList (x1 ++ x2) t)) x1 := edges_append _ _ _
      have s4 : edges u (x2 ++ repList (x1 ++ x2) t) =
          edges u x2 ++ edges (wend u x2) (repList (x1 ++ x2) t) := edges_append _ _ _
      have ew1 : wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) = u := by
        calc wend u (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1)) = wend (wend u P) (x2 ++ repList (x1 ++ x2) t ++ x1) := wend_append _ _ _
          _ = u := by rw [hP, hMidClosed]
      have ew2 : wend u (x2 ++ repList (x1 ++ x2) t) = v := by
        calc wend u (x2 ++ repList (x1 ++ x2) t) = wend (wend u x2) (repList (x1 ++ x2) t) := wend_append _ _ _
          _ = v := by rw [hX2, wend_repList hXclosed]
      rw [s1, s2, ew1, hP, s3, s4, ew2, hX2]
      simp only [List.append_assoc]
    have e2 : edges u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) =
        edges u P ++ (edges u a ++ edges v (repList (x1 ++ x2) (t + 2)) ++ edges v b ++ edges u B1) := by
      have s1 : edges u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) =
          edges u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) ++ edges (wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b)) B1 := edges_append _ _ _
      have s2 : edges u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) =
          edges u (P ++ a ++ repList (x1 ++ x2) (t + 2)) ++ edges (wend u (P ++ a ++ repList (x1 ++ x2) (t + 2))) b := edges_append _ _ _
      have s3 : edges u (P ++ a ++ repList (x1 ++ x2) (t + 2)) =
          edges u (P ++ a) ++ edges (wend u (P ++ a)) (repList (x1 ++ x2) (t + 2)) := edges_append _ _ _
      have s4 : edges u (P ++ a) = edges u P ++ edges (wend u P) a := edges_append _ _ _
      have ew1 : wend u (P ++ a) = v := by
        calc wend u (P ++ a) = wend (wend u P) a := wend_append _ _ _
          _ = v := by rw [hP, ha]
      have ew2 : wend u (P ++ a ++ repList (x1 ++ x2) (t + 2)) = v := by
        calc wend u (P ++ a ++ repList (x1 ++ x2) (t + 2)) = wend (wend u (P ++ a)) (repList (x1 ++ x2) (t + 2)) := wend_append _ _ _
          _ = v := by rw [ew1, wend_repList hXclosed]
      have ew3 : wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) = u := by
        calc wend u (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b) = wend (wend u (P ++ a ++ repList (x1 ++ x2) (t + 2))) b := wend_append _ _ _
          _ = u := by rw [ew2, hb]
      rw [s1, s2, s3, s4, ew1, ew2, ew3, hP]
      simp only [List.append_assoc]
    rw [e1, e2]
    have hrepE : edges v (repList (x1 ++ x2) (t + 2)) =
        edges v (x1 ++ x2) ++ edges v (repList (x1 ++ x2) t) ++ edges v (x1 ++ x2) := by
      have hr : repList (x1 ++ x2) (t + 2) = (x1 ++ x2) ++ repList (x1 ++ x2) t ++ (x1 ++ x2) :=
        repList_eq (x1 ++ x2) t
      have s1 : edges v ((x1 ++ x2) ++ repList (x1 ++ x2) t ++ (x1 ++ x2)) =
          edges v ((x1 ++ x2) ++ repList (x1 ++ x2) t) ++ edges (wend v ((x1 ++ x2) ++ repList (x1 ++ x2) t)) (x1 ++ x2) := edges_append _ _ _
      have s2 : edges v ((x1 ++ x2) ++ repList (x1 ++ x2) t) =
          edges v (x1 ++ x2) ++ edges (wend v (x1 ++ x2)) (repList (x1 ++ x2) t) := edges_append _ _ _
      have ew3 : wend v ((x1 ++ x2) ++ repList (x1 ++ x2) t) = v := by
        rw [wend_append, hXclosed, wend_repList hXclosed]
      rw [hr, s1, s2, ew3, hXclosed]
    have hX1E : edges v (x1 ++ x2) = edges v x1 ++ edges u x2 := by
      rw [edges_append, hX1]
    have hmid : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1).Sublist
        (edges v (x1 ++ x2) ++ edges v (repList (x1 ++ x2) t) ++ edges v (x1 ++ x2)) := by
      rw [hX1E]
      exact sublist_mid
    have hstep : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1).Sublist
        (edges u a ++ edges v (repList (x1 ++ x2) (t + 2)) ++ edges v b ++ edges u B1) := by
      have hh : (edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ edges v x1 ++ edges u B1).Sublist
          (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1) := by
        rw [hX1E] at hmid
        exact List.Sublist.append_right hmid (edges u B1)
      have hh2 : (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1).Sublist
          (edges u a ++ edges v (repList (x1 ++ x2) (t + 2)) ++ edges v b ++ edges u B1) := by
        rw [hrepE, hX1E]
        have t1 : (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ edges u B1).Sublist
            (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges v b ++ edges u B1)) :=
          List.Sublist.append_left (List.sublist_append_right (edges v b) (edges u B1)) _
        have t2 : (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges v b ++ edges u B1)).Sublist
            (edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) ++ edges v b ++ edges u B1) := by
          rw [show edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2)) ++ edges v b ++ edges u B1 =
              edges u a ++ (edges v x1 ++ edges u x2 ++ edges v (repList (x1 ++ x2) t) ++ (edges v x1 ++ edges u x2) ++ (edges v b ++ edges u B1)) by simp only [List.append_assoc]]
          exact List.sublist_append_right _ _
        exact t1.trans t2
      exact hh.trans hh2
    exact List.Sublist.append_left hstep _


/-- Step-2 reduction: from A (s→v) and B, delete a consecutive family of
    closed subwalks from the first d length-n windows of A ++ B, total
    length a positive multiple j*d of d with 1 ≤ j ≤ n. -/
theorem exists_shorten_AB {n d : Nat} (hn : 2 <= n) (hd : 1 <= d) (hdn : d <= n)
    (hcard : Fintype.card V = n)
    {s v : V} {A B : List V}
    (hAend : wend s A = v)
    (hcount : d <= A.length / n + B.length / n)
    (SA SB : V → List V → Nat)
    (hseg : ∀ t b, b.length = n →
      SA t b < SB t b ∧ SB t b <= n ∧ pos t b (SA t b) = pos t b (SB t b) ∧
        (∀ x y : Nat, SA t b <= x → x < y → y < SB t b → pos t b x ≠ pos t b y)) :
    ∃ A' B' : List V, ∃ j : Nat,
      Kept s A' A ∧ Kept v B' B ∧
      A'.length + B'.length = A.length + B.length - j * d ∧
      1 <= j ∧ j <= n := by
  classical
  set α := A.length / n with hα
  set β := B.length / n with hβ
  set FA := chunksFront n A with hFA
  set FB := chunksBack n B with hFB
  have hFAflatten : FA.flatten = A.take (α * n) := flatten_chunksFront n A (by omega)
  have hFBflatten : FB.flatten = B.take (β * n) := flatten_chunksBack n B (by omega)
  have hFAlen : FA.length = α := chunksFront_length n A
  have hFBlen : FB.length = β := chunksBack_length n B
  have hmemFA : ∀ b ∈ FA, b.length = n := fun b hb => mem_chunksFront_length (by omega) hb
  have hmemFB : ∀ b ∈ FB, b.length = n := fun b hb => mem_chunksBack_length (by omega) hb
  set blocks := FA ++ FB with hblocks
  have hblockslen : blocks.length = α + β := by
    rw [hblocks, List.length_append, hFAlen, hFBlen]
  have hdle : d <= blocks.length := by rw [hblockslen]; exact hcount
  set Bd := blocks.take d with hBd
  have hBdlen : Bd.length = d := by rw [hBd, List.length_take, min_eq_left hdle]
  have hmemBd : ∀ b ∈ Bd, b.length = n := by
    intro b hb
    have hb2 : b ∈ blocks := List.mem_of_mem_take hb
    rw [hblocks, List.mem_append] at hb2
    rcases hb2 with h | h
    · exact hmemFA b h
    · exact hmemFB b h
  set ℓ := mkLen SA SB n with hℓ
  set rep := mkRep SA SB n with hrep
  have hrep_spec : ∀ t b, b.length = n →
      Kept t (rep t b) b ∧ (rep t b).length = b.length - ℓ t b ∧
      1 <= ℓ t b ∧ ℓ t b <= n ∧
      (∀ x y : Nat, SA t b <= x → x < y → y < SB t b → pos t b x ≠ pos t b y) :=
    fun t b hb => mkRep_spec hseg hb
  set ℓlist := blockLens ℓ s FA ++ blockLens ℓ v FB with hℓlist
  have hℓlistlen0 : ℓlist.length = α + β := by
    rw [hℓlist, List.length_append, blockLens_length, blockLens_length, hFAlen, hFBlen]
  set ℓd := ℓlist.take d with hℓd
  have hℓdlen : ℓd.length = d := by
    rw [hℓd, List.length_take, hℓlistlen0, min_eq_left (by omega)]
  have hℓbounds : ∀ x ∈ ℓd, 1 <= x ∧ x <= n := by
    intro x hx
    have hx2 : x ∈ ℓlist := List.mem_of_mem_take hx
    rw [hℓlist, List.mem_append] at hx2
    rcases hx2 with h | h
    · obtain ⟨b, hb, t, rfl⟩ := exists_of_mem_blockLens h
      have hb2 : b.length = n := hmemFA b hb
      exact ⟨(hrep_spec t b hb2).2.2.1, (hrep_spec t b hb2).2.2.2.1⟩
    · obtain ⟨b, hb, t, rfl⟩ := exists_of_mem_blockLens h
      have hb2 : b.length = n := hmemFB b hb
      exact ⟨(hrep_spec t b hb2).2.2.1, (hrep_spec t b hb2).2.2.2.1⟩
  obtain ⟨a, bnd, hab, hbnd, hdvd⟩ := exists_segment_sum_dvd (d := d) (by omega) ℓd hℓdlen
  set S := ((ℓd.drop a).take (bnd - a)).sum with hS
  have hsegMem : ∀ x ∈ ((ℓd.drop a).take (bnd - a)), x ∈ ℓd :=
    fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hSpos : 1 <= S := by
    have hne : ((ℓd.drop a).take (bnd - a)) ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop, hℓdlen]
      omega
    exact one_le_sum _ (fun x hx => (hℓbounds x (hsegMem x hx)).1) hne
  have hSle : S <= n * d := by
    have h1 := sum_le_length_mul ((ℓd.drop a).take (bnd - a)) n
      (fun x hx => (hℓbounds x (hsegMem x hx)).2)
    rw [List.length_take, List.length_drop, hℓdlen] at h1
    have h2 : bnd - a <= d := by omega
    calc S <= (min (bnd - a) (d - a)) * n := h1
      _ <= (bnd - a) * n := Nat.mul_le_mul_right n (min_le_left _ _)
      _ <= d * n := Nat.mul_le_mul_right n h2
      _ = n * d := by ring
  obtain ⟨j, hjS⟩ : ∃ j, S = d * j := hdvd
  have hj1 : 1 <= j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0] at hjS
      simp at hjS
      omega
    · exact hj0
  have hjn : j <= n := by
    by_contra hjbig
    push_neg at hjbig
    have hlt : d * n < d * j := (Nat.mul_lt_mul_left (by omega : 0 < d)).mpr hjbig
    have heq : d * n = n * d := by ring
    omega
  -- Segment positions a..bnd in ℓd = (blockLens s FA ++ blockLens v FB).take d.
  -- FA part has length α. Cases: bnd <= α (in FA), α <= a (in FB), else crossing.
  have hdropAppend : ∀ k : Nat, α <= k →
      ((blockLens ℓ s FA ++ blockLens ℓ v FB).drop k) = (blockLens ℓ v FB).drop (k - α) := by
    intro k hk
    have e : k = (blockLens ℓ s FA).length + (k - α) := by
      rw [blockLens_length, hFAlen]; omega
    conv_lhs => rw [e]
    rw [← List.drop_drop, List.drop_append_of_le_length (le_refl _)]
    have h0 : (blockLens ℓ s FA).drop (blockLens ℓ s FA).length = [] :=
      List.drop_eq_nil_iff.mpr (le_refl _)
    rw [h0, List.nil_append]
  have hleα : α * n <= A.length := by
    have h := Nat.div_mul_le_self A.length n; omega
  have hleβ : β * n <= B.length := by
    have h := Nat.div_mul_le_self B.length n; omega
  by_cases hcaseFA : bnd <= α
  · -- Segment inside FA. Apply kept_replace_blocks to FA.
    set preF := FA.take a with hpreF
    set selF := (FA.drop a).take (bnd - a) with hselF
    set postF := FA.drop bnd with hpostF
    have hdecompF : FA = preF ++ selF ++ postF := by
      rw [hpreF, hselF, hpostF]
      have e1 : FA.take a ++ FA.drop a = FA := List.take_append_drop a FA
      have e2 : (FA.drop a).take (bnd - a) ++ (FA.drop a).drop (bnd - a) = FA.drop a :=
        List.take_append_drop (bnd - a) (FA.drop a)
      have e3 : (FA.drop a).drop (bnd - a) = FA.drop bnd := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [e3] at e2
      calc FA = FA.take a ++ FA.drop a := e1.symm
        _ = FA.take a ++ ((FA.drop a).take (bnd - a) ++ FA.drop bnd) := by rw [e2]
        _ = FA.take a ++ (FA.drop a).take (bnd - a) ++ FA.drop bnd := by rw [List.append_assoc]
    have hselFMem : ∀ b ∈ selF, b.length = n := by
      intro b hb
      have hb2 : b ∈ FA := by
        rw [hselF] at hb
        exact List.mem_of_mem_drop (List.mem_of_mem_take hb)
      exact hmemFA b hb2
    have hrepKeptF : ∀ t b, b ∈ selF → Kept t (rep t b) b :=
      fun t b hb => (hrep_spec t b (hselFMem b hb)).1
    have hrepLenF : ∀ t b, b ∈ selF → ℓ t b <= b.length ∧ (rep t b).length = b.length - ℓ t b :=
      fun t b hb => ⟨by have h1 := (hrep_spec t b (hselFMem b hb)).2.2.2.1; rw [hselFMem b hb]; exact h1,
        (hrep_spec t b (hselFMem b hb)).2.1⟩
    obtain ⟨Lf, hLfKept, hLflen, hselLensF⟩ := kept_replace_blocks (s := s) (blocks := FA)
      (pre := preF) (sel := selF) (post := postF) hdecompF hrepKeptF hrepLenF
    have hselSumF : (blockLens ℓ (wend s preF.flatten) selF).sum = S := by
      rw [hselLensF]
      have hprelen : preF.length = a := by
        rw [hpreF, List.length_take, hFAlen, min_eq_left (by omega)]
      have hselLen : selF.length = bnd - a := by
        rw [hselF, List.length_take, List.length_drop, hFAlen, min_eq_left (by omega)]
      have hsegId : ((ℓd.drop a).take (bnd - a)) =
          ((blockLens ℓ s FA).drop a).take (bnd - a) := by
        rw [hℓd, hℓlist, List.drop_take, List.take_take,
          min_eq_left (by omega : bnd - a <= d - a)]
        have ha2 : a <= (blockLens ℓ s FA).length := by
          rw [blockLens_length, hFAlen]; omega
        rw [List.drop_append_of_le_length ha2,
          List.take_append_of_le_length (by
            rw [List.length_drop, blockLens_length, hFAlen]; omega)]
      rw [hprelen, hselLen, ← hsegId, ← hS]
    have hSleα : S <= α * n := by
      have h1 := sum_le_length_mul ((ℓd.drop a).take (bnd - a)) n
        (fun x hx => (hℓbounds x (hsegMem x hx)).2)
      rw [List.length_take, List.length_drop, hℓdlen] at h1
      rw [hS]
      calc ((ℓd.drop a).take (bnd - a)).sum <= (min (bnd - a) (d - a)) * n := h1
        _ <= (bnd - a) * n := Nat.mul_le_mul_right n (min_le_left _ _)
        _ <= α * n := Nat.mul_le_mul_right n (by omega)
    refine ⟨Lf ++ A.drop (α * n), B, j, ?_, Kept.refl v B, ?_, hj1, hjn⟩
    · have hAeq : A = FA.flatten ++ A.drop (α * n) := by
        rw [hFAflatten]
        exact (List.take_append_drop (α * n) A).symm
      have h2 : Kept (wend s FA.flatten) (A.drop (α * n)) (A.drop (α * n)) := Kept.refl _ _
      have happend := Kept.append hLfKept h2
      rw [← hAeq] at happend
      exact happend
    · have h1 : j * d = d * j := by ring
      rw [List.length_append, hLflen, hselSumF, hFAflatten, List.length_take,
        min_eq_left hleα, List.length_drop, h1, ← hjS]
      omega
  · by_cases hcaseFB : α <= a
    · -- Segment inside FB.
      set preB := FB.take (a - α) with hpreB
      set selB := (FB.drop (a - α)).take (bnd - a) with hselB
      set postB := FB.drop (bnd - α) with hpostB
      have hdecompB : FB = preB ++ selB ++ postB := by
        rw [hpreB, hselB, hpostB]
        have e1 : FB.take (a - α) ++ FB.drop (a - α) = FB :=
          List.take_append_drop (a - α) FB
        have e2 : (FB.drop (a - α)).take (bnd - a) ++ (FB.drop (a - α)).drop (bnd - a) =
            FB.drop (a - α) := List.take_append_drop (bnd - a) (FB.drop (a - α))
        have e3 : (FB.drop (a - α)).drop (bnd - a) = FB.drop (bnd - α) := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [e3] at e2
        calc FB = FB.take (a - α) ++ FB.drop (a - α) := e1.symm
          _ = FB.take (a - α) ++ ((FB.drop (a - α)).take (bnd - a) ++ FB.drop (bnd - α)) := by rw [e2]
          _ = FB.take (a - α) ++ (FB.drop (a - α)).take (bnd - a) ++ FB.drop (bnd - α) := by
              rw [List.append_assoc]
      have hselBMem : ∀ b ∈ selB, b.length = n := by
        intro b hb
        have hb2 : b ∈ FB := by
          rw [hselB] at hb
          exact List.mem_of_mem_drop (List.mem_of_mem_take hb)
        exact hmemFB b hb2
      have hrepKeptB : ∀ t b, b ∈ selB → Kept t (rep t b) b :=
        fun t b hb => (hrep_spec t b (hselBMem b hb)).1
      have hrepLenB : ∀ t b, b ∈ selB → ℓ t b <= b.length ∧ (rep t b).length = b.length - ℓ t b :=
        fun t b hb => ⟨by have h1 := (hrep_spec t b (hselBMem b hb)).2.2.2.1; rw [hselBMem b hb]; exact h1,
          (hrep_spec t b (hselBMem b hb)).2.1⟩
      obtain ⟨Lb, hLbKept, hLblen, hselLensB⟩ := kept_replace_blocks (s := v) (blocks := FB)
        (pre := preB) (sel := selB) (post := postB) hdecompB hrepKeptB hrepLenB
      have hselSumB : (blockLens ℓ (wend v preB.flatten) selB).sum = S := by
        rw [hselLensB]
        have hprelenB : preB.length = a - α := by
          rw [hpreB, List.length_take, hFBlen, min_eq_left (by omega)]
        have hselLenB : selB.length = bnd - a := by
          rw [hselB, List.length_take, List.length_drop, hFBlen, min_eq_left (by omega)]
        have hsegIdB : ((ℓd.drop a).take (bnd - a)) =
            ((blockLens ℓ v FB).drop (a - α)).take (bnd - a) := by
          rw [hℓd, hℓlist, List.drop_take, List.take_take,
            min_eq_left (by omega : bnd - a <= d - a), hdropAppend a hcaseFB]
        rw [hprelenB, hselLenB, ← hsegIdB, ← hS]
      have hSleβ : S <= β * n := by
        have h1 := sum_le_length_mul ((ℓd.drop a).take (bnd - a)) n
          (fun x hx => (hℓbounds x (hsegMem x hx)).2)
        rw [List.length_take, List.length_drop, hℓdlen] at h1
        rw [hS]
        calc ((ℓd.drop a).take (bnd - a)).sum <= (min (bnd - a) (d - a)) * n := h1
          _ <= (bnd - a) * n := Nat.mul_le_mul_right n (min_le_left _ _)
          _ <= β * n := Nat.mul_le_mul_right n (by omega)
      refine ⟨A, Lb ++ B.drop (β * n), j, Kept.refl s A, ?_, ?_, hj1, hjn⟩
      · have hBeq : B = FB.flatten ++ B.drop (β * n) := by
          rw [hFBflatten]
          exact (List.take_append_drop (β * n) B).symm
        have h2 : Kept (wend v FB.flatten) (B.drop (β * n)) (B.drop (β * n)) := Kept.refl _ _
        have happend := Kept.append hLbKept h2
        rw [← hBeq] at happend
        exact happend
      · have h1 : j * d = d * j := by ring
        rw [List.length_append, hLblen, hselSumB, hFBflatten, List.length_take,
          min_eq_left hleβ, List.length_drop, h1, ← hjS]
        omega
    · -- Crossing: a < α < bnd. S = FaSeg.sum + FbSeg.sum; apply both sides.
      have haα : a < α := by omega
      have hαbnd : α < bnd := by omega
      set preF := FA.take a with hpreF
      set selF := (FA.drop a).take (α - a) with hselF
      set postF := FA.drop α with hpostF
      have hdecompF : FA = preF ++ selF ++ postF := by
        rw [hpreF, hselF, hpostF]
        have e1 : FA.take a ++ FA.drop a = FA := List.take_append_drop a FA
        have e2 : (FA.drop a).take (α - a) ++ (FA.drop a).drop (α - a) = FA.drop a :=
          List.take_append_drop (α - a) (FA.drop a)
        have e3 : (FA.drop a).drop (α - a) = FA.drop α := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [e3] at e2
        calc FA = FA.take a ++ FA.drop a := e1.symm
          _ = FA.take a ++ ((FA.drop a).take (α - a) ++ FA.drop α) := by rw [e2]
          _ = FA.take a ++ (FA.drop a).take (α - a) ++ FA.drop α := by rw [List.append_assoc]
      have hselFMem : ∀ b ∈ selF, b.length = n := by
        intro b hb
        have hb2 : b ∈ FA := by
          rw [hselF] at hb
          exact List.mem_of_mem_drop (List.mem_of_mem_take hb)
        exact hmemFA b hb2
      have hrepKeptF : ∀ t b, b ∈ selF → Kept t (rep t b) b :=
        fun t b hb => (hrep_spec t b (hselFMem b hb)).1
      have hrepLenF : ∀ t b, b ∈ selF → ℓ t b <= b.length ∧ (rep t b).length = b.length - ℓ t b :=
        fun t b hb => ⟨by have h1 := (hrep_spec t b (hselFMem b hb)).2.2.2.1; rw [hselFMem b hb]; exact h1,
          (hrep_spec t b (hselFMem b hb)).2.1⟩
      obtain ⟨Lf, hLfKept, hLflen, hselLensF⟩ := kept_replace_blocks (s := s) (blocks := FA)
        (pre := preF) (sel := selF) (post := postF) hdecompF hrepKeptF hrepLenF
      set selB := FB.take (bnd - α) with hselB
      set postB := FB.drop (bnd - α) with hpostB
      have hdecompB : FB = [] ++ selB ++ postB := by
        rw [hselB, hpostB, List.nil_append]
        exact (List.take_append_drop (bnd - α) FB).symm
      have hselBMem : ∀ b ∈ selB, b.length = n := by
        intro b hb
        have hb2 : b ∈ FB := by
          rw [hselB] at hb
          exact List.mem_of_mem_take hb
        exact hmemFB b hb2
      have hrepKeptB : ∀ t b, b ∈ selB → Kept t (rep t b) b :=
        fun t b hb => (hrep_spec t b (hselBMem b hb)).1
      have hrepLenB : ∀ t b, b ∈ selB → ℓ t b <= b.length ∧ (rep t b).length = b.length - ℓ t b :=
        fun t b hb => ⟨by have h1 := (hrep_spec t b (hselBMem b hb)).2.2.2.1; rw [hselBMem b hb]; exact h1,
          (hrep_spec t b (hselBMem b hb)).2.1⟩
      obtain ⟨Lb, hLbKept, hLblen, hselLensB⟩ := kept_replace_blocks (s := v) (blocks := FB)
        (pre := ([] : List (List V))) (sel := selB) (post := postB) hdecompB hrepKeptB hrepLenB
      have hsegId : ((ℓd.drop a).take (bnd - a)) =
          ((blockLens ℓ s FA).drop a).take (α - a) ++ (blockLens ℓ v FB).take (bnd - α) := by
        rw [hℓd, hℓlist, List.drop_take, List.take_take,
          min_eq_left (by omega : bnd - a <= d - a)]
        have e1 : bnd - a = (α - a) + (bnd - α) := by omega
        rw [e1, take_add_eq, List.drop_drop]
        have e2 : a + (α - a) = α := Nat.add_sub_cancel' (by omega)
        rw [e2, hdropAppend α (le_refl α)]
        have h0 : ((blockLens ℓ v FB).drop (α - α)) = (blockLens ℓ v FB) := by simp
        rw [h0]
        congr 1
        have ha2 : a <= (blockLens ℓ s FA).length := by
          rw [blockLens_length, hFAlen]; omega
        rw [List.drop_append_of_le_length ha2,
          List.take_append_of_le_length (by
            rw [List.length_drop, blockLens_length, hFAlen])]
      have hselSumF : (blockLens ℓ (wend s preF.flatten) selF).sum =
          (((blockLens ℓ s FA).drop a).take (α - a)).sum := by
        rw [hselLensF]
        have hprelen : preF.length = a := by
          rw [hpreF, List.length_take, hFAlen, min_eq_left (by omega)]
        have hselLen : selF.length = α - a := by
          rw [hselF, List.length_take, List.length_drop, hFAlen, min_eq_left (by omega)]
        rw [hprelen, hselLen]
      have hselSumB : (blockLens ℓ (wend v (([] : List (List V)).flatten)) selB).sum =
          (((blockLens ℓ v FB)).take (bnd - α)).sum := by
        rw [hselLensB]
        have hlen0 : ([] : List (List V)).length = 0 := rfl
        have hselLenB : selB.length = bnd - α := by
          rw [hselB, List.length_take, hFBlen, min_eq_left (by omega)]
        rw [hlen0, List.drop_zero, hselLenB]
      have hSsplit : S = (((blockLens ℓ s FA).drop a).take (α - a)).sum +
          (((blockLens ℓ v FB)).take (bnd - α)).sum := by
        rw [hS, hsegId, List.sum_append]
      have hboundFA : ∀ x ∈ blockLens ℓ s FA, x <= n := by
        intro x hx
        obtain ⟨b, hb, t, rfl⟩ := exists_of_mem_blockLens hx
        exact (hrep_spec t b (hmemFA b hb)).2.2.2.1
      have hboundFB : ∀ x ∈ blockLens ℓ v FB, x <= n := by
        intro x hx
        obtain ⟨b, hb, t, rfl⟩ := exists_of_mem_blockLens hx
        exact (hrep_spec t b (hmemFB b hb)).2.2.2.1
      have hFaSegLe : (((blockLens ℓ s FA).drop a).take (α - a)).sum <= α * n := by
        have h1 := sum_le_length_mul (((blockLens ℓ s FA).drop a).take (α - a)) n
          (fun x hx => hboundFA x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        rw [List.length_take, List.length_drop, blockLens_length, hFAlen] at h1
        refine h1.trans (Nat.mul_le_mul_right n ?_)
        omega
      have hFbSegLe : (((blockLens ℓ v FB)).take (bnd - α)).sum <= β * n := by
        have h1 := sum_le_length_mul ((blockLens ℓ v FB).take (bnd - α)) n
          (fun x hx => hboundFB x (List.mem_of_mem_take hx))
        rw [List.length_take, blockLens_length, hFBlen] at h1
        refine h1.trans (Nat.mul_le_mul_right n ?_)
        omega
      refine ⟨Lf ++ A.drop (α * n), Lb ++ B.drop (β * n), j, ?_, ?_, ?_, hj1, hjn⟩
      · have hAeq : A = FA.flatten ++ A.drop (α * n) := by
          rw [hFAflatten]
          exact (List.take_append_drop (α * n) A).symm
        have h2 : Kept (wend s FA.flatten) (A.drop (α * n)) (A.drop (α * n)) := Kept.refl _ _
        have happend := Kept.append hLfKept h2
        rw [← hAeq] at happend
        exact happend
      · have hBeq : B = FB.flatten ++ B.drop (β * n) := by
          rw [hFBflatten]
          exact (List.take_append_drop (β * n) B).symm
        have h2 : Kept (wend v FB.flatten) (B.drop (β * n)) (B.drop (β * n)) := Kept.refl _ _
        have happend := Kept.append hLbKept h2
        rw [← hBeq] at happend
        exact happend
      · have h1 : j * d = d * j := by ring
        rw [List.length_append, List.length_append, hLflen, hLblen, hselSumF, hselSumB,
          hFAflatten, hFBflatten, List.length_take, List.length_take,
          min_eq_left hleα, min_eq_left hleβ, List.length_drop, List.length_drop,
          h1, ← hjS, hSsplit]
        omega






/-- Helper: a kept subwalk of repList X q that is a shorter power repList X t
    (t ≤ q) is kept from v (X closed at v), hence from any start u with
    wend u (repList X t) = wend u (repList X q) — but the edges from a
    different start differ, so we only claim Kept from v. -/
theorem kept_repList_le {v : V} {X : List V} (hX : wend v X = v) {t q : Nat} (htq : t <= q) :
    Kept v (repList X t) (repList X q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = t + k := ⟨q - t, by omega⟩
  rw [repList_add]
  exact kept_append_closed_right (s := v) (t := repList X t) (by
    simp [wend_repList hX])

/-- Length of repList from the X-length hypothesis. -/
theorem length_repList_of {X : List V} {d : Nat} (hXlen : X.length = d) (t : Nat) :
    (repList X t).length = t * d := by rw [length_repList, hXlen]


/-- Rotation inside a walk starting at s whose prefix P ends at u:
    keep x₂ ++ X^(t) ++ x₁ in place of a ++ X^(t+2) ++ b. -/
theorem kept_rotate_cross {s v u : V} {P B1 x1 x2 a b : List V}
    (hX1 : wend v x1 = u) (hX2 : wend u x2 = v)
    (hP : wend s P = u) (ha : wend u a = v) (hb : wend v b = u) (t : Nat) :
    Kept s (P ++ (x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1)
      (P ++ a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) := by
  have h := kept_rotate_u (P := ([] : List V)) (B1 := B1) hX1 hX2 (by simp) ha hb t
  simp only [List.nil_append] at h
  have h' : Kept (wend s P) ((x2 ++ repList (x1 ++ x2) t ++ x1) ++ B1)
      (a ++ repList (x1 ++ x2) (t + 2) ++ b ++ B1) := by
    rw [hP]
    exact h
  have h2 := Kept.append (Kept.refl s P) h'
  simpa only [List.append_assoc] using h2

/-- Delete a middle segment closed at u from P ++ mid ++ B1 (P ends at u). -/
theorem kept_delSegAB_gen {s u : V} {P mid B1 : List V}
    (hP : wend s P = u) (hmid : wend u mid = u) :
    Kept s (P ++ B1) (P ++ mid ++ B1) := by
  have htake : (P ++ mid ++ B1).take P.length = P := by
    rw [List.append_assoc]
    exact List.take_left
  have hdrop : (P ++ mid ++ B1).drop (P.length + mid.length) = B1 := by
    have h1 : (P ++ mid ++ B1).drop (P.length + mid.length) =
        (P ++ (mid ++ B1)).drop (P.length + mid.length) := by rw [List.append_assoc]
    rw [h1, List.drop_append]
    simp
  have hle : P.length <= P.length + mid.length := Nat.le_add_right _ _
  have hle2 : P.length + mid.length <= (P ++ mid ++ B1).length := by
    simp [Nat.add_le_add]
  have hclosed : pos s (P ++ mid ++ B1) P.length = pos s (P ++ mid ++ B1) (P.length + mid.length) := by
    have e1 : pos s (P ++ mid ++ B1) P.length = u := by
      unfold pos
      rw [htake]
      exact hP
    have e2 : pos s (P ++ mid ++ B1) (P.length + mid.length) = u := by
      unfold pos
      have e3 : (P ++ mid ++ B1).take (P.length + mid.length) = P ++ mid := by
        have h1 : (P ++ mid).length = P.length + mid.length := by simp
        rw [← h1, List.append_assoc, List.take_append]
        simp
      rw [e3, wend_append, hP]
      exact hmid
    rw [e1, e2]
  have h := kept_delSeg hle hle2 hclosed
  rw [htake, hdrop] at h
  exact h

/-- Sublist: (t+1) copies of E inside blocks E++G₁, ..., E++Gₖ, E flattened. -/
theorem sublist_blocks {α : Type*} (E : List α) (Gs : List (List α)) :
    (List.replicate (Gs.length + 1) E).flatten.Sublist
      ((Gs.map (fun G => E ++ G)) ++ [E]).flatten := by
  induction Gs with
  | nil => simp
  | cons G Gs ih =>
    have hlen : (G :: Gs).length + 1 = (Gs.length + 1) + 1 := by simp
    rw [hlen, List.replicate_succ, List.flatten_cons]
    have hflat : (((G :: Gs).map (fun G => E ++ G)) ++ [E]).flatten =
        (E ++ G) ++ ((Gs.map (fun G => E ++ G)) ++ [E]).flatten := by
      simp [List.flatten_cons, List.append_assoc]
    rw [hflat]
    have h1 : (List.replicate (Gs.length + 1) E).flatten.Sublist
        (G ++ ((Gs.map (fun G => E ++ G)) ++ [E]).flatten) :=
      ih.trans (List.sublist_append_right _ _)
    have h2 := List.Sublist.append_left h1 E
    simpa only [List.append_assoc] using h2

/-- Bridge: list element equals pos at successor index (wrapper of pos_succ). -/
theorem getElem_eq_pos {W : List V} {i : V} {x : Nat} (hx : x < W.length) :
    W[x] = pos i W (x + 1) := (pos_succ i W x hx).symm



/-- Aux A: Kept of a split: if wend s P = u and Mid kept from u, then
    Kept s P (P ++ Mid). -/
theorem kept_prepend_left {s u : V} {P Mid Mid' : List V} (hP : wend s P = u)
    (h : Kept u Mid' Mid) : Kept s (P ++ Mid') (P ++ Mid) := by
  have h2 : Kept (wend s P) Mid' Mid := by rw [hP]; exact h
  exact Kept.append (Kept.refl s P) h2

/-- Aux: position function is start-independent when the prefix position
    equals the start (pos s l k = pos u l k if pos s l k = u). -/
theorem pos_eq_of {i j : V} {l : List V} {k : Nat}
    (h : pos i l k = j) : pos j l k = pos i l k := by
  unfold pos
  rw [← h]
  cases hl : l.take k with
  | nil =>
    have hnil : pos i l k = i := by unfold pos; rw [hl]; rfl
    rw [hnil] at h
    unfold pos
    rw [hl]
    simp [wend, h]
  | cons z zs =>
    have h2 : wend (wend i (l.take k)) (z :: zs) = wend i (l.take k) := by
      rw [hl]
      simp [wend]
    rw [hl] at h2
    exact h2

/-- Aux B: a simple closed walk of length n on n vertices visits every
    vertex: positions 0..n-1 are pairwise distinct. -/
theorem pos_inj {v : V} {X : List V} {n : Nat} (hcard : Fintype.card V = n)
    (hXlen : X.length = n) (hXclosed : wend v X = v)
    (hXsimple : ∀ x y : Nat, x < y → y < X.length → pos v X x ≠ pos v X y) :
    ∀ x y : Nat, x < n → y < n → x ≠ y → pos v X x ≠ pos v X y := by
  intro x y hx hy hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact hXsimple x y h (by omega)
  · exact fun he => hXsimple y x h (by omega) he.symm

/-- Transport: if A1 is kept in A, B1 kept in B, X^t kept in X^q,
    then A1 ++ X^t ++ B1 is kept in A ++ X^q ++ B. -/
theorem kept_append_AB {s v e : V} {A A1 B B1 X : List V} {t q : Nat}
    (hA : Kept s A1 A) (hB : Kept v B1 B)
    (hX : Kept v (repList X t) (repList X q))
    (hAend : wend s A = v) (hXclosed : wend v X = v) :
    Kept s (A1 ++ repList X t ++ B1) (A ++ repList X q ++ B) := by
  have h1 : Kept (wend s A) (repList X t) (repList X q) := by
    rw [hAend]; exact hX
  have hAX : Kept s (A1 ++ repList X t) (A ++ repList X q) := Kept.append hA h1
  have hB' : Kept (wend s (A ++ repList X q)) B1 B := by
    have e : wend s (A ++ repList X q) = v := by
      rw [wend_append, hAend, wend_repList hXclosed]
    rw [e]; exact hB
  have h2 := Kept.append hAX hB'
  simpa only [List.append_assoc] using h2

/-- A simple closed walk of length n on n vertices visits every vertex:
    for every vertex u there is a position k < n with pos v X k = u. -/
theorem exists_pos_eq {v : V} {X : List V} {n : Nat} (hcard : Fintype.card V = n)
    (hXlen : X.length = n)
    (hXsimple : ∀ x y : Nat, x < y → y < X.length → pos v X x ≠ pos v X y) (u : V) :
    ∃ k : Nat, k < n ∧ pos v X k = u := by
  classical
  have hinj : Function.Injective (fun k : Fin n => pos v X k.val) := by
    intro a b hab
    by_contra hne
    have hne2 : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne2 with h | h
    · exact hXsimple a.val b.val h (by omega) hab
    · exact hXsimple b.val a.val h (by omega) hab.symm
  have hsurj : Function.Surjective (fun k : Fin n => pos v X k.val) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩).2
  obtain ⟨k, hk⟩ := hsurj u
  exact ⟨k.val, k.isLt, by simpa using hk⟩

/-- Replace blocks by mkRep on a subfamily: kept walk on the flatten with
    length dropped by the lens sum. -/
theorem kept_replace_mk {n : Nat} (hn : 2 <= n)
    {SA SB : V → List V → Nat}
    (hseg : ∀ t b, b.length = n → SA t b < SB t b ∧ SB t b <= n ∧
      pos t b (SA t b) = pos t b (SB t b) ∧
      (∀ x y : Nat, SA t b <= x → x < y → y < SB t b → pos t b x ≠ pos t b y))
    {s : V} {blocks pre sel post : List (List V)}
    (hdecomp : blocks = pre ++ sel ++ post)
    (hbl : ∀ b ∈ blocks, b.length = n) :
    ∃ l' : List V, Kept s l' blocks.flatten ∧
      l'.length = blocks.flatten.length -
        (blockLens (mkLen SA SB n) (wend s pre.flatten) sel).sum ∧
      blockLens (mkLen SA SB n) (wend s pre.flatten) sel =
        ((blockLens (mkLen SA SB n) s blocks).drop pre.length).take sel.length := by
  apply kept_replace_blocks (rep := mkRep SA SB n) (ℓ := mkLen SA SB n) hdecomp
  · intro t b hb
    have hb2 : b ∈ blocks := by
      rw [hdecomp]
      rw [List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_left _ hb)
    have h := mkRep_spec (s := t) (b := b) hseg (hbl b hb2)
    exact h.1
  · intro t b hb
    have hb2 : b ∈ blocks := by
      rw [hdecomp]
      rw [List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_left _ hb)
    have h := mkRep_spec (s := t) (b := b) hseg (hbl b hb2)
    have hle : mkLen SA SB n t b <= n := h.2.2.2.1
    have hblen : b.length = n := hbl b hb2
    exact ⟨by omega, h.2.1⟩

/-- Explicit replace: like kept_replace_blocks but with the kept walk
    given explicitly as pre.flatten ++ delBlocks rep _ sel ++ post.flatten. -/
theorem kept_replace_explicit {rep : V → List V → List V} {ℓ : V → List V → Nat}
    {s : V} {blocks pre sel post : List (List V)}
    (hdecomp : blocks = pre ++ sel ++ post)
    (hrep : ∀ t b, b ∈ sel → Kept t (rep t b) b)
    (hlen : ∀ t b, b ∈ sel → ℓ t b <= b.length ∧ (rep t b).length = b.length - ℓ t b) :
    Kept s (pre.flatten ++ delBlocks rep (wend s pre.flatten) sel ++ post.flatten)
      blocks.flatten ∧
    (pre.flatten ++ delBlocks rep (wend s pre.flatten) sel ++ post.flatten).length =
      blocks.flatten.length - (blockLens ℓ (wend s pre.flatten) sel).sum ∧
    blockLens ℓ (wend s pre.flatten) sel =
      ((blockLens ℓ s blocks).drop pre.length).take sel.length := by
  have hflat : blocks.flatten = (pre.flatten ++ sel.flatten) ++ post.flatten := by
    rw [hdecomp]; simp [List.flatten_append, List.append_assoc]
  have h1 := Kept.append (Kept.refl s pre.flatten) (kept_delBlocks sel (wend s pre.flatten) hrep)
  have h2 := Kept.append h1 (Kept.refl _ post.flatten)
  have hkept : Kept s (pre.flatten ++ delBlocks rep (wend s pre.flatten) sel ++ post.flatten)
      ((pre.flatten ++ sel.flatten) ++ post.flatten) := h2
  rw [← hflat] at hkept
  refine ⟨hkept, ?_, ?_⟩
  · have hd := length_delBlocks sel (wend s pre.flatten)
      (fun t b hb => (hlen t b hb).1) (fun t b hb => (hlen t b hb).2)
    have hsumbound := sum_blockLens_le sel (wend s pre.flatten)
      (fun t b hb => (hlen t b hb).1)
    simp only [List.length_append]
    rw [hd, hflat]
    simp only [List.length_append]
    omega
  · have hBL : blockLens ℓ s blocks =
        blockLens ℓ s pre ++ (blockLens ℓ (wend s pre.flatten) sel ++
          blockLens ℓ (wend (wend s pre.flatten) sel.flatten) post) := by
      rw [hdecomp, blockLens_append, blockLens_append]
      simp only [List.flatten_append, wend_append, List.append_assoc]
    rw [hBL]
    simp [blockLens_length, List.drop_append_of_le_length, List.take_append_of_le_length]

/-- kept_append_AB variant: A1 ++ repList X t ++ B1 kept in A ++ X^q ++ B without e
    hypothesis (e is inferred from B1's start). -/
theorem kept_append_AB2 {s v : V} {A A1 B B1 X : List V} {t q : Nat}
    (hA : Kept s A1 A) (hB : Kept v B1 B)
    (hX : Kept v (repList X t) (repList X q))
    (hAend : wend s A = v) (hXclosed : wend v X = v) :
    Kept s (A1 ++ repList X t ++ B1) (A ++ repList X q ++ B) := by
  have h1 : Kept (wend s A) (repList X t) (repList X q) := by rw [hAend]; exact hX
  have hAX : Kept s (A1 ++ repList X t) (A ++ repList X q) := Kept.append hA h1
  have hB' : Kept (wend s (A ++ repList X q)) B1 B := by
    have e : wend s (A ++ repList X q) = v := by rw [wend_append, hAend, wend_repList hXclosed]
    rw [e]; exact hB
  have h2 := Kept.append hAX hB'
  simpa only [List.append_assoc] using h2

/-- delBlocks over append splits. -/
theorem delBlocks_append_aux {rep : V → List V → List V} {s : V} {xs ys : List (List V)} :
    delBlocks rep s (xs ++ ys) = delBlocks rep s xs ++ delBlocks rep (wend s xs.flatten) ys := by
  induction xs generalizing s with
  | nil => simp [delBlocks]
  | cons b bs ih =>
    show rep s b ++ delBlocks rep (wend s b) (bs ++ ys) =
      (rep s b ++ delBlocks rep (wend s b) bs) ++
        delBlocks rep (wend s ((b :: bs).flatten)) ys
    rw [ih]
    simp only [List.flatten_cons, wend_append, List.append_assoc]

theorem countA {αn βn c SF SBp ℓc jn n p q : Nat}
    (hαβ : αn + βn = c) (hSF : SF + ℓc + SBp = jn) (hle1 : SF <= αn)
    (hle2 : SBp <= βn) (hpq : p + q = n) (hℓ : ℓc <= p) (hc : n <= c)
    (hjn : n <= jn) :
    (αn - SF) + (p - ℓc) + (jn - n) + (q + (βn - SBp)) = c := by omega

theorem countB {αn βn c SF SBp ℓc jn n p q : Nat}
    (hαβ : αn + βn = c) (hSF : SF + ℓc + SBp = jn) (hle1 : SF <= αn)
    (hle2 : SBp <= βn) (hpq : p + q = n) (hℓ : ℓc <= q) (hc : n <= c)
    (hjn : n <= jn) :
    (αn - SF) + p + (jn - n) + ((q - ℓc) + (βn - SBp)) = c := by omega

theorem countC {αn βn c SF SBp ℓc jn n ca2 cb2 k : Nat}
    (hαβ : αn + βn = c) (hSF : SF + ℓc + SBp = jn) (hle1 : SF <= αn)
    (hle2 : SBp <= βn) (hℓ : ℓc = cb2 - ca2) (hca : ca2 <= cb2) (hcb : cb2 <= n)
    (hk : k <= n) (hjn : 2 * n <= jn) :
    (αn - SF) + ca2 + (n - k) + (jn - 2 * n) + k + (n - cb2) + (βn - SBp) = c := by omega

set_option maxHeartbeats 1600000 in
theorem exists_crossing {n q : Nat} (hn : 2 <= n) (hcard : Fintype.card V = n)
    (hq : n * (n - 1) + 2 <= q)
    (SA SB : V → List V → Nat)
    (hseg : ∀ t b, b.length = n →
      SA t b < SB t b ∧ SB t b <= n ∧ pos t b (SA t b) = pos t b (SB t b) ∧
        (∀ x y : Nat, SA t b <= x → x < y → y < SB t b → pos t b x ≠ pos t b y))
    {s v e : V} {X : List V} (hXclosed : wend v X = v) (hXlen : X.length = n)
    (hXsimple : ∀ x y : Nat, x < y → y < X.length → pos v X x ≠ pos v X y)
    {A B : List V} (hAend : wend s A = v) (hBend : wend v B = e)
    (htot : A.length + B.length = n * n) :
    ∃ A' B' : List V, ∃ t : Nat,
      Kept v (repList X t) (repList X q) ∧ t <= q ∧
      Kept s (A' ++ repList X t ++ B') (A ++ repList X q ++ B) ∧
      A'.length + t * n + B'.length = n * (n - 1) := by
  have hn0 : 0 < n := by omega
  have hnn : n * n = n * (n - 1) + n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    show (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2)
    ring
  have hAeq : A.length = (A.length / n) * n + A.length % n := by
    have h1 := Nat.div_add_mod A.length n
    rw [Nat.mul_comm] at h1
    exact h1.symm
  have hBeq : B.length = (B.length / n) * n + B.length % n := by
    have h1 := Nat.div_add_mod B.length n
    rw [Nat.mul_comm] at h1
    exact h1.symm
  set FA := chunksFront n A with hFAdef
  set FB := chunksFront n B with hFBdef
  have hFAlen : ∀ b ∈ FA, b.length = n := fun b hb => mem_chunksFront_length hn0 hb
  have hFBlEN : ∀ b ∈ FB, b.length = n := fun b hb => mem_chunksBack_length hn0 hb
  have hFAflat : FA.flatten = A.take ((A.length / n) * n) := flatten_chunksFront n A hn0
  have hFBflat : FB.flatten = B.take ((B.length / n) * n) := flatten_chunksFront n B hn0
  have hFAlength : FA.length = A.length / n := chunksFront_length n A
  have hFBlen : FB.length = B.length / n := chunksBack_length n B
  have hℓ_FA : ∀ x ∈ blockLens (mkLen SA SB n) s FA, 1 <= x ∧ x <= n :=
    mkLen_bounds_in hseg hFAlen
  have hℓ_FB : ∀ x ∈ blockLens (mkLen SA SB n) v FB, 1 <= x ∧ x <= n :=
    mkLen_bounds_in hseg hFBlEN
  by_cases hwin : n <= A.length / n + B.length / n
  · -- At least n windows: delete j*n (1 ≤ j ≤ n) via exists_shorten_AB,
    -- then keep X^(q-j) … more precisely A' ++ X^(q-j) ++ B' has length
    -- n² - jn + (q-j)n = n(n-1) + qn - 2jn … instead: A' ++ B' kept with
    -- |A'|+|B'| = n² - jn, and A' ++ X^(j-1) ++ B' kept in A ++ X^q ++ B
    -- of length n² - jn + (j-1)n = n² - n = n(n-1). j ≥ 1 so j - 1 ≥ 0,
    -- j - 1 ≤ q since j ≤ n ≤ q (q ≥ n(n-1) ≥ n).
    obtain ⟨A1, B1, j, hA1kept, hB1kept, hlen1, hj1, hjn⟩ :=
      exists_shorten_AB hn (by omega) (le_refl n) hcard hAend hwin SA SB hseg
    have hjq : j - 1 <= q := by
      have h1 : n <= q := by
        have h2 : n * 1 <= n * (n - 1) := Nat.mul_le_mul_left n (by omega)
        omega
      omega
    refine ⟨A1, B1, j - 1, kept_repList_le hXclosed (by omega), hjq, ?_, ?_⟩
    · exact kept_append_AB (e := e) hA1kept hB1kept (kept_repList_le hXclosed hjq) hAend hXclosed
    · have hXL : (repList X (j - 1)).length = (j - 1) * n := by
        rw [length_repList, hXlen]
      have hnn2 : n * (n - 1) + n = n * n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        show (m + 2) * (m + 1) + (m + 2) = (m + 2) * (m + 2)
        ring
      have hmul : (j - 1) * n = j * n - n := by rw [Nat.sub_mul, Nat.one_mul]
      have hjn' : j * n <= n * n := Nat.mul_le_mul_right n hjn
      have hsum1 : A1.length + B1.length = n * n - j * n := by
        have h1 : A.length + B.length - j * n = A1.length + B1.length := hlen1.symm
        omega
      have hXL' : (repList X (j - 1)).length = j * n - n := by omega
      have hgoal : A1.length + (repList X (j - 1)).length + B1.length = n * (n - 1) := by
        have hnn1 : n ≤ n * n := by
          have h4 : 1 * n <= n * n := Nat.mul_le_mul_right n (by omega)
          simpa using h4
        have hjn'' : n <= j * n := by
          have h4 : 1 * n <= j * n := Nat.mul_le_mul_right n hj1
          simpa using h4
        have h2 : (A1.length + B1.length) + (j * n - n) = n * (n - 1) := by
          rw [hsum1]
          omega
        omega
      have hgoal2 : A1.length + (j - 1) * n + B1.length = n * (n - 1) := by
        rw [← hXL]
        exact hgoal
      exact hgoal2
  · -- Fewer than n windows: α + β < n, α + β = n - 1 (since total = n²),
    -- a + b = n with a, b ≥ 1. Split A = Apre ++ A0, B = B0 ++ Bpost.
    push_neg at hwin
    have ha : A.length % n < n := Nat.mod_lt _ hn0
    have hb : B.length % n < n := Nat.mod_lt _ hn0
    have hαβ : A.length / n + B.length / n = n - 1 := by
      have h1 : A.length + B.length = (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by
        have h2 := Nat.div_add_mod A.length n
        have h3 := Nat.div_add_mod B.length n
        have h4 : A.length = (A.length / n) * n + A.length % n := by rw [Nat.mul_comm] at h2; exact h2.symm
        have h5 : B.length = (B.length / n) * n + B.length % n := by rw [Nat.mul_comm] at h3; exact h3.symm
        have h6 : A.length + B.length = ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) := by
          conv_lhs => rw [h4, h5]
        have h7 : ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) =
            (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by ring
        omega
      have hmul1 : (A.length / n + B.length / n + 1) * n <= (n - 1 + 1) * n :=
        Nat.mul_le_mul_right n (by omega)
      have hge : n * n <= A.length + B.length := by rw [htot]
      have hmodsum : A.length % n + B.length % n < 2 * n := by omega
      have hsumEq : A.length + B.length =
          (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by
        have h2 := Nat.div_add_mod A.length n
        have h3 := Nat.div_add_mod B.length n
        have h4 : A.length = (A.length / n) * n + A.length % n := by
          rw [Nat.mul_comm] at h2
          exact h2.symm
        have h5 : B.length = (B.length / n) * n + B.length % n := by
          rw [Nat.mul_comm] at h3
          exact h3.symm
        have h6 : A.length + B.length =
            ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) := by
          conv_lhs => rw [h4, h5]
        have h7 : ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) =
            (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by ring
        omega
      by_contra hne
      have hle2 : A.length / n + B.length / n <= n - 2 := by omega
      have hle3 : (A.length / n + B.length / n) * n <= (n - 2) * n :=
        Nat.mul_le_mul_right n hle2
      have enn : (n - 2) * n + 2 * n = n * n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        show m * (m + 2) + 2 * (m + 2) = (m + 2) * (m + 2)
        ring
      omega
    have hab : A.length % n + B.length % n = n := by
      have hsumEq : A.length + B.length =
          (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by
        have h2 := Nat.div_add_mod A.length n
        have h3 := Nat.div_add_mod B.length n
        have h4 : A.length = (A.length / n) * n + A.length % n := by
          rw [Nat.mul_comm] at h2
          exact h2.symm
        have h5 : B.length = (B.length / n) * n + B.length % n := by
          rw [Nat.mul_comm] at h3
          exact h3.symm
        have h6 : A.length + B.length =
            ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) := by
          conv_lhs => rw [h4, h5]
        have h7 : ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) =
            (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by ring
        omega
      have hαβmul : (A.length / n + B.length / n) * n = (n - 1) * n := by rw [hαβ]
      have hnn2 : (n - 1) * n + n = n * n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        show (m + 1) * (m + 2) + (m + 2) = (m + 2) * (m + 2)
        ring
      omega
    have ha1 : 1 <= A.length % n := by
      by_contra hcc
      push_neg at hcc
      have h0 : A.length % n = 0 := by omega
      omega
    have hb1 : 1 <= B.length % n := by omega
    obtain ⟨Apre, A0, hAdecomp, hA0len⟩ : ∃ Apre A0 : List V, A = Apre ++ A0 ∧ A0.length = A.length % n := by
      exact ⟨A.take (A.length - A.length % n), A.drop (A.length - A.length % n),
        (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega⟩
    obtain ⟨B0, Bpost, hBdecomp, hB0len⟩ : ∃ B0 Bpost : List V, B = B0 ++ Bpost ∧ B0.length = B.length % n := by
      exact ⟨B.take (B.length % n), B.drop (B.length % n),
        (List.take_append_drop _ _).symm, by rw [List.length_take, min_eq_left (by omega)]⟩
    have hA0len' : A0.length = A.length % n := hA0len
    have hB0len' : B0.length = B.length % n := hB0len
    have hA0B0len : (A0 ++ B0).length = n := by rw [List.length_append, hA0len', hB0len']; omega
    have hAprelen : Apre.length = (A.length / n) * n := by
      have h1 : A.length = (A.length / n) * n + A.length % n := by
        have h2 := Nat.div_add_mod A.length n
        rw [Nat.mul_comm] at h2
        exact h2.symm
      have hlenA : A.length = Apre.length + A.length % n := by
        conv_lhs => rw [hAdecomp]
        rw [List.length_append, hA0len']
      omega
    have hBpostlen : Bpost.length = (B.length / n) * n := by
      have h1 : B.length = (B.length / n) * n + B.length % n := by
        have h2 := Nat.div_add_mod B.length n
        rw [Nat.mul_comm] at h2
        exact h2.symm
      have hlenB : B.length = B.length % n + Bpost.length := by
        conv_lhs => rw [hBdecomp]
        rw [List.length_append, hB0len']
      omega
    have hApreFA : Apre = FA.flatten := by
      have h1 : A.length - A.length % n = (A.length / n) * n := by
        have h2 := Nat.div_add_mod A.length n
        rw [Nat.mul_comm] at h2
        omega
      have hApreEq : Apre = A.take (A.length - A.length % n) := by
        have hsplit : A = A.take (A.length - A.length % n) ++ A.drop (A.length - A.length % n) :=
          (List.take_append_drop _ _).symm
        have hlenPre : Apre.length = A.length - A.length % n := by
          have h2 := Nat.div_add_mod A.length n
          rw [Nat.mul_comm] at h2
          omega
        have ht1 : (Apre ++ A0).take Apre.length = Apre := List.take_left
        have ht2 : (A.take (A.length - A.length % n) ++ A.drop (A.length - A.length % n)).take Apre.length =
            A.take (A.length - A.length % n) := by
          have htake : (A.take (A.length - A.length % n)).length = Apre.length := by
            rw [List.length_take, hlenPre]
            have h2 := Nat.div_add_mod A.length n
            rw [Nat.mul_comm] at h2
            omega
          rw [← htake]
          exact List.take_left
        rw [← hAdecomp, hsplit] at ht1
        rw [ht2] at ht1
        exact ht1.symm
      rw [hApreEq, h1, hFAflat]
    -- Boundary walk: start at wend s Apre. A = Apre ++ A0, so
    -- wend s Apre is the start of A0; A0 ++ B0 traversed from there.
    set w0 := wend s Apre with hw0
    have hA0drop : A.drop Apre.length = A0 := by
      rw [hAdecomp, List.drop_append_of_le_length (le_refl _), List.drop_eq_nil_iff.mpr (le_refl _), List.nil_append]
    have hA0seg : seg A Apre.length (A.length) = A0 := by
      unfold seg
      rw [hA0drop]
      have hlen : A.length - Apre.length = A0.length := by
        have h1 : A.length = Apre.length + A0.length := by
          conv_lhs => rw [hAdecomp]
          rw [List.length_append]
        omega
      rw [hlen]
      exact List.take_of_length_le (le_refl _)
    obtain ⟨ca, cb, hcalt, hcb, hcpos, hcmin⟩ := exists_min_repeat (pos w0 (A0 ++ B0)) hcard
    set c := seg (A0 ++ B0) ca cb with hcdef
    set u := pos w0 (A0 ++ B0) ca with hudef
    have hclen : c.length = cb - ca := by
      rw [hcdef]
      exact seg_length (by omega) (by omega)
    have hcpos' : pos w0 (A0 ++ B0) ca = pos w0 (A0 ++ B0) cb := hcpos
    have hwendc : wend u c = u := by
      have h1 : pos w0 (A0 ++ B0) (ca + (cb - ca)) = wend (pos w0 (A0 ++ B0) ca) ((A0 ++ B0).drop ca |>.take (cb - ca)) :=
        pos_gap w0 (A0 ++ B0) (a := ca) (m := cb - ca) (by omega)
      have h2 : ca + (cb - ca) = cb := by omega
      rw [h2] at h1
      rw [hcpos'] at h1
      have h3 : ((A0 ++ B0).drop ca).take (cb - ca) = c := rfl
      rw [h3] at h1
      have h4 : pos w0 (A0 ++ B0) cb = u := hcpos'.symm
      rw [h4] at h1
      exact h1.symm
    -- Rebuild the block list respecting length n: the middle window mid is
    -- the length-n window of A0 ++ B0 starting at 0, i.e. A0 ++ B0 itself.
    -- Blocks: FA (from s) ++ [A0 ++ B0] ++ FBack where FBack is chunksBack.
    have hFBflat : FB.flatten = B.take ((B.length / n) * n) := flatten_chunksFront n B hn0
    set mid := A0 ++ B0 with hmiddef
    have hmidlen : mid.length = n := hA0B0len
    set FBpost := chunkBlocks n Bpost (B.length / n) with hFBpostdef
    have hFBackMem : ∀ b ∈ FBpost, b.length = n := by
      intro b hb
      rw [hFBpostdef] at hb
      apply length_mem_chunkBlocks _ hb
      omega
    have hBackLen : FBpost.length = B.length / n := by
      rw [hFBpostdef]
      exact chunkBlocks_length n Bpost _
    have hBackFlat : FBpost.flatten = Bpost := by
      rw [hFBpostdef, flatten_chunkBlocks n Bpost (B.length / n) (by omega)]
      have hle : Bpost.length <= (B.length / n) * n := by rw [hBpostlen]
      exact List.take_of_length_le hle
    set blocks := FA ++ [mid] ++ FBpost with hblocksdef
    have hblockslen : blocks.length = n := by
      rw [hblocksdef, List.length_append, List.length_append, hFAlength, hBackLen]
      simp
      omega
    have hmemBlocks : ∀ b ∈ blocks, b.length = n := by
      intro b hb
      rw [hblocksdef] at hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with h | h
      · rcases h with h1 | h1
        · exact hFAlen b h1
        · rw [h1]; exact hmidlen
      · exact hFBackMem b h
    have hw0eq : wend s FA.flatten = w0 := by
      rw [hw0]
      have h1 : FA.flatten = Apre := hApreFA.symm
      rw [h1]
    have hℓb : ∀ x ∈ blockLens (mkLen SA SB n) s blocks, 1 <= x ∧ x <= n := by
      intro x hx
      obtain ⟨b, hb, tt, rfl⟩ := exists_of_mem_blockLens hx
      have hb2 : b.length = n := hmemBlocks b hb
      have hs := mkRep_spec (s := tt) (b := b) hseg hb2
      exact ⟨hs.2.2.1, hs.2.2.2.1⟩
    obtain ⟨a10, b10, ha10b, hb10le, hdvd10⟩ :=
      exists_segment_sum_dvd hn0 (blockLens (mkLen SA SB n) s blocks) (by
        rw [blockLens_length, hblockslen])
    set S10 := (((blockLens (mkLen SA SB n) s blocks).drop a10).take (b10 - a10)).sum with hS10def
    have hS10mem : ∀ x ∈ ((blockLens (mkLen SA SB n) s blocks).drop a10).take (b10 - a10),
        x ∈ blockLens (mkLen SA SB n) s blocks :=
      fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
    have hS10pos : 1 <= S10 := by
      have hne : ((blockLens (mkLen SA SB n) s blocks).drop a10).take (b10 - a10) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop, blockLens_length, hblockslen]
        omega
      exact one_le_sum _ (fun x hx => (hℓb x (hS10mem x hx)).1) hne
    have hS10le : S10 <= n * n := by
      have h1 := sum_le_length_mul (((blockLens (mkLen SA SB n) s blocks).drop a10).take (b10 - a10)) n
        (fun x hx => (hℓb x (hS10mem x hx)).2)
      rw [List.length_take, List.length_drop, blockLens_length, hblockslen] at h1
      have h2 : b10 - a10 <= n := by omega
      calc S10 <= (min (b10 - a10) (n - a10)) * n := h1
        _ <= (b10 - a10) * n := Nat.mul_le_mul_right n (min_le_left _ _)
        _ <= n * n := Nat.mul_le_mul_right n h2
    obtain ⟨j10, hj10S⟩ : ∃ j, S10 = n * j := hdvd10
    have hj101 : 1 <= j10 := by
      rcases Nat.eq_zero_or_pos j10 with hj0 | hj0
      · rw [hj0] at hj10S
        simp at hj10S
        omega
      · exact hj0
    have hj10n : j10 <= n := by
      by_contra hjbig
      push_neg at hjbig
      have hlt : n * n < n * j10 := (Nat.mul_lt_mul_left hn0).mpr hjbig
      omega
    -- Positions: FA has α blocks, mid is block α, chunksBack starts at α+1.
    have hαval : FA.length = A.length / n := hFAlength
    have hαlt : A.length / n < n := by omega
    set pre := blocks.take a10 with hpredef
    set sel := (blocks.drop a10).take (b10 - a10) with hseldef
    set post := blocks.drop b10 with hpostdef
    have hdecomp : blocks = pre ++ sel ++ post := by
      rw [hpredef, hseldef, hpostdef]
      have e1 : blocks.take a10 ++ blocks.drop a10 = blocks := List.take_append_drop a10 blocks
      have e2 : (blocks.drop a10).take (b10 - a10) ++ (blocks.drop a10).drop (b10 - a10) =
          blocks.drop a10 := List.take_append_drop (b10 - a10) (blocks.drop a10)
      have e3 : (blocks.drop a10).drop (b10 - a10) = blocks.drop b10 := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [e3] at e2
      calc blocks = blocks.take a10 ++ blocks.drop a10 := e1.symm
        _ = blocks.take a10 ++ ((blocks.drop a10).take (b10 - a10) ++ blocks.drop b10) := by rw [e2]
        _ = blocks.take a10 ++ (blocks.drop a10).take (b10 - a10) ++ blocks.drop b10 := by
            rw [List.append_assoc]
    have hselMem : ∀ b ∈ sel, b.length = n := by
      intro b hb
      rw [hseldef] at hb
      exact hmemBlocks b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
    have hrepKept : ∀ t b, b ∈ sel → Kept t ((mkRep SA SB n) t b) b :=
      fun t b hb => (mkRep_spec (s := t) (b := b) hseg (hselMem b hb)).1
    have hrepLen : ∀ t b, b ∈ sel → mkLen SA SB n t b <= b.length ∧
        ((mkRep SA SB n) t b).length = b.length - mkLen SA SB n t b :=
      fun t b hb => ⟨by
        have h1 := (mkRep_spec (s := t) (b := b) hseg (hselMem b hb)).2.2.2.1
        rw [hselMem b hb]
        exact h1, (mkRep_spec (s := t) (b := b) hseg (hselMem b hb)).2.1⟩
    obtain ⟨hKkept, hKlen, hselLens⟩ := kept_replace_explicit hdecomp hrepKept hrepLen
    have hselSum : (blockLens (mkLen SA SB n) (wend s pre.flatten) sel).sum = S10 := by
      rw [hselLens]
      have hpreLen : pre.length = a10 := by
        rw [hpredef, List.length_take, hblockslen, min_eq_left (by omega)]
      have hselLen : sel.length = b10 - a10 := by
        rw [hseldef, List.length_take, List.length_drop, hblockslen, min_eq_left (by omega)]
      rw [hpreLen, hselLen]
    -- K length and flatten identification.
    have hblocksFlat : blocks.flatten = Apre ++ mid ++ Bpost := by
      have h1 : FA.flatten = Apre := hApreFA.symm
      have hBpostEq : Bpost = B.drop (B.length % n) := by
        have hsplit : B = B.take (B.length % n) ++ B.drop (B.length % n) :=
          (List.take_append_drop _ _).symm
        have hlenB : B.length % n + (B.length / n) * n = B.length := by
          have h2 := Nat.div_add_mod B.length n
          rw [Nat.mul_comm] at h2
          omega
        have hlenDrop : (B.drop (B.length % n)).length = Bpost.length := by
          rw [List.length_drop, hBpostlen]
          omega
        have ht1 : (B0 ++ Bpost).take (B.length % n) = B0 := by
          rw [← hB0len']
          exact List.take_left
        have htakeLen : (B.take (B.length % n)).length = B.length % n := by
          rw [List.length_take]
          exact min_eq_left (by
            have h2 := Nat.div_add_mod B.length n
            rw [Nat.mul_comm] at h2
            omega)
        have ht2 : ((B.take (B.length % n) ++ B.drop (B.length % n))).take (B.length % n) =
            B.take (B.length % n) := by
          have h : ((B.take (B.length % n) ++ B.drop (B.length % n))).take (B.take (B.length % n)).length =
              B.take (B.length % n) := List.take_left
          rw [htakeLen] at h
          exact h
        have hB0Eq : B0 = B.take (B.length % n) := by
          have ht1' : ((B.take (B.length % n) ++ B.drop (B.length % n))).take (B.length % n) = B0 := by
            have hsplit2 : B.take (B.length % n) ++ B.drop (B.length % n) = B := hsplit.symm
            have h1 : B = B0 ++ Bpost := hBdecomp
            have hlenB : (B0 ++ Bpost).length = B.length := by rw [← h1]
            have h2 : ((B.take (B.length % n) ++ B.drop (B.length % n))).take (B.length % n) =
                (B0 ++ Bpost).take (B.length % n) := by rw [hsplit2, ← h1]
            rw [h2]
            exact ht1
          rw [ht2] at ht1'
          exact ht1'.symm
        have hBpostEq2 : Bpost = B.drop (B.length % n) := by
          have h1 : B0 ++ Bpost = B.take (B.length % n) ++ B.drop (B.length % n) := by
            rw [← hBdecomp]
            exact hsplit
          have h2 : Bpost.length = (B.drop (B.length % n)).length := hlenDrop.symm
          have hlen1 : B0.length = (B.take (B.length % n)).length := by rw [hB0len', htakeLen]
          exact (List.append_inj h1 hlen1).2
        exact hBpostEq2
      have h2 : FBpost.flatten = Bpost := hBackFlat
      rw [hblocksdef]
      simp only [List.flatten_append, List.flatten_singleton]
      rw [h1, h2]
    -- K length: |K| = n² - S10 = n² - j10·n.
    have hKlen2 : (pre.flatten ++ delBlocks (mkRep SA SB n) (wend s pre.flatten) sel ++ post.flatten).length =
        n * n - n * j10 := by
      have h1 := hKlen
      rw [hselSum, hj10S, hblocksFlat] at h1
      have hflatLen : (Apre ++ mid ++ Bpost).length = n * n := by
        rw [List.length_append, List.length_append, hAprelen, hmidlen, hBpostlen]
        have h2 : A.length = (A.length / n) * n + A.length % n := by
          have h3 := Nat.div_add_mod A.length n
          rw [Nat.mul_comm] at h3
          exact h3.symm
        have h4 : B.length = (B.length / n) * n + B.length % n := by
          have h3 := Nat.div_add_mod B.length n
          rw [Nat.mul_comm] at h3
          exact h3.symm
        have h5 : (A.length / n) * n + (B.length / n) * n = (n - 1) * n := by
          have h6 : A.length / n + B.length / n = n - 1 := hαβ
          rw [← Nat.add_mul, h6]
        have h7 : (n - 1) * n + n = n * n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          show (m + 1) * (m + 2) + (m + 2) = (m + 2) * (m + 2)
          ring
        omega
      rw [hflatLen] at h1
      exact h1
    -- Decompose K's three parts in terms of A-side / mid / B-side.
    have hαlen : FA.length = A.length / n := hFAlength
    have hpreEq : pre.flatten ++ sel.flatten ++ post.flatten = Apre ++ mid ++ Bpost := by
      have h1 : pre ++ sel ++ post = blocks := hdecomp.symm
      have h2 : (pre ++ sel ++ post).flatten = blocks.flatten := by rw [h1]
      simp only [List.flatten_append] at h2
      rw [hblocksFlat] at h2
      have h3 : pre.flatten ++ sel.flatten ++ post.flatten =
          (pre.flatten ++ sel.flatten) ++ post.flatten := by rw [List.append_assoc]
      rw [h3]
      exact h2
    -- delBlocks over sel splits at block boundaries; we only need: delBlocks
    -- over a suffix/prefix of blocks is kept. Instead of analyzing sel's
    -- position abstractly, case on whether sel ⊆ FA-part, ⊆ FBpost-part,
    -- or contains mid.
    -- K kept in blocks.flatten; rewrite target via hblocksFlat.
    have hKkept2 : Kept s (pre.flatten ++ delBlocks (mkRep SA SB n) (wend s pre.flatten) sel ++ post.flatten)
        (Apre ++ mid ++ Bpost) := by
      rw [← hblocksFlat]
      exact hKkept
    -- Positional case split: FA has α = FA.length blocks, mid is block α
    -- (0-indexed), FBpost follows. Segment [a10, b10) of the block list.
    set α := FA.length with hαdef
    have hαeq : α = A.length / n := hαval
    have hβeq : FBpost.length = B.length / n := hBackLen
    by_cases hcrossPos : a10 <= α ∧ α < b10
    · -- Crossing (positional): segment covers mid and maybe neighbors.
      obtain ⟨ha10α, hαb10⟩ := hcrossPos
      set selA := FA.drop a10 with hselAdef
      set rB := b10 - α - 1 with hrBdef
      set selB := FBpost.take rB with hselBdef
      set eh := wend v B0 with hehdef
      have hpreX : pre = FA.take a10 := by
        rw [hpredef, hblocksdef, List.append_assoc,
          List.take_append_of_le_length (by omega : a10 <= FA.length)]
      have hselDecomp : sel = selA ++ [mid] ++ selB := by
        rw [hseldef, hblocksdef, hselAdef, hselBdef]
        have h1 : (FA ++ [mid] ++ FBpost).drop a10 = FA.drop a10 ++ [mid] ++ FBpost := by
          rw [show FA ++ [mid] ++ FBpost = (FA ++ [mid]) ++ FBpost from by rw [List.append_assoc],
            List.drop_append_of_le_length (by simp only [List.length_append, ← hαdef]; omega : a10 <= (FA ++ [mid]).length)]
          rw [List.drop_append]
          have hz : a10 - FA.length = 0 := by omega
          rw [hz]
          simp
        rw [h1]
        have h2 : b10 - a10 = (FA.drop a10).length + 1 + rB := by
          simp only [List.length_drop, ← hαdef]
          omega
        rw [h2, List.take_append]
        have h3 : ((FA.drop a10 ++ [mid]).take ((FA.drop a10).length + 1 + rB)) = FA.drop a10 ++ [mid] :=
          List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
        rw [h3]
        have h4 : (FA.drop a10).length + 1 + rB - (FA.drop a10 ++ [mid]).length = rB := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [h4]
      -- Local replacement on FA side.
      have hdecompA : FA = (FA.take a10) ++ selA ++ [] := by
        rw [hselAdef]
        simp [List.take_append_drop a10 FA]
      have hmemA : ∀ b ∈ selA, b.length = n := by
        intro b hb
        rw [hselAdef] at hb
        exact hFAlen b (List.mem_of_mem_drop hb)
      have hrepA : ∀ t b, b ∈ selA → Kept t ((mkRep SA SB n) t b) b :=
        fun t b hb => (mkRep_spec (s := t) (b := b) hseg (hmemA b hb)).1
      have hrepLenA : ∀ t b, b ∈ selA → mkLen SA SB n t b <= b.length ∧
          ((mkRep SA SB n) t b).length = b.length - mkLen SA SB n t b :=
        fun t b hb => ⟨by
          have h1 := (mkRep_spec (s := t) (b := b) hseg (hmemA b hb)).2.2.2.1
          rw [hmemA b hb]; exact h1, (mkRep_spec (s := t) (b := b) hseg (hmemA b hb)).2.1⟩
      obtain ⟨hA1kept0, hA1len0, hA1lens0⟩ :=
        kept_replace_explicit (s := s) (blocks := FA) hdecompA hrepA hrepLenA
      simp only [List.flatten_nil, List.append_nil] at hA1kept0 hA1len0
      set A1 := (FA.take a10).flatten ++ delBlocks (mkRep SA SB n) (wend s (FA.take a10).flatten) selA with hA1def
      set SF := (blockLens (mkLen SA SB n) (wend s (FA.take a10).flatten) selA).sum with hSFdef
      have hFAlenTotX : FA.flatten.length = α * n := by
        have h1 : Apre.length = FA.flatten.length := by rw [hApreFA]
        rw [← h1, hAprelen, hαeq]
      have hA1kept : Kept s A1 Apre := by
        rw [hA1def]
        have h1 : FA.flatten = Apre := hApreFA.symm
        rw [← h1]
        exact hA1kept0
      have hA1lenV : A1.length = α * n - SF := by
        rw [hA1def, hA1len0, hFAlenTotX]
      have hboundsA : ∀ x ∈ blockLens (mkLen SA SB n) (wend s (FA.take a10).flatten) selA, x <= n := by
        intro x hx
        obtain ⟨b, hb, tt, rfl⟩ := exists_of_mem_blockLens hx
        have hb2 : b.length = n := hmemA b hb
        exact (mkRep_spec (s := tt) (b := b) hseg hb2).2.2.2.1
      have hleSF : SF <= α * n := by
        have hsum := sum_le_length_mul (blockLens (mkLen SA SB n) (wend s (FA.take a10).flatten) selA) n hboundsA
        rw [← hSFdef] at hsum
        calc SF <= selA.length * n := by
              rw [blockLens_length] at hsum
              exact hsum
          _ <= α * n := Nat.mul_le_mul_right n (by
              rw [hselAdef, List.length_drop, ← hαdef]; omega)
      -- Local replacement on FBpost side (from eh).
      have hdecompB : FBpost = [] ++ selB ++ FBpost.drop rB := by
        rw [hselBdef]
        simp [List.take_append_drop rB FBpost]
      have hmemB : ∀ b ∈ selB, b.length = n := by
        intro b hb
        rw [hselBdef] at hb
        exact hFBackMem b (List.mem_of_mem_take hb)
      have hrepB : ∀ t b, b ∈ selB → Kept t ((mkRep SA SB n) t b) b :=
        fun t b hb => (mkRep_spec (s := t) (b := b) hseg (hmemB b hb)).1
      have hrepLenB : ∀ t b, b ∈ selB → mkLen SA SB n t b <= b.length ∧
          ((mkRep SA SB n) t b).length = b.length - mkLen SA SB n t b :=
        fun t b hb => ⟨by
          have h1 := (mkRep_spec (s := t) (b := b) hseg (hmemB b hb)).2.2.2.1
          rw [hmemB b hb]; exact h1, (mkRep_spec (s := t) (b := b) hseg (hmemB b hb)).2.1⟩
      obtain ⟨hB1kept0, hB1len0, hB1lens0⟩ :=
        kept_replace_explicit (s := eh) (blocks := FBpost) hdecompB hrepB hrepLenB
      simp only [List.flatten_nil, List.nil_append, show wend eh ([] : List V) = eh from rfl] at hB1kept0 hB1len0
      set B1 := delBlocks (mkRep SA SB n) eh selB ++ (FBpost.drop rB).flatten with hB1def
      set SBp := (blockLens (mkLen SA SB n) eh selB).sum with hSBpdef
      have hB1kept : Kept eh B1 Bpost := by
        rw [hB1def, ← hBackFlat]
        exact hB1kept0
      have hB1lenV : B1.length = (B.length / n) * n - SBp := by
        rw [hB1def, hB1len0, hBackFlat, hBpostlen]
      have hboundsB : ∀ x ∈ blockLens (mkLen SA SB n) eh selB, x <= n := by
        intro x hx
        obtain ⟨b, hb, tt, rfl⟩ := exists_of_mem_blockLens hx
        have hb2 : b.length = n := hmemB b hb
        exact (mkRep_spec (s := tt) (b := b) hseg hb2).2.2.2.1
      have hleSB : SBp <= (B.length / n) * n := by
        have hsum := sum_le_length_mul (blockLens (mkLen SA SB n) eh selB) n hboundsB
        rw [← hSBpdef] at hsum
        calc SBp <= selB.length * n := by
              rw [blockLens_length] at hsum
              exact hsum
          _ <= (B.length / n) * n := Nat.mul_le_mul_right n (by
              rw [hselBdef, List.length_take, hBackLen]
              omega)
      -- wend chain: pre ends at wend s (FA.take a10).flatten; selA ends at w0; mid from w0 to eh.
      have hws : wend s pre.flatten = wend s (FA.take a10).flatten := by rw [hpreX]
      have hwendSelA : wend (wend s pre.flatten) selA.flatten = w0 := by
        rw [hws]
        have h1 : (FA.take a10).flatten ++ selA.flatten = FA.flatten := by
          rw [hselAdef, ← List.flatten_append, List.take_append_drop]
        rw [← wend_append, h1]
        exact hw0eq
      have hwendMid : wend w0 mid = eh := by
        rw [hmiddef, hehdef, wend_append]
        have h2 : wend w0 A0 = v := by
          rw [hw0, ← wend_append, ← hAdecomp]
          exact hAend
        rw [h2]
      have hmidstart : wend (wend s pre.flatten) (selA ++ [mid]).flatten = eh := by
        rw [List.flatten_append, wend_append, hwendSelA, List.flatten_singleton]
        exact hwendMid
      -- Sum identity: SF + ℓc + SBp = j10 * n.
      set ℓc := mkLen SA SB n w0 mid with hℓcdef
      have hSF' : SF + ℓc + SBp = j10 * n := by
        have e1 : (blockLens (mkLen SA SB n) (wend s pre.flatten) sel).sum = SF + ℓc + SBp := by
          rw [hselDecomp, blockLens_append, blockLens_append, hmidstart, hwendSelA]
          rw [List.sum_append, List.sum_append]
          have h1 : (blockLens (mkLen SA SB n) (wend s pre.flatten) selA).sum = SF := by
            rw [hws, hSFdef]
          have h2 : (blockLens (mkLen SA SB n) w0 [mid]).sum = ℓc := by
            rw [hℓcdef]
            rfl
          rw [h1, h2, hSBpdef]
        rw [e1] at hselSum
        rw [hselSum, hj10S, Nat.mul_comm]
      set ca2 := SA w0 mid with hca2def
      set cb2 := SB w0 mid with hcb2def
      have hseg2 := hseg w0 mid hmidlen
      have hℓcEq : ℓc = cb2 - ca2 := by
        rw [hℓcdef]
        unfold mkLen
        rw [if_pos hmidlen, ← hca2def, ← hcb2def]
      have htq : j10 - 1 <= q := by
        have h1 : n * 1 <= n * (n - 1) := Nat.mul_le_mul_left n (by omega)
        omega
      by_cases hcb_le : cb2 <= A0.length
      · -- Segment inside A0.
        have hposA : ∀ k : Nat, k <= A0.length → pos w0 A0 k = pos w0 mid k := by
          intro k hk
          unfold pos
          rw [show A0.take k = (A0 ++ B0).take k from by
            rw [← hmiddef, List.take_append_of_le_length hk]]
        set A0' := A0.take ca2 ++ A0.drop cb2 with hA0'def
        have hkeptA0 : Kept w0 A0' A0 := by
          rw [hA0'def]
          apply kept_delSeg (by omega : ca2 <= cb2) (by omega)
          rw [hposA ca2 (by omega), hposA cb2 hcb_le]
          exact hseg2.2.2.1
        have hA'kept : Kept s (A1 ++ A0') A := by
          rw [hAdecomp]
          have h2 : Kept (wend s Apre) A0' A0 := by rw [← hw0]; exact hkeptA0
          have h3 := Kept.append hA1kept h2
          simpa using h3
        have hB'kept : Kept v (B0 ++ B1) B := by
          rw [hBdecomp]
          have h2 : Kept (wend v B0) B1 Bpost := hB1kept
          have h3 := Kept.append (Kept.refl v B0) h2
          simpa using h3
        refine ⟨A1 ++ A0', B0 ++ B1, j10 - 1, kept_repList_le hXclosed htq, htq,
          kept_append_AB2 hA'kept hB'kept (kept_repList_le hXclosed htq) hAend hXclosed, ?_⟩
        have hA0'len : A0'.length = A0.length - ℓc := by
          rw [hA0'def, List.length_append, List.length_take, List.length_drop, hℓcEq,
            min_eq_left (by omega : ca2 <= A0.length)]
          omega
        rw [List.length_append, hA1lenV, hA0'len, List.length_append, hB0len', hB1lenV]
        have hle2 : (j10 - 1) * n = j10 * n - n := by
          rw [Nat.sub_mul, Nat.one_mul]
        have hmul2 : α * n + (B.length / n) * n = (n - 1) * n := by
          rw [← Nat.add_mul, show α = A.length / n from hαeq, hαβ]
        have hnn1 : n * (n - 1) = (n - 1) * n := Nat.mul_comm _ _
        rw [hle2]
        have hc1 : n <= (n - 1) * n := by
          calc n = 1 * n := (Nat.one_mul n).symm
            _ <= (n - 1) * n := Nat.mul_le_mul_right n (by omega)
        have hJn : n <= j10 * n := by
          calc n = 1 * n := (Nat.one_mul n).symm
            _ <= j10 * n := Nat.mul_le_mul_right n hj101
        have hℓ1 : ℓc <= A0.length := by rw [hℓcEq]; omega
        have hgoal : (α * n - SF) + (A0.length - ℓc) + (j10 * n - n) +
            (B.length % n + ((B.length / n) * n - SBp)) = n * (n - 1) := by
          have h := countA hmul2 hSF' hleSF hleSB (by rw [hA0len']; exact hab) hℓ1 hc1 hJn
          rw [← hnn1] at h
          exact h
        exact hgoal
      · by_cases hca_ge : A0.length <= ca2
        · -- Segment inside B0.
          have hlenAB : A0.length + B0.length = n := by have h := hA0B0len; rwa [List.length_append] at h
          have hposB : ∀ k : Nat, k <= B0.length → pos v B0 k = pos w0 mid (A0.length + k) := by
            intro k hk
            have h1 := pos_gap w0 mid (a := A0.length) (m := k) (by rw [hmidlen]; omega)
            have hdrop : mid.drop A0.length = B0 := by
              rw [hmiddef, List.drop_append_of_le_length (le_refl _),
                List.drop_eq_nil_iff.mpr (le_refl _), List.nil_append]
            rw [hdrop] at h1
            have hmidA : pos w0 mid A0.length = v := by
              unfold pos
              rw [hmiddef, List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _), hw0, ← wend_append, ← hAdecomp]
              exact hAend
            rw [hmidA] at h1
            exact h1.symm
          set B0' := B0.take (ca2 - A0.length) ++ B0.drop (cb2 - A0.length) with hB0'def
          have hkeptB0 : Kept v B0' B0 := by
            rw [hB0'def]
            apply kept_delSeg (by omega : ca2 - A0.length <= cb2 - A0.length) (by omega)
            rw [hposB (ca2 - A0.length) (by omega), hposB (cb2 - A0.length) (by omega),
              show A0.length + (ca2 - A0.length) = ca2 from by omega,
              show A0.length + (cb2 - A0.length) = cb2 from by omega]
            exact hseg2.2.2.1
          have hA'kept : Kept s (A1 ++ A0) A := by
            rw [hAdecomp]
            have h2 : Kept (wend s Apre) A0 A0 := Kept.refl _ A0
            have h3 := Kept.append hA1kept h2
            simpa using h3
          have hB'kept : Kept v (B0' ++ B1) B := by
            rw [hBdecomp]
            have h2 : Kept (wend v B0) B1 Bpost := hB1kept
            have h3 := Kept.append hkeptB0 h2
            simpa using h3
          refine ⟨A1 ++ A0, B0' ++ B1, j10 - 1, kept_repList_le hXclosed htq, htq,
            kept_append_AB2 hA'kept hB'kept (kept_repList_le hXclosed htq) hAend hXclosed, ?_⟩
          have hB0'len : B0'.length = B0.length - ℓc := by
            rw [hB0'def, List.length_append, List.length_take, List.length_drop, hℓcEq,
              min_eq_left (by omega : ca2 - A0.length <= B0.length)]
            omega
          rw [List.length_append, hA1lenV, List.length_append, hB0'len, hB1lenV]
          have hle2 : (j10 - 1) * n = j10 * n - n := by
            rw [Nat.sub_mul, Nat.one_mul]
          have hmul2 : α * n + (B.length / n) * n = (n - 1) * n := by
            rw [← Nat.add_mul, show α = A.length / n from hαeq, hαβ]
          have hnn1 : n * (n - 1) = (n - 1) * n := Nat.mul_comm _ _
          rw [hle2]
          have hc1 : n <= (n - 1) * n := by
            calc n = 1 * n := (Nat.one_mul n).symm
              _ <= (n - 1) * n := Nat.mul_le_mul_right n (by omega)
          have hJn : n <= j10 * n := by
            calc n = 1 * n := (Nat.one_mul n).symm
              _ <= j10 * n := Nat.mul_le_mul_right n hj101
          have hℓ2 : ℓc <= B0.length := by rw [hℓcEq]; omega
          have hgoal : (α * n - SF) + A0.length + (j10 * n - n) +
              ((B0.length - ℓc) + ((B.length / n) * n - SBp)) = n * (n - 1) := by
            have h := countB hmul2 hSF' hleSF hleSB hlenAB hℓ2 hc1 hJn
            rw [← hnn1] at h
            exact h
          exact hgoal
        · -- Genuine crossing: ca2 < A0.length < cb2.
          have hca_lt : ca2 < A0.length := by omega
          have hcb_gt : A0.length < cb2 := by omega
          have hlenAB : A0.length + B0.length = n := by have h := hA0B0len; rwa [List.length_append] at h
          have hdropA : mid.drop A0.length = B0 := by
            rw [hmiddef, List.drop_append_of_le_length (le_refl _),
              List.drop_eq_nil_iff.mpr (le_refl _), List.nil_append]
          have hmidAv : pos w0 mid A0.length = v := by
            unfold pos
            rw [hmiddef, List.take_append_of_le_length (le_refl _),
              List.take_of_length_le (le_refl _), hw0, ← wend_append, ← hAdecomp]
            exact hAend
          set u := pos w0 mid ca2 with hudef2
          have hu_ne : u ≠ v := by
            rw [hudef2, ← hmidAv]
            exact hseg2.2.2.2 ca2 A0.length (le_refl _) (by omega) (by omega)
          obtain ⟨k, hklt, hkpos⟩ := exists_pos_eq hcard hXlen hXsimple u
          set x1 := X.take k with hx1def
          set x2 := X.drop k with hx2def
          have hX1 : wend v x1 = u := by
            have h1 := pos_gap v X (a := 0) (m := k) (by simp [hXlen]; omega)
            simp only [Nat.zero_add, List.drop_zero] at h1
            have h2 : pos v X 0 = v := by unfold pos; simp [wend]
            rw [h2] at h1
            rw [← hkpos]
            exact h1.symm
          have hX2 : wend u x2 = v := by
            have h1 : X.take k ++ X.drop k = X := List.take_append_drop k X
            have h2 : wend v X = v := hXclosed
            rw [← h1, wend_append, hX1] at h2
            exact h2
          set α0 := mid.take ca2 with hα0def
          set α1 := seg mid ca2 A0.length with hα1def
          set β1 := seg mid A0.length cb2 with hβ1def
          set β2 := mid.drop cb2 with hβ2def
          have hP : wend s (A1 ++ α0) = u := by
            rw [wend_append, hα0def, hudef2]
            have h1 : wend s A1 = w0 := by
              have h2 := hA1kept.1
              rw [h2, hw0]
            rw [h1]
            rfl
          have htakeA0 : mid.take A0.length = A0 := by
            rw [hmiddef, List.take_append_of_le_length (le_refl _),
              List.take_of_length_le (le_refl _)]
          have hAw0 : wend w0 A0 = v := by
            have h := hmidAv
            unfold pos at h
            rw [htakeA0] at h
            exact h
          have hα01 : α0 ++ α1 = A0 := by
            rw [hα0def, hα1def,
              ← take_eq_append_seg (by omega : ca2 <= A0.length)
                (by rw [hmidlen]; omega : A0.length <= mid.length), htakeA0]
          have hβ12 : β1 ++ β2 = B0 := by
            rw [hβ1def, hβ2def, ← hdropA,
              drop_eq_append_seg (by rw [hmidlen]; exact hseg2.2.1)
                (by omega : A0.length <= cb2)]
          have ha : wend u α1 = v := by
            rw [hα1def, hudef2, ← hmidAv]
            exact wend_seg_pos (by omega) (by rw [hmidlen]; omega)
          have hb : wend v β1 = u := by
            rw [hβ1def, ← hmidAv, hudef2]
            exact (wend_seg_pos (by omega)
              (by rw [hmidlen]; exact hseg2.2.1)).trans hseg2.2.2.1.symm
          have hXdecomp : x1 ++ x2 = X := by
            rw [hx1def, hx2def]
            exact List.take_append_drop k X
          have hmkmid : (mkRep SA SB n) w0 mid = α0 ++ β2 := by
            rw [hα0def, hβ2def]
            unfold mkRep
            rw [if_pos hmidlen, ← hca2def, ← hcb2def]
          have hdelSplit : delBlocks (mkRep SA SB n) (wend s pre.flatten) sel =
              delBlocks (mkRep SA SB n) (wend s pre.flatten) selA ++
                (mkRep SA SB n) w0 mid ++ delBlocks (mkRep SA SB n) eh selB := by
            rw [hselDecomp]
            have h1 : selA ++ [mid] ++ selB = (selA ++ [mid]) ++ selB := by
              rw [List.append_assoc]
            rw [h1, delBlocks_append_aux, delBlocks_append_aux, hmidstart, hwendSelA]
            simp [delBlocks]
          have hAFull : Kept s (A1 ++ (A0 ++ B0 ++ Bpost))
              (A ++ repList X q ++ B) := by
            have hQX : Kept v (B0 ++ Bpost) (repList X q ++ (B0 ++ Bpost)) :=
              kept_append_closed_left (wend_repList hXclosed q)
            have hmidB : Kept w0 (A0 ++ B0 ++ Bpost)
                (A0 ++ repList X q ++ B0 ++ Bpost) := by
              have h1 : Kept (wend w0 A0) (B0 ++ Bpost)
                  (repList X q ++ (B0 ++ Bpost)) := by
                rw [hAw0]
                exact hQX
              have h2 := Kept.append (Kept.refl w0 A0) h1
              simpa only [List.append_assoc] using h2
            have hmidB2 : Kept (wend s Apre)
                (A0 ++ B0 ++ Bpost) (A0 ++ repList X q ++ B0 ++ Bpost) := by
              rw [← hw0]
              exact hmidB
            have hAB : Kept s (Apre ++ (A0 ++ B0 ++ Bpost))
                (Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost)) :=
              Kept.append (Kept.refl s Apre) hmidB2
            have hA1mid : Kept s (A1 ++ (A0 ++ B0 ++ Bpost))
                (Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost)) :=
              Kept.trans
                (Kept.append hA1kept
                  (Kept.refl (wend s Apre) (A0 ++ B0 ++ Bpost))) hAB
            have hABdecomp : Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost) =
                A ++ repList X q ++ B := by
              calc Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost) =
                    (Apre ++ A0) ++ ((repList X q ++ B0) ++ Bpost) := by
                    simp only [List.append_assoc]
                _ = A ++ repList X q ++ B := by
                    rw [← hAdecomp]
                    have eB : repList X q ++ B0 ++ Bpost =
                        repList X q ++ (B0 ++ Bpost) := by
                      rw [List.append_assoc]
                    rw [eB, ← hBdecomp, List.append_assoc]
            rw [hABdecomp] at hA1mid
            exact hA1mid
          have hα0lenV : α0.length = ca2 := by
            rw [hα0def, List.length_take, hmidlen]
            exact min_eq_left (by omega)
          have hβ2lenV : β2.length = n - cb2 := by
            rw [hβ2def, List.length_drop, hmidlen]
          have hnn1 : n * (n - 1) = (n - 1) * n := Nat.mul_comm _ _
          have hmul2 : α * n + (B.length / n) * n = (n - 1) * n := by
            rw [← Nat.add_mul, show α = A.length / n from hαeq, hαβ]
          by_cases hj1 : j10 = 1
          · have hpostX : post = FBpost.drop rB := by
              have h1 : post = FBpost.drop rB := by
                rw [hpostdef, hblocksdef]
                have hsplit : FA ++ [mid] ++ FBpost = FA ++ ([mid] ++ FBpost) := by
                  rw [List.append_assoc]
                rw [hsplit]
                have hz : b10 - FA.length = 1 + rB := by
                  have hα : FA.length = α := hαdef.symm
                  rw [hα]
                  omega
                rw [List.drop_append, hz]
                have hmidDrop : ([mid] ++ FBpost).drop (1 + rB) = FBpost.drop rB := by
                  rw [List.drop_append]
                  simp
                rw [hmidDrop]
                have hFAdrop : FA.drop b10 = [] := by
                  rw [List.drop_eq_nil_iff]
                  have hα : FA.length = α := hαdef.symm
                  rw [hα]
                  omega
                rw [hFAdrop]
                simp
              exact h1
            have hKmid : Kept s (A1 ++ α0 ++ β2 ++ B1)
                (Apre ++ mid ++ Bpost) := by
              have hpreEq2 : pre.flatten = (FA.take a10).flatten := by rw [hpreX]
              have h1 : Kept s (A1 ++ α0 ++ β2 ++ B1)
                  (Apre ++ mid ++ Bpost) := by
                have h2 := hKkept2
                rw [hdelSplit, hmkmid, hpostX, hws] at h2
                rw [hpreEq2] at h2
                rw [← List.append_assoc] at h2
                rw [← List.append_assoc] at h2
                rw [← hA1def] at h2
                rw [hB1def]
                simpa only [List.append_assoc] using h2
              exact h1
            refine ⟨A1 ++ α0, β2 ++ B1, 0, kept_repList_le hXclosed (by omega),
              by omega, ?_, ?_⟩
            · have hh : Kept s (A1 ++ α0 ++ β2 ++ B1)
                  (A ++ repList X q ++ B) := by
                have hstep2 : Kept s (Apre ++ mid ++ Bpost)
                    (A ++ repList X q ++ B) := by
                  have hQX : Kept v (B0 ++ Bpost)
                      (repList X q ++ (B0 ++ Bpost)) :=
                    kept_append_closed_left (wend_repList hXclosed q)
                  have h1 : Kept (wend w0 A0) (B0 ++ Bpost)
                      (repList X q ++ (B0 ++ Bpost)) := by
                    rw [hAw0]
                    exact hQX
                  have h2raw := Kept.append (Kept.refl w0 A0) h1
                  have h2 : Kept w0 (A0 ++ B0 ++ Bpost)
                      (A0 ++ repList X q ++ B0 ++ Bpost) := by
                    simpa only [List.append_assoc] using h2raw
                  have h3 : Kept (wend s Apre) (A0 ++ B0 ++ Bpost)
                      (A0 ++ repList X q ++ B0 ++ Bpost) := by
                    rw [← hw0]
                    exact h2
                  have h4raw := Kept.append (Kept.refl s Apre) h3
                  have h4 : Kept s (Apre ++ (A0 ++ B0 ++ Bpost))
                      (Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost)) := by
                    simpa only [List.append_assoc] using h4raw
                  have hde : Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost) =
                      A ++ repList X q ++ B := by
                    calc Apre ++ (A0 ++ repList X q ++ B0 ++ Bpost) =
                          (Apre ++ A0) ++ ((repList X q ++ B0) ++ Bpost) := by
                          simp only [List.append_assoc]
                      _ = A ++ repList X q ++ B := by
                          rw [← hAdecomp]
                          have eB : repList X q ++ B0 ++ Bpost =
                              repList X q ++ (B0 ++ Bpost) := by
                            rw [List.append_assoc]
                          rw [eB, ← hBdecomp, List.append_assoc]
                  rw [hde] at h4
                  have hmidEq : Apre ++ mid ++ Bpost =
                      Apre ++ (A0 ++ B0 ++ Bpost) := by
                    rw [hmiddef, List.append_assoc]
                  rw [hmidEq]
                  exact h4
                exact Kept.trans hKmid hstep2
              simpa using hh
            · have hlenGoal : (A1 ++ α0).length + 0 * n + (β2 ++ B1).length =
                  A1.length + ca2 + ((n - cb2) +
                    ((B.length / n) * n - SBp)) := by
                simp only [List.length_append, hα0lenV, hβ2lenV, hB1lenV, Nat.zero_mul,
                  Nat.add_zero]
              rw [hlenGoal]
              have hKexp : (pre.flatten ++ delBlocks (mkRep SA SB n) (wend s pre.flatten) sel ++ post.flatten).length = A1.length + ca2 + ((n - cb2) + ((B.length / n) * n - SBp)) := by
                rw [hdelSplit, hmkmid, hpostX, hws]
                have hpreEq2 : pre.flatten = (FA.take a10).flatten := by rw [hpreX]
                rw [hpreEq2, ← List.append_assoc, ← List.append_assoc, ← hA1def, ← List.append_assoc]
                simp only [List.length_append, hα0lenV, hβ2lenV]
                have hB1len2 : (delBlocks (mkRep SA SB n) eh selB).length + (FBpost.drop rB).flatten.length = (B.length / n) * n - SBp := by
                  rw [← List.length_append, ← hB1def]
                  exact hB1lenV
                omega
              have hKlenJ : A1.length + ca2 + ((n - cb2) +
                    ((B.length / n) * n - SBp)) = n * n - n * j10 := by
                rw [← hKexp]
                exact hKlen2
              have hjle : n * j10 <= n * n := by
                have hmul : n * j10 <= n * n := Nat.mul_le_mul_left n hj10n
                exact hmul
              have hgoal : A1.length + ca2 + ((n - cb2) +
                    ((B.length / n) * n - SBp)) = n * (n - 1) := by
                have hnn2 : n * (n - 1) = n * n - n := by
                  have hle : n <= n * n := by
                    calc n = 1 * n := (Nat.one_mul n).symm
                      _ <= n * n := Nat.mul_le_mul_right n (by omega)
                  omega
                rw [hnn2]
                rw [hj1] at hKlenJ
                simp only [Nat.mul_one] at hKlenJ
                omega
              simpa using hgoal
          · have hj2 : 2 <= j10 := by omega
            have hj10q : j10 <= q := by
              have h1 : n * 1 <= n * (n - 1) := Nat.mul_le_mul_left n (by omega)
              omega
            have htq : j10 - 2 <= q := by omega
            have hrot0 := kept_rotate_cross (P := A1 ++ α0) (B1 := β2 ++ B1)
              hX1 hX2 hP ha hb (j10 - 2)
            have hXsplit : x1 ++ x2 = X := hXdecomp
            have hjj : j10 - 2 + 2 = j10 := by omega
            rw [hXsplit, hjj] at hrot0
            have hAkept : Kept s (A1 ++ A0) A := by
              rw [hAdecomp]
              have h2 : Kept (wend s Apre) A0 A0 := Kept.refl _ A0
              have h3 := Kept.append hA1kept h2
              simpa using h3
            have hBkept : Kept v (B0 ++ B1) B := by
              rw [hBdecomp]
              have h2 : Kept (wend v B0) B1 Bpost := hB1kept
              have h3 := Kept.append (Kept.refl v B0) h2
              simpa using h3
            have hamb : Kept s ((A1 ++ A0) ++ repList X j10 ++ (B0 ++ B1))
                (A ++ repList X q ++ B) :=
              kept_append_AB2 hAkept hBkept
                (kept_repList_le hXclosed hj10q) hAend hXclosed
            have hrot : Kept s ((A1 ++ α0) ++ x2 ++ repList X (j10 - 2) ++ x1 ++ (β2 ++ B1))
                ((A1 ++ α0) ++ α1 ++ repList X j10 ++ β1 ++ (β2 ++ B1)) := by
              simpa only [List.append_assoc] using hrot0
            have hambId : (A1 ++ α0) ++ α1 ++ repList X j10 ++ β1 ++ (β2 ++ B1) =
                (A1 ++ A0) ++ repList X j10 ++ (B0 ++ B1) := by
              calc (A1 ++ α0) ++ α1 ++ repList X j10 ++ β1 ++ (β2 ++ B1) =
                    (A1 ++ (α0 ++ α1)) ++ repList X j10 ++ ((β1 ++ β2) ++ B1) := by
                    simp only [List.append_assoc]
                _ = (A1 ++ A0) ++ repList X j10 ++ (B0 ++ B1) := by
                    rw [hα01, hβ12, List.append_assoc]
            rw [hambId] at hrot
            have hwalk : Kept s (((A1 ++ α0) ++ x2) ++ repList X (j10 - 2) ++ (x1 ++ (β2 ++ B1)))
                (A ++ repList X q ++ B) := by
              have h := Kept.trans hrot hamb
              simpa only [List.append_assoc] using h
            refine ⟨(A1 ++ α0) ++ x2, x1 ++ (β2 ++ B1), j10 - 2,
              kept_repList_le hXclosed htq, htq, hwalk, ?_⟩
            have hx1len : x1.length = k := by
              rw [hx1def, List.length_take, hXlen]
              exact min_eq_left (by omega)
            have hx2len : x2.length = n - k := by
              rw [hx2def, List.length_drop, hXlen]
            have hmulsub : (j10 - 2) * n = j10 * n - 2 * n := by
              rw [Nat.sub_mul]
            have hgoal : (A1.length + ca2) + (n - k) + (j10 * n - 2 * n) +
                (k + ((n - cb2) + ((B.length / n) * n - SBp))) = n * (n - 1) := by
              have h2n : 2 * n <= j10 * n := by
                exact Nat.mul_le_mul_right n hj2
              have h := countC hmul2 hSF' hleSF hleSB hℓcEq
                (by omega : ca2 <= cb2) hseg2.2.1 (by omega : k <= n) h2n
              rw [← hnn1] at h
              have hcb2le : cb2 <= n := hseg2.2.1
              have hklen : k <= n := by omega
              have hSFle : SF + ℓc + SBp = j10 * n := hSF'
              have hmove : (j10 * n - 2 * n) + (k + ((n - cb2) +
                    ((B.length / n) * n - SBp))) =
                  (j10 * n - 2 * n) + k + (n - cb2) + ((B.length / n) * n - SBp) := by
                omega
              have hgoal2 : (α * n - SF) + ca2 + (n - k) + (j10 * n - 2 * n) +
                  k + (n - cb2) + ((B.length / n) * n - SBp) = n * (n - 1) := h
              rw [hA1lenV]
              omega
            simp only [List.length_append, hα0lenV, hβ2lenV, hx1len, hx2len]
            rw [hmulsub]
            have hgoal2 : A1.length + ca2 + (n - k) + (j10 * n - 2 * n) +
                (k + ((n - cb2) + ((B.length / n) * n - SBp))) = n * (n - 1) := hgoal
            rw [hA1lenV] at hgoal2
            omega

    · push_neg at hcrossPos
      have hsplit2 : b10 <= α ∨ α < a10 := by omega
      rcases hsplit2 with hFAseg | hFBseg
      · -- Segment inside FA: apply kept_replace_explicit restricted to FA.
        have h1 : a10 <= FA.length := by omega
        have hpreFA : pre = FA.take a10 := by
          rw [hpredef, hblocksdef, List.append_assoc, List.take_append_of_le_length (by omega : a10 <= FA.length)]
        have hselFA : sel = (FA.drop a10).take (b10 - a10) := by
          rw [hseldef, hblocksdef, List.append_assoc, List.drop_append_of_le_length (by omega : a10 <= FA.length)]
          have hdlen : (FA.drop a10).length = FA.length - a10 := by rw [List.length_drop]
          rw [List.take_append_of_le_length (by omega : b10 - a10 <= (FA.drop a10).length)]
        have hpostFA : post = FA.drop b10 ++ [mid] ++ FBpost := by
          rw [hpostdef, hblocksdef, List.append_assoc, List.drop_append_of_le_length (by omega : b10 <= FA.length), List.append_assoc]
        have hdecompFA : FA = pre ++ sel ++ FA.drop b10 := by
          rw [hpreFA, hselFA]
          have e1 : FA.take a10 ++ FA.drop a10 = FA := List.take_append_drop a10 FA
          have e2 : (FA.drop a10).take (b10 - a10) ++ (FA.drop a10).drop (b10 - a10) = FA.drop a10 :=
            List.take_append_drop (b10 - a10) (FA.drop a10)
          have e3 : (FA.drop a10).drop (b10 - a10) = FA.drop b10 := by
            rw [List.drop_drop]; congr 1; omega
          rw [e3] at e2
          calc FA = FA.take a10 ++ FA.drop a10 := e1.symm
            _ = FA.take a10 ++ ((FA.drop a10).take (b10 - a10) ++ FA.drop b10) := by rw [e2]
            _ = FA.take a10 ++ (FA.drop a10).take (b10 - a10) ++ FA.drop b10 := by rw [List.append_assoc]
        have hmemFA : ∀ b ∈ sel, b.length = n := by
          intro b hb; rw [hselFA] at hb
          exact hFAlen b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
        have hrepFA : ∀ t b, b ∈ sel → Kept t ((mkRep SA SB n) t b) b :=
          fun t b hb => (mkRep_spec (s := t) (b := b) hseg (hmemFA b hb)).1
        have hrepLenFA : ∀ t b, b ∈ sel → mkLen SA SB n t b <= b.length ∧
            ((mkRep SA SB n) t b).length = b.length - mkLen SA SB n t b :=
          fun t b hb => ⟨by
            have h1 := (mkRep_spec (s := t) (b := b) hseg (hmemFA b hb)).2.2.2.1
            rw [hmemFA b hb]; exact h1, (mkRep_spec (s := t) (b := b) hseg (hmemFA b hb)).2.1⟩
        obtain ⟨hA1kept, hA1len, hA1lens⟩ := kept_replace_explicit (s := s) (blocks := FA) hdecompFA hrepFA hrepLenFA
        -- Flatten length of FA is α*n; A1 length = α*n − S10 since lens sum over sel = S10.
        have hFAlenTot : FA.flatten.length = α * n := by
          rw [hApreFA] at hAprelen
          rw [hAprelen, hαeq]
        have hselSumFA : (blockLens (mkLen SA SB n) (wend s pre.flatten) sel).sum = S10 := hselSum
        have hA1lenVal : (pre.flatten ++ delBlocks (mkRep SA SB n) (wend s pre.flatten) sel ++ (FA.drop b10).flatten).length = α * n - n * j10 := by
          rw [hA1len, hFAlenTot, hselSumFA, hj10S]
        set A1 := pre.flatten ++ delBlocks (mkRep SA SB n) (wend s pre.flatten) sel ++ (FA.drop b10).flatten with hA1def
        have hA1kept' : Kept s A1 Apre := by
          rw [hA1def]
          have h1 : FA.flatten = Apre := hApreFA.symm
          rw [← h1]
          exact hA1kept
        have hA1lenV : A1.length = α * n - n * j10 := hA1lenVal
        -- Final: A' := A1 ++ A0, B' := B, t := j10 - 1.
        have htq : j10 - 1 <= q := by
          have h1 : n * 1 <= n * (n - 1) := Nat.mul_le_mul_left n (by omega)
          omega
        refine ⟨A1 ++ A0, B, j10 - 1, kept_repList_le hXclosed htq, htq, ?_, ?_⟩
        · have hAX : Kept s (A1 ++ A0) A := by
            rw [hAdecomp]
            have h2 : Kept (wend s Apre) A0 A0 := Kept.refl _ A0
            have h3 := Kept.append hA1kept' h2
            simpa using h3
          exact kept_append_AB2 hAX (Kept.refl v B) (kept_repList_le hXclosed (by omega)) hAend hXclosed
        · rw [List.length_append, hA1lenV, hA0len']
          have hbounds : ∀ x ∈ blockLens (mkLen SA SB n) (wend s pre.flatten) sel, x <= n := by
            intro x hx
            rw [hselLens] at hx
            exact (hℓb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))).2
          have hsellen : sel.length = b10 - a10 := by
            rw [hselFA, List.length_take, List.length_drop]
            apply min_eq_left
            omega
          have hle1 : n * j10 <= α * n := by
            have hsum := sum_le_length_mul (blockLens (mkLen SA SB n) (wend s pre.flatten) sel) n hbounds
            rw [blockLens_length, hsellen, hselSumFA, hj10S] at hsum
            calc n * j10 <= (b10 - a10) * n := hsum
              _ <= α * n := Nat.mul_le_mul_right n (by omega)
          have hle2 : (j10 - 1) * n = n * j10 - n := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm j10 n]
          have hmul2 : α * n + (B.length / n) * n = (n - 1) * n := by
            rw [← Nat.add_mul, show α = A.length / n from hαeq, hαβ]
          have hnn1 : n * (n - 1) = (n - 1) * n := Nat.mul_comm _ _
          rw [hle2, hBeq]
          have e1 : α * n - n * j10 + A.length % n + (n * j10 - n) +
              ((B.length / n) * n + B.length % n) =
              (α * n - n * j10 + (n * j10 - n)) + (A.length % n + B.length % n) + (B.length / n) * n := by
            ac_rfl
          rw [e1, hab]
          have h5 : α * n - n * j10 + (n * j10 - n) = α * n - n := by
            have ha : n <= n * j10 := by
              calc n = n * 1 := (Nat.mul_one n).symm
                _ <= n * j10 := Nat.mul_le_mul_left n hj101
            rw [← Nat.add_sub_assoc ha, Nat.sub_add_cancel hle1]
          rw [h5]
          have hα1 : 1 <= α := by omega
          have hnα : n <= α * n := by
            calc n = 1 * n := (Nat.one_mul n).symm
              _ <= α * n := Nat.mul_le_mul_right n hα1
          rw [Nat.sub_add_cancel hnα, hmul2, ← hnn1]
      · -- Segment inside FBpost: symmetric, replace inside FBpost from eh := wend v B0.
        set r := a10 - α - 1 with hrdef
        set eh := wend v B0 with hehdef
        have hpreB : pre = FA ++ [mid] ++ FBpost.take r := by
          rw [hpredef, hblocksdef]
          have h1 : (FA ++ [mid] ++ FBpost).take a10 =
              (FA ++ [mid]).take a10 ++ FBpost.take (a10 - (FA ++ [mid]).length) := by
            rw [show FA ++ [mid] ++ FBpost = (FA ++ [mid]) ++ FBpost from by rw [List.append_assoc],
              List.take_append]
          rw [h1]
          have h2 : (FA ++ [mid]).length = α + 1 := by
            rw [List.length_append, hαdef]; simp
          rw [List.take_of_length_le (by rw [h2]; omega : (FA ++ [mid]).length <= a10), h2,
            show a10 - (α + 1) = r from by omega]
        have hselB : sel = (FBpost.drop r).take (b10 - a10) := by
          rw [hseldef, hblocksdef]
          have h1 : (FA ++ [mid] ++ FBpost).drop a10 =
              (FA ++ [mid]).drop a10 ++ FBpost.drop (a10 - (FA ++ [mid]).length) := by
            rw [show FA ++ [mid] ++ FBpost = (FA ++ [mid]) ++ FBpost from by rw [List.append_assoc],
              List.drop_append]
          rw [h1, List.drop_eq_nil_iff.mpr (by
            simp only [List.length_append, List.length_singleton, ← hαdef]; omega : a10 >= (FA ++ [mid]).length)]
          simp only [List.nil_append]
          rw [show (FA ++ [mid]).length = α + 1 from by simp [List.length_append, ← hαdef],
            show a10 - (α + 1) = r from by omega]
        have hpostB : post = FBpost.drop (b10 - α - 1) := by
          rw [hpostdef, hblocksdef]
          have h1 : (FA ++ [mid] ++ FBpost).drop b10 =
              (FA ++ [mid]).drop b10 ++ FBpost.drop (b10 - (FA ++ [mid]).length) := by
            rw [show FA ++ [mid] ++ FBpost = (FA ++ [mid]) ++ FBpost from by rw [List.append_assoc],
              List.drop_append]
          rw [h1, List.drop_eq_nil_iff.mpr (by
            simp only [List.length_append, List.length_singleton, ← hαdef]; omega : b10 >= (FA ++ [mid]).length)]
          simp only [List.nil_append]
          rw [show (FA ++ [mid]).length = α + 1 from by simp [List.length_append, ← hαdef],
            show b10 - (α + 1) = b10 - α - 1 from by omega]
        set preB := FBpost.take r with hpreBdef
        set postB := FBpost.drop (b10 - α - 1) with hpostBdef
        have hpreBlen : preB.length = r := by
          rw [hpreBdef, List.length_take]
          apply min_eq_left
          rw [hBackLen]
          omega
        have hdecompFB : FBpost = preB ++ sel ++ postB := by
          rw [hpreBdef, hselB, hpostBdef]
          have e1 : FBpost.take r ++ FBpost.drop r = FBpost := List.take_append_drop r FBpost
          have e2 : (FBpost.drop r).take (b10 - a10) ++ (FBpost.drop r).drop (b10 - a10) =
              FBpost.drop r := List.take_append_drop (b10 - a10) (FBpost.drop r)
          have e3 : (FBpost.drop r).drop (b10 - a10) = FBpost.drop (b10 - α - 1) := by
            rw [List.drop_drop]; congr 1; omega
          rw [e3] at e2
          calc FBpost = FBpost.take r ++ FBpost.drop r := e1.symm
            _ = FBpost.take r ++ ((FBpost.drop r).take (b10 - a10) ++ FBpost.drop (b10 - α - 1)) := by rw [e2]
            _ = FBpost.take r ++ (FBpost.drop r).take (b10 - a10) ++ FBpost.drop (b10 - α - 1) := by
                rw [List.append_assoc]
        have hmemFB : ∀ b ∈ sel, b.length = n := by
          intro b hb; rw [hselB] at hb
          exact hFBackMem b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
        have hrepFB : ∀ t b, b ∈ sel → Kept t ((mkRep SA SB n) t b) b :=
          fun t b hb => (mkRep_spec (s := t) (b := b) hseg (hmemFB b hb)).1
        have hrepLenFB : ∀ t b, b ∈ sel → mkLen SA SB n t b <= b.length ∧
            ((mkRep SA SB n) t b).length = b.length - mkLen SA SB n t b :=
          fun t b hb => ⟨by
            have h1 := (mkRep_spec (s := t) (b := b) hseg (hmemFB b hb)).2.2.2.1
            rw [hmemFB b hb]; exact h1, (mkRep_spec (s := t) (b := b) hseg (hmemFB b hb)).2.1⟩
        obtain ⟨hB1kept, hB1len, hB1lens⟩ :=
          kept_replace_explicit (s := eh) (blocks := FBpost) hdecompFB hrepFB hrepLenFB
        have hFBlenTot : FBpost.flatten.length = (B.length / n) * n := by
          rw [hBackFlat, hBpostlen]
        have hselSumFB : (blockLens (mkLen SA SB n) (wend eh preB.flatten) sel).sum = S10 := by
          rw [hB1lens]
          have e1 : ((blockLens (mkLen SA SB n) s blocks).drop pre.length).take sel.length =
              ((blockLens (mkLen SA SB n) eh FBpost).drop preB.length).take sel.length := by
            rw [hblocksdef, blockLens_append, blockLens_append]
            have hd1 : (blockLens (mkLen SA SB n) s FA).length = α := by
              rw [blockLens_length, hαdef]
            have hd2 : blockLens (mkLen SA SB n) (wend s FA.flatten) [mid] =
                [mkLen SA SB n w0 mid] := by
              rw [hw0eq]
              rfl
            have hpreLen2 : pre.length = α + 1 + r := by
              rw [hpreB]
              simp [List.length_append, hαdef, hpreBlen]
              omega
            rw [hpreLen2]
            have hmidstart : wend s (FA ++ [mid]).flatten = eh := by
              have h1 : wend w0 mid = eh := by
                rw [hmiddef, hehdef, wend_append]
                have h2 : wend w0 A0 = v := by
                  rw [hw0, ← wend_append, ← hAdecomp]
                  exact hAend
                rw [h2]
              simp only [List.flatten_append, wend_append, List.flatten_singleton]
              rw [hw0eq]
              exact h1
            rw [hd2, hmidstart]
            simp only [List.append_assoc]
            rw [List.drop_append]
            rw [List.drop_eq_nil_iff.mpr (by rw [hd1]; omega : α + 1 + r >= (blockLens (mkLen SA SB n) s FA).length)]
            simp only [List.nil_append]
            have hz1 : α + 1 + r - (blockLens (mkLen SA SB n) s FA).length = 1 + r := by rw [hd1]; omega
            rw [hz1, List.drop_append]
            rw [List.drop_eq_nil_iff.mpr (by simp : 1 + r >= [mkLen SA SB n w0 mid].length)]
            simp only [List.nil_append, List.length_singleton]
            rw [show 1 + r - 1 = r from by omega, ← hpreBlen]
          rw [← e1, ← hselLens]
          exact hselSum
        have hB1lenVal : (preB.flatten ++ delBlocks (mkRep SA SB n) (wend eh preB.flatten) sel ++ postB.flatten).length =
            (B.length / n) * n - n * j10 := by
          rw [hB1len, hFBlenTot, hselSumFB, hj10S]
        set B1 := preB.flatten ++ delBlocks (mkRep SA SB n) (wend eh preB.flatten) sel ++ postB.flatten with hB1def
        have hB1kept' : Kept eh B1 Bpost := by
          rw [hB1def]
          rw [← hBackFlat]
          exact hB1kept
        have hB1lenV : B1.length = (B.length / n) * n - n * j10 := hB1lenVal
        have htq : j10 - 1 <= q := by
          have h1 : n * 1 <= n * (n - 1) := Nat.mul_le_mul_left n (by omega)
          omega
        refine ⟨A, B0 ++ B1, j10 - 1, kept_repList_le hXclosed htq, htq, ?_, ?_⟩
        · have hBX : Kept v (B0 ++ B1) B := by
            rw [hBdecomp]
            have h2 : Kept (wend v B0) B1 Bpost := hB1kept'
            have h3 := Kept.append (Kept.refl v B0) h2
            simpa using h3
          exact kept_append_AB2 (Kept.refl s A) hBX (kept_repList_le hXclosed htq) hAend hXclosed
        · rw [List.length_append, hB1lenV, hB0len', hAeq]
          have hbounds : ∀ x ∈ blockLens (mkLen SA SB n) (wend eh preB.flatten) sel, x <= n := by
            intro x hx
            rw [hB1lens] at hx
            have hx2 : x ∈ blockLens (mkLen SA SB n) eh FBpost :=
              List.mem_of_mem_drop (List.mem_of_mem_take hx)
            obtain ⟨b, hb, tt, rfl⟩ := exists_of_mem_blockLens hx2
            have hb2 : b.length = n := hFBackMem b hb
            exact (mkRep_spec (s := tt) (b := b) hseg hb2).2.2.2.1
          have hle1 : n * j10 <= (B.length / n) * n := by
            have hsum := sum_le_length_mul (blockLens (mkLen SA SB n) (wend eh preB.flatten) sel) n hbounds
            rw [blockLens_length, hselSumFB, hj10S] at hsum
            have hsellen2 : sel.length = b10 - a10 := by
              rw [hselB, List.length_take, List.length_drop, hBackLen]
              apply min_eq_left
              omega
            rw [hsellen2] at hsum
            calc n * j10 <= (b10 - a10) * n := hsum
              _ <= (B.length / n) * n := Nat.mul_le_mul_right n (by omega)
          have hle2 : (j10 - 1) * n = n * j10 - n := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm j10 n]
          have hmul2 : α * n + (B.length / n) * n = (n - 1) * n := by
            rw [← Nat.add_mul, show α = A.length / n from hαeq, hαβ]
          have hnn1 : n * (n - 1) = (n - 1) * n := Nat.mul_comm _ _
          rw [hle2]
          have e1 : (A.length / n) * n + A.length % n + (n * j10 - n) +
              (B.length % n + ((B.length / n) * n - n * j10)) =
              (A.length / n) * n + ((B.length / n) * n - n * j10 + (n * j10 - n)) +
                (A.length % n + B.length % n) := by
            ac_rfl
          rw [e1, hab]
          have h5 : (B.length / n) * n - n * j10 + (n * j10 - n) = (B.length / n) * n - n := by
            have ha : n <= n * j10 := by
              calc n = n * 1 := (Nat.mul_one n).symm
                _ <= n * j10 := Nat.mul_le_mul_left n hj101
            rw [← Nat.add_sub_assoc ha, Nat.sub_add_cancel hle1]
          rw [h5, show (A.length / n) * n + ((B.length / n) * n - n) + n =
              (A.length / n) * n + (((B.length / n) * n - n) + n) from by ac_rfl]
          have hβ1 : 1 <= B.length / n := by clear * - hαβ hFBseg hb10le hαeq hαdef ha10b; omega
          have hnβ : n <= (B.length / n) * n := by
            calc n = 1 * n := (Nat.one_mul n).symm
              _ <= (B.length / n) * n := Nat.mul_le_mul_right n hβ1
          rw [Nat.sub_add_cancel hnβ]
          have hmul2' : (A.length / n) * n + (B.length / n) * n = (n - 1) * n := by
            rw [← Nat.add_mul, hαβ]
          rw [hmul2', ← hnn1]
theorem exists_step2_aux {n d q : Nat} (hn : 2 <= n) (hd : 1 <= d) (hdn : d <= n)
    (hcard : Fintype.card V = n) (hq : n * (n - 1) + 2 <= q)
    (SA SB : V → List V → Nat)
    (hseg : ∀ t b, b.length = n → SA t b < SB t b ∧ SB t b <= n ∧
      pos t b (SA t b) = pos t b (SB t b) ∧
      (∀ x y : Nat, SA t b <= x → x < y → y < SB t b → pos t b x ≠ pos t b y))
    {s v e : V} {X : List V} (hXclosed : wend v X = v) (hXlen : X.length = d)
    (hXsimple : ∀ x y : Nat, x < y → y < X.length → pos v X x ≠ pos v X y)
    (m : Nat) (A B : List V) (hAend : wend s A = v) (hBend : wend v B = e)
    (hm : A.length + B.length = m)
    (hcong : (∃ t : Nat, A.length + B.length + t * d = n * (n - 1)) ∨
      (∃ h : Nat, A.length + B.length = n * (n - 1) + h * d ∧ 1 <= h)) :
    ∃ A' B' : List V, ∃ t : Nat,
      Kept v (repList X t) (repList X q) ∧ t <= q ∧
      Kept s (A' ++ repList X t ++ B') (A ++ repList X q ++ B) ∧
      A'.length + t * d + B'.length = n * (n - 1) := by
  revert A B hAend hBend hm hcong
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A B hAend hBend hm hcong
    rcases hcong with ⟨t0, ht0⟩ | ⟨h, hh, hh1⟩
    · -- h ≤ 0: done with t = t0 (t0*d ≤ n(n-1) ≤ q*d, so t0 ≤ q).
      have htq : t0 <= q := by
        have h1 : t0 * d <= q * d := by
          have h2 : t0 * d <= n * (n - 1) := by omega
          have h3 : n * (n - 1) <= q * d := by
            have h4 := Nat.mul_le_mul_right d hq
            have h5 : q * 1 <= q * d := Nat.mul_le_mul_left q hd
            omega
          exact h2.trans h3
        exact Nat.le_of_mul_le_mul_right h1 hd
      refine ⟨A, B, t0, kept_repList_le hXclosed htq, htq, ?_, ?_⟩
      · have hAend' : wend s A = v := hAend
        have hstep : Kept s A (A) := Kept.refl s A
        have hmid : Kept (wend s A) (repList X t0) (repList X q) := by
          rw [hAend']
          exact kept_repList_le hXclosed htq
        have hAX : Kept s (A ++ repList X t0) (A ++ repList X q) :=
          Kept.append hstep hmid
        have hB' : Kept (wend s (A ++ repList X q)) B B := Kept.refl _ B
        exact Kept.append hAX hB'
      · omega
    · -- h ≥ 1 branch.  Work with K = A1' ++ X^t ++ B1' kept in A ++ X^t ++ B
      -- for the FIRST disjunct; for the SECOND disjunct the walk is
      -- A1 ++ X^t ++ B1 kept in A ++ X^t ++ B (X^t kept in X^q implies
      -- the append is kept in A ++ X^q ++ B by kept_append_closed helpers).
      by_cases hcross : d = n ∧ A.length + B.length = n * n
      · obtain ⟨hdEq, htotEq⟩ := hcross
        obtain ⟨A', B', t, hXk, htq, hKab, hlenEq⟩ :=
          exists_crossing hn hcard hq SA SB hseg hXclosed (by omega) hXsimple hAend hBend htotEq
        refine ⟨A', B', t, hXk, htq, hKab, ?_⟩
        rw [hdEq]
        exact hlenEq
      · have hcount : d <= A.length / n + B.length / n := by
          by_contra hc
          push_neg at hc
          have ha : A.length % n < n := Nat.mod_lt _ (by omega)
          have hb : B.length % n < n := Nat.mod_lt _ (by omega)
          have hAeq : A.length = (A.length / n) * n + A.length % n := by
            have h1 := Nat.div_add_mod A.length n
            rw [Nat.mul_comm] at h1
            exact h1.symm
          have hBeq : B.length = (B.length / n) * n + B.length % n := by
            have h1 := Nat.div_add_mod B.length n
            rw [Nat.mul_comm] at h1
            exact h1.symm
          have hsum : A.length + B.length =
              (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by
            have h1 : A.length + B.length = ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) := by
              conv_lhs => rw [hAeq, hBeq]
            have h2 : ((A.length / n) * n + A.length % n) + ((B.length / n) * n + B.length % n) = (A.length / n + B.length / n) * n + (A.length % n + B.length % n) := by ring
            omega
          have hup0 : A.length + B.length <= (A.length / n + B.length / n) * n + (2 * n - 2) := by omega
          have hαβle : A.length / n + B.length / n <= d - 1 := by omega
          have hup : A.length + B.length <= (d - 1) * n + (2 * n - 2) := by
            have h1 : (A.length / n + B.length / n) * n <= (d - 1) * n := Nat.mul_le_mul_right n hαβle
            omega
          have eq5 : (d - 1) * n + (2 * n - 2) = (d + 1) * n - 2 := by
            have e1 : (d - 1) * n = d * n - n := by
              rw [Nat.sub_mul, Nat.one_mul]
            have e2 : (d + 1) * n = d * n + n := by ring
            have e3 : n <= d * n := by
              have h1 := Nat.mul_le_mul_right n hd
              simpa using h1
            omega
          have hlow : n * (n - 1) + d <= A.length + B.length := by
            have h1 : 1 * d <= h * d := Nat.mul_le_mul_right d hh1
            omega
          have enn : n * (n - 1) = n * n - n := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            show (m + 2) * (m + 1) = (m + 2) * (m + 2) - (m + 2)
            have h1 : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by ring
            omega
          have hdge : n - 1 <= d := by
            by_contra hcc
            push_neg at hcc
            have h1 : (d + 1) * n <= (n - 1) * n := Nat.mul_le_mul_right n (by omega)
            have e2 : (n - 1) * n = n * n - n := by
              rw [Nat.sub_mul, Nat.one_mul]
            omega
          rcases (by omega : d = n ∨ d = n - 1) with hdEqn | hdEqn1
          · have hαβ2 : A.length / n + B.length / n < n := by omega
            have htot : A.length + B.length = n * (n - 1) + h * n := by
              rw [hdEqn] at hh
              exact hh
            have hmod : (A.length % n + B.length % n) % n = 0 := by
              have h1 : (A.length + B.length) % n = 0 := by
                rw [htot]
                have h2 : n * (n - 1) = (n - 1) * n := by ring
                rw [h2]
                have h7 : (n - 1) * n % n = 0 := by rw [Nat.mul_comm (n - 1) n]; exact Nat.mul_mod_right n (n - 1)
                have h5 : h * n % n = 0 := by rw [Nat.mul_comm h n]; exact Nat.mul_mod_right n h
                have hmodAdd : ((n - 1) * n + h * n) % n = (((n - 1) * n) % n + (h * n) % n) % n := Nat.add_mod _ _ _
                rw [hmodAdd, h7, h5, Nat.zero_add, Nat.zero_mod]
              have h3 : ((A.length / n + B.length / n) * n + (A.length % n + B.length % n)) % n =
                  (A.length % n + B.length % n) % n := by
                have hmul : (A.length / n + B.length / n) * n = n * (A.length / n + B.length / n) := by ring
                rw [hmul, Nat.add_comm]
                exact Nat.add_mul_mod_self_left (A.length % n + B.length % n) n (A.length / n + B.length / n)
              rw [hsum] at h1
              rw [h3] at h1
              exact h1
            have hab : A.length % n + B.length % n = n ∨ A.length % n + B.length % n = 0 := by
              have hlt : A.length % n + B.length % n < 2 * n := by omega
              rcases (by omega : A.length % n + B.length % n < n ∨ A.length % n + B.length % n = n ∨
                n < A.length % n + B.length % n) with h1 | h1 | h1
              · have h2 : (A.length % n + B.length % n) % n = A.length % n + B.length % n := Nat.mod_eq_of_lt h1
                omega
              · exact Or.inl h1
              · have h2 : (A.length % n + B.length % n) % n = A.length % n + B.length % n - n := by
                  rw [Nat.mod_eq_sub_mod h1.le, Nat.mod_eq_of_lt (by omega)]
                omega
            have eq1 : n * (n - 1) + n = n * n := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
              show (m + 2) * (m + 1) + (m + 2) = (m + 2) * (m + 2)
              ring
            have hge : n * n <= A.length + B.length := by
              have h4 : n <= h * n := by
                have h5 := Nat.mul_le_mul_right n hh1
                simpa using h5
              omega
            have h12 : A.length + B.length = n * n := by
              rcases hab with h | h
              · have hprod : (A.length / n + B.length / n + 1) * n = n * n := by
                  have e1 : (A.length / n + B.length / n + 1) * n = (A.length / n + B.length / n) * n + n := by ring
                  have hle1 : (A.length / n + B.length / n + 1) * n <= n * n := Nat.mul_le_mul_right n (by omega)
                  omega
                have hαβeq : A.length / n + B.length / n + 1 = n := Nat.eq_of_mul_eq_mul_right (by omega) hprod
                have e2 : (A.length / n + B.length / n) * n = (n - 1) * n := by
                  have h9 : A.length / n + B.length / n = n - 1 := by omega
                  rw [h9]
                have e3 : (n - 1) * n + n = n * n := by
                  have h9 : (n - 1) * n = n * (n - 1) := by ring
                  omega
                omega
              · have hlt : A.length + B.length < n * n := by
                  have hle1 : (A.length / n + B.length / n) * n <= (n - 1) * n := Nat.mul_le_mul_right n (by omega)
                  have e3 : (n - 1) * n + n = n * n := by
                    have h9 : (n - 1) * n = n * (n - 1) := by ring
                    omega
                  omega
                omega
            exact hcross ⟨hdEqn, h12⟩
          · have hαβ2 : A.length / n + B.length / n <= n - 2 := by omega
            have htot : A.length + B.length = n * (n - 1) + h * (n - 1) := by
              rw [hdEqn1] at hh
              exact hh
            have hup2 : A.length + B.length <= (n - 2) * n + (2 * n - 2) := by
              have h1 : (A.length / n + B.length / n) * n <= (n - 2) * n := Nat.mul_le_mul_right n hαβ2
              omega
            have hlow2 : n * (n - 1) + (n - 1) <= A.length + B.length := by
              have h1 : (n - 1) * 1 <= h * (n - 1) := by
                rw [Nat.mul_comm h (n - 1)]
                exact Nat.mul_le_mul_left (n - 1) hh1
              omega
            have eq3 : (n - 2) * n + (2 * n - 2) = n * n - 2 := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
              have e1 : (m + 2) - 2 = m := by omega
              have e2 : 2 * (m + 2) - 2 = m + 2 + m := by
                have h8 : 2 * (m + 2) = (m + 2) + (m + 2) := by ring
                omega
              have e4 : (m + 2) * (m + 2) = m * (m + 2) + (m + 2) + (m + 2) := by ring
              rw [e1, e2]
              omega
            have eq4 : n * (n - 1) + (n - 1) = n * n - 1 := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
              show (m + 2) * (m + 1) + (m + 1) = (m + 2) * (m + 2) - 1
              have h1 : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by ring
              omega
            omega
        obtain ⟨A1, B1, j, hA1kept, hB1kept, hlen1, hj1, hjn⟩ :=
          exists_shorten_AB hn hd hdn hcard hAend hcount SA SB hseg
        have hA1end : wend s A1 = v := hA1kept.1.trans hAend
        have hB1end : wend v B1 = e := hB1kept.1.trans hBend
        have hle_total : j * d <= A.length + B.length := by
          have step1 : j * d <= n * d := Nat.mul_le_mul_right d hjn
          have hend : n * d = d + (n - 1) * d := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            show (m + 2) * d = d + (m + 1) * d
            ring
          have step2 : (n - 1) * d <= n * (n - 1) := by
            have h1 : (n - 1) * d <= (n - 1) * n := Nat.mul_le_mul_left (n - 1) hdn
            have h2 : (n - 1) * n = n * (n - 1) := by ring
            omega
          have step3 : d <= h * d := by
            have h1 := Nat.mul_le_mul_right d hh1
            simpa using h1
          omega
        have hmlt : A1.length + B1.length < m := by
          have hpos : 0 < j * d := Nat.mul_pos hj1 hd
          have h1 : A1.length + B1.length + j * d = A.length + B.length := by
            have h2 := Nat.sub_add_cancel hle_total
            omega
          omega
        have hcong1 : (∃ t : Nat, A1.length + B1.length + t * d = n * (n - 1)) ∨
            (∃ h' : Nat, A1.length + B1.length = n * (n - 1) + h' * d ∧ 1 <= h') := by
          rcases (by omega : j <= h ∨ h < j) with hjh | hjh
          · have hEq : A1.length + B1.length = n * (n - 1) + (h - j) * d := by
              have e1 : (h - j) * d = h * d - j * d := Nat.sub_mul h j d
              have hjd : j * d <= h * d := Nat.mul_le_mul_right d hjh
              omega
            by_cases hj0 : h - j = 0
            · refine Or.inl ⟨0, ?_⟩
              have hmul0 : (0 : Nat) * d = 0 := Nat.zero_mul d
              rw [hj0] at hEq
              simp only [Nat.zero_mul, Nat.add_zero] at hEq
              omega
            · exact Or.inr ⟨h - j, hEq, by omega⟩
          · have hEq : A1.length + B1.length + (j - h) * d = n * (n - 1) := by
              have e1 : (j - h) * d = j * d - h * d := Nat.sub_mul j h d
              have hjd : h * d <= j * d := Nat.mul_le_mul_right d (by omega)
              omega
            exact Or.inl ⟨j - h, hEq⟩
        by_cases hcross1 : d = n ∧ A1.length + B1.length = n * n
        · obtain ⟨hdEq, h1Eq⟩ := hcross1
          obtain ⟨A', B', t, hXk, htq, hKab, hlenEq⟩ :=
            exists_crossing hn hcard hq SA SB hseg hXclosed (by omega) hXsimple hA1end hB1end h1Eq
          refine ⟨A', B', t, hXk, htq, ?_, ?_⟩
          · have hAB : Kept s (A1 ++ repList X q ++ B1) (A ++ repList X q ++ B) :=
              kept_append_AB (e := e) hA1kept hB1kept (kept_repList_le hXclosed (le_refl q)) hAend hXclosed
            exact Kept.trans hKab hAB
          · rw [hdEq]; exact hlenEq
        · obtain ⟨A', B', t, hXk, htq, hKab, htot⟩ := ih (A1.length + B1.length) hmlt A1 B1 hA1end hB1end rfl hcong1
          refine ⟨A', B', t, hXk, htq, ?_, htot⟩
          have hAB : Kept s (A1 ++ repList X q ++ B1) (A ++ repList X q ++ B) :=
            kept_append_AB (e := e) hA1kept hB1kept (kept_repList_le hXclosed (le_refl q)) hAend hXclosed
          exact Kept.trans hKab hAB
end InclUpper
