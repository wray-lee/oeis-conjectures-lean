import Proofs.TandemLocal
import Proofs.ThreeRowMain
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.Abel

/-!
# Double-tandem walks: the symmetries

This proves the conjecture of M. Bousquet-Mélou, É. Fusy and K. Raschel (*Plane bipolar
orientations and quadrant walks*, arXiv:1905.04256, Section 7.2, equation (54)): there is a
length-preserving involution on double-tandem walks which exchanges `xstart - xmin` and
`yend - ymin` and preserves `ystart - ymin`, `xend - xmin` and the number of steps in `{N, W, SE}`.
-/

namespace Tandem

open Finset

instance : Fintype Step := ⟨{.N, .W, .SE, .E, .S, .NW}, fun x => by cases x <;> decide⟩

/-- A double-tandem walk, given by its list of steps; it starts at the origin. -/
abbrev Walk := List Step

/-! ### The four statistics -/

/-- The smallest partial sum of a list of increments (the empty sum included). -/
def low (l : List ℤ) : ℤ := (range (l.length + 1)).inf' nonempty_range_add_one fun i => (l.take i).sum

theorem low_nil : low [] = 0 := by simp [low]

theorem low_cons (z : ℤ) (l : List ℤ) : low (z :: l) = min 0 (z + low l) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (inf'_le _ (mem_range.2 (Nat.succ_pos _))).trans (by simp)
  · obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := l.length))
      fun i => (l.take i).sum
    rw [low, low, h]
    refine (inf'_le _ (b := i + 1) (mem_range.2 ?_)).trans (by simp)
    simpa using hi
  · refine le_inf' _ _ fun i hi => ?_
    rcases i with _ | i
    · simp
    · refine (min_le_right _ _).trans ?_
      rw [List.take_succ_cons, List.sum_cons]
      refine Int.add_le_add_left (inf'_le _ (mem_range.2 ?_)) z
      simpa using hi

/-- `xmin`, the starting point being the origin. -/
def xmin (w : Walk) : ℤ := low (w.map Step.dx)
/-- `ymin`, the starting point being the origin. -/
def ymin (w : Walk) : ℤ := low (w.map Step.dy)
/-- `xend`, the starting point being the origin. -/
def xend (w : Walk) : ℤ := (w.map Step.dx).sum
/-- `yend`, the starting point being the origin. -/
def yend (w : Walk) : ℤ := (w.map Step.dy).sum

/-- The quadruple of a walk, computed recursively. -/
def quad : Walk → Quad
  | [] => (0, 0, 0, 0)
  | s :: w => s.act (quad w)

theorem quad_spec (w : Walk) :
    ((quad w).1 : ℤ) = 0 - xmin w ∧ ((quad w).2.1 : ℤ) = 0 - ymin w ∧
      ((quad w).2.2.1 : ℤ) = xend w - xmin w ∧ ((quad w).2.2.2 : ℤ) = yend w - ymin w := by
  induction w with
  | nil => simp [quad, xmin, ymin, xend, yend, low_nil]
  | cons s w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    generalize hq : quad w = v at h1 h2 h3 h4
    obtain ⟨a, b, c, d⟩ := v
    simp only [xmin, ymin, xend, yend] at h1 h2 h3 h4
    simp only [quad, hq, xmin, ymin, xend, yend, List.map_cons, low_cons, List.sum_cons]
    generalize low (w.map Step.dx) = X at *
    generalize low (w.map Step.dy) = Y at *
    generalize (w.map Step.dx).sum = X' at *
    generalize (w.map Step.dy).sum = Y' at *
    cases s <;> simp only [Step.act, Step.dx, Step.dy, up, down] <;> (try split_ifs) <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

/-! ### Counting walks -/

/-- All walks whose sequence of classes is `t`. -/
def walks : List Bool → Finset Walk
  | [] => {[]}
  | c :: t => (univ.filter fun s : Step => s.cls = c).biUnion fun s => (walks t).image (s :: ·)

theorem mem_walks (t : List Bool) (w : Walk) : w ∈ walks t ↔ w.map Step.cls = t := by
  induction t generalizing w with
  | nil => simp [walks]
  | cons c t ih =>
    rcases w with _ | ⟨s, w⟩
    · simp [walks]
    · simp [walks, ih]

/-- The number of walks with class sequence `t` and quadruple `v`. -/
def cnt (t : List Bool) (v : Quad) : ℕ := #{w ∈ walks t | quad w = v}

theorem trans_sum {ι : Type*} (s : Step) (W : Finset ι) (D : ι → Quad → ℕ) (v : Quad) :
    trans s (fun u => ∑ i ∈ W, D i u) v = ∑ i ∈ W, trans s (D i) v := by
  obtain ⟨a, b, c, d⟩ := v
  cases s <;> simp only [trans, preUp, preDown] <;> split_ifs <;>
    simp [sum_add_distrib]

theorem trans_delta (s : Step) (u v : Quad) :
    trans s (fun x => if u = x then 1 else 0) v = if s.act u = v then 1 else 0 := by
  obtain ⟨a, b, c, d⟩ := v
  obtain ⟨_ | a', _ | b', c', d'⟩ := u <;>
  cases s <;> simp only [trans, preUp, preDown, Step.act, up, down, Prod.mk.injEq, ↓reduceIte,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel] <;>
    split_ifs <;> (try simp only [true_and, false_and, and_false] at *) <;> omega

theorem cnt_eq_sum (t : List Bool) :
    cnt t = fun v => ∑ w ∈ walks t, if quad w = v then 1 else 0 := by
  funext v; rw [cnt, card_filter]

theorem cnt_cons (c : Bool) (t : List Bool) (v : Quad) :
    cnt (c :: t) v = ∑ s with Step.cls s = c, trans s (cnt t) v := by
  rw [cnt_eq_sum, cnt_eq_sum]
  simp only [walks]
  rw [sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [sum_image (by simp), trans_sum]
    exact sum_congr rfl fun w _ => (trans_delta s (quad w) v).symm
  · intro s _ s' _ hne
    simp only [Function.onFun, disjoint_left, mem_image]
    rintro _ ⟨w, _, rfl⟩ ⟨w', _, h⟩
    exact hne (List.cons.inj h).1.symm

theorem sum_cls_true (f : Step → ℕ) : ∑ s with Step.cls s = true, f s = f .N + f .W + f .SE := by
  have : (univ.filter fun s : Step => s.cls = true) = {.N, .W, .SE} := by decide
  rw [this]; simp [add_assoc]

theorem sum_cls_false (f : Step → ℕ) :
    ∑ s with Step.cls s = false, f s = f .E + f .S + f .NW := by
  have : (univ.filter fun s : Step => s.cls = false) = {.E, .S, .NW} := by decide
  rw [this]; simp [add_assoc]

/-! ### The decomposition into components -/

/-- The sums of indicator functions of components. -/
def Good : AddSubmonoid (Quad → ℕ) := AddSubmonoid.closure (Set.range fun x : ℕ × ℕ => ind x.1 x.2)

theorem ind_mem (p q : ℕ) : ind p q ∈ Good := AddSubmonoid.subset_closure ⟨(p, q), rfl⟩

theorem trans_add (s : Step) (D D' : Quad → ℕ) : trans s (D + D') = trans s D + trans s D' := by
  funext v
  cases s <;> simp only [trans, preUp, preDown, Pi.add_apply] <;> split_ifs <;> omega

theorem trans_zero (s : Step) : trans s 0 = 0 := by
  funext v
  exact trans_sum s (∅ : Finset ℕ) (fun _ => 0) v

theorem good_true {D : Quad → ℕ} (hD : D ∈ Good) :
    trans .N D + trans .W D + trans .SE D ∈ Good := by
  induction hD using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨⟨p, q⟩, rfl⟩ := h
    have : trans .N (ind p q) + trans .W (ind p q) + trans .SE (ind p q) =
        ind (p + 1) q + (if 0 < p then ind (p - 1) (q + 1) else 0) +
          if 0 < q then ind p (q - 1) else 0 := by
      funext v
      simp only [Pi.add_apply, local_true]
      split_ifs <;> rfl
    change trans .N (ind p q) + trans .W (ind p q) + trans .SE (ind p q) ∈ Good
    rw [this]
    refine add_mem (add_mem (ind_mem _ _) ?_) ?_ <;> split_ifs <;>
      first | exact ind_mem _ _ | exact zero_mem _
  | zero => simp only [trans_zero, add_zero]; exact zero_mem _
  | add D D' _ _ h h' =>
    simp only [trans_add]
    convert add_mem h h' using 1
    abel

theorem good_false {D : Quad → ℕ} (hD : D ∈ Good) :
    trans .E D + trans .S D + trans .NW D ∈ Good := by
  induction hD using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨⟨p, q⟩, rfl⟩ := h
    have : trans .E (ind p q) + trans .S (ind p q) + trans .NW (ind p q) =
        ind p (q + 1) + (if 0 < q then ind (p + 1) (q - 1) else 0) +
          if 0 < p then ind (p - 1) q else 0 := by
      funext v
      simp only [Pi.add_apply, local_false]
      split_ifs <;> rfl
    change trans .E (ind p q) + trans .S (ind p q) + trans .NW (ind p q) ∈ Good
    rw [this]
    refine add_mem (add_mem (ind_mem _ _) ?_) ?_ <;> split_ifs <;>
      first | exact ind_mem _ _ | exact zero_mem _
  | zero => simp only [trans_zero, add_zero]; exact zero_mem _
  | add D D' _ _ h h' =>
    simp only [trans_add]
    convert add_mem h h' using 1
    abel

theorem cnt_good (t : List Bool) : cnt t ∈ Good := by
  induction t with
  | nil =>
    convert ind_mem 0 0 using 1
    funext ⟨a, b, c, d⟩
    simp only [cnt, walks, ind, filter_singleton, quad, Prod.mk.injEq, Comp]
    split_ifs <;> first | rfl | (exfalso; omega)
  | cons c t ih =>
    cases c
    · convert good_false ih using 1
      funext v; rw [cnt_cons, sum_cls_false]; rfl
    · convert good_true ih using 1
      funext v; rw [cnt_cons, sum_cls_true]; rfl

theorem good_swap_ad {D : Quad → ℕ} (hD : D ∈ Good) (a b c d : ℕ) :
    D (a, b, c, d) = D (d, b, c, a) := by
  induction hD using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨⟨p, q⟩, rfl⟩ := h; exact ind_swap_ad p q a b c d
  | zero => rfl
  | add D D' _ _ h h' => simp only [Pi.add_apply, h, h']

theorem good_swap_bc {D : Quad → ℕ} (hD : D ∈ Good) (a b c d : ℕ) :
    D (a, b, c, d) = D (a, c, b, d) := by
  induction hD using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨⟨p, q⟩, rfl⟩ := h; exact ind_swap_bc p q a b c d
  | zero => rfl
  | add D D' _ _ h h' => simp only [Pi.add_apply, h, h']

theorem ind_zero (p q p' q' : ℕ) : ind p q (0, 0, q', p') = if p = p' ∧ q = q' then 1 else 0 := by
  unfold ind; congr 1; simp only [Comp, eq_iff_iff]; omega

theorem good_formula {D : Quad → ℕ} (hD : D ∈ Good) (v : Quad) (n : ℕ)
    (hn : v.1 + v.2.1 + v.2.2.1 + v.2.2.2 < n) :
    D v = ∑ p ∈ range n, ∑ q ∈ range n, D (0, 0, q, p) * ind p q v := by
  induction hD using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨⟨p, q⟩, rfl⟩ := h
    simp only [ind_zero]
    by_cases hc : Comp p q v
    · have hp : p ∈ range n := by simp only [Comp] at hc; rw [mem_range]; omega
      have hq : q ∈ range n := by simp only [Comp] at hc; rw [mem_range]; omega
      rw [sum_eq_single_of_mem p hp, sum_eq_single_of_mem q hq]
      · simp
      · intro q' _ h; simp [h.symm]
      · intro p' _ h; simp [h.symm]
    · rw [ind, ite_eq_right hc]
      refine (sum_eq_zero fun p' _ => sum_eq_zero fun q' _ => ?_).symm
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; simp [ind, hc]
      · simp
  | zero => simp
  | add D D' _ _ h h' => simp only [Pi.add_apply, h, h', add_mul, sum_add_distrib]

/-- **Explicit formula.**  Up to finitely many indices, the number of walks with quadruple `v` is a
sum of numbers of quadrant walks starting at the origin: `cnt t (0, 0, q, p)` counts the walks
from the origin to `(q, p)` in the quadrant with class sequence `t`. -/
theorem cnt_formula (t : List Bool) (v : Quad) (n : ℕ)
    (hn : v.1 + v.2.1 + v.2.2.1 + v.2.2.2 < n) :
    cnt t v = ∑ p ∈ range n, ∑ q ∈ range n, cnt t (0, 0, q, p) * ind p q v :=
  good_formula (cnt_good t) v n hn

/-- Equation (54), refined by the whole sequence of classes. -/
theorem cnt_swap_ad (t : List Bool) (a b c d : ℕ) : cnt t (a, b, c, d) = cnt t (d, b, c, a) :=
  good_swap_ad (cnt_good t) a b c d

/-- The companion symmetry. -/
theorem cnt_swap_bc (t : List Bool) (a b c d : ℕ) : cnt t (a, b, c, d) = cnt t (a, c, b, d) :=
  good_swap_bc (cnt_good t) a b c d

/-! ### The involutions -/

/-- A symmetry of the counting function that is an involution of the quadruples is realised by an
involution on walks which preserves the sequence of classes. -/
theorem exists_walk_involution (σ : Quad → Quad) (hσ : Function.Involutive σ)
    (h : ∀ t v, cnt t v = cnt t (σ v)) :
    ∃ φ : Walk → Walk, Function.Involutive φ ∧
      ∀ w, (φ w).map Step.cls = w.map Step.cls ∧ quad (φ w) = σ (quad w) := by
  classical
  let sig : Walk → List Bool × Quad := fun w => (w.map Step.cls, quad w)
  let τ : List Bool × Quad ≃ List Bool × Quad := (Equiv.refl _).prodCongr hσ.toPerm
  have e : ∀ y, Nonempty ({w // sig w = y} ≃ {w // sig w = τ y}) := by
    rintro ⟨t, v⟩
    have key : ∀ u, Nonempty ({w // sig w = (t, u)} ≃ {w // w ∈ {w ∈ walks t | quad w = u}}) :=
      fun u => ⟨Equiv.subtypeEquivRight fun w => by simp [sig, mem_walks]⟩
    obtain ⟨e1⟩ := key v
    obtain ⟨e2⟩ := key (σ v)
    exact ⟨e1.trans ((Finset.equivOfCardEq (h t v)).trans e2.symm)⟩
  let f : Walk ≃ Walk := (Equiv.sigmaFiberEquiv sig).symm.trans
    ((Equiv.sigmaCongr τ fun y => (e y).some).trans (Equiv.sigmaFiberEquiv sig))
  have hf : ∀ w, sig (f w) = τ (sig w) := fun w => ((e (sig w)).some ⟨w, rfl⟩).2
  obtain ⟨φ, h1, h2⟩ := ThreeRow.exists_involution sig τ
    (fun y => Prod.ext rfl (hσ y.2)) f hf
  exact ⟨φ, h1, fun w => ⟨congrArg Prod.fst (h2 w), congrArg Prod.snd (h2 w)⟩⟩

/-- **The conjecture of Bousquet-Mélou, Fusy and Raschel.**  There is an involution on double-tandem
walks that preserves the class of every step (hence the length and the number of steps in
`{N, W, SE}`), exchanges `xstart - xmin` and `yend - ymin`, and preserves `ystart - ymin` and
`xend - xmin`.  All walks start at the origin, so `xstart = ystart = 0`. -/
theorem double_tandem_involution :
    ∃ φ : Walk → Walk, Function.Involutive φ ∧ ∀ w,
      (φ w).map Step.cls = w.map Step.cls ∧
      0 - xmin (φ w) = yend w - ymin w ∧ yend (φ w) - ymin (φ w) = 0 - xmin w ∧
      0 - ymin (φ w) = 0 - ymin w ∧ xend (φ w) - xmin (φ w) = xend w - xmin w := by
  obtain ⟨φ, h1, h2⟩ := exists_walk_involution (fun v => (v.2.2.2, v.2.1, v.2.2.1, v.1))
    (fun _ => rfl) (fun t v => cnt_swap_ad t v.1 v.2.1 v.2.2.1 v.2.2.2)
  refine ⟨φ, h1, fun w => ⟨(h2 w).1, ?_⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := quad_spec w
  obtain ⟨b1, b2, b3, b4⟩ := quad_spec (φ w)
  rw [(h2 w).2] at b1 b2 b3 b4
  dsimp only at b1 b2 b3 b4
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The companion involution**, exchanging `ystart - ymin` and `xend - xmin`. -/
theorem double_tandem_involution' :
    ∃ φ : Walk → Walk, Function.Involutive φ ∧ ∀ w,
      (φ w).map Step.cls = w.map Step.cls ∧
      0 - ymin (φ w) = xend w - xmin w ∧ xend (φ w) - xmin (φ w) = 0 - ymin w ∧
      0 - xmin (φ w) = 0 - xmin w ∧ yend (φ w) - ymin (φ w) = yend w - ymin w := by
  obtain ⟨φ, h1, h2⟩ := exists_walk_involution (fun v => (v.1, v.2.2.1, v.2.1, v.2.2.2))
    (fun _ => rfl) (fun t v => cnt_swap_bc t v.1 v.2.1 v.2.2.1 v.2.2.2)
  refine ⟨φ, h1, fun w => ⟨(h2 w).1, ?_⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := quad_spec w
  obtain ⟨b1, b2, b3, b4⟩ := quad_spec (φ w)
  rw [(h2 w).2] at b1 b2 b3 b4
  dsimp only at b1 b2 b3 b4
  exact ⟨by omega, by omega, by omega, by omega⟩

end Tandem
