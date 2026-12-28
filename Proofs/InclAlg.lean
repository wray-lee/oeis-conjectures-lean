import Mathlib.Algebra.Order.Kleene
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Proofs.InclDefs

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Powers of matrices over noncommutative inclines: algebra side

PowLe n r s is equivalent to Shortens (Fin n) r s: every walk of length r
has a kept subwalk of length s.

Forward: the (i, j) entry of X^k is the sum of walk products over all walks
of length k from i to j; dropping factors increases a product, and a sum over
walks is bounded by a bound valid for every walk product.
Reverse: evaluate on the free incline of upward-closed sets of words over the
alphabet of edges. Also: PowLe is closed under adding a common power.
-/

namespace Incl

section Generic

variable {S : Type*} [Incline S] {V : Type*} [Fintype V] [DecidableEq V]
variable {X : Matrix V V S}

/-- Product of the matrix entries along a walk, in walk order. -/
def wprod (X : Matrix V V S) : V → List V → S
  | _, [] => 1
  | i, j :: l => X i j * wprod X j l

@[simp] theorem wprod_nil (i : V) : wprod X i [] = 1 := rfl

@[simp] theorem wprod_cons (i j : V) (l : List V) :
    wprod X i (j :: l) = X i j * wprod X j l := rfl

theorem wprod_append (i : V) (l m : List V) :
    wprod X i (l ++ m) = wprod X i l * wprod X (wend i l) m := by
  induction l generalizing i with
  | nil => simp
  | cons j l ih => simp [ih, mul_assoc]

/-- Product along a walk, as a product over its edge list. -/
theorem wprod_eq_prod_edges (i : V) (l : List V) :
    wprod X i l = ((edges i l).map (fun e => X e.1 e.2)).prod := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => simp [ih]

/-- Dropping factors increases a product in an incline: the product of a
sublist dominates the product of the whole list. -/
theorem prod_le_of_sublist {xx yy : List S} (h : xx.Sublist yy) :
    yy.prod ≤ xx.prod := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
      exact (mul_le_mul_right ih a).trans (Incline.mul_le_right' _ _)
  | cons_cons a _ ih =>
      exact mul_le_mul_right ih a

/-- The product along a walk dominates the product along a kept subwalk. -/
theorem wprod_le_of_sublist {i : V} {l' l : List V}
    (h : (edges i l').Sublist (edges i l)) :
    wprod X i l ≤ wprod X i l' := by
  rw [wprod_eq_prod_edges, wprod_eq_prod_edges]
  exact prod_le_of_sublist (h.map _)

/-- A walk product is below the corresponding matrix-power entry. -/
theorem wprod_le_pow {k : ℕ} {i j : V} {l : List V}
    (hl : l.length = k) (hj : wend i l = j) :
    wprod X i l ≤ (X ^ k) i j := by
  induction k generalizing i l with
  | zero =>
      have hl0 : l = [] := List.length_eq_zero_iff.mp hl
      subst hl0
      simp only [wend_nil] at hj
      subst hj
      simp [pow_zero]
  | succ k ih =>
      rcases l with - | ⟨m, l⟩
      · simp at hl
      · have hl' : l.length = k := by simpa using hl
        have hj' : wend m l = j := hj
        rw [pow_succ', Matrix.mul_apply]
        refine (mul_le_mul_right (ih hl' hj') _).trans ?_
        exact Finset.single_le_sum (f := fun x => X i x * (X ^ k) x j)
          (fun _ _ => (zero_le (α := S))) (Finset.mem_univ m)

/-- The end of the walk coded by f : Fin (k+1) → V is f (Fin.last k). -/
theorem wend_ofFn_succ {k : ℕ} (i : V) (f : Fin (k + 1) → V) :
    wend i (List.ofFn f) = f (Fin.last k) := by
  rw [List.ofFn_succ', List.concat_eq_append, wend_append]
  rfl

/-- The head/tail split of a coded walk: ofFn f = f 0 :: ofFn (tail f). -/
theorem ofFn_cons_tail {k : ℕ} (f : Fin (k + 1) → V) :
    List.ofFn f = f 0 :: List.ofFn (Fin.tail f) := by
  rw [List.ofFn_succ]
  congr 1

/-- The walk product for a coded walk splits off the first edge. -/
theorem wprod_ofFn_succ {k : ℕ} (i : V) (f : Fin (k + 1) → V) :
    wprod X i (List.ofFn f) = X i (f 0) * wprod X (f 0) (List.ofFn (Fin.tail f)) := by
  rw [ofFn_cons_tail]
  rfl

/-- Extending a walk function by a new first vertex. Defined directly via
Fin.cases with the constant motive, avoiding dependent-family unification. -/
def consWalk {k : ℕ} (a : V) (g : Fin k → V) : Fin (k + 1) → V :=
  fun j => Fin.cases (motive := fun _ : Fin (k + 1) => V) a (fun i => g i) j

theorem consWalk_zero {k : ℕ} (a : V) (g : Fin k → V) : consWalk a g 0 = a := by
  simp [consWalk, Fin.cases_zero]

theorem consWalk_succ {k : ℕ} (a : V) (g : Fin k → V) (i : Fin k) :
    consWalk a g i.succ = g i := by
  simp [consWalk, Fin.cases_succ]

theorem tail_consWalk {k : ℕ} (a : V) (g : Fin k → V) :
    Fin.tail (consWalk a g) = g := by
  funext i
  exact consWalk_succ a g i

theorem consWalk_tail {k : ℕ} (f : Fin (k + 1) → V) :
    consWalk (f 0) (Fin.tail f) = f := by
  funext j
  refine Fin.cases (motive := fun j => consWalk (f 0) (Fin.tail f) j = f j) ?_ ?_ j
  · exact consWalk_zero _ _
  · intro i
    exact consWalk_succ _ _ i

/-- List.ofFn of a cons-ed walk function is the head consed onto the tail list. -/
theorem ofFn_consWalk {k : ℕ} (a : V) (g : Fin k → V) :
    List.ofFn (consWalk a g) = a :: List.ofFn g := by
  rw [List.ofFn_succ]
  have e1 : consWalk a g 0 = a := consWalk_zero a g
  have e2 : (fun i => consWalk a g i.succ) = g := by
    funext i
    exact consWalk_succ a g i
  rw [e1, e2]

/-- Coding a walk of length k+1 by its first vertex and its tail walk. -/
theorem sum_filter_ofFn_succ {k : ℕ} (i j : V) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → V => wend i (List.ofFn f) = j),
      wprod X i (List.ofFn f))
    = ∑ m : V, ∑ g ∈ Finset.univ.filter (fun g : Fin k → V => wend m (List.ofFn g) = j),
      X i m * wprod X m (List.ofFn g) := by
  classical
  have hbij : (∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → V => wend i (List.ofFn f) = j),
        wprod X i (List.ofFn f))
      = ∑ p ∈ Finset.univ.sigma (fun m : V => Finset.univ.filter
          (fun g : Fin k → V => wend m (List.ofFn g) = j)),
        X i p.1 * wprod X p.1 (List.ofFn p.2) := by
    refine Finset.sum_bij' (fun f _ => (⟨f 0, Fin.tail f⟩ : Σ m : V, Fin k → V))
      (fun p _ => consWalk p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hconv : wend (f 0) (List.ofFn (Fin.tail f)) = wend i (List.ofFn f) := by
        rw [ofFn_cons_tail]
        rfl
      rw [hconv]
      exact hf
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rw [Finset.mem_filter] at hp
      obtain ⟨_, _, hp2⟩ := hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ofFn_consWalk]
      exact hp2
    · intro f hf
      exact consWalk_tail f
    · intro p hp
      obtain ⟨a, b⟩ := p
      exact Sigma.ext_iff.2 ⟨consWalk_zero a b, heq_of_eq (tail_consWalk a b)⟩
    · intro f hf
      exact wprod_ofFn_succ i f
  rw [hbij]
  simp only [Finset.sum_sigma']

/-- The (i, j) entry of X^k is the sum of walk products over all walks of
length k from i to j, coded as functions Fin k → V via List.ofFn. -/
theorem pow_eq_sum_wprod {k : ℕ} (i j : V) :
    (X ^ k) i j =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → V => wend i (List.ofFn f) = j),
        wprod X i (List.ofFn f) := by
  induction k generalizing i with
  | zero =>
      by_cases hij : i = j
      · subst hij
        simp
      · simp only [pow_zero, Matrix.one_apply_ne hij]
        have hempty : Finset.univ.filter (fun f : Fin 0 → V => wend i (List.ofFn f) = j)
            = ∅ := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          simp [List.ofFn_zero, hij]
        rw [hempty]
        simp
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih, Finset.mul_sum]
      exact (sum_filter_ofFn_succ i j).symm

end Generic

/-- A walk product is bounded by the product of any kept subwalk, and that
by the corresponding matrix-power entry. -/
theorem wprod_le_pow_of_kept {S : Type*} [Incline S] {V : Type*} [Fintype V] [DecidableEq V]
    {X : Matrix V V S} {i j : V} {l l' : List V} {s : ℕ}
    (h : Kept i l' l) (hl' : l'.length = s) (hj : wend i l = j) :
    wprod X i l ≤ (X ^ s) i j := by
  refine (wprod_le_of_sublist h.2).trans ?_
  exact wprod_le_pow hl' (by rw [h.1]; exact hj)

/-- Forward direction: Shortens implies PowLe. Every length-r walk code has a
kept length-s subwalk; its walk product bounds the length-r walk product and
is itself bounded by X^s. Summing over all codes gives X^r ≤ X^s. -/
theorem powLe_of_shortens {n r s : ℕ} (h : Shortens (Fin n) r s) : PowLe n r s := by
  intro S _ X i j
  classical
  have step1 : (X ^ r) i j ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin n => wend i (List.ofFn f) = j),
        (X ^ s) i j := by
    rw [pow_eq_sum_wprod]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rw [Finset.mem_filter] at hf
    obtain ⟨-, hfwend⟩ := hf
    have hlen : (List.ofFn f).length = r := List.length_ofFn
    obtain ⟨l', hl'len, hkept⟩ := h i (List.ofFn f) hlen
    exact wprod_le_pow_of_kept hkept hl'len hfwend
  refine step1.trans ?_
  by_cases hne : (Finset.univ.filter (fun f : Fin r → Fin n => wend i (List.ofFn f) = j)).Nonempty
  · have hcard : (Finset.univ.filter (fun f : Fin r → Fin n => wend i (List.ofFn f) = j)).card ≠ 0 :=
      Finset.card_pos.2 hne |>.ne'
    rw [Finset.sum_const, nsmul_eq_self hcard]
  · have he : Finset.univ.filter (fun f : Fin r → Fin n => wend i (List.ofFn f) = j) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 hne
    rw [he]
    simp

/-- PowLe is closed under adding a common power on the right. -/
theorem PowLe.add {n r s : ℕ} (h : PowLe n r s) (t : ℕ) : PowLe n (r + t) (s + t) := by
  intro S _ X i j
  rw [pow_add, pow_add, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum (fun k _ => ?_)
  exact mul_le_mul_left (h S X i k) _


/-- Upward-closed sets of words: the elements of the free incline. -/
def FreeIncline (A : Type*) : Type _ :=
  {U : Set (List A) // ∀ w ∈ U, ∀ v : List A, w.Sublist v → v ∈ U}

namespace FreeIncline

variable {A : Type*}

instance : Zero (FreeIncline A) := ⟨⟨∅, fun _ hw => absurd hw (Set.notMem_empty _)⟩⟩

instance : One (FreeIncline A) :=
  ⟨⟨Set.univ, fun _ _ _ _ => Set.mem_univ _⟩⟩

instance : Add (FreeIncline A) :=
  ⟨fun U V => ⟨U.1 ∪ V.1, fun w hw v hv =>
    match hw with
    | Or.inl h => Or.inl (U.2 w h v hv)
    | Or.inr h => Or.inr (V.2 w h v hv)⟩⟩

instance : Mul (FreeIncline A) :=
  ⟨fun U V => ⟨{w | ∃ u ∈ U.1, ∃ v ∈ V.1, u ++ v = w},
    fun w hw x hx => by
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      obtain ⟨x₁, x₂, rfl, hx₁, hx₂⟩ := List.append_sublist_iff.1 hx
      exact ⟨x₁, U.2 u hu x₁ hx₁, x₂, V.2 v hv x₂ hx₂, rfl⟩⟩⟩

end FreeIncline

/-- Equality of free-incline elements is equality of underlying sets. -/
theorem FreeIncline.ext_iff {A : Type*} {U V : FreeIncline A} :
    U = V ↔ U.1 = V.1 := Subtype.ext_iff

/-- The semiring structure on the free incline: the full IdemSemiring instance. -/
instance instInclineFree (A : Type*) : Incline (FreeIncline A) where
  le U V := U.1 ⊆ V.1
  le_refl _ := fun _ hw => hw
  le_trans _ _ _ h₁ h₂ := fun _ hw => h₂ (h₁ hw)
  le_antisymm _ _ h₁ h₂ := Subtype.ext (Set.Subset.antisymm h₁ h₂)
  sup U V := U + V
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  bot := 0
  bot_le _ := Set.empty_subset _
  add := (· + ·)
  nsmul n U := Nat.rec (motive := fun _ => FreeIncline A) 0 (fun _ ih => ih + U) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_assoc _ _ _ := Subtype.ext (Set.union_assoc _ _ _)
  zero_add _ := Subtype.ext (Set.empty_union _)
  add_zero _ := Subtype.ext (Set.union_empty _)
  add_comm _ _ := Subtype.ext (Set.union_comm _ _)
  mul := (· * ·)
  mul_assoc U V W := by
    apply Subtype.ext
    ext w
    constructor
    · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, v, hv, rfl⟩
      have hbmem : b ++ v ∈ (V * W).1 := ⟨b, hb, v, hv, rfl⟩
      exact ⟨a, ha, b ++ v, hbmem, (List.append_assoc a b v).symm⟩
    · rintro ⟨a, ha, w', hw', rfl⟩
      obtain ⟨b, hb, v, hv, rfl⟩ := hw'
      exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, v, hv, List.append_assoc a b v⟩
  one_mul U := by
    apply Subtype.ext
    ext w
    constructor
    · rintro ⟨u, -, v, hv, rfl⟩
      have hsub : v.Sublist (u ++ v) := List.sublist_append_right _ _
      exact U.2 v hv _ hsub
    · intro hw
      exact ⟨[], Set.mem_univ _, w, hw, by simp⟩
  mul_one U := by
    apply Subtype.ext
    ext w
    constructor
    · rintro ⟨u, hu, v, -, rfl⟩
      have hsub : u.Sublist (u ++ v) := List.sublist_append_left _ _
      exact U.2 u hu _ hsub
    · intro hw
      exact ⟨w, hw, [], Set.mem_univ _, by simp⟩
  left_distrib _ _ _ := by
    apply Subtype.ext
    ext w
    constructor
    · rintro ⟨u, hu, x, (hx | hx), rfl⟩
      · exact Or.inl ⟨u, hu, x, hx, rfl⟩
      · exact Or.inr ⟨u, hu, x, hx, rfl⟩
    · rintro (⟨u, hu, x, hx, rfl⟩ | ⟨u, hu, x, hx, rfl⟩)
      · exact ⟨u, hu, x, Or.inl hx, rfl⟩
      · exact ⟨u, hu, x, Or.inr hx, rfl⟩
  right_distrib _ _ _ := by
    apply Subtype.ext
    ext w
    constructor
    · rintro ⟨x, (hx | hx), v, hv, rfl⟩
      · exact Or.inl ⟨x, hx, v, hv, rfl⟩
      · exact Or.inr ⟨x, hx, v, hv, rfl⟩
    · rintro (⟨x, hx, v, hv, rfl⟩ | ⟨x, hx, v, hv, rfl⟩)
      · exact ⟨x, Or.inl hx, v, hv, rfl⟩
      · exact ⟨x, Or.inr hx, v, hv, rfl⟩
  zero_mul _ := Subtype.ext (by
    ext w
    show (∃ u ∈ (∅ : Set (List A)), ∃ v ∈ (‹FreeIncline A›).1, u ++ v = w) ↔ False
    constructor
    · rintro ⟨u, hu, -⟩
      exact (Set.notMem_empty u hu).elim
    · intro hw
      exact hw.elim)
  mul_zero _ := Subtype.ext (by
    ext w
    show (∃ u ∈ (‹FreeIncline A›).1, ∃ v ∈ (∅ : Set (List A)), u ++ v = w) ↔ False
    constructor
    · rintro ⟨u, -, v, hv, -⟩
      exact (Set.notMem_empty v hv).elim
    · intro hw
      exact hw.elim)
  natCast n := Nat.rec (motive := fun _ => FreeIncline A) 0 (fun _ ih => ih + 1) n
  natCast_zero := rfl
  natCast_succ _ := rfl
  add_eq_sup _ _ := rfl
  mul_le_left' U V := by
    intro w hw
    obtain ⟨u, hu, v, -, rfl⟩ := hw
    exact U.2 u hu _ (List.sublist_append_left _ _)
  mul_le_right' U V := by
    intro w hw
    obtain ⟨u, -, v, hv, rfl⟩ := hw
    exact V.2 v hv _ (List.sublist_append_right _ _)

/-- The generator of the free incline attached to an edge (i, j). -/
def genEdge {n : ℕ} (i j : Fin n) : FreeIncline (Fin n × Fin n) :=
  ⟨{w | [(i, j)].Sublist w}, by
    intro w hw v hv
    exact hw.trans hv⟩

/-- The generic matrix over the free incline. -/
def genMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (FreeIncline (Fin n × Fin n)) :=
  fun i j => genEdge i j

/-- Membership in a power of the generic matrix: the words that have a
length-s walk's edges as a sublist. -/
theorem mem_pow_genMatrix {n s : ℕ} :
    ∀ (i j : Fin n) (w : List (Fin n × Fin n)),
      w ∈ ((genMatrix n ^ s) i j).1 ↔
        ∃ l : List (Fin n), l.length = s ∧ wend i l = j ∧ (edges i l).Sublist w := by
  intro i j w
  induction s generalizing i w with
  | zero =>
      constructor
      · intro hw
        rw [pow_zero] at hw
        have hmem : w ∈ ((1 : Matrix (Fin n) (Fin n) (FreeIncline (Fin n × Fin n))) i j).1 := hw
        by_cases hij : i = j
        · subst hij
          refine ⟨[], rfl, rfl, ?_⟩
          rw [edges_nil]
          exact List.nil_sublist _
        · have h0 : ((1 : Matrix (Fin n) (Fin n) (FreeIncline (Fin n × Fin n))) i j).1 = ∅ := by
            rw [Matrix.one_apply_ne hij]
            rfl
          rw [h0] at hw
          exact absurd hw (Set.notMem_empty _)
      · rintro ⟨l, hl, hj, -⟩
        have hl0 : l = [] := List.length_eq_zero_iff.mp hl
        subst hl0
        rw [wend_nil] at hj
        subst hj
        rw [pow_zero]
        show w ∈ ((1 : Matrix (Fin n) (Fin n) (FreeIncline (Fin n × Fin n))) i i).1
        rw [Matrix.one_apply_eq]
        exact Set.mem_univ _
  | succ s ih =>
      rw [pow_succ']
      constructor
      · intro hw
        have hw' : w ∈ (∑ k : Fin n, genMatrix n i k * (genMatrix n ^ s) k j).1 := hw
        have hmem : ∃ k, w ∈ (genMatrix n i k * (genMatrix n ^ s) k j).1 := by
          have key : ∀ (t : Finset (Fin n)) (u : List (Fin n × Fin n)),
              u ∈ (∑ k ∈ t, genMatrix n i k * (genMatrix n ^ s) k j).1 →
              ∃ k, u ∈ (genMatrix n i k * (genMatrix n ^ s) k j).1 := by
            intro t
            induction t using Finset.induction_on with
            | empty =>
                intro u hu
                have : u ∈ (∅ : Set (List (Fin n × Fin n))) := hu
                exact absurd this (Set.notMem_empty _)
            | insert a t hat iht =>
                intro u hu
                rw [Finset.sum_insert hat] at hu
                by_cases hua : u ∈ (genMatrix n i a * (genMatrix n ^ s) a j).1
                · exact ⟨a, hua⟩
                · have hmemt : u ∈ (∑ k ∈ t, genMatrix n i k * (genMatrix n ^ s) k j).1 := by
                    have hOr : u ∈ ((genMatrix n i a * (genMatrix n ^ s) a j).1 ∪
                        (∑ k ∈ t, genMatrix n i k * (genMatrix n ^ s) k j).1) := hu
                    cases hOr with
                    | inl h => exact absurd h hua
                    | inr h => exact h
                  exact iht u hmemt
          exact key Finset.univ w hw'
        obtain ⟨k, hk⟩ := hmem
        obtain ⟨u, hu, v, hv, rfl⟩ := hk
        have hv' := (ih (i := k) (w := v)).1 hv
        obtain ⟨l, hl, hj, hsubl⟩ := hv'
        refine ⟨k :: l, by simp [hl], hj, ?_⟩
        have h1 : [(i, k)].Sublist u := hu
        have h2 : (edges k l).Sublist v := hsubl
        exact (h1.append_right _).trans (h2.append_left _)
      · rintro ⟨l, hl, hj, hsub⟩
        rcases l with - | ⟨k, l⟩
        · simp at hl
        · have hl' : l.length = s := by simpa using hl
          have hj' : wend k l = j := hj
          have hmemk : (edges k l) ∈ ((genMatrix n ^ s) k j).1 := by
            rw [ih (i := k) (w := edges k l)]
            exact ⟨l, hl', hj', List.Sublist.refl _⟩
          have hgen : [(i, k)] ∈ (genMatrix n i k).1 := by
            show [(i, k)].Sublist [(i, k)]
            exact List.Sublist.refl _
          have hmemprod : (edges i (k :: l)) ∈ (genMatrix n i k * (genMatrix n ^ s) k j).1 :=
            ⟨[(i, k)], hgen, edges k l, hmemk, by simp [edges_cons]⟩
          have hle := Finset.single_le_sum (fun x _ => (zero_le (α := FreeIncline (Fin n × Fin n))))
            (Finset.mem_univ k) (f := fun x => genMatrix n i x * (genMatrix n ^ s) x j)
          have hmemsum : (edges i (k :: l)) ∈
              (∑ x : Fin n, genMatrix n i x * (genMatrix n ^ s) x j).1 :=
            hle hmemprod
          exact (∑ x : Fin n, genMatrix n i x * (genMatrix n ^ s) x j).2 _
            hmemsum _ hsub

/-- Reverse direction: PowLe implies Shortens. Evaluate on the generic matrix
over the free incline. -/
theorem shortens_of_powLe {n r s : ℕ} (h : PowLe n r s) : Shortens (Fin n) r s := by
  intro i l hl
  have hle := h (FreeIncline (Fin n × Fin n)) (genMatrix n) i (wend i l)
  have hmem : edges i l ∈ ((genMatrix n ^ r) i (wend i l)).1 := by
    rw [mem_pow_genMatrix]
    exact ⟨l, hl, rfl, List.Sublist.refl _⟩
  have hmem' : edges i l ∈ ((genMatrix n ^ s) i (wend i l)).1 := hle hmem
  rw [mem_pow_genMatrix] at hmem'
  obtain ⟨l', hl'len, hwend', hsub'⟩ := hmem'
  exact ⟨l', hl'len, hwend', hsub'⟩

/-- PowLe is equivalent to Shortens. -/
theorem powLe_iff_shortens {n r s : ℕ} : PowLe n r s ↔ Shortens (Fin n) r s :=
  ⟨shortens_of_powLe, powLe_of_shortens⟩


end Incl
