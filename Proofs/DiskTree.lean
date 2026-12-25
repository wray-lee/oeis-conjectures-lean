import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Di-sk trees

A di-sk tree is a binary tree whose nodes are labelled `⊕` (`true`) or `⊖` (`false`) such that no
node has the same label as its right child.  We define the statistics of Fu, Lin and Wang through
the words read off by the traversals of the tree, and derive the functional equations of the
generating functions of the pairs `(iop, rpop)`, `(riop, rpop)` and `(riop, pop)`.
-/

namespace DiskTree

open Finset PowerSeries

/-- Binary trees with labels `true` (`⊕`) and `false` (`⊖`). -/
inductive Tree
  | nil : Tree
  | node (L : Tree) (b : Bool) (S : Tree) : Tree
  deriving DecidableEq

namespace Tree

/-- The label of the root, if there is one. -/
def label : Tree → Option Bool
  | nil => none
  | node _ b _ => some b

/-- The right chain condition: no node has the same label as its right child. -/
def IsDisk : Tree → Prop
  | nil => True
  | node L b S => L.IsDisk ∧ S.label ≠ some b ∧ S.IsDisk

/-- Number of nodes. -/
def size : Tree → ℕ
  | nil => 0
  | node L _ S => L.size + S.size + 1

/-- Inorder: left, root, right. -/
def inorder : Tree → List Bool
  | nil => []
  | node L b S => L.inorder ++ b :: S.inorder

/-- Right inorder: right, root, left. -/
def rinorder : Tree → List Bool
  | nil => []
  | node L b S => S.rinorder ++ b :: L.rinorder

/-- Postorder: left, right, root. -/
def postorder : Tree → List Bool
  | nil => []
  | node L b S => L.postorder ++ (S.postorder ++ [b])

/-- Right postorder: right, left, root. -/
def rpostorder : Tree → List Bool
  | nil => []
  | node L b S => S.rpostorder ++ (L.rpostorder ++ [b])

/-- Length of the initial run of `⊕` in a word. -/
def initial (w : List Bool) : ℕ := (w.takeWhile id).length

/-- Number of `⊖`-nodes. -/
def omi (T : Tree) : ℕ := T.inorder.count false
/-- Number of initial `⊕`-nodes in inorder. -/
def iop (T : Tree) : ℕ := initial T.inorder
/-- Number of initial `⊕`-nodes in right inorder. -/
def riop (T : Tree) : ℕ := initial T.rinorder
/-- Number of initial `⊕`-nodes in postorder. -/
def pop (T : Tree) : ℕ := initial T.postorder
/-- Number of initial `⊕`-nodes in right postorder. -/
def rpop (T : Tree) : ℕ := initial T.rpostorder

/-! ### Recursions for the statistics -/

lemma initial_cons (b : Bool) (v : List Bool) :
    initial (b :: v) = if b then initial v + 1 else 0 := by
  cases b <;> simp [initial]

lemma initial_append (u v : List Bool) :
    initial (u ++ v) = if u.count false = 0 then u.length + initial v else initial u := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b
    · simp [initial_cons]
    · simp only [List.cons_append, initial_cons, ih, if_true, List.length_cons]
      simp only [List.count_cons, Bool.true_beq, Bool.false_eq_true, if_false, add_zero]
      split_ifs <;> omega

lemma initial_mono {u : List Bool} (h : u.count false = 0) : initial u = u.length := by
  have := initial_append u []
  simpa [h, initial] using this

@[simp] lemma omi_nil : omi nil = 0 := rfl
@[simp] lemma size_nil : size nil = 0 := rfl
@[simp] lemma iop_nil : iop nil = 0 := rfl
@[simp] lemma riop_nil : riop nil = 0 := rfl
@[simp] lemma pop_nil : pop nil = 0 := rfl
@[simp] lemma rpop_nil : rpop nil = 0 := rfl
@[simp] lemma label_nil : label nil = none := rfl
@[simp] lemma label_node (L : Tree) (b : Bool) (S : Tree) : label (node L b S) = some b := rfl

lemma omi_node (L : Tree) (b : Bool) (S : Tree) :
    omi (node L b S) = omi L + omi S + if b then 0 else 1 := by
  cases b <;> simp [omi, inorder, List.count_append, List.count_cons] <;> omega

lemma count_rinorder (T : Tree) : T.rinorder.count false = T.omi := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 =>
    rw [omi_node, ← h1, ← h2]
    cases b <;> simp [rinorder, List.count_append, List.count_cons] <;> omega

lemma count_postorder (T : Tree) : T.postorder.count false = T.omi := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 =>
    rw [omi_node, ← h1, ← h2]
    cases b <;> simp [postorder, List.count_append, List.count_cons] <;> omega

lemma count_rpostorder (T : Tree) : T.rpostorder.count false = T.omi := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 =>
    rw [omi_node, ← h1, ← h2]
    cases b <;> simp [rpostorder, List.count_append, List.count_cons] <;> omega

lemma length_inorder (T : Tree) : T.inorder.length = T.size := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 => simp [inorder, size, h1, h2]; omega

lemma length_rinorder (T : Tree) : T.rinorder.length = T.size := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 => simp [rinorder, size, h1, h2]; omega

lemma length_postorder (T : Tree) : T.postorder.length = T.size := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 => simp [postorder, size, h1, h2]; omega

lemma length_rpostorder (T : Tree) : T.rpostorder.length = T.size := by
  induction T with
  | nil => rfl
  | node L b S h1 h2 => simp [rpostorder, size, h1, h2]; omega

lemma iop_mono {T : Tree} (h : T.omi = 0) : T.iop = T.size :=
  (initial_mono h).trans T.length_inorder

lemma riop_mono {T : Tree} (h : T.omi = 0) : T.riop = T.size :=
  (initial_mono (T.count_rinorder.trans h)).trans T.length_rinorder

lemma pop_mono {T : Tree} (h : T.omi = 0) : T.pop = T.size :=
  (initial_mono (T.count_postorder.trans h)).trans T.length_postorder

lemma rpop_mono {T : Tree} (h : T.omi = 0) : T.rpop = T.size :=
  (initial_mono (T.count_rpostorder.trans h)).trans T.length_rpostorder

lemma iop_node (L : Tree) (b : Bool) (S : Tree) : iop (node L b S) =
    if omi L = 0 then size L + (if b then iop S + 1 else 0) else iop L := by
  simp only [iop, inorder, initial_append, initial_cons, length_inorder, omi]
  rfl

lemma riop_node (L : Tree) (b : Bool) (S : Tree) : riop (node L b S) =
    if omi S = 0 then size S + (if b then riop L + 1 else 0) else riop S := by
  simp only [riop, rinorder, initial_append, initial_cons, length_rinorder, count_rinorder]

lemma pop_node (L : Tree) (b : Bool) (S : Tree) : pop (node L b S) =
    if omi L = 0 then size L + (if omi S = 0 then size S + (if b then 1 else 0) else pop S)
    else pop L := by
  simp only [pop, postorder, initial_append, initial_cons, length_postorder, count_postorder]
  rfl

lemma rpop_node (L : Tree) (b : Bool) (S : Tree) : rpop (node L b S) =
    if omi S = 0 then size S + (if omi L = 0 then size L + (if b then 1 else 0) else rpop L)
    else rpop S := by
  simp only [rpop, rpostorder, initial_append, initial_cons, length_rpostorder, count_rpostorder]
  rfl

lemma eq_nil_of_label {T : Tree} (h : T.label = none) : T = nil := by
  cases T with
  | nil => rfl
  | node L b S => simp at h

lemma omi_of_label {T : Tree} (h : T.label = some false) : T.omi ≠ 0 := by
  cases T with
  | nil => simp at h
  | node L b S =>
    obtain rfl : b = false := by simpa using h
    simp [omi_node]

end Tree

open Tree

/-! ### Enumeration by the number of nodes -/

/-- The di-sk trees with `n` nodes. -/
def D : ℕ → Finset Tree
  | 0 => {nil}
  | n + 1 => (antidiagonal n).attach.biUnion fun p =>
      (D p.1.1 ×ˢ D p.1.2).biUnion fun q =>
        (univ.filter fun b => q.2.label ≠ some b).image fun b => node q.1 b q.2
  decreasing_by
    · have := mem_antidiagonal.1 p.2; omega
    · have := mem_antidiagonal.1 p.2; omega

lemma mem_D_succ {n : ℕ} {T : Tree} : T ∈ D (n + 1) ↔
    ∃ p ∈ antidiagonal n, ∃ L ∈ D p.1, ∃ S ∈ D p.2, ∃ b, S.label ≠ some b ∧ T = node L b S := by
  rw [D]
  simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, mem_product, mem_image,
    mem_filter, mem_univ, Prod.exists]
  constructor
  · rintro ⟨a, b, h, U, S, ⟨hU, hS⟩, i, hi, rfl⟩
    exact ⟨a, b, h, U, hU, S, hS, i, hi, rfl⟩
  · rintro ⟨a, b, h, U, hU, S, hS, i, hi, rfl⟩
    exact ⟨a, b, h, U, S, ⟨hU, hS⟩, i, hi, rfl⟩

lemma mem_D {n : ℕ} {T : Tree} : T ∈ D n ↔ T.IsDisk ∧ T.size = n := by
  induction T generalizing n with
  | nil =>
    cases n with
    | zero => simp [D, IsDisk]
    | succ n => simp [mem_D_succ]
  | node U i S hU hS =>
    cases n with
    | zero => simp [D, size]
    | succ n =>
      rw [mem_D_succ]
      constructor
      · rintro ⟨p, hp, U', hU', S', hS', i', hi, h⟩
        obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj h
        have h1 := hU.1 hU'
        have h2 := hS.1 hS'
        rw [mem_antidiagonal] at hp
        exact ⟨⟨h1.1, hi, h2.1⟩, by simp only [size]; omega⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        simp only [size] at h4
        exact ⟨(U.size, S.size), by rw [mem_antidiagonal]; omega, U, hU.2 ⟨h1, rfl⟩, S,
          hS.2 ⟨h3, rfl⟩, i, h2, rfl⟩

lemma sum_D_succ {R : Type*} [CommRing R] (n : ℕ) (w : Tree → R) :
    ∑ T ∈ D (n + 1), w T = ∑ p ∈ antidiagonal n, ∑ L ∈ D p.1, ∑ S ∈ D p.2,
      ∑ b : Bool, if S.label = some b then 0 else w (node L b S) := by
  rw [D, sum_biUnion, sum_attach (antidiagonal n) fun p => ∑ T ∈ (D p.1 ×ˢ D p.2).biUnion
    fun q => (univ.filter fun b => q.2.label ≠ some b).image fun b => node q.1 b q.2, w T]
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_biUnion, sum_product]
    · refine sum_congr rfl fun U _ => sum_congr rfl fun S _ => ?_
      rw [sum_image, sum_filter]
      · exact sum_congr rfl fun b _ => by by_cases h : S.label = some b <;> simp [h]
      · intro i _ j _ h
        exact (Tree.node.inj h).2.1
    · intro q _ q' _ hne
      rw [Function.onFun, disjoint_left]
      intro T h1 h2
      obtain ⟨i, -, rfl⟩ := mem_image.1 h1
      obtain ⟨j, -, h⟩ := mem_image.1 h2
      obtain ⟨e1, -, e2⟩ := Tree.node.inj h
      exact hne (Prod.ext e1.symm e2.symm)
  · intro p _ p' _ hne
    rw [Function.onFun, disjoint_left]
    intro T h1 h2
    simp only [mem_biUnion, mem_product, mem_image, Prod.exists] at h1 h2
    obtain ⟨U, S, ⟨hU, hS⟩, i, -, rfl⟩ := h1
    obtain ⟨U', S', ⟨hU', hS'⟩, j, -, h⟩ := h2
    obtain ⟨rfl, -, rfl⟩ := Tree.node.inj h
    refine hne (Subtype.ext (Prod.ext ?_ ?_))
    · rw [← (mem_D.1 hU).2, ← (mem_D.1 hU').2]
    · rw [← (mem_D.1 hS).2, ← (mem_D.1 hS').2]

/-! ### Generating functions -/

section gf
variable {R : Type*} [CommRing R]

/-- Generating function of the weights `w` of the di-sk trees by the number of nodes. -/
noncomputable def gf (w : Tree → R) : PowerSeries R := PowerSeries.mk fun n => ∑ T ∈ D n, w T

/-- The part of `gf w` that comes from the trees whose root has the label `b`. -/
noncomputable def gfr (b : Bool) (w : Tree → R) : PowerSeries R :=
  gf fun T => if T.label = some b then w T else 0

/-- Generating function of the weights of pairs of di-sk trees. -/
noncomputable def conv (f : Tree → Tree → R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ p ∈ antidiagonal n, ∑ L ∈ D p.1, ∑ S ∈ D p.2, f L S

lemma gf_mul_gf (u v : Tree → R) : gf u * gf v = conv fun L S => u L * v S := by
  ext n
  rw [coeff_mul]
  simp only [gf, conv, coeff_mk]
  exact sum_congr rfl fun p _ => sum_mul_sum _ _ _ _

lemma conv_add (f g : Tree → Tree → R) : conv f + conv g = conv fun L S => f L S + g L S := by
  ext n; simp [conv, sum_add_distrib]

lemma gf_add (v w : Tree → R) : gf v + gf w = gf (fun T => v T + w T) := by
  ext n; simp [gf, sum_add_distrib]

lemma gf_sub (v w : Tree → R) : gf v - gf w = gf (fun T => v T - w T) := by
  ext n; simp [gf, sum_sub_distrib]

lemma C_mul_gf (c : R) (w : Tree → R) : C c * gf w = gf (fun T => c * w T) := by
  ext n; simp [gf, mul_sum]

lemma gf_nil : gf (fun T => if T.label = none then (1 : R) else 0) = 1 := by
  ext n
  cases n with
  | zero => simp [gf, D, -sum_boole]
  | succ n => simp [gf, sum_D_succ, coeff_one, -sum_boole]

lemma gf_split (w : Tree → R) : gf w = C (w nil) + gfr true w + gfr false w := by
  have h : C (w nil) = gf (fun T => w nil * if T.label = none then (1 : R) else 0) := by
    rw [← C_mul_gf, gf_nil, mul_one]
  rw [h, gfr, gfr, gf_add, gf_add]
  congr 1
  funext T
  rcases hT : T.label with _ | b
  · simp [eq_nil_of_label hT]
  · cases b <;> simp

/-- Decomposition of a tree at the root. -/
lemma gfr_eq (b : Bool) (w : Tree → R) :
    gfr b w = X * conv fun L S => if S.label = some b then 0 else w (node L b S) := by
  ext n
  cases n with
  | zero => simp [gfr, gf, D]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [gfr, gf, conv, coeff_mk, sum_D_succ]
    refine sum_congr rfl fun p _ => sum_congr rfl fun L _ => sum_congr rfl fun S _ => ?_
    cases b <;> simp

/-- Trees without a `⊖`-node. -/
noncomputable def A (s : R) : PowerSeries R := gf fun T => if T.omi = 0 then s ^ T.size else 0

lemma A_eq (s : R) : A s = 1 + C s * X * A s := by
  have h1 : gfr true (fun T => if T.omi = 0 then s ^ T.size else 0) = X * (C s * A s) := by
    rw [gfr_eq, ← mul_one (C s * A s), ← gf_nil, A, C_mul_gf, gf_mul_gf]
    congr 2
    funext L S
    rcases hS : S.label with _ | b
    · obtain rfl := eq_nil_of_label hS
      by_cases hL : L.omi = 0 <;> simp [hL, omi_node, size, pow_succ, mul_comm]
    · cases b
      · simp [omi_node, omi_of_label hS]
      · simp
  have h2 : gfr false (fun T => if T.omi = 0 then s ^ T.size else 0) = 0 := by
    rw [gfr_eq]
    convert mul_zero X
    ext n; simp [conv, omi_node]
  conv_lhs => rw [A, gf_split, h1, h2]
  simp; ring

/-- Joint generating function of `omi` and two further statistics. -/
noncomputable def J (f g : Tree → ℕ) (t x y : R) : PowerSeries R :=
  gf fun T => t ^ T.omi * x ^ f T * y ^ g T
/-- The part of `J` with the root label `b`. -/
noncomputable def Jr (b : Bool) (f g : Tree → ℕ) (t x y : R) : PowerSeries R :=
  gfr b fun T => t ^ T.omi * x ^ f T * y ^ g T

lemma J_split {f g : Tree → ℕ} (hf : f nil = 0) (hg : g nil = 0) (t x y : R) :
    J f g t x y = 1 + Jr true f g t x y + Jr false f g t x y := by
  rw [J, gf_split]; simp [Jr, hf, hg]

/-- Removing the trees without a `⊖`-node. -/
lemma J_sub_A {f g : Tree → ℕ} (hf : ∀ T : Tree, T.omi = 0 → f T = T.size)
    (hg : ∀ T : Tree, T.omi = 0 → g T = T.size) (t x y : R) :
    J f g t x y - A (x * y) =
      gf fun T => if T.omi = 0 then 0 else t ^ T.omi * x ^ f T * y ^ g T := by
  rw [J, A, gf_sub]
  congr 1
  funext T
  by_cases h : T.omi = 0
  · simp [h, hf T h, hg T h, mul_pow]
  · simp [h]

lemma Jr_sub_A {f g : Tree → ℕ} (hf : ∀ T : Tree, T.omi = 0 → f T = T.size)
    (hg : ∀ T : Tree, T.omi = 0 → g T = T.size) (t x y : R) :
    Jr true f g t x y - (A (x * y) - 1) =
      gf fun T => if T.label = some true ∧ T.omi ≠ 0 then t ^ T.omi * x ^ f T * y ^ g T else 0 := by
  rw [Jr, gfr, A, ← gf_nil, gf_sub, gf_sub]
  congr 1
  funext T
  rcases hT : T.label with _ | b
  · simp [eq_nil_of_label hT]
  · cases b
    · simp [omi_of_label hT]
    · by_cases h : T.omi = 0
      · simp [h, hf T h, hg T h, mul_pow]
      · simp [h]

end gf

end DiskTree
