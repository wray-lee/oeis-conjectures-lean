import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# β(0,1)-trees

A β(0,1)-tree is a rooted plane tree with nonnegative integer labels such that leaves have
label `0`, the label of a non-root node exceeds the sum of the labels of its children by at most
one, and the label of the root is one more than the sum of the labels of its children (it is `0`
if the root is the only node).  The label of the root is determined by the other labels, so it is
not stored.
-/

namespace BetaTree

open Finset PowerSeries

/-- Plane trees whose non-root nodes carry labels.  `node U i S` is the tree `U` with a new last
child of the root; this child has the label `i` and carries the subtree `S`. -/
inductive Tree
  | nil : Tree
  | node (U : Tree) (i : ℕ) (S : Tree) : Tree
  deriving DecidableEq

namespace Tree

/-- Sum of the labels of the children of the root. -/
def childSum : Tree → ℕ
  | nil => 0
  | node U i _ => U.childSum + i

/-- The label of the root. -/
def root : Tree → ℕ
  | nil => 0
  | node U i _ => U.childSum + i + 1

/-- The label conditions.  Note that `S.root = 0` if `S` is a single node, and that `S.root` is
one more than the sum of the labels of the children otherwise. -/
def IsBeta : Tree → Prop
  | nil => True
  | node U i S => U.IsBeta ∧ i ≤ S.root ∧ S.IsBeta

/-- Number of edges. -/
def edges : Tree → ℕ
  | nil => 0
  | node U _ S => U.edges + S.edges + 1

/-- Number of nodes. -/
def nodes (T : Tree) : ℕ := T.edges + 1

/-- Number of children of the root. -/
def sub : Tree → ℕ
  | nil => 0
  | node U _ _ => U.sub + 1

/-- Number of zeros on the rightmost path (`0` for the single node). -/
def rzero : Tree → ℕ
  | nil => 0
  | node _ i S => (if i = 0 then 1 else 0) + S.rzero

/-- Number of moderate nodes on the rightmost path (`0` for the single node).  A node is moderate
if its label does not exceed the sum of the labels of its children.  The root is not moderate. -/
def rmod : Tree → ℕ
  | nil => 0
  | node _ i S => (if i ≤ S.childSum then 1 else 0) + S.rmod

end Tree

open Tree

/-- The β(0,1)-trees with `n` edges. -/
def B : ℕ → Finset Tree
  | 0 => {nil}
  | n + 1 => (antidiagonal n).attach.biUnion fun p =>
      (B p.1.1 ×ˢ B p.1.2).biUnion fun q =>
        (range (q.2.root + 1)).image fun i => node q.1 i q.2
  decreasing_by
    · have := mem_antidiagonal.1 p.2; omega
    · have := mem_antidiagonal.1 p.2; omega

lemma mem_B_succ {n : ℕ} {T : Tree} : T ∈ B (n + 1) ↔
    ∃ p ∈ antidiagonal n, ∃ U ∈ B p.1, ∃ S ∈ B p.2, ∃ i ≤ S.root, T = node U i S := by
  rw [B]
  simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, mem_product, mem_image,
    mem_range, Prod.exists, Nat.lt_succ_iff]
  constructor
  · rintro ⟨a, b, h, U, S, ⟨hU, hS⟩, i, hi, rfl⟩
    exact ⟨a, b, h, U, hU, S, hS, i, hi, rfl⟩
  · rintro ⟨a, b, h, U, hU, S, hS, i, hi, rfl⟩
    exact ⟨a, b, h, U, S, ⟨hU, hS⟩, i, hi, rfl⟩

lemma mem_B {n : ℕ} {T : Tree} : T ∈ B n ↔ T.IsBeta ∧ T.edges = n := by
  induction T generalizing n with
  | nil =>
    cases n with
    | zero => simp [B, IsBeta, edges]
    | succ n => simp [mem_B_succ, edges]
  | node U i S hU hS =>
    cases n with
    | zero => simp [B, edges]
    | succ n =>
      rw [mem_B_succ]
      constructor
      · rintro ⟨p, hp, U', hU', S', hS', i', hi, h⟩
        obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj h
        have h1 := hU.1 hU'
        have h2 := hS.1 hS'
        rw [mem_antidiagonal] at hp
        exact ⟨⟨h1.1, hi, h2.1⟩, by simp only [edges]; omega⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        simp only [edges] at h4
        exact ⟨(U.edges, S.edges), by rw [mem_antidiagonal]; omega, U, hU.2 ⟨h1, rfl⟩, S,
          hS.2 ⟨h3, rfl⟩, i, h2, rfl⟩

lemma sum_B_succ {R : Type*} [CommRing R] (n : ℕ) (w : Tree → R) :
    ∑ T ∈ B (n + 1), w T = ∑ p ∈ antidiagonal n, ∑ U ∈ B p.1, ∑ S ∈ B p.2,
      ∑ i ∈ range (S.root + 1), w (node U i S) := by
  rw [B, sum_biUnion, sum_attach (antidiagonal n) fun p => ∑ T ∈ (B p.1 ×ˢ B p.2).biUnion
    fun q => (range (q.2.root + 1)).image fun i => node q.1 i q.2, w T]
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_biUnion, sum_product]
    · refine sum_congr rfl fun U _ => sum_congr rfl fun S _ => ?_
      rw [sum_image]
      intro i _ j _ h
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
    · rw [← (mem_B.1 hU).2, ← (mem_B.1 hU').2]
    · rw [← (mem_B.1 hS).2, ← (mem_B.1 hS').2]

/-! ### Generating functions -/

section gf
variable {R : Type*} [CommRing R]

/-- Generating function of the weights `w` of the β(0,1)-trees by the number of edges. -/
noncomputable def gf (w : Tree → R) : PowerSeries R := PowerSeries.mk fun n => ∑ T ∈ B n, w T

lemma gf_add (v w : Tree → R) : gf (fun T => v T + w T) = gf v + gf w := by
  ext n; simp [gf, sum_add_distrib]

lemma gf_sub (v w : Tree → R) : gf (fun T => v T - w T) = gf v - gf w := by
  ext n; simp [gf, sum_sub_distrib]

lemma gf_mul_left (c : R) (w : Tree → R) : gf (fun T => c * w T) = C c * gf w := by
  ext n; simp [gf, mul_sum]

lemma constantCoeff_gf (w : Tree → R) : constantCoeff (gf w) = w nil := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [gf, B]

/-- Decomposition of a tree at the last child of the root. -/
lemma gf_node (w u : Tree → R) (v : ℕ → Tree → R)
    (h : ∀ U i S, w (node U i S) = u U * v i S) :
    gf w = C (w nil) + X * (gf u * gf fun S => ∑ i ∈ range (S.root + 1), v i S) := by
  ext n
  cases n with
  | zero => simp [gf, B]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul]
    simp only [gf, coeff_mk, sum_B_succ, h]
    rw [coeff_C, if_neg (Nat.succ_ne_zero n), zero_add]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul_sum]
    exact sum_congr rfl fun U _ => sum_congr rfl fun S _ => (mul_sum _ _ _).symm

lemma map_gf {R' : Type*} [CommRing R'] (e : R →+* R') (w : Tree → R) :
    PowerSeries.map e (gf w) = gf fun T => e (w T) := by
  ext n; simp [gf]

/-- `rmod` and `root`. -/
noncomputable def H (x z : R) : PowerSeries R := gf fun T => x ^ T.rmod * z ^ T.root
/-- `root` and `rzero`. -/
noncomputable def F (x y : R) : PowerSeries R := gf fun T => x ^ T.root * y ^ T.rzero
/-- `rmod` and `sub`. -/
noncomputable def G (x y : R) : PowerSeries R := gf fun T => x ^ T.rmod * y ^ T.sub

lemma gf_childSum (z : R) :
    C z * gf (fun T => z ^ T.childSum) = H 1 z + C z - 1 := by
  rw [← gf_mul_left, H]
  ext n
  cases n with
  | zero => simp [gf, B, childSum, root]
  | succ n =>
    have h1 : coeff (n + 1) (1 : PowerSeries R) = 0 := by simp [coeff_one]
    rw [map_sub, map_add, coeff_C, if_neg (Nat.succ_ne_zero n), h1, add_zero, sub_zero]
    simp only [gf, coeff_mk, sum_B_succ]
    refine sum_congr rfl fun p _ => sum_congr rfl fun U _ => sum_congr rfl fun S _ =>
      sum_congr rfl fun i _ => ?_
    simp only [childSum, root]; ring

/-- The equation for `rmod` and `root`. -/
lemma H_eq (x z : R) :
    C (z - 1) * (H x z - 1) = X * (H 1 z + C z - 1) *
      (C x * (H x z - H x 1) + C (z - 1) * (H x z + C (x - 1))) := by
  have h1 : H x z = 1 + X * (C z * gf (fun T => z ^ T.childSum) *
      gf fun S => ∑ i ∈ range (S.root + 1),
        x ^ ((if i ≤ S.childSum then 1 else 0) + S.rmod) * z ^ i) := by
    rw [← gf_mul_left, H, gf_node (u := fun T => z * z ^ T.childSum)
      (v := fun i S => x ^ ((if i ≤ S.childSum then 1 else 0) + S.rmod) * z ^ i)]
    · simp [rmod, root]
    · intro U i S; simp only [rmod, root]; ring
  have h2 : C (z - 1) * gf (fun S => ∑ i ∈ range (S.root + 1),
        x ^ ((if i ≤ S.childSum then 1 else 0) + S.rmod) * z ^ i) =
      C x * (H x z - H x 1) + C (z - 1) * (H x z + C (x - 1)) := by
    rw [mul_add, ← map_mul, H, H, ← gf_sub, ← gf_mul_left, ← gf_mul_left, ← gf_mul_left,
      ← add_assoc, ← gf_add]
    ext n
    cases n with
    | zero => simp [gf, B, childSum, root, rmod]; ring
    | succ n =>
      rw [map_add, coeff_C, if_neg (Nat.succ_ne_zero n), add_zero]
      simp only [gf, coeff_mk]
      refine sum_congr rfl fun T hT => ?_
      cases T with
      | nil => exact absurd (mem_B.1 hT).2 (by simp [edges])
      | node U j S =>
        have hr : (node U j S).root = (node U j S).childSum + 1 := rfl
        rw [hr]
        generalize (node U j S).childSum = r
        generalize (node U j S).rmod = m
        rw [sum_range_succ, if_neg (by omega), sum_congr rfl (g := fun i => x ^ (1 + m) * z ^ i)
          (fun i hi => by rw [if_pos (by rw [mem_range] at hi; omega)]), ← mul_sum]
        have := mul_geom_sum z (r + 1)
        linear_combination x ^ (1 + m) * this
  conv_lhs => rw [h1]
  rw [← gf_childSum, ← h2]; ring

/-- The equation for `root` and `rzero`. -/
lemma F_eq (x y : R) :
    C (x - 1) * (F x y - 1) = X * (H 1 x + C x - 1) *
      (C ((x - 1) * y) * F 1 y + C x * (F x y - F 1 y)) := by
  have h1 : F x y = 1 + X * (C x * gf (fun T => x ^ T.childSum) *
      gf fun S => ∑ i ∈ range (S.root + 1),
        x ^ i * y ^ ((if i = 0 then 1 else 0) + S.rzero)) := by
    rw [← gf_mul_left, F, gf_node (u := fun T => x * x ^ T.childSum)
      (v := fun i S => x ^ i * y ^ ((if i = 0 then 1 else 0) + S.rzero))]
    · simp [rzero, root]
    · intro U i S; simp only [rzero, root]; ring
  have h2 : C (x - 1) * gf (fun S => ∑ i ∈ range (S.root + 1),
        x ^ i * y ^ ((if i = 0 then 1 else 0) + S.rzero)) =
      C ((x - 1) * y) * F 1 y + C x * (F x y - F 1 y) := by
    rw [F, F, ← gf_sub, ← gf_mul_left, ← gf_mul_left, ← gf_mul_left, ← gf_add]
    congr 1
    funext T
    generalize T.root = r
    generalize T.rzero = m
    rw [sum_range_succ', sum_congr rfl (g := fun i => (x * y ^ m) * x ^ i)
      (fun i _ => by rw [if_neg (by omega)]; ring), ← mul_sum]
    have := mul_geom_sum x r
    simp only [if_true, one_pow]
    linear_combination x * y ^ m * this
  conv_lhs => rw [h1]
  rw [← gf_childSum, ← h2]; ring

/-- The equation for `rmod` and `sub`. -/
lemma G_eq (x y : R) : H 1 1 * (G x y - 1) = C y * G 1 y * (H x 1 - 1) := by
  have h : ∀ y : R, G x y = 1 + X * (C y * G 1 y *
      gf fun S => ∑ i ∈ range (S.root + 1),
        x ^ ((if i ≤ S.childSum then 1 else 0) + S.rmod)) := by
    intro y
    rw [G, G, ← gf_mul_left, gf_node (u := fun T => y * (1 ^ T.rmod * y ^ T.sub))
      (v := fun i S => x ^ ((if i ≤ S.childSum then 1 else 0) + S.rmod))]
    · simp [rmod, sub]
    · intro U i S; simp only [rmod, sub, one_pow]; ring
  have h1 : ∀ x : R, H x 1 = G x 1 := fun x => by simp [H, G]
  rw [h1, h1, h y, h 1]
  simp only [map_one]; ring

end gf

/-! ### Two lemmas on power series -/

lemma exists_order {R : Type*} [CommRing R] {f : PowerSeries R} (hf : f ≠ 0) :
    ∃ k g, f = X ^ k * g ∧ coeff k f = constantCoeff g ∧ constantCoeff g ≠ 0 := by
  classical
  have h : ∃ n, coeff n f ≠ 0 := by
    by_contra h
    exact hf (PowerSeries.ext fun n => by simpa using not_exists.1 h n)
  obtain ⟨g, hg⟩ := X_pow_dvd_iff.2 fun m (hm : m < Nat.find h) => not_not.1 (Nat.find_min h hm)
  have h1 : coeff (Nat.find h) f = constantCoeff g := by
    generalize Nat.find h = k at hg
    rw [hg, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  exact ⟨_, g, hg, h1, h1 ▸ Nat.find_spec h⟩

/-- The coefficient ring `ℤ[c][o]`. -/
abbrev P := Polynomial (Polynomial ℤ)
/-- The outer variable. -/
noncomputable abbrev o : P := Polynomial.X
/-- The inner variable. -/
noncomputable abbrev c : P := Polynomial.C Polynomial.X

/-- The substitution `o = 1`. -/
noncomputable def e : P →+* P := Polynomial.C.comp (Polynomial.evalRingHom 1)

@[simp] lemma e_o : e o = 1 := by simp [e]
@[simp] lemma e_c : e c = c := by simp [e]

lemma o_ne : o - 1 ≠ 0 := by
  have := Polynomial.X_sub_C_ne_zero (1 : Polynomial ℤ)
  simpa using this

lemma c_ne : c * (c - 1) ≠ 0 := by
  have h1 : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have : c * (c - 1) = Polynomial.C (Polynomial.X * (Polynomial.X - 1) : Polynomial ℤ) := by simp
  rw [this]
  exact fun h => mul_ne_zero h1 h2 (Polynomial.C_eq_zero.1 h)

/-- `root` and `rmod` are equidistributed. -/
theorem root_rmod : H (1 : P) c = H c 1 := by
  by_contra hne
  have hδ : H (1 : P) c - H c 1 ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨k, g, hg, hk, h0⟩ := exists_order hδ
  have q1 := H_eq (1 : P) c
  have q2 := H_eq (1 : P) o
  have q3 := H_eq c o
  simp only [sub_self, map_zero, add_zero, map_one, one_mul, map_sub] at q1 q2 q3
  -- the two kernels
  set K : PowerSeries P := C o - 1 - X * (H 1 o + C o - 1) * (C c + C o - 1) with hK
  have main : X ^ (k + 1) * ((H 1 o + C o - 1) * C c * g *
      (C c - 1 - X * (H 1 c + C c - 1) * (C c + C o - 1))) =
      K * (H c o * (C c - 1 - X * (H 1 c + C c - 1) * (C c + C o - 1)) -
        (C c - 1 + X * (H 1 c + C c - 1) * ((C c - 1) * (C o - 1) - C o * H 1 o))) := by
    have hg' : X ^ (k + 1) * g = X * (H (1 : P) c - H c 1) := by rw [hg]; ring
    rw [hK]
    linear_combination ((H (1 : P) o + C o - 1) * C c *
      (C c - 1 - X * (H 1 c + C c - 1) * (C c + C o - 1))) * hg'
      - (C c - 1 - X * (H 1 c + C c - 1) * (C c + C o - 1)) * q3
      + X * (C c + C o - 1) * (H (1 : P) o + C o - 1) * q1
      - X * (C c + C o - 1) * (H (1 : P) c + C c - 1) * q2
  have hKX : ¬ (X : PowerSeries P) ∣ K := by
    rw [X_dvd_iff, hK]
    simpa using o_ne
  obtain ⟨Q, hQ⟩ := X_prime.pow_dvd_of_dvd_mul_left (k + 1) hKX (Dvd.intro _ main)
  rw [hQ] at main
  have m2 : (H 1 o + C o - 1) * C c * g *
      (C c - 1 - X * (H 1 c + C c - 1) * (C c + C o - 1)) = K * Q := by
    refine mul_left_cancel₀ (pow_ne_zero (k + 1) (X_ne_zero (R := P))) ?_
    rw [main]; ring
  have m3 := congrArg (fun f => e (constantCoeff f)) m2
  have hcg : e (constantCoeff g) = constantCoeff g := by
    rw [← hk, ← coeff_map, map_sub, H, H, map_gf, map_gf]
    simp
  have hc : constantCoeff (H (1 : P) o) = 1 := by simp [H, constantCoeff_gf, rmod, root]
  simp only [hK, map_mul, map_sub, map_add, hc, constantCoeff_C, constantCoeff_X, map_one, e_o,
    e_c, hcg, zero_mul, sub_zero, map_zero, sub_self, add_sub_cancel_left, one_mul] at m3
  have : c * (c - 1) * constantCoeff g = 0 := by rw [← m3]; ring
  exact (mul_ne_zero c_ne h0) this

end BetaTree
