import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum

/-!
# Shelf polynomials: counterexamples to a conjecture on connected idempotent shelves

M. Elhamdadi, N. Fernando and M. Goonewardena (Classification of Connected Shelves,
arXiv:2301.12286, Section 5) conjectured that a connected idempotent shelf `S` has shelf
polynomial `P(S) = |S| s t`. Here a shelf is right distributive, `r(x) = #{y | x*y = x}`,
`c(x) = #{y | y*x = y}`, and `P(S) = sum_x t^(r x) s^(c x)` with `t = X 0`, `s = X 1` in
`MvPolynomial (Fin 2) Nat`. `IsConnected` also allows zero right multiplications; for idempotent
shelves this agrees with the source because `x * x = x`.

Main results:
- `counterexamples_ge6_ne7`: for every `n >= 6` with `n != 7` there is a connected idempotent
  shelf on `Fin n` with `P != n s t`; the exact polynomials are `wedgeE_fin_poly` and
  `wedgeS9_fin_poly`.
- `conjectureC2_false`: the conjecture is false.
- `rack_counterexample`: a connected quandle of order 6 with `P = 6 t^2 s^2`.
- `lemma14`: the conjecture holds when every row is injective (Latin case).
- `lemma15_const`: for connected quandles `r` and `c` are constant.
- `r_powOpE`: `r` is unbounded on connected idempotent shelves.
-/

namespace ShelfPoly

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The right translation by a: R a x = x * a. -/
def R (op : α → α → α) (a : α) : α → α := fun x => op x a

/-- Right distributivity, the shelf axiom: (x*y)*z = (x*z)*(y*z). -/
def IsShelf (op : α → α → α) : Prop := ∀ x y z, op (op x y) z = op (op x z) (op y z)

/-- Idempotence: x*x = x for all x (a spindle in the paper). -/
def IsIdempotent (op : α → α → α) : Prop := ∀ x, op x x = x

/-- Reachability from x to y by finitely many right multiplications
(zero steps allowed). -/
def Reach (op : α → α → α) (x y : α) : Prop :=
  Relation.TransGen (fun a b => ∃ c, op a c = b) x y ∨ x = y

/-- Connectedness as in the paper: every element is reached from every
element by finitely many right multiplications. The zero-step case is
included, which weakens the statement; the counterexamples use at least
one step, cf. twoStep_of_twoStep. -/
def IsConnected (op : α → α → α) : Prop := ∀ x y, Reach op x y

/-- At most two right multiplications from x to y (the form in which
the seeds below are connected; diameter at most 2). -/
def TwoStep (op : α → α → α) (x y : α) : Prop :=
  (∃ a, op x a = y) ∨ (∃ a b, op (op x a) b = y)

/-- r(x) = #{y | x*y = x}: the number of occurrences of x in row x. -/
noncomputable def rcount (op : α → α → α) (x : α) : ℕ :=
  (Finset.univ.filter (fun y => op x y = x)).card

/-- c(x) = #{y | y*x = y}: the number of entries in column x equal to
their row index. -/
noncomputable def ccount (op : α → α → α) (x : α) : ℕ :=
  (Finset.univ.filter (fun y => op y x = y)).card

/-- The shelf polynomial P(S) = sum_x t^(r(x)) s^(c(x)), where t = X 0
carries the exponent r(x) and s = X 1 carries the exponent c(x). -/
noncomputable def shelfPoly (op : α → α → α) : MvPolynomial (Fin 2) ℕ :=
  ∑ x : α, (MvPolynomial.X 0) ^ (rcount op x) * (MvPolynomial.X 1) ^ (ccount op x)

/-- Conjecture C2: a connected idempotent shelf has P(S) = |S| * s * t. -/
def ConjectureC2 (op : α → α → α) : Prop :=
  IsShelf op → IsConnected op → IsIdempotent op →
  shelfPoly op = (Fintype.card α : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1

/-- t, the variable-0 generator (exponent r). -/
noncomputable def tt : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0

/-- s, the variable-1 generator (exponent c). -/
noncomputable def ss : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 1

theorem twoStep_of_twoStep {op : α → α → α} {x y : α} (h : TwoStep op x y) : Reach op x y := by
  rcases h with ⟨a, ha⟩ | ⟨a, b, hab⟩
  · exact Or.inl (Relation.TransGen.single ⟨a, ha⟩)
  · exact Or.inl ((Relation.TransGen.single ⟨a, rfl⟩).trans (Relation.TransGen.single ⟨b, hab⟩))

theorem isConnected_of_twoStep {op : α → α → α} (h : ∀ x y, TwoStep op x y) : IsConnected op :=
  fun x y => twoStep_of_twoStep (h x y)

/-- Cardinality transport for filters along an equivalence. -/
theorem card_filter_equiv {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (h : ∀ x, p x ↔ q (e x)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  have he : Finset.univ.filter p = (Finset.univ.filter q).map e.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx; exact ⟨e x, (h x).mp hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have hy2 : q (e (e.symm y)) := by simpa using hy
      exact (h (e.symm y)).mpr hy2
  rw [he, Finset.card_map]

/-- Transport of an operation along an equivalence e : α ≃ β. -/
def transport (op : β → β → β) (e : α ≃ β) : α → α → α := fun x y => e.symm (op (e x) (e y))

theorem isShelf_transport {β : Type*} [DecidableEq β] {op : β → β → β} (h : IsShelf op)
    (e : α ≃ β) : IsShelf (transport op e) := by
  intro x y z
  have h1 := h (e x) (e y) (e z)
  simp only [transport, Equiv.apply_symm_apply] at h1 ⊢
  simpa using congrArg e.symm h1

theorem isIdempotent_transport {β : Type*} [DecidableEq β] {op : β → β → β} (h : IsIdempotent op)
    (e : α ≃ β) : IsIdempotent (transport op e) := by
  intro x
  have h1 := h (e x)
  simp only [transport, Equiv.apply_symm_apply]
  simpa using congrArg e.symm h1

theorem isConnected_transport {β : Type*} [DecidableEq β] {op : β → β → β} (h : IsConnected op)
    (e : α ≃ β) : IsConnected (transport op e) := by
  intro x y
  rcases h (e x) (e y) with hxy | hxy
  · left
    have key : ∀ {u v : β}, Relation.TransGen (fun a b => ∃ c, op a c = b) u v →
        Relation.TransGen (fun a b => ∃ c, transport op e a c = b) (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | single hab => obtain ⟨c, hc⟩ := hab; exact Relation.TransGen.single ⟨e.symm c, by simp [transport, hc]⟩
      | tail _ hab ih =>
        obtain ⟨c, hc⟩ := hab
        exact ih.trans (Relation.TransGen.single ⟨e.symm c, by simp [transport, hc]⟩)
    have := key hxy
    simpa using this
  · right; simpa using congrArg e.symm hxy

theorem rcount_transport {β : Type*} [Fintype β] [DecidableEq β] {op : β → β → β}
    (e : α ≃ β) (x : α) : rcount (transport op e) x = rcount op (e x) := by
  unfold rcount
  apply card_filter_equiv e
  intro y
  constructor
  · intro h
    unfold transport at h
    have h2 : op (e x) (e y) = e x := by
      have := congrArg e h
      simpa using this
    exact h2
  · intro h
    unfold transport
    rw [h]
    simp

theorem ccount_transport {β : Type*} [Fintype β] [DecidableEq β] {op : β → β → β}
    (e : α ≃ β) (x : α) : ccount (transport op e) x = ccount op (e x) := by
  unfold ccount
  apply card_filter_equiv e
  intro y
  constructor
  · intro h
    unfold transport at h
    have h2 : op (e y) (e x) = e y := by
      have hcc := congrArg e h
      simpa using hcc
    exact h2
  · intro h
    unfold transport
    rw [h]
    simp
theorem shelfPoly_transport {β : Type*} [Fintype β] [DecidableEq β] {op : β → β → β}
    (e : α ≃ β) : shelfPoly (transport op e) = shelfPoly op := by
  unfold shelfPoly
  simp only [rcount_transport, ccount_transport]
  have hsum := Equiv.sum_comp e (fun b : β => (MvPolynomial.X (0 : Fin 2)) ^ (rcount op b) * (MvPolynomial.X (1 : Fin 2)) ^ (ccount op b) : β → MvPolynomial (Fin 2) ℕ)
  exact hsum

/-- Helper: a filter whose predicate holds exactly at x has card 1. -/
theorem card_filter_eq_one {p : α → Prop} [DecidablePred p] {x : α}
    (h : ∀ y, p y ↔ y = x) : (Finset.univ.filter p).card = 1 := by
  have hset : Finset.univ.filter p = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact h y
  rw [hset, Finset.card_singleton]

/-- Lemma 14 (Latin + idempotent): every row a permutation implies
r(x) = c(x) = 1 for all x, hence P(S) = |S| s t. No connectivity needed. -/
theorem lemma14 {op : α → α → α} (hidem : IsIdempotent op)
    (hrow : ∀ x, Function.Injective (fun y => op x y)) :
    shelfPoly op = (Fintype.card α : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hr : ∀ x, rcount op x = 1 := by
    intro x
    unfold rcount
    apply card_filter_eq_one
    intro y
    constructor
    · intro hy
      have hinj := hrow x
      have hxy : op x y = op x x := by rw [hy, hidem x]
      exact hinj hxy
    · intro hy; rw [hy, hidem x]
  have hc : ∀ x, ccount op x = 1 := by
    intro x
    unfold ccount
    apply card_filter_eq_one
    intro y
    constructor
    · intro hy
      have hinj := hrow y
      have hxy : op y x = op y y := by rw [hy, hidem y]
      exact (hinj hxy).symm
    · intro hy; rw [hy]; exact hidem x
  unfold shelfPoly
  rw [Finset.sum_congr rfl (fun x _ => by rw [hr x, hc x])]
  simp [Finset.sum_const, Finset.card_univ]
  ring

/-- r is invariant under right multiplication in a rack: r(x*b) = r(x).
Writing y = y' * b and using distributivity (x*y')*b = (x*b)*(y'*b),
injectivity of R_b identifies the two fixed-point sets. -/
theorem rcount_rack_invariant {op : α → α → α} (hshelf : IsShelf op)
    (hbij : ∀ a, Function.Bijective (R op a)) (x b : α) :
    rcount op (op x b) = rcount op x := by
  have hinj : ∀ a, Function.Injective (R op a) := fun a => (hbij a).injective
  set e : α ≃ α := Equiv.ofBijective (R op b) (hbij b) with he
  have he_apply : ∀ z, e z = op z b := fun z => rfl
  unfold rcount
  have h1 : ∀ y, (op (op x b) y = op x b) ↔ (op x (e.symm y) = x) := by
    intro y
    have hy' : y = op (e.symm y) b := by
      rw [← he_apply (e.symm y)]
      simp [e]
    constructor
    · intro hy
      have hdist := hshelf x (e.symm y) b
      have hy2 : op (op x b) (op (e.symm y) b) = op x b := by rw [← hy']; exact hy
      rw [hy2] at hdist
      exact hinj b hdist
    · intro hy
      have hdist := hshelf x (e.symm y) b
      rw [hy] at hdist
      rw [hy']
      exact hdist.symm
  have hfin : (Finset.univ.filter (fun y => op (op x b) y = op x b)).card = (Finset.univ.filter (fun y => op x y = x)).card := by
    apply card_filter_equiv e.symm
    intro y
    exact h1 y
  exact hfin

/-- c is invariant under right multiplication in a rack: c(x*b) = c(x). -/
theorem ccount_rack_invariant {op : α → α → α} (hshelf : IsShelf op)
    (hbij : ∀ a, Function.Bijective (R op a)) (x b : α) :
    ccount op (op x b) = ccount op x := by
  have hinj : ∀ a, Function.Injective (R op a) := fun a => (hbij a).injective
  set e : α ≃ α := Equiv.ofBijective (R op b) (hbij b) with he
  have he_apply : ∀ z, e z = op z b := fun z => rfl
  unfold ccount
  have h1 : ∀ y, (op y (op x b) = y) ↔ (op (e.symm y) x = e.symm y) := by
    intro y
    have hy' : y = op (e.symm y) b := by
      rw [← he_apply (e.symm y)]
      simp [e]
    constructor
    · intro hy
      have hdist := hshelf (e.symm y) x b
      have hy2 : op (op (e.symm y) b) (op x b) = op (e.symm y) b := by rw [← hy']; exact hy
      rw [hy2] at hdist
      exact hinj b hdist
    · intro hy
      have hdist := hshelf (e.symm y) x b
      rw [hy] at hdist
      rw [hy']
      exact hdist.symm
  have hfin : (Finset.univ.filter (fun y => op y (op x b) = y)).card = (Finset.univ.filter (fun y => op y x = y)).card := by
    apply card_filter_equiv e.symm
    intro y
    exact h1 y
  exact hfin

theorem rcount_const_of_rack {op : α → α → α} (hshelf : IsShelf op)
    (hconn : IsConnected op) (hbij : ∀ a, Function.Bijective (R op a)) (x y : α) :
    rcount op y = rcount op x := by
  rcases hconn x y with hxy | rfl
  · induction hxy with
    | single hab => obtain ⟨c, hc⟩ := hab; rw [← hc]; exact rcount_rack_invariant hshelf hbij x c
    | tail _ hab ih =>
      obtain ⟨c, hc⟩ := hab
      rw [← hc, rcount_rack_invariant hshelf hbij _ c]
      exact ih
  · rfl

theorem ccount_const_of_rack {op : α → α → α} (hshelf : IsShelf op)
    (hconn : IsConnected op) (hbij : ∀ a, Function.Bijective (R op a)) (x y : α) :
    ccount op y = ccount op x := by
  rcases hconn x y with hxy | rfl
  · induction hxy with
    | single hab => obtain ⟨c, hc⟩ := hab; rw [← hc]; exact ccount_rack_invariant hshelf hbij x c
    | tail _ hab ih =>
      obtain ⟨c, hc⟩ := hab
      rw [← hc, ccount_rack_invariant hshelf hbij _ c]
      exact ih
  · rfl

/-- A connected shelf with bijective right translations has
P(S) = |S| * t^d * s^e with constant d = r(x0) and e = c(x0).
The values d and e need not be 1; see `rack_counterexample`. -/
theorem lemma15_const {op : α → α → α} (hshelf : IsShelf op) (hconn : IsConnected op)
    (hbij : ∀ a, Function.Bijective (R op a)) (x0 : α) :
    shelfPoly op = (Fintype.card α : MvPolynomial (Fin 2) ℕ) *
      (MvPolynomial.X 0) ^ (rcount op x0) * (MvPolynomial.X 1) ^ (ccount op x0) := by
  unfold shelfPoly
  rw [Finset.sum_congr rfl (fun x _ => by rw [rcount_const_of_rack hshelf hconn hbij x0 x, ccount_const_of_rack hshelf hconn hbij x0 x])]
  simp [Finset.sum_const, Finset.card_univ]
  ring

/-- Direct product of two shelves: componentwise operation. -/
def prodOp {β : Type*} (op1 : α → α → α) (op2 : β → β → β) : (α × β) → (α × β) → (α × β) :=
  fun p q => (op1 p.1 q.1, op2 p.2 q.2)

theorem isShelf_prod {β : Type*} {op1 : α → α → α} {op2 : β → β → β}
    (h1 : IsShelf op1) (h2 : IsShelf op2) : IsShelf (prodOp op1 op2) := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
  simp only [prodOp, Prod.mk.injEq]
  exact ⟨h1 x1 y1 z1, h2 x2 y2 z2⟩

theorem isIdempotent_prod {β : Type*} {op1 : α → α → α} {op2 : β → β → β}
    (h1 : IsIdempotent op1) (h2 : IsIdempotent op2) : IsIdempotent (prodOp op1 op2) := by
  rintro ⟨x1, x2⟩
  simp only [prodOp, Prod.mk.injEq]
  exact ⟨h1 x1, h2 x2⟩

/-- In a product, r multiplies. -/
theorem rcount_prod {β : Type*} [Fintype β] [DecidableEq β] {op1 : α → α → α} {op2 : β → β → β}
    (p : α × β) : rcount (prodOp op1 op2) p = rcount op1 p.1 * rcount op2 p.2 := by
  unfold rcount prodOp
  have he : (Finset.univ.filter (fun q : α × β => (op1 p.1 q.1, op2 p.2 q.2) = p)) =
      (Finset.univ.filter (fun a => op1 p.1 a = p.1)) ×ˢ (Finset.univ.filter (fun b => op2 p.2 b = p.2)) := by
    ext q
    simp [Prod.ext_iff]
  rw [he, Finset.card_product]

/-- In a product, c multiplies. -/
theorem ccount_prod {β : Type*} [Fintype β] [DecidableEq β] {op1 : α → α → α} {op2 : β → β → β}
    (p : α × β) : ccount (prodOp op1 op2) p = ccount op1 p.1 * ccount op2 p.2 := by
  unfold ccount prodOp
  have he : (Finset.univ.filter (fun q : α × β => (op1 q.1 p.1, op2 q.2 p.2) = q)) =
      (Finset.univ.filter (fun a => op1 a p.1 = a)) ×ˢ (Finset.univ.filter (fun b => op2 b p.2 = b)) := by
    ext q
    simp [Prod.ext_iff]
  rw [he, Finset.card_product]

/-- Reachability in a product from reachabilities in the factors.
Holding a coordinate fixed uses idempotence there. -/
theorem reach_prod_of_reach {β : Type*} {op1 : α → α → α} {op2 : β → β → β}
    (h1 : IsIdempotent op1) (h2 : IsIdempotent op2) {a1 b1 : α} {a2 b2 : β}
    (hr1 : Relation.TransGen (fun x y => ∃ c, op1 x c = y) a1 b1)
    (hr2 : Relation.TransGen (fun x y => ∃ c, op2 x c = y) a2 b2) :
    Relation.TransGen (fun x y => ∃ c, prodOp op1 op2 x c = y) (a1, a2) (b1, b2) := by
  have phase1 : ∀ {u v : α}, Relation.TransGen (fun x y => ∃ c, op1 x c = y) u v →
      Relation.TransGen (fun x y => ∃ c, prodOp op1 op2 x c = y) (u, a2) (v, a2) := by
    intro u v huv
    induction huv with
    | single hab =>
      obtain ⟨c, hc⟩ := hab
      exact Relation.TransGen.single ⟨(c, a2), by simp [prodOp, hc, h2 a2]⟩
    | tail _ hab ih =>
      obtain ⟨c, hc⟩ := hab
      exact ih.trans (Relation.TransGen.single ⟨(c, a2), by simp [prodOp, hc, h2 a2]⟩)
  have phase2 : ∀ {u v : β}, Relation.TransGen (fun x y => ∃ c, op2 x c = y) u v →
      Relation.TransGen (fun x y => ∃ c, prodOp op1 op2 x c = y) (b1, u) (b1, v) := by
    intro u v huv
    induction huv with
    | single hab =>
      obtain ⟨c, hc⟩ := hab
      exact Relation.TransGen.single ⟨(b1, c), by simp [prodOp, hc, h1 b1]⟩
    | tail _ hab ih =>
      obtain ⟨c, hc⟩ := hab
      exact ih.trans (Relation.TransGen.single ⟨(b1, c), by simp [prodOp, hc, h1 b1]⟩)
  exact (phase1 hr1).trans (phase2 hr2)

/-- A finite product of connected idempotent shelves is connected
(Lemma 3(iii)). -/
theorem isConnected_prod {β : Type*} [Fintype β] [DecidableEq β] {op1 : α → α → α} {op2 : β → β → β}
    (h1i : IsIdempotent op1) (h2i : IsIdempotent op2)
    (h1c : IsConnected op1) (h2c : IsConnected op2) :
    IsConnected (prodOp op1 op2) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩
  rcases h1c a1 b1 with hr1 | heq1 <;> rcases h2c a2 b2 with hr2 | heq2
  · exact Or.inl (reach_prod_of_reach h1i h2i hr1 hr2)
  · left
    subst heq2
    exact reach_prod_of_reach h1i h2i hr1 (Relation.TransGen.single ⟨_, h2i _⟩)
  · left
    subst heq1
    exact reach_prod_of_reach h1i h2i (Relation.TransGen.single ⟨_, h1i _⟩) hr2
  · right; rw [heq1, heq2]



/-- The order-6 seed shelf E (table by multiplication). -/
def opE (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 3
  | 0, 3 => 2
  | 0, 4 => 5
  | 0, 5 => 4
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 3
  | 1, 3 => 2
  | 1, 4 => 5
  | 1, 5 => 4
  | 2, 0 => 3
  | 2, 1 => 3
  | 2, 2 => 2
  | 2, 3 => 0
  | 2, 4 => 1
  | 2, 5 => 5
  | 3, 0 => 2
  | 3, 1 => 2
  | 3, 2 => 0
  | 3, 3 => 3
  | 3, 4 => 4
  | 3, 5 => 1
  | 4, 0 => 5
  | 4, 1 => 5
  | 4, 2 => 0
  | 4, 3 => 3
  | 4, 4 => 4
  | 4, 5 => 1
  | 5, 0 => 4
  | 5, 1 => 4
  | 5, 2 => 2
  | 5, 3 => 0
  | 5, 4 => 1
  | 5, 5 => 5
  | _, _ => 0

/-- The order-9 seed shelf S9 (table by multiplication). -/
def opS9 (x y : Fin 9) : Fin 9 :=
  match x.val, y.val with
  | 0, 0 => 0
  | 0, 1 => 2
  | 0, 2 => 2
  | 0, 3 => 5
  | 0, 4 => 6
  | 0, 5 => 3
  | 0, 6 => 4
  | 0, 7 => 8
  | 0, 8 => 7
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => 5
  | 1, 4 => 6
  | 1, 5 => 3
  | 1, 6 => 4
  | 1, 7 => 8
  | 1, 8 => 7
  | 2, 0 => 2
  | 2, 1 => 2
  | 2, 2 => 2
  | 2, 3 => 5
  | 2, 4 => 6
  | 2, 5 => 3
  | 2, 6 => 4
  | 2, 7 => 8
  | 2, 8 => 7
  | 3, 0 => 5
  | 3, 1 => 6
  | 3, 2 => 6
  | 3, 3 => 3
  | 3, 4 => 4
  | 3, 5 => 0
  | 3, 6 => 2
  | 3, 7 => 1
  | 3, 8 => 8
  | 4, 0 => 6
  | 4, 1 => 6
  | 4, 2 => 6
  | 4, 3 => 3
  | 4, 4 => 4
  | 4, 5 => 0
  | 4, 6 => 2
  | 4, 7 => 1
  | 4, 8 => 8
  | 5, 0 => 3
  | 5, 1 => 4
  | 5, 2 => 4
  | 5, 3 => 0
  | 5, 4 => 2
  | 5, 5 => 5
  | 5, 6 => 6
  | 5, 7 => 7
  | 5, 8 => 1
  | 6, 0 => 4
  | 6, 1 => 4
  | 6, 2 => 4
  | 6, 3 => 0
  | 6, 4 => 2
  | 6, 5 => 5
  | 6, 6 => 6
  | 6, 7 => 7
  | 6, 8 => 1
  | 7, 0 => 8
  | 7, 1 => 8
  | 7, 2 => 8
  | 7, 3 => 0
  | 7, 4 => 2
  | 7, 5 => 5
  | 7, 6 => 6
  | 7, 7 => 7
  | 7, 8 => 1
  | 8, 0 => 7
  | 8, 1 => 7
  | 8, 2 => 7
  | 8, 3 => 3
  | 8, 4 => 4
  | 8, 5 => 0
  | 8, 6 => 2
  | 8, 7 => 1
  | 8, 8 => 8
  | _, _ => 0

/-- An order-6 connected idempotent rack with constant r = c = 2, isomorphic to the six
transpositions of S_4 under conjugation. -/
def opT15 (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 3
  | 0, 3 => 2
  | 0, 4 => 5
  | 0, 5 => 4
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 5
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 2
  | 2, 0 => 3
  | 2, 1 => 5
  | 2, 2 => 2
  | 2, 3 => 0
  | 2, 4 => 2
  | 2, 5 => 1
  | 3, 0 => 2
  | 3, 1 => 4
  | 3, 2 => 0
  | 3, 3 => 3
  | 3, 4 => 1
  | 3, 5 => 3
  | 4, 0 => 5
  | 4, 1 => 3
  | 4, 2 => 4
  | 4, 3 => 1
  | 4, 4 => 4
  | 4, 5 => 0
  | 5, 0 => 4
  | 5, 1 => 2
  | 5, 2 => 1
  | 5, 3 => 5
  | 5, 4 => 0
  | 5, 5 => 5
  | _, _ => 0

/-- Type of an element of the wedge space Fin m + (Fin k x Bool). -/
def wedgeType {m k : ℕ} (typ : Fin m → ℕ) (x : Fin m ⊕ (Fin k × Bool)) : ℕ :=
  Sum.elim typ (fun p => if p.2 then 3 else 2) x

/-- Partner of a pair element: the other element of its pair. -/
def wedgePartner {m k : ℕ} (x : Fin m ⊕ (Fin k × Bool)) : Fin m ⊕ (Fin k × Bool) :=
  match x with
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨j, b⟩ => Sum.inr ⟨j, !b⟩

/-- The wedge extension operation. Parameters: seed operation on Fin m,
type map typ, representatives a (type 2) and b (type 3), and the
distinguished type-1 seed element z0 (the element called 0 in the note).
Pair element (j, true) has type 3 and copies row b; (j, false) has type 2
and copies row a. -/
def wedgeOp {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (x y : Fin m ⊕ (Fin k × Bool)) : Fin m ⊕ (Fin k × Bool) :=
  match x, y with
  | Sum.inl x, Sum.inl y => Sum.inl (seed x y)
  | Sum.inl x, Sum.inr ⟨j, byy⟩ =>
      if typ x = 1 then Sum.inr ⟨j, !byy⟩
      else if typ x = 2 then if byy then Sum.inl z0 else Sum.inr ⟨j, false⟩
      else if byy then Sum.inr ⟨j, true⟩ else Sum.inl z0
  | Sum.inr ⟨jx, bx⟩, Sum.inl y =>
      if y = z0 then Sum.inr ⟨jx, !bx⟩
      else Sum.inl (seed (if bx then b else a) y)
  | Sum.inr ⟨jx, bx⟩, Sum.inr ⟨jy, byy⟩ =>
      if jx = jy then
        if bx = byy then Sum.inr ⟨jx, bx⟩ else Sum.inl z0
      else if bx = byy then Sum.inr ⟨jy, byy⟩ else Sum.inl z0

/-- Every wedge element is either a seed element or a pair element. -/
theorem wedge_cases {m k : ℕ} (x : Fin m ⊕ (Fin k × Bool)) :
    (∃ a : Fin m, x = Sum.inl a) ∨ (∃ j : Fin k, ∃ b : Bool, x = Sum.inr ⟨j, b⟩) := by
  cases x with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr p => obtain ⟨j, b⟩ := p; exact Or.inr ⟨j, b, rfl⟩

/-- The distinguished seed element 0 in the wedge space. -/
def zeroW {m k : ℕ} [NeZero m] : Fin m ⊕ (Fin k × Bool) := Sum.inl 0

/-- partner is an involution on pair elements and fixes seed elements. -/
theorem wedgePartner_inr {m k : ℕ} (j : Fin k) (b : Bool) :
    wedgePartner (Sum.inr ⟨j, b⟩ : Fin m ⊕ (Fin k × Bool)) = Sum.inr ⟨j, !b⟩ := rfl

/-- Renaming of wedge elements along f : Fin k -> Fin 3. -/
def wedgeRename {m k : ℕ} (f : Fin k → Fin 3) : (Fin m ⊕ (Fin k × Bool)) → (Fin m ⊕ (Fin 3 × Bool)) :=
  fun x => match x with
    | Sum.inl a => Sum.inl a
    | Sum.inr ⟨j, b⟩ => Sum.inr ⟨f j, b⟩

/-- The index of a wedge element, if it is a pair element. -/
def wedgeIndex {m k : ℕ} (x : Fin m ⊕ (Fin k × Bool)) : Option (Fin k) :=
  match x with
  | Sum.inl _ => none
  | Sum.inr p => some p.1

/-- Injectivity hypothesis for renaming a given pair of elements: f agrees
on equalities between their indices. -/
def RenameInjOn {m k : ℕ} (f : Fin k → Fin 3) (x y : Fin m ⊕ (Fin k × Bool)) : Prop :=
  ∀ i j : Fin k, (some i = wedgeIndex x ∨ some i = wedgeIndex y) → (some j = wedgeIndex x ∨ some j = wedgeIndex y) → f i = f j → i = j

/-- The seed type maps. -/
def typE (x : Fin 6) : ℕ := match x.val with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 2 | _ => 3
def typS9 (x : Fin 9) : ℕ := match x.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 3 | _ => 2

/-- The wedge extensions of the two seeds. -/
def wedgeE (k : ℕ) : (Fin 6 ⊕ (Fin k × Bool)) → (Fin 6 ⊕ (Fin k × Bool)) → (Fin 6 ⊕ (Fin k × Bool)) :=
  wedgeOp opE typE 3 2 0
def wedgeS9 (k : ℕ) : (Fin 9 ⊕ (Fin k × Bool)) → (Fin 9 ⊕ (Fin k × Bool)) → (Fin 9 ⊕ (Fin k × Bool)) :=
  wedgeOp opS9 typS9 3 5 0


/-- Renaming lemma: wedgeOp commutes with wedgeRename for f injective on
the indices occurring in x and y. Proof by cases on the shapes of x and
y (substituting the wedge_cases disjunctions), then by cases on the
if-conditions in wedgeOp; the pair-pair index comparison is identified
by injectivity. -/
theorem wedgeOp_rename {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (f : Fin k → Fin 3) (x y : Fin m ⊕ (Fin k × Bool))
    (hinj : RenameInjOn f x y) :
    wedgeRename f (wedgeOp seed typ a b z0 x y) = wedgeOp seed typ a b z0 (wedgeRename f x) (wedgeRename f y) := by
  rcases wedge_cases x with ⟨u, rfl⟩ | ⟨j1, b1, rfl⟩ <;> rcases wedge_cases y with ⟨v, rfl⟩ | ⟨j2, b2, rfl⟩ <;> simp only [wedgeOp, wedgeRename, wedgeIndex] at * <;> try split_ifs <;> simp_all

/-- The index of a wedgeOp result is the index of x, of y, or none. -/
theorem wedgeIndex_op {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (x y : Fin m ⊕ (Fin k × Bool)) :
    wedgeIndex (wedgeOp seed typ a b z0 x y) = wedgeIndex x ∨
    wedgeIndex (wedgeOp seed typ a b z0 x y) = wedgeIndex y ∨
    wedgeIndex (wedgeOp seed typ a b z0 x y) = none := by
  rcases wedge_cases x with ⟨u, rfl⟩ | ⟨j1, b1, rfl⟩ <;> rcases wedge_cases y with ⟨v, rfl⟩ | ⟨j2, b2, rfl⟩ <;> simp only [wedgeOp, wedgeIndex] <;> (try split_ifs) <;> simp

/-- f is injective on the indices occurring in a list of wedge elements. -/
def InjOnIndices {m k : ℕ} (f : Fin k → Fin 3) (xs : List (Fin m ⊕ (Fin k × Bool))) : Prop :=
  ∀ i j : Fin k, (∃ x ∈ xs, some i = wedgeIndex x) → (∃ x ∈ xs, some j = wedgeIndex x) → f i = f j → i = j

/-- Products land in the index set of their operands. -/
theorem wedgeIndex_op_mem {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (x y : Fin m ⊕ (Fin k × Bool)) (i : Fin k)
    (h : some i = wedgeIndex (wedgeOp seed typ a b z0 x y)) :
    some i = wedgeIndex x ∨ some i = wedgeIndex y := by
  have hop := wedgeIndex_op seed typ a b z0 x y
  rcases hop with h1 | h1 | h1
  · left; rw [h1] at h; exact h
  · right; rw [h1] at h; exact h
  · rw [h1] at h; exact absurd h (by simp)

/-- Renaming applies to any pair drawn from an injective list. -/
theorem RenameInjOn_of_InjOnIndices {m k : ℕ} (f : Fin k → Fin 3) (xs : List (Fin m ⊕ (Fin k × Bool)))
    (h : InjOnIndices f xs) (u v : Fin m ⊕ (Fin k × Bool)) (hu : u ∈ xs) (hv : v ∈ xs) :
    RenameInjOn f u v := by
  intro i j hi hj hf
  apply h i j _ _ hf
  · rcases hi with hi | hi
    · exact ⟨u, hu, hi⟩
    · exact ⟨v, hv, hi⟩
  · rcases hj with hj | hj
    · exact ⟨u, hu, hj⟩
    · exact ⟨v, hv, hj⟩

/-- The extended list has the same indices as [x, y, z]. -/
theorem InjOnIndices_extend {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (f : Fin k → Fin 3) (x y z : Fin m ⊕ (Fin k × Bool))
    (h : InjOnIndices f [x, y, z]) :
    InjOnIndices f [x, y, z, wedgeOp seed typ a b z0 x y, wedgeOp seed typ a b z0 x z, wedgeOp seed typ a b z0 y z] := by
  intro i j hi hj hf
  have hmem : ∀ (t : Fin k) (w : Fin m ⊕ (Fin k × Bool)), w ∈ [x, y, z, wedgeOp seed typ a b z0 x y, wedgeOp seed typ a b z0 x z, wedgeOp seed typ a b z0 y z] → some t = wedgeIndex w → ∃ u ∈ [x, y, z], some t = wedgeIndex u := by
    intro t w hw ht
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | hw
    · exact ⟨w, by simp, ht⟩
    · exact ⟨w, by simp, ht⟩
    · exact ⟨w, by simp, ht⟩
    · have h2 := wedgeIndex_op_mem seed typ a b z0 x y t ht
      rcases h2 with h2 | h2
      · exact ⟨x, by simp, h2⟩
      · exact ⟨y, by simp, h2⟩
    · have h2 := wedgeIndex_op_mem seed typ a b z0 x z t ht
      rcases h2 with h2 | h2
      · exact ⟨x, by simp, h2⟩
      · exact ⟨z, by simp, h2⟩
    · have h2 := wedgeIndex_op_mem seed typ a b z0 y z t ht
      rcases h2 with h2 | h2
      · exact ⟨y, by simp, h2⟩
      · exact ⟨z, by simp, h2⟩
    · simp at hw

  obtain ⟨w, hw, hiw⟩ := hi
  obtain ⟨w2, hw2, hjw2⟩ := hj
  exact h i j (hmem i w hw hiw) (hmem j w2 hw2 hjw2) hf


-- Elements whose pair index, when paired, comes from x, y or z.
def MemShape {m k : ℕ} (x y z u : Fin m ⊕ (Fin k × Bool)) : Prop :=
  (∃ s : Fin m, u = Sum.inl s) ∨
  (∃ (j : Fin k) (b : Bool), u = Sum.inr ⟨j, b⟩ ∧
    (some j = wedgeIndex x ∨ some j = wedgeIndex y ∨ some j = wedgeIndex z))

theorem memShape_of_index {m k : ℕ} {x y z u : Fin m ⊕ (Fin k × Bool)}
    (h : wedgeIndex u = wedgeIndex x ∨ wedgeIndex u = wedgeIndex y ∨
      wedgeIndex u = wedgeIndex z ∨ wedgeIndex u = none) : MemShape x y z u := by
  rcases wedge_cases u with ⟨s, rfl⟩ | ⟨j, b, rfl⟩
  · exact Or.inl ⟨s, rfl⟩
  · refine Or.inr ⟨j, b, rfl, ?_⟩
    simp only [wedgeIndex] at h
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · simp at h

theorem memShape_op_op_left {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (x y z : Fin m ⊕ (Fin k × Bool)) :
    MemShape x y z (wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x y) z) := by
  apply memShape_of_index
  have h1 := wedgeIndex_op seed typ a b z0 x y
  have h2 := wedgeIndex_op seed typ a b z0 (wedgeOp seed typ a b z0 x y) z
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp only [h2, h1] <;> simp

theorem memShape_op_op_right {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (x y z : Fin m ⊕ (Fin k × Bool)) :
    MemShape x y z (wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x z) (wedgeOp seed typ a b z0 y z)) := by
  apply memShape_of_index
  have h1 := wedgeIndex_op seed typ a b z0 x z
  have h2 := wedgeIndex_op seed typ a b z0 y z
  have h3 := wedgeIndex_op seed typ a b z0 (wedgeOp seed typ a b z0 x z) (wedgeOp seed typ a b z0 y z)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> simp only [h3, h1, h2] <;> simp

theorem wedgeRename_injOnShape {m k : ℕ} {f : Fin k → Fin 3} {x y z u v : Fin m ⊕ (Fin k × Bool)}
    (hinj : InjOnIndices f [x, y, z]) (hu : MemShape x y z u) (hv : MemShape x y z v)
    (h : wedgeRename f u = wedgeRename f v) : u = v := by
  rcases hu with ⟨s, rfl⟩ | ⟨j1, b1, rfl, hj1⟩ <;> rcases hv with ⟨s2, rfl⟩ | ⟨j2, b2, rfl, hj2⟩
  · simp only [wedgeRename, Sum.inl.injEq] at h; rw [h]
  · simp only [wedgeRename] at h; cases h
  · simp only [wedgeRename] at h; cases h
  · simp only [wedgeRename, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨hf, hb⟩ := h
    have hj : j1 = j2 := by
      apply hinj j1 j2 _ _ hf
      · rcases hj1 with h1 | h1 | h1
        · exact ⟨x, by simp, h1⟩
        · exact ⟨y, by simp, h1⟩
        · exact ⟨z, by simp, h1⟩
      · rcases hj2 with h2 | h2 | h2
        · exact ⟨x, by simp, h2⟩
        · exact ⟨y, by simp, h2⟩
        · exact ⟨z, by simp, h2⟩
    subst hb; subst hj; rfl

/-- Transfer: distributivity at (x, y, z) in the k-wedge follows from
distributivity at k = 3, for f injective on the indices of x, y, z. -/
theorem wedge_distrib_transfer {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (f : Fin k → Fin 3)
    (h3 : ∀ x y z : Fin m ⊕ (Fin 3 × Bool),
      wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x y) z = wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x z) (wedgeOp seed typ a b z0 y z))
    (x y z : Fin m ⊕ (Fin k × Bool)) (hinj : InjOnIndices f [x, y, z]) :
    wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x y) z = wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x z) (wedgeOp seed typ a b z0 y z) := by
  have hext : InjOnIndices f [x, y, z, wedgeOp seed typ a b z0 x y, wedgeOp seed typ a b z0 x z, wedgeOp seed typ a b z0 y z] :=
    InjOnIndices_extend seed typ a b z0 f x y z hinj
  have hr : ∀ u v : Fin m ⊕ (Fin k × Bool), u ∈ [x, y, z, wedgeOp seed typ a b z0 x y, wedgeOp seed typ a b z0 x z, wedgeOp seed typ a b z0 y z] → v ∈ [x, y, z, wedgeOp seed typ a b z0 x y, wedgeOp seed typ a b z0 x z, wedgeOp seed typ a b z0 y z] →
      wedgeRename f (wedgeOp seed typ a b z0 u v) = wedgeOp seed typ a b z0 (wedgeRename f u) (wedgeRename f v) :=
    fun u v hu hv => wedgeOp_rename seed typ a b z0 f u v (RenameInjOn_of_InjOnIndices f _ hext u v hu hv)
  have e1 := hr (wedgeOp seed typ a b z0 x y) z (by simp) (by simp)
  have e2 := hr x y (by simp) (by simp)
  have e3 := hr (wedgeOp seed typ a b z0 x z) (wedgeOp seed typ a b z0 y z) (by simp) (by simp)
  have e4 := hr x z (by simp) (by simp)
  have e5 := hr y z (by simp) (by simp)
  have h3z := h3 (wedgeRename f x) (wedgeRename f y) (wedgeRename f z)
  rw [e2] at e1
  rw [e4, e5] at e3
  rw [← e1, ← e3] at h3z
  exact wedgeRename_injOnShape hinj (memShape_op_op_left seed typ a b z0 x y z) (memShape_op_op_right seed typ a b z0 x y z) h3z

/-- The index of a wedge element with a default 0 for seed elements. -/
def wedgeIndexD {m k : ℕ} [NeZero k] (x : Fin m ⊕ (Fin k × Bool)) : Fin k :=
  match wedgeIndex x with
  | some i => i
  | none => 0

/-- ren3 sends i to 0, j (when distinct from i) to 1, and others to 2. -/
def ren3 {k : ℕ} (i j : Fin k) : Fin k → Fin 3 :=
  fun t => if t = i then 0 else if t = j then 1 else 2

/-- ren3 is injective on any three indices {i, j, l}. -/
theorem ren3_injOn3 {k : ℕ} (i j l s t : Fin k)
    (hs : s = i ∨ s = j ∨ s = l) (ht : t = i ∨ t = j ∨ t = l)
    (h : ren3 i j s = ren3 i j t) : s = t := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases hij : i = j <;> by_cases hil : i = l <;> by_cases hjl : j = l <;>
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    simp only [ren3] at h <;> (try split_ifs at h) <;> omega

theorem InjOnIndices_ren3 {m k : ℕ} [NeZero k] (x y z : Fin m ⊕ (Fin k × Bool)) :
    InjOnIndices (ren3 (wedgeIndexD x) (wedgeIndexD y)) [x, y, z] := by
  intro i j hi hj hf
  have huniq : ∀ (u : Fin m ⊕ (Fin k × Bool)) (t : Fin k), some t = wedgeIndex u → t = wedgeIndexD u := by
    intro u t ht
    cases hwi : wedgeIndex u with
    | none => rw [hwi] at ht; exact absurd ht (by simp)
    | some i =>
      have ht2 : t = i := by
        have h2 : some t = some i := by rw [← hwi]; exact ht
        simpa using h2
      unfold wedgeIndexD
      rw [hwi]
      exact ht2
  have hmem3 : ∀ (t : Fin k) (w : Fin m ⊕ (Fin k × Bool)), w ∈ [x, y, z] → some t = wedgeIndex w → t = wedgeIndexD x ∨ t = wedgeIndexD y ∨ t = wedgeIndexD z := by
    intro t w hw ht
    simp only [List.mem_cons] at hw
    rcases hw with hw | hw | hw | hw
    · rw [hw] at ht; left; exact huniq x t ht
    · rw [hw] at ht; right; left; exact huniq y t ht
    · rw [hw] at ht; right; right; exact huniq z t ht
    · simp at hw
  obtain ⟨w, hw, hiw⟩ := hi
  obtain ⟨w2, hw2, hjw2⟩ := hj
  exact ren3_injOn3 (wedgeIndexD x) (wedgeIndexD y) (wedgeIndexD z) i j (hmem3 i w hw hiw) (hmem3 j w2 hw2 hjw2) hf

/-- Distributivity at k = 3 implies distributivity at every k ≥ 1. -/
theorem wedge_shelf_of_three {m k : ℕ} [NeZero k] (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m)
    (h3 : ∀ x y z : Fin m ⊕ (Fin 3 × Bool),
      wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x y) z = wedgeOp seed typ a b z0 (wedgeOp seed typ a b z0 x z) (wedgeOp seed typ a b z0 y z)) :
    IsShelf (wedgeOp seed typ a b z0 (k := k)) := by
  intro x y z
  exact wedge_distrib_transfer seed typ a b z0 (ren3 (wedgeIndexD x) (wedgeIndexD y)) h3 x y z (InjOnIndices_ren3 x y z)


/-- Seed facts, by finite checks (kernel decide on explicit statements). -/
theorem opE_shelf_eq : ∀ x y z : Fin 6, opE (opE x y) z = opE (opE x z) (opE y z) := by decide
theorem opE_shelf : IsShelf opE := opE_shelf_eq
theorem opE_idem_eq : ∀ x : Fin 6, opE x x = x := by decide
theorem opE_idem : IsIdempotent opE := opE_idem_eq
theorem opE_twoStep_eq : ∀ x y : Fin 6, (∃ a, opE x a = y) ∨ (∃ a b, opE (opE x a) b = y) := by decide
theorem opE_twoStep : ∀ x y : Fin 6, TwoStep opE x y := opE_twoStep_eq
theorem opE_connected : IsConnected opE := isConnected_of_twoStep opE_twoStep
theorem opE_poly : shelfPoly opE = 4 * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 := by
  have h00 : rcount opE (0 : Fin 6) = 2 := by decide
  have h01 : ccount opE (0 : Fin 6) = 2 := by decide
  have h10 : rcount opE (1 : Fin 6) = 2 := by decide
  have h11 : ccount opE (1 : Fin 6) = 2 := by decide
  have h20 : rcount opE (2 : Fin 6) = 1 := by decide
  have h21 : ccount opE (2 : Fin 6) = 1 := by decide
  have h30 : rcount opE (3 : Fin 6) = 1 := by decide
  have h31 : ccount opE (3 : Fin 6) = 1 := by decide
  have h40 : rcount opE (4 : Fin 6) = 1 := by decide
  have h41 : ccount opE (4 : Fin 6) = 1 := by decide
  have h50 : rcount opE (5 : Fin 6) = 1 := by decide
  have h51 : ccount opE (5 : Fin 6) = 1 := by decide
  unfold shelfPoly
  norm_num [Finset.sum]
  rw [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51]
  ring
theorem opS9_shelf_eq : ∀ x y z : Fin 9, opS9 (opS9 x y) z = opS9 (opS9 x z) (opS9 y z) := by decide
theorem opS9_shelf : IsShelf opS9 := opS9_shelf_eq
theorem opS9_idem_eq : ∀ x : Fin 9, opS9 x x = x := by decide
theorem opS9_idem : IsIdempotent opS9 := opS9_idem_eq
theorem opS9_twoStep_eq : ∀ x y : Fin 9, (∃ a, opS9 x a = y) ∨ (∃ a b, opS9 (opS9 x a) b = y) := by decide
theorem opS9_twoStep : ∀ x y : Fin 9, TwoStep opS9 x y := opS9_twoStep_eq
theorem opS9_connected : IsConnected opS9 := isConnected_of_twoStep opS9_twoStep
theorem opS9_poly : shelfPoly opS9 = 6 * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * (MvPolynomial.X 0) ^ 3 * (MvPolynomial.X 1) ^ 2 + MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 := by
  have h00 : rcount opS9 (0 : Fin 9) = 1 := by decide
  have h01 : ccount opS9 (0 : Fin 9) = 3 := by decide
  have h10 : rcount opS9 (1 : Fin 9) = 3 := by decide
  have h11 : ccount opS9 (1 : Fin 9) = 2 := by decide
  have h20 : rcount opS9 (2 : Fin 9) = 3 := by decide
  have h21 : ccount opS9 (2 : Fin 9) = 2 := by decide
  have h30 : rcount opS9 (3 : Fin 9) = 1 := by decide
  have h31 : ccount opS9 (3 : Fin 9) = 1 := by decide
  have h40 : rcount opS9 (4 : Fin 9) = 1 := by decide
  have h41 : ccount opS9 (4 : Fin 9) = 1 := by decide
  have h50 : rcount opS9 (5 : Fin 9) = 1 := by decide
  have h51 : ccount opS9 (5 : Fin 9) = 1 := by decide
  have h60 : rcount opS9 (6 : Fin 9) = 1 := by decide
  have h61 : ccount opS9 (6 : Fin 9) = 1 := by decide
  have h70 : rcount opS9 (7 : Fin 9) = 1 := by decide
  have h71 : ccount opS9 (7 : Fin 9) = 1 := by decide
  have h80 : rcount opS9 (8 : Fin 9) = 1 := by decide
  have h81 : ccount opS9 (8 : Fin 9) = 1 := by decide
  unfold shelfPoly
  norm_num [Finset.sum]
  rw [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51, h60, h61, h70, h71, h80, h81]
  ring
theorem opT15_shelf_eq : ∀ x y z : Fin 6, opT15 (opT15 x y) z = opT15 (opT15 x z) (opT15 y z) := by decide
theorem opT15_shelf : IsShelf opT15 := opT15_shelf_eq
theorem opT15_idem_eq : ∀ x : Fin 6, opT15 x x = x := by decide
theorem opT15_idem : IsIdempotent opT15 := opT15_idem_eq
theorem opT15_twoStep_eq : ∀ x y : Fin 6, (∃ a, opT15 x a = y) ∨ (∃ a b, opT15 (opT15 x a) b = y) := by decide
theorem opT15_twoStep : ∀ x y : Fin 6, TwoStep opT15 x y := opT15_twoStep_eq
theorem opT15_connected : IsConnected opT15 := isConnected_of_twoStep opT15_twoStep
theorem opT15_rack_eq : ∀ a : Fin 6, Function.Bijective (R opT15 a) := by decide
theorem opT15_rack : ∀ a : Fin 6, Function.Bijective (R opT15 a) := opT15_rack_eq
theorem opT15_poly : shelfPoly opT15 = 6 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 := by
  have h00 : rcount opT15 (0 : Fin 6) = 2 := by decide
  have h01 : ccount opT15 (0 : Fin 6) = 2 := by decide
  have h10 : rcount opT15 (1 : Fin 6) = 2 := by decide
  have h11 : ccount opT15 (1 : Fin 6) = 2 := by decide
  have h20 : rcount opT15 (2 : Fin 6) = 2 := by decide
  have h21 : ccount opT15 (2 : Fin 6) = 2 := by decide
  have h30 : rcount opT15 (3 : Fin 6) = 2 := by decide
  have h31 : ccount opT15 (3 : Fin 6) = 2 := by decide
  have h40 : rcount opT15 (4 : Fin 6) = 2 := by decide
  have h41 : ccount opT15 (4 : Fin 6) = 2 := by decide
  have h50 : rcount opT15 (5 : Fin 6) = 2 := by decide
  have h51 : ccount opT15 (5 : Fin 6) = 2 := by decide
  unfold shelfPoly
  norm_num [Finset.sum]
  rw [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51]
  ring

/-- Distributivity of the wedges at k = 3, by finite check (1728 and 3375
triples), transferred to every k ≥ 1 by wedge_shelf_of_three. -/
theorem wedgeE_three_shelf : ∀ x y z : Fin 6 ⊕ (Fin 3 × Bool),
    wedgeOp opE typE 3 2 0 (wedgeOp opE typE 3 2 0 x y) z = wedgeOp opE typE 3 2 0 (wedgeOp opE typE 3 2 0 x z) (wedgeOp opE typE 3 2 0 y z) := by decide
theorem wedgeS9_three_shelf : ∀ x y z : Fin 9 ⊕ (Fin 3 × Bool),
    wedgeOp opS9 typS9 3 5 0 (wedgeOp opS9 typS9 3 5 0 x y) z = wedgeOp opS9 typS9 3 5 0 (wedgeOp opS9 typS9 3 5 0 x z) (wedgeOp opS9 typS9 3 5 0 y z) := by decide

theorem wedgeOp_idem {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hidem : IsIdempotent seed) : IsIdempotent (wedgeOp seed typ a b z0 (k := k)) := by
  intro x
  rcases wedge_cases x with ⟨s, rfl⟩ | ⟨j, bx, rfl⟩
  · simp only [wedgeOp, hidem s]
  · cases bx <;> simp [wedgeOp]

theorem wedgeE_idem (k : ℕ) : IsIdempotent (wedgeE k) := wedgeOp_idem opE typE 3 2 0 opE_idem

theorem wedgeS9_idem (k : ℕ) : IsIdempotent (wedgeS9 k) := wedgeOp_idem opS9 typS9 3 5 0 opS9_idem

theorem wedge_step_inl {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) {u v : Fin m} (h : seed u v = v) :
    wedgeOp seed typ a b z0 (Sum.inl u : Fin m ⊕ (Fin k × Bool)) (Sum.inl v) = Sum.inl v := by
  simp only [wedgeOp, h]

theorem reach_inl_of_reach {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) {u v : Fin m}
    (h : Relation.TransGen (fun x y ↦ ∃ c, seed x c = y) u v) :
    Relation.TransGen (fun x y ↦ ∃ c, wedgeOp seed typ a b z0 x c = y)
      (Sum.inl u : Fin m ⊕ (Fin k × Bool)) (Sum.inl v) := by
  have key : ∀ {p q : Fin m} (w : Fin m ⊕ (Fin k × Bool)) (hw : w = Sum.inl q),
      Relation.TransGen (fun x y ↦ ∃ c, seed x c = y) p q →
      Relation.TransGen (fun x y ↦ ∃ c, wedgeOp seed typ a b z0 x c = y) (Sum.inl p) w := by
    intro p q w hw hpq
    subst hw
    induction hpq with
    | single hab =>
        obtain ⟨c, hc⟩ := hab
        have hstep : wedgeOp seed typ a b z0 (Sum.inl p : Fin m ⊕ (Fin k × Bool)) (Sum.inl c) = Sum.inl (seed p c) := by simp only [wedgeOp]
        rw [hc] at hstep; exact Relation.TransGen.single ⟨Sum.inl c, hstep⟩
    | tail hpre hab ih =>
        obtain ⟨c, hc⟩ := hab
        exact ih.trans (Relation.TransGen.single ⟨Sum.inl c, by simp only [wedgeOp]; rw [hc]⟩)

  exact key (Sum.inl v) rfl h

theorem wedgeZ0_reach_seed {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hconn : IsConnected seed) (hidem : IsIdempotent seed) (s : Fin m) :
    Relation.TransGen (fun x y ↦ ∃ c, wedgeOp seed typ a b z0 x c = y)
      (Sum.inl z0 : Fin m ⊕ (Fin k × Bool)) (Sum.inl s) := by
  rcases hconn z0 s with h | h
  · exact reach_inl_of_reach seed typ a b z0 h
  · subst h
    exact Relation.TransGen.single ⟨Sum.inl z0, by simp only [wedgeOp, hidem z0]⟩

theorem wedgeZ0_act_pair {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hz : typ z0 = 1) (j : Fin k) (byy : Bool) :
    wedgeOp seed typ a b z0 (Sum.inl z0) (Sum.inr ⟨j, byy⟩) = Sum.inr ⟨j, !byy⟩ := by
  simp only [wedgeOp, hz, if_true]

theorem wedgeZ0_reach_pair {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hz : typ z0 = 1) (j : Fin k) (byy : Bool) :
    Relation.TransGen (fun x y ↦ ∃ c, wedgeOp seed typ a b z0 x c = y)
      (Sum.inl z0 : Fin m ⊕ (Fin k × Bool)) (Sum.inr ⟨j, byy⟩) := by
  have h1 := wedgeZ0_act_pair seed typ a b z0 hz j (!byy)
  simp only [Bool.not_not] at h1
  exact Relation.TransGen.single ⟨Sum.inr ⟨j, !byy⟩, h1⟩

theorem wedge_reach_z0 {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hconn : IsConnected seed) (ha : a ≠ z0) (hb : b ≠ z0)
    (x : Fin m ⊕ (Fin k × Bool)) :
    Reach (wedgeOp seed typ a b z0) x (Sum.inl z0) := by
  rcases wedge_cases x with ⟨s, rfl⟩ | ⟨j, bx, rfl⟩
  · exact hconn s z0 |> fun h => match h with | Or.inl h => Or.inl (reach_inl_of_reach seed typ a b z0 h) | Or.inr h => Or.inr (by rw [h])
  · cases bx
    · left
      have e1 : wedgeOp seed typ a b z0 (Sum.inr ⟨j, false⟩ : Fin m ⊕ (Fin k × Bool)) (Sum.inl a) = Sum.inl (seed a a) := by
        simp only [wedgeOp, Bool.false_eq_true, ↓reduceIte, if_neg ha]
      have h1 : Relation.TransGen (fun u v ↦ ∃ c, wedgeOp seed typ a b z0 u c = v) (Sum.inr ⟨j, false⟩ : Fin m ⊕ (Fin k × Bool)) (Sum.inl (seed a a)) :=
        Relation.TransGen.single ⟨Sum.inl a, e1⟩
      rcases hconn (seed a a) z0 with h | h
      · exact h1.trans (reach_inl_of_reach seed typ a b z0 h)
      · rw [h] at h1; exact h1
    · left
      have e2 : wedgeOp seed typ a b z0 (Sum.inr ⟨j, true⟩ : Fin m ⊕ (Fin k × Bool)) (Sum.inl b) = Sum.inl (seed b b) := by
        simp only [wedgeOp, ↓reduceIte, if_neg hb]
      have h2 : Relation.TransGen (fun u v ↦ ∃ c, wedgeOp seed typ a b z0 u c = v) (Sum.inr ⟨j, true⟩ : Fin m ⊕ (Fin k × Bool)) (Sum.inl (seed b b)) :=
        Relation.TransGen.single ⟨Sum.inl b, e2⟩
      rcases hconn (seed b b) z0 with h | h
      · exact h2.trans (reach_inl_of_reach seed typ a b z0 h)
      · rw [h] at h2; exact h2

theorem wedge_connected {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hconn : IsConnected seed) (hidem : IsIdempotent seed) (hz : typ z0 = 1) (ha : a ≠ z0) (hb : b ≠ z0) :
    IsConnected (wedgeOp seed typ a b z0 (k := k)) := by
  intro x y
  have hx : Reach (wedgeOp seed typ a b z0) x (Sum.inl z0) := wedge_reach_z0 seed typ a b z0 hconn ha hb x
  have hy : Relation.TransGen (fun u v ↦ ∃ c, wedgeOp seed typ a b z0 u c = v) (Sum.inl z0 : Fin m ⊕ (Fin k × Bool)) y := by
    rcases wedge_cases y with ⟨s, rfl⟩ | ⟨j, byy, rfl⟩
    · exact wedgeZ0_reach_seed seed typ a b z0 hconn hidem s
    · exact wedgeZ0_reach_pair seed typ a b z0 hz j byy
  rcases hx with hxz | hxz
  · exact Or.inl (hxz.trans hy)
  · rw [hxz]; exact Or.inl hy

theorem wedgeE_connected (k : ℕ) : IsConnected (wedgeE k) := wedge_connected opE typE 3 2 0 opE_connected opE_idem (by decide) (by decide) (by decide)

theorem wedgeS9_connected (k : ℕ) : IsConnected (wedgeS9 k) := wedge_connected opS9 typS9 3 5 0 opS9_connected opS9_idem (by decide) (by decide) (by decide)

theorem wedgeE_shelf (k : ℕ) : IsShelf (wedgeE k) := by
  cases k with
  | zero =>
      intro x y z
      rcases wedge_cases x with ⟨s, rfl⟩ | ⟨j, bx, rfl⟩
      · rcases wedge_cases y with ⟨t, rfl⟩ | ⟨j2, by2, rfl⟩
        · rcases wedge_cases z with ⟨w, rfl⟩ | ⟨j3, bz3, rfl⟩
          · exact congrArg Sum.inl (opE_shelf s t w)
          · exact absurd j3.isLt (by omega)
        · exact absurd j2.isLt (by omega)
      · exact absurd j.isLt (by omega)
  | succ k => haveI : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩; exact wedge_shelf_of_three opE typE 3 2 0 wedgeE_three_shelf

theorem wedgeS9_shelf (k : ℕ) : IsShelf (wedgeS9 k) := by
  cases k with
  | zero =>
      intro x y z
      rcases wedge_cases x with ⟨s, rfl⟩ | ⟨j, bx, rfl⟩
      · rcases wedge_cases y with ⟨t, rfl⟩ | ⟨j2, by2, rfl⟩
        · rcases wedge_cases z with ⟨w, rfl⟩ | ⟨j3, bz3, rfl⟩
          · exact congrArg Sum.inl (opS9_shelf s t w)
          · exact absurd j3.isLt (by omega)
        · exact absurd j2.isLt (by omega)
      · exact absurd j.isLt (by omega)
  | succ k => haveI : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩; exact wedge_shelf_of_three opS9 typS9 3 5 0 wedgeS9_three_shelf

theorem wedgeOp_inl_inr_ne_inl (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hz : typ z0 = 1) (s : Fin m) (hs : s ≠ z0) (j : Fin k) (byy : Bool) :
    wedgeOp seed typ a b z0 (Sum.inl s) (Sum.inr ⟨j, byy⟩) ≠ Sum.inl s := by
  simp only [wedgeOp]
  split_ifs with h1 h2 h2 <;> simp [hs, Ne.symm hs]

theorem wedgeOp_inr_inl_ne_inr (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (j : Fin k) (bx : Bool) (s : Fin m) :
    wedgeOp seed typ a b z0 (Sum.inr ⟨j, bx⟩) (Sum.inl s) ≠ Sum.inr ⟨j, bx⟩ := by
  simp only [wedgeOp]
  split_ifs <;> simp

theorem wedgeOp_inr_inr_ne (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hx : typ a = 2) (hb : typ b = 3) (hz : typ z0 = 1)
    (ha : a ≠ z0) (hb2 : b ≠ z0) (j : Fin k) (bx : Bool) (jy : Fin k) (byy : Bool)
    (hne : (j, bx) ≠ (jy, byy)) :
    wedgeOp seed typ a b z0 (Sum.inr ⟨j, bx⟩) (Sum.inr ⟨jy, byy⟩) ≠ Sum.inr ⟨j, bx⟩ := by
  intro h
  simp only [wedgeOp] at h
  split_ifs at h with h1 h2 h3 h4 h5
  all_goals simp_all

theorem rcount_wedge_pair (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hx : typ a = 2) (hb : typ b = 3) (hz : typ z0 = 1)
    (ha : a ≠ z0) (hb2 : b ≠ z0) (j : Fin k) (bx : Bool) :
    rcount (wedgeOp seed typ a b z0 (k := k)) (Sum.inr ⟨j, bx⟩) = 1 := by
  unfold rcount
  apply card_filter_eq_one
  intro y
  constructor
  · intro hy
    rcases wedge_cases y with ⟨s, rfl⟩ | ⟨jy, byy, rfl⟩
    · exact absurd hy (wedgeOp_inr_inl_ne_inr seed typ a b z0 j bx s)
    · by_cases heq : (jy, byy) = (j, bx)
      · exact congrArg Sum.inr heq
      · exfalso
        exact wedgeOp_inr_inr_ne seed typ a b z0 hx hb hz ha hb2 j bx jy byy (fun h3 => heq h3.symm) hy
  · intro hy; subst hy; cases bx <;> simp [wedgeOp]

theorem ccount_wedge_pair (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hx : typ a = 2) (hb : typ b = 3) (hz : typ z0 = 1)
    (ha : a ≠ z0) (hb2 : b ≠ z0) (j : Fin k) (bx : Bool) :
    ccount (wedgeOp seed typ a b z0 (k := k)) (Sum.inr ⟨j, bx⟩) = 1 := by
  unfold ccount
  apply card_filter_eq_one
  intro y
  constructor
  · intro hy
    rcases wedge_cases y with ⟨s, rfl⟩ | ⟨jy, byy, rfl⟩
    · by_cases hs : s = z0
      · subst hs; simp [wedgeOp, hz] at hy
      · exact absurd hy (wedgeOp_inl_inr_ne_inl seed typ a b z0 hz s hs j bx)
    · by_cases heq : (jy, byy) = (j, bx)
      · exact congrArg Sum.inr heq
      · exfalso
        exact wedgeOp_inr_inr_ne seed typ a b z0 hx hb hz ha hb2 jy byy j bx heq hy
  · intro hy; subst hy; cases bx <;> simp [wedgeOp]

theorem rcount_wedge_inl (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hz : typ z0 = 1) (s : Fin m) (hs : s ≠ z0) :
    rcount (wedgeOp seed typ a b z0 (k := k)) (Sum.inl s) = rcount seed s := by
  unfold rcount
  have he : Finset.univ.filter (fun y : Fin m ⊕ (Fin k × Bool) ↦ wedgeOp seed typ a b z0 (Sum.inl s) y = Sum.inl s)
      = (Finset.univ.filter (fun t : Fin m ↦ seed s t = s)).image Sum.inl := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      rcases wedge_cases y with ⟨t, rfl⟩ | ⟨j, byy, rfl⟩
      · have ht : seed s t = s := by simpa [wedgeOp] using hy
        exact ⟨t, ht, rfl⟩
      · exact absurd hy (wedgeOp_inl_inr_ne_inl seed typ a b z0 hz s hs j byy)
    · rintro ⟨t, ht, rfl⟩
      have ht2 : seed s t = s := ht
      simp only [wedgeOp]
      exact congrArg Sum.inl ht2
  rw [he, Finset.card_image_of_injective _ Sum.inl_injective]

theorem rcount_wedge_z0 (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hz : typ z0 = 1) :
    rcount (wedgeOp seed typ a b z0 (k := k)) (Sum.inl z0) = rcount seed z0 := by
  unfold rcount
  have he : Finset.univ.filter (fun y : Fin m ⊕ (Fin k × Bool) ↦ wedgeOp seed typ a b z0 (Sum.inl z0) y = Sum.inl z0)
      = (Finset.univ.filter (fun t : Fin m ↦ seed z0 t = z0)).image Sum.inl := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      rcases wedge_cases y with ⟨t, rfl⟩ | ⟨j, byy, rfl⟩
      · have ht : seed z0 t = z0 := by simpa [wedgeOp] using hy
        exact ⟨t, ht, rfl⟩
      · simp [wedgeOp, hz] at hy
    · rintro ⟨t, ht, rfl⟩
      have ht2 : seed z0 t = z0 := ht
      simp only [wedgeOp]
      exact congrArg Sum.inl ht2
  rw [he, Finset.card_image_of_injective _ Sum.inl_injective]

theorem ccount_wedge_inl (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (s : Fin m) :
    ccount (wedgeOp seed typ a b z0 (k := k)) (Sum.inl s) = ccount seed s := by
  unfold ccount
  have he : Finset.univ.filter (fun y : Fin m ⊕ (Fin k × Bool) ↦ wedgeOp seed typ a b z0 y (Sum.inl s) = y)
      = (Finset.univ.filter (fun t : Fin m ↦ seed t s = t)).image Sum.inl := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      rcases wedge_cases y with ⟨t, rfl⟩ | ⟨j, bx, rfl⟩
      · have ht : seed t s = t := by simpa [wedgeOp] using hy
        exact ⟨t, ht, rfl⟩
      · exact absurd hy (wedgeOp_inr_inl_ne_inr seed typ a b z0 j bx s)
    · rintro ⟨t, ht, rfl⟩
      have ht2 : seed t s = t := ht
      simp only [wedgeOp]
      exact congrArg Sum.inl ht2
  rw [he, Finset.card_image_of_injective _ Sum.inl_injective]

/-- Shelf polynomial of a wedge: seed polynomial plus 2k copies of s*t. -/
theorem shelfPoly_wedge {m k : ℕ} (seed : Fin m → Fin m → Fin m) (typ : Fin m → ℕ)
    (a b z0 : Fin m) (hx : typ a = 2) (hb : typ b = 3) (hz : typ z0 = 1)
    (ha : a ≠ z0) (hb2 : b ≠ z0) :
    shelfPoly (wedgeOp seed typ a b z0 (k := k)) = shelfPoly seed + ((2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hfun : (fun x ↦ (MvPolynomial.X 0) ^ (rcount (wedgeOp seed typ a b z0 (k := k)) x) *
      (MvPolynomial.X 1) ^ (ccount (wedgeOp seed typ a b z0 (k := k)) x) : (Fin m ⊕ (Fin k × Bool)) → MvPolynomial (Fin 2) ℕ) =
      fun x ↦ (MvPolynomial.X 0) ^ (rcount (wedgeOp seed typ a b z0 (k := k)) x) * (MvPolynomial.X 1) ^ (ccount (wedgeOp seed typ a b z0 (k := k)) x) := rfl
  unfold shelfPoly
  rw [Fintype.sum_sum_type]
  have hseedgen : (Finset.sum Finset.univ (fun s : Fin m ↦ ((MvPolynomial.X 0) ^ (rcount (wedgeOp seed typ a b z0 (k := k)) (Sum.inl s)) * (MvPolynomial.X 1) ^ (ccount (wedgeOp seed typ a b z0 (k := k)) (Sum.inl s)) : MvPolynomial (Fin 2) ℕ)))
      = Finset.sum Finset.univ (fun s : Fin m ↦ ((MvPolynomial.X 0) ^ (rcount seed s) * (MvPolynomial.X 1) ^ (ccount seed s) : MvPolynomial (Fin 2) ℕ)) := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s = z0
    · subst hs; rw [rcount_wedge_z0 seed typ a b s hz, ccount_wedge_inl seed typ a b s]
    · rw [rcount_wedge_inl seed typ a b z0 hz s hs, ccount_wedge_inl seed typ a b z0 s]
  have hpairgen : (Finset.sum Finset.univ (fun p : Fin k × Bool ↦ ((MvPolynomial.X 0) ^ (rcount (wedgeOp seed typ a b z0 (k := k)) (Sum.inr p)) * (MvPolynomial.X 1) ^ (ccount (wedgeOp seed typ a b z0 (k := k)) (Sum.inr p)) : MvPolynomial (Fin 2) ℕ))) = ((2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ j : Fin k, ∀ bb : Bool, ((MvPolynomial.X 0) ^ (rcount (wedgeOp seed typ a b z0 (k := k)) (Sum.inr (j, bb))) * (MvPolynomial.X 1) ^ (ccount (wedgeOp seed typ a b z0 (k := k)) (Sum.inr (j, bb))) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      intro j bb; rw [rcount_wedge_pair seed typ a b z0 hx hb hz ha hb2 j bb, ccount_wedge_pair seed typ a b z0 hx hb hz ha hb2 j bb]; simp
    rw [Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun bb _ ↦ hterm j bb))]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [hseedgen, hpairgen]

/-- The wedge families have the exact shelf polynomials of Corollary 9. -/
theorem wedgeE_poly (k : ℕ) : shelfPoly (wedgeE k) = ((4 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 := by
  have h := shelfPoly_wedge (k := k) opE typE 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  show shelfPoly (wedgeOp opE typE 3 2 0) = _
  rw [h, opE_poly]
  push_cast
  ring

theorem wedgeS9_poly (k : ℕ) : shelfPoly (wedgeS9 k) = ((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * (MvPolynomial.X 0) ^ 3 * (MvPolynomial.X 1) ^ 2 + MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 := by
  have h := shelfPoly_wedge (k := k) opS9 typS9 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  show shelfPoly (wedgeOp opS9 typS9 3 5 0) = _
  rw [h, opS9_poly]
  push_cast
  ring


/-- Transported families on Fin n, n = 6+2k resp. n = 9+2k. -/
theorem wedgeE_card (k : ℕ) : Fintype.card (Fin 6 ⊕ (Fin k × Bool)) = 6 + 2 * k := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; ring

theorem wedgeS9_card (k : ℕ) : Fintype.card (Fin 9 ⊕ (Fin k × Bool)) = 9 + 2 * k := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; ring

noncomputable def equivWedgeE (k : ℕ) : (Fin 6 ⊕ (Fin k × Bool)) ≃ Fin (6 + 2 * k) :=
  Fintype.equivFinOfCardEq (wedgeE_card k)

noncomputable def equivWedgeS9 (k : ℕ) : (Fin 9 ⊕ (Fin k × Bool)) ≃ Fin (9 + 2 * k) :=
  Fintype.equivFinOfCardEq (wedgeS9_card k)

theorem wedgeE_fin_shelf (k : ℕ) : IsShelf (transport (wedgeE k) (equivWedgeE k).symm) := isShelf_transport (wedgeE_shelf k) (equivWedgeE k).symm
theorem wedgeE_fin_idem (k : ℕ) : IsIdempotent (transport (wedgeE k) (equivWedgeE k).symm) := isIdempotent_transport (wedgeE_idem k) (equivWedgeE k).symm
theorem wedgeE_fin_connected (k : ℕ) : IsConnected (transport (wedgeE k) (equivWedgeE k).symm) := isConnected_transport (wedgeE_connected k) (equivWedgeE k).symm
theorem wedgeE_fin_poly (k : ℕ) : shelfPoly (transport (wedgeE k) (equivWedgeE k).symm) = ((4 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 := by rw [shelfPoly_transport, wedgeE_poly]

theorem wedgeS9_fin_shelf (k : ℕ) : IsShelf (transport (wedgeS9 k) (equivWedgeS9 k).symm) := isShelf_transport (wedgeS9_shelf k) (equivWedgeS9 k).symm
theorem wedgeS9_fin_idem (k : ℕ) : IsIdempotent (transport (wedgeS9 k) (equivWedgeS9 k).symm) := isIdempotent_transport (wedgeS9_idem k) (equivWedgeS9 k).symm
theorem wedgeS9_fin_connected (k : ℕ) : IsConnected (transport (wedgeS9 k) (equivWedgeS9 k).symm) := isConnected_transport (wedgeS9_connected k) (equivWedgeS9 k).symm
theorem wedgeS9_fin_poly (k : ℕ) : shelfPoly (transport (wedgeS9 k) (equivWedgeS9 k).symm) = ((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * (MvPolynomial.X 0) ^ 3 * (MvPolynomial.X 1) ^ 2 + MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 := by rw [shelfPoly_transport, wedgeS9_poly]

/-- Coefficient comparison: the coefficient of X0^2*X1^2 in the E family is 2,
but 0 in |S|*s*t. -/
theorem wedgeE_poly_ne (k : ℕ) : shelfPoly (transport (wedgeE k) (equivWedgeE k).symm) ≠ ((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  intro h
  have keyE : (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 0 := by
    have e : ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 1 := by
      have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
      have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
      rw [h0, h1, MvPolynomial.monomial_mul_monomial]; simp
    rw [e, MvPolynomial.coeff_monomial]
    rw [if_neg (by
      intro hcase
      have h0v := congrFun (congrArg DFunLike.coe hcase) (0 : Fin 2)
      simp at h0v)]
  have hc1 : (shelfPoly (transport (wedgeE k) (equivWedgeE k).symm)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 2 := by
    rw [wedgeE_fin_poly, MvPolynomial.coeff_add]
    have hA : ((((4 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 0 := by
      have hcast : ((4 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C ((4 + 2 * k : ℕ)) := (MvPolynomial.C_eq_natCast (4 + 2 * k)).symm
      calc ((((4 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2))
          = ((MvPolynomial.C ((4 + 2 * k : ℕ)) * ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2))) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
        _ = (4 + 2 * k) * (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
        _ = 0 := by rw [keyE]; simp
    have hB : (((2 : MvPolynomial (Fin 2) ℕ) * (MvPolynomial.X 0)^2 * (MvPolynomial.X 1)^2)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 2 := by
      have key : ((((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 1 := by
        have e : (((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]; simp
        rw [e, MvPolynomial.coeff_monomial]
        simp
      have hcast : (2 : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C (2 : ℕ) := (MvPolynomial.C_eq_natCast 2).symm
      calc (((2 : MvPolynomial (Fin 2) ℕ) * (MvPolynomial.X 0)^2 * (MvPolynomial.X 1)^2).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2))
          = ((MvPolynomial.C (2 : ℕ) * (((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
        _ = 2 * ((((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
        _ = 2 := by rw [key]
    rw [hA, hB]
  have hc2 : (((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 0 := by
    have hcast : ((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C ((6 + 2 * k : ℕ)) := (MvPolynomial.C_eq_natCast (6 + 2 * k)).symm
    calc ((((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2))
        = ((MvPolynomial.C ((6 + 2 * k : ℕ)) * ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2))) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
      _ = (6 + 2 * k) * (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
      _ = 0 := by rw [keyE]; simp
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 2) ℕ ↦ P.coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2)) h
  rw [hc1, hc2] at hcoeff
  exact absurd hcoeff (by decide)

/-- Coefficient comparison for the S9 family at X0^3*X1^2. -/
theorem wedgeS9_poly_ne (k : ℕ) : shelfPoly (transport (wedgeS9 k) (equivWedgeS9 k).symm) ≠ ((9 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  intro h
  have keyE : (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 0 := by
    have e : ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 1 := by
      have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
      have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
      rw [h0, h1, MvPolynomial.monomial_mul_monomial]; simp
    rw [e, MvPolynomial.coeff_monomial]
    rw [if_neg (by
      intro hcase
      have h0v := congrFun (congrArg DFunLike.coe hcase) (0 : Fin 2)
      simp at h0v)]
  have hc1 : (shelfPoly (transport (wedgeS9 k) (equivWedgeS9 k).symm)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 2 := by
    rw [wedgeS9_fin_poly, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have hA : ((((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 0 := by
      have hcast : ((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C ((6 + 2 * k : ℕ)) := (MvPolynomial.C_eq_natCast (6 + 2 * k)).symm
      calc ((((6 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2))
          = ((MvPolynomial.C ((6 + 2 * k : ℕ)) * ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2))) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
        _ = (6 + 2 * k) * (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
        _ = 0 := by rw [keyE]; simp
    have hB : (((2 : MvPolynomial (Fin 2) ℕ) * (MvPolynomial.X 0)^3 * (MvPolynomial.X 1)^2)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 2 := by
      have key : ((((MvPolynomial.X (0 : Fin 2))^3) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 1 := by
        have e : (((MvPolynomial.X (0 : Fin 2))^3) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]; simp
        rw [e, MvPolynomial.coeff_monomial]
        simp
      have hcast : (2 : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C (2 : ℕ) := (MvPolynomial.C_eq_natCast 2).symm
      calc (((2 : MvPolynomial (Fin 2) ℕ) * (MvPolynomial.X 0)^3 * (MvPolynomial.X 1)^2).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2))
          = ((MvPolynomial.C (2 : ℕ) * (((MvPolynomial.X (0 : Fin 2))^3) * ((MvPolynomial.X (1 : Fin 2))^2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
        _ = 2 * ((((MvPolynomial.X (0 : Fin 2))^3) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
        _ = 2 := by rw [key]
    have hC : ((MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2))^3 : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 0 := by
      have e : ((MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2))^3) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 3) 1 := by
        have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
        rw [h0, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]; simp
      rw [e, MvPolynomial.coeff_monomial]
      rw [if_neg (by
        intro hcase
        have h0v := congrFun (congrArg DFunLike.coe hcase) (1 : Fin 2)
        simp at h0v)]
    rw [hA, hB, hC]
  have hc2 : (((9 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) = 0 := by
    have hcast : ((9 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C ((9 + 2 * k : ℕ)) := (MvPolynomial.C_eq_natCast (9 + 2 * k)).symm
    calc ((((9 + 2 * k : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2))
        = ((MvPolynomial.C ((9 + 2 * k : ℕ)) * ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2))) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
      _ = (9 + 2 * k) * (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
      _ = 0 := by rw [keyE]; simp
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 2) ℕ ↦ P.coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2)) h
  rw [hc1, hc2] at hcoeff
  exact absurd hcoeff (by decide)

/-- Main theorem: for every n ≥ 6 with n ≠ 7 there is a connected idempotent
shelf on Fin n whose shelf polynomial differs from n*s*t. -/
theorem counterexamples_ge6_ne7 (n : ℕ) (hn6 : 6 ≤ n) (hn7 : n ≠ 7) :
    ∃ op : Fin n → Fin n → Fin n, IsShelf op ∧ IsConnected op ∧ IsIdempotent op ∧ shelfPoly op ≠ ((n : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  by_cases hpar : Even n
  · obtain ⟨k, hk⟩ := hpar
    have hnk : n = 6 + 2 * (k - 3) := by omega
    subst hnk
    exact ⟨transport (wedgeE (k - 3)) (equivWedgeE (k - 3)).symm, wedgeE_fin_shelf _, wedgeE_fin_connected _, wedgeE_fin_idem _, wedgeE_poly_ne (k - 3)⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hpar
    obtain ⟨k, hk⟩ := hodd
    have hnk : n = 9 + 2 * (k - 4) := by omega
    subst hnk
    exact ⟨transport (wedgeS9 (k - 4)) (equivWedgeS9 (k - 4)).symm, wedgeS9_fin_shelf _, wedgeS9_fin_connected _, wedgeS9_fin_idem _, wedgeS9_poly_ne (k - 4)⟩

/-- Corollary: Conjecture C2 is false. -/
theorem conjectureC2_false :
    ¬ ∀ (n : ℕ) (op : Fin n → Fin n → Fin n), ConjectureC2 op := by
  intro H
  have h := H _ (transport (wedgeE 0) (equivWedgeE 0).symm)
  have hpoly := h (wedgeE_fin_shelf 0) (wedgeE_fin_connected 0) (wedgeE_fin_idem 0)
  simp only [Fintype.card_fin] at hpoly
  exact wedgeE_poly_ne 0 hpoly

/-- A connected idempotent rack whose polynomial is 6*t^2*s^2, so the conjecture
fails already for quandles. -/
theorem rack_counterexample :
    ∃ op : Fin 6 → Fin 6 → Fin 6, IsShelf op ∧ IsConnected op ∧ IsIdempotent op ∧
      (∀ a, Function.Bijective (R op a)) ∧
      shelfPoly op ≠ ((6 : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  refine ⟨opT15, opT15_shelf, opT15_connected, opT15_idem, opT15_rack, ?_⟩
  intro hcon
  have key : ((((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 1 := by
    have e : (((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]; simp
    rw [e, MvPolynomial.coeff_monomial]; simp
  have hc1 : (shelfPoly opT15).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 6 := by
    rw [opT15_poly]
    have hcast : (6 : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C (6 : ℕ) := (MvPolynomial.C_eq_natCast 6).symm
    calc (((6 : MvPolynomial (Fin 2) ℕ) * (MvPolynomial.X 0)^2 * (MvPolynomial.X 1)^2).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2))
        = ((MvPolynomial.C (6 : ℕ) * (((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
      _ = 6 * ((((MvPolynomial.X (0 : Fin 2))^2) * ((MvPolynomial.X (1 : Fin 2))^2) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
      _ = 6 := by rw [key]
  have keyE0 : (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 0 := by
    have e : ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 1 := by
      have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
      have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 := by rw [← pow_one (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ), MvPolynomial.X_pow_eq_monomial]
      rw [h0, h1, MvPolynomial.monomial_mul_monomial]; simp
    rw [e, MvPolynomial.coeff_monomial, if_neg (by intro hcase; have h0v := congrFun (congrArg DFunLike.coe hcase) (0 : Fin 2); simp at h0v)]
  have hc2 : ((((6 : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) = 0 := by
    have hcast : ((6 : ℕ) : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C ((6 : ℕ)) := (MvPolynomial.C_eq_natCast 6).symm
    calc ((((6 : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2))
        = ((MvPolynomial.C ((6 : ℕ)) * ((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2))) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by rw [hcast]; ring_nf
      _ = 6 * (((MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) : MvPolynomial (Fin 2) ℕ)).coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := MvPolynomial.coeff_C_mul _ _ _
      _ = 0 := by rw [keyE0]
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 2) ℕ ↦ P.coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2)) hcon
  rw [hc1, hc2] at hcoeff
  exact absurd hcoeff (by decide)

/-- Powers of the seed E: r is unbounded on connected idempotent shelves. -/
theorem r_powOpE (N : ℕ) : ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (op : α → α → α) (x : α),
    IsShelf op ∧ IsConnected op ∧ IsIdempotent op ∧ rcount op x = 2^N := by
  induction N with
  | zero =>
    refine ⟨Fin 6, inferInstance, inferInstance, opE, 2, opE_shelf, opE_connected, opE_idem, ?_⟩
    decide
  | succ N ih =>
    obtain ⟨α, hf, hd, op, x, hs, hc, hi, hr⟩ := ih
    refine ⟨α × Fin 6, inferInstance, inferInstance, prodOp op opE, (x, 0), ?_, ?_, ?_, ?_⟩
    · exact isShelf_prod hs opE_shelf
    · exact isConnected_prod hi opE_idem hc opE_connected
    · exact isIdempotent_prod hi opE_idem
    · have h0 : rcount opE (0 : Fin 6) = 2 := by decide
      rw [rcount_prod, hr, h0]; ring

end ShelfPoly
