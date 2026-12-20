module

public import Mathlib.Tactic.Abel

/-! The elementary abelian 2-group case of KPV Problem 5.8. `Target` only states the goal.
Below are the image-group identities, the C-identity for extensions,
flexibility on arbitrary fibers, and nucleus exclusion in mixed blocks. -/

@[expose] public section

namespace CLoop58.Criterion

universe u v w

variable {K : Type u} [AddCommGroup K] {Q : Type v} {C : Type w}

structure Steiner (e : Q) (q : Q → Q → Q) : Prop where
  unit : ∀ x, q e x = x
  comm : ∀ x y, q x y = q y x
  square : ∀ x, q x x = e
  alt : ∀ x y, q x (q x y) = y

def MoreThanTwo {T : Type w} (e : T) : Prop := ∃ x y, x ≠ e ∧ y ≠ e ∧ x ≠ y

def CIdentity (m : C → C → C) : Prop :=
  ∀ x y z, m x (m y (m y z)) = m (m (m x y) y) z

def FlexAt (m : C → C → C) (x y : C) : Prop := m x (m y x) = m (m x y) x

def LeftN (m : C → C → C) (x : C) : Prop := ∀ y z, m (m x y) z = m x (m y z)
def MiddleN (m : C → C → C) (y : C) : Prop := ∀ x z, m (m x y) z = m x (m y z)
def RightN (m : C → C → C) (z : C) : Prop := ∀ x y, m (m x y) z = m x (m y z)

/-- The kernel and quotient are specified by an injective i and a surjective π.
The kernel of π characterizes all three nuclei. -/
def Realized (K : Type u) [AddCommGroup K] (e : Q) (q : Q → Q → Q) : Prop :=
  ∃ (D : Type (max u v)) (d : D) (m : D → D → D) (i : K → D) (π : D → Q),
    (∀ x, m d x = x ∧ m x d = x) ∧
    (∀ x, Function.Bijective (m x) ∧ Function.Bijective (fun y => m y x)) ∧
    CIdentity m ∧ (∃ x y, ¬ FlexAt m x y) ∧
    Function.Injective i ∧ i 0 = d ∧ (∀ a b, i (a + b) = m (i a) (i b)) ∧
    Function.Surjective π ∧ π d = e ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
    (∀ x, π x = e ↔ ∃ a, i a = x) ∧
    (∀ x, (LeftN m x ↔ π x = e) ∧ (MiddleN m x ↔ π x = e) ∧ (RightN m x ↔ π x = e))

/-- Bool with false as zero and xor as addition. No finiteness assumption. -/
def HasCharacter (e : Q) (q : Q → Q → Q) : Prop :=
  ∃ h : Q → Bool, h e = false ∧ (∃ x, h x = true) ∧
    ∀ x y, h (q x y) = (if h x then !(h y) else h y)

def Target (K : Type u) [AddCommGroup K] (e : Q) (q : Q → Q → Q) : Prop :=
  (∀ a : K, a + a = 0) → MoreThanTwo (0 : K) → Steiner e q → MoreThanTwo e →
    (Realized K e q ↔ HasCharacter e q)

/-- The image of a multiplicative map into any group contains the identity,
is closed under multiplication, consists of self-inverse elements,
and commutes pairwise. -/
theorem image_laws {G : Type w} [Group G] {e : Q} {q : Q → Q → Q}
    (s : Steiner e q) (φ : Q → G) (hom : ∀ x y, φ (q x y) = φ x * φ y) :
    φ e = 1 ∧ (∀ x y, ∃ z, φ z = φ x * φ y) ∧
    (∀ x, φ x * φ x = 1) ∧ (∀ x y, φ x * φ y = φ y * φ x) := by
  have one : φ e = 1 := by
    apply mul_left_cancel (a := φ e)
    rw [← hom, s.unit, mul_one]
  refine ⟨one, fun x y => ⟨q x y, hom x y⟩, ?_, ?_⟩
  · intro x
    rw [← hom, s.square, one]
  · intro x y
    rw [← hom, ← hom, s.comm x y]

theorem exclude {m : C → C → C} {x y : C} (h : ¬ FlexAt m x y) (g : ¬ FlexAt m y x) :
    ¬ LeftN m x ∧ ¬ MiddleN m x ∧ ¬ RightN m x :=
  ⟨fun l => h (l y x).symm, fun k => g (k y y).symm, fun r => h (r x y).symm⟩

variable {e : Q} {q : Q → Q → Q} {φ : Q → K → K} {f : Q → Q → K}

def mul (q : Q → Q → Q) (φ : Q → K → K) (f : Q → Q → K) (x y : Q × K) : Q × K :=
  (q x.1 y.1, x.2 + φ x.1 y.2 + f x.1 y.1)

/-- Two binary identities imply the global C-identity; the three quotient
coordinates may come from different blocks. -/
theorem c_identity (s : Steiner e q) (addφ : ∀ x a b, φ x (a + b) = φ x a + φ x b)
    (act : ∀ x y a, φ (q x y) a = φ x (φ y a)) (one : ∀ a, φ e a = a)
    (col : ∀ x y, f x y + f (q x y) y = φ x (f y y))
    (row : ∀ y z, φ y (f y z) + f y (q y z) = f y y) : CIdentity (mul q φ f) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
  have right : q (q x y) y = x := by rw [s.comm (q x y) y, s.comm x y, s.alt]
  have inv : φ y (φ y c) = c := by rw [← act, s.square, one]
  have fac : φ x (φ y (f y z)) + φ x (f y (q y z)) = f x y + f (q x y) y := by
    rw [← addφ, row, col]
  refine Prod.ext ?_ ?_
  · change q x (q y (q y z)) = q (q (q x y) y) z
    rw [s.alt, right]
  · simp only [mul, s.alt, right, addφ, act, inv]
    calc
      _ = (a + φ x b + φ x (φ y b) + φ x c + f x z) +
          (φ x (φ y (f y z)) + φ x (f y (q y z))) := by abel
      _ = _ := by rw [fac]; abel

/-- Eliminate two arbitrary fiber coordinates. -/
theorem flex_iff (s : Steiner e q) (addφ : ∀ x a b, φ x (a + b) = φ x a + φ x b)
    (act : ∀ x y a, φ (q x y) a = φ x (φ y a)) (f : Q → Q → K) (x y : Q) (a b : K) :
    FlexAt (mul q φ f) (x, a) (y, b) ↔
      φ x (f y x) + f x (q x y) = f x y + f (q x y) x := by
  let t := a + φ x b + φ x (φ y a)
  have l : mul q φ f (x, a) (mul q φ f (y, b) (x, a)) =
      (y, t + (φ x (f y x) + f x (q x y))) := by
    refine Prod.ext ?_ ?_
    · change q x (q y x) = y
      rw [s.comm y x, s.alt]
    · change a + φ x (b + φ y a + f y x) + f x (q y x) = t + _
      rw [s.comm y x, addφ, addφ]
      dsimp [t]
      abel
  have r : mul q φ f (mul q φ f (x, a) (y, b)) (x, a) =
      (y, t + (f x y + f (q x y) x)) := by
    refine Prod.ext ?_ ?_
    · change q (q x y) x = y
      rw [s.comm (q x y) x, s.alt]
    · change a + φ x b + f x y + φ (q x y) a + f (q x y) x = t + _
      rw [act]
      dsimp [t]
      abel
  unfold FlexAt
  rw [l, r]
  constructor
  · intro h
    exact add_left_cancel (Prod.mk.inj h).2
  · intro h
    rw [h]

/-- Any even point and odd point in a mixed block, in either orientation. -/
theorem mixed_pair (s : Steiner e q) (addφ : ∀ x a b, φ x (a + b) = φ x a + φ x b)
    (act : ∀ x y a, φ (q x y) a = φ x (φ y a)) {A B : K} (aa : A + A = 0) (ne : A ≠ B)
    {p t : Q} (even : ∀ a, φ p a = a) (odd : φ t A = B)
    (edges : (f p t = 0 ∧ f t p = B ∧ f p (q p t) = A ∧ f (q p t) p = 0 ∧
               f t (q p t) = A ∧ f (q p t) t = 0) ∨
             (f p t = A ∧ f t p = 0 ∧ f p (q p t) = 0 ∧ f (q p t) p = B ∧
               f t (q p t) = 0 ∧ f (q p t) t = A)) (a b : K) :
    ¬ FlexAt (mul q φ f) (p, a) (t, b) ∧ ¬ FlexAt (mul q φ f) (t, b) (p, a) := by
  have ab : A + B ≠ 0 := fun h => ne (add_left_cancel (aa.trans h.symm))
  have ba : B + A ≠ 0 := by rw [add_comm]; exact ab
  have zero : φ t 0 = 0 := by
    have h := addφ t 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero (φ t 0)).trans h).symm
  rw [flex_iff s addφ act, flex_iff s addφ act f t p, s.comm t p]
  rcases edges with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  · simp only [h₁, h₂, h₃, h₄, h₅, h₆, even, zero, add_zero, zero_add]
    exact ⟨ba, ne⟩
  · simp only [h₁, h₂, h₃, h₄, h₅, h₆, even, odd, add_zero, zero_add]
    exact ⟨Ne.symm ab, Ne.symm ne⟩

end CLoop58.Criterion
