module

public import Proofs.CLoop58CriterionCore
public import Mathlib.Algebra.Group.End

/-! Action: construct nucleus and quotient actions from the translations in `Realized`.
The three nucleus laws justify the additive, multiplicative, and flexibility arguments.
This module does not prove the full criterion. -/

@[expose] public section

namespace CLoop58.Criterion.Action

universe u v

structure Frame (K : Type u) [AddCommGroup K] {Q : Type v} (e : Q) (q : Q → Q → Q) where
  D : Type (max u v)
  d : D
  m : D → D → D
  i : K → D
  π : D → Q
  s : Steiner e q
  unit : ∀ x, m d x = x ∧ m x d = x
  bij : ∀ x, Function.Bijective (m x) ∧ Function.Bijective (fun y => m y x)
  cId : CIdentity m
  nonflex : ∃ x y, ¬ FlexAt m x y
  i_inj : Function.Injective i
  i_zero : i 0 = d
  i_add : ∀ a b, i (a + b) = m (i a) (i b)
  π_surj : Function.Surjective π
  π_d : π d = e
  π_mul : ∀ x y, π (m x y) = q (π x) (π y)
  ker : ∀ x, π x = e ↔ ∃ a, i a = x
  nuc : ∀ x, (LeftN m x ↔ π x = e) ∧ (MiddleN m x ↔ π x = e) ∧ (RightN m x ↔ π x = e)

variable {K : Type u} [AddCommGroup K] {Q : Type v} {e : Q} {q : Q → Q → Q}

theorem q_left_cancel (s : Steiner e q) {x y z : Q} (h : q x y = q x z) : y = z := by
  have h2 := congrArg (q x) h
  rwa [s.alt, s.alt] at h2

theorem q_right_cancel (s : Steiner e q) {x y z : Q} (h : q y x = q z x) : y = z := by
  apply q_left_cancel s (x := x)
  exact (s.comm x y).trans (h.trans (s.comm z x))

namespace Frame

variable (F : Frame K e q)

theorem pi_i (b : K) : F.π (F.i b) = e := (F.ker _).2 ⟨b, rfl⟩

theorem leftN (k : K) : LeftN F.m (F.i k) := ((F.nuc (F.i k)).1).2 (F.pi_i k)

theorem midN (k : K) : MiddleN F.m (F.i k) := ((F.nuc (F.i k)).2.1).2 (F.pi_i k)

theorem rightN (k : K) : RightN F.m (F.i k) := ((F.nuc (F.i k)).2.2).2 (F.pi_i k)

/-- Solve `uX = X i(a)`, then use projection and right cancellation to place `u` in the kernel. -/
theorem act_exists (X : F.D) (a : K) : ∃ b, F.m X (F.i a) = F.m (F.i b) X := by
  obtain ⟨u, hu⟩ := (F.bij X).2.surjective (F.m X (F.i a))
  have h := congrArg F.π hu
  rw [F.π_mul, F.π_mul, F.pi_i, F.s.comm (F.π X) e, F.s.unit] at h
  have hπu : F.π u = e := q_right_cancel F.s (h.trans (F.s.unit _).symm)
  obtain ⟨b, hb⟩ := (F.ker u).1 hπu
  exact ⟨b, by rw [hb]; exact hu.symm⟩

noncomputable def actFun (X : F.D) (a : K) : K :=
  Classical.choose (F.act_exists X a)

theorem act_spec (X : F.D) (a : K) : F.m X (F.i a) = F.m (F.i (F.actFun X a)) X :=
  Classical.choose_spec (F.act_exists X a)

/-- Reassociate using the middle, right, and left nucleus laws, in that order. -/
theorem actFun_add (X : F.D) (a b : K) :
    F.actFun X (a + b) = F.actFun X a + F.actFun X b := by
  have key : F.m (F.i (F.actFun X (a + b))) X = F.m (F.i (F.actFun X a + F.actFun X b)) X := by
    rw [← F.act_spec X (a + b), F.i_add a b,
      ← F.midN a X (F.i b), F.act_spec X a,
      F.rightN b (F.i (F.actFun X a)) X, F.act_spec X b,
      ← F.leftN (F.actFun X a) (F.i (F.actFun X b)) X, ← F.i_add]
  exact F.i_inj ((F.bij X).2.injective key)

theorem actFun_zero (X : F.D) : F.actFun X 0 = 0 := by
  have h := F.actFun_add X 0 0
  rw [add_zero] at h
  have h2 : F.actFun X 0 + 0 = F.actFun X 0 + F.actFun X 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- For surjectivity, solve `Xu = i(b)X` using the surjectivity of left translation. -/
theorem actFun_bijective (X : F.D) : Function.Bijective (F.actFun X) := by
  constructor
  · intro a₁ a₂ hab
    have h1 : F.m X (F.i a₁) = F.m X (F.i a₂) := by rw [F.act_spec, F.act_spec, hab]
    exact F.i_inj ((F.bij X).1.injective h1)
  · intro b
    obtain ⟨u, hu⟩ := (F.bij X).1.surjective (F.m (F.i b) X)
    have hπu : F.π u = e := by
      have h := congrArg F.π hu
      rw [F.π_mul, F.π_mul, F.pi_i, F.s.unit] at h
      apply q_left_cancel F.s (x := F.π X)
      simpa only [F.s.comm (F.π X) e, F.s.unit] using h
    obtain ⟨a, ha⟩ := (F.ker u).1 hπu
    refine ⟨a, ?_⟩
    have h2 : F.m (F.i (F.actFun X a)) X = F.m (F.i b) X := by
      rw [← F.act_spec X a, ha]
      exact hu
    exact F.i_inj ((F.bij X).2.injective h2)

noncomputable def actEquiv (X : F.D) : K ≃+ K :=
  AddEquiv.ofBijective
    ({ toFun := F.actFun X
       map_zero' := F.actFun_zero X
       map_add' := F.actFun_add X } : K →+ K) (F.actFun_bijective X)

theorem actEquiv_apply (X : F.D) (a : K) : F.actEquiv X a = F.actFun X a := rfl

/-- Reassociate using the right, middle, and left nucleus laws, in that order. -/
theorem actFun_mul (X Y : F.D) (a : K) :
    F.actFun (F.m X Y) a = F.actFun X (F.actFun Y a) := by
  have key : F.m (F.i (F.actFun (F.m X Y) a)) (F.m X Y) =
      F.m (F.i (F.actFun X (F.actFun Y a))) (F.m X Y) := by
    rw [← F.act_spec (F.m X Y) a, F.rightN a X Y, F.act_spec Y a,
      ← F.midN (F.actFun Y a) X Y, F.act_spec X (F.actFun Y a),
      F.leftN (F.actFun X (F.actFun Y a)) X Y]
  exact F.i_inj ((F.bij (F.m X Y)).2.injective key)

theorem actEquiv_mul_apply (X Y : F.D) (a : K) :
    F.actEquiv (F.m X Y) a = F.actEquiv X (F.actEquiv Y a) := F.actFun_mul X Y a

theorem actFun_kernel (k a : K) : F.actFun (F.i k) a = a := by
  have h : F.m (F.i k) (F.i a) = F.m (F.i (F.actFun (F.i k) a)) (F.i k) := F.act_spec (F.i k) a
  rw [← F.i_add, ← F.i_add] at h
  have h2 : k + a = F.actFun (F.i k) a + k := F.i_inj h
  have h3 : a + k = F.actFun (F.i k) a + k := by rw [add_comm a k]; exact h2
  exact (add_right_cancel h3).symm

theorem actFun_unit (a : K) : F.actFun F.d a = a := by
  have h1 : F.m F.d (F.i a) = F.i a := (F.unit (F.i a)).1
  have h2 : F.m (F.i (F.actFun F.d a)) F.d = F.i (F.actFun F.d a) := (F.unit _).2
  have h := F.act_spec F.d a
  rw [h1, h2] at h
  exact (F.i_inj h).symm

theorem actFun_same_pi {X X' : F.D} (hπ : F.π X' = F.π X) (a : K) :
    F.actFun X' a = F.actFun X a := by
  obtain ⟨u, hu⟩ := (F.bij X).2.surjective X'
  have hπu : F.π u = e := by
    have h := congrArg F.π hu
    rw [F.π_mul, hπ] at h
    exact q_right_cancel F.s (h.trans (F.s.unit _).symm)
  obtain ⟨k, hk⟩ := (F.ker u).1 hπu
  have hX' : X' = F.m (F.i k) X := by rw [← hu, ← hk]
  rw [hX', F.actFun_mul, F.actFun_kernel]

theorem exists_kernel_factor {A B : F.D} (hπ : F.π A = F.π B) : ∃ k, A = F.m (F.i k) B := by
  obtain ⟨u, hu⟩ := (F.bij B).2.surjective A
  have hπu : F.π u = e := by
    have h := congrArg F.π hu
    rw [F.π_mul, hπ] at h
    exact q_right_cancel F.s (h.trans (F.s.unit _).symm)
  obtain ⟨k, hk⟩ := (F.ker u).1 hπu
  exact ⟨k, by rw [← hu, ← hk]⟩

noncomputable def phiE (y : Q) : K ≃+ K :=
  F.actEquiv (Classical.choose (F.π_surj y))

theorem phiE_apply_same (X : F.D) (a : K) : F.phiE (F.π X) a = F.actFun X a := by
  have hX : F.π (Classical.choose (F.π_surj (F.π X))) = F.π X :=
    Classical.choose_spec (F.π_surj (F.π X))
  show F.actEquiv (Classical.choose (F.π_surj (F.π X))) a = F.actFun X a
  rw [F.actEquiv_apply]
  exact F.actFun_same_pi hX a

theorem phiE_mul_apply (x y : Q) (a : K) :
    F.phiE (q x y) a = F.phiE x (F.phiE y a) := by
  obtain ⟨X, hX⟩ := F.π_surj x
  obtain ⟨Y, hY⟩ := F.π_surj y
  have hπ : F.π (F.m X Y) = q x y := by rw [F.π_mul, hX, hY]
  rw [← hπ, F.phiE_apply_same, F.actFun_mul, ← F.phiE_apply_same X (F.actFun Y a),
    ← F.phiE_apply_same Y a, hX, hY]

theorem phiE_one_apply (a : K) : F.phiE e a = a := by
  have h := F.phiE_apply_same F.d a
  rw [F.π_d] at h
  exact h.trans (F.actFun_unit a)

theorem phiE_one : F.phiE e = AddEquiv.refl K := by
  ext a
  exact F.phiE_one_apply a

theorem kernel_comm_of_trivial (htriv : ∀ X a, F.actFun X a = a) (Y : F.D) (k : K) :
    F.m Y (F.i k) = F.m (F.i k) Y := by
  rw [F.act_spec Y k, htriv]

/-- Derive both alternative laws from the C identity and explicitly reassociate nucleus factors. -/
theorem flex_of_trivial (hK : ∀ a : K, a + a = 0)
    (htriv : ∀ X a, F.actFun X a = a) (X Y : F.D) : FlexAt F.m X Y := by
  have altB : ∀ U V : F.D, F.m (F.m U V) V = F.m U (F.m V V) := by
    intro U V
    have h := F.cId U V F.d
    rw [(F.unit _).2, (F.unit _).2] at h
    exact h.symm
  have altA : ∀ U V : F.D, F.m U (F.m U V) = F.m (F.m U U) V := by
    intro U V
    have h := F.cId F.d U V
    rw [(F.unit _).1, (F.unit _).1] at h
    exact h
  have hπ : F.π (F.m Y X) = F.π (F.m X Y) := by
    rw [F.π_mul, F.π_mul, F.s.comm]
  obtain ⟨k, hk⟩ := F.exists_kernel_factor hπ
  have hk2 : F.m (F.i k) (F.i k) = F.d := by
    rw [← F.i_add, hK k, F.i_zero]
  have hkXY : F.m X Y = F.m (F.i k) (F.m Y X) := by
    have h1 : F.m (F.i k) (F.m Y X) = F.m (F.i k) (F.m (F.i k) (F.m X Y)) := by rw [hk]
    have h2 : F.m (F.i k) (F.m (F.i k) (F.m X Y)) = F.m (F.m (F.i k) (F.i k)) (F.m X Y) :=
      (F.leftN k (F.i k) (F.m X Y)).symm
    rw [h2, hk2, (F.unit _).1] at h1
    exact h1.symm
  have hXXπ : F.π (F.m X X) = e := by
    rw [F.π_mul, F.s.square]
  obtain ⟨k₂, hk₂⟩ := (F.ker (F.m X X)).1 hXXπ
  have hswap : F.m (F.m X X) Y = F.m Y (F.m X X) := by
    rw [← hk₂]
    exact (F.kernel_comm_of_trivial htriv Y k₂).symm
  have step1 : F.m X (F.m (F.i k) (F.m X Y)) = F.m (F.i k) (F.m X (F.m X Y)) := by
    rw [← F.midN k X (F.m X Y), F.act_spec X k, htriv, F.leftN k X (F.m X Y)]
  change F.m X (F.m Y X) = F.m (F.m X Y) X
  calc
    _ = F.m X (F.m (F.i k) (F.m X Y)) := congrArg (F.m X) hk
    _ = F.m (F.i k) (F.m X (F.m X Y)) := step1
    _ = F.m (F.i k) (F.m (F.m X X) Y) := congrArg (F.m (F.i k)) (altA X Y)
    _ = F.m (F.i k) (F.m Y (F.m X X)) := congrArg (F.m (F.i k)) hswap
    _ = F.m (F.i k) (F.m (F.m Y X) X) := congrArg (F.m (F.i k)) (altB Y X).symm
    _ = F.m (F.m (F.i k) (F.m Y X)) X := (F.leftN k (F.m Y X) X).symm
    _ = _ := congrArg (fun Z => F.m Z X) hkXY.symm

theorem exists_nontrivial_action (hK : ∀ a : K, a + a = 0) :
    ∃ y a, F.phiE y a ≠ a := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨X, Y, hXY⟩ := F.nonflex
  have htriv : ∀ Z a, F.actFun Z a = a := by
    intro Z a
    rw [← F.phiE_apply_same Z a]
    exact hcon (F.π Z) a
  exact hXY (F.flex_of_trivial hK htriv X Y)

end Frame

theorem frame_nonempty (s : Steiner e q) (hr : Realized K e q) :
    Nonempty (Frame K e q) := by
  obtain ⟨D, d, m, i, π, unit, bij, cId, nonflex, i_inj, i_zero, i_add, π_surj, π_d,
    π_mul, ker, nuc⟩ := hr
  exact ⟨⟨D, d, m, i, π, s, unit, bij, cId, nonflex, i_inj, i_zero, i_add,
    π_surj, π_d, π_mul, ker, nuc⟩⟩

theorem exists_action (hK : ∀ a : K, a + a = 0) (s : Steiner e q) (hr : Realized K e q) :
    ∃ (F : Frame K e q) (phi : Q → (K ≃+ K)),
      (∀ X a, phi (F.π X) a = F.actFun X a) ∧
      (∀ x y a, phi (q x y) a = phi x (phi y a)) ∧
      (∀ a, phi e a = a) ∧
      (∃ y a, phi y a ≠ a) := by
  obtain ⟨F⟩ := frame_nonempty s hr
  exact ⟨F, F.phiE, F.phiE_apply_same, F.phiE_mul_apply, F.phiE_one_apply,
    F.exists_nontrivial_action hK⟩

end CLoop58.Criterion.Action
