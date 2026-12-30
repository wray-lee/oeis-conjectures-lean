import Proofs.DetDefs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Determining number of zero-divisor graphs of B x F_2^m

For a rigid atomless Boolean ring B and m : Nat, the determining number of the
zero-divisor graph of the product Boolean ring B x (Fin m -> ZMod 2) is ceil(log_2 m).
-/

namespace ZeroDivDet

/-- The Boolean ring `Fin m → ZMod 2`. -/
abbrev F2Vec (m : Nat) := Fin m → ZMod 2

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma single_apply_self (m : Nat) (i : Fin m) :
    (Pi.single i (1 : ZMod 2) : F2Vec m) i = 1 :=
  Pi.single_eq_same i 1

private lemma single_apply_of_ne (m : Nat) {i j : Fin m} (c : ZMod 2) (h : j ≠ i) :
    (Pi.single i c : F2Vec m) j = 0 :=
  Pi.single_eq_of_ne (M := fun _ : Fin m => ZMod 2) h c

instance instBooleanRingZModTwo : BooleanRing (ZMod 2) where
  __ := (inferInstance : Ring (ZMod 2))
  isIdempotentElem a := by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl

instance instBooleanRingF2Vec (m : Nat) : BooleanRing (F2Vec m) where
  __ := (inferInstance : Ring (F2Vec m))
  isIdempotentElem a := by
    funext i
    exact BooleanRing.mul_self (a i)

instance instBooleanRingProd (A D : Type*) [BooleanRing A] [BooleanRing D] :
    BooleanRing (A × D) where
  __ := (inferInstance : Ring (A × D))
  isIdempotentElem a :=
    Prod.ext (BooleanRing.mul_self a.1) (BooleanRing.mul_self a.2)

variable {B : Type*} [BooleanRing B] {m : Nat}

private def IsAtomR (x : B × F2Vec m) : Prop :=
  x ≠ 0 ∧ ∀ y : B × F2Vec m, y * x = y → y = 0 ∨ y = x

private lemma single_snd_ne_zero (i : Fin m) :
    ((0 : B), (Pi.single i (1 : ZMod 2) : F2Vec m)) ≠ (0 : B × F2Vec m) := by
  intro h
  have h1 : (Pi.single i (1 : ZMod 2) : F2Vec m) i = (0 : F2Vec m) i := by
    simpa using congrFun (congrArg Prod.snd h) i
  rw [single_apply_self] at h1
  simp at h1

private lemma atom_iff (hat : ∀ x : B, x ≠ 0 → ∃ y : B, y ≠ 0 ∧ y ≠ x ∧ y * x = y)
    (x : B × F2Vec m) :
    IsAtomR x ↔ x.1 = 0 ∧ ∃ i : Fin m, x.2 = Pi.single i (1 : ZMod 2) := by
  constructor
  · rintro ⟨hx0, hmin⟩
    have hb : x.1 = 0 := by
      by_contra hb
      obtain ⟨y, hy0, hyx, hymul⟩ := hat x.1 hb
      have hz : ((y, (0 : F2Vec m))) * x = (y, (0 : F2Vec m)) := by
        apply Prod.ext
        · simp [hymul]
        · simp
      rcases hmin _ hz with h0 | hx
      · exact hy0 (congrArg Prod.fst h0)
      · exact hyx (congrArg Prod.fst hx)
    refine ⟨hb, ?_⟩
    have hs : x.2 ≠ 0 := by
      intro h
      exact hx0 (Prod.ext hb h)
    obtain ⟨i, hi⟩ : ∃ i, x.2 i ≠ 0 := by
      by_contra h
      exact hs (funext fun j => by by_contra hj; exact h ⟨j, hj⟩)
    rcases zmod_two_eq_zero_or_one (x.2 i) with h0i | h1i
    · exact absurd h0i hi
    refine ⟨i, ?_⟩
    have hno : ∀ j, j ≠ i → x.2 j = 0 := by
      intro j hj
      by_contra hxj
      rcases zmod_two_eq_zero_or_one (x.2 j) with h0j | h1j
      · exact hxj h0j
      have hz : ((0 : B), (Pi.single j (1 : ZMod 2) : F2Vec m)) * x =
          ((0 : B), (Pi.single j (1 : ZMod 2) : F2Vec m)) := by
        apply Prod.ext
        · simp
        · funext k
          simp only [Prod.snd_mul, Pi.mul_apply]
          by_cases hk : k = j
          · subst hk; rw [single_apply_self]; simp [h1j]
          · rw [single_apply_of_ne m 1 hk]; simp
      rcases hmin _ hz with h0 | hx
      · exact single_snd_ne_zero j h0
      · have hcontra : (0 : ZMod 2) = 1 := by
          have h1 := congrFun (congrArg Prod.snd hx) i
          change (Pi.single j (1 : ZMod 2) : F2Vec m) i = x.2 i at h1
          rw [single_apply_of_ne m 1 (Ne.symm hj), h1i] at h1
          exact h1
        exact zmod_two_one_ne_zero hcontra.symm
    funext j
    by_cases hji : j = i
    · subst hji
      rw [single_apply_self, h1i]
    · rw [single_apply_of_ne m 1 hji, hno j hji]
  · rintro ⟨hb, i, hi⟩
    constructor
    · intro h0
      have h1 : (Pi.single i (1 : ZMod 2) : F2Vec m) i = (0 : F2Vec m) i := by
        have := congrFun (congrArg Prod.snd h0) i
        rw [hi] at this
        exact this
      rw [single_apply_self] at h1
      simp at h1
    · intro y hy
      have hy1 : y.1 = 0 := by
        have h := congrArg Prod.fst hy
        simp only [Prod.fst_mul, hb, mul_zero] at h
        exact h.symm
      have hy2 : y.2 = y.2 * x.2 := by
        have h := congrArg Prod.snd hy
        simp only [Prod.snd_mul] at h
        exact h.symm
      rw [hi] at hy2
      have hoff : ∀ j, j ≠ i → y.2 j = 0 := by
        intro j hj
        have h := congrFun hy2 j
        simp only [Pi.mul_apply] at h
        rw [single_apply_of_ne m 1 hj, mul_zero] at h
        exact h
      have hyfun : y.2 = Pi.single i (y.2 i) := by
        funext j
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same]
        · rw [single_apply_of_ne m (y.2 i) hji, hoff j hji]
      rcases zmod_two_eq_zero_or_one (y.2 i) with hvi | hvi
      · left
        refine Prod.ext hy1 ?_
        rw [hyfun, hvi]
        funext j
        rw [Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      · right
        refine Prod.ext ?_ ?_
        · rw [hy1, hb]
        · rw [hi, hyfun, hvi]

/-- The ring automorphism of `B x F_2^m` permuting the coordinates. -/
private def permEquiv (τ : Equiv.Perm (Fin m)) : (B × F2Vec m) ≃+* (B × F2Vec m) where
  toFun x := (x.1, x.2 ∘ τ)
  invFun x := (x.1, x.2 ∘ τ.symm)
  left_inv x := by
    refine Prod.ext rfl (funext fun i => ?_)
    show x.2 (τ (τ.symm i)) = x.2 i
    rw [τ.apply_symm_apply]
  right_inv x := by
    refine Prod.ext rfl (funext fun i => ?_)
    show x.2 (τ.symm (τ i)) = x.2 i
    rw [τ.symm_apply_apply]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma map_atom (f : (B × F2Vec m) ≃+* (B × F2Vec m)) {x : B × F2Vec m} (hx : IsAtomR x) :
    IsAtomR (f x) := by
  refine ⟨fun h => hx.1 (f.injective (h.trans (map_zero f).symm)), fun y hy => ?_⟩
  have h1 : f.symm y * x = f.symm y := by
    have := congrArg f.symm hy
    rwa [map_mul, f.symm_apply_apply] at this
  rcases hx.2 _ h1 with h | h
  · left
    have := congrArg f h
    rwa [f.apply_symm_apply, map_zero] at this
  · right
    have := congrArg f h
    rwa [f.apply_symm_apply] at this

/-- Every ring automorphism of `B x F_2^m` only permutes the coordinates of `F_2^m`. -/
private lemma ringEquiv_form (hat : ∀ x : B, x ≠ 0 → ∃ y : B, y ≠ 0 ∧ y ≠ x ∧ y * x = y)
    (hrig : ∀ e : B ≃+* B, ∀ x, e x = x) (f : (B × F2Vec m) ≃+* (B × F2Vec m)) :
    ∃ τ : Equiv.Perm (Fin m), ∀ x, f x = (x.1, x.2 ∘ τ) := by
  let δ : Fin m → B × F2Vec m := fun i => (0, Pi.single i 1)
  have hatom : ∀ i, IsAtomR (δ i) := fun i => (atom_iff hat _).2 ⟨rfl, i, rfl⟩
  have himg : ∀ i, ∃ j, f (δ i) = δ j := by
    intro i
    obtain ⟨h1, j, hj⟩ := (atom_iff hat _).1 (map_atom f (hatom i))
    exact ⟨j, Prod.ext h1 hj⟩
  choose σ hσ using himg
  have σinj : Function.Injective σ := by
    intro i j h
    have h1 : δ i = δ j := f.injective (by rw [hσ, hσ, h])
    by_contra hne
    have h2 := congrFun (congrArg Prod.snd h1) i
    change (Pi.single i (1 : ZMod 2) : F2Vec m) i = (Pi.single j (1 : ZMod 2) : F2Vec m) i at h2
    rw [single_apply_self, single_apply_of_ne m 1 hne] at h2
    exact zmod_two_one_ne_zero h2
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 σinj)
  have hπ : ∀ i, π i = σ i := fun _ => rfl
  have hmul : ∀ (x : B × F2Vec m) i, x.2 i = 1 → x * δ i = δ i := by
    intro x i h
    refine Prod.ext (mul_zero _) (funext fun k => ?_)
    show x.2 k * (Pi.single i (1 : ZMod 2) : F2Vec m) k = (Pi.single i (1 : ZMod 2) : F2Vec m) k
    by_cases hk : k = i
    · rw [hk, h, one_mul]
    · rw [single_apply_of_ne m 1 hk, mul_zero]
  have hmul0 : ∀ (x : B × F2Vec m) i, x.2 i = 0 → x * δ i = 0 := by
    intro x i h
    refine Prod.ext (mul_zero _) (funext fun k => ?_)
    show x.2 k * (Pi.single i (1 : ZMod 2) : F2Vec m) k = 0
    by_cases hk : k = i
    · rw [hk, h, zero_mul]
    · rw [single_apply_of_ne m 1 hk, mul_zero]
  have hcoord : ∀ (x : B × F2Vec m) i, (f x).2 (σ i) = x.2 i := by
    intro x i
    have key : ((f x) * δ (σ i)).2 (σ i) = (f x).2 (σ i) := by
      show (f x).2 (σ i) * (Pi.single (σ i) (1 : ZMod 2) : F2Vec m) (σ i) = (f x).2 (σ i)
      rw [single_apply_self, mul_one]
    rw [← key, ← hσ, ← map_mul]
    rcases zmod_two_eq_zero_or_one (x.2 i) with h | h
    · rw [hmul0 x i h, map_zero, h]
      rfl
    · rw [hmul x i h, hσ, h]
      exact single_apply_self m (σ i)
  have hsnd : ∀ x : B × F2Vec m, (f x).2 = x.2 ∘ π.symm := by
    intro x
    funext j
    have := hcoord x (π.symm j)
    rwa [← hπ, π.apply_symm_apply] at this
  -- the complement of the sum of the atoms is fixed
  have h01 : f (0, 1) = (0, 1) := by
    refine Prod.ext ?_ ?_
    · have hsum : ((0 : B), (1 : F2Vec m)) = ∑ i : Fin m, δ i := by
        refine Prod.ext ?_ ?_
        · show (0 : B) = AddMonoidHom.fst B (F2Vec m) (∑ i, δ i)
          rw [map_sum]
          exact Finset.sum_const_zero.symm
        · show (1 : F2Vec m) = AddMonoidHom.snd B (F2Vec m) (∑ i, δ i)
          rw [map_sum]
          exact (Finset.univ_sum_single (1 : F2Vec m)).symm
      rw [hsum, map_sum]
      show AddMonoidHom.fst B (F2Vec m) (∑ i, f (δ i))
        = AddMonoidHom.fst B (F2Vec m) (∑ i, δ i)
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hσ]; rfl
    · rw [hsnd]
      rfl
  have h10 : f (1, 0) = (1, 0) := by
    have h1 : ((1 : B), (0 : F2Vec m)) = 1 - (0, 1) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [h1, map_sub, map_one, h01]
  have hb0 : ∀ (g : (B × F2Vec m) ≃+* (B × F2Vec m)), g (1, 0) = (1, 0) →
      ∀ b : B, g (b, 0) = ((g (b, 0)).1, 0) := by
    intro g hg b
    have h1 : ((b, (0 : F2Vec m)) : B × F2Vec m) = (b, 0) * (1, 0) := by
      refine Prod.ext ?_ ?_ <;> simp
    refine Prod.ext rfl ?_
    have h2 : g (b, 0) = g (b, 0) * (1, 0) := by
      rw [← hg, ← map_mul, ← h1]
    rw [h2]
    exact mul_zero _
  have h10' : f.symm (1, 0) = (1, 0) := by
    have := congrArg f.symm h10
    rw [f.symm_apply_apply] at this
    exact this.symm
  let g : B ≃+* B :=
    { toFun := fun b => (f (b, 0)).1
      invFun := fun b => (f.symm (b, 0)).1
      left_inv := fun b => by
        show (f.symm ((f (b, 0)).1, 0)).1 = b
        rw [← hb0 f h10 b, f.symm_apply_apply]
      right_inv := fun b => by
        show (f ((f.symm (b, 0)).1, 0)).1 = b
        rw [← hb0 f.symm h10' b, f.apply_symm_apply]
      map_mul' := fun a b => by
        show (f (a * b, 0)).1 = (f (a, 0)).1 * (f (b, 0)).1
        have h1 : ((a * b, (0 : F2Vec m)) : B × F2Vec m) = (a, 0) * (b, 0) := by
          refine Prod.ext ?_ ?_ <;> simp
        rw [h1, map_mul]
        rfl
      map_add' := fun a b => by
        show (f (a + b, 0)).1 = (f (a, 0)).1 + (f (b, 0)).1
        have h1 : ((a + b, (0 : F2Vec m)) : B × F2Vec m) = (a, 0) + (b, 0) := by
          refine Prod.ext ?_ ?_ <;> simp
        rw [h1, map_add]
        rfl }
  have hfst0 : ∀ s : F2Vec m, (f (0, s)).1 = 0 := by
    intro s
    have h1 : ((0 : B), s) = (0, s) * (0, 1) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [h1, map_mul, h01]
    exact mul_zero _
  refine ⟨π.symm, fun x => Prod.ext ?_ (hsnd x)⟩
  have h1 : x = (x.1, 0) + (0, x.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  have h2 : (f (x.1, 0)).1 = x.1 := hrig g x.1
  calc (f x).1 = (f ((x.1, 0) + (0, x.2))).1 := by rw [← h1]
    _ = x.1 := by rw [map_add, Prod.fst_add, h2, hfst0, add_zero]

/-- The determining number of the zero-divisor graph of `B x F_2^m` is `ceil (log_2 m)`. -/
theorem detNum_prod_fin (B : Type*) [BooleanRing B]
    (hat : ∀ x : B, x ≠ 0 → ∃ y : B, y ≠ 0 ∧ y ≠ x ∧ y * x = y)
    (hrig : ∀ e : B ≃+* B, ∀ x, e x = x) (m : ℕ) :
    detNum (zeroDivGraph (B × (Fin m → ZMod 2))) = (Nat.clog 2 m : ℕ∞) := by
  have form : ∀ φ : zeroDivGraph (B × F2Vec m) ≃g zeroDivGraph (B × F2Vec m),
      ∃ τ : Equiv.Perm (Fin m), ∀ u : ZeroDiv (B × F2Vec m),
        (φ u).1 = (u.1.1, u.1.2 ∘ τ) := by
    intro φ
    obtain ⟨τ, hτ⟩ := ringEquiv_form hat hrig (ringEquivOfZeroDivAut φ)
    exact ⟨τ, fun u => (ringEquivOfZeroDivAut_apply φ u).symm.trans (hτ u.1)⟩
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : Nat.clog 2 m = 0 := Nat.clog_of_right_le_one (by omega) 2
    rw [h0, Nat.cast_zero]
    refine detNum_eq_zero_of_trivial_aut fun φ u => Subtype.ext ?_
    obtain ⟨τ, hτ⟩ := form φ
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 (by omega)
    rw [hτ u]
    refine Prod.ext rfl (funext fun i => ?_)
    show u.1.2 (τ i) = u.1.2 i
    rw [Subsingleton.elim (τ i) i]
  · apply le_antisymm
    · have vmem : ∀ j : Fin (Nat.clog 2 m),
          let x : B × F2Vec m := (0, fun i => if Nat.testBit i.1 j.1 then 1 else 0)
          x ≠ 0 ∧ ∃ y : B × F2Vec m, y ≠ 0 ∧ x * y = 0 := by
        intro j x
        refine (bool_mem_zeroDiv_iff x).2 ⟨fun h => ?_, fun h => ?_⟩
        · have hj : 2 ^ j.1 < m := (Nat.lt_clog_iff_pow_lt one_lt_two).1 j.2
          have h1 := congrFun (congrArg Prod.snd h) ⟨2 ^ j.1, hj⟩
          simp [x, Nat.testBit_two_pow_self] at h1
        · have h1 := congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
          simp [x, Nat.zero_testBit] at h1
      let v : Fin (Nat.clog 2 m) → ZeroDiv (B × F2Vec m) := fun j => ⟨_, vmem j⟩
      have hdet : IsDeterminingSet (zeroDivGraph (B × F2Vec m)) (Set.range v) := by
        intro φ hfix u
        obtain ⟨τ, hτ⟩ := form φ
        have hτ1 : ∀ i, τ i = i := by
          intro i
          refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
          by_cases hk : k < Nat.clog 2 m
          · have h1 : (φ (v ⟨k, hk⟩)).1 = (v ⟨k, hk⟩).1 :=
              congrArg Subtype.val (hfix _ ⟨⟨k, hk⟩, rfl⟩)
            rw [hτ] at h1
            have h2 := congrFun (congrArg Prod.snd h1) i
            change (if Nat.testBit (τ i).1 k then (1 : ZMod 2) else 0)
              = (if Nat.testBit i.1 k then 1 else 0) at h2
            cases ha : Nat.testBit (τ i).1 k <;> cases hb : Nat.testBit i.1 k <;>
              simp [ha, hb] at h2 ⊢
          · have hle : m ≤ 2 ^ k :=
              (Nat.le_pow_clog one_lt_two m).trans (Nat.pow_le_pow_right two_pos (by omega))
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (τ i).2 hle),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le i.2 hle)]
        refine Subtype.ext ?_
        rw [hτ u]
        refine Prod.ext rfl (funext fun i => ?_)
        show u.1.2 (τ i) = u.1.2 i
        rw [hτ1]
      refine (detNum_le_of_isDeterminingSet hdet).trans ?_
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simp
    · refine le_detNum_iff.2 fun S hS => ?_
      rcases S.finite_or_infinite with hfin | hinf
      swap
      · rw [hinf.encard_eq]; exact le_top
      have := hfin.fintype
      classical
      rw [Set.encard_eq_coe_toFinset_card, Nat.cast_le,
        Nat.clog_le_iff_le_pow one_lt_two]
      have inj : Function.Injective (fun (i : Fin m) (w : S) => w.1.1.2 i) := by
        intro i j h
        by_contra hne
        let τ : Equiv.Perm (Fin m) := Equiv.swap i j
        let φ := zeroDivAutOfRingEquiv (permEquiv (B := B) τ)
        have hfix : ∀ w ∈ S, φ w = w := by
          intro w hw
          refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
          show w.1.2 (τ k) = w.1.2 k
          have hij : w.1.2 i = w.1.2 j := congrFun h ⟨w, hw⟩
          by_cases hki : k = i
          · rw [hki, Equiv.swap_apply_left, hij]
          by_cases hkj : k = j
          · rw [hkj, Equiv.swap_apply_right, hij]
          rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hmem : ((0 : B), (Pi.single i 1 : F2Vec m)) ≠ 0 ∧
            ∃ y : B × F2Vec m, y ≠ 0 ∧ ((0 : B), (Pi.single i 1 : F2Vec m)) * y = 0 := by
          refine (bool_mem_zeroDiv_iff _).2 ⟨single_snd_ne_zero i, fun h1 => ?_⟩
          have h2 := congrFun (congrArg Prod.snd h1) j
          change (Pi.single i (1 : ZMod 2) : F2Vec m) j = 1 at h2
          rw [single_apply_of_ne m 1 (Ne.symm hne)] at h2
          exact zmod_two_one_ne_zero h2.symm
        have h3 := congrFun (congrArg (fun z : ZeroDiv (B × F2Vec m) => z.1.2)
          (hS φ hfix ⟨_, hmem⟩)) j
        change (Pi.single i (1 : ZMod 2) : F2Vec m) (τ j) = (Pi.single i (1 : ZMod 2) : F2Vec m) j
          at h3
        rw [show τ j = i from Equiv.swap_apply_right i j, single_apply_self,
          single_apply_of_ne m 1 (Ne.symm hne)] at h3
        exact zmod_two_one_ne_zero h3
      have := Fintype.card_le_of_injective _ inj
      simpa [Set.toFinset_card] using this

end ZeroDivDet
