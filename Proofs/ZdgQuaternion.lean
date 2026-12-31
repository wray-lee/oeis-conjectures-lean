import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Cliques in zero-divisor graphs of finite symmetric rings and of Lipschitz quaternions

The clique-number part of Open Problem 8.3 of B. A. Rather, arXiv:2603.20947v2, and more generally
the clique number of the zero-divisor graph of the Lipschitz quaternions modulo `N` for
`N = m²` or `N = 2m²`, `N ≥ 3`.
-/

namespace ZdgQuat

open Quaternion

section Pairing

variable {M : Type*} [AddCommGroup M] [Finite M] {n : ℕ} [NeZero n]

/-- The orthogonal complement of a subgroup. -/
def perp (B : M →+ M →+ ZMod n) (T : AddSubgroup M) : AddSubgroup M where
  carrier := {x | ∀ t ∈ T, B t x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb t ht
    simp [ha t ht, hb t ht]
  neg_mem' := by
    intro a ha t ht
    simp [ha t ht]

/-- For a nondegenerate pairing, the order of `T` times the order of its complement is at most
the order of the group. -/
lemma card_mul_card_perp_le (B : M →+ M →+ ZMod n)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (T : AddSubgroup M) :
    Nat.card T * Nat.card (perp B T) ≤ Nat.card M := by
  have key : Nat.card T ≤ Nat.card (M ⧸ perp B T) := by
    have : Fintype (M ⧸ perp B T) := Fintype.ofFinite _
    let f : T → AddChar (M ⧸ perp B T) ℂ := fun t =>
      (ZMod.stdAddChar (N := n)).compAddMonoidHom
        (QuotientAddGroup.lift (perp B T) (B t) (fun x hx => hx t t.2))
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      rw [← sub_eq_zero]
      apply hnd
      intro y
      have h1 := DFunLike.congr_fun hab (QuotientAddGroup.mk y)
      have h2 : B a y = B b y := ZMod.injective_stdAddChar h1
      simp [h2]
    calc Nat.card T ≤ Nat.card (AddChar (M ⧸ perp B T) ℂ) := Nat.card_le_card_of_injective f hf
      _ = Nat.card (M ⧸ perp B T) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  calc Nat.card T * Nat.card (perp B T)
      ≤ Nat.card (M ⧸ perp B T) * Nat.card (perp B T) := Nat.mul_le_mul_right _ key
    _ = Nat.card M := (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm

/-- Pairwise orthogonal nonzero elements: all but `c` of them lie in a totally isotropic
subgroup `T`, and `|T|² 2^c ≤ |M|`. -/
theorem card_orthogonal_le (B : M →+ M →+ ZMod n) (hsymm : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (C : Finset M) (h0 : (0 : M) ∉ C)
    (horth : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → B x y = 0) :
    ∃ s c : ℕ, 1 ≤ s ∧ s ^ 2 * 2 ^ c ≤ Nat.card M ∧ C.card + 1 ≤ s + c := by
  classical
  set C0 := C.filter (fun x => B x x = 0) with hC0
  set C1 := C.filter (fun x => ¬ B x x = 0) with hC1
  set T := AddSubgroup.closure (C0 : Set M) with hT
  have hperp : ∀ v, (∀ y ∈ C0, B y v = 0) → v ∈ perp B T := by
    intro v hv t ht
    have : T ≤ (B.flip v).ker := by
      rw [hT, AddSubgroup.closure_le]
      intro y hy
      exact hv y hy
    exact this ht
  have hTperp : T ≤ perp B T := by
    conv_lhs => rw [hT]
    rw [AddSubgroup.closure_le]
    intro x hx
    apply hperp
    intro y hy
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    by_cases h : y = x
    · rw [h]
      exact hx'.2
    · exact horth y hy'.1 x hx'.1 h
  have hC1perp : ∀ v ∈ C1, v ∈ perp B T := by
    intro v hv
    have hv' := Finset.mem_filter.1 hv
    apply hperp
    intro y hy
    have hy' := Finset.mem_filter.1 hy
    refine horth y hy'.1 v hv'.1 ?_
    rintro rfl
    exact hv'.2 hy'.2
  have hval : ∀ t ∈ T, ∀ S ⊆ C1, ∀ v ∈ C1,
      B v (t + ∑ w ∈ S, w) = if v ∈ S then B v v else 0 := by
    intro t ht S hS v hv
    have hvt : B v t = 0 := by
      rw [hsymm]
      exact hC1perp v hv t ht
    have hsum : ∑ w ∈ S, B v w = ∑ w ∈ S, if v = w then B v v else 0 := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      split_ifs with h
      · rw [h]
      · exact horth v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 (hS hw)).1 h
    rw [map_add, map_sum, hvt, zero_add, hsum, Finset.sum_ite_eq]
  let g : T × C1.powerset → perp B T := fun p =>
    ⟨p.1.1 + ∑ w ∈ p.2.1, w, add_mem (hTperp p.1.2)
      (sum_mem fun w hw => hC1perp w (Finset.mem_powerset.1 p.2.2 hw))⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨t, ht⟩, ⟨S, hS⟩⟩ ⟨⟨t', ht'⟩, ⟨S', hS'⟩⟩ h
    have h' : t + ∑ w ∈ S, w = t' + ∑ w ∈ S', w := congrArg Subtype.val h
    have hSS : S = S' := by
      ext v
      by_cases hv : v ∈ C1
      · have h1 := hval t ht S (Finset.mem_powerset.1 hS) v hv
        have h2 := hval t' ht' S' (Finset.mem_powerset.1 hS') v hv
        rw [h', h2] at h1
        have hne : B v v ≠ 0 := (Finset.mem_filter.1 hv).2
        by_cases a : v ∈ S <;> by_cases b : v ∈ S' <;> simp [a, b] at h1 ⊢
        · exact hne h1.symm
        · exact hne h1
      · exact iff_of_false (fun a => hv (Finset.mem_powerset.1 hS a))
          (fun a => hv (Finset.mem_powerset.1 hS' a))
    subst hSS
    have := add_right_cancel h'
    subst this
    rfl
  have hcard : Nat.card T * 2 ^ C1.card ≤ Nat.card (perp B T) := by
    have := Nat.card_le_card_of_injective g hg
    rwa [Nat.card_prod, Nat.card_eq_finsetCard, Finset.card_powerset] at this
  refine ⟨Nat.card T, C1.card, Nat.card_pos, ?_, ?_⟩
  · calc Nat.card T ^ 2 * 2 ^ C1.card = Nat.card T * (Nat.card T * 2 ^ C1.card) := by ring
      _ ≤ Nat.card T * Nat.card (perp B T) := Nat.mul_le_mul_left _ hcard
      _ ≤ Nat.card M := card_mul_card_perp_le B hnd T
  · have h1 : C0.card + 1 ≤ Nat.card T := by
      have hsub : ((insert 0 C0 : Finset M) : Set M) ⊆ (T : Set M) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact zero_mem T
        · exact AddSubgroup.subset_closure hx
      have := Nat.card_mono (Set.toFinite (T : Set M)) hsub
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (fun h => h0 (Finset.mem_filter.1 h).1)] at this
      exact this
    have h2 : C0.card + C1.card = C.card := Finset.card_filter_add_card_filter_not _
    omega

end Pairing

lemma sq_lt_two_pow (S : ℕ) (hS : 5 ≤ S) : S ^ 2 < 2 ^ S := by
  induction S, hS using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    rw [pow_succ (2 : ℕ)]
    omega

lemma sq_lt_two_pow' (d : ℕ) : (d + 2) ^ 2 < 2 ^ (d + 3) := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    have : (k + 1 + 2) ^ 2 ≤ 2 * (k + 2) ^ 2 := by nlinarith
    rw [show k + 1 + 3 = (k + 3) + 1 by ring, pow_succ (2 : ℕ) (k + 3)]
    omega

lemma add_le_of_sq_mul_two_pow_le {S s c : ℕ} (hS : 5 ≤ S) (hs : 1 ≤ s)
    (h : s ^ 2 * 2 ^ c ≤ S ^ 2) : s + c ≤ S := by
  have hsS : s ≤ S := by
    have : s ^ 2 ≤ S ^ 2 := le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos c)) h
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 this
  by_contra hcon
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsS
  have h' : s ^ 2 * 2 ^ (d + 1) ≤ (s + d) ^ 2 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))) h
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have h1 := sq_lt_two_pow (1 + d) (by omega)
    rw [Nat.add_comm d 1] at h'
    simp only [one_pow, one_mul] at h'
    omega
  · have h1 : 2 * (s + d) ≤ s * (d + 2) := by nlinarith
    have h2 : s ^ 2 * 2 ^ (d + 3) ≤ s ^ 2 * (d + 2) ^ 2 := by
      calc s ^ 2 * 2 ^ (d + 3) = 4 * (s ^ 2 * 2 ^ (d + 1)) := by ring
        _ ≤ 4 * (s + d) ^ 2 := Nat.mul_le_mul_left _ h'
        _ = (2 * (s + d)) ^ 2 := by ring
        _ ≤ (s * (d + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = s ^ 2 * (d + 2) ^ 2 := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    exact absurd h3 (not_le.2 (sq_lt_two_pow' d))

/-- In a finite ring with a symmetric generating character (a finite symmetric ring) of order at
most `S²`, with `S ≥ 7`, a set of nonzero elements which pairwise annihilate on at least one
side has at most `S - 1` elements. -/
theorem card_annihilating_le {R : Type*} [Ring R] [Finite R] {n : ℕ} [NeZero n]
    (l : R →+ ZMod n) (hl : ∀ x y, l (x * y) = l (y * x))
    (hnd : ∀ x, (∀ y, l (x * y) = 0) → x = 0)
    (C : Finset R) (h0 : (0 : R) ∉ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x * y = 0 ∨ y * x = 0)
    {S : ℕ} (hS : 5 ≤ S) (hR : Nat.card R ≤ S ^ 2) : C.card + 1 ≤ S := by
  obtain ⟨s, c, hs, hsc, hcard⟩ := card_orthogonal_le
    ((AddMonoidHom.mul : R →+ R →+ R).compr₂ l) (fun x y => hl x y) (fun x h => hnd x h) C h0
    (fun x hx y hy hxy => by
      change l (x * y) = 0
      rcases hC x hx y hy hxy with h | h
      · rw [h, map_zero]
      · rw [hl, h, map_zero])
  exact le_trans hcard (add_le_of_sq_mul_two_pow_le hS hs (le_trans hsc hR))

section Lipschitz

variable (N : ℕ)

instance [NeZero N] : Finite ℍ[ZMod N] :=
  Finite.of_equiv _ (QuaternionAlgebra.equivProd (-1 : ZMod N) 0 (-1)).symm

lemma card_quaternion [NeZero N] : Nat.card ℍ[ZMod N] = N ^ 4 := by
  rw [Nat.card_congr (QuaternionAlgebra.equivProd (-1 : ZMod N) 0 (-1))]
  simp only [Nat.card_prod, Nat.card_zmod]
  ring

/-- The real part, the symmetric generating character of `ℍ[ZMod N]`. -/
def reHom : ℍ[ZMod N] →+ ZMod N where
  toFun x := x.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The nonzero zero divisors. -/
def IsVertex (x : ℍ[ZMod N]) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

/-- The undirected zero-divisor graph of the Lipschitz quaternions modulo `N`. -/
def zdg : SimpleGraph {x : ℍ[ZMod N] // IsVertex N x} where
  Adj x y := x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A square-zero set of `N²` elements when `N = α β` with `β ∈ {α, 2α}`. -/
lemma exists_square_zero [NeZero N] (α β : ℕ) (hN : N = α * β) (h : β = α ∨ β = 2 * α) :
    ∃ I : Finset ℍ[ZMod N], I.card = N ^ 2 ∧ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
  classical
  have hN0 : N ≠ 0 := NeZero.ne N
  have hα : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h0 | h0
    · simp [h0] at hN
      exact absurd hN hN0
    · exact h0
  have hβ : 0 < β := by
    rcases h with h | h <;> omega
  have hab : (α : ZMod N) * β = 0 := by
    rw [← Nat.cast_mul, ← hN, ZMod.natCast_self]
  have hbb : (β : ZMod N) * β = 0 := by
    rcases h with h | h
    · conv_lhs => arg 1; rw [h]
      exact hab
    · conv_lhs => arg 1; rw [h]
      push_cast
      rw [mul_assoc, hab, mul_zero]
  have haa : 2 * (α : ZMod N) * α = 0 := by
    rcases h with h | h
    · rw [h] at hab
      rw [mul_assoc, hab, mul_zero]
    · rw [h] at hab
      push_cast at hab
      linear_combination hab
  let f : Fin β × Fin α × Fin β × Fin α → ℍ[ZMod N] := fun p =>
    ⟨α * (p.1 : ℕ), α * (p.1 : ℕ) + β * (p.2.1 : ℕ),
     α * (p.2.2.1 : ℕ), α * (p.2.2.1 : ℕ) + β * (p.2.2.2 : ℕ)⟩
  have cast_inj : ∀ a b : ℕ, a < N → b < N → (a : ZMod N) = b → a = b := by
    intro a b ha hb hab'
    have := congrArg ZMod.val hab'
    rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this
  have injα : ∀ a b : Fin β, (α : ZMod N) * (a : ℕ) = α * (b : ℕ) → a = b := by
    intro a b hh
    have := cast_inj (α * a) (α * b) (by rw [hN]; exact Nat.mul_lt_mul_of_pos_left a.2 hα)
      (by rw [hN]; exact Nat.mul_lt_mul_of_pos_left b.2 hα) (by push_cast; exact hh)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hα this)
  have injβ : ∀ a b : Fin α, (β : ZMod N) * (a : ℕ) = β * (b : ℕ) → a = b := by
    intro a b hh
    have hN' : N = β * α := by rw [hN, Nat.mul_comm]
    have := cast_inj (β * a) (β * b) (by rw [hN']; exact Nat.mul_lt_mul_of_pos_left a.2 hβ)
      (by rw [hN']; exact Nat.mul_lt_mul_of_pos_left b.2 hβ) (by push_cast; exact hh)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hβ this)
  have hf : Function.Injective f := by
    rintro ⟨p, q, r, s⟩ ⟨p', q', r', s'⟩ hh
    have h1 := congrArg QuaternionAlgebra.re hh
    have h2 := congrArg QuaternionAlgebra.imI hh
    have h3 := congrArg QuaternionAlgebra.imJ hh
    have h4 := congrArg QuaternionAlgebra.imK hh
    simp only [f] at h1 h2 h3 h4
    obtain rfl := injα _ _ h1
    obtain rfl := injβ _ _ (add_left_cancel h2)
    obtain rfl := injα _ _ h3
    obtain rfl := injβ _ _ (add_left_cancel h4)
    rfl
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [hN]
    ring
  · intro x hx y hy
    obtain ⟨⟨p, q, r, s⟩, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨p', q', r', s'⟩, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [f]
    generalize ((p : ℕ) : ZMod N) = a
    generalize ((q : ℕ) : ZMod N) = b
    generalize ((r : ℕ) : ZMod N) = c
    generalize ((s : ℕ) : ZMod N) = d
    generalize ((p' : ℕ) : ZMod N) = a'
    generalize ((q' : ℕ) : ZMod N) = b'
    generalize ((r' : ℕ) : ZMod N) = c'
    generalize ((s' : ℕ) : ZMod N) = d'
    ext
    · simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_zero]
      linear_combination (-(a * b') - b * a' - c * d' - d * c') * hab - b * b' * hbb
        - d * d' * hbb - (c * c') * haa
    · simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_zero]
      linear_combination (a * b' + b * a' + c * d' - d * c') * hab + (a * a') * haa
    · simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_zero]
      linear_combination (-(a * d') - b * c' + c * b' + d * a') * hab - b * d' * hbb
        + d * b' * hbb + (c * a') * haa
    · simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_zero]
      linear_combination (a * d' + b * c' - c * b' + d * a') * hab + (a * c') * haa

/-- **Upper bound.** For `N ≥ 3` the clique number is at most `N² - 1`. -/
theorem cliqueNum_le [NeZero N] (hN : 3 ≤ N) : (zdg N).cliqueNum ≤ N ^ 2 - 1 := by
  classical
  have : Fintype {x : ℍ[ZMod N] // IsVertex N x} := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := (zdg N).exists_isNClique_cliqueNum
  have h := card_annihilating_le (reHom N)
    (fun x y => by
      change (x * y).re = (y * x).re
      simp only [QuaternionAlgebra.re_mul]
      ring)
    (fun x hx => by
      have h1 := hx 1
      have h2 := hx ⟨0, 1, 0, 0⟩
      have h3 := hx ⟨0, 0, 1, 0⟩
      have h4 := hx ⟨0, 0, 0, 1⟩
      simp only [reHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_one,
        QuaternionAlgebra.re_mul] at h1 h2 h3 h4
      ext
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4)
    (s.map (Function.Embedding.subtype _))
    (by
      intro h
      obtain ⟨v, _, hv⟩ := Finset.mem_map.1 h
      exact v.2.1 hv)
    (by
      intro x hx y hy hxy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
      exact (hs.isClique hv hw (fun e => hxy (by rw [e]))).2)
    (S := N ^ 2) (by nlinarith)
    (by rw [card_quaternion]; exact le_of_eq (by ring))
  rw [Finset.card_map, hs.card_eq] at h
  omega

/-- **Lower bound.** `N² - 1 ≤ ω` when `N = m²` or `N = 2m²`. -/
theorem le_cliqueNum [NeZero N] (m : ℕ) (hm : N = m ^ 2 ∨ N = 2 * m ^ 2) :
    N ^ 2 - 1 ≤ (zdg N).cliqueNum := by
  classical
  have : Fintype {x : ℍ[ZMod N] // IsVertex N x} := Fintype.ofFinite _
  obtain ⟨I, hI, h0⟩ : ∃ I : Finset ℍ[ZMod N], I.card = N ^ 2 ∧ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
    rcases hm with h | h
    · exact exists_square_zero N m m (by rw [h, sq]) (Or.inl rfl)
    · exact exists_square_zero N m (2 * m) (by rw [h]; ring) (Or.inr rfl)
  have hv : ∀ x ∈ I.erase 0, IsVertex N x := by
    intro x hx
    obtain ⟨hx0, hxI⟩ := Finset.mem_erase.1 hx
    exact ⟨hx0, x, hx0, Or.inl (h0 x hxI x hxI)⟩
  have hc : (zdg N).IsClique ((I.erase 0).subtype (IsVertex N) : Set _) := by
    intro v hv' w hw' hvw
    refine ⟨hvw, Or.inl (h0 _ ?_ _ ?_)⟩
    · exact (Finset.mem_erase.1 (Finset.mem_subtype.1 hv')).2
    · exact (Finset.mem_erase.1 (Finset.mem_subtype.1 hw')).2
  have h := hc.card_le_cliqueNum
  rw [Finset.card_subtype, Finset.filter_true_of_mem hv] at h
  have := Finset.pred_card_le_card_erase (s := I) (a := 0)
  omega

/-- **Main theorem.** `ω(Γ(L_N)) = N² - 1` for every `N ≥ 3` of the form `m²` or `2m²`. -/
theorem cliqueNum_eq (hN : 3 ≤ N) (m : ℕ) (hm : N = m ^ 2 ∨ N = 2 * m ^ 2) :
    (zdg N).cliqueNum = N ^ 2 - 1 := by
  have : NeZero N := ⟨by omega⟩
  exact le_antisymm (cliqueNum_le N hN) (le_cliqueNum N m hm)

/-- The clique-number part of Open Problem 8.3 of arXiv:2603.20947v2. -/
theorem cliqueNum_two_pow (t : ℕ) (ht : 2 ≤ t) : (zdg (2 ^ t)).cliqueNum = 4 ^ t - 1 := by
  have h4 : (2 ^ t) ^ 2 = 4 ^ t := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h3 : 3 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos ht)
  rw [← h4]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · exact cliqueNum_eq _ h3 (2 ^ k) (Or.inl (by rw [← pow_mul, mul_comm]))
  · exact cliqueNum_eq _ h3 (2 ^ k) (Or.inr (by rw [pow_succ, ← pow_mul, mul_comm k, mul_comm]))

end Lipschitz

end ZdgQuat
