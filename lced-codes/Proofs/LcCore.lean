import TauCeti.InformationTheory.Coding.EuclideanDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Complementary pairs of codes after coordinate transpositions

Let C and D be subspaces of F^n with dim C + dim D = n. A coordinate transposition can lower
dim (C ∩ D) by one as soon as C ∩ D and the orthogonal space of C + D both contain a vector that
is not constant. Hence some permuted copy of D is a complement of C unless the all-ones vector
lies in C ∩ D or is orthogonal to C + D, and the least number of transpositions is dim (C ∩ D).
-/

namespace Lced

open Module Submodule

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- The code D with the coordinates permuted by σ. -/
def pm (σ : Equiv.Perm ι) (D : Submodule F (ι → F)) : Submodule F (ι → F) :=
  D.map (LinearEquiv.funCongrLeft F F σ : (ι → F) →ₗ[F] (ι → F))

/-- The all-ones vector. -/
def one : ι → F := fun _ => 1

omit [Fintype ι] [DecidableEq ι] in
lemma mem_pm {σ : Equiv.Perm ι} {D : Submodule F (ι → F)} {x : ι → F} :
    x ∈ pm σ D ↔ x ∘ σ.symm ∈ D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : (LinearEquiv.funCongrLeft F F σ : (ι → F) →ₗ[F] (ι → F)) y ∘ σ.symm = y := by
      funext i; simp [LinearMap.funLeft]
    rw [this]; exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    funext i; simp [LinearMap.funLeft]

omit [Fintype ι] [DecidableEq ι] in
lemma pm_one (D : Submodule F (ι → F)) : pm 1 D = D := by
  ext x; rw [mem_pm]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pm_mul (σ τ : Equiv.Perm ι) (D : Submodule F (ι → F)) : pm (σ * τ) D = pm τ (pm σ D) := by
  ext x; rw [mem_pm, mem_pm, mem_pm]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma finrank_pm (σ : Equiv.Perm ι) (D : Submodule F (ι → F)) :
    finrank F (pm σ D) = finrank F D :=
  LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft F F σ) D

omit [Fintype ι] [DecidableEq ι] in
lemma one_mem_pm {σ : Equiv.Perm ι} {D : Submodule F (ι → F)} :
    (one : ι → F) ∈ pm σ D ↔ (one : ι → F) ∈ D := by
  rw [mem_pm]; rfl

omit [DecidableEq ι] in
lemma one_mem_dual_pm {σ : Equiv.Perm ι} {D : Submodule F (ι → F)} :
    (one : ι → F) ∈ (pm σ D).euclideanDual ↔ (one : ι → F) ∈ D.euclideanDual := by
  have key : ∀ (ρ : Equiv.Perm ι) (x : ι → F), (x ∘ ρ) ⬝ᵥ (one : ι → F) = x ⬝ᵥ one := by
    intro ρ x
    exact Equiv.sum_comp ρ fun i => x i * (one : ι → F) i
  rw [mem_euclideanDual, mem_euclideanDual]
  constructor
  · intro h x hx
    rw [← key σ x]
    exact h _ (mem_pm.mpr (by
      have : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
      rw [this]; exact hx))
  · intro h x hx
    rw [← key σ.symm x]
    exact h _ (mem_pm.mp hx)

omit [Fintype ι] in
lemma comp_swap (u : ι → F) {i j : ι} (hij : i ≠ j) :
    u ∘ Equiv.swap i j = u + (u j - u i) • (Pi.single i 1 - Pi.single j 1 : ι → F) := by
  funext k
  by_cases hi : k = i
  · subst hi; simp [Pi.single_eq_of_ne hij]
  · by_cases hj : k = j
    · subst hj; simp [Pi.single_eq_of_ne hi]
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

lemma dot_comp_swap (z u : ι → F) {i j : ι} (hij : i ≠ j) :
    z ⬝ᵥ (u ∘ Equiv.swap i j) = z ⬝ᵥ u + (u j - u i) * (z i - z j) := by
  rw [comp_swap u hij, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_single,
    dotProduct_single, mul_one, mul_one, smul_eq_mul]

/-- The key step: a transposition that lowers the intersection. -/
lemma inf_pm_swap_lt {C D : Submodule F (ι → F)} {x z : ι → F} (hxC : x ∈ C) (hxD : x ∈ D)
    (hzC : z ∈ C.euclideanDual) (hzD : z ∈ D.euclideanDual) {i j : ι} (hx : x i ≠ x j)
    (hz : z i ≠ z j) : C ⊓ pm (Equiv.swap i j) D < C ⊓ D := by
  have hij : i ≠ j := fun h => hx (h ▸ rfl)
  have key : ∀ u ∈ C ⊓ pm (Equiv.swap i j) D, u i = u j ∧ u ∈ D := by
    rintro u ⟨huC, huD⟩
    have huD' : u ∘ Equiv.swap i j ∈ D := by
      have := mem_pm.mp huD
      rwa [Equiv.symm_swap] at this
    have h1 := mem_euclideanDual'.mp hzD _ huD'
    rw [dot_comp_swap z u hij, mem_euclideanDual'.mp hzC u huC, zero_add] at h1
    have h2 : u j - u i = 0 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hz)
    refine ⟨(sub_eq_zero.mp h2).symm, ?_⟩
    rw [comp_swap u hij, h2, zero_smul, add_zero] at huD'
    exact huD'
  refine lt_of_le_of_ne (fun u hu => ⟨hu.1, (key u hu).2⟩) fun he => ?_
  have : x ∈ C ⊓ pm (Equiv.swap i j) D := he ▸ ⟨hxC, hxD⟩
  exact hx (key x this).1

/-- A transposition lowers the dimension of the intersection by at most one. -/
lemma finrank_inf_le_swap (C D : Submodule F (ι → F)) (i j : ι) :
    finrank F (C ⊓ D : Submodule F (ι → F)) ≤
      finrank F (C ⊓ pm (Equiv.swap i j) D : Submodule F (ι → F)) + 1 := by
  by_cases hij : i = j
  · subst hij
    rw [Equiv.swap_self]
    exact Nat.le_succ_of_le (le_of_eq (by rw [show (Equiv.refl ι) = 1 from rfl, pm_one]))
  let φ : (ι → F) →ₗ[F] F := LinearMap.proj (R := F) (φ := fun _ : ι => F) i -
    LinearMap.proj (R := F) (φ := fun _ : ι => F) j
  have h1 : (C ⊓ D) ⊓ LinearMap.ker φ ≤ C ⊓ pm (Equiv.swap i j) D := by
    rintro u ⟨⟨huC, huD⟩, hu⟩
    have hu' : u i - u j = 0 := by simpa [φ] using hu
    refine ⟨huC, mem_pm.mpr ?_⟩
    rw [Equiv.symm_swap, comp_swap u hij, show u j - u i = 0 by linear_combination -hu',
      zero_smul, add_zero]
    exact huD
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ D) (LinearMap.ker φ)
  have h4 := LinearMap.finrank_range_add_finrank_ker φ
  have h5 : finrank F (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [finrank_self] at this
  have h6 := Submodule.finrank_le ((C ⊓ D) ⊔ LinearMap.ker φ)
  omega

/-- Lower bound: a product of m transpositions lowers the intersection by at most m. -/
theorem finrank_inf_le_length (C : Submodule F (ι → F)) :
    ∀ (l : List (Equiv.Perm ι)) (D : Submodule F (ι → F)), (∀ τ ∈ l, τ.IsSwap) →
      finrank F (C ⊓ D : Submodule F (ι → F)) ≤
        finrank F (C ⊓ pm l.prod D : Submodule F (ι → F)) + l.length := by
  intro l
  induction l with
  | nil => intro D _; rw [List.prod_nil, pm_one]; exact Nat.le_add_right _ _
  | cons τ l ih =>
    intro D hl
    obtain ⟨i, j, -, rfl⟩ := hl τ List.mem_cons_self
    have h1 := finrank_inf_le_swap C D i j
    have h2 := ih (pm (Equiv.swap i j) D) fun ρ hρ => hl ρ (List.mem_cons_of_mem _ hρ)
    rw [List.prod_cons, pm_mul, List.length_cons]
    omega

omit [Field F] [Fintype ι] [DecidableEq ι] in
/-- Two vectors that are not constant differ on a common pair of coordinates. -/
lemma exists_pair {x z : ι → F} (hx : ∃ a b, x a ≠ x b) (hz : ∃ a b, z a ≠ z b) :
    ∃ i j, x i ≠ x j ∧ z i ≠ z j := by
  obtain ⟨a, b, hab⟩ := hx
  by_contra hcon
  have hcon' : ∀ i j, x i ≠ x j → z i = z j := fun i j h => by
    by_contra h'; exact hcon ⟨i, j, h, h'⟩
  have hc : ∀ c, z c = z a := fun c => by
    by_cases h : x c = x a
    · rw [hcon' c b (h ▸ hab), hcon' a b hab]
    · exact hcon' c a h
  obtain ⟨c, d, hcd⟩ := hz
  exact hcd (by rw [hc c, hc d])

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero subspace without the all-ones vector contains a vector that is not constant. -/
lemma exists_nonconst {W : Submodule F (ι → F)} (h0 : W ≠ ⊥) (h1 : (one : ι → F) ∉ W) :
    ∃ x ∈ W, ∃ a b, x a ≠ x b := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine ⟨x, hx, ?_⟩
  by_contra hcon
  have hc : ∀ a b, x a = x b := fun a b => by
    by_contra h; exact hcon ⟨a, b, h⟩
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra h
    exact hne (funext fun a => by by_contra h'; exact h ⟨a, h'⟩)
  apply h1
  have : (one : ι → F) = (x a)⁻¹ • x := by
    funext b
    rw [Pi.smul_apply, smul_eq_mul, hc b a, inv_mul_cancel₀ ha]; rfl
  rw [this]
  exact W.smul_mem _ hx

/-- Upper bound: dim (C ∩ D) transpositions suffice. -/
theorem exists_swaps (C : Submodule F (ι → F)) : ∀ (h : ℕ) (D : Submodule F (ι → F)),
    finrank F C + finrank F D = Fintype.card ι → finrank F (C ⊓ D : Submodule F (ι → F)) = h →
    ((one : ι → F) ∉ C ⊓ D) → ((one : ι → F) ∉ C.euclideanDual ⊓ D.euclideanDual) →
    ∃ l : List (Equiv.Perm ι), (∀ τ ∈ l, τ.IsSwap) ∧ l.length = h ∧ IsCompl C (pm l.prod D) := by
  intro h
  induction h with
  | zero =>
    intro D hdim h0 _ _
    refine ⟨[], by simp, rfl, ?_⟩
    rw [List.prod_nil, pm_one]
    have hb : C ⊓ D = ⊥ := Submodule.finrank_eq_zero.mp h0
    refine ⟨disjoint_iff.mpr hb, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq C D
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  | succ h ih =>
    intro D hdim h0 h1 h2
    obtain ⟨x, hx, hxn⟩ := exists_nonconst (fun hb => by
      rw [hb, finrank_bot] at h0; omega) h1
    have hdual : finrank F (C.euclideanDual ⊓ D.euclideanDual : Submodule F (ι → F)) = h + 1 := by
      rw [← euclideanDual_sup]
      have e1 := finrank_add_finrank_euclideanDual (C ⊔ D)
      have e2 := Submodule.finrank_sup_add_finrank_inf_eq C D
      omega
    obtain ⟨z, hz, hzn⟩ := exists_nonconst (fun hb => by
      rw [hb, finrank_bot] at hdual; omega) h2
    obtain ⟨i, j, hxij, hzij⟩ := exists_pair hxn hzn
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (inf_pm_swap_lt hx.1 hx.2 hz.1 hz.2 hxij hzij)
    have hge := finrank_inf_le_swap C D i j
    obtain ⟨l, hl, hlen, hc⟩ := ih (pm (Equiv.swap i j) D) (by rw [finrank_pm]; exact hdim)
      (by omega) (fun hm => h1 ⟨hm.1, one_mem_pm.mp hm.2⟩)
      (fun hm => h2 ⟨hm.1, one_mem_dual_pm.mp hm.2⟩)
    refine ⟨Equiv.swap i j :: l, ?_, by rw [List.length_cons, hlen], ?_⟩
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact ⟨i, j, fun e => hxij (e ▸ rfl), rfl⟩
      · exact hl τ hτ
    · rw [List.prod_cons, pm_mul]; exact hc

/-- **Complementary permuted codes.** If dim C + dim D = n, then some coordinate permutation of
D is a complement of C if and only if the all-ones vector neither lies in C ∩ D nor is
orthogonal to C + D. -/
theorem exists_isCompl_iff [Nonempty ι] {C D : Submodule F (ι → F)}
    (hdim : finrank F C + finrank F D = Fintype.card ι) :
    (∃ σ : Equiv.Perm ι, IsCompl C (pm σ D)) ↔
      (one : ι → F) ∉ C ⊓ D ∧ (one : ι → F) ∉ (C ⊔ D).euclideanDual := by
  have hone : (one : ι → F) ≠ 0 := fun h =>
    one_ne_zero (α := F) (congrFun h (Classical.arbitrary ι))
  rw [euclideanDual_sup]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun h => hone ?_, fun h => hone ?_⟩
    · have : (one : ι → F) ∈ C ⊓ pm σ D := ⟨h.1, one_mem_pm.mpr h.2⟩
      rwa [hσ.inf_eq_bot, Submodule.mem_bot] at this
    · have : (one : ι → F) ∈ (C ⊔ pm σ D).euclideanDual := by
        rw [euclideanDual_sup]; exact ⟨h.1, one_mem_dual_pm.mpr h.2⟩
      rwa [hσ.sup_eq_top, euclideanDual_top_eq_bot, Submodule.mem_bot] at this
  · rintro ⟨h1, h2⟩
    obtain ⟨l, -, -, hc⟩ := exists_swaps C _ D hdim rfl h1 h2
    exact ⟨l.prod, hc⟩

/-- The least number of transpositions is dim (C ∩ D). -/
theorem isLeast_swaps {C D : Submodule F (ι → F)}
    (hdim : finrank F C + finrank F D = Fintype.card ι)
    (h1 : (one : ι → F) ∉ C ⊓ D) (h2 : (one : ι → F) ∉ (C ⊔ D).euclideanDual) :
    IsLeast {m | ∃ l : List (Equiv.Perm ι), (∀ τ ∈ l, τ.IsSwap) ∧ l.length = m ∧
      IsCompl C (pm l.prod D)} (finrank F (C ⊓ D : Submodule F (ι → F))) := by
  rw [euclideanDual_sup] at h2
  refine ⟨exists_swaps C _ D hdim rfl h1 h2, ?_⟩
  rintro m ⟨l, hl, rfl, hc⟩
  have := finrank_inf_le_length C l D hl
  rwa [hc.inf_eq_bot, finrank_bot, zero_add] at this

end Lced
