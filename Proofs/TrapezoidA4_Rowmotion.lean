import Proofs.TrapezoidA4_Ideal
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
Rowmotion on `J(T(4, b))`: it exchanges minimal elements of the complement with maximal
elements, is injective on ideals, and the bounded orbit `orbitOf` is a full orbit.
-/

namespace TrapezoidA4

open scoped BigOperators Nat

variable {b : ℕ}

theorem mem_rowmotion {I : Finset (TrapElem 4 b)} {x : TrapElem 4 b} :
    x ∈ rowmotion b I ↔ ∃ y ∈ minimalCompl I, x.LE y := by
  simp only [rowmotion, minimalCompl, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y, ⟨h1, h3⟩, h2⟩, fun ⟨y, ⟨h1, h3⟩, h2⟩ => ⟨y, h1, h2, h3⟩⟩

theorem LE_trans {x y z : TrapElem 4 b} (h1 : x.LE y) (h2 : y.LE z) : x.LE z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem LE_antisymm {x y : TrapElem 4 b} (h1 : x.LE y) (h2 : y.LE x) : x = y :=
  elem_ext (h1.1.antisymm h2.1) (h1.2.antisymm h2.2)

theorem LE_refl (x : TrapElem 4 b) : x.LE x := ⟨le_refl _, le_refl _⟩

theorem rowmotion_mem_ideals (I : Finset (TrapElem 4 b)) : rowmotion b I ∈ ideals b := by
  rw [mem_ideals]
  intro x hx y hyx
  obtain ⟨z, hz, hxz⟩ := mem_rowmotion.1 hx
  exact mem_rowmotion.2 ⟨z, hz, LE_trans hyx hxz⟩

theorem minimalCompl_antichain {I : Finset (TrapElem 4 b)} {x y : TrapElem 4 b}
    (hx : x ∈ minimalCompl I) (hy : y ∈ minimalCompl I) (h : x.LE y) : x = y := by
  by_contra hne
  exact (Finset.mem_filter.1 hx).2.1 ((Finset.mem_filter.1 hy).2.2 x h hne)

/-- Rowmotion turns minimal elements of the complement into maximal elements. -/
theorem maximalElems_rowmotion (I : Finset (TrapElem 4 b)) :
    maximalElems (rowmotion b I) = minimalCompl I := by
  ext x
  rw [maximalElems, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, hxy⟩ := mem_rowmotion.1 h1
    rw [h2 y (mem_rowmotion.2 ⟨y, hy, LE_refl y⟩) hxy]
    exact hy
  · intro hx
    refine ⟨mem_rowmotion.2 ⟨x, hx, LE_refl x⟩, fun y hy hxy => ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_rowmotion.1 hy
    have := minimalCompl_antichain hx hz (LE_trans hxy hyz)
    exact LE_antisymm hxy (this ▸ hyz)

theorem exists_minimalCompl_le {I : Finset (TrapElem 4 b)} :
    ∀ n : ℕ, ∀ x : TrapElem 4 b, x.row + x.col = n → x ∉ I → ∃ y ∈ minimalCompl I, y.LE x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    by_cases h : ∀ z : TrapElem 4 b, z.LE x → z ≠ x → z ∈ I
    · exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, h⟩, LE_refl x⟩
    · push Not at h
      obtain ⟨z, hz, hne, hzI⟩ := h
      have hlt : z.row + z.col < n := by
        by_contra hge
        have h1 := hz.1
        have h2 := hz.2
        exact hne (elem_ext (by omega) (by omega))
      obtain ⟨y, hy, hyz⟩ := ih _ hlt z rfl hzI
      exact ⟨y, hy, LE_trans hyz hz⟩

theorem notMem_iff {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) (x : TrapElem 4 b) :
    x ∉ I ↔ ∃ y ∈ minimalCompl I, y.LE x := by
  refine ⟨exists_minimalCompl_le _ x rfl, ?_⟩
  rintro ⟨y, hy, hyx⟩ hx
  exact (Finset.mem_filter.1 hy).2.1 (mem_ideals.1 hI x hx y hyx)

/-- Rowmotion is injective on ideals. -/
theorem rowmotion_injOn : Set.InjOn (rowmotion b) (ideals b : Set (Finset (TrapElem 4 b))) := by
  intro I hI J hJ h
  have hm : minimalCompl I = minimalCompl J := by
    rw [← maximalElems_rowmotion, ← maximalElems_rowmotion, h]
  ext x
  rw [← not_iff_not, notMem_iff hI, notMem_iff hJ, hm]

theorem iterate_mem_ideals {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) (k : ℕ) :
    (rowmotion b)^[k] I ∈ ideals b := by
  cases k with
  | zero => exact hI
  | succ k => rw [Function.iterate_succ_apply']; exact rowmotion_mem_ideals _

/-! ### The orbit bound -/

theorem card_elems (hb : 4 ≤ b) : Fintype.card (TrapElem 4 b) ≤ 4 * b := by
  rw [← Finset.card_univ, sum_rows]
  have h : ∀ r : Fin 4, ((Finset.univ : Finset (TrapElem 4 b)).filter
      fun e => e.row = r.1 + 1).card ≤ 5 + b - 2 * (r.1 + 1) := by
    intro r
    have := rowCount_le (Finset.univ : Finset (TrapElem 4 b)) (show r.1 + 1 ≤ 4 by omega) hb
    rw [rowCount] at this
    omega
  refine (Finset.sum_le_sum fun r _ => h r).trans ?_
  rw [Fin.sum_univ_four]
  change 5 + b - 2 * (0 + 1) + (5 + b - 2 * (1 + 1)) + (5 + b - 2 * (2 + 1)) +
    (5 + b - 2 * (3 + 1)) ≤ 4 * b
  omega

theorem two_pow_le_factorial : ∀ n : ℕ, 4 ≤ n → 2 ^ n ≤ n ! := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem card_ideals_le (hb : 4 ≤ b) : (ideals b).card ≤ (4 * b)! := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_finset]
  exact (Nat.pow_le_pow_right (by omega) (card_elems hb)).trans
    (two_pow_le_factorial _ (by omega))

theorem exists_period {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (ideals b).card ∧ (rowmotion b)^[k] I = I := by
  obtain ⟨i, hi, j, hj, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((ideals b).card + 1)) (t := ideals b)
    (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
    (f := fun k => (rowmotion b)^[k] I) (fun k _ => iterate_mem_ideals hI k)
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j : ℕ, i < j → j < (ideals b).card + 1 →
      (rowmotion b)^[i] I = (rowmotion b)^[j] I →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ (ideals b).card ∧ (rowmotion b)^[k] I = I := by
    intro i j hlt hj h
    refine ⟨j - i, by omega, by omega, ?_⟩
    have hcancel : ∀ n : ℕ, ∀ J ∈ ideals b, (rowmotion b)^[n] I = (rowmotion b)^[n] J →
        I = J := by
      intro n J hJ
      induction n with
      | zero => exact fun h => h
      | succ n ih =>
        intro h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih (rowmotion_injOn (iterate_mem_ideals hI n) (iterate_mem_ideals hJ n) h)
    refine (hcancel i _ (iterate_mem_ideals hI _) ?_).symm
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact h
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j h hj hij
  · exact key j i h hi hij.symm

/-- Every ideal lies in its own orbit. -/
theorem orbitOf_nonempty (b : ℕ) (I : Finset (TrapElem 4 b)) :
    I ∈ orbitOf b I ∧ 1 ≤ (orbitOf b I).card := by
  have h : I ∈ orbitOf b I :=
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.factorial_pos _), rfl⟩
  exact ⟨h, Finset.card_pos.2 ⟨I, h⟩⟩

/-- The iteration bound `(4b)!` covers a full rowmotion period. -/
theorem orbitOf_covers (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b) :
    (ideals b).card ≤ (4 * b)! ∧
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (4 * b)! ∧ (rowmotion b)^[k] I = I := by
  obtain ⟨k, h1, h2, h3⟩ := exists_period hI
  exact ⟨card_ideals_le hb, k, h1, h2.trans (card_ideals_le hb), h3⟩

/-- `orbitOf` contains every rowmotion iterate. -/
theorem mem_orbitOf (hb : 4 ≤ b) {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b)
    {J : Finset (TrapElem 4 b)} : J ∈ orbitOf b I ↔ ∃ k : ℕ, (rowmotion b)^[k] I = J := by
  rw [orbitOf, Finset.mem_image]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    obtain ⟨_, n, h1, h2, h3⟩ := orbitOf_covers b hb I hI
    refine ⟨k % n, Finset.mem_range.2 ((Nat.mod_lt _ h1).trans_le h2), ?_⟩
    rw [← h]
    exact Function.IsPeriodicPt.iterate_mod_apply h3 k

theorem orbitOf_subset {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b) :
    orbitOf b I ⊆ ideals b := by
  intro J hJ
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hJ
  exact iterate_mem_ideals hI k

/-- Rowmotion permutes each orbit. -/
theorem sum_orbit_rowmotion (hb : 4 ≤ b) {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b)
    (f : Finset (TrapElem 4 b) → ℤ) :
    ∑ J ∈ orbitOf b I, f (rowmotion b J) = ∑ J ∈ orbitOf b I, f J := by
  have hinj : Set.InjOn (rowmotion b) (orbitOf b I : Set (Finset (TrapElem 4 b))) :=
    rowmotion_injOn.mono (by exact_mod_cast orbitOf_subset hI)
  have himg : (orbitOf b I).image (rowmotion b) = orbitOf b I := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn hinj).ge
    intro J hJ
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨k, rfl⟩ := (mem_orbitOf hb hI).1 hK
    exact (mem_orbitOf hb hI).2 ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

/-- Antichain toggles average to zero on every rowmotion orbit. -/
theorem sum_orbit_tdiff (hb : 4 ≤ b) {I : Finset (TrapElem 4 b)} (hI : I ∈ ideals b)
    (A : Finset (TrapElem 4 b)) :
    ∑ J ∈ orbitOf b I, tdiff (profileOf J) A = 0 := by
  simp only [tdiff, Finset.sum_sub_distrib]
  rw [sub_eq_zero, ← sum_orbit_rowmotion hb hI fun J => (tminusProfile (profileOf J) A : ℤ)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [tplusProfile_eq (orbitOf_subset hI hJ), tminusProfile_eq hb (rowmotion_mem_ideals J),
    maximalElems_rowmotion]

end TrapezoidA4
