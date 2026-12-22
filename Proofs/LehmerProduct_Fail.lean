import Proofs.LehmerProduct

/-!
For every length `k ≥ 5` and every `n ≥ k` there is a homomesic combination of classical patterns
of length `k` whose coefficients are not sums of functions of single Lehmer digits.

The product of the number of inversions with the number of occurrences of `213` and `231` counts
five-tuples of positions with at most five distinct entries. Weighting each tuple by the inverse
of the number of `k`-subsets that contain it writes the product as a combination of patterns of
length `k`.
-/

namespace LehmerProduct

open LehmerHomomesy Finset

abbrev T (m : ℕ) := Fin m × Fin m × Fin m × Fin m × Fin m

/-- An inversion at the first two entries and a middle letter with later smaller and larger
letters at the last three. -/
def J {m : ℕ} (σ : Equiv.Perm (Fin m)) (z : T m) : Prop :=
  (z.1 < z.2.1 ∧ σ z.2.1 < σ z.1) ∧
    ((z.2.2.1 < z.2.2.2.1 ∧ σ z.2.2.2.1 < σ z.2.2.1) ∧
      (z.2.2.1 < z.2.2.2.2 ∧ σ z.2.2.1 < σ z.2.2.2.2))

def im {m : ℕ} (z : T m) : Finset (Fin m) := {z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2}

def app {k n : ℕ} (idx : Fin k → Fin n) (z : T k) : T n :=
  (idx z.1, idx z.2.1, idx z.2.2.1, idx z.2.2.2.1, idx z.2.2.2.2)

theorem im_app {k n : ℕ} (idx : Fin k → Fin n) (z : T k) : im (app idx z) = (im z).image idx := by
  simp only [im, app, image_insert, image_singleton]

theorem card_im_le {m : ℕ} (z : T m) : (im z).card < 6 := by
  have h := card_insert_le z.1 {z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2}
  have h1 := card_insert_le z.2.1 {z.2.2.1, z.2.2.2.1, z.2.2.2.2}
  have h2 := card_insert_le z.2.2.1 {z.2.2.2.1, z.2.2.2.2}
  have h3 := card_insert_le z.2.2.2.1 {z.2.2.2.2}
  rw [card_singleton] at h3
  unfold im
  omega

theorem app_injective {k n : ℕ} {idx : Fin k → Fin n} (h : Function.Injective idx) :
    Function.Injective (app idx) := by
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ hh
  simp only [app, Prod.mk.injEq] at hh
  rw [h hh.1, h hh.2.1, h hh.2.2.1, h hh.2.2.2.1, h hh.2.2.2.2]

/-! ### Counting tuples and supersets -/

open Classical in
theorem card_J {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ z : T n, (if J σ z then (1 : ℤ) else 0) =
      (∑ p : Fin n, ((lehmerCodeOf σ p).1 : ℤ)) *
        ∑ p : Fin n, ((lehmerCodeOf σ p).1 : ℤ) * ((n - 1 - p.1 - (lehmerCodeOf σ p).1 : ℕ) : ℤ) := by
  have hl : ∀ p, ((lehmerCodeOf σ p).1 : ℤ) = ∑ q, if p < q ∧ σ q < σ p then (1 : ℤ) else 0 := by
    intro p
    rw [← card_lowSet, lowSet, card_filter]
    push_cast; rfl
  have hh : ∀ p, ((n - 1 - p.1 - (lehmerCodeOf σ p).1 : ℕ) : ℤ) =
      ∑ q, if p < q ∧ σ p < σ q then (1 : ℤ) else 0 := by
    intro p
    rw [← card_highSet, highSet, card_filter]
    push_cast; rfl
  have hi : ∀ z : T n, (if J σ z then (1 : ℤ) else 0) =
      (if z.1 < z.2.1 ∧ σ z.2.1 < σ z.1 then 1 else 0) *
        ((if z.2.2.1 < z.2.2.2.1 ∧ σ z.2.2.2.1 < σ z.2.2.1 then 1 else 0) *
          (if z.2.2.1 < z.2.2.2.2 ∧ σ z.2.2.1 < σ z.2.2.2.2 then 1 else 0)) := by
    intro z
    unfold J
    by_cases h1 : z.1 < z.2.1 ∧ σ z.2.1 < σ z.1 <;>
    by_cases h2 : z.2.2.1 < z.2.2.2.1 ∧ σ z.2.2.2.1 < σ z.2.2.1 <;>
    by_cases h3 : z.2.2.1 < z.2.2.2.2 ∧ σ z.2.2.1 < σ z.2.2.2.2 <;>
    simp only [h1, h2, h3, and_true, true_and, and_false, false_and, ite_true, ite_false, mul_one,
      mul_zero, zero_mul]
  rw [sum_congr rfl fun z _ => hi z]
  have e : ∀ (A : ℤ) (c : Fin n), (∑ d : Fin n, ∑ f : Fin n,
      A * ((if c < d ∧ σ d < σ c then 1 else 0) * (if c < f ∧ σ c < σ f then 1 else 0))) =
      A * (((lehmerCodeOf σ c).1 : ℤ) * ((n - 1 - c.1 - (lehmerCodeOf σ c).1 : ℕ) : ℤ)) := by
    intro A c
    rw [hl, hh, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
  have e0 : (∑ z : T n, (if z.1 < z.2.1 ∧ σ z.2.1 < σ z.1 then (1 : ℤ) else 0) *
        ((if z.2.2.1 < z.2.2.2.1 ∧ σ z.2.2.2.1 < σ z.2.2.1 then 1 else 0) *
          (if z.2.2.1 < z.2.2.2.2 ∧ σ z.2.2.1 < σ z.2.2.2.2 then 1 else 0))) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ f : Fin n,
        (if a < b ∧ σ b < σ a then (1 : ℤ) else 0) *
          ((if c < d ∧ σ d < σ c then 1 else 0) * (if c < f ∧ σ c < σ f then 1 else 0)) := by
    simp only [Fintype.sum_prod_type]
  rw [e0]
  simp only [e, ← mul_sum, ← sum_mul, ← hl, hh]

open Classical in
theorem card_super {n k : ℕ} (Z : Finset (Fin n)) (hZ : Z.card ≤ k) :
    (univ.filter fun idx : Fin k → Fin n => StrictMono idx ∧ Z ⊆ univ.image idx).card =
      (n - Z.card).choose (k - Z.card) := by
  have h1 : (powersetCard (k - Z.card) (univ \ Z)).card = (n - Z.card).choose (k - Z.card) := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ Z), card_univ, Fintype.card_fin]
  rw [← h1]
  refine card_bij (fun idx _ => univ.image idx \ Z) ?_ ?_ ?_
  · intro idx h
    obtain ⟨hs, hZs⟩ := (mem_filter.mp h).2
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), ?_⟩
    rw [card_sdiff_of_subset hZs, card_image_of_injective _ hs.injective, card_univ,
      Fintype.card_fin]
  · intro a ha b hb hab
    obtain ⟨hs, hZs⟩ := (mem_filter.mp ha).2
    obtain ⟨hs', hZs'⟩ := (mem_filter.mp hb).2
    have e : univ.image a = univ.image b := by
      rw [← sdiff_union_of_subset hZs, ← sdiff_union_of_subset hZs']
      exact congrArg (· ∪ Z) hab
    have hc : (univ.image b).card = k := by
      rw [card_image_of_injective _ hs'.injective, card_univ, Fintype.card_fin]
    exact (orderEmbOfFin_unique hc (fun x => e ▸ mem_image_of_mem a (mem_univ x)) hs).trans
      (orderEmbOfFin_unique hc (fun x => mem_image_of_mem b (mem_univ x)) hs').symm
  · intro S hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    have hdis : Disjoint S Z := by
      rw [disjoint_left]
      exact fun x hx => (mem_sdiff.mp (hsub hx)).2
    have hc : (S ∪ Z).card = k := by
      rw [card_union_of_disjoint hdis, hcard]; omega
    have himg : univ.image ((S ∪ Z).orderEmbOfFin hc) = S ∪ Z := by
      apply coe_injective
      rw [coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
    refine ⟨(S ∪ Z).orderEmbOfFin hc, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · exact ((S ∪ Z).orderEmbOfFin hc).strictMono
    · rw [himg]; exact subset_union_right
    · rw [himg, union_sdiff_cancel_right hdis]

/-! ### The coefficients -/

/-- Number of `k`-subsets of an `n`-set containing a given `u`-subset. -/
def cnt (n k u : ℕ) : ℕ := (n - u).choose (k - u)

def D (n k : ℕ) : ℕ := ∏ u ∈ range 6, cnt n k u

def W (n k u : ℕ) : ℕ := ∏ v ∈ (range 6).erase u, cnt n k v

theorem cnt_W {n k u : ℕ} (hu : u < 6) : cnt n k u * W n k u = D n k :=
  mul_prod_erase _ _ (mem_range.mpr hu)

theorem D_pos {n k : ℕ} (h : k ≤ n) : 0 < D n k :=
  prod_pos fun u _ => Nat.choose_pos (by omega)

open Classical in
noncomputable def coef (n : ℕ) {k : ℕ} (τ : Equiv.Perm (Fin k)) : ℤ :=
  ∑ z : T k, if J τ z then (W n k (im z).card : ℤ) else 0

open Classical in
theorem coef_sum {n k : ℕ} (hk : 5 ≤ k) (σ : Equiv.Perm (Fin n)) :
    ∑ τ : Equiv.Perm (Fin k), coef n τ * (occClassical τ σ : ℤ) =
      (D n k : ℤ) * ∑ z : T n, (if J σ z then (1 : ℤ) else 0) := by
  let G : T n → ℤ := fun z => if J σ z then (W n k (im z).card : ℤ) else 0
  have hstd : ∀ {idx : Fin k → Fin n} (h : StrictMono idx),
      coef n (stdPerm ⟨idx, h.injective⟩ σ) = ∑ z : T k, G (app idx z) := by
    intro idx h
    unfold coef
    refine sum_congr rfl fun z _ => ?_
    have hJ : J (stdPerm ⟨idx, h.injective⟩ σ) z ↔ J σ (app idx z) := by
      simp only [J, app, stdPerm_lt_iff, Function.Embedding.coeFn_mk, h.lt_iff_lt]
    dsimp only [G]
    rw [im_app, card_image_of_injective _ h.injective]
    exact if_congr hJ rfl rfl
  have hT : ∀ {idx : Fin k → Fin n} (h : StrictMono idx), ∑ z : T k, G (app idx z) =
      ∑ z : T n, if im z ⊆ univ.image idx then G z else 0 := by
    intro idx h
    symm
    rw [← sum_filter]
    symm
    refine sum_nbij (app idx) (fun z _ => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      (app_injective h.injective).injOn ?_ fun _ _ => rfl
    · rw [im_app]; exact image_subset_image (subset_univ _)
    · rintro ⟨a, b, c, d, e⟩ hz
      have hz' := (mem_filter.mp (mem_coe.mp hz)).2
      simp only [im, insert_subset_iff, singleton_subset_iff, mem_image, mem_univ, true_and] at hz'
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩, ⟨e', rfl⟩⟩ := hz'
      exact ⟨(a', b', c', d', e'), mem_coe.mpr (mem_univ _), rfl⟩
  have h1 : ∀ τ : Equiv.Perm (Fin k), coef n τ * (occClassical τ σ : ℤ) =
      ∑ idx ∈ univ.filter (fun idx : Fin k → Fin n => StrictMono idx),
        if isOccGen τ (fun _ => false) σ idx then coef n τ else 0 := by
    intro τ
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold occClassical occGen
    congr 1
    ext idx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  rw [sum_congr rfl fun τ _ => h1 τ, sum_comm]
  have h2 : ∀ idx ∈ univ.filter (fun idx : Fin k → Fin n => StrictMono idx),
      (∑ τ : Equiv.Perm (Fin k), if isOccGen τ (fun _ => false) σ idx then coef n τ else 0) =
        ∑ z : T n, if im z ⊆ univ.image idx then G z else 0 := by
    intro idx hidx
    have h := (mem_filter.mp hidx).2
    simp only [isOccGen_classical_iff σ _ h, sum_ite_eq', mem_univ, ite_true]
    rw [hstd h, hT h]
  rw [sum_congr rfl h2, sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, filter_filter, card_super _ (by have := card_im_le z; omega),
    nsmul_eq_mul]
  dsimp only [G]
  split_ifs
  · rw [mul_one, ← cnt_W (card_im_le z)]
    push_cast; rfl
  · rw [mul_zero, mul_zero]

theorem product_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (occClassical (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) σ : ℤ) *
        ((occClassical pat213 σ : ℤ) + occClassical pat231 σ) =
      (∑ p : Fin n, ((lehmerCodeOf σ p).1 : ℤ)) *
        ∑ p : Fin n, ((lehmerCodeOf σ p).1 : ℤ) *
          ((n - 1 - p.1 - (lehmerCodeOf σ p).1 : ℕ) : ℤ) := by
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (occ21 σ)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (occ_mid σ)
  rw [Nat.cast_add] at h2
  rw [h1, h2, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_mul]

/-! ### Digit sums are additive in the digits -/

theorem digit_sum_additive {n k : ℕ} (g : Fin k → ℕ → ℤ) :
    ∃ G : Fin n → ℕ → ℤ, ∀ σ : Equiv.Perm (Fin n),
      ∑ pat : Equiv.Perm (Fin k), (∑ j, g j (lehmerCodeOf pat j).1) * (occClassical pat σ : ℤ) =
        ∑ p, G p (lehmerCodeOf σ p).1 := by
  classical
  refine ⟨fun p a => ∑ j : Fin k, ∑ v ∈ range k, g j v * ((if v + j.1 + 1 ≤ k then
      p.1.choose j.1 * (a.choose v * (n - 1 - p.1 - a).choose (k - 1 - j.1 - v)) else 0 : ℕ) : ℤ),
    fun σ => ?_⟩
  rw [sum_comm]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Equiv.Perm (Fin k))))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range k)
    (g := fun pat : Equiv.Perm (Fin k) => (lehmerCodeOf pat j).1)
    (fun pat _ => mem_range.mpr (lt_of_lt_of_le (lehmerCodeOf pat j).2 (Nat.sub_le _ _)))]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum, ← Nat.cast_sum, ← sum_occClassical_digit_eq σ j v, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun pat hp => ?_
  rw [(mem_filter.mp hp).2]

/-- The code with first digits `a`, `b` and zeros after them. -/
def code2 {n : ℕ} (hn : 3 ≤ n) (a b : Fin 2) : LehmerCode n := fun p =>
  ⟨if p.1 = 0 then a.1 else if p.1 = 1 then b.1 else 0, by
    have := p.2; have := a.2; have := b.2; split_ifs <;> omega⟩

/-- For every `k ≥ 5` and `n ≥ k` the digit-sum condition is not necessary: some homomesic
combination of patterns of length `k` has coefficients that are not sums of functions of single
Lehmer digits of the pattern. -/
theorem exists_homomesic_not_digit_sum {n k : ℕ} (hk : 5 ≤ k) (hn : k ≤ n) :
    ∃ c : Equiv.Perm (Fin k) → ℤ,
      IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
        ∑ pat : Equiv.Perm (Fin k), c pat * (occClassical pat σ : ℤ)) ∧
      ¬ ∃ g : Fin k → ℕ → ℤ, ∀ pat, c pat = ∑ j, g j (lehmerCodeOf pat j).1 := by
  classical
  have hF : ∀ σ : Equiv.Perm (Fin n), ∑ pat : Equiv.Perm (Fin k), coef n pat *
      (occClassical pat σ : ℤ) = (D n k : ℤ) * ((∑ p : Fin n, ((lehmerCodeOf σ p).1 : ℤ)) *
        ∑ p : Fin n, ((lehmerCodeOf σ p).1 : ℤ) *
          ((n - 1 - p.1 - (lehmerCodeOf σ p).1 : ℕ) : ℤ)) := fun σ => by
    rw [coef_sum hk, card_J]
  refine ⟨coef n, ?_, ?_⟩
  · exact isHomomesicZ_congr (fun σ => by rw [hF, product_eq])
      (isHomomesicZ_smul inv_mul_middle_homomesic (D n k : ℤ))
  · rintro ⟨g, hg⟩
    obtain ⟨G, hG⟩ := digit_sum_additive (n := n) g
    have h3 : 3 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    have hv : ∀ a b : Fin 2, G 0 a.1 + (G 1 b.1 + ∑ i : Fin m, G i.succ.succ 0) =
        (D (m + 1 + 1) k : ℤ) * (((a.1 : ℤ) + b.1) *
          ((a.1 : ℤ) * ((m + 1 - a.1 : ℕ) : ℤ) + (b.1 : ℤ) * ((m - b.1 : ℕ) : ℤ))) := by
      intro a b
      have h := (hG ((lehmerEquiv _).symm (code2 h3 a b))).symm
      simp only [← hg] at h
      rw [hF] at h
      have hc : ∀ p, lehmerCodeOf ((lehmerEquiv (m + 1 + 1)).symm (code2 h3 a b)) p =
          code2 h3 a b p := fun p => by rw [← lehmerEquiv_apply, Equiv.apply_symm_apply]
      simp only [hc, Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m)] at h
      have c0 : (code2 h3 a b 0).1 = a.1 := rfl
      have c1 : (code2 h3 a b (Fin.succ 0)).1 = b.1 := rfl
      have c2 : ∀ i : Fin m, (code2 h3 a b i.succ.succ).1 = 0 := fun i => rfl
      simp only [c0, c1, c2, Nat.cast_zero, sum_const_zero, zero_mul, add_zero] at h
      convert h using 5 <;> simp [Fin.val_succ] <;> omega
    have v00 := hv 0 0
    have v01 := hv 0 1
    have v10 := hv 1 0
    have v11 := hv 1 1
    have hm : 1 ≤ m := by omega
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.cast_sub hm, zero_mul, one_mul, add_zero, zero_add, mul_zero]
      at v00 v01 v10 v11
    have hD : (D (m + 1 + 1) k : ℤ) ≠ 0 := by exact_mod_cast (D_pos hn).ne'
    have hzero : (D (m + 1 + 1) k : ℤ) * (2 * m - 1) = 0 := by linear_combination v10 + v01 - v11 - v00
    rcases mul_eq_zero.mp hzero with h | h
    · exact hD h
    · omega

end LehmerProduct
