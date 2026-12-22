import Proofs.LehmerChar_Avg
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
Homomesic sums of classical patterns of every length.

For `j : Fin k` and `v : ℕ` consider all patterns of length `k` in which exactly `v` letters after
position `j` are smaller than the letter at position `j`. The sum of their occurrence counts is
`∑ p, C(p, j) * C(L_p, v) * C(n - 1 - p - L_p, k - 1 - j - v)`, where `L_p` is the Lehmer digit at
position `p`. Every summand depends on one digit, so the sum is homomesic under Lehmer code rotation.
-/

namespace LehmerHomomesy

open Finset

/-- An occurrence of `pat` at a strictly increasing `idx` means that `pat` is the
standardization of `σ ∘ idx`. -/
lemma isOccGen_classical_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) (pat : Equiv.Perm (Fin k))
    {idx : Fin k → Fin n} (hidx : StrictMono idx) :
    isOccGen pat (fun _ => false) σ idx ↔ pat = stdPerm ⟨idx, hidx.injective⟩ σ := by
  constructor
  · rintro ⟨-, -, h⟩
    apply lehmerCodeOf_injective
    funext i
    apply Fin.ext
    change (univ.filter fun t => i < t ∧ pat t < pat i).card =
      (univ.filter fun t => i < t ∧ stdPerm ⟨idx, hidx.injective⟩ σ t <
        stdPerm ⟨idx, hidx.injective⟩ σ i).card
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, stdPerm_lt_iff, Function.Embedding.coeFn_mk, h t i]
  · rintro rfl
    refine ⟨hidx, fun i h => absurd h Bool.false_ne_true, fun a b => ?_⟩
    rw [stdPerm_lt_iff]
    rfl

/-- The places after `j` where `σ ∘ idx` has a smaller value than at `j`. -/
def lowAfter {n k : ℕ} (σ : Equiv.Perm (Fin n)) (idx : Fin k → Fin n) (j : Fin k) :
    Finset (Fin k) :=
  univ.filter fun t => j < t ∧ σ (idx t) < σ (idx j)

open Classical in
/-- Summing over patterns with a prescribed digit counts the tuples with that many later smaller
values. -/
lemma sum_occClassical_digit {n k : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin k) (v : ℕ) :
    ∑ pat ∈ univ.filter (fun pat : Equiv.Perm (Fin k) => (lehmerCodeOf pat j).1 = v),
      occClassical pat σ =
    (univ.filter fun idx : Fin k → Fin n => StrictMono idx ∧ (lowAfter σ idx j).card = v).card := by
  unfold occClassical occGen
  rw [← card_biUnion]
  · congr 1
    ext idx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨pat, hv, hocc⟩
      refine ⟨hocc.1, ?_⟩
      rw [← hv]
      change _ = (univ.filter fun t => j < t ∧ pat t < pat j).card
      unfold lowAfter
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and, hocc.2.2 t j]
    · rintro ⟨hidx, hv⟩
      refine ⟨stdPerm ⟨idx, hidx.injective⟩ σ, ?_, (isOccGen_classical_iff σ _ hidx).mpr rfl⟩
      rw [← hv]
      change (univ.filter fun t => j < t ∧ stdPerm ⟨idx, hidx.injective⟩ σ t <
        stdPerm ⟨idx, hidx.injective⟩ σ j).card = _
      unfold lowAfter
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and, stdPerm_lt_iff, Function.Embedding.coeFn_mk]
  · intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    intro idx hp hq
    simp only [mem_filter, mem_univ, true_and] at hp hq
    exact hpq (((isOccGen_classical_iff σ p hp.1).mp hp).trans
      ((isOccGen_classical_iff σ q hp.1).mp hq).symm)

/-- Positions after `p` with a smaller value, and with a larger value. -/
def lowSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n) : Finset (Fin n) :=
  univ.filter fun q => p < q ∧ σ q < σ p

def highSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n) : Finset (Fin n) :=
  univ.filter fun q => p < q ∧ σ p < σ q

lemma card_lowSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    (lowSet σ p).card = (lehmerCodeOf σ p).1 := rfl

lemma card_highSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    (highSet σ p).card = n - 1 - p.1 - (lehmerCodeOf σ p).1 := by
  have hdis : Disjoint (lowSet σ p) (highSet σ p) := by
    rw [disjoint_left]
    intro q h1 h2
    simp only [lowSet, highSet, mem_filter, mem_univ, true_and] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hun : lowSet σ p ∪ highSet σ p = Ioi p := by
    ext q
    simp only [lowSet, highSet, mem_union, mem_filter, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_trichotomy (σ q) (σ p) with h1 | h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact absurd (σ.injective h1) h.ne'
      · exact Or.inr ⟨h, h1⟩
  have hc := card_union_of_disjoint hdis
  rw [hun, Fin.card_Ioi, card_lowSet] at hc
  omega

open Classical in
/-- The number of tuples through `p` at place `j` is a product of three binomial coefficients. -/
lemma card_tuples_through {n k : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin k) (v : ℕ) (p : Fin n) :
    (univ.filter fun idx : Fin k → Fin n =>
      (StrictMono idx ∧ (lowAfter σ idx j).card = v) ∧ idx j = p).card =
    if v + j.1 + 1 ≤ k then
      p.1.choose j.1 * ((lehmerCodeOf σ p).1.choose v *
        (n - 1 - p.1 - (lehmerCodeOf σ p).1).choose (k - 1 - j.1 - v)) else 0 := by
  have hlow : ∀ idx : Fin k → Fin n, ∀ hidx : StrictMono idx,
      (lowAfter σ idx j).map ⟨idx, hidx.injective⟩ =
        (univ.image idx).filter (· ∈ lowSet σ (idx j)) := by
    intro idx hidx
    ext q
    simp only [lowAfter, lowSet, mem_map, mem_filter, mem_univ, true_and, mem_image,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨t, rfl⟩, hidx h1, h2⟩
    · rintro ⟨⟨t, rfl⟩, h1, h2⟩
      exact ⟨t, ⟨hidx.lt_iff_lt.mp h1, h2⟩, rfl⟩
  have hbelow : ∀ idx : Fin k → Fin n, StrictMono idx →
      ((univ.image idx).filter (· ∈ Iio (idx j))).card = j.1 := by
    intro idx hidx
    have he : (univ.image idx).filter (· ∈ Iio (idx j)) = (Iio j).image idx := by
      ext q
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
      constructor
      · rintro ⟨⟨t, rfl⟩, h⟩
        exact ⟨t, hidx.lt_iff_lt.mp h, rfl⟩
      · rintro ⟨t, h, rfl⟩
        exact ⟨⟨t, rfl⟩, hidx h⟩
    rw [he, card_image_of_injective _ hidx.injective, Fin.card_Iio]
  -- every set through `p` splits into four parts
  have hsplit : ∀ S : Finset (Fin n), p ∈ S → S.card =
      (S.filter (· ∈ Iio p)).card + (S.filter (· ∈ lowSet σ p)).card +
        (S.filter (· ∈ highSet σ p)).card + 1 := by
    intro S hp
    have h1 := card_filter_add_card_filter_not (s := S) (p := fun q => q ∈ Iio p)
    have h2 := card_filter_add_card_filter_not (s := S.filter fun q => ¬ q ∈ Iio p)
      (p := fun q => q ∈ lowSet σ p)
    have h3 := card_filter_add_card_filter_not
      (s := (S.filter fun q => ¬ q ∈ Iio p).filter fun q => ¬ q ∈ lowSet σ p)
      (p := fun q => q ∈ highSet σ p)
    have e1 : (S.filter fun q => ¬ q ∈ Iio p).filter (fun q => q ∈ lowSet σ p) =
        S.filter (· ∈ lowSet σ p) := by
      ext q
      simp only [lowSet, mem_filter, mem_univ, true_and, mem_Iio]
      constructor
      · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, not_lt.mpr b.1.le⟩, b⟩
    have e2 : ((S.filter fun q => ¬ q ∈ Iio p).filter fun q => ¬ q ∈ lowSet σ p).filter
        (fun q => q ∈ highSet σ p) = S.filter (· ∈ highSet σ p) := by
      ext q
      simp only [lowSet, highSet, mem_filter, mem_univ, true_and, mem_Iio]
      constructor
      · rintro ⟨⟨⟨a, -⟩, -⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨⟨a, not_lt.mpr b.1.le⟩, fun h => lt_asymm h.2 b.2⟩, b⟩
    have e3 : ((S.filter fun q => ¬ q ∈ Iio p).filter fun q => ¬ q ∈ lowSet σ p).filter
        (fun q => ¬ q ∈ highSet σ p) = {p} := by
      ext q
      simp only [lowSet, highSet, mem_filter, mem_univ, true_and, mem_Iio, mem_singleton]
      constructor
      · rintro ⟨⟨⟨-, a⟩, b⟩, c⟩
        by_contra hne
        have hlt : p < q := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hne)
        rcases lt_trichotomy (σ q) (σ p) with h | h | h
        · exact b ⟨hlt, h⟩
        · exact hne (σ.injective h)
        · exact c ⟨hlt, h⟩
      · rintro rfl
        exact ⟨⟨⟨hp, lt_irrefl _⟩, fun h => lt_irrefl _ h.1⟩, fun h => lt_irrefl _ h.1⟩
    rw [e1] at h2
    rw [e2, e3, card_singleton] at h3
    omega
  have hcardS : ∀ idx : Fin k → Fin n, StrictMono idx → (univ.image idx).card = k := by
    intro idx hidx
    rw [card_image_of_injective _ hidx.injective, card_univ, Fintype.card_fin]
  split_ifs with hk
  · rw [← card_highSet σ p, ← card_lowSet σ p, ← Fin.card_Iio p, ← card_powersetCard,
      ← card_powersetCard, ← card_powersetCard, ← card_product, ← card_product]
    refine card_bij (fun idx _ => ((univ.image idx).filter (· ∈ Iio p),
      ((univ.image idx).filter (· ∈ lowSet σ p), (univ.image idx).filter (· ∈ highSet σ p))))
      ?_ ?_ ?_
    · rintro idx hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨⟨hidx, hv⟩, rfl⟩ := hi
      have h1 := hbelow idx hidx
      have h2 : ((univ.image idx).filter (· ∈ lowSet σ (idx j))).card = v := by
        rw [← hlow idx hidx, card_map, hv]
      have h3 := hsplit (univ.image idx) (mem_image_of_mem idx (mem_univ j))
      rw [hcardS idx hidx, h1, h2] at h3
      simp only [mem_product, mem_powersetCard]
      refine ⟨⟨fun q hq => (mem_filter.mp hq).2, h1⟩, ⟨fun q hq => (mem_filter.mp hq).2, h2⟩,
        fun q hq => (mem_filter.mp hq).2, by omega⟩
    · rintro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2, h3⟩ := hab
      have himg : univ.image a = univ.image b := by
        have key : ∀ c d : Fin k → Fin n, c j = p → d j = p →
            (univ.image c).filter (· ∈ Iio p) = (univ.image d).filter (· ∈ Iio p) →
            (univ.image c).filter (· ∈ lowSet σ p) = (univ.image d).filter (· ∈ lowSet σ p) →
            (univ.image c).filter (· ∈ highSet σ p) = (univ.image d).filter (· ∈ highSet σ p) →
            univ.image c ⊆ univ.image d := by
          intro c d hc hd g1 g2 g3 q hq
          rcases lt_trichotomy q p with h | h | h
          · have : q ∈ (univ.image c).filter (· ∈ Iio p) := mem_filter.mpr ⟨hq, mem_Iio.mpr h⟩
            rw [g1] at this
            exact (mem_filter.mp this).1
          · rw [h, ← hd]
            exact mem_image_of_mem d (mem_univ j)
          · rcases lt_trichotomy (σ q) (σ p) with h' | h' | h'
            · have : q ∈ (univ.image c).filter (· ∈ lowSet σ p) :=
                mem_filter.mpr ⟨hq, mem_filter.mpr ⟨mem_univ _, h, h'⟩⟩
              rw [g2] at this
              exact (mem_filter.mp this).1
            · exact absurd (σ.injective h') h.ne'
            · have : q ∈ (univ.image c).filter (· ∈ highSet σ p) :=
                mem_filter.mpr ⟨hq, mem_filter.mpr ⟨mem_univ _, h, h'⟩⟩
              rw [g3] at this
              exact (mem_filter.mp this).1
        exact subset_antisymm (key a b ha.2 hb.2 h1 h2 h3)
          (key b a hb.2 ha.2 h1.symm h2.symm h3.symm)
      have ea := orderEmbOfFin_unique (hcardS b hb.1.1) (f := a)
        (fun x => by rw [← himg]; exact mem_image_of_mem a (mem_univ x)) ha.1.1
      have eb := orderEmbOfFin_unique (hcardS b hb.1.1) (f := b)
        (fun x => mem_image_of_mem b (mem_univ x)) hb.1.1
      rw [ea, ← eb]
    · rintro ⟨A, B, C⟩ hABC
      simp only [mem_product, mem_powersetCard] at hABC
      obtain ⟨⟨hA, cA⟩, ⟨hB, cB⟩, hC, cC⟩ := hABC
      have hA' : ∀ q ∈ A, q < p := fun q hq => mem_Iio.mp (hA hq)
      have hB' : ∀ q ∈ B, p < q ∧ σ q < σ p := fun q hq => by
        have := hB hq
        simpa only [lowSet, mem_filter, mem_univ, true_and] using this
      have hC' : ∀ q ∈ C, p < q ∧ σ p < σ q := fun q hq => by
        have := hC hq
        simpa only [highSet, mem_filter, mem_univ, true_and] using this
      set S : Finset (Fin n) := insert p (A ∪ (B ∪ C)) with hS
      have hpS : p ∈ S := mem_insert_self _ _
      have s1 : S.filter (· ∈ Iio p) = A := by
        ext q
        simp only [hS, mem_filter, mem_insert, mem_union, mem_Iio]
        constructor
        · rintro ⟨rfl | h | h | h, hq⟩
          · exact absurd hq (lt_irrefl _)
          · exact h
          · exact absurd hq (lt_asymm (hB' q h).1)
          · exact absurd hq (lt_asymm (hC' q h).1)
        · exact fun h => ⟨Or.inr (Or.inl h), hA' q h⟩
      have s2 : S.filter (· ∈ lowSet σ p) = B := by
        ext q
        simp only [hS, lowSet, mem_filter, mem_insert, mem_union, mem_univ, true_and]
        constructor
        · rintro ⟨rfl | h | h | h, hq⟩
          · exact absurd hq.1 (lt_irrefl _)
          · exact absurd hq.1 (lt_asymm (hA' q h))
          · exact h
          · exact absurd hq.2 (lt_asymm (hC' q h).2)
        · exact fun h => ⟨Or.inr (Or.inr (Or.inl h)), hB' q h⟩
      have s3 : S.filter (· ∈ highSet σ p) = C := by
        ext q
        simp only [hS, highSet, mem_filter, mem_insert, mem_union, mem_univ, true_and]
        constructor
        · rintro ⟨rfl | h | h | h, hq⟩
          · exact absurd hq.1 (lt_irrefl _)
          · exact absurd hq.1 (lt_asymm (hA' q h))
          · exact absurd hq.2 (lt_asymm (hB' q h).2)
          · exact h
        · exact fun h => ⟨Or.inr (Or.inr (Or.inr h)), hC' q h⟩
      have hSc : S.card = k := by
        have h := hsplit S hpS
        rw [s1, s2, s3, cA, cB, cC] at h
        omega
      have himg : univ.image (S.orderEmbOfFin hSc) = S := by
        rw [← coe_inj, coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
      have hmono : StrictMono (S.orderEmbOfFin hSc) := (S.orderEmbOfFin hSc).strictMono
      have hj : S.orderEmbOfFin hSc j = p := by
        obtain ⟨t, -, ht⟩ := mem_image.mp (by rw [himg]; exact hpS :
          p ∈ univ.image (S.orderEmbOfFin hSc))
        have h : ((univ.image (S.orderEmbOfFin hSc)).filter
            (· ∈ Iio (S.orderEmbOfFin hSc t))).card = t.1 := by
          have he : (univ.image (S.orderEmbOfFin hSc)).filter
              (· ∈ Iio (S.orderEmbOfFin hSc t)) = (Iio t).image (S.orderEmbOfFin hSc) := by
            ext q
            simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
            constructor
            · rintro ⟨⟨u, rfl⟩, h⟩
              exact ⟨u, hmono.lt_iff_lt.mp h, rfl⟩
            · rintro ⟨u, h, rfl⟩
              exact ⟨⟨u, rfl⟩, hmono h⟩
          rw [he, card_image_of_injective _ hmono.injective, Fin.card_Iio]
        rw [ht, himg, s1, cA] at h
        rw [← ht]
        congr 1
        exact Fin.ext h
      refine ⟨S.orderEmbOfFin hSc, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨⟨hmono, ?_⟩, hj⟩
        have h := congrArg card (hlow _ hmono)
        rw [card_map, himg, hj, s2, cB] at h
        exact h
      · rw [himg, s1, s2, s3]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro idx - ⟨⟨hidx, hv⟩, rfl⟩
    have h2 : ((univ.image idx).filter (· ∈ lowSet σ (idx j))).card = v := by
      rw [← hlow idx hidx, card_map, hv]
    have h3 := hsplit (univ.image idx) (mem_image_of_mem idx (mem_univ j))
    rw [hcardS idx hidx, hbelow idx hidx, h2] at h3
    omega

open Classical in
/-- The closed formula: a sum over positions of functions of a single Lehmer digit. -/
theorem sum_occClassical_digit_eq {n k : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin k) (v : ℕ) :
    ∑ pat ∈ univ.filter (fun pat : Equiv.Perm (Fin k) => (lehmerCodeOf pat j).1 = v),
      occClassical pat σ =
    ∑ p : Fin n, if v + j.1 + 1 ≤ k then
      p.1.choose j.1 * ((lehmerCodeOf σ p).1.choose v *
        (n - 1 - p.1 - (lehmerCodeOf σ p).1).choose (k - 1 - j.1 - v)) else 0 := by
  rw [sum_occClassical_digit, card_eq_sum_card_fiberwise (f := fun idx => idx j) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun p _ => ?_
  rw [filter_filter]
  exact card_tuples_through σ j v p

/-- For every length `k`, every place `j`, and every `v`: the total number of occurrences of the
patterns in which exactly `v` letters after place `j` are smaller than the letter at place `j` is
homomesic under Lehmer code rotation, for every `n`. -/
theorem digit_pattern_sum_homomesic {n k : ℕ} (j : Fin k) (v : ℕ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ pat ∈ univ.filter (fun pat : Equiv.Perm (Fin k) => (lehmerCodeOf pat j).1 = v),
        (occClassical pat σ : ℤ)) := by
  classical
  let g : Fin n → ℕ → ℤ := fun p a => ((if v + j.1 + 1 ≤ k then
    p.1.choose j.1 * (a.choose v * (n - 1 - p.1 - a).choose (k - 1 - j.1 - v)) else 0 : ℕ) : ℤ)
  refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_sum (univ : Finset (Fin n))
    (fun p σ => g p (lehmerCodeOf σ p).1) (fun p _ => isHomomesicZ_digit_fn p (g p)))
  have h := sum_occClassical_digit_eq σ j v
  have h2 := congrArg (Nat.cast : ℕ → ℤ) h
  rw [Nat.cast_sum, Nat.cast_sum] at h2
  exact h2.symm

end LehmerHomomesy
