import Proofs.LehmerAdj_Count
import Proofs.LehmerSwap
import Proofs.LehmerDigitPattern
import Proofs.LehmerHomomesy_Vincular3
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The lower bound for patterns whose last two letters are adjacent

`homSpaceV adj n` is the space of rational combinations of vincular patterns with adjacency mask
`adj` that have the same average on every orbit of Lehmer code rotation on `S_n`. For the mask in
which exactly the last two letters are adjacent its dimension is at least `k`, for all `n ≥ k ≥ 3`.
-/

open Finset LehmerHomomesy

namespace LehmerAdj

/-- The functions on `S_n` with the same average on every orbit of Lehmer code rotation. -/
noncomputable def homFun (n : ℕ) : Submodule ℚ (Equiv.Perm (Fin n) → ℚ) where
  carrier := {f | ∀ σ τ : Equiv.Perm (Fin n),
    (∑ x ∈ orbitFinset σ, f x) / (orbitFinset σ).card =
      (∑ x ∈ orbitFinset τ, f x) / (orbitFinset τ).card}
  zero_mem' := fun σ τ => by simp
  add_mem' := fun {f g} hf hg σ τ => by
    simp only [Pi.add_apply, sum_add_distrib, add_div, hf σ τ, hg σ τ]
  smul_mem' := fun q f hf σ τ => by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc, hf σ τ]

/-- The combination of vincular pattern counts with coefficients `c`. -/
noncomputable def vinc {k : ℕ} (adj : Fin (k - 1) → Bool) (n : ℕ) :
    (Equiv.Perm (Fin k) → ℚ) →ₗ[ℚ] (Equiv.Perm (Fin n) → ℚ) where
  toFun c σ := ∑ pat, c pat * (occGen pat adj σ : ℚ)
  map_add' c d := by funext σ; simp [add_mul, sum_add_distrib]
  map_smul' q c := by funext σ; simp [mul_sum, mul_assoc]

/-- The coefficient vectors whose combination has the same average on every orbit. -/
noncomputable def homSpaceV {k : ℕ} (adj : Fin (k - 1) → Bool) (n : ℕ) :
    Submodule ℚ (Equiv.Perm (Fin k) → ℚ) := (homFun n).comap (vinc adj n)

/-- The mask in which exactly the last two letters are adjacent. -/
def lastAdj (k : ℕ) : Fin (k - 1) → Bool := fun i => decide (i.1 + 2 = k)

/-! ### Homomesic functions of one digit or two adjacent digits -/

lemma homFun_of_int {n : ℕ} {g : Equiv.Perm (Fin n) → ℤ} (hg : IsHomomesicZ g) :
    (fun σ => (g σ : ℚ)) ∈ homFun n := by
  intro σ τ
  have hpos : ∀ σ : Equiv.Perm (Fin n), ((orbitFinset σ).card : ℚ) ≠ 0 := fun σ => by
    rw [orbitFinset_card]
    exact_mod_cast (orbitPeriod_pos n).ne'
  rw [div_eq_div_iff (hpos σ) (hpos τ)]
  beta_reduce
  exact_mod_cast hg σ τ

/-- The indicator of `σ r < σ p`, for positions given as natural numbers. -/
def X {n : ℕ} (σ : Equiv.Perm (Fin n)) (p r : ℕ) : ℚ :=
  if h : p < n ∧ r < n then (if σ ⟨r, h.2⟩ < σ ⟨p, h.1⟩ then 1 else 0) else 0

lemma X_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (p r : Fin n) :
    X σ p.1 r.1 = if σ r < σ p then 1 else 0 := by
  unfold X
  rw [dif_pos ⟨p.2, r.2⟩]

lemma row_mem {n p : ℕ} (hp : p < n) :
    (fun σ : Equiv.Perm (Fin n) => ∑ r ∈ range n, if p < r then X σ p r else 0) ∈ homFun n := by
  have h := homFun_of_int (digit_homomesic (n := n) ⟨p, hp⟩)
  convert h using 2 with σ
  rw [← Fin.sum_univ_eq_sum_range (fun r => if p < r then X σ p r else 0) n]
  change _ = (((univ.filter fun j => (⟨p, hp⟩ : Fin n) < j ∧ σ j < σ ⟨p, hp⟩).card : ℤ) : ℚ)
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [X_fin σ ⟨p, hp⟩ r]
  by_cases h1 : p < r.1
  · have h2 : (⟨p, hp⟩ : Fin n) < r := h1
    simp only [h1, h2, true_and, ite_true]
  · have h2 : ¬ (⟨p, hp⟩ : Fin n) < r := h1
    simp only [h1, h2, false_and, ite_false]

lemma desc_mem {n p : ℕ} (hp : p + 1 < n) :
    (fun σ : Equiv.Perm (Fin n) => X σ p (p + 1)) ∈ homFun n := by
  have h := homFun_of_int (isHomomesicZ_adj_pair_fn (n := n) ⟨p, by omega⟩ hp
    (fun a b => if a ≤ b then 0 else 1))
  convert h using 2 with σ
  have h1 := asc_iff_digit_le σ (b := ⟨p, by omega⟩) (c := ⟨p + 1, hp⟩) rfl
  have h2 : σ ⟨p, by omega⟩ ≠ σ ⟨p + 1, hp⟩ := fun h => by
    have := congrArg Fin.val (σ.injective h)
    simp at this
  rw [X_fin σ ⟨p, by omega⟩ ⟨p + 1, hp⟩]
  by_cases h3 : (σ ⟨p, by omega⟩).1 < (σ ⟨p + 1, hp⟩).1
  · have h4 : ¬ σ ⟨p + 1, hp⟩ < σ ⟨p, by omega⟩ := fun h => lt_asymm h h3
    rw [if_neg h4, if_pos (h1.1 h3), Int.cast_zero]
  · have h4 : σ ⟨p + 1, hp⟩ < σ ⟨p, by omega⟩ := lt_of_le_of_ne (not_lt.1 h3) h2.symm
    rw [if_pos h4, if_neg fun h => h3 (h1.2 h), Int.cast_one]

/-! ### Occurrences as sets of positions -/

/-- The set of the first `d + 2` positions of an occurrence. -/
def im {d N : ℕ} (idx : Fin (d + 3) → Fin (N + 1)) : Finset ℕ :=
  univ.image fun a : Fin (d + 2) => (idx a.castSucc).1

/-- Increasing tuples whose last two entries are adjacent. -/
def Val {d N : ℕ} (idx : Fin (d + 3) → Fin (N + 1)) : Prop :=
  StrictMono idx ∧ (idx (Fin.last (d + 2))).1 = (idx (Fin.last (d + 1)).castSucc).1 + 1

lemma val_mono {d N : ℕ} {idx : Fin (d + 3) → Fin (N + 1)} (h : StrictMono idx) :
    StrictMono fun a : Fin (d + 2) => (idx a.castSucc).1 := fun a b hab =>
  h (Fin.castSucc_lt_castSucc_iff.2 hab)

lemma occ_iff {d N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (pat : Equiv.Perm (Fin (d + 3)))
    {idx : Fin (d + 3) → Fin (N + 1)} (h : Val idx) :
    isOccGen pat (lastAdj (d + 3)) σ idx ↔ pat = stdPerm ⟨idx, h.1.injective⟩ σ := by
  rw [← isOccGen_classical_iff σ pat h.1]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, fun i hi => absurd hi Bool.false_ne_true, h3⟩
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, fun i hi => ?_, h3⟩
    have hi' : i.1 + 2 = d + 3 := by simpa [lastAdj] using hi
    have e1 : (⟨i.1 + 1, by omega⟩ : Fin (d + 3)) = Fin.last (d + 2) := Fin.ext (by simp; omega)
    have e2 : (⟨i.1, by omega⟩ : Fin (d + 3)) = (Fin.last (d + 1)).castSucc :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
    exact h.2

lemma val_of_occ {d N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {pat : Equiv.Perm (Fin (d + 3))}
    {idx : Fin (d + 3) → Fin (N + 1)} (h : isOccGen pat (lastAdj (d + 3)) σ idx) : Val idx := by
  refine ⟨h.1, ?_⟩
  exact h.2.1 ⟨d + 1, by omega⟩ (by simp [lastAdj])

open Classical in
lemma sum_val {d N : ℕ} (G : Finset ℕ → ℚ) :
    ∑ idx ∈ univ.filter (fun idx : Fin (d + 3) → Fin (N + 1) => Val idx), G (im idx) =
      ∑ S ∈ powersetCard (d + 2) (range N), G S := by
  refine sum_nbij im ?_ ?_ ?_ fun _ _ => rfl
  · intro idx h
    have h := (mem_filter.1 h).2
    rw [mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      have h1 : idx a.castSucc < idx (Fin.last (d + 2)) := h.1 (Fin.castSucc_lt_last a)
      have h2 := (idx (Fin.last (d + 2))).2
      rw [Fin.lt_def] at h1
      exact mem_range.2 (by omega)
    · unfold im
      rw [card_image_of_injective _ (val_mono h.1).injective, card_univ, Fintype.card_fin]
  · intro f hf g hg hfg
    have hf := (mem_filter.1 (mem_coe.1 hf)).2
    have hg := (mem_filter.1 (mem_coe.1 hg)).2
    have hc : (im g).card = d + 2 := by
      unfold im
      rw [card_image_of_injective _ (val_mono hg.1).injective, card_univ, Fintype.card_fin]
    have e : (fun a : Fin (d + 2) => (f a.castSucc).1) = fun a => (g a.castSucc).1 :=
      (orderEmbOfFin_unique hc (fun x => hfg ▸ mem_image_of_mem _ (mem_univ x))
        (val_mono hf.1)).trans (orderEmbOfFin_unique hc
          (fun x => mem_image_of_mem _ (mem_univ x)) (val_mono hg.1)).symm
    funext a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · apply Fin.ext
      rw [hf.2, hg.2]
      exact congrArg (· + 1) (congrFun e (Fin.last (d + 1)))
    · exact Fin.ext (congrFun e b)
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_coe.1 hS)
    have hlt : ∀ a, S.orderEmbOfFin h2 a < N := fun a =>
      mem_range.1 (h1 (orderEmbOfFin_mem S h2 a))
    let idx : Fin (d + 3) → Fin (N + 1) := Fin.lastCases
      ⟨S.orderEmbOfFin h2 (Fin.last (d + 1)) + 1, by have := hlt (Fin.last (d + 1)); omega⟩
      (fun a => ⟨S.orderEmbOfFin h2 a, by have := hlt a; omega⟩)
    have i1 : ∀ a : Fin (d + 2), (idx a.castSucc).1 = S.orderEmbOfFin h2 a := fun a => by
      simp only [idx, Fin.lastCases_castSucc]
    have i2 : (idx (Fin.last (d + 2))).1 = S.orderEmbOfFin h2 (Fin.last (d + 1)) + 1 := by
      simp only [idx, Fin.lastCases_last]
    refine ⟨idx, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩), ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
      · intro h; exact absurd h (lt_irrefl _)
      · intro h; exact absurd h (not_lt.2 (Fin.le_last _))
      · intro _
        rw [Fin.lt_def, i1, i2]
        have := (S.orderEmbOfFin h2).monotone (Fin.le_last a)
        omega
      · intro h
        rw [Fin.lt_def, i1, i1]
        exact (S.orderEmbOfFin h2).strictMono (Fin.castSucc_lt_castSucc_iff.1 h)
    · rw [i2, i1]
    · unfold im
      simp only [i1]
      apply coe_injective
      rw [coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]

/-- The combination of counts as a sum over sets of positions. -/
lemma vinc_eq {d N : ℕ} {c : Equiv.Perm (Fin (d + 3)) → ℚ} {σ : Equiv.Perm (Fin (N + 1))}
    {G : Finset ℕ → ℚ} (h : ∀ idx (hi : Val idx), c (stdPerm ⟨idx, hi.1.injective⟩ σ) = G (im idx)) :
    vinc (lastAdj (d + 3)) (N + 1) c σ = ∑ S ∈ powersetCard (d + 2) (range N), G S := by
  classical
  rw [← sum_val]
  change ∑ pat, c pat * (occGen pat (lastAdj (d + 3)) σ : ℚ) = _
  unfold occGen
  simp only [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun idx _ => ?_
  split_ifs with hi
  · rw [← h idx hi, sum_eq_single (stdPerm ⟨idx, hi.1.injective⟩ σ)]
    · rw [if_pos ((occ_iff σ _ hi).2 rfl)]; simp
    · intro pat _ hne
      rw [if_neg fun ho => hne ((occ_iff σ _ hi).1 ho)]; simp
    · intro h; exact absurd (mem_univ _) h
  · refine sum_eq_zero fun pat _ => ?_
    rw [if_neg fun ho => hi (val_of_occ ho)]; simp

lemma rk_im {d N : ℕ} {idx : Fin (d + 3) → Fin (N + 1)} (h : StrictMono idx) (a : Fin (d + 2)) :
    rk (im idx) (idx a.castSucc).1 = a.1 := by
  have he : im idx ∩ range (idx a.castSucc).1 =
      (Iio a).image fun b : Fin (d + 2) => (idx b.castSucc).1 := by
    ext x
    simp only [im, mem_inter, mem_image, mem_univ, true_and, mem_range, mem_Iio]
    constructor
    · rintro ⟨⟨b, rfl⟩, hb⟩
      exact ⟨b, (val_mono h).lt_iff_lt.1 hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, rfl⟩, val_mono h hb⟩
  unfold rk
  rw [he, card_image_of_injective _ (val_mono h).injective, Fin.card_Iio]

/-! ### The generators -/

/-- The comparison of the last two letters. -/
def cK (d : ℕ) (pat : Equiv.Perm (Fin (d + 3))) : ℚ :=
  if pat (Fin.last (d + 2)) < pat (Fin.last (d + 1)).castSucc then 1 else 0

/-- A weighted number of descents of the pattern. -/
def cE (N d e : ℕ) (pat : Equiv.Perm (Fin (d + 3))) : ℚ :=
  ∑ i : Fin (d + 2), ∑ j : Fin (d + 2), if i < j then
    (i.1.choose e : ℚ) * (gam (N - 2 - e) (d - e) (j.1 - 1 - e) *
      (if pat j.castSucc < pat i.castSucc then 1 else 0) +
      if j.1 = d + 1 then (if pat (Fin.last (d + 2)) < pat i.castSucc then 1 else 0) else 0) else 0

lemma one_mem (N d : ℕ) : (fun _ => 1) ∈ homSpaceV (lastAdj (d + 3)) (N + 1) := by
  change vinc _ _ _ ∈ homFun _
  have h : vinc (lastAdj (d + 3)) (N + 1) (fun _ => 1) =
      fun _ => (((powersetCard (d + 2) (range N)).card : ℤ) : ℚ) := by
    funext σ
    rw [vinc_eq (G := fun _ => 1) fun _ _ => rfl]
    simp
  rw [h]
  exact homFun_of_int (isHomomesicZ_const _)

lemma cK_mem (N d : ℕ) : cK d ∈ homSpaceV (lastAdj (d + 3)) (N + 1) := by
  change vinc _ _ _ ∈ homFun _
  have h : vinc (lastAdj (d + 3)) (N + 1) (cK d) = ∑ q ∈ range N,
      (((powersetCard (d + 2) (range N)).filter fun S => q ∈ S ∧ rk S q = d + 1).card : ℚ) •
        fun σ => X σ q (q + 1) := by
    funext σ
    rw [vinc_eq (G := fun S => ∑ q ∈ S.filter (fun q => rk S q = d + 1), X σ q (q + 1))]
    · rw [Finset.sum_apply, sum_comm' (t' := range N) (s' := fun q =>
        (powersetCard (d + 2) (range N)).filter fun S => q ∈ S ∧ rk S q = d + 1)]
      · refine sum_congr rfl fun q _ => ?_
        rw [sum_const, nsmul_eq_mul]; rfl
      · intro S q
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.1.1 h.2.1⟩, fun h => h.1⟩
    · intro idx hi
      have e : (im idx).filter (fun q => rk (im idx) q = d + 1) =
          {(idx (Fin.last (d + 1)).castSucc).1} := by
        ext x
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨a, -, rfl⟩ := mem_image.1 h1
          rw [rk_im hi.1] at h2
          rw [show a = Fin.last (d + 1) from Fin.ext h2]
        · rintro rfl
          exact ⟨mem_image_of_mem _ (mem_univ _), by rw [rk_im hi.1]; rfl⟩
      have e2 := X_fin σ (idx (Fin.last (d + 1)).castSucc) (idx (Fin.last (d + 2)))
      rw [hi.2] at e2
      rw [e, sum_singleton, e2]
      unfold cK
      simp only [stdPerm_lt_iff, Function.Embedding.coeFn_mk]
  rw [h]
  refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (desc_mem ?_)
  have := mem_range.1 hq; omega

lemma cE_mem {N d e : ℕ} (he : e ≤ d) (hN : d + 2 ≤ N) :
    cE N d e ∈ homSpaceV (lastAdj (d + 3)) (N + 1) := by
  change vinc _ _ _ ∈ homFun _
  obtain ⟨t, ht⟩ := sum_pairSum he hN
  have h : vinc (lastAdj (d + 3)) (N + 1) (cE N d e) = ∑ p ∈ range N,
      (((p.choose e : ℚ) * ((N - 2 - e).choose (d - e) : ℚ)) •
        (fun σ : Equiv.Perm (Fin (N + 1)) => ∑ r ∈ range (N + 1), if p < r then X σ p r else 0) +
        t p • fun σ => X σ p (p + 1)) := by
    funext σ
    rw [vinc_eq (G := pairSum N d e (X σ)), ht, Finset.sum_apply]
    · rfl
    · intro idx hi
      unfold pairSum cE
      have hinj := (val_mono hi.1).injective.injOn (s := (univ : Finset (Fin (d + 2))))
      unfold im
      rw [sum_image hinj]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_image hinj]
      refine sum_congr rfl fun j _ => ?_
      change _ = if (idx i.castSucc).1 < (idx j.castSucc).1 then
        ((rk (im idx) (idx i.castSucc).1).choose e : ℚ) * (gam (N - 2 - e) (d - e)
          (rk (im idx) (idx j.castSucc).1 - 1 - e) * X σ (idx i.castSucc).1 (idx j.castSucc).1 +
          if rk (im idx) (idx j.castSucc).1 = d + 1 then
            X σ (idx i.castSucc).1 ((idx j.castSucc).1 + 1) else 0) else 0
      rw [rk_im hi.1, rk_im hi.1, X_fin]
      have hij : (idx i.castSucc).1 < (idx j.castSucc).1 ↔ i < j := (val_mono hi.1).lt_iff_lt
      simp only [hij, stdPerm_lt_iff, Function.Embedding.coeFn_mk]
      by_cases hj : j.1 = d + 1
      · have hj' : j = Fin.last (d + 1) := Fin.ext hj
        subst hj'
        rw [← hi.2, X_fin]
      · simp only [hj, ite_false]
  rw [h]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hpN := mem_range.1 hp
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem (by omega)))
    (Submodule.smul_mem _ _ (desc_mem (by omega)))

/-! ### Independence -/

/-- The pattern that is increasing except for its last letter, which has value `i`. -/
def wt (d : ℕ) (i : Fin (d + 3)) : Equiv.Perm (Fin (d + 3)) :=
  LehmerSwap.move i (Fin.last (d + 2))

lemma wt_last (d : ℕ) (i : Fin (d + 3)) : wt d i (Fin.last (d + 2)) = i := by
  simp [wt, LehmerSwap.move]

lemma wt_castSucc (d : ℕ) (i : Fin (d + 3)) (a : Fin (d + 2)) :
    wt d i a.castSucc = i.succAbove a := by
  rw [← Fin.succAbove_last_apply]
  simp [wt, LehmerSwap.move, -Fin.succAbove_last]

lemma wt_lt (d : ℕ) (i : Fin (d + 3)) (a : Fin (d + 2)) :
    wt d i (Fin.last (d + 2)) < wt d i a.castSucc ↔ i.1 ≤ a.1 := by
  rw [wt_last, wt_castSucc, Fin.lt_succAbove_iff_le_castSucc]
  rfl

lemma cK_wt (d : ℕ) (i : Fin (d + 3)) : cK d (wt d i) = if i.1 ≤ d + 1 then 1 else 0 := by
  unfold cK
  simp only [wt_lt, Fin.val_last]

lemma cE_wt (N d e : ℕ) (i : Fin (d + 3)) :
    cE N d e (wt d i) = ∑ u ∈ range (d + 1), if i.1 ≤ u then (u.choose e : ℚ) else 0 := by
  have h1 : ∀ a b : Fin (d + 2), a < b → ¬ wt d i b.castSucc < wt d i a.castSucc := by
    intro a b hab h
    rw [wt_castSucc, wt_castSucc, Fin.succAbove_lt_succAbove_iff] at h
    exact lt_asymm hab h
  unfold cE
  have h2 : ∀ a : Fin (d + 2), (∑ b : Fin (d + 2), if a < b then
      (a.1.choose e : ℚ) * (gam (N - 2 - e) (d - e) (b.1 - 1 - e) *
        (if wt d i b.castSucc < wt d i a.castSucc then 1 else 0) +
        if b.1 = d + 1 then (if wt d i (Fin.last (d + 2)) < wt d i a.castSucc then 1 else 0)
        else 0) else 0) =
      if a.1 < d + 1 then (if i.1 ≤ a.1 then (a.1.choose e : ℚ) else 0) else 0 := by
    intro a
    rw [sum_eq_single (Fin.last (d + 1))]
    · have h3 : a < Fin.last (d + 1) ↔ a.1 < d + 1 := Iff.rfl
      by_cases ha : a.1 < d + 1
      · rw [if_pos (h3.2 ha), if_neg (h1 _ _ (h3.2 ha)), if_pos ha, Fin.val_last, if_pos rfl]
        simp only [wt_lt]
        split_ifs <;> simp
      · rw [if_neg fun h => ha (h3.1 h), if_neg ha]
    · intro b _ hb
      have h3 : b.1 ≠ d + 1 := fun h => hb (Fin.ext h)
      split_ifs with hab h4
      · exact absurd h4 (h1 _ _ hab)
      · simp
      · rfl
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl fun a _ => h2 a, Fin.sum_univ_eq_sum_range
    (fun u => if u < d + 1 then (if i.1 ≤ u then (u.choose e : ℚ) else 0) else 0) (d + 2),
    sum_range_succ, if_neg (lt_irrefl _), add_zero]
  exact sum_congr rfl fun u hu => if_pos (mem_range.1 hu)

/-- The generators: the constant, the comparison of the last two letters, and `d + 1` weighted
descent numbers. -/
def gen (N d : ℕ) : Option (Option (Fin (d + 1))) → Equiv.Perm (Fin (d + 3)) → ℚ
  | none => fun _ => 1
  | some none => cK d
  | some (some e) => cE N d e.1

lemma gen_indep (N d : ℕ) : LinearIndependent ℚ (gen N d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have rel : ∀ i, i < d + 3 → g none + (g (some none) * (if i ≤ d + 1 then 1 else 0) +
      ∑ e : Fin (d + 1), g (some (some e)) *
        ∑ u ∈ range (d + 1), if i ≤ u then (u.choose e.1 : ℚ) else 0) = 0 := by
    intro i hi
    have h := congrFun hg (wt d ⟨i, hi⟩)
    rw [Fintype.sum_option, Fintype.sum_option] at h
    simpa [gen, cK_wt, cE_wt, Finset.sum_apply] using h
  have zero : ∀ i, d + 1 ≤ i → ∀ e : Fin (d + 1),
      (∑ u ∈ range (d + 1), if i ≤ u then (u.choose e.1 : ℚ) else 0) = 0 := by
    intro i hi e
    refine sum_eq_zero fun u hu => if_neg ?_
    have := mem_range.1 hu; omega
  have g0 : g none = 0 := by
    have h := rel (d + 2) (by omega)
    simp only [zero (d + 2) (by omega)] at h
    simpa using h
  have g1 : g (some none) = 0 := by
    have h := rel (d + 1) (by omega)
    simp only [zero (d + 1) le_rfl, g0] at h
    simpa using h
  have rel2 : ∀ i, i ≤ d → ∑ e : Fin (d + 1), g (some (some e)) * (i.choose e.1 : ℚ) = 0 := by
    intro i hi
    have h1 := rel i (by omega)
    have h2 := rel (i + 1) (by omega)
    rw [g0, g1] at h1 h2
    have h3 : ∀ e : Fin (d + 1), (∑ u ∈ range (d + 1), if i ≤ u then (u.choose e.1 : ℚ) else 0) =
        (∑ u ∈ range (d + 1), if i + 1 ≤ u then (u.choose e.1 : ℚ) else 0) +
          (i.choose e.1 : ℚ) := by
      intro e
      have h4 : (i.choose e.1 : ℚ) =
          ∑ u ∈ range (d + 1), if u = i then (u.choose e.1 : ℚ) else 0 := by
        rw [sum_ite_eq' (range (d + 1)) i fun u => (u.choose e.1 : ℚ),
          if_pos (mem_range.2 (by omega))]
      rw [h4, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rcases lt_trichotomy u i with h | h | h
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
      · rw [if_pos (by omega), if_neg (by omega), if_pos h, zero_add]
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
    simp only [h3, mul_add, sum_add_distrib] at h1
    linear_combination h1 - h2
  have g2 : ∀ m, ∀ e : Fin (d + 1), e.1 = m → g (some (some e)) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro e he
      have h := rel2 e.1 (by have := e.2; omega)
      rw [sum_eq_single e] at h
      · simpa using h
      · intro b _ hb
        rcases lt_or_ge b.1 e.1 with h1 | h1
        · rw [ih b.1 (by omega) b rfl, zero_mul]
        · have h2 : e.1 < b.1 := lt_of_le_of_ne h1 fun h => hb (Fin.ext h.symm)
          rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero]
      · intro h; exact absurd (mem_univ _) h
  intro o
  match o with
  | none => exact g0
  | some none => exact g1
  | some (some e) => exact g2 e.1 e rfl

lemma gen_mem {N d : ℕ} (hN : d + 2 ≤ N) (o : Option (Option (Fin (d + 1)))) :
    gen N d o ∈ homSpaceV (lastAdj (d + 3)) (N + 1) := by
  match o with
  | none => exact one_mem N d
  | some none => exact cK_mem N d
  | some (some e) => exact cE_mem (by have := e.2; omega) hN

/-- **Lower bound.** For `n ≥ k ≥ 3` the space of homomesic combinations of the patterns of length
`k` whose last two letters are adjacent has dimension at least `k`. -/
theorem le_finrank_homSpaceV {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    k ≤ Module.finrank ℚ (homSpaceV (lastAdj k) n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let v : Option (Option (Fin (d + 1))) → homSpaceV (lastAdj (d + 3)) (N + 1) := fun o =>
    ⟨gen N d o, gen_mem (by omega) o⟩
  have hv : LinearIndependent ℚ v :=
    LinearIndependent.of_comp (homSpaceV (lastAdj (d + 3)) (N + 1)).subtype (gen_indep N d)
  have h := hv.fintype_card_le_finrank
  rwa [Fintype.card_option, Fintype.card_option, Fintype.card_fin] at h

end LehmerAdj
