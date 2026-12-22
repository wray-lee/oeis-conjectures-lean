import Proofs.LehmerChar_Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Tail averages: the general averaging lemma (average over `S_r` via
`Equiv.Perm.viaEmbedding`), `tailCoeff_congr`, sign cancellation via right
multiplication by `swap (n-2) (n-1)`, and the two absolute-value bounds.

Strategy: every `tailCoeff` sum is rewritten, via the averaging lemma applied
to the union of `idx`'s image with the last-four positions, as
`(n! / r!) * (sum over S_r)`, divided by `n!`. The remaining `S_r` sums are
handled by reindexing with `viaEmbedding` extensions (sign flip) or by
`decide`-free counting (the full case: `F` is constant on `S_r`).
-/

namespace LehmerHomomesy

/-! ### Standardization along an embedding -/

/-- The rank function of `σ ∘ ι`: `rank ι σ i` is the number of `j` with
`σ (ι j) < σ (ι i)`. -/
def rankOf {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun j => σ (ι j) < σ (ι i))).card

theorem rankOf_lt_iff {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n)) (a b : Fin r) :
    rankOf ι σ a < rankOf ι σ b ↔ σ (ι a) < σ (ι b) := by
  classical
  unfold rankOf
  constructor
  · intro hlt
    by_contra hcon
    push_neg at hcon
    rcases hcon.lt_or_eq with hgt | heq
    · -- filter for a is a strict subset of filter for b
      have hsub : Finset.univ.filter (fun j => σ (ι j) < σ (ι b)) ⊆
          Finset.univ.filter (fun j => σ (ι j) < σ (ι a)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_trans hj hgt
      have hmem : b ∈ Finset.univ.filter (fun j => σ (ι j) < σ (ι a)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt
      have hnot : b ∉ Finset.univ.filter (fun j => σ (ι j) < σ (ι b)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_irrefl _
      have hss : Finset.univ.filter (fun j => σ (ι j) < σ (ι b)) ⊂
          Finset.univ.filter (fun j => σ (ι j) < σ (ι a)) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
          rw [← he] at hmem; exact hnot hmem⟩
      have := Finset.card_lt_card hss
      omega
    · -- σ (ι a) = σ (ι b) gives a = b, so ranks equal
      have hab : a = b := ι.injective (σ.injective heq.symm)
      subst hab
      simp at hlt
  · intro hlt
    have hsub : Finset.univ.filter (fun j => σ (ι j) < σ (ι a)) ⊆
        Finset.univ.filter (fun j => σ (ι j) < σ (ι b)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_trans hj hlt
    have hmem : a ∈ Finset.univ.filter (fun j => σ (ι j) < σ (ι b)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    have hnot : a ∉ Finset.univ.filter (fun j => σ (ι j) < σ (ι a)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_irrefl _
    have hss : Finset.univ.filter (fun j => σ (ι j) < σ (ι a)) ⊂
        Finset.univ.filter (fun j => σ (ι j) < σ (ι b)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
        rw [← he] at hmem; exact hnot hmem⟩
    exact Finset.card_lt_card hss

theorem rankOf_lt_r {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin r) :
    rankOf ι σ i < r := by
  unfold rankOf
  have hnot : i ∉ Finset.univ.filter (fun j => σ (ι j) < σ (ι i)) := by
    simp
  have hlt : (Finset.univ.filter (fun j => σ (ι j) < σ (ι i))) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => hnot (by rw [he]; exact Finset.mem_univ i)⟩
  have hcard := Finset.card_lt_card hlt
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Standardization: the relative order of `σ` along `ι`, as a permutation
of `Fin r`. -/
noncomputable def stdPerm {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective (fun i => ⟨rankOf ι σ i, rankOf_lt_r ι σ i⟩) (by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    simp only at hab
    have hval : rankOf ι σ a = rankOf ι σ b := congrArg Fin.val hab
    rcases lt_trichotomy (σ (ι a)) (σ (ι b)) with h | h | h
    · have := (rankOf_lt_iff ι σ a b).mpr h
      omega
    · exact ι.injective (σ.injective h)
    · have := (rankOf_lt_iff ι σ b a).mpr h
      omega)

theorem stdPerm_apply {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin r) :
    (stdPerm ι σ i).val = rankOf ι σ i := rfl

theorem stdPerm_lt_iff {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n)) (a b : Fin r) :
    stdPerm ι σ a < stdPerm ι σ b ↔ σ (ι a) < σ (ι b) := by
  rw [Fin.lt_def, stdPerm_apply, stdPerm_apply]
  exact rankOf_lt_iff ι σ a b

/-- Equivariance of standardization under `viaEmbedding` extension:
`stdPerm ι (σ * π̃) = stdPerm ι σ * π`. -/
theorem stdPerm_mul_viaEmbedding {n r : ℕ} (ι : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin r)) :
    stdPerm ι (σ * π.viaEmbedding ι) = stdPerm ι σ * π := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  rw [stdPerm_apply, Equiv.Perm.mul_apply, stdPerm_apply]
  unfold rankOf
  have hval : ∀ j : Fin r,
      (σ * π.viaEmbedding ι) (ι j) = σ (ι (π j)) := by
    intro j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply]
  simp only [hval]
  -- Reindex the filter along π (the source filter is over `π j`).
  show (Finset.univ.filter (fun j => σ (ι (π j)) < σ (ι (π i)))).card =
    (Finset.univ.filter (fun j => σ (ι j) < σ (ι (π i)))).card
  exact Finset.card_bij (fun j _ => π j)
    (by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj)
    (by intro j₁ _ j₂ _ h; exact π.injective h)
    (by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨π.symm j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [Equiv.apply_symm_apply]
      · exact Equiv.apply_symm_apply π j)

/-- General averaging lemma: for any `G : Perm (Fin r) → ℚ`,
`∑ σ, G (stdPerm ι σ) = (n! / r!) * ∑ ρ, G ρ`. -/
theorem sum_perm_eq_mul_sum_perm {n r : ℕ} (ι : Fin r ↪ Fin n) (G : Equiv.Perm (Fin r) → ℚ) :
    (∑ σ : Equiv.Perm (Fin n), G (stdPerm ι σ)) =
      ((n.factorial : ℚ) / (r.factorial : ℚ)) * ∑ ρ : Equiv.Perm (Fin r), G ρ := by
  classical
  have hfactr : (r.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < r.factorial := Nat.factorial_pos r
    exact_mod_cast hpos.ne'
  -- Step 1: for each π, ∑ σ, G (stdPerm ι (σ * π̃)) = ∑ σ, G (stdPerm ι σ).
  have hstep1 : ∀ π : Equiv.Perm (Fin r),
      (∑ σ : Equiv.Perm (Fin n), G (stdPerm ι (σ * π.viaEmbedding ι))) =
        ∑ σ : Equiv.Perm (Fin n), G (stdPerm ι σ) := by
    intro π
    have h := Equiv.sum_comp (Equiv.mulRight (π.viaEmbedding ι)) (fun σ => G (stdPerm ι σ))
    exact h
  -- Step 2: for each σ, ∑ π, G (stdPerm ι σ * π) = ∑ ρ, G ρ.
  have hstep2 : ∀ σ : Equiv.Perm (Fin n),
      (∑ π : Equiv.Perm (Fin r), G (stdPerm ι σ * π)) = ∑ ρ : Equiv.Perm (Fin r), G ρ := by
    intro σ
    have h := Equiv.sum_comp (Equiv.mulLeft (stdPerm ι σ)) G
    exact h
  -- Combine: r! * LHS = n! * RHS.
  have hcomb : (r.factorial : ℚ) * (∑ σ : Equiv.Perm (Fin n), G (stdPerm ι σ)) =
      (n.factorial : ℚ) * ∑ ρ : Equiv.Perm (Fin r), G ρ := by
    calc (r.factorial : ℚ) * (∑ σ : Equiv.Perm (Fin n), G (stdPerm ι σ))
        = ∑ _π : Equiv.Perm (Fin r), ∑ σ : Equiv.Perm (Fin n), G (stdPerm ι σ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
      _ = ∑ π : Equiv.Perm (Fin r), ∑ σ : Equiv.Perm (Fin n),
            G (stdPerm ι (σ * π.viaEmbedding ι)) := by
            apply Finset.sum_congr rfl
            intro π _
            exact (hstep1 π).symm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ π : Equiv.Perm (Fin r),
            G (stdPerm ι (σ * π.viaEmbedding ι)) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ π : Equiv.Perm (Fin r),
            G (stdPerm ι σ * π) := by
            apply Finset.sum_congr rfl
            intro σ _
            apply Finset.sum_congr rfl
            intro π _
            rw [stdPerm_mul_viaEmbedding]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin r), G ρ := by
            apply Finset.sum_congr rfl
            intro σ _
            exact hstep2 σ
      _ = (n.factorial : ℚ) * ∑ ρ : Equiv.Perm (Fin r), G ρ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
  have hdiv : (∑ σ : Equiv.Perm (Fin n), G (stdPerm ι σ)) =
      ((n.factorial : ℚ) / (r.factorial : ℚ)) * ∑ ρ : Equiv.Perm (Fin r), G ρ := by
    rw [div_mul_eq_mul_div, eq_div_iff hfactr]
    rw [mul_comm]
    exact hcomb
  exact hdiv

/-! ### Tail finset, positions, and the `S_r` reduction -/

/-- The four tail positions `n-4, n-3, n-2, n-1` as a finset of `Fin n`. -/
def tail4 {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n) :=
  {⟨n - 4, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}

/-- `R = image idx ∪ tail`: the positions `idx` uses together with the last four. -/
def tailFinset {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.image idx ∪ tail4 hn

/-- `r = |R|`. -/
def tailCard {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) : ℕ :=
  (tailFinset hn idx).card

theorem tailCard_eq {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) :
    tailCard hn idx = (tailFinset hn idx).card := rfl

/-- The increasing enumeration of `R` as an order embedding. -/
noncomputable def tailEmb {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) :
    Fin (tailCard hn idx) ↪o Fin n :=
  (tailFinset hn idx).orderEmbOfFin (tailCard_eq hn idx).symm

/-- The position of `idx a` inside `R` (its rank). -/
noncomputable def posOfIdx {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (a : Fin k) :
    Fin (tailCard hn idx) :=
  ((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm).symm
    ⟨idx a, by
      show idx a ∈ tailFinset hn idx
      unfold tailFinset
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩

/-- The position of the `t`-th tail element (`t < 4`) inside `R`. -/
noncomputable def posTail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < 4) :
    Fin (tailCard hn idx) :=
  ((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm).symm
    ⟨⟨n - 4 + t, by omega⟩, by
      show (⟨n - 4 + t, by omega⟩ : Fin n) ∈ tailFinset hn idx
      unfold tailFinset
      apply Finset.mem_union_right
      simp only [tail4, Finset.mem_insert, Finset.mem_singleton]
      match t, ht with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl (Fin.ext (by simp only; have h4 : 4 ≤ n := hn; omega)))
      | 2, _ => exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp only; have h4 : 4 ≤ n := hn; omega))))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp only; have h4 : 4 ≤ n := hn; omega))))
      | _ + 4, h => omega⟩

theorem tailEmb_apply_posOfIdx {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (a : Fin k) :
    tailEmb hn idx (posOfIdx hn idx a) = idx a := by
  have hcoe : ∀ i : Fin (tailCard hn idx),
      tailEmb hn idx i =
        (((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm i) : Fin n) := by
    intro i
    exact (Finset.coe_orderIsoOfFin_apply (tailFinset hn idx) (tailCard_eq hn idx).symm i).symm
  rw [hcoe]
  show ((((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm)
      (((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm).symm ⟨idx a, _⟩)) : Fin n) = idx a
  simp

theorem tailEmb_apply_posTail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < 4) :
    tailEmb hn idx (posTail hn idx t ht) = ⟨n - 4 + t, by omega⟩ := by
  have hcoe : ∀ i : Fin (tailCard hn idx),
      tailEmb hn idx i =
        (((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm i) : Fin n) := by
    intro i
    exact (Finset.coe_orderIsoOfFin_apply (tailFinset hn idx) (tailCard_eq hn idx).symm i).symm
  rw [hcoe]
  show ((((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm)
      (((tailFinset hn idx).orderIsoOfFin (tailCard_eq hn idx).symm).symm ⟨⟨n - 4 + t, by omega⟩, _⟩)) : Fin n) =
    ⟨n - 4 + t, by omega⟩
  simp

theorem tailEmb_strictMono {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) :
    StrictMono (tailEmb hn idx) :=
  (tailEmb hn idx).strictMono

/-- The value formula for `tailEmb` in terms of `orderEmbOfFin`. -/
theorem tailEmb_eq {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n)
    (i : Fin (tailCard hn idx)) :
    tailEmb hn idx i =
      (tailFinset hn idx).orderEmbOfFin rfl (Fin.cast (tailCard_eq hn idx) i) := rfl

/-- Rank formula: the value of the position of `y ∈ R` is the number of
elements of `R` below `y`. -/
theorem orderEmbOfFin_rank {α : Type*} [LinearOrder α] (s : Finset α) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i.val := by
  classical
  have himg : Finset.univ.image (s.orderEmbOfFin rfl) = s :=
    Finset.image_orderEmbOfFin_univ s rfl
  have h1 : s.filter (· < s.orderEmbOfFin rfl i) =
      (Finset.univ.filter (· < i)).image (s.orderEmbOfFin rfl) := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hys, hylt⟩ := hy
      have hyimg : y ∈ Finset.univ.image (s.orderEmbOfFin rfl) := by rw [himg]; exact hys
      rw [Finset.mem_image] at hyimg
      obtain ⟨j, -, hjy⟩ := hyimg
      rw [Finset.mem_image]
      refine ⟨j, ?_, hjy⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      rw [← hjy] at hylt
      exact (s.orderEmbOfFin rfl).lt_iff_lt.mp hylt
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨j, hj, hjy⟩ := hy
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [← himg, ← hjy]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      · rw [← hjy]
        exact (s.orderEmbOfFin rfl).strictMono hj.2
  rw [h1, Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective]
  have hIio : Finset.univ.filter (· < i) = Finset.Iio i := by
    ext j
    simp [Finset.mem_Iio]
  rw [hIio, Fin.card_Iio]

theorem posOfIdx_val {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (a : Fin k) :
    (posOfIdx hn idx a).val =
      (Finset.filter (· < idx a) (tailFinset hn idx)).card := by
  have h := orderEmbOfFin_rank (tailFinset hn idx) (Fin.cast (tailCard_eq hn idx) (posOfIdx hn idx a))
  rw [← tailEmb_eq hn idx (posOfIdx hn idx a), tailEmb_apply_posOfIdx hn idx a] at h
  have hval : (Fin.cast (tailCard_eq hn idx) (posOfIdx hn idx a)).val = (posOfIdx hn idx a).val := rfl
  rw [hval] at h
  exact h.symm

theorem posTail_val {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < 4) :
    (posTail hn idx t ht).val =
      (Finset.filter (· < (⟨n - 4 + t, by omega⟩ : Fin n)) (tailFinset hn idx)).card := by
  have h := orderEmbOfFin_rank (tailFinset hn idx) (Fin.cast (tailCard_eq hn idx) (posTail hn idx t ht))
  rw [← tailEmb_eq hn idx (posTail hn idx t ht), tailEmb_apply_posTail hn idx t ht] at h
  have hval : (Fin.cast (tailCard_eq hn idx) (posTail hn idx t ht)).val = (posTail hn idx t ht).val := rfl
  rw [hval] at h
  exact h.symm

/-! ### The `S_r` summand and the reduction -/

/-- Relative-order matching inside `S_r`. -/
def MatchesR {k r : ℕ} (pat : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin r))
    (g : Fin k → Fin r) : Prop :=
  ∀ a b : Fin k, ρ (g a) < ρ (g b) ↔ pat a < pat b

/-- The `S_r` analogue of `chi`, from the four tail positions. -/
def chiR {r : ℕ} (p0 p1 p2 p3 : Fin r) (ρ : Equiv.Perm (Fin r)) : ℚ :=
  (-1 : ℚ) ^ ((if ρ p3 < ρ p2 then 1 else 0) +
    ((if ρ p1 < ρ p0 then 1 else 0) + (if ρ p2 < ρ p0 then 1 else 0) +
      (if ρ p3 < ρ p0 then 1 else 0)))

theorem chiR_eq_one_or_neg_one {r : ℕ} (p0 p1 p2 p3 : Fin r) (ρ : Equiv.Perm (Fin r)) :
    chiR p0 p1 p2 p3 ρ = 1 ∨ chiR p0 p1 p2 p3 ρ = -1 := by
  unfold chiR
  rcases Nat.even_or_odd ((if ρ p3 < ρ p2 then 1 else 0) +
      ((if ρ p1 < ρ p0 then 1 else 0) + (if ρ p2 < ρ p0 then 1 else 0) +
        (if ρ p3 < ρ p0 then 1 else 0))) with h | h
  · left
    obtain ⟨t, ht⟩ := h
    have h2 : ((if ρ p3 < ρ p2 then 1 else 0) +
        ((if ρ p1 < ρ p0 then 1 else 0) + (if ρ p2 < ρ p0 then 1 else 0) +
          (if ρ p3 < ρ p0 then 1 else 0))) = 2 * t := by omega
    rw [h2, pow_mul]
    simp
  · right
    obtain ⟨t, ht⟩ := h
    have h2 : ((if ρ p3 < ρ p2 then 1 else 0) +
        ((if ρ p1 < ρ p0 then 1 else 0) + (if ρ p2 < ρ p0 then 1 else 0) +
          (if ρ p3 < ρ p0 then 1 else 0))) = 2 * t + 1 := by omega
    rw [h2, pow_add, pow_mul]
    simp

/-- Flip under swapping the last two tail positions (four positions distinct). -/
theorem chiR_swap23 {r : ℕ} {p0 p1 p2 p3 : Fin r}
    (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (ρ : Equiv.Perm (Fin r)) :
    chiR p0 p1 p2 p3 (ρ * Equiv.swap p2 p3) = -chiR p0 p1 p2 p3 ρ := by
  classical
  set π := Equiv.swap p2 p3 with hπ
  have hρ : ∀ x : Fin r, x ≠ p2 → x ≠ p3 → (ρ * π) x = ρ x := by
    intro x hx2 hx3
    simp only [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx2 hx3]
  have hp2 : (ρ * π) p2 = ρ p3 := by
    simp only [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hp3 : (ρ * π) p3 = ρ p2 := by
    simp only [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hp0 : (ρ * π) p0 = ρ p0 := hρ p0 h02 h03
  have hp1 : (ρ * π) p1 = ρ p1 := hρ p1 h12 h13
  have hne : ρ p2 ≠ ρ p3 := ρ.injective.ne h23
  unfold chiR
  rw [hp0, hp1, hp2, hp3]
  -- Abbreviate the four indicators for ρ.
  set I1 : ℕ := if ρ p3 < ρ p2 then 1 else 0 with hI1
  set I2 : ℕ := if ρ p1 < ρ p0 then 1 else 0 with hI2
  set I3 : ℕ := if ρ p2 < ρ p0 then 1 else 0 with hI3
  set I4 : ℕ := if ρ p3 < ρ p0 then 1 else 0 with hI4
  have hpair : (if ρ p2 < ρ p3 then 1 else 0) + I1 = 1 := by
    by_cases h1 : ρ p3 < ρ p2
    · have h2 : ¬ ρ p2 < ρ p3 := fun h => absurd (lt_trans h h1) (lt_irrefl _)
      simp [hI1, h1, h2]
    · have h2 : ρ p2 < ρ p3 := by
        rcases lt_trichotomy (ρ p2) (ρ p3) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hne
        · exact absurd hgt h1
      simp [hI1, h1, h2]
  by_cases h1 : ρ p3 < ρ p2
  · have h2 : ¬ ρ p2 < ρ p3 := fun h => absurd (lt_trans h h1) (lt_irrefl _)
    have hI1v : I1 = 1 := by rw [hI1, if_pos h1]
    have hifv : (if ρ p2 < ρ p3 then (1 : ℕ) else 0) = 0 := if_neg h2
    rw [hifv, hI1v]
    have eL : (0 : ℕ) + ((I2 + I4) + I3) = I2 + I3 + I4 := by omega
    have eR : (1 : ℕ) + ((I2 + I3) + I4) = 1 + (I2 + I3 + I4) := by omega
    rw [eL, eR, pow_add, pow_add, pow_add, pow_one]
    rw [← pow_add, ← pow_add]
    simp [mul_assoc, add_comm, add_left_comm]
  · have h2 : ρ p2 < ρ p3 := by
      rcases lt_trichotomy (ρ p2) (ρ p3) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hne
      · exact absurd hgt h1
    have hI1v : I1 = 0 := by rw [hI1, if_neg h1]
    have hifv : (if ρ p2 < ρ p3 then (1 : ℕ) else 0) = 1 := if_pos h2
    rw [hifv, hI1v]
    have eL : (1 : ℕ) + ((I2 + I4) + I3) = 1 + (I2 + I3 + I4) := by omega
    have eR : (0 : ℕ) + ((I2 + I3) + I4) = I2 + I3 + I4 := by omega
    rw [eL, eR, pow_add]
    simp

open Classical in
/-- The `S_r` summand corresponding to `idx`. -/
noncomputable def summandR {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n) (ρ : Equiv.Perm (Fin (tailCard hn idx))) : ℚ :=
  if MatchesR pat ρ (posOfIdx hn idx) then
    chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
      (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ
  else 0

theorem posTail_ne {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t s : ℕ) (ht : t < 4)
    (hs : s < 4) (h : t ≠ s) : posTail hn idx t ht ≠ posTail hn idx s hs := by
  intro heq
  have h1 : tailEmb hn idx (posTail hn idx t ht) = tailEmb hn idx (posTail hn idx s hs) := by
    rw [heq]
  rw [tailEmb_apply_posTail, tailEmb_apply_posTail] at h1
  have hv := congrArg Fin.val h1
  simp only at hv
  omega

theorem posOfIdx_ne_posTail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < 4)
    (hnot : ¬ UsesTail idx t) (a : Fin k) : posOfIdx hn idx a ≠ posTail hn idx t ht := by
  intro heq
  apply hnot
  refine ⟨a, ?_⟩
  have h1 : tailEmb hn idx (posOfIdx hn idx a) = tailEmb hn idx (posTail hn idx t ht) := by
    rw [heq]
  rw [tailEmb_apply_posOfIdx, tailEmb_apply_posTail] at h1
  have hv := congrArg Fin.val h1
  simp only at hv
  omega

theorem exists_posOfIdx_eq_posTail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (t : ℕ)
    (ht : t < 4) (huse : UsesTail idx t) : ∃ a : Fin k, posOfIdx hn idx a = posTail hn idx t ht := by
  obtain ⟨a, ha⟩ := huse
  refine ⟨a, ?_⟩
  apply (tailEmb_strictMono hn idx).injective
  rw [tailEmb_apply_posOfIdx, tailEmb_apply_posTail]
  apply Fin.ext
  simp only
  omega

/-- Unfolded `Matches` through standardization. -/
theorem matches_stdPerm_iff {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    Matches pat σ idx ↔
      MatchesR pat (stdPerm (tailEmb hn idx).toEmbedding σ) (posOfIdx hn idx) := by
  unfold Matches MatchesR
  have hι : ∀ a : Fin k, (tailEmb hn idx).toEmbedding (posOfIdx hn idx a) = idx a := by
    intro a
    exact tailEmb_apply_posOfIdx hn idx a
  constructor
  · intro h a b
    rw [stdPerm_lt_iff, hι, hι]
    exact h a b
  · intro h a b
    have h2 := h a b
    rw [stdPerm_lt_iff, hι, hι] at h2
    exact h2

/-- `chiR` of the standardization is `chi`. -/
theorem chiR_stdPerm {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (σ : Equiv.Perm (Fin n)) :
    chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
        (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega))
        (stdPerm (tailEmb hn idx).toEmbedding σ) =
      (chi hn σ : ℚ) := by
  classical
  have htail : ∀ t : ℕ, ∀ ht : t < 4,
      (tailEmb hn idx).toEmbedding (posTail hn idx t ht) = ⟨n - 4 + t, by omega⟩ := by
    intro t ht
    exact tailEmb_apply_posTail hn idx t ht
  have hcmp : ∀ t s : ℕ, ∀ ht : t < 4, ∀ hs : s < 4,
      (stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx t ht) <
        stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx s hs)) ↔
        (σ (⟨n - 4 + t, by omega⟩ : Fin n) < σ ⟨n - 4 + s, by omega⟩) := by
    intro t s ht hs
    rw [stdPerm_lt_iff, htail, htail]
  have e3 : (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 4 + 3, by omega⟩ : Fin n) := by
    apply Fin.ext
    simp only
    omega
  have e2 : (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 4 + 2, by omega⟩ : Fin n) := by
    apply Fin.ext
    simp only
    omega
  have e1 : (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 4 + 1, by omega⟩ : Fin n) := by
    apply Fin.ext
    simp only
    omega
  have e0 : (⟨n - 4, by omega⟩ : Fin n) = (⟨n - 4 + 0, by omega⟩ : Fin n) := by
    apply Fin.ext
    simp only
    omega
  unfold chiR
  rw [chi_eq_lastFour hn σ]
  push_cast
  rw [e3, e2, e1, e0]
  have c32 : (if σ (⟨n - 4 + 3, by omega⟩ : Fin n) < σ ⟨n - 4 + 2, by omega⟩ then 1 else 0) =
      (if stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 3 (by omega)) <
        stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 2 (by omega)) then 1 else 0) := by
    rw [if_congr (hcmp 3 2 _ _).symm rfl rfl]
  have c10 : (if σ (⟨n - 4 + 1, by omega⟩ : Fin n) < σ ⟨n - 4 + 0, by omega⟩ then 1 else 0) =
      (if stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 1 (by omega)) <
        stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 0 (by omega)) then 1 else 0) := by
    rw [if_congr (hcmp 1 0 _ _).symm rfl rfl]
  have c20 : (if σ (⟨n - 4 + 2, by omega⟩ : Fin n) < σ ⟨n - 4 + 0, by omega⟩ then 1 else 0) =
      (if stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 2 (by omega)) <
        stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 0 (by omega)) then 1 else 0) := by
    rw [if_congr (hcmp 2 0 _ _).symm rfl rfl]
  have c30 : (if σ (⟨n - 4 + 3, by omega⟩ : Fin n) < σ ⟨n - 4 + 0, by omega⟩ then 1 else 0) =
      (if stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 3 (by omega)) <
        stdPerm (tailEmb hn idx).toEmbedding σ (posTail hn idx 0 (by omega)) then 1 else 0) := by
    rw [if_congr (hcmp 3 0 _ _).symm rfl rfl]
  rw [c32, c10, c20, c30]

/-- The reduction: `tailCoeff` equals the `S_r` average. -/
theorem tailCoeff_eq_div_sum {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n) :
    tailCoeff hn pat idx =
      (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) /
        ((tailCard hn idx).factorial : ℚ) := by
  classical
  have hn0 : (n.factorial : ℚ) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  have hr0 : ((tailCard hn idx).factorial : ℚ) ≠ 0 := by
    have hpos : 0 < (tailCard hn idx).factorial := Nat.factorial_pos _
    exact_mod_cast hpos.ne'
  unfold tailCoeff
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (if Matches pat σ idx then (chi hn σ : ℚ) else 0) =
        summandR hn pat idx (stdPerm (tailEmb hn idx).toEmbedding σ) := by
    intro σ
    unfold summandR
    rw [if_congr (matches_stdPerm_iff hn pat idx σ) rfl rfl]
    rw [chiR_stdPerm hn idx σ]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [sum_perm_eq_mul_sum_perm (tailEmb hn idx).toEmbedding (summandR hn pat idx)]
  rw [show ((n.factorial : ℚ) / ((tailCard hn idx).factorial : ℚ) *
        (∑ ρ, summandR hn pat idx ρ)) =
      (n.factorial : ℚ) * ((∑ ρ, summandR hn pat idx ρ) / ((tailCard hn idx).factorial : ℚ)) by
      rw [div_mul_eq_mul_div, mul_div_assoc]]
  exact mul_div_cancel_left₀ _ hn0

/-! ### `tailCoeff_eq_zero` via the `S_r` swap -/

/-- The four tail positions are pairwise distinct in `S_r`. -/
theorem posTail_pairwise_ne {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) :
    posTail hn idx 0 (by omega) ≠ posTail hn idx 1 (by omega) ∧
    posTail hn idx 0 (by omega) ≠ posTail hn idx 2 (by omega) ∧
    posTail hn idx 0 (by omega) ≠ posTail hn idx 3 (by omega) ∧
    posTail hn idx 1 (by omega) ≠ posTail hn idx 2 (by omega) ∧
    posTail hn idx 1 (by omega) ≠ posTail hn idx 3 (by omega) ∧
    posTail hn idx 2 (by omega) ≠ posTail hn idx 3 (by omega) := by
  refine ⟨posTail_ne hn idx 0 1 _ _ (by omega), posTail_ne hn idx 0 2 _ _ (by omega),
    posTail_ne hn idx 0 3 _ _ (by omega), posTail_ne hn idx 1 2 _ _ (by omega),
    posTail_ne hn idx 1 3 _ _ (by omega), posTail_ne hn idx 2 3 _ _ (by omega)⟩

/-- `summandR` is unchanged in its `MatchesR` part under `swap23` when
`posOfIdx` avoids positions 2 and 3, and its `chiR` part flips. -/
theorem summandR_swap23 {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (h2 : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx 2 (by omega))
    (h3 : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx 3 (by omega))
    (ρ : Equiv.Perm (Fin (tailCard hn idx))) :
    summandR hn pat idx (ρ * Equiv.swap (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega))) =
      -summandR hn pat idx ρ := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := posTail_pairwise_ne hn idx
  set p2 := posTail hn idx 2 (by omega) with hp2
  set p3 := posTail hn idx 3 (by omega) with hp3
  have hmatch : MatchesR pat (ρ * Equiv.swap p2 p3) (posOfIdx hn idx) ↔
      MatchesR pat ρ (posOfIdx hn idx) := by
    unfold MatchesR
    constructor
    · intro h a b
      have ha : (ρ * Equiv.swap p2 p3) (posOfIdx hn idx a) = ρ (posOfIdx hn idx a) := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h2 a) (h3 a)]
      have hb : (ρ * Equiv.swap p2 p3) (posOfIdx hn idx b) = ρ (posOfIdx hn idx b) := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h2 b) (h3 b)]
      have hab := h a b
      rw [ha, hb] at hab
      exact hab
    · intro h a b
      have ha : (ρ * Equiv.swap p2 p3) (posOfIdx hn idx a) = ρ (posOfIdx hn idx a) := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h2 a) (h3 a)]
      have hb : (ρ * Equiv.swap p2 p3) (posOfIdx hn idx b) = ρ (posOfIdx hn idx b) := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h2 b) (h3 b)]
      rw [ha, hb]
      exact h a b
  unfold summandR
  rw [if_congr hmatch rfl rfl]
  by_cases hm : MatchesR pat ρ (posOfIdx hn idx)
  · rw [if_pos hm, if_pos hm]
    have hflip := chiR_swap23 (p0 := posTail hn idx 0 (by omega))
      (p1 := posTail hn idx 1 (by omega)) (p2 := p2) (p3 := p3) h02 h03 h12 h13 h23 ρ
    exact hflip
  · rw [if_neg hm, if_neg hm]
    simp

theorem sum_summandR_eq_zero_of_not_use23 {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n)
    (h2 : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx 2 (by omega))
    (h3 : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx 3 (by omega)) :
    (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) = 0 := by
  classical
  set p2 := posTail hn idx 2 (by omega) with hp2
  set p3 := posTail hn idx 3 (by omega) with hp3
  have hcomp : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)),
        summandR hn pat idx (ρ * Equiv.swap p2 p3)) =
      ∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ := by
    have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap p2 p3))
      (fun ρ => summandR hn pat idx ρ)
    exact h
  have hneg : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) =
      ∑ ρ : Equiv.Perm (Fin (tailCard hn idx)),
        summandR hn pat idx (ρ * Equiv.swap p2 p3) := by
    rw [hcomp]
  rw [Finset.sum_congr rfl (fun ρ _ => summandR_swap23 hn pat idx h2 h3 ρ)] at hneg
  have hneg2 : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) =
      -(∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) := by
    conv_lhs => rw [hneg]
    exact Finset.sum_neg_distrib _
  have h2' : (2 : ℚ) * (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) = 0 := by
    linarith [hneg2]
  have : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) = 0 := by linarith
  exact this

/-- `tailCoeff_eq_zero`. -/
theorem tailCoeff_eq_zero {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (h : StrictMono idx) (h2 : ¬ UsesTail idx 2) (h3 : ¬ UsesTail idx 3) :
    tailCoeff hn pat idx = 0 := by
  rw [tailCoeff_eq_div_sum hn pat idx]
  have hh2 : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx 2 (by omega) := by
    intro a
    exact posOfIdx_ne_posTail hn idx 2 (by omega) h2 a
  have hh3 : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx 3 (by omega) := by
    intro a
    exact posOfIdx_ne_posTail hn idx 3 (by omega) h3 a
  rw [sum_summandR_eq_zero_of_not_use23 hn pat idx hh2 hh3]
  simp

/-! ### Position value formulas -/

/-- The used tail set `T = {t < 4 | UsesTail idx t}` as a finset of `ℕ`. -/
def usedTail {n k : ℕ} (idx : Fin k → Fin n) : Finset ℕ :=
  Finset.filter (fun t => ∃ a : Fin k, (idx a).1 + 4 = n + t) (Finset.range 4)

/-- `t ∈ usedTail idx ↔ UsesTail idx t` for `t < 4`. -/
theorem mem_usedTail {n k : ℕ} (idx : Fin k → Fin n) (t : ℕ) (ht : t < 4) :
    t ∈ usedTail idx ↔ UsesTail idx t := by
  unfold usedTail UsesTail
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨ht, h⟩

theorem lt_four_of_mem_usedTail {n k : ℕ} (idx : Fin k → Fin n) (t : ℕ)
    (ht : t ∈ usedTail idx) : t < 4 := by
  unfold usedTail at ht
  rw [Finset.mem_filter] at ht
  exact Finset.mem_range.mp ht.1

/-- The non-tail count `u = #{a | (idx a).1 < n - 4}`. -/
def nonTailCount {n k : ℕ} (idx : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter (fun a => (idx a).1 < n - 4)).card

theorem nonTailCount_add_card_usedTail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) : nonTailCount idx + (usedTail idx).card = k := by
  classical
  have hcard : (Finset.univ.filter (fun a => (idx a).1 < n - 4)).card +
      (Finset.univ.filter (fun a => ¬ (idx a).1 < n - 4)).card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hinj : Function.Injective idx := h.injective
  have hbij : (Finset.univ.filter (fun a => ¬ (idx a).1 < n - 4)).card =
      (usedTail idx).card := by
    apply Finset.card_bij (fun a ha => (idx a).1 + 4 - n)
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨_, hge⟩ := ha
      rw [mem_usedTail]
      · refine ⟨a, ?_⟩
        have h1 : (idx a).1 ≥ n - 4 := by omega
        have h2 : (idx a).1 < n := (idx a).2
        omega
      · have h2 : (idx a).1 < n := (idx a).2
        omega
    · intro a₁ ha₁ a₂ ha₂ heq
      apply hinj
      apply Fin.ext
      rw [Finset.mem_filter] at ha₁ ha₂
      have h1 : n - 4 ≤ (idx a₁).1 := by omega
      have h2 : n - 4 ≤ (idx a₂).1 := by omega
      show (idx a₁).1 = (idx a₂).1
      omega
    · intro t ht
      have ht4 : t < 4 := lt_four_of_mem_usedTail idx t ht
      rw [mem_usedTail idx t ht4] at ht
      obtain ⟨a, ha⟩ := ht
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ a, ?_⟩
        have h2 : (idx a).1 < n := (idx a).2
        have h3 : (idx a).1 + 4 = n + t := ha
        omega
      · have h2 : (idx a).1 < n := (idx a).2
        omega
  unfold nonTailCount
  omega

/-- Cardinality of `R`: `|R| = k + 4 - |T|`. -/
theorem tailCard_eq_add {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx) :
    tailCard hn idx = k + 4 - (usedTail idx).card := by
  classical
  unfold tailCard tailFinset
  have himg : (Finset.univ.image idx).card = k := by
    rw [Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]
  have htail : (tail4 hn).card = 4 := by
    unfold tail4
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_singleton]
  have hinter : ((Finset.univ.image idx) ∩ tail4 hn).card = (usedTail idx).card := by
    have hsub : (Finset.univ.image idx) ∩ tail4 hn ⊆ tail4 hn :=
      Finset.inter_subset_right
    have hcard4 := htail
    -- Bijection t ↦ ⟨n-4+t,_⟩ between usedTail and the intersection.
    have hbij : ((Finset.univ.image idx) ∩ tail4 hn).card = (usedTail idx).card := by
      apply Finset.card_bij (fun y hy => y.1 + 4 - n)
      · intro y hy
        rw [Finset.mem_inter] at hy
        obtain ⟨hyimg, hytail⟩ := hy
        rw [Finset.mem_image] at hyimg
        obtain ⟨a, _, hay⟩ := hyimg
        have hyt4 : y.1 + 4 - n < 4 := by
          have hyt : y ∈ tail4 hn := hytail
          unfold tail4 at hyt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
          have hy2 : y.1 < n := y.2
          rcases hyt with h | h | h | h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_mk] at hv <;> omega
        rw [mem_usedTail idx (y.1 + 4 - n) hyt4]
        refine ⟨a, ?_⟩
        have hv : (idx a).1 = y.1 := congrArg Fin.val hay
        have hyge : n - 4 ≤ y.1 := by
          have hyt : y ∈ tail4 hn := hytail
          unfold tail4 at hyt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
          have hy2 : y.1 < n := y.2
          rcases hyt with h | h | h | h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_mk] at hv <;> omega
        omega
      · intro y₁ hy₁ y₂ hy₂ heq
        apply Fin.ext
        show y₁.1 = y₂.1
        have h1 : y₁.1 + 4 ≥ n := by
          rw [Finset.mem_inter] at hy₁
          have hyt : y₁ ∈ tail4 hn := hy₁.2
          unfold tail4 at hyt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
          rcases hyt with h | h | h | h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_mk] at hv <;> omega
        have h2 : y₂.1 + 4 ≥ n := by
          rw [Finset.mem_inter] at hy₂
          have hyt : y₂ ∈ tail4 hn := hy₂.2
          unfold tail4 at hyt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
          rcases hyt with h | h | h | h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_mk] at hv <;> omega
        omega
      · intro t ht
        have ht4 : t < 4 := lt_four_of_mem_usedTail idx t ht
        rw [mem_usedTail idx t ht4] at ht
        obtain ⟨a, ha⟩ := ht
        refine ⟨⟨n - 4 + t, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_inter]
          constructor
          · rw [Finset.mem_image]
            refine ⟨a, Finset.mem_univ a, ?_⟩
            apply Fin.ext
            simp only
            omega
          · unfold tail4
            simp only [Finset.mem_insert, Finset.mem_singleton]
            match t, ht4 with
            | 0, _ => exact Or.inl rfl
            | 1, _ => exact Or.inr (Or.inl (Fin.ext (by simp only; omega)))
            | 2, _ => exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp only; omega))))
            | 3, _ => exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp only; omega))))
            | _ + 4, h => omega
        · show (⟨n - 4 + t, by omega⟩ : Fin n).1 + 4 - n = t
          simp only []
          omega
    exact hbij
  have hU := Finset.card_union_add_card_inter (Finset.univ.image idx) (tail4 hn)
  omega

/-- `#{b : Fin k | idx b < y}` in terms of `idx`: for `y = idx a` with
`StrictMono idx` this is `a.val`. -/
theorem card_filter_idx_lt {n k : ℕ} (idx : Fin k → Fin n) (h : StrictMono idx) (a : Fin k) :
    (Finset.univ.filter (fun b => idx b < idx a)).card = a.val := by
  have heq : Finset.univ.filter (fun b => idx b < idx a) = Finset.Iio a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact h.lt_iff_lt
  rw [heq]
  exact Fin.card_Iio a

/-- `#{t ∈ tail4 | t < ⟨n-4+s⟩} = s` for `s < 4`. -/
theorem card_filter_tail4_lt {n : ℕ} (hn : 4 ≤ n) (s : ℕ) (hs : s < 4) :
    ((tail4 hn).filter (· < (⟨n - 4 + s, by omega⟩ : Fin n))).card = s := by
  classical
  have hcard : ((tail4 hn).filter (· < (⟨n - 4 + s, by omega⟩ : Fin n))).card =
      (Finset.range s).card := by
    apply Finset.card_bij (fun y _ => y.1 + 4 - n)
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyt, hylt⟩ := hy
      rw [Finset.mem_range]
      unfold tail4 at hyt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
      have hy2 : y.1 < n := y.2
      have hylt' : y.1 < n - 4 + s := hylt
      rcases hyt with h | h | h | h <;> have hv := congrArg Fin.val h <;>
        simp only [Fin.val_mk] at hv <;> omega
    · intro y₁ hy₁ y₂ hy₂ heq
      apply Fin.ext
      show y₁.1 = y₂.1
      have hge : ∀ y : Fin n, y ∈ tail4 hn → n - 4 ≤ y.1 := by
        intro y hy
        unfold tail4 at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        have hy2 : y.1 < n := y.2
        rcases hy with h | h | h | h <;> have hv := congrArg Fin.val h <;>
          simp only [Fin.val_mk] at hv <;> omega
      have h1 : n - 4 ≤ y₁.1 := hge y₁ (Finset.mem_filter.mp hy₁).1
      have h2 : n - 4 ≤ y₂.1 := hge y₂ (Finset.mem_filter.mp hy₂).1
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      have ht4 : t < 4 := by omega
      refine ⟨⟨n - 4 + t, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · unfold tail4
          simp only [Finset.mem_insert, Finset.mem_singleton]
          match t, ht4 with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr (Or.inl (Fin.ext (by simp only [Fin.val_mk]; omega)))
          | 2, _ => exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [Fin.val_mk]; omega))))
          | 3, _ => exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp only [Fin.val_mk]; omega))))
          | _ + 4, h => omega
        · show (⟨n - 4 + t, by omega⟩ : Fin n) < ⟨n - 4 + s, by omega⟩
          rw [Fin.lt_def]
          simp only [Fin.val_mk]
          omega
      · simp only [Fin.val_mk]
        omega
  rw [hcard, Finset.card_range]

/-- `#{x ∈ image \ tail4 | x < idx a}`: decompose `R = (image \ tail4) ∪ tail4`
and count the filtered pieces. For `y = idx a`:
`(filter (· < y) R).card = (filter (· < y) (image \ tail4)).card + s`
where `s = #{t < 4 | n-4+t < y}`. -/
theorem filter_tailFinset_card {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (y : Fin n) :
    (Finset.filter (· < y) (tailFinset hn idx)).card =
      (Finset.filter (· < y) ((Finset.univ.image idx) \ tail4 hn)).card +
        (Finset.filter (· < y) (tail4 hn)).card := by
  classical
  have hdecomp : tailFinset hn idx = ((Finset.univ.image idx) \ tail4 hn) ∪ tail4 hn := by
    unfold tailFinset
    exact (Finset.sdiff_union_self_eq_union).symm
  rw [hdecomp, Finset.filter_union]
  have hdisj : Disjoint (Finset.filter (· < y) ((Finset.univ.image idx) \ tail4 hn))
      (Finset.filter (· < y) (tail4 hn)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    have hxsdiff : x ∈ (Finset.univ.image idx) \ tail4 hn := hx1.1
    rw [Finset.mem_sdiff] at hxsdiff
    exact hxsdiff.2 hx2.1
  rw [Finset.card_union_of_disjoint hdisj]

/-- `#{x ∈ image \ tail4 | x < idx a}`: for `StrictMono idx`, this equals
`#{b | idx b < idx a ∧ b non-tail}`. -/
theorem card_filter_sdiff_lt_idx {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) (a : Fin k) :
    (Finset.filter (· < idx a) ((Finset.univ.image idx) \ tail4 hn)).card =
      (Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - 4)).card := by
  classical
  -- The two finsets are equal under the injective map `idx`.
  have heq : Finset.filter (· < idx a) ((Finset.univ.image idx) \ tail4 hn) =
      (Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - 4)).image idx := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hximg, hxntail⟩, hxlta⟩
      obtain ⟨b, -, rfl⟩ := hximg
      have hblt : idx b < idx a := hxlta
      refine ⟨b, ⟨by exact hblt, ?_⟩, rfl⟩
      · -- idx b ∉ tail4 → (idx b).1 < n - 4
        by_contra hcon
        push Not at hcon
        apply hxntail
        unfold tail4
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hb2 : (idx b).1 < n := (idx b).2
        have hbge : n - 4 ≤ (idx b).1 := by omega
        have hcases : (idx b).1 = n - 4 ∨ (idx b).1 = n - 3 ∨ (idx b).1 = n - 2 ∨
            (idx b).1 = n - 1 := by omega
        rcases hcases with h1 | h1 | h1 | h1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h1)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h1)))
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨hblt, hbnt⟩ := hb
      refine ⟨⟨?_, ?_⟩, hblt⟩
      · exact ⟨b, rfl⟩
      · unfold tail4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
        · have hv := congrArg Fin.val heq
          simp only [Fin.val_mk] at hv
          omega
        · have hv := congrArg Fin.val heq
          simp only [Fin.val_mk] at hv
          omega
        · have hv := congrArg Fin.val heq
          simp only [Fin.val_mk] at hv
          omega
        · have hv := congrArg Fin.val heq
          simp only [Fin.val_mk] at hv
          omega
  rw [heq, Finset.card_image_of_injective _ h.injective]

/-- `#{x ∈ image \ tail4 | x < idx a}` evaluates: if `idx a` is non-tail,
it is `a.val`; if `idx a` is the tail element `n-4+t`, it is `nonTailCount`. -/
theorem card_filter_sdiff_lt_idx_eval {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) (a : Fin k) :
    (Finset.filter (· < idx a) ((Finset.univ.image idx) \ tail4 hn)).card =
      if (idx a).1 < n - 4 then a.val else nonTailCount idx := by
  classical
  rw [card_filter_sdiff_lt_idx hn idx h a]
  by_cases hnt : (idx a).1 < n - 4
  · rw [if_pos hnt]
    have heq : Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - 4) =
        Finset.Iio a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · intro hb
        exact h.lt_iff_lt.mp hb.1
      · intro hb
        have hba : idx b < idx a := h hb
        refine ⟨hba, ?_⟩
        have hbv : (idx b).1 < (idx a).1 := hba
        omega
    rw [heq]
    exact Fin.card_Iio a
  · rw [if_neg hnt]
    have heq : Finset.univ.filter (fun b => idx b < idx a ∧ (idx b).1 < n - 4) =
        Finset.univ.filter (fun b => (idx b).1 < n - 4) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hb; exact hb.2
      · intro hb
        refine ⟨?_, hb⟩
        have hge : n - 4 ≤ (idx a).1 := by omega
        have hbv : idx b < idx a := by
          rw [Fin.lt_def]
          have h1 : (idx b).1 < n - 4 := hb
          omega
        exact hbv
    rw [heq]
    rfl

/-- Value of `posOfIdx a`: if `idx a` is non-tail, `a.val`; if
`idx a = n-4+t` is a tail element, `nonTailCount + #{s ∈ usedTail | s < t} + t`
minus the used-tail-below correction... concretely stated via the filter
counts in `tailCoeff_congr`. Here we record the two needed evaluations. -/
theorem posOfIdx_val_of_nontail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n)
    (h : StrictMono idx) (a : Fin k) (hnt : (idx a).1 < n - 4) :
    (posOfIdx hn idx a).val = a.val := by
  rw [posOfIdx_val, filter_tailFinset_card hn idx (idx a),
    card_filter_sdiff_lt_idx_eval hn idx h a]
  rw [if_pos hnt]
  have htail0 : (Finset.filter (· < idx a) (tail4 hn)).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxt, hxlt⟩ := hx
    have hge : n - 4 ≤ x.1 := by
      unfold tail4 at hxt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
      have hx2 : x.1 < n := x.2
      rcases hxt with h1 | h1 | h1 | h1 <;> have hv := congrArg Fin.val h1 <;>
        simp only [Fin.val_mk] at hv <;> omega
    have : x.1 < (idx a).1 := hxlt
    omega
  rw [htail0, add_zero]

/-- Value of `posTail t`: `nonTailCount + #{s ∈ usedTail | s < t} + t`. -/
theorem posTail_val_eq {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx)
    (t : ℕ) (ht : t < 4) :
    (posTail hn idx t ht).val = nonTailCount idx + t := by
  classical
  rw [posTail_val, filter_tailFinset_card hn idx ⟨n - 4 + t, by omega⟩,
    card_filter_tail4_lt hn t ht]
  have hsdiff : (Finset.filter (· < (⟨n - 4 + t, by omega⟩ : Fin n))
        ((Finset.univ.image idx) \ tail4 hn)).card = nonTailCount idx := by
    have heq : Finset.filter (· < (⟨n - 4 + t, by omega⟩ : Fin n))
          ((Finset.univ.image idx) \ tail4 hn) =
        (Finset.univ.filter (fun b => (idx b).1 < n - 4)).image idx := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hximg, hxntail⟩, hxlt⟩
        obtain ⟨b, -, rfl⟩ := hximg
        refine ⟨b, ?_, rfl⟩
        by_contra hcon
        push Not at hcon
        apply hxntail
        unfold tail4
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hb2 : (idx b).1 < n := (idx b).2
        have hbge : n - 4 ≤ (idx b).1 := by omega
        have hcases : (idx b).1 = n - 4 ∨ (idx b).1 = n - 3 ∨ (idx b).1 = n - 2 ∨
            (idx b).1 = n - 1 := by omega
        rcases hcases with h1 | h1 | h1 | h1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h1)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h1)))
      · rintro ⟨b, hbnt, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact ⟨b, rfl⟩
        · unfold tail4
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq2
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
        · show idx b < ⟨n - 4 + t, by omega⟩
          rw [Fin.lt_def]
          simp only [Fin.val_mk]
          omega
    rw [heq, Finset.card_image_of_injective _ h.injective]
    rfl
  rw [hsdiff]

/-- If `idx a` is the tail element `n-4+t` (`t < 4`), then
`(posOfIdx a).val = nonTailCount + #{s ∈ usedTail | s < t} + t - #{s ∈ T | s ≤ t}`...
concretely: `(posOfIdx a).val = nonTailCount + t` when `a` is the element using
`t`... The usable form: for tail `a`, `(posOfIdx a).val =
nonTailCount + (usedTail.filter (· < t)).card + t - (usedTail.filter (· ≤ t)).card + 1`?
We record the direct formula used downstream:
`(posOfIdx a).val = nonTailCount + #{s<4 | n-4+s < idx a} - #{s ∈ usedTail | s < t} + #{s ∈ usedTail | s < t}`...
Simplified: if `idx a = ⟨n-4+t⟩` then
`(filter (· < idx a) R).card = nonTailCount + #{s ∈ usedTail | s < t} + t - #{s ∈ usedTail | s ≤ t} + #{s ∈ usedTail | s ≤ t}`...
We prove the clean version: `(posOfIdx a).val = nonTailCount + t` fails in general;
the correct value is `nonTailCount + #{x ∈ tail4 | x < idx a} - #{s ∈ usedTail | n-4+s ∈ image, s < t} + #{s ∈ usedTail | s < t}`...
To avoid confusion we prove: `(posOfIdx a).val = nonTailCount idx + t -
(usedTail.filter (· < t)).card + (usedTail.filter (· < t)).card` is trivial; instead
we prove the two cases needed and the general filter formula. -/
theorem posOfIdx_val_tail {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx)
    (a : Fin k) (t : ℕ) (ht : t < 4) (ha : idx a = ⟨n - 4 + t, by omega⟩) :
    (posOfIdx hn idx a).val = nonTailCount idx + t := by
  have h1 : (posOfIdx hn idx a).val =
      (Finset.filter (· < idx a)
        ((Finset.univ.image idx) \ tail4 hn)).card +
        (Finset.filter (· < idx a) (tail4 hn)).card := by
    rw [posOfIdx_val]
    exact filter_tailFinset_card hn idx (idx a)
  rw [ha] at h1
  rw [card_filter_tail4_lt hn t ht] at h1
  have h2 : (Finset.filter (· < (⟨n - 4 + t, by omega⟩ : Fin n))
        ((Finset.univ.image idx) \ tail4 hn)).card = nonTailCount idx := by
    have heq : Finset.filter (· < (⟨n - 4 + t, by omega⟩ : Fin n))
          ((Finset.univ.image idx) \ tail4 hn) =
        (Finset.univ.filter (fun b => (idx b).1 < n - 4)).image idx := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hximg, hxntail⟩, hxlt⟩
        obtain ⟨b, -, rfl⟩ := hximg
        refine ⟨b, ?_, rfl⟩
        by_contra hcon
        push Not at hcon
        apply hxntail
        unfold tail4
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hb2 : (idx b).1 < n := (idx b).2
        have hbge : n - 4 ≤ (idx b).1 := by omega
        have hcases : (idx b).1 = n - 4 ∨ (idx b).1 = n - 3 ∨ (idx b).1 = n - 2 ∨
            (idx b).1 = n - 1 := by omega
        rcases hcases with h1 | h1 | h1 | h1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h1)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h1)))
      · rintro ⟨b, hbnt, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact ⟨b, rfl⟩
        · unfold tail4
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq2
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
          · have hv := congrArg Fin.val heq2
            simp only [Fin.val_mk] at hv
            omega
        · show idx b < ⟨n - 4 + t, by omega⟩
          rw [Fin.lt_def]
          simp only [Fin.val_mk]
          omega
    rw [heq, Finset.card_image_of_injective _ h.injective]
    rfl
  omega

/-! ### `tailCoeff_congr` -/

theorem usedTail_eq_of_usesTail_iff {n n' k : ℕ} (idx : Fin k → Fin n) (idx' : Fin k → Fin n')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) :
    usedTail idx = usedTail idx' := by
  ext t
  by_cases ht4 : t < 4
  · rw [mem_usedTail idx t ht4, mem_usedTail idx' t ht4]
    exact ht t ht4
  · have h1 : t ∉ usedTail idx := by
      intro hm
      exact ht4 (lt_four_of_mem_usedTail idx t hm)
    have h2 : t ∉ usedTail idx' := by
      intro hm
      exact ht4 (lt_four_of_mem_usedTail idx' t hm)
    simp [h1, h2]

theorem nonTailCount_eq_of_usedTail_eq {n n' k : ℕ} (idx : Fin k → Fin n) (idx' : Fin k → Fin n')
    (hn : 4 ≤ n) (hn' : 4 ≤ n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) :
    nonTailCount idx = nonTailCount idx' := by
  have h1 := nonTailCount_add_card_usedTail hn idx h
  have h2 := nonTailCount_add_card_usedTail hn' idx' h'
  have hT : (usedTail idx).card = (usedTail idx').card := by
    rw [usedTail_eq_of_usesTail_iff idx idx' ht]
  omega

theorem tailCard_eq_of_usesTail_iff {n n' k : ℕ} (hn : 4 ≤ n) (hn' : 4 ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) :
    tailCard hn idx = tailCard hn' idx' := by
  rw [tailCard_eq_add hn idx h, tailCard_eq_add hn' idx' h',
    usedTail_eq_of_usesTail_iff idx idx' ht]

/-- The `a`-th element is non-tail on both sides or tail on both sides,
with the same tail index. -/
theorem idx_type_transfer {n n' k : ℕ} (hn : 4 ≤ n) (hn' : 4 ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n')
    (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) (a : Fin k) :
    ((idx a).1 < n - 4 ↔ (idx' a).1 < n' - 4) ∧
    (∀ t : ℕ, ∀ ht4 : t < 4, (idx a).1 = n - 4 + t → (idx' a).1 = n' - 4 + t) := by
  classical
  have hu : nonTailCount idx = nonTailCount idx' :=
    nonTailCount_eq_of_usedTail_eq idx idx' hn hn' h h' ht
  -- `(g b).1 < m - 4 ↔ b.val < nonTailCount g` for StrictMono g.
  have hinit : ∀ (m : ℕ) (g : Fin k → Fin m) (hg : StrictMono g) (b : Fin k),
      (g b).1 < m - 4 ↔ b.val < nonTailCount g := by
    intro m g hg b
    constructor
    · intro hb
      have hsub : Finset.univ.filter (fun c => g c < g b) ⊆
          Finset.univ.filter (fun c => (g c).1 < m - 4) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ c, ?_⟩
        have hc2 : g c < g b := hc.2
        have h3 : (g c).1 < (g b).1 := hc2
        omega
      have hcard := Finset.card_le_card hsub
      rw [card_filter_idx_lt g hg b] at hcard
      have hgoal : b.val < (Finset.univ.filter (fun c => (g c).1 < m - 4)).card := by
        have hb2 : b ∈ Finset.univ.filter (fun c => (g c).1 < m - 4) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ b, hb⟩
        have hss : Finset.univ.filter (fun c => g c < g b) ⊂
            Finset.univ.filter (fun c => (g c).1 < m - 4) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro heq
          have hbmem : b ∈ Finset.univ.filter (fun c => (g c).1 < m - 4) := hb2
          rw [← heq] at hbmem
          rw [Finset.mem_filter] at hbmem
          exact absurd hbmem.2 (by simp)
        have := Finset.card_lt_card hss
        rwa [card_filter_idx_lt g hg b] at this
      exact hgoal
    · intro hb
      by_contra hcon
      push Not at hcon
      have hsub : Finset.univ.filter (fun c => (g c).1 < m - 4) ⊆
          Finset.univ.filter (fun c => g c < g b) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ c, ?_⟩
        rw [Fin.lt_def]
        have h1 : (g c).1 < m - 4 := hc.2
        omega
      have hcard := Finset.card_le_card hsub
      rw [card_filter_idx_lt g hg b] at hcard
      unfold nonTailCount at hb
      omega
  have hmem1 : (idx a).1 < n - 4 ↔ a.val < nonTailCount idx :=
    hinit n idx h a
  have hmem2 : (idx' a).1 < n' - 4 ↔ a.val < nonTailCount idx' :=
    hinit n' idx' h' a
  have hiff : (idx a).1 < n - 4 ↔ (idx' a).1 < n' - 4 := by
    rw [hu] at hmem1
    exact hmem1.trans hmem2.symm
  constructor
  · exact hiff
  · intro t ht4 ha
    -- idx a = n-4+t means a is tail; count used tails below t on both sides.
    have hav : (idx a).1 = n - 4 + t := ha
    have hnt : ¬ (idx a).1 < n - 4 := by
      intro hcon
      omega
    have hnt' : ¬ (idx' a).1 < n' - 4 := by
      intro hcon
      exact hnt (hiff.mpr hcon)
    -- a.val - nonTailCount = #{s ∈ usedTail | s < t} (the tail rank of a)
    have htailrank : ∀ (m : ℕ) (hm : 4 ≤ m) (g : Fin k → Fin m) (hg : StrictMono g) (b : Fin k)
        (s : ℕ) (hs4 : s < 4), (g b).1 = m - 4 + s →
        b.val = nonTailCount g + (Finset.filter (· < s) (usedTail g)).card := by
      intro m hm g hg b s hs4 hb
      have hsplit : Finset.univ.filter (fun c => g c < g b) =
          (Finset.univ.filter (fun c => (g c).1 < m - 4)) ∪
            (Finset.univ.filter (fun c => ¬ (g c).1 < m - 4 ∧ g c < g b)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hc
          by_cases hnt : (g c).1 < m - 4
          · exact Or.inl hnt
          · exact Or.inr ⟨hnt, hc⟩
        · intro hc
          rcases hc with hnt | ⟨hnt, hlt⟩
          · have hbv : (g b).1 = m - 4 + s := hb
            rw [Fin.lt_def]
            omega
          · exact hlt
      have hdisj : Disjoint (Finset.univ.filter (fun c => (g c).1 < m - 4))
          (Finset.univ.filter (fun c => ¬ (g c).1 < m - 4 ∧ g c < g b)) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_filter] at hc1 hc2
        exact hc2.2.1 hc1.2
      have hcard1 : (Finset.univ.filter (fun c => g c < g b)).card = b.val :=
        card_filter_idx_lt g hg b
      have hcard2 : (Finset.univ.filter (fun c => (g c).1 < m - 4)).card =
          nonTailCount g := rfl
      have hcard3 : (Finset.univ.filter (fun c => ¬ (g c).1 < m - 4 ∧ g c < g b)).card =
          (Finset.filter (· < s) (usedTail g)).card := by
        have hbij : (Finset.univ.filter (fun c => ¬ (g c).1 < m - 4 ∧ g c < g b)).card =
            (Finset.filter (· < s) (usedTail g)).card := by
          apply Finset.card_bij (fun c _ => (g c).1 + 4 - m)
          · intro c hc
            rw [Finset.mem_filter] at hc
            obtain ⟨-, ⟨hnt, hlt⟩⟩ := hc
            rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · rw [mem_usedTail g ((g c).1 + 4 - m) (by
                have h1 : (g c).1 < m := (g c).2
                have h2 : m - 4 ≤ (g c).1 := by omega
                omega)]
              refine ⟨c, ?_⟩
              have h2 : (g c).1 + 4 = m + ((g c).1 + 4 - m) := by
                have hge : m ≤ (g c).1 + 4 := by
                  by_cases hm4 : 4 ≤ m
                  · have hnt2 : m - 4 ≤ (g c).1 := by omega
                    omega
                  · omega
                omega
              exact h2
            · have hbv : (g b).1 = m - 4 + s := hb
              have h1 : (g c).1 < (g b).1 := hlt
              have h2 : (g c).1 + 4 - m < s := by
                have hnt2 : m - 4 ≤ (g c).1 := by omega
                omega
              exact h2
          · intro c₁ hc₁ c₂ hc₂ heq
            apply hg.injective
            apply Fin.ext
            show (g c₁).1 = (g c₂).1
            rw [Finset.mem_filter] at hc₁ hc₂
            have h1 : m - 4 ≤ (g c₁).1 := by omega
            have h2 : m - 4 ≤ (g c₂).1 := by omega
            omega
          · intro u hu
            rw [Finset.mem_filter] at hu
            obtain ⟨huT, hult⟩ := hu
            have hu4 : u < 4 := lt_four_of_mem_usedTail g u huT
            rw [mem_usedTail g u hu4] at huT
            obtain ⟨c, hc⟩ := huT
            refine ⟨c, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ c, ?_, ?_⟩
              · have h1 : (g c).1 < m := (g c).2
                omega
              · rw [Fin.lt_def]
                have hbv : (g b).1 = m - 4 + s := hb
                omega
            · show (g c).1 + 4 - m = u
              omega
        exact hbij
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard2, hcard3] at hcard1
      omega
    have hr1 := htailrank n hn idx h a t ht4 ha
    -- idx' a is some tail element; find its index t' and show t' = t.
    have hge' : n' - 4 ≤ (idx' a).1 := by omega
    have hlt' : (idx' a).1 < n' := (idx' a).2
    have hcases' : (idx' a).1 = n' - 4 ∨ (idx' a).1 = n' - 3 ∨ (idx' a).1 = n' - 2 ∨
        (idx' a).1 = n' - 1 := by omega
    -- t' is determined by a.val = nonTailCount + #{s ∈ usedTail | s < t'} and
    -- the usedTail sets agree, so t' = t.
    have hT : usedTail idx = usedTail idx' := usedTail_eq_of_usesTail_iff idx idx' ht
    have htT : t ∈ usedTail idx' := by
      rw [← hT]
      rw [mem_usedTail idx t ht4]
      exact ⟨a, by have h4 : 4 ≤ n := hn; omega⟩
    have hmono : ∀ x y : ℕ, x < y → y ∈ usedTail idx' →
        (Finset.filter (· < x) (usedTail idx')).card ≤
          (Finset.filter (· < y) (usedTail idx')).card := by
      intro x y hxy _
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by omega⟩
    have hstrict : ∀ x y : ℕ, x < y → x ∈ usedTail idx' →
        (Finset.filter (· < x) (usedTail idx')).card <
          (Finset.filter (· < y) (usedTail idx')).card := by
      intro x y hxy hxT
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, by omega⟩
      · intro heq
        have hxmem : x ∈ Finset.filter (· < y) (usedTail idx') := by
          rw [Finset.mem_filter]
          exact ⟨hxT, hxy⟩
        rw [← heq] at hxmem
        rw [Finset.mem_filter] at hxmem
        omega
    rw [hT] at hr1
    rcases hcases' with h1 | h1 | h1 | h1
    · have hr2 := htailrank n' hn' idx' h' a 0 (by omega) (by omega)
      rw [hu] at hr1
      have hlt : (Finset.filter (· < 0) (usedTail idx')).card = 0 := by
        simp
      -- t = 0 follows: filter (<t) card = filter (<0) card = 0 and t ∈ usedTail
      have ht0 : t = 0 := by
        by_contra hcon
        have hpos : 0 < t := by omega
        have hlt2 := hstrict 0 t hpos (by
          rw [mem_usedTail]
          · exact ⟨a, by omega⟩
          · omega)
        omega
      subst ht0
      exact h1
    · have hr2 := htailrank n' hn' idx' h' a 1 (by omega) (by omega)
      rw [hu] at hr1
      have ht1 : t = 1 := by
        by_contra hcon
        rcases Nat.lt_or_gt_of_ne hcon with hlt | hgt
        · have hlt2 := hstrict t 1 hlt htT
          omega
        · have hlt2 := hstrict 1 t hgt (by
            rw [mem_usedTail]
            · exact ⟨a, by omega⟩
            · omega)
          omega
      subst ht1
      omega
    · have hr2 := htailrank n' hn' idx' h' a 2 (by omega) (by omega)
      rw [hu] at hr1
      have ht2 : t = 2 := by
        by_contra hcon
        rcases Nat.lt_or_gt_of_ne hcon with hlt | hgt
        · have hlt2 := hstrict t 2 hlt htT
          omega
        · have hlt2 := hstrict 2 t hgt (by
            rw [mem_usedTail]
            · exact ⟨a, by omega⟩
            · omega)
          omega
      subst ht2
      omega
    · have hr2 := htailrank n' hn' idx' h' a 3 (by omega) (by omega)
      rw [hu] at hr1
      have ht3 : t = 3 := by
        by_contra hcon
        rcases Nat.lt_or_gt_of_ne hcon with hlt | hgt
        · have hlt2 := hstrict t 3 hlt htT
          omega
        · omega
      subst ht3
      omega


/-- Value equality of `posOfIdx` across two `idx` with the same tail pattern. -/
theorem posOfIdx_val_eq_of_usesTail {n n' k : ℕ} (hn : 4 ≤ n) (hn' : 4 ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) (a : Fin k) :
    (posOfIdx hn idx a).val = (posOfIdx hn' idx' a).val := by
  obtain ⟨hiff, htail⟩ := idx_type_transfer hn hn' idx idx' h h' ht a
  have hu : nonTailCount idx = nonTailCount idx' :=
    nonTailCount_eq_of_usedTail_eq idx idx' hn hn' h h' ht
  by_cases hnt : (idx a).1 < n - 4
  · have hnt' : (idx' a).1 < n' - 4 := hiff.mp hnt
    rw [posOfIdx_val_of_nontail hn idx h a hnt, posOfIdx_val_of_nontail hn' idx' h' a hnt']
  · have hge : n - 4 ≤ (idx a).1 := by omega
    have hge' : n' - 4 ≤ (idx' a).1 := by
      have : ¬ (idx' a).1 < n' - 4 := fun hc => hnt (hiff.mpr hc)
      omega
    have hlt : (idx a).1 < n := (idx a).2
    have hlt' : (idx' a).1 < n' := (idx' a).2
    have hcases : (idx a).1 = n - 4 ∨ (idx a).1 = n - 3 ∨ (idx a).1 = n - 2 ∨
        (idx a).1 = n - 1 := by omega
    have hcases' : (idx' a).1 = n' - 4 ∨ (idx' a).1 = n' - 3 ∨ (idx' a).1 = n' - 2 ∨
        (idx' a).1 = n' - 1 := by omega
    have key : ∀ t : ℕ, ∀ ht4 : t < 4, (idx a).1 = n - 4 + t →
        (posOfIdx hn idx a).val = (posOfIdx hn' idx' a).val := by
      intro t ht4 hat
      have hat' : (idx' a).1 = n' - 4 + t := htail t ht4 hat
      have h1 : idx a = ⟨n - 4 + t, by omega⟩ := Fin.ext hat
      have h2 : idx' a = ⟨n' - 4 + t, by omega⟩ := Fin.ext hat'
      rw [posOfIdx_val_tail hn idx h a t ht4 h1, posOfIdx_val_tail hn' idx' h' a t ht4 h2, hu]
    rcases hcases with h1 | h1 | h1 | h1
    · exact key 0 (by omega) (by omega)
    · exact key 1 (by omega) (by omega)
    · exact key 2 (by omega) (by omega)
    · exact key 3 (by omega) (by omega)

/-- Value equality of `posTail`. -/
theorem posTail_val_eq_of_usesTail {n n' k : ℕ} (hn : 4 ≤ n) (hn' : 4 ≤ n')
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) (t : ℕ) (ht4 : t < 4) :
    (posTail hn idx t ht4).val = (posTail hn' idx' t ht4).val := by
  rw [posTail_val_eq hn idx h t ht4, posTail_val_eq hn' idx' h' t ht4,
    nonTailCount_eq_of_usedTail_eq idx idx' hn hn' h h' ht]

/-- `tailCoeff_congr`. -/
theorem tailCoeff_congr {n n' k : ℕ} (hn : 4 ≤ n) (hn' : 4 ≤ n') (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n) (idx' : Fin k → Fin n') (h : StrictMono idx) (h' : StrictMono idx')
    (ht : ∀ t < 4, UsesTail idx t ↔ UsesTail idx' t) :
    tailCoeff hn pat idx = tailCoeff hn' pat idx' := by
  classical
  have hr : tailCard hn idx = tailCard hn' idx' :=
    tailCard_eq_of_usesTail_iff hn hn' idx idx' h h' ht
  rw [tailCoeff_eq_div_sum hn pat idx, tailCoeff_eq_div_sum hn' pat idx']
  set hcast : (Fin (tailCard hn' idx')) ≃ Fin (tailCard hn idx) :=
    finCongr hr.symm with hcast_def
  set hperm : Equiv.Perm (Fin (tailCard hn' idx')) ≃ Equiv.Perm (Fin (tailCard hn idx)) :=
    Equiv.permCongr hcast with hperm_def
  have hcast_val : ∀ x : Fin (tailCard hn' idx'), (hcast x).val = x.val := by
    intro x
    rw [hcast_def]
    exact finCongr_apply_coe hr.symm x
  have hfactor : ((tailCard hn idx).factorial : ℚ) = ((tailCard hn' idx').factorial : ℚ) := by
    rw [hr]
  rw [hfactor]
  congr 1
  -- Reindex the second sum along hperm.
  rw [← Equiv.sum_comp hperm (fun ρ => summandR hn pat idx ρ)]
  apply Finset.sum_congr rfl
  intro ρ _
  -- ρ' = hperm ρ has the same values at corresponding positions.
  have hpos : ∀ a : Fin k, hcast (posOfIdx hn' idx' a) = posOfIdx hn idx a := by
    intro a
    apply Fin.ext
    have h1 : (hcast (posOfIdx hn' idx' a)).val = (posOfIdx hn' idx' a).val := hcast_val _
    rw [h1]
    exact (posOfIdx_val_eq_of_usesTail hn hn' idx idx' h h' ht a).symm
  have htailpos : ∀ t : ℕ, ∀ ht4 : t < 4,
      hcast (posTail hn' idx' t ht4) = posTail hn idx t ht4 := by
    intro t ht4
    apply Fin.ext
    have h1 : (hcast (posTail hn' idx' t ht4)).val = (posTail hn' idx' t ht4).val := hcast_val _
    rw [h1]
    exact (posTail_val_eq_of_usesTail hn hn' idx idx' h h' ht t ht4).symm
  have hρval : ∀ x : Fin (tailCard hn' idx'),
      (hperm ρ) (hcast x) = hcast (ρ x) := by
    intro x
    rw [hperm_def]
    simp [Equiv.permCongr_apply]
  have hmatch : MatchesR pat ρ (posOfIdx hn' idx') ↔
      MatchesR pat (hperm ρ) (posOfIdx hn idx) := by
    constructor
    · intro hm a b
      have ha : (hperm ρ) (posOfIdx hn idx a) = hcast (ρ (posOfIdx hn' idx' a)) := by
        rw [← hpos a]
        exact hρval _
      have hb : (hperm ρ) (posOfIdx hn idx b) = hcast (ρ (posOfIdx hn' idx' b)) := by
        rw [← hpos b]
        exact hρval _
      rw [ha, hb]
      have h2 := hm a b
      constructor
      · intro hlt
        have h3 : ρ (posOfIdx hn' idx' a) < ρ (posOfIdx hn' idx' b) := by
          rw [Fin.lt_def] at hlt ⊢
          simp only [hcast_val] at hlt
          exact hlt
        exact h2.mp h3
      · intro hlt
        have h3 : ρ (posOfIdx hn' idx' a) < ρ (posOfIdx hn' idx' b) := h2.mpr hlt
        rw [Fin.lt_def] at h3 ⊢
        simp only [hcast_val]
        exact h3
    · intro hm a b
      have ha : (hperm ρ) (posOfIdx hn idx a) = hcast (ρ (posOfIdx hn' idx' a)) := by
        rw [← hpos a]
        exact hρval _
      have hb : (hperm ρ) (posOfIdx hn idx b) = hcast (ρ (posOfIdx hn' idx' b)) := by
        rw [← hpos b]
        exact hρval _
      have h2 := hm a b
      rw [ha, hb] at h2
      constructor
      · intro hlt
        have h3 : hcast (ρ (posOfIdx hn' idx' a)) < hcast (ρ (posOfIdx hn' idx' b)) := by
          rw [Fin.lt_def] at hlt ⊢
          simp only [hcast_val]
          exact hlt
        exact h2.mp h3
      · intro hlt
        have h3 : hcast (ρ (posOfIdx hn' idx' a)) < hcast (ρ (posOfIdx hn' idx' b)) :=
          h2.mpr hlt
        rw [Fin.lt_def] at h3 ⊢
        simp only [hcast_val] at h3
        exact h3
  unfold summandR
  rw [if_congr hmatch rfl rfl]
  by_cases hm : MatchesR pat (hperm ρ) (posOfIdx hn idx)
  · rw [if_pos hm, if_pos hm]
    unfold chiR
    have hc : ∀ t s : ℕ, ∀ ht4 : t < 4, ∀ hs4 : s < 4,
        ((hperm ρ) (posTail hn idx t ht4) < (hperm ρ) (posTail hn idx s hs4)) ↔
          (ρ (posTail hn' idx' t ht4) < ρ (posTail hn' idx' s hs4)) := by
      intro t s ht4 hs4
      rw [← htailpos t ht4, ← htailpos s hs4, hρval, hρval]
      constructor
      · intro hlt
        rw [Fin.lt_def] at hlt ⊢
        simp only [hcast_val] at hlt
        exact hlt
      · intro hlt
        rw [Fin.lt_def] at hlt ⊢
        simp only [hcast_val]
        exact hlt
    rw [if_congr (hc 3 2 _ _) rfl rfl, if_congr (hc 1 0 _ _) rfl rfl,
      if_congr (hc 2 0 _ _) rfl rfl, if_congr (hc 3 0 _ _) rfl rfl]
  · rw [if_neg hm, if_neg hm]


/-! ### `tailCoeff_swap` -/

/-- `tailCoeff_swap`. By `tailCoeff_congr` it suffices to
replace the last-used position `n-2` by `n-1` in `idx` itself; then right
multiplication by `swap (n-2) (n-1)` flips the sign termwise. -/
theorem tailCoeff_swap {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx idx' : Fin k → Fin n)
    (h : StrictMono idx) (h' : StrictMono idx') (h2 : UsesTail idx 2) (h3 : ¬ UsesTail idx 3)
    (h2' : ¬ UsesTail idx' 2) (h3' : UsesTail idx' 3)
    (h01 : ∀ t < 2, UsesTail idx t ↔ UsesTail idx' t) :
    tailCoeff hn pat idx' = - tailCoeff hn pat idx := by
  classical
  obtain ⟨aStar, haStar⟩ := h2
  have haStarVal : (idx aStar).1 = n - 2 := by
    have h2lt := (idx aStar).2
    omega
  have haStarEq : idx aStar = ⟨n - 2, by omega⟩ := Fin.ext haStarVal
  -- The modified index: same as `idx` except `aStar` now takes value `n-1`.
  set idx2 : Fin k → Fin n := Function.update idx aStar ⟨n - 1, by omega⟩ with hidx2def
  have hidx2_self : idx2 aStar = ⟨n - 1, by omega⟩ := by
    rw [hidx2def]
    exact Function.update_self _ _ _
  have hidx2_ne : ∀ a : Fin k, a ≠ aStar → idx2 a = idx a := by
    intro a ha
    rw [hidx2def]
    exact Function.update_of_ne ha _ _
  have hidx2_strict : StrictMono idx2 := by
    intro a b hab
    by_cases ha : a = aStar
    · subst ha
      exfalso
      apply h3
      refine ⟨b, ?_⟩
      have hlt : idx a < idx b := h hab
      have hv1 : (idx a).1 < (idx b).1 := hlt
      have hv2 := (idx b).2
      omega
    · by_cases hb : b = aStar
      · subst hb
        rw [hidx2_ne a ha, hidx2_self, Fin.lt_def]
        have hlt : idx a < idx b := h hab
        have hv : (idx a).1 < (idx b).1 := hlt
        show (idx a).1 < n - 1
        omega
      · rw [hidx2_ne a ha, hidx2_ne b hb]
        exact h hab
  have h01' : ∀ t < 2, UsesTail idx2 t ↔ UsesTail idx t := by
    intro t ht
    constructor
    · rintro ⟨a, ha⟩
      by_cases haa : a = aStar
      · subst haa
        exfalso
        rw [hidx2_self] at ha
        simp only at ha
        omega
      · exact ⟨a, by rw [← hidx2_ne a haa]; exact ha⟩
    · rintro ⟨a, ha⟩
      have hne : a ≠ aStar := by
        intro haa
        subst haa
        rw [haStarVal] at ha
        omega
      exact ⟨a, by rw [hidx2_ne a hne]; exact ha⟩
  have hnot2 : ¬ UsesTail idx2 2 := by
    rintro ⟨a, ha⟩
    by_cases haa : a = aStar
    · subst haa
      rw [hidx2_self] at ha
      simp only at ha
      omega
    · rw [hidx2_ne a haa] at ha
      have hv : (idx a).1 = n - 2 := by
        have hlt := (idx a).2
        omega
      exact haa (h.injective (Fin.ext (hv.trans haStarVal.symm)))
  have huse3 : UsesTail idx2 3 :=
    ⟨aStar, by rw [hidx2_self]; simp only; omega⟩
  have hpat2 : ∀ t < 4, UsesTail idx2 t ↔ UsesTail idx' t := by
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (h01' 0 (by omega)).trans (h01 0 (by omega))
    · exact (h01' 1 (by omega)).trans (h01 1 (by omega))
    · exact iff_of_false hnot2 h2'
    · exact iff_of_true huse3 h3'
  have hneg : tailCoeff hn pat idx2 = - tailCoeff hn pat idx := by
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (if Matches pat (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) idx2
          then ((chi hn (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) : ℚ)) else 0) =
        - (if Matches pat σ idx then ((chi hn σ : ℚ)) else 0) := by
      intro σ
      have hval : ∀ a : Fin k,
          (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) (idx2 a) = σ (idx a) := by
        intro a
        by_cases haa : a = aStar
        · subst haa
          rw [hidx2_self, haStarEq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        · rw [hidx2_ne a haa, Equiv.Perm.mul_apply]
          have hne2 : idx a ≠ (⟨n - 2, by omega⟩ : Fin n) := by
            intro he
            exact haa (h.injective (by rw [he, haStarEq]))
          have hne3 : idx a ≠ (⟨n - 1, by omega⟩ : Fin n) := by
            intro he
            apply h3
            refine ⟨a, ?_⟩
            have hv := congrArg Fin.val he
            simp only at hv
            omega
          rw [Equiv.swap_apply_of_ne_of_ne hne2 hne3]
      have hmatch : Matches pat
            (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) idx2 ↔
          Matches pat σ idx := by
        constructor
        · intro hm a b
          rw [← hval a, ← hval b]
          exact hm a b
        · intro hm a b
          rw [hval a, hval b]
          exact hm a b
      have hchi : ((chi hn (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n)
            ⟨n - 1, by omega⟩) : ℚ)) = -((chi hn σ : ℚ)) := by
        rw [chi_mul_swap_last_two hn σ]
        simp
      by_cases hm : Matches pat σ idx
      · rw [if_pos (hmatch.mpr hm), if_pos hm, hchi]
      · have hm2 : ¬ Matches pat
            (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) idx2 :=
          fun hh => hm (hmatch.mp hh)
        rw [if_neg hm2, if_neg hm]
        simp
    unfold tailCoeff
    rw [← neg_div]
    congr 1
    calc (∑ σ : Equiv.Perm (Fin n),
            if Matches pat σ idx2 then ((chi hn σ : ℚ)) else 0)
        = ∑ σ : Equiv.Perm (Fin n),
            (if Matches pat (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n)
                ⟨n - 1, by omega⟩) idx2
              then ((chi hn (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n)
                ⟨n - 1, by omega⟩) : ℚ)) else 0) :=
          (Equiv.sum_comp (Equiv.mulRight
            (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩))
            (fun σ => if Matches pat σ idx2 then ((chi hn σ : ℚ)) else 0)).symm
      _ = ∑ σ : Equiv.Perm (Fin n),
            - (if Matches pat σ idx then ((chi hn σ : ℚ)) else 0) :=
          Finset.sum_congr rfl (fun σ _ => hterm σ)
      _ = - (∑ σ : Equiv.Perm (Fin n),
            if Matches pat σ idx then ((chi hn σ : ℚ)) else 0) :=
          Finset.sum_neg_distrib _
  have hceq := tailCoeff_congr hn hn pat idx2 idx' hidx2_strict h' hpat2
  rw [← hceq]
  exact hneg


/-! ### Rank of a permutation value -/

theorem perm_apply_val_eq_card_filter {m : ℕ} (τ : Equiv.Perm (Fin m)) (a : Fin m) :
    (τ a).val = (Finset.univ.filter (fun b => τ b < τ a)).card := by
  classical
  have hcard : (Finset.univ.filter (fun b => τ b < τ a)).card =
      (Finset.Iio (τ a)).card := by
    apply Finset.card_bij (fun b _ => τ b)
    · intro b hb
      rw [Finset.mem_filter] at hb
      exact Finset.mem_Iio.mpr hb.2
    · intro b₁ _ b₂ _ h
      exact τ.injective h
    · intro y hy
      rw [Finset.mem_Iio] at hy
      refine ⟨τ.symm y, ?_, Equiv.apply_symm_apply τ y⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hy
  rw [hcard, Fin.card_Iio]

theorem posOfIdx_lt_iff {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx)
    (a b : Fin k) :
    posOfIdx hn idx a < posOfIdx hn idx b ↔ a < b := by
  have h1 := (tailEmb_strictMono hn idx).lt_iff_lt (a := posOfIdx hn idx a)
    (b := posOfIdx hn idx b)
  rw [tailEmb_apply_posOfIdx, tailEmb_apply_posOfIdx] at h1
  have h2 : idx a < idx b ↔ a < b := h.lt_iff_lt
  exact (h1.symm).trans h2

theorem posOfIdx_strictMono {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx) :
    StrictMono (posOfIdx hn idx) := by
  intro a b hab
  exact (posOfIdx_lt_iff hn idx h a b).mpr hab

theorem posOfIdx_injective {n k : ℕ} (hn : 4 ≤ n) (idx : Fin k → Fin n) (h : StrictMono idx) :
    Function.Injective (posOfIdx hn idx) :=
  (posOfIdx_strictMono hn idx h).injective

/-! ### `abs_tailCoeff_full` -/

theorem abs_tailCoeff_full {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t) :
    |tailCoeff hn pat idx| = 1 / (k.factorial : ℚ) := by
  classical
  have htail_sub : tail4 hn ⊆ Finset.univ.image idx := by
    intro x hx
    unfold tail4 at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hxlt : x.1 < n := x.2
    have hcases : x.1 = n - 4 ∨ x.1 = n - 3 ∨ x.1 = n - 2 ∨ x.1 = n - 1 := by
      have h4 : 4 ≤ n := hn
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have key : ∀ t : ℕ, ∀ ht4 : t < 4, x.1 = n - 4 + t → x ∈ Finset.univ.image idx := by
      intro t ht4 hxt
      obtain ⟨a, ha⟩ := ht t ht4
      rw [Finset.mem_image]
      refine ⟨a, Finset.mem_univ a, ?_⟩
      apply Fin.ext
      show (idx a).1 = x.1
      omega
    rcases hcases with h1 | h1 | h1 | h1
    · exact key 0 (by omega) (by omega)
    · exact key 1 (by omega) (by omega)
    · exact key 2 (by omega) (by omega)
    · exact key 3 (by omega) (by omega)
  have hR : tailFinset hn idx = Finset.univ.image idx := by
    unfold tailFinset
    exact Finset.union_eq_left.mpr htail_sub
  have hr : tailCard hn idx = k := by
    unfold tailCard
    rw [hR, Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]
  have hginj := posOfIdx_injective hn idx h
  have hgbij : Function.Bijective (posOfIdx hn idx) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hginj, ?_⟩
    simp only [Fintype.card_fin]
    exact hr.symm
  set e : Fin k ≃ Fin (tailCard hn idx) := Equiv.ofBijective _ hgbij with hedef
  have he : ∀ a : Fin k, e a = posOfIdx hn idx a := fun a => rfl
  set ρ0 : Equiv.Perm (Fin (tailCard hn idx)) := e.symm.trans (pat.trans e) with hρ0def
  have hρ0 : ∀ a : Fin k, ρ0 (posOfIdx hn idx a) = posOfIdx hn idx (pat a) := by
    intro a
    rw [← he a]
    show ρ0 (e a) = e (pat a)
    rw [hρ0def]
    simp
  have hpos_val : ∀ a : Fin k, (posOfIdx hn idx a).val = a.val := by
    intro a
    rw [posOfIdx_val, hR]
    have hset : (Finset.univ.image idx).filter (· < idx a) =
        (Finset.univ.filter (fun b => idx b < idx a)).image idx := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨b, -, rfl⟩, hb⟩
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, rfl⟩, hb⟩
    rw [hset, Finset.card_image_of_injective _ h.injective]
    exact card_filter_idx_lt idx h a
  have hfilter_pat : ∀ a : Fin k, (Finset.univ.filter (fun b => pat b < pat a)).card = (pat a).val :=
    fun a => (perm_apply_val_eq_card_filter pat a).symm
  have hmatch0 : MatchesR pat ρ0 (posOfIdx hn idx) := by
    intro a b
    rw [hρ0 a, hρ0 b]
    exact posOfIdx_lt_iff hn idx h (pat a) (pat b)
  have huniq : ∀ ρ : Equiv.Perm (Fin (tailCard hn idx)),
      MatchesR pat ρ (posOfIdx hn idx) → ρ = ρ0 := by
    intro ρ hm
    apply Equiv.Perm.ext
    intro x
    obtain ⟨a, rfl⟩ := hgbij.2 x
    rw [hρ0 a]
    apply Fin.ext
    have eρ : (ρ (posOfIdx hn idx a)).val =
        (Finset.univ.filter (fun b => pat b < pat a)).card := by
      have hmain : (Finset.univ.filter (fun b : Fin (tailCard hn idx) =>
            ρ b < ρ (posOfIdx hn idx a))).card =
          (Finset.univ.filter (fun b => pat b < pat a)).card := by
        have h1 : (Finset.univ.filter (fun b : Fin (tailCard hn idx) =>
              ρ b < ρ (posOfIdx hn idx a))) =
            (Finset.univ.filter (fun b => pat b < pat a)).image (posOfIdx hn idx) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hy
            obtain ⟨b, hb⟩ := hgbij.2 y
            refine ⟨b, ?_, hb⟩
            apply (hm b a).mp
            have h2 : ρ (posOfIdx hn idx b) < ρ (posOfIdx hn idx a) := by
              rw [hb]
              exact hy
            exact h2
          · rintro ⟨b, hb, rfl⟩
            exact (hm b a).mpr hb
        rw [h1, Finset.card_image_of_injective _ hginj]
      rw [perm_apply_val_eq_card_filter]
      exact hmain
    rw [eρ, hfilter_pat a, hpos_val (pat a)]
  have hsum : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) =
      chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
        (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ0 := by
    have hsingle := Finset.sum_eq_single ρ0
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (tailCard hn idx)))))
      (f := fun ρ => summandR hn pat idx ρ)
      (by
        intro ρ _ hne
        unfold summandR
        rw [if_neg]
        intro hm
        exact hne (huniq ρ hm))
      (by intro hmem; simp at hmem)
    rw [hsingle]
    unfold summandR
    rw [if_pos hmatch0]
  have hfactor : ((tailCard hn idx).factorial : ℚ) = (k.factorial : ℚ) := by
    rw [hr]
  have habsdiv : |(chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
        (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ0) /
      ((k.factorial : ℚ))| =
      |chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
        (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ0| /
      |(k.factorial : ℚ)| :=
    abs_div _ _
  rw [tailCoeff_eq_div_sum hn pat idx, hsum, hfactor, habsdiv]
  have hfact : (0 : ℚ) ≤ (k.factorial : ℚ) := by exact_mod_cast Nat.zero_le _
  rw [abs_of_nonneg hfact]
  rcases chiR_eq_one_or_neg_one (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
      (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ0 with hc | hc <;> rw [hc] <;> simp

/-! ### `abs_tailCoeff_lt`: opposite-sign pair and `|∑| < count` -/

open Classical in
theorem abs_sum_summandR_lt {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (ρ₁ ρ₂ : Equiv.Perm (Fin (tailCard hn idx)))
    (hm1 : MatchesR pat ρ₁ (posOfIdx hn idx)) (hm2 : MatchesR pat ρ₂ (posOfIdx hn idx))
    (hopp : chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
        (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ₁ =
      -chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
        (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ₂) :
    |(∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ)| <
      ((Finset.univ.filter (fun ρ => MatchesR pat ρ (posOfIdx hn idx))).card : ℚ) := by
  classical
  set f : Equiv.Perm (Fin (tailCard hn idx)) → ℚ := summandR hn pat idx with hfdef
  set M : Finset (Equiv.Perm (Fin (tailCard hn idx))) :=
    Finset.univ.filter (fun ρ => MatchesR pat ρ (posOfIdx hn idx)) with hMdef
  have hfval : ∀ ρ : Equiv.Perm (Fin (tailCard hn idx)),
      f ρ = if MatchesR pat ρ (posOfIdx hn idx) then
        chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
          (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ else 0 := fun ρ => rfl
  have h1 : f ρ₁ = 1 ∨ f ρ₁ = -1 := by
    rw [hfval ρ₁, if_pos hm1]
    exact chiR_eq_one_or_neg_one _ _ _ _ ρ₁
  have h2 : f ρ₂ = 1 ∨ f ρ₂ = -1 := by
    rw [hfval ρ₂, if_pos hm2]
    exact chiR_eq_one_or_neg_one _ _ _ _ ρ₂
  have hoppf : f ρ₁ = -f ρ₂ := by
    rw [hfval ρ₁, hfval ρ₂, if_pos hm1, if_pos hm2]
    exact hopp
  have hne : ρ₁ ≠ ρ₂ := by
    intro hrr
    subst hrr
    rcases h1 with h | h <;> rw [h] at hoppf <;> linarith
  have hsumM : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), f ρ) =
      ∑ ρ ∈ M, f ρ := by
    rw [hMdef, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [hfval ρ]
    by_cases hm : MatchesR pat ρ (posOfIdx hn idx) <;> simp [hm]
  have hpart : M.filter (fun ρ => f ρ = 1) ∪ M.filter (fun ρ => f ρ = -1) = M := by
    ext ρ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hρ, -⟩ | ⟨hρ, -⟩) <;> exact hρ
    · intro hρ
      have hm : MatchesR pat ρ (posOfIdx hn idx) := by
        rw [hMdef, Finset.mem_filter] at hρ
        exact hρ.2
      rw [hfval ρ, if_pos hm]
      rcases chiR_eq_one_or_neg_one
          (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
          (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ with hc | hc
      · left
        refine ⟨?_, hc⟩
        rw [hMdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ ρ, hm⟩
      · right
        refine ⟨?_, hc⟩
        rw [hMdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ ρ, hm⟩
  have hdisj : Disjoint (M.filter (fun ρ => f ρ = 1)) (M.filter (fun ρ => f ρ = -1)) := by
    rw [Finset.disjoint_left]
    intro ρ hρ1 hρ2
    rw [Finset.mem_filter] at hρ1 hρ2
    rw [hρ1.2] at hρ2
    have hcontra : (1 : ℚ) = -1 := hρ2.2
    linarith
  have hsplit : (∑ ρ ∈ M, f ρ) =
      (∑ ρ ∈ M.filter (fun ρ => f ρ = 1), (1 : ℚ)) +
        (∑ ρ ∈ M.filter (fun ρ => f ρ = -1), (-1 : ℚ)) := by
    calc (∑ ρ ∈ M, f ρ)
        = ∑ ρ ∈ (M.filter (fun ρ => f ρ = 1) ∪ M.filter (fun ρ => f ρ = -1)), f ρ := by
          rw [hpart]
      _ = (∑ ρ ∈ M.filter (fun ρ => f ρ = 1), f ρ) +
            (∑ ρ ∈ M.filter (fun ρ => f ρ = -1), f ρ) :=
          Finset.sum_union hdisj
      _ = (∑ ρ ∈ M.filter (fun ρ => f ρ = 1), (1 : ℚ)) +
            (∑ ρ ∈ M.filter (fun ρ => f ρ = -1), (-1 : ℚ)) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro ρ hρ
            rw [Finset.mem_filter] at hρ
            exact hρ.2
          · apply Finset.sum_congr rfl
            intro ρ hρ
            rw [Finset.mem_filter] at hρ
            exact hρ.2
  have hval1 : (∑ ρ ∈ M.filter (fun ρ => f ρ = 1), (1 : ℚ)) =
      ((M.filter (fun ρ => f ρ = 1)).card : ℚ) := by
    rw [Finset.sum_const, nsmul_one]
  have hval2 : (∑ ρ ∈ M.filter (fun ρ => f ρ = -1), (-1 : ℚ)) =
      -((M.filter (fun ρ => f ρ = -1)).card : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hcardM : M.card =
      (M.filter (fun ρ => f ρ = 1)).card + (M.filter (fun ρ => f ρ = -1)).card := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hpart] at h
    exact h
  have hPpos : 0 < (M.filter (fun ρ => f ρ = 1)).card := by
    rw [Finset.card_pos]
    rcases h1 with hh | hh
    · refine ⟨ρ₁, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hh⟩
      rw [hMdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ ρ₁, hm1⟩
    · refine ⟨ρ₂, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by linarith [hoppf, hh]⟩
      rw [hMdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ ρ₂, hm2⟩
  have hNpos : 0 < (M.filter (fun ρ => f ρ = -1)).card := by
    rw [Finset.card_pos]
    rcases h1 with hh | hh
    · refine ⟨ρ₂, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by linarith [hoppf, hh]⟩
      rw [hMdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ ρ₂, hm2⟩
    · refine ⟨ρ₁, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hh⟩
      rw [hMdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ ρ₁, hm1⟩
  rw [hsumM, hsplit, hval1, hval2]
  have hcardQ : ((M.card : ℚ)) =
      ((M.filter (fun ρ => f ρ = 1)).card : ℚ) +
        ((M.filter (fun ρ => f ρ = -1)).card : ℚ) := by
    exact_mod_cast hcardM
  rw [hcardQ]
  have hPq : (0 : ℚ) < ((M.filter (fun ρ => f ρ = 1)).card : ℚ) := by
    exact_mod_cast hPpos
  have hNq : (0 : ℚ) < ((M.filter (fun ρ => f ρ = -1)).card : ℚ) := by
    exact_mod_cast hNpos
  rw [← sub_eq_add_neg, abs_lt]
  constructor <;> linarith

theorem exists_opposite_pair {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k))
    (idx : Fin k → Fin n) (h : StrictMono idx)
    (ht : (UsesTail idx 0 ∧ UsesTail idx 1 ∧ UsesTail idx 2 ∧ ¬ UsesTail idx 3) ∨
      (UsesTail idx 0 ∧ ¬ UsesTail idx 1 ∧ UsesTail idx 2 ∧ UsesTail idx 3)) :
    ∃ ρ₁ ρ₂ : Equiv.Perm (Fin (tailCard hn idx)),
      MatchesR pat ρ₁ (posOfIdx hn idx) ∧ MatchesR pat ρ₂ (posOfIdx hn idx) ∧
      chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
          (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ₁ =
        -chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
          (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ₂ := by
  classical
  have hginj := posOfIdx_injective hn idx h
  have hidxeq : ∀ (a : Fin k) (t : ℕ) (ht4 : t < 4), (idx a).1 = n - 4 + t →
      posOfIdx hn idx a = posTail hn idx t ht4 := by
    intro a t ht4 hat
    apply (tailEmb_strictMono hn idx).injective
    rw [tailEmb_apply_posOfIdx, tailEmb_apply_posTail]
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  have hTcard : (usedTail idx).card = 3 := by
    rcases ht with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · have h01 : (0 : ℕ) ∈ usedTail idx := (mem_usedTail idx 0 (by omega)).mpr h0
      have h11 : (1 : ℕ) ∈ usedTail idx := (mem_usedTail idx 1 (by omega)).mpr h1
      have h21 : (2 : ℕ) ∈ usedTail idx := (mem_usedTail idx 2 (by omega)).mpr h2
      have hsub : usedTail idx ⊆ ({0, 1, 2} : Finset ℕ) := by
        intro x hx
        have hx4 : x < 4 := lt_four_of_mem_usedTail idx x hx
        have hx3 : x ≠ 3 := by
          intro hxx
          apply h3
          rw [← hxx]
          exact (mem_usedTail idx x hx4).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hsup : ({0, 1, 2} : Finset ℕ) ⊆ usedTail idx := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h01
        · exact h11
        · exact h21
      have heq : usedTail idx = {0, 1, 2} := Finset.Subset.antisymm hsub hsup
      rw [heq]
      simp
    · have h01 : (0 : ℕ) ∈ usedTail idx := (mem_usedTail idx 0 (by omega)).mpr h0
      have h21 : (2 : ℕ) ∈ usedTail idx := (mem_usedTail idx 2 (by omega)).mpr h2
      have h31 : (3 : ℕ) ∈ usedTail idx := (mem_usedTail idx 3 (by omega)).mpr h3
      have hsub : usedTail idx ⊆ ({0, 2, 3} : Finset ℕ) := by
        intro x hx
        have hx4 : x < 4 := lt_four_of_mem_usedTail idx x hx
        have hx1 : x ≠ 1 := by
          intro hxx
          apply h1
          rw [← hxx]
          exact (mem_usedTail idx x hx4).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hsup : ({0, 2, 3} : Finset ℕ) ⊆ usedTail idx := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h01
        · exact h21
        · exact h31
      have heq : usedTail idx = {0, 2, 3} := Finset.Subset.antisymm hsub hsup
      rw [heq]
      simp
  have hrk : tailCard hn idx = k + 1 := by
    have hcard := tailCard_eq_add hn idx h
    omega
  have hmid : ∀ (s : ℕ) (x y : Fin k),
      (if (if (pat x).val < s then (pat x).val else (pat x).val + 1) <
          (if (pat y).val < s then (pat y).val else (pat y).val + 1) then 1 else 0) =
        (if (pat x).val < (pat y).val then (1 : ℕ) else 0) := by
    intro s x y
    by_cases hx : (pat x).val < s <;> by_cases hy : (pat y).val < s
    · rw [if_pos hx, if_pos hy]
    · rw [if_pos hx, if_neg hy,
        if_pos (show (pat x).val < (pat y).val + 1 by omega),
        if_pos (show (pat x).val < (pat y).val by omega)]
    · rw [if_neg hx, if_pos hy,
        if_neg (show ¬ (pat x).val + 1 < (pat y).val by omega),
        if_neg (show ¬ (pat x).val < (pat y).val by omega)]
    · rw [if_neg hx, if_neg hy]
      by_cases hxy : (pat x).val < (pat y).val
      · rw [if_pos (show (pat x).val + 1 < (pat y).val + 1 by omega), if_pos hxy]
      · rw [if_neg (show ¬ (pat x).val + 1 < (pat y).val + 1 by omega), if_neg hxy]
  have hflip : ∀ a b : ℕ, b = a + 1 → (-1 : ℚ) ^ a = -((-1 : ℚ) ^ b) := by
    intro a b hab
    rw [hab, pow_succ]
    simp
  have eφk : ∀ c : Fin k,
      (if (pat c).val < k then (pat c).val else (pat c).val + 1) = (pat c).val :=
    fun c => if_pos (pat c).2
  have embVal : ∀ (t₀ : ℕ) (ht₀ : t₀ < 4) (hun : ¬ UsesTail idx t₀)
      (s : ℕ) (hs : s ≤ k), ∃ ρ : Equiv.Perm (Fin (tailCard hn idx)),
      (∀ a : Fin k, (ρ (posOfIdx hn idx a)).val =
        if (pat a).val < s then (pat a).val else (pat a).val + 1) ∧
      (ρ (posTail hn idx t₀ ht₀)).val = s ∧ MatchesR pat ρ (posOfIdx hn idx) := by
    intro t₀ ht₀ hun s hs
    have hwne : ∀ a : Fin k, posOfIdx hn idx a ≠ posTail hn idx t₀ ht₀ :=
      fun a => posOfIdx_ne_posTail hn idx t₀ ht₀ hun a
    have hnotmem : posTail hn idx t₀ ht₀ ∉ Finset.univ.image (posOfIdx hn idx) := by
      rw [Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      exact fun ⟨a, ha⟩ => hwne a ha
    have hsurj : ∀ x : Fin (tailCard hn idx),
        x = posTail hn idx t₀ ht₀ ∨ x ∈ Finset.univ.image (posOfIdx hn idx) := by
      intro x
      by_cases hx : x = posTail hn idx t₀ ht₀
      · exact Or.inl hx
      · right
        by_contra hxnot
        have hImcard : (Finset.univ.image (posOfIdx hn idx)).card = k := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        have hwnotmem : posTail hn idx t₀ ht₀ ∉
            insert x (Finset.univ.image (posOfIdx hn idx)) := by
          simp only [Finset.mem_insert]
          exact fun hh => hh.elim (fun h1 => hx h1.symm) hnotmem
        have h1 : (insert (posTail hn idx t₀ ht₀)
            (insert x (Finset.univ.image (posOfIdx hn idx)))).card = k + 2 := by
          rw [Finset.card_insert_of_notMem hwnotmem,
            Finset.card_insert_of_notMem hxnot, hImcard]
        have hsub : insert (posTail hn idx t₀ ht₀)
            (insert x (Finset.univ.image (posOfIdx hn idx))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hcardle := Finset.card_le_card hsub
        rw [h1, Finset.card_univ, Fintype.card_fin, hrk] at hcardle
        omega
    set φ : Fin k → ℕ := fun a =>
      if (pat a).val < s then (pat a).val else (pat a).val + 1 with hφdef
    have hφeq : ∀ a : Fin k, φ a =
        if (pat a).val < s then (pat a).val else (pat a).val + 1 := fun a => rfl
    have hφlt : ∀ a : Fin k, φ a < tailCard hn idx := by
      intro a
      have h1 : (pat a).val < k := (pat a).2
      rw [hφeq a]
      split_ifs <;> omega
    have hφne : ∀ a : Fin k, φ a ≠ s := by
      intro a
      rw [hφeq a]
      split_ifs <;> omega
    have hφinj : Function.Injective φ := by
      intro a b hab
      by_contra hcon
      have hpatne : (pat a).val ≠ (pat b).val :=
        fun h2 => hcon (pat.injective (Fin.ext h2))
      rw [hφeq a, hφeq b] at hab
      by_cases ha : (pat a).val < s <;> by_cases hb : (pat b).val < s
      · rw [if_pos ha, if_pos hb] at hab
        exact hpatne hab
      · rw [if_pos ha, if_neg hb] at hab
        omega
      · rw [if_neg ha, if_pos hb] at hab
        omega
      · rw [if_neg ha, if_neg hb] at hab
        have he : (pat a).val = (pat b).val := by omega
        exact hpatne he
    set v : Fin (tailCard hn idx) → Fin (tailCard hn idx) := fun x =>
      if hx : ∃ a, posOfIdx hn idx a = x then
        (⟨φ (Classical.choose hx), hφlt _⟩ : Fin (tailCard hn idx))
      else ⟨s, by omega⟩ with hvdef
    have hv_g : ∀ a : Fin k, v (posOfIdx hn idx a) = ⟨φ a, hφlt a⟩ := by
      intro a
      have hex : ∃ c, posOfIdx hn idx c = posOfIdx hn idx a := ⟨a, rfl⟩
      have hspec : posOfIdx hn idx (Classical.choose hex) = posOfIdx hn idx a :=
        Classical.choose_spec hex
      have hceq : Classical.choose hex = a := hginj hspec
      show (if hx : ∃ c, posOfIdx hn idx c = posOfIdx hn idx a then
          (⟨φ (Classical.choose hx), hφlt _⟩ : Fin (tailCard hn idx))
        else ⟨s, by omega⟩) = ⟨φ a, hφlt a⟩
      rw [dif_pos hex, hceq]
    have hv_w : v (posTail hn idx t₀ ht₀) = ⟨s, by omega⟩ := by
      have hnex : ¬ ∃ a, posOfIdx hn idx a = posTail hn idx t₀ ht₀ := by
        intro hh
        obtain ⟨a, ha⟩ := hh
        exact hwne a ha
      show (if hx : ∃ c, posOfIdx hn idx c = posTail hn idx t₀ ht₀ then
          (⟨φ (Classical.choose hx), hφlt _⟩ : Fin (tailCard hn idx))
        else ⟨s, by omega⟩) = ⟨s, by omega⟩
      rw [dif_neg hnex]
    have hvinj : Function.Injective v := by
      intro x y hxy
      rcases hsurj x with rfl | hxmem
      · rcases hsurj y with rfl | hymem
        · rfl
        · obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hymem
          rw [hv_w, ← hb, hv_g b] at hxy
          have e2 : s = φ b := congrArg Fin.val hxy
          exact absurd e2.symm (hφne b)
      · rcases hsurj y with rfl | hymem
        · obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hxmem
          rw [← ha, hv_g a, hv_w] at hxy
          have e2 : φ a = s := congrArg Fin.val hxy
          exact absurd e2 (hφne a)
        · obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hxmem
          obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hymem
          rw [← ha, ← hb, hv_g a, hv_g b] at hxy
          have e2 : φ a = φ b := congrArg Fin.val hxy
          have hab : a = b := hφinj e2
          rw [← ha, ← hb, hab]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin (tailCard hn idx)),
        ∀ x : Fin (tailCard hn idx), ρ x = v x :=
      ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp hvinj), fun x => rfl⟩
    refine ⟨ρ, ?_, ?_, ?_⟩
    · intro a
      rw [hρ, hv_g a]
    · rw [hρ, hv_w]
    · intro a b
      have eg : ∀ c : Fin k, ρ (posOfIdx hn idx c) = ⟨φ c, hφlt c⟩ :=
        fun c => by rw [hρ, hv_g c]
      rw [eg a, eg b]
      show φ a < φ b ↔ (pat a).val < (pat b).val
      rw [hφeq a, hφeq b]
      by_cases ha : (pat a).val < s <;> by_cases hb : (pat b).val < s
      · rw [if_pos ha, if_pos hb]
      · rw [if_pos ha, if_neg hb]
        constructor <;> intro hlt <;> omega
      · rw [if_neg ha, if_pos hb]
        constructor <;> intro hlt <;> omega
      · rw [if_neg ha, if_neg hb]
        constructor <;> intro hlt <;> omega
  rcases ht with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · obtain ⟨a0, ha0⟩ := h0
    obtain ⟨a1, ha1⟩ := h1
    obtain ⟨a2, ha2⟩ := h2
    have hg0 : posOfIdx hn idx a0 = posTail hn idx 0 (by omega) := by
      apply hidxeq a0 0 (by omega)
      have hlt := (idx a0).2
      omega
    have hg1 : posOfIdx hn idx a1 = posTail hn idx 1 (by omega) := by
      apply hidxeq a1 1 (by omega)
      have hlt := (idx a1).2
      omega
    have hg2 : posOfIdx hn idx a2 = posTail hn idx 2 (by omega) := by
      apply hidxeq a2 2 (by omega)
      have hlt := (idx a2).2
      omega
    have hchi : ∀ (ρ : Equiv.Perm (Fin (tailCard hn idx))) (s : ℕ),
        (∀ a : Fin k, (ρ (posOfIdx hn idx a)).val =
          if (pat a).val < s then (pat a).val else (pat a).val + 1) →
        (ρ (posTail hn idx 3 (by omega))).val = s →
        chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
            (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ =
          (-1 : ℚ) ^ ((if s <
              (if (pat a2).val < s then (pat a2).val else (pat a2).val + 1) then 1 else 0) +
            ((if (if (pat a1).val < s then (pat a1).val else (pat a1).val + 1) <
                (if (pat a0).val < s then (pat a0).val else (pat a0).val + 1) then 1 else 0) +
              (if (if (pat a2).val < s then (pat a2).val else (pat a2).val + 1) <
                (if (pat a0).val < s then (pat a0).val else (pat a0).val + 1) then 1 else 0) +
              (if s < (if (pat a0).val < s then (pat a0).val else (pat a0).val + 1) then 1 else 0))) := by
      intro ρ s hv hw
      unfold chiR
      have ec : ∀ x y : Fin (tailCard hn idx),
          (if ρ x < ρ y then (1 : ℕ) else 0) =
            (if (ρ x).val < (ρ y).val then 1 else 0) := by
        intro x y
        by_cases hh : ρ x < ρ y
        · rw [if_pos hh, if_pos (Fin.lt_def.mp hh)]
        · rw [if_neg hh, if_neg (fun hv2 => hh (Fin.lt_def.mpr hv2))]
      have e0 : (ρ (posTail hn idx 0 (by omega))).val = (ρ (posOfIdx hn idx a0)).val := by
        rw [hg0]
      have e1 : (ρ (posTail hn idx 1 (by omega))).val = (ρ (posOfIdx hn idx a1)).val := by
        rw [hg1]
      have e2 : (ρ (posTail hn idx 2 (by omega))).val = (ρ (posOfIdx hn idx a2)).val := by
        rw [hg2]
      rw [ec, ec, ec, ec, e0, e1, e2, hv a0, hv a1, hv a2, hw]
    obtain ⟨ρ₁, hρ₁v, hρ₁w, hm₁⟩ := embVal 3 (by omega) h3 k (le_refl k)
    have ek2 : (if k < (pat a2).val then (1 : ℕ) else 0) = 0 :=
      if_neg (by have hlt := (pat a2).2; omega)
    have ek0 : (if k < (pat a0).val then (1 : ℕ) else 0) = 0 :=
      if_neg (by have hlt := (pat a0).2; omega)
    by_cases hc : (pat a0).val < (pat a2).val
    · obtain ⟨ρ₂, hρ₂v, hρ₂w, hm₂⟩ := embVal 3 (by omega) h3 (pat a2).val
        (Nat.le_of_lt (pat a2).2)
      refine ⟨ρ₁, ρ₂, hm₁, hm₂, ?_⟩
      have eφ0 : (if (pat a0).val < (pat a2).val then (pat a0).val
          else (pat a0).val + 1) = (pat a0).val := if_pos hc
      have eA2 : (if (pat a2).val < (pat a2).val then (pat a2).val
          else (pat a2).val + 1) = (pat a2).val + 1 := if_neg (by omega)
      have eJ : (if (pat a2).val < (pat a0).val then (1 : ℕ) else 0) = 0 :=
        if_neg (by omega)
      rw [hchi ρ₁ k hρ₁v hρ₁w, hchi ρ₂ (pat a2).val hρ₂v hρ₂w,
        eφk a0, eφk a1, eφk a2, ek2, ek0,
        hmid (pat a2).val a1 a0, hmid (pat a2).val a2 a0,
        eφ0, eA2, eJ,
        if_pos (show (pat a2).val < (pat a2).val + 1 by omega)]
      apply hflip
      omega
    · have hc2 : (pat a2).val < (pat a0).val := by
        have hne : (pat a0).val ≠ (pat a2).val := by
          intro hcon
          have haa : a0 = a2 := pat.injective (Fin.ext hcon)
          have hv0 : (idx a0).1 = n - 4 := by
            have hlt := (idx a0).2
            omega
          have hv2 : (idx a2).1 = n - 2 := by
            have hlt := (idx a2).2
            omega
          rw [haa] at hv0
          omega
        omega
      obtain ⟨ρ₃, hρ₃v, hρ₃w, hm₃⟩ := embVal 3 (by omega) h3 (pat a0).val
        (Nat.le_of_lt (pat a0).2)
      refine ⟨ρ₁, ρ₃, hm₁, hm₃, ?_⟩
      have eφ2 : (if (pat a2).val < (pat a0).val then (pat a2).val
          else (pat a2).val + 1) = (pat a2).val := if_pos hc2
      have eφ0 : (if (pat a0).val < (pat a0).val then (pat a0).val
          else (pat a0).val + 1) = (pat a0).val + 1 := if_neg (by omega)
      have eJ : (if (pat a2).val < (pat a0).val then (1 : ℕ) else 0) = 1 :=
        if_pos hc2
      rw [hchi ρ₁ k hρ₁v hρ₁w, hchi ρ₃ (pat a0).val hρ₃v hρ₃w,
        eφk a0, eφk a1, eφk a2, ek2, ek0,
        hmid (pat a0).val a1 a0, hmid (pat a0).val a2 a0,
        eφ2, eφ0, eJ,
        if_neg (show ¬ (pat a0).val < (pat a2).val by omega),
        if_pos (show (pat a0).val < (pat a0).val + 1 by omega)]
      apply hflip
      omega
  · obtain ⟨a0, ha0⟩ := h0
    obtain ⟨a2, ha2⟩ := h2
    obtain ⟨a3, ha3⟩ := h3
    have hg0 : posOfIdx hn idx a0 = posTail hn idx 0 (by omega) := by
      apply hidxeq a0 0 (by omega)
      have hlt := (idx a0).2
      omega
    have hg2 : posOfIdx hn idx a2 = posTail hn idx 2 (by omega) := by
      apply hidxeq a2 2 (by omega)
      have hlt := (idx a2).2
      omega
    have hg3 : posOfIdx hn idx a3 = posTail hn idx 3 (by omega) := by
      apply hidxeq a3 3 (by omega)
      have hlt := (idx a3).2
      omega
    have hchi : ∀ (ρ : Equiv.Perm (Fin (tailCard hn idx))) (s : ℕ),
        (∀ a : Fin k, (ρ (posOfIdx hn idx a)).val =
          if (pat a).val < s then (pat a).val else (pat a).val + 1) →
        (ρ (posTail hn idx 1 (by omega))).val = s →
        chiR (posTail hn idx 0 (by omega)) (posTail hn idx 1 (by omega))
            (posTail hn idx 2 (by omega)) (posTail hn idx 3 (by omega)) ρ =
          (-1 : ℚ) ^ ((if (if (pat a3).val < s then (pat a3).val else (pat a3).val + 1) <
              (if (pat a2).val < s then (pat a2).val else (pat a2).val + 1) then 1 else 0) +
            ((if s < (if (pat a0).val < s then (pat a0).val else (pat a0).val + 1) then 1 else 0) +
              (if (if (pat a2).val < s then (pat a2).val else (pat a2).val + 1) <
                (if (pat a0).val < s then (pat a0).val else (pat a0).val + 1) then 1 else 0) +
              (if (if (pat a3).val < s then (pat a3).val else (pat a3).val + 1) <
                (if (pat a0).val < s then (pat a0).val else (pat a0).val + 1) then 1 else 0))) := by
      intro ρ s hv hw
      unfold chiR
      have ec : ∀ x y : Fin (tailCard hn idx),
          (if ρ x < ρ y then (1 : ℕ) else 0) =
            (if (ρ x).val < (ρ y).val then 1 else 0) := by
        intro x y
        by_cases hh : ρ x < ρ y
        · rw [if_pos hh, if_pos (Fin.lt_def.mp hh)]
        · rw [if_neg hh, if_neg (fun hv2 => hh (Fin.lt_def.mpr hv2))]
      have e0 : (ρ (posTail hn idx 0 (by omega))).val = (ρ (posOfIdx hn idx a0)).val := by
        rw [hg0]
      have e2 : (ρ (posTail hn idx 2 (by omega))).val = (ρ (posOfIdx hn idx a2)).val := by
        rw [hg2]
      have e3 : (ρ (posTail hn idx 3 (by omega))).val = (ρ (posOfIdx hn idx a3)).val := by
        rw [hg3]
      rw [ec, ec, ec, ec, e0, e2, e3, hv a0, hv a2, hv a3, hw]
    obtain ⟨ρ₁, hρ₁v, hρ₁w, hm₁⟩ := embVal 1 (by omega) h1 k (le_refl k)
    obtain ⟨ρ₂, hρ₂v, hρ₂w, hm₂⟩ := embVal 1 (by omega) h1 (pat a0).val
      (Nat.le_of_lt (pat a0).2)
    refine ⟨ρ₁, ρ₂, hm₁, hm₂, ?_⟩
    have ek0 : (if k < (pat a0).val then (1 : ℕ) else 0) = 0 :=
      if_neg (by have hlt := (pat a0).2; omega)
    have eφ0 : (if (pat a0).val < (pat a0).val then (pat a0).val
        else (pat a0).val + 1) = (pat a0).val + 1 := if_neg (by omega)
    rw [hchi ρ₁ k hρ₁v hρ₁w, hchi ρ₂ (pat a0).val hρ₂v hρ₂w,
      eφk a0, eφk a2, eφk a3, ek0,
      hmid (pat a0).val a3 a2, hmid (pat a0).val a2 a0, hmid (pat a0).val a3 a0,
      eφ0, if_pos (show (pat a0).val < (pat a0).val + 1 by omega)]
    apply hflip
    omega

open Classical in
theorem card_matchesR_div {n k : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (h : StrictMono idx) :
    ((Finset.univ.filter (fun ρ => MatchesR pat ρ (posOfIdx hn idx))).card : ℚ) =
      ((tailCard hn idx).factorial : ℚ) / (k.factorial : ℚ) := by
  classical
  have hginj := posOfIdx_injective hn idx h
  set ιe : Fin k ↪ Fin (tailCard hn idx) := ⟨posOfIdx hn idx, hginj⟩ with hιdef
  have hιe : ∀ a : Fin k, ιe a = posOfIdx hn idx a := fun a => rfl
  have hterm : ∀ ρ : Equiv.Perm (Fin (tailCard hn idx)),
      (if MatchesR pat ρ (posOfIdx hn idx) then (1 : ℚ) else 0) =
        (fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)
          (stdPerm ιe ρ) := by
    intro ρ
    show (if MatchesR pat ρ (posOfIdx hn idx) then (1 : ℚ) else 0) =
      (if stdPerm ιe ρ = pat then (1 : ℚ) else 0)
    by_cases hm : MatchesR pat ρ (posOfIdx hn idx)
    · have hτ : stdPerm ιe ρ = pat := by
        apply Equiv.Perm.ext
        intro x
        apply Fin.ext
        have e1 : (stdPerm ιe ρ x).val =
            (Finset.univ.filter (fun b => ρ (posOfIdx hn idx b) <
              ρ (posOfIdx hn idx x))).card := rfl
        have e2 : (pat x).val =
            (Finset.univ.filter (fun b => pat b < pat x)).card :=
          perm_apply_val_eq_card_filter pat x
        rw [e1, e2]
        apply Finset.card_bij (fun b _ => b)
        · intro b hb
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨Finset.mem_univ b, (hm b x).mp hb.2⟩
        · intro b1 _ b2 _ hbb
          exact hbb
        · intro y hy
          rw [Finset.mem_filter] at hy
          refine ⟨y, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ y, (hm y x).mpr hy.2⟩
      rw [if_pos hm, if_pos hτ]
    · have hτ : stdPerm ιe ρ ≠ pat := by
        intro hτ
        apply hm
        intro a b
        have hlt := stdPerm_lt_iff ιe ρ a b
        rw [hιe a, hιe b] at hlt
        have haa : stdPerm ιe ρ a = pat a := by rw [hτ]
        have hbb : stdPerm ιe ρ b = pat b := by rw [hτ]
        rw [haa, hbb] at hlt
        exact hlt.symm
      rw [if_neg hm, if_neg hτ]
  have hsumρ : (∑ ρ : Equiv.Perm (Fin (tailCard hn idx)),
        if MatchesR pat ρ (posOfIdx hn idx) then (1 : ℚ) else 0) =
      ((tailCard hn idx).factorial : ℚ) / (k.factorial : ℚ) := by
    rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ),
      sum_perm_eq_mul_sum_perm ιe
        (fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)]
    have hsumτ : (∑ τ : Equiv.Perm (Fin k),
        if τ = pat then (1 : ℚ) else 0) = 1 := by
      have hsingle := Finset.sum_eq_single pat
        (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
        (f := fun τ : Equiv.Perm (Fin k) => if τ = pat then (1 : ℚ) else 0)
        (by
          intro τ _ hne
          exact if_neg hne)
        (by intro hmem; simp at hmem)
      rw [hsingle, if_pos rfl]
    rw [hsumτ, mul_one]
  have hcardcast : ((Finset.univ.filter
        (fun ρ => MatchesR pat ρ (posOfIdx hn idx))).card : ℚ) =
      ∑ ρ : Equiv.Perm (Fin (tailCard hn idx)),
        if MatchesR pat ρ (posOfIdx hn idx) then (1 : ℚ) else 0 :=
    Finset.natCast_card_filter _ _
  rw [hcardcast, hsumρ]

theorem abs_tailCoeff_lt {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n)
    (h : StrictMono idx)
    (ht : (UsesTail idx 0 ∧ UsesTail idx 1 ∧ UsesTail idx 2 ∧ ¬ UsesTail idx 3) ∨
      (UsesTail idx 0 ∧ ¬ UsesTail idx 1 ∧ UsesTail idx 2 ∧ UsesTail idx 3)) :
    |tailCoeff hn pat idx| < 1 / (k.factorial : ℚ) := by
  classical
  obtain ⟨ρ₁, ρ₂, hm₁, hm₂, hopp⟩ := exists_opposite_pair hn pat idx h ht
  have hlt1 := abs_sum_summandR_lt hn pat idx ρ₁ ρ₂ hm₁ hm₂ hopp
  have hcard := card_matchesR_div hn pat idx h
  rw [hcard] at hlt1
  rw [tailCoeff_eq_div_sum hn pat idx]
  have hrpos : (0 : ℚ) < ((tailCard hn idx).factorial : ℚ) := by
    have hpos : 0 < (tailCard hn idx).factorial := Nat.factorial_pos _
    exact_mod_cast hpos
  have hrne : ((tailCard hn idx).factorial : ℚ) ≠ 0 := hrpos.ne'
  have habs : |(∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ) /
      ((tailCard hn idx).factorial : ℚ)| =
      |(∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ)| /
        ((tailCard hn idx).factorial : ℚ) := by
    rw [abs_div, abs_of_pos hrpos]
  rw [habs]
  have hlt2 : |(∑ ρ : Equiv.Perm (Fin (tailCard hn idx)), summandR hn pat idx ρ)| /
        ((tailCard hn idx).factorial : ℚ) <
      (((tailCard hn idx).factorial : ℚ) / (k.factorial : ℚ)) /
        ((tailCard hn idx).factorial : ℚ) :=
    div_lt_div_of_pos_right hlt1 hrpos
  have heq : (((tailCard hn idx).factorial : ℚ) / (k.factorial : ℚ)) /
      ((tailCard hn idx).factorial : ℚ) = 1 / (k.factorial : ℚ) := by
    rw [div_div, mul_comm ((k.factorial : ℚ)) (((tailCard hn idx).factorial : ℚ)),
      ← div_div, div_self hrne]
  rw [heq] at hlt2
  exact hlt2

end LehmerHomomesy
