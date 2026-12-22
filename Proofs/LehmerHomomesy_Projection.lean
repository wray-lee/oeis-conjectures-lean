import Proofs.LehmerHomomesy_Orbit
import Mathlib.Tactic.LinearCombination

/-!
Equivariant suffix projection and one-step prefix insertion (`insertFirst`)
for `r221-lehmer-homomesy` (Elder et al. 2024, Problem 4.36).

Instead of high-order powerset sums, every fiber over `projPerm` is decomposed
inductively one step at a time via `insertFirst : Fin (n + 1) × Perm (Fin n) ≃
Perm (Fin (n + 1))`, which prepends `x` at index `0` and shifts all suffix values
by `x.succAbove`. This yields crisp one-step recurrences for all `k = 2, 3, 4`
pattern families.
-/

namespace LehmerHomomesy

/-- Dropping the first `n - m` Lehmer coordinates commutes with digitwise `+1`
rotation. -/
theorem projCode_rotate {m n : ℕ} (h : m ≤ n) (c : LehmerCode n) :
    projCode h (lehmerRotateCode c) = lehmerRotateCode (projCode h c) := by
  funext j
  have hj : j.1 < m := j.2
  have hidx : (n - m) + j.1 < n := by omega
  set i : Fin n := ⟨(n - m) + j.1, hidx⟩ with hidef
  have hmi : m - j.1 = n - i.1 := by simp only [hidef]; omega
  apply Fin.ext
  have h1 : (projCode h (lehmerRotateCode c) j).1 = (lehmerRotateCode c i).1 := rfl
  have h2 : (lehmerRotateCode c i).1 = ((c i).1 + 1) % (n - i.1) := by
    have := lehmerRotateCode_pow_apply 1 c i
    simpa only [pow_one] using this
  have h3 : (lehmerRotateCode (projCode h c) j).1 = ((projCode h c j).1 + 1) % (m - j.1) := by
    have := lehmerRotateCode_pow_apply 1 (projCode h c) j
    simpa only [pow_one] using this
  have h4 : (projCode h c j).1 = (c i).1 := rfl
  rw [h1, h2, h3, h4, hmi]

/-- Equivariance of the suffix projection with respect to Lehmer code rotation. -/
theorem projPerm_lehmerRot {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    projPerm h (lehmerRot σ) = lehmerRot (projPerm h σ) := by
  apply (lehmerEquiv m).injective
  simp only [projPerm, lehmerRot, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact projCode_rotate h (lehmerEquiv n σ)

/-- Iterated equivariance: `projPerm h ((lehmerRot ^ k) σ) = (lehmerRot ^ k) (projPerm h σ)`. -/
theorem projPerm_lehmerRot_pow {m n : ℕ} (h : m ≤ n) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    projPerm h ((lehmerRot ^ k) σ) = (lehmerRot ^ k) (projPerm h σ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    simp only [Equiv.Perm.mul_apply, projPerm_lehmerRot, ih]

/-- Transitivity of `projCode`. -/
theorem projCode_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (c : LehmerCode n) :
    projCode hkm (projCode hmn c) = projCode (le_trans hkm hmn) c := by
  funext j
  apply Fin.ext
  change (c ⟨(n - m) + ((m - k) + j.1), _⟩).1 = (c ⟨(n - k) + j.1, _⟩).1
  have hidx : (⟨(n - m) + ((m - k) + j.1), by have := j.2; omega⟩ : Fin n) =
      ⟨(n - k) + j.1, by have := j.2; omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx]

/-- Transitivity of `projPerm`. -/
theorem projPerm_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    projPerm hkm (projPerm hmn σ) = projPerm (le_trans hkm hmn) σ := by
  apply (lehmerEquiv k).injective
  simp only [projPerm, Equiv.apply_symm_apply]
  exact projCode_trans hkm hmn (lehmerEquiv n σ)

/-- Identity projection `projPerm le_rfl σ = σ`. -/
theorem projPerm_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    projPerm (le_refl n) σ = σ := by
  apply (lehmerEquiv n).injective
  simp only [projPerm, Equiv.apply_symm_apply]
  funext j
  apply Fin.ext
  change (lehmerEquiv n σ ⟨(n - n) + j.1, _⟩).1 = (lehmerEquiv n σ j).1
  have hidx : (⟨(n - n) + j.1, by have := j.2; omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp only; omega)
  rw [hidx]

/-- Prepending a first value `x : Fin (n + 1)` to a permutation `τ : Perm (Fin n)`:
`insertFirst x τ 0 = x` and `insertFirst x τ (j.succ) = x.succAbove (τ j)`. -/
noncomputable def insertFirst {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases x (fun j => x.succAbove (τ j))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at hab
      exact absurd hab.symm (Fin.succAbove_ne x (τ b'))
    · simp only [Fin.cases_zero, Fin.cases_succ] at hab
      exact absurd hab (Fin.succAbove_ne x (τ a'))
    · simp only [Fin.cases_succ] at hab
      exact congrArg Fin.succ (τ.injective (Fin.succAbove_right_injective hab)))

@[simp]
theorem insertFirst_zero {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertFirst x τ 0 = x := rfl

@[simp]
theorem insertFirst_succ {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    insertFirst x τ j.succ = x.succAbove (τ j) := rfl

/-- `insertFirst` is a bijection `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))`. -/
noncomputable def insertFirstEquiv (n : ℕ) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun p => insertFirst p.1 p.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro ⟨x₁, τ₁⟩ ⟨x₂, τ₂⟩ h
      have hx : x₁ = x₂ := by
        have h0 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0) h
        simpa only [insertFirst_zero] using h0
      subst hx
      have hτ : τ₁ = τ₂ := by
        ext j
        have hj := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ j.succ) h
        simp only [insertFirst_succ] at hj
        exact congrArg Fin.val (Fin.succAbove_right_injective hj)
      rw [hτ]
    · simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ])

@[simp]
theorem insertFirstEquiv_apply {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertFirstEquiv n (x, τ) = insertFirst x τ := rfl

/-- The leading Lehmer digit of `insertFirst x τ` is `x.1`. -/
theorem lehmerCodeOf_insertFirst_zero {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (lehmerCodeOf (insertFirst x τ) 0).1 = x.1 := by
  show ((Finset.univ : Finset (Fin (n + 1))).filter fun j =>
      (0 : Fin (n + 1)) < j ∧ insertFirst x τ j < insertFirst x τ 0).card = x.1
  have hbij : ((Finset.univ : Finset (Fin (n + 1))).filter fun j =>
        (0 : Fin (n + 1)) < j ∧ insertFirst x τ j < insertFirst x τ 0).card =
      ((Finset.univ : Finset (Fin n)).filter fun k => x.succAbove (τ k) < x).card := by
    apply Finset.card_bij (fun j hj => j.pred (ne_of_gt (Finset.mem_filter.mp hj).2.1))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hs : (j.pred (ne_of_gt hj.1)).succ = j := Fin.succ_pred j _
      rw [← insertFirst_succ, hs]
      exact hj.2
    · intro a ha b hb hab
      have ha' := Fin.succ_pred a (ne_of_gt (Finset.mem_filter.mp ha).2.1)
      have hb' := Fin.succ_pred b (ne_of_gt (Finset.mem_filter.mp hb).2.1)
      rw [← ha', ← hb', hab]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k.succ, ?_, Fin.pred_succ k⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos k,
        by simpa only [insertFirst_succ, insertFirst_zero] using hk⟩
  rw [hbij]
  have hbij2 : ((Finset.univ : Finset (Fin n)).filter fun k => x.succAbove (τ k) < x).card =
      ((Finset.univ : Finset (Fin n)).filter fun v => v.castSucc < x).card := by
    apply Finset.card_bij (fun k _ => τ k)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (Fin.succAbove_lt_iff_castSucc_lt x (τ k)).mp hk
    · intro a _ b _ hab
      exact τ.injective hab
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨τ.symm v, ?_, τ.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact (Fin.succAbove_lt_iff_castSucc_lt x v).mpr hv
  rw [hbij2]
  have hbij3 : ((Finset.univ : Finset (Fin n)).filter fun v => v.castSucc < x).card =
      (Finset.Iio x).card := by
    apply Finset.card_bij (fun v _ => v.castSucc)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_Iio.mpr hv
    · intro a _ b _ hab
      exact Fin.castSucc_injective n hab
    · intro y hy
      have hlt : y < x := Finset.mem_Iio.mp hy
      have hylt : y.1 < n := by have := x.2; omega
      refine ⟨⟨y.1, hylt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
  rw [hbij3, Fin.card_Iio]

/-- The suffix Lehmer digits of `insertFirst x τ` equal those of `τ`. -/
theorem lehmerCodeOf_insertFirst_succ {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (i : Fin n) :
    (lehmerCodeOf (insertFirst x τ) i.succ).1 = (lehmerCodeOf τ i).1 := by
  show ((Finset.univ : Finset (Fin (n + 1))).filter fun j =>
      i.succ < j ∧ insertFirst x τ j < insertFirst x τ i.succ).card =
    ((Finset.univ : Finset (Fin n)).filter fun k => i < k ∧ τ k < τ i).card
  apply Finset.card_bij (fun j hj => j.pred (ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_filter.mp hj).2.1)))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj.1)
    have hs : (j.pred hj0).succ = j := Fin.succ_pred j hj0
    have hlt1 : i < j.pred hj0 := by
      rw [← Fin.succ_lt_succ_iff, hs]
      exact hj.1
    have hlt2 : τ (j.pred hj0) < τ i := by
      have h2 := hj.2
      rw [← hs, insertFirst_succ, insertFirst_succ] at h2
      exact (Fin.strictMono_succAbove x).lt_iff_lt.mp h2
    exact ⟨hlt1, hlt2⟩
  · intro a ha b hb hab
    have ha' := Fin.succ_pred a (ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_filter.mp ha).2.1))
    have hb' := Fin.succ_pred b (ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_filter.mp hb).2.1))
    rw [← ha', ← hb', hab]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k.succ, ?_, Fin.pred_succ k⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr hk.1,
      by simpa only [insertFirst_succ] using (Fin.strictMono_succAbove x) hk.2⟩

/-- One-step suffix projection recovers `τ` from `insertFirst x τ`. -/
@[simp]
theorem projPerm_insertFirst {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    projPerm (Nat.le_succ n) (insertFirst x τ) = τ := by
  apply (lehmerEquiv n).injective
  simp only [lehmerEquiv_apply, lehmerCodeOf_projPerm]
  funext j
  apply Fin.ext
  have h1 : (projCode (Nat.le_succ n) (lehmerCodeOf (insertFirst x τ)) j).1 =
      (lehmerCodeOf (insertFirst x τ) ⟨(n + 1 - n) + j.1, by have := j.2; omega⟩).1 := rfl
  rw [h1]
  have hidx : (⟨(n + 1 - n) + j.1, by have := j.2; omega⟩ : Fin (n + 1)) = j.succ :=
    Fin.ext (by simp [Fin.val_succ]; omega)
  rw [hidx, lehmerCodeOf_insertFirst_succ]

/-- The suffix of `σ` has the exact same relative order as `projPerm h σ`. -/
theorem projPerm_eq_stdSuffix {m n : ℕ} (h : m ≤ n) :
    ∀ (σ : Equiv.Perm (Fin n)) (a b : Fin m),
      projPerm h σ a < projPerm h σ b ↔
        σ ⟨(n - m) + a.1, by have := a.2; omega⟩ < σ ⟨(n - m) + b.1, by have := b.2; omega⟩ := by
  induction n with
  | zero =>
    intro σ a b
    have hm : m = 0 := by omega
    subst hm
    exact a.elim0
  | succ n ih =>
    intro σ a b
    by_cases heq : m = n + 1
    · subst heq
      rw [projPerm_refl]
      have ha : (⟨(n + 1 - (n + 1)) + a.1, by have := a.2; omega⟩ : Fin (n + 1)) = a :=
        Fin.ext (by dsimp only; omega)
      have hb : (⟨(n + 1 - (n + 1)) + b.1, by have := b.2; omega⟩ : Fin (n + 1)) = b :=
        Fin.ext (by dsimp only; omega)
      rw [ha, hb]
    · have hmn : m ≤ n := by omega
      obtain ⟨⟨x, τ⟩, hσ⟩ := (insertFirstEquiv n).surjective σ
      simp only [insertFirstEquiv_apply] at hσ
      subst hσ
      have hproj : projPerm h (insertFirst x τ) = projPerm hmn τ := by
        rw [← projPerm_trans hmn (Nat.le_succ n), projPerm_insertFirst]
      rw [hproj, ih hmn τ a b]
      have ha : (⟨(n + 1 - m) + a.1, by have := a.2; omega⟩ : Fin (n + 1)) =
          (⟨(n - m) + a.1, by have := a.2; omega⟩ : Fin n).succ :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      have hb : (⟨(n + 1 - m) + b.1, by have := b.2; omega⟩ : Fin (n + 1)) =
          (⟨(n - m) + b.1, by have := b.2; omega⟩ : Fin n).succ :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      rw [ha, hb, insertFirst_succ, insertFirst_succ]
      exact ((Fin.strictMono_succAbove x).lt_iff_lt).symm

/-- Preimage finset of a subset `S ⊆ S_m` under the suffix projection `S_n → S_m`. -/
noncomputable def projPreimage {m n : ℕ} (h : m ≤ n) (S : Finset (Equiv.Perm (Fin m))) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => projPerm h σ ∈ S

/-- One-step fiber sum decomposition: summing `f` over `projPreimage (m ≤ n + 1) S`
factors as summing `f (insertFirst x τ)` over `τ ∈ projPreimage (m ≤ n) S` and
`x : Fin (n + 1)`. -/
theorem sum_projPreimage_succ {m n : ℕ} (h : m ≤ n) (S : Finset (Equiv.Perm (Fin m)))
    (f : Equiv.Perm (Fin (n + 1)) → ℤ) :
    (∑ σ ∈ projPreimage (Nat.le_succ_of_le h) S, f σ) =
      ∑ τ ∈ projPreimage h S, ∑ x : Fin (n + 1), f (insertFirst x τ) := by
  classical
  unfold projPreimage
  rw [Finset.sum_filter, ← Equiv.sum_comp (insertFirstEquiv n), Fintype.sum_prod_type_right,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ _
  have hmem : ∀ x : Fin (n + 1),
      projPerm (Nat.le_succ_of_le h) (insertFirst x τ) = projPerm h τ := by
    intro x
    rw [← projPerm_trans h (Nat.le_succ n), projPerm_insertFirst]
  by_cases hτ : projPerm h τ ∈ S
  · rw [if_pos hτ]
    apply Finset.sum_congr rfl
    intro x _
    simp only [insertFirstEquiv_apply, hmem x, if_pos hτ]
  · rw [if_neg hτ]
    apply Finset.sum_eq_zero
    intro x _
    simp only [insertFirstEquiv_apply, hmem x, if_neg hτ]

/-- Cardinality of a preimage under `projPerm`: multiplies by `n + 1` at each step. -/
theorem card_projPreimage_succ {m n : ℕ} (h : m ≤ n) (S : Finset (Equiv.Perm (Fin m))) :
    ((projPreimage (Nat.le_succ_of_le h) S).card : ℤ) =
      (n + 1 : ℤ) * ((projPreimage h S).card : ℤ) := by
  have h1 := sum_projPreimage_succ h S (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
  rw [h1, mul_comm]
  push_cast
  rfl

/-- At `n = m`, `projPreimage le_rfl S = S`. -/
theorem projPreimage_refl {m : ℕ} (S : Finset (Equiv.Perm (Fin m))) :
    projPreimage (le_refl m) S = S := by
  ext σ
  simp [projPreimage, projPerm_refl]

/-- Fiber cardinality of a single permutation `τ ∈ S_m` under `projPerm h : S_n → S_m`. -/
theorem card_projPreimage_mul_factorial {m n : ℕ} (h : m ≤ n)
    (S : Finset (Equiv.Perm (Fin m))) :
    ((projPreimage h S).card : ℤ) * (m.factorial : ℤ) =
      (n.factorial : ℤ) * (S.card : ℤ) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    simp [projPreimage_refl]
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq
      simp [projPreimage_refl, mul_comm]
    · have hmn : m ≤ n := by omega
      have hstep := card_projPreimage_succ hmn S
      have hih := ih hmn
      rw [show (Nat.le_succ_of_le hmn) = h from rfl] at hstep
      rw [hstep, Nat.factorial_succ]
      push_cast
      linear_combination (n + 1 : ℤ) * hih

/-- Equivariant Suffix-Projection Theorem: if `f : Perm (Fin n) → ℤ` is
homomesic under Lehmer code rotation on `S_n`, then for any `τ₁, τ₂ ∈ S_m`
(`m ≤ n`), the sum of `f` over `projPreimage h (orbitFinset τ₁)` equals its
sum over `projPreimage h (orbitFinset τ₂)`. -/
theorem homomesic_preimage_sum_eq {m n : ℕ} (h : m ≤ n)
    (f : Equiv.Perm (Fin n) → ℤ) (hf : IsHomomesicZ f)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (∑ σ ∈ projPreimage h (orbitFinset τ₁), f σ) =
      ∑ σ ∈ projPreimage h (orbitFinset τ₂), f σ := by
  classical
  have hconst := (isHomomesicZ_iff_sum_eq f).mp hf
  have hsum_orb : ∀ τ : Equiv.Perm (Fin m),
      (orbitPeriod n : ℤ) * (∑ σ ∈ projPreimage h (orbitFinset τ), f σ) =
        ((projPreimage h (orbitFinset τ)).card : ℤ) *
          (∑ k ∈ Finset.range (orbitPeriod n), f ((lehmerRot ^ k) (1 : Equiv.Perm (Fin n)))) := by
    intro τ
    have hrot_mem : ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)),
        σ ∈ projPreimage h (orbitFinset τ) ↔
          (lehmerRot ^ k) σ ∈ projPreimage h (orbitFinset τ) := by
      intro k σ
      simp only [projPreimage, Finset.mem_filter, Finset.mem_univ, true_and,
        projPerm_lehmerRot_pow, orbitFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, _, hj⟩
        refine ⟨(k + j) % orbitPeriod m, Nat.mod_lt _ (orbitPeriod_pos m), ?_⟩
        have hmod : (lehmerRot ^ ((k + j) % orbitPeriod m)) τ = (lehmerRot ^ (k + j)) τ := by
          have hdiv := Nat.div_add_mod (k + j) (orbitPeriod m)
          conv_rhs => rw [← hdiv, pow_add, pow_mul, lehmerRot_pow_orbitPeriod, one_pow, one_mul]
        rw [hmod, pow_add, Equiv.Perm.mul_apply, hj]
      · rintro ⟨j, _, hj⟩
        have hinv : (lehmerRot ^ (orbitPeriod m - k % orbitPeriod m)) ((lehmerRot ^ k) (projPerm h σ)) =
            projPerm h σ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have hdiv := Nat.div_add_mod k (orbitPeriod m)
          have hle : k % orbitPeriod m ≤ orbitPeriod m := le_of_lt (Nat.mod_lt _ (orbitPeriod_pos m))
          have heq : orbitPeriod m - k % orbitPeriod m + k =
              orbitPeriod m * (k / orbitPeriod m + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          rw [heq, pow_mul, lehmerRot_pow_orbitPeriod, one_pow, Equiv.Perm.one_apply]
        refine ⟨((orbitPeriod m - k % orbitPeriod m) + j) % orbitPeriod m,
          Nat.mod_lt _ (orbitPeriod_pos m), ?_⟩
        have hmod : (lehmerRot ^ (((orbitPeriod m - k % orbitPeriod m) + j) % orbitPeriod m)) τ =
            (lehmerRot ^ ((orbitPeriod m - k % orbitPeriod m) + j)) τ := by
          have hdiv := Nat.div_add_mod ((orbitPeriod m - k % orbitPeriod m) + j) (orbitPeriod m)
          conv_rhs => rw [← hdiv, pow_add, pow_mul, lehmerRot_pow_orbitPeriod, one_pow, one_mul]
        rw [hmod, pow_add, Equiv.Perm.mul_apply, hj, hinv]
    have hstep : ∀ k : ℕ,
        (∑ σ ∈ projPreimage h (orbitFinset τ), f ((lehmerRot ^ k) σ)) =
          ∑ σ ∈ projPreimage h (orbitFinset τ), f σ := by
      intro k
      apply Finset.sum_bij (fun σ _ => (lehmerRot ^ k) σ)
      · intro σ hσ; exact (hrot_mem k σ).mp hσ
      · intro a _ b _ hab; exact (lehmerRot ^ k).injective hab
      · intro y hy
        refine ⟨((lehmerRot ^ k)⁻¹) y, ?_, by simp⟩
        rw [hrot_mem k]
        simpa using hy
      · intro σ _; rfl
    have hdouble : (orbitPeriod n : ℤ) * (∑ σ ∈ projPreimage h (orbitFinset τ), f σ) =
        ∑ σ ∈ projPreimage h (orbitFinset τ), ∑ k ∈ Finset.range (orbitPeriod n),
          f ((lehmerRot ^ k) σ) := by
      rw [Finset.sum_comm]
      have h1 : (∑ k ∈ Finset.range (orbitPeriod n),
          ∑ σ ∈ projPreimage h (orbitFinset τ), f ((lehmerRot ^ k) σ)) =
          ∑ _k ∈ Finset.range (orbitPeriod n), ∑ σ ∈ projPreimage h (orbitFinset τ), f σ :=
        Finset.sum_congr rfl (fun k _ => hstep k)
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hdouble]
    have h2 : (∑ σ ∈ projPreimage h (orbitFinset τ),
        ∑ k ∈ Finset.range (orbitPeriod n), f ((lehmerRot ^ k) σ)) =
        ∑ _σ ∈ projPreimage h (orbitFinset τ),
          ∑ k ∈ Finset.range (orbitPeriod n), f ((lehmerRot ^ k) (1 : Equiv.Perm (Fin n))) :=
      Finset.sum_congr rfl (fun σ _ => hconst σ 1)
    rw [h2, Finset.sum_const, nsmul_eq_mul]
  have hcard1 := card_projPreimage_mul_factorial h (orbitFinset τ₁)
  have hcard2 := card_projPreimage_mul_factorial h (orbitFinset τ₂)
  rw [orbitFinset_card τ₁] at hcard1
  rw [orbitFinset_card τ₂] at hcard2
  have hmpos : (0 : ℤ) < (m.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos m
  have hcard_eq : ((projPreimage h (orbitFinset τ₁)).card : ℤ) =
      ((projPreimage h (orbitFinset τ₂)).card : ℤ) := by
    have : ((projPreimage h (orbitFinset τ₁)).card : ℤ) * (m.factorial : ℤ) =
        ((projPreimage h (orbitFinset τ₂)).card : ℤ) * (m.factorial : ℤ) := by
      rw [hcard1, hcard2]
    exact mul_right_cancel₀ (ne_of_gt hmpos) this
  have h1 := hsum_orb τ₁
  have h2 := hsum_orb τ₂
  rw [hcard_eq] at h1
  have hPpos : (0 : ℤ) < (orbitPeriod n : ℤ) := by exact_mod_cast orbitPeriod_pos n
  exact mul_left_cancel₀ (ne_of_gt hPpos) (h1.trans h2.symm)

/-- The one-step sum of `lastEntry` over all `x : Fin (n + 1)` scales by `n + 2`. -/
theorem sum_insertFirst_lastEntry {n : ℕ} (hn : 0 < n) (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1), (lastEntry (Nat.succ_pos n) (insertFirst x τ) : ℤ)) =
      (n + 2 : ℤ) * (lastEntry hn τ : ℤ) := by
  set v : Fin n := τ ⟨n - 1, by omega⟩ with hvdef
  have hpt : ∀ x : Fin (n + 1),
      (lastEntry (Nat.succ_pos n) (insertFirst x τ) : ℤ) =
        ((v.1 + 1 : ℕ) : ℤ) + (if x ≤ v.castSucc then 1 else 0) := by
    intro x
    have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.zero_lt_one⟩ : Fin (n + 1)) =
        (⟨n - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp [Fin.val_succ]; omega)
    unfold lastEntry
    rw [hlast, insertFirst_succ]
    by_cases hle : x ≤ v.castSucc
    · rw [if_pos hle, Fin.succAbove_of_le_castSucc x v hle]
      simp [Fin.val_succ]
    · rw [if_neg hle, Fin.succAbove_of_castSucc_lt x v (lt_of_not_ge hle)]
      simp [Fin.val_castSucc]
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcnt : (∑ x : Fin (n + 1), if x ≤ v.castSucc then (1 : ℤ) else 0) =
      ((v.1 + 1 : ℕ) : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hIic : (Finset.univ.filter fun x : Fin (n + 1) => x ≤ v.castSucc) =
        Finset.Iic v.castSucc := by
      ext x; simp [Finset.mem_Iic]
    rw [hIic, Fin.card_Iic, Fin.val_castSucc]
  rw [hcnt]
  unfold lastEntry
  rw [← hvdef]
  push_cast
  ring

/-- The one-step sum of `occFirstLtLast` over all `x : Fin (n + 1)` equals
`lastEntry hn τ`. -/
theorem sum_insertFirst_occFirstLtLast {n : ℕ} (hn : 0 < n) (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1), (occFirstLtLast (by omega) (insertFirst x τ) : ℤ)) =
      (lastEntry hn τ : ℤ) := by
  set v : Fin n := τ ⟨n - 1, by omega⟩ with hvdef
  have hpt : ∀ x : Fin (n + 1),
      (occFirstLtLast (by omega) (insertFirst x τ) : ℤ) =
        if x ≤ v.castSucc then 1 else 0 := by
    intro x
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) =
        (⟨n - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp [Fin.val_succ]; omega)
    have hzero : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    unfold occFirstLtLast
    simp only [hzero, hlast, insertFirst_zero, insertFirst_succ, Fin.lt_succAbove_iff_le_castSucc]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hIic : (Finset.univ.filter fun x : Fin (n + 1) => x ≤ v.castSucc) =
      Finset.Iic v.castSucc := by
    ext x; simp [Finset.mem_Iic]
  rw [hIic, Fin.card_Iic, Fin.val_castSucc]
  unfold lastEntry
  rw [← hvdef]

/-- General `(n + 1)/(m + 1)` scaling for `lastEntry` across `projPreimage`:
`(m + 1) * ∑_{σ ∈ U_n(S)} lastEntry σ = (n + 1) * (n!/m!) * ∑_{τ ∈ S} lastEntry τ`.
Here stated in factorial-cleared form by induction on `n ≥ m`. -/
theorem sum_projPreimage_lastEntry {m n : ℕ} (hm : 0 < m) (h : m ≤ n)
    (S : Finset (Equiv.Perm (Fin m))) :
    ((m + 1 : ℤ) * (m.factorial : ℤ)) *
        (∑ σ ∈ projPreimage h S, (lastEntry (lt_of_lt_of_le hm h) σ : ℤ)) =
      ((n + 1 : ℤ) * (n.factorial : ℤ)) *
        (∑ τ ∈ S, (lastEntry hm τ : ℤ)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq
      simp [projPreimage_refl]
    · have hmn : m ≤ n := by omega
      have hn : 0 < n := lt_of_lt_of_le hm hmn
      have hstep := sum_projPreimage_succ hmn S (fun σ => (lastEntry (Nat.succ_pos n) σ : ℤ))
      rw [show (Nat.le_succ_of_le hmn) = h from rfl] at hstep
      have hrew : (∑ τ ∈ projPreimage hmn S,
          ∑ x : Fin (n + 1), (lastEntry (Nat.succ_pos n) (insertFirst x τ) : ℤ)) =
          (n + 2 : ℤ) * ∑ τ ∈ projPreimage hmn S, (lastEntry hn τ : ℤ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun τ _ => sum_insertFirst_lastEntry hn τ)
      rw [hstep, hrew]
      have hih := ih hmn
      rw [Nat.factorial_succ]
      push_cast
      linear_combination (n + 2 : ℤ) * hih

/-- Exact `1/(m + 1)` scaling for `occFirstLtLast` on `projPreimage` for `n > m ≥ 1`:
`(m + 1) * m! * ∑_{σ ∈ U_n(S)} occFirstLtLast σ = n! * ∑_{τ ∈ S} lastEntry τ`. -/
theorem sum_projPreimage_occFirstLtLast {m n : ℕ} (hm : 0 < m) (h : m < n)
    (S : Finset (Equiv.Perm (Fin m))) :
    ((m + 1 : ℤ) * (m.factorial : ℤ)) *
        (∑ σ ∈ projPreimage (le_of_lt h) S, (occFirstLtLast (by omega) σ : ℤ)) =
      (n.factorial : ℤ) * (∑ τ ∈ S, (lastEntry hm τ : ℤ)) := by
  cases n with
  | zero => omega
  | succ n =>
    have hmn : m ≤ n := by omega
    have hn : 0 < n := lt_of_lt_of_le hm hmn
    have hstep := sum_projPreimage_succ hmn S (fun σ => (occFirstLtLast (by omega) σ : ℤ))
    have hrew : (∑ τ ∈ projPreimage hmn S,
        ∑ x : Fin (n + 1), (occFirstLtLast (by omega) (insertFirst x τ) : ℤ)) =
        ∑ τ ∈ projPreimage hmn S, (lastEntry hn τ : ℤ) := by
      exact Finset.sum_congr rfl (fun τ _ => sum_insertFirst_occFirstLtLast hn τ)
    rw [show (Nat.le_succ_of_le hmn) = le_of_lt h from rfl] at hstep
    rw [hstep, hrew, sum_projPreimage_lastEntry hm hmn S, Nat.factorial_succ]
    push_cast
    ring

end LehmerHomomesy
