import Proofs.LehmerPin_Pair
import Proofs.LehmerAdj_Low

/-!
# Counting adjacent marked letters by the averaged recursion

The occurrences of a vincular pattern whose last two letters are adjacent are counted as marked
subsets whose last two marked positions are adjacent. Splitting the weighted sum over the words of
insertion ranks at the first of these two positions gives the averaged recursion evaluated at the
state with `m - 2` unmarked letters in the single gap.
-/

open Finset

namespace LehmerLim

/-- The `stepOne` operators of the first `x` entries of a word in `Slots (m + x)`,
later entries outermost. -/
def preOp (m : ℕ) : (x : ℕ) → Slots (m + x) → FFam → FFam
  | 0, _, Φ => Φ
  | x + 1, s, Φ => preOp m x s.2 (stepOne s.1.1 Φ)

/-- The tail after the first `x` entries of a word in `Slots (m + x)`. -/
def tailOf (m : ℕ) : (x : ℕ) → Slots (m + x) → Slots m
  | 0, s => s
  | x + 1, s => tailOf m x s.2

/-- The weight of a word of insertion ranks. -/
noncomputable def weight (W : ℕ → ℕ → ℂ) (n : ℕ) (s : Slots n) : ℂ :=
  ∏ p : Fin n, W (n - p.1) (entry n s p)

/-- Splitting a sum over Boolean functions on `Fin (n + 1)` at the first value. -/
lemma sum_bool_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℂ) :
    (∑ B : Fin (n + 1) → Bool, f B) =
      ∑ B' : Fin n → Bool, (f (Fin.cons (α := fun _ => Bool) true B') +
        f (Fin.cons (α := fun _ => Bool) false B')) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f]
  rw [Fintype.sum_prod_type_right (f := fun p : Bool × (Fin n → Bool) =>
    f ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) p))]
  refine Finset.sum_congr rfl fun B' _ => ?_
  rw [Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]

/-- The sum over all marked subsets that agree with `B0` on the last `m` positions equals
the prefix operators applied to `Φ` at the state `mark m` of the tail. -/
theorem mark_split (Φ : FFam) : ∀ (m x : ℕ) (s : Slots (m + x)) (B0 : Fin m → Bool),
    (∑ B : Fin (m + x) → Bool, if ∀ p : Fin m,
        B ⟨p.1 + x, by have := p.2; omega⟩ = B0 p then appF Φ (mark (m + x) s B) else 0) =
    appF (preOp m x s Φ) (mark m (tailOf m x s) B0)
  | m, 0, s, B0 => by
    have hfun : (fun B : Fin (m + 0) → Bool =>
        if ∀ p : Fin m, B ⟨p.1 + 0, by have := p.2; omega⟩ = B0 p then
          appF Φ (mark (m + 0) s B) else 0) =
        fun B => if B = B0 then appF Φ (mark m s B0) else 0 := by
      funext B
      by_cases h : B = B0
      · subst h
        rw [if_pos (fun p => by simp), if_pos rfl]
        simp
      · rw [if_neg h, if_neg]
        intro hc
        exact h (funext fun p => by simpa using hc p)
    rw [hfun, Finset.sum_ite_eq' univ B0 (fun _ => appF Φ (mark m s B0))]
    simp only [mem_univ, ite_true]
    rfl
  | m, x + 1, s, B0 => by
    obtain ⟨ℓ, s'⟩ := s
    let P : (Fin (m + x + 1) → Bool) → Prop := fun B => ∀ p : Fin m,
      B ⟨p.1 + (x + 1), by have := p.2; omega⟩ = B0 p
    let P' : (Fin (m + x) → Bool) → Prop := fun B' => ∀ p : Fin m,
      B' ⟨p.1 + x, by have := p.2; omega⟩ = B0 p
    have hP : ∀ (b : Bool) (B' : Fin (m + x) → Bool),
        P (Fin.cons (α := fun _ => Bool) b B') ↔ P' B' := by
      intro b B'
      refine forall_congr' fun p => ?_
      have he : (⟨p.1 + (x + 1), by have := p.2; omega⟩ : Fin (m + x + 1)) =
          (⟨p.1 + x, by have := p.2; omega⟩ : Fin (m + x)).succ := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [he, Fin.cons_succ]
    change (∑ B : Fin (m + x + 1) → Bool, if P B then
        appF Φ (mark (m + x + 1) ((ℓ, s') : Slots (m + x + 1)) B) else 0) = _
    rw [sum_bool_succ (fun B : Fin (m + x + 1) → Bool =>
      if P B then appF Φ (mark (m + x + 1) ((ℓ, s') : Slots (m + x + 1)) B) else 0)]
    have hB' : ∀ B' : Fin (m + x) → Bool,
        ((if P (Fin.cons (α := fun _ => Bool) true B') then
            appF Φ (mark (m + x + 1) ((ℓ, s') : Slots (m + x + 1))
              (Fin.cons (α := fun _ => Bool) true B')) else 0) +
          (if P (Fin.cons (α := fun _ => Bool) false B') then
            appF Φ (mark (m + x + 1) ((ℓ, s') : Slots (m + x + 1))
              (Fin.cons (α := fun _ => Bool) false B')) else 0)) =
        if P' B' then appF (stepOne ℓ.1 Φ) (mark (m + x) s' B') else 0 := by
      intro B'
      by_cases h : P' B'
      · rw [if_pos ((hP true B').2 h), if_pos ((hP false B').2 h), if_pos h]
        have hw := mark_width (m + x) s' B'
        have hℓ : ℓ.1 < ∑ i, ((mark (m + x) s' B').2.2 i + 1) := by rw [hw]; exact ℓ.2
        rw [mark_succ_true (m + x) ℓ s' (Fin.cons (α := fun _ => Bool) true B') rfl,
          mark_succ_false (m + x) ℓ s' (Fin.cons (α := fun _ => Bool) false B') rfl]
        have hsum := stepOne_eq_gapIdxT ℓ.1 Φ (mark (m + x) s' B').2.1
          (mark (m + x) s' B').2.2 hℓ
        simp only [appF]
        rw [hsum]
        exact add_comm _ _
      · rw [if_neg ((hP true B').1.mt fun hh => h ((hP true B').1 hh)),
          if_neg ((hP false B').1.mt fun hh => h ((hP false B').1 hh)),
          if_neg h, add_zero]
    rw [Finset.sum_congr rfl fun B' _ => hB' B']
    change (∑ B' : Fin (m + x) → Bool, if P' B' then
        appF (stepOne ℓ.1 Φ) (mark (m + x) s' B') else 0) = _
    exact mark_split (stepOne ℓ.1 Φ) m x s' B0

/-- The weight splits at the first entry. -/
lemma weight_cons (W : ℕ → ℕ → ℂ) (r : ℕ) (ℓ : Fin (r + 1)) (s : Slots r) :
    weight W (r + 1) ((ℓ, s) : Slots (r + 1)) = W (r + 1) ℓ.1 * weight W r s := by
  rw [weight]
  change (∏ p : Fin (r + 1), W (r + 1 - p.1) (entry (r + 1) ((ℓ, s) : Slots (r + 1)) p)) =
    W (r + 1) ℓ.1 * weight W r s
  rw [Fin.prod_univ_succ]
  have h0 : entry (r + 1) ((ℓ, s) : Slots (r + 1)) 0 = ℓ.1 := entry_zero ℓ s
  have htail : (∏ q : Fin r, W (r + 1 - (q.succ : Fin (r + 1)).1)
      (entry (r + 1) ((ℓ, s) : Slots (r + 1)) q.succ)) = weight W r s := by
    rw [weight]
    refine prod_congr rfl fun q _ => ?_
    rw [entry_succ]
    have hv : r + 1 - (q.succ : Fin (r + 1)).1 = r - q.1 := by
      simp only [Fin.val_succ]; omega
    rw [hv]
  rw [h0, htail]
  simp only [Fin.val_zero, Nat.sub_zero]

/-- A word of insertion ranks from its first entry and its tail. -/
abbrev mkSlot {r : ℕ} (l : Fin (r + 1)) (s : Slots r) : Slots (r + 1) := (l, s)

/-- The weight of `Slots (r + 1)` splits at the first entry. -/
lemma weight_mkSlot (W : ℕ → ℕ → ℂ) (r : ℕ) (l : Fin (r + 1)) (s : Slots r) :
    weight W (r + 1) (mkSlot l s) = W (r + 1) l.1 * weight W r s :=
  weight_cons W r l s

/-- The total weight of all words of insertion ranks. -/
lemma sum_weight : ∀ (r : ℕ) (W : ℕ → ℕ → ℂ),
    ∑ t : Slots r, weight W r t = ∏ N ∈ range r, ∑ l ∈ range (N + 1), W (N + 1) l
  | 0, W => by
    let u : Slots 0 := ()
    have hu : ∀ a b : Slots 0, a = b := fun a b => by cases a; cases b; rfl
    have hset : (Finset.univ : Finset (Slots 0)) = {u} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun b _ => hu b u⟩
    rw [Finset.prod_range_zero, hset, Finset.sum_singleton, weight]
    simp
  | r + 1, W => by
    have h1 : (∑ t : Slots (r + 1), weight W (r + 1) t) =
        ∑ l : Fin (r + 1), ∑ s : Slots r, weight W (r + 1) (mkSlot l s) := by
      change (∑ t : Fin (r + 1) × Slots r, weight W (r + 1) t) = _
      exact Fintype.sum_prod_type (f := fun p : Fin (r + 1) × Slots r =>
        weight W (r + 1) (mkSlot p.1 p.2))
    rw [h1]
    have h2 : ∀ l : Fin (r + 1),
        (∑ s : Slots r, weight W (r + 1) (mkSlot l s)) =
          W (r + 1) l.1 * ∑ s : Slots r, weight W r s := by
      intro l
      rw [Finset.sum_congr rfl fun s _ => weight_cons W r l s]
      exact (Finset.mul_sum (s := Finset.univ) (f := fun s => weight W r s)
        (W (r + 1) l.1)).symm
    rw [Finset.sum_congr rfl fun l _ => h2 l]
    rw [← Finset.sum_mul]
    have h3 : (∑ l : Fin (r + 1), W (r + 1) l.1) =
        ∑ l ∈ range (r + 1), W (r + 1) l := by
      rw [Fin.sum_univ_eq_sum_range (fun l => W (r + 1) l) (r + 1)]
    rw [h3, sum_weight r W, prod_range_succ]
    ring

/-- The state of `mark` with no marked positions. -/
lemma mark_none : ∀ (r : ℕ) (s : Slots r),
    mark r s (fun _ => false) = ⟨0, (), fun _ : Fin 1 => r⟩
  | 0, _ => rfl
  | r + 1, (ℓ, s) => by
    change mark (r + 1) (mkSlot ℓ s) (fun _ => false) = _
    have hm : mark (r + 1) (mkSlot ℓ s) (fun _ => false) =
        let x := mark r s (fun _ => false)
        let g := x.2.2
        let i := gapIdxT g ℓ.1
        (⟨x.1, x.2.1, Function.update g i (g i + 1)⟩ : St) := by
      have h := mark_succ_false r ℓ s (fun _ : Fin (r + 1) => false) rfl
      simpa [mkSlot] using h
    rw [hm, mark_none r s]
    dsimp only
    have hi : gapIdxT (fun _ : Fin 1 => r) ℓ.1 = 0 := by
      apply Fin.ext
      have hlt := (gapIdxT (fun _ : Fin 1 => r) ℓ.1).2
      simp only [Fin.val_zero]
      omega
    rw [hi]
    have hupd : Function.update (fun _ : Fin 1 => r) 0 (r + 1) = fun _ : Fin 1 => r + 1 := by
      funext l
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      simp
    rw [hupd]

/-- The mask with the first two of `m` positions marked. -/
def B0 (m : ℕ) : Fin m → Bool := fun p => decide (p.1 < 2)

/-- The state of `mark` when exactly the first of `k + 1` positions is marked. -/
lemma mark_B1 (k : ℕ) (ℓ1 : Fin (k + 1)) (u : Slots k) :
    mark (k + 1) (mkSlot ℓ1 u) (fun p : Fin (k + 1) => decide (p.1 < 1)) =
      ⟨1, (0, ()), split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)⟩ := by
  have hB : (fun p : Fin (k + 1) => decide (p.1 < 1)) 0 = true := by simp
  rw [mark_succ_true k ℓ1 u _ hB]
  have htail : (fun p : Fin k => (fun q : Fin (k + 1) => decide (q.1 < 1)) p.succ) =
      fun _ => false := by
    funext p
    simp only [Fin.val_succ]
    rw [decide_eq_false_iff_not]
    omega
  dsimp only
  rw [show (fun p : Fin k => (fun q : Fin (k + 1) => decide (q.1 < 1)) p.succ) =
      fun _ => false from htail, mark_none k u]
  dsimp only
  have hi : gapIdxT (fun _ : Fin 1 => k) ℓ1.1 = 0 := by
    apply Fin.ext
    have hlt := (gapIdxT (fun _ : Fin 1 => k) ℓ1.1).2
    simp only [Fin.val_zero]
    omega
  rw [hi]
  simp [below]

/-- The mask with the first two of `m` positions marked. -/
lemma mark_B0 (k : ℕ) (ℓ0 : Fin (k + 2)) (ℓ1 : Fin (k + 1)) (u : Slots k) :
    mark (k + 2) (mkSlot ℓ0 (mkSlot ℓ1 u)) (B0 (k + 2)) =
      let g' : Fin 2 → ℕ := split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)
      ⟨2, (gapIdxT g' ℓ0.1, (0, ())),
        split (gapIdxT g' ℓ0.1) (ℓ0.1 - below g' (gapIdxT g' ℓ0.1))
          (below g' (gapIdxT g' ℓ0.1) + g' (gapIdxT g' ℓ0.1) - ℓ0.1) g'⟩ := by
  have hB : B0 (k + 2) 0 = true := by
    simp only [B0, Fin.val_zero]
    exact decide_eq_true (by omega)
  rw [mark_succ_true (k + 1) ℓ0 (mkSlot ℓ1 u) (B0 (k + 2)) hB]
  have htail : (fun p : Fin (k + 1) => B0 (k + 2) p.succ) =
      fun p : Fin (k + 1) => decide (p.1 < 1) := by
    funext p
    have h1 : decide ((p.succ : Fin (k + 2)).1 < 2) = decide (p.1 < 1) :=
      Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; simp only [Fin.val_succ]; omega)
    simpa only [B0] using h1
  rw [show (fun p : Fin (k + 1) => B0 (k + 2) p.succ) =
      fun p : Fin (k + 1) => decide (p.1 < 1) from htail]
  rw [mark_B1 k ℓ1 u]

/-- Evaluating `stepOne` on a family supported at one marked letter. -/
lemma stepOne_only1 {m : ℕ} (hm : 2 ≤ m) (l1 : ℕ) (hl1 : l1 < m - 1) (A : FFam) :
    stepOne l1 (only 1 A) 0 () (fun _ : Fin 1 => m - 2) =
      A 1 (0, ()) (split 0 l1 (m - 2 - l1) (fun _ : Fin 1 => m - 2)) := by
  have hℓ : l1 < ∑ i : Fin 1, ((fun _ : Fin 1 => m - 2) i + 1) := by
    rw [Fin.sum_univ_one]
    show l1 < (m - 2) + 1
    omega
  rw [stepOne_eq_gapIdxT (j := 0) l1 (only 1 A) () (fun _ : Fin 1 => m - 2) hℓ]
  have hi : gapIdxT (fun _ : Fin 1 => m - 2) l1 = 0 := by
    apply Fin.ext
    simp only [Fin.val_zero]
    have h := (gapIdxT (fun _ : Fin 1 => m - 2) l1).2
    omega
  have e1 : (only 1 A) 0 () (Function.update (fun _ : Fin 1 => m - 2)
      (gapIdxT (fun _ : Fin 1 => m - 2) l1) ((fun _ : Fin 1 => m - 2)
        (gapIdxT (fun _ : Fin 1 => m - 2) l1) + 1)) = 0 := by
    simp only [only]
    exact if_neg (by decide : (0 : ℕ) ≠ 1)
  have e2 : (only 1 A) (0 + 1) (gapIdxT (fun _ : Fin 1 => m - 2) l1, ())
      (split (gapIdxT (fun _ : Fin 1 => m - 2) l1) (l1 - below (fun _ : Fin 1 => m - 2)
        (gapIdxT (fun _ : Fin 1 => m - 2) l1)) (below (fun _ : Fin 1 => m - 2)
        (gapIdxT (fun _ : Fin 1 => m - 2) l1) + (fun _ : Fin 1 => m - 2)
        (gapIdxT (fun _ : Fin 1 => m - 2) l1) - l1) (fun _ : Fin 1 => m - 2)) =
      A 1 (0, ()) (split 0 l1 (m - 2 - l1) (fun _ : Fin 1 => m - 2)) := by
    simp [only, hi, below]
  rw [e1, e2, zero_add]

/-- Evaluating `stepOne` on a family supported at two marked letters. -/
lemma stepOne_only2 (F : FFam) (l0 : ℕ) (g1 : Fin 2 → ℕ) (hl0 : l0 < ∑ i, (g1 i + 1)) :
    stepOne l0 (only 2 F) 1 (0, ()) g1 =
      F 2 (gapIdxT g1 l0, (0, ())) (split (gapIdxT g1 l0) (l0 - below g1 (gapIdxT g1 l0))
        (below g1 (gapIdxT g1 l0) + g1 (gapIdxT g1 l0) - l0) g1) := by
  rw [stepOne_eq_gapIdxT (j := 1) l0 (only 2 F) (0, ()) g1 hl0]
  have e1 : (only 2 F) 1 (0, ()) (Function.update g1 (gapIdxT g1 l0)
      (g1 (gapIdxT g1 l0) + 1)) = 0 := by
    simp only [only]
    exact if_neg (by decide : (1 : ℕ) ≠ 2)
  have e2 : (only 2 F) (1 + 1) (gapIdxT g1 l0, (0, ()))
      (split (gapIdxT g1 l0) (l0 - below g1 (gapIdxT g1 l0))
        (below g1 (gapIdxT g1 l0) + g1 (gapIdxT g1 l0) - l0) g1) =
      F 2 (gapIdxT g1 l0, (0, ()))
        (split (gapIdxT g1 l0) (l0 - below g1 (gapIdxT g1 l0))
          (below g1 (gapIdxT g1 l0) + g1 (gapIdxT g1 l0) - l0) g1) := by
    simp [only]
  rw [e1, e2, zero_add]

/-- Splitting a double `Fin`-sum at the first two entries of a word. -/
lemma sum_slots_succ2 {k : ℕ} (f : Slots (k + 2) → ℂ) :
    (∑ t : Slots (k + 2), f t) =
      ∑ ℓ0 : Fin (k + 2), ∑ ℓ1 : Fin (k + 1), ∑ u : Slots k, f (mkSlot ℓ0 (mkSlot ℓ1 u)) := by
  have h1 : (∑ t : Fin (k + 2) × Slots (k + 1), f t) =
      ∑ ℓ0 : Fin (k + 2), ∑ p : Slots (k + 1), f (mkSlot ℓ0 p) :=
    Fintype.sum_prod_type (f := fun p : Fin (k + 2) × Slots (k + 1) => f p)
  have h2 : ∀ ℓ0 : Fin (k + 2),
      (∑ p : Slots (k + 1), f (mkSlot ℓ0 p)) =
        ∑ ℓ1 : Fin (k + 1), ∑ u : Slots k, f (mkSlot ℓ0 (mkSlot ℓ1 u)) := fun ℓ0 =>
    Fintype.sum_prod_type (f := fun q : Fin (k + 1) × Slots k =>
      f (mkSlot ℓ0 (mkSlot q.1 q.2)))
  show (∑ t : Fin (k + 2) × Slots (k + 1), f t) = _
  rw [h1]
  exact Finset.sum_congr rfl fun ℓ0 _ => h2 ℓ0

/-- The product of the reciprocals over `1 ≤ N ≤ r`. -/
lemma prod_Icc_inv (r : ℕ) :
    (∏ N ∈ Icc 1 r, ((N : ℂ))⁻¹) = (((r.factorial : ℕ)) : ℂ)⁻¹ := by
  have h1 : (∏ N ∈ Icc 1 r, ((N : ℂ))⁻¹) = ∏ x ∈ range r, ((1 + x : ℕ) : ℂ)⁻¹ := by
    rw [← Ico_add_one_right_eq_Icc 1 r]
    rw [Finset.prod_Ico_eq_prod_range (fun N : ℕ => ((N : ℂ))⁻¹) 1 (r + 1)]
    simp only [Nat.add_sub_cancel]
  rw [h1, Finset.prod_inv_distrib]
  congr 1
  rw [← Nat.cast_prod]
  congr 1
  rw [Nat.factorial_eq_prod_range_add_one r]
  exact Finset.prod_congr rfl fun x _ => by
    have h : (1 + x : ℕ) = x + 1 := by omega
    rw [h]

/-- The weighted product over `1 ≤ N ≤ r` is the total weight of `Slots r`. -/
lemma prod_Icc_sum_weight (W : ℕ → ℕ → ℂ) (r : ℕ) :
    (∏ N ∈ Icc 1 r, ∑ l ∈ range N, W N l) = ∑ t : Slots r, weight W r t := by
  rw [sum_weight r W]
  have h1 : (∏ N ∈ Icc 1 r, ∑ l ∈ range N, W N l) =
      ∏ x ∈ range r, ∑ l ∈ range (1 + x), W (1 + x) l := by
    rw [← Ico_add_one_right_eq_Icc 1 r]
    rw [Finset.prod_Ico_eq_prod_range (fun N : ℕ => ∑ l ∈ range N, W N l) 1 (r + 1)]
    simp only [Nat.add_sub_cancel]
  rw [h1]
  exact Finset.prod_congr rfl fun x _ => by rw [add_comm 1 x]

/-- The `Fin`-sum of a weighted `stepOne` is `N` times its average. -/
lemma sum_Fin_mul_stepOne (N : ℕ) (w : ℕ → ℂ) (Φ : FFam) (j : ℕ) (t : Slots j)
    (g : Fin (j + 1) → ℕ) :
    (∑ l : Fin N, w l.1 * stepOne l.1 Φ j t g) = (N : ℂ) * avg N w Φ j t g := by
  rw [Fin.sum_univ_eq_sum_range (fun l => w l * stepOne l Φ j t g) N]
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp [avg]
  · have hN : (N : ℂ) ≠ 0 := by
      exact_mod_cast (show N ≠ 0 by omega)
    unfold avg
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- The weighted sum over the words of the last `m` positions with marked set `B0 m`. -/
lemma sum_tail_B0 (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 2 ≤ m) (F : FFam) :
    ((m.factorial : ℕ) : ℂ)⁻¹ * ∑ t : Slots m, weight W m t * appF F (mark m t (B0 m)) =
      (∏ N ∈ Icc 1 (m - 2), (N : ℂ)⁻¹ * ∑ l ∈ range N, W N l) *
        avg (m - 1) (W (m - 1)) (only 1 (avg m (W m) (only 2 F))) 0 () (fun _ => m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨hsub1, hsub2⟩ : k + 2 - 2 = k ∧ k + 2 - 1 = k + 1 := ⟨by omega, by omega⟩
  rw [hsub1, hsub2]
  have hterm : ∀ (ℓ0 : Fin (k + 2)) (ℓ1 : Fin (k + 1)) (u : Slots k),
      weight W (k + 2) (mkSlot ℓ0 (mkSlot ℓ1 u)) *
          appF F (mark (k + 2) (mkSlot ℓ0 (mkSlot ℓ1 u)) (B0 (k + 2))) =
        W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 *
          (weight W k u * stepOne ℓ0.1 (only 2 F) 1 (0, ())
            (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)))) := by
    intro ℓ0 ℓ1 u
    rw [weight_mkSlot, weight_mkSlot]
    set g' : Fin 2 → ℕ := split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k) with hg'
    have hl0 : ℓ0.1 < ∑ i, (g' i + 1) := by
      have hsum : ∑ i, (g' i + 1) = k + 2 := by
        rw [hg']
        rw [sum_split_add_one (0 : Fin 1) ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k) (by
          have := ℓ1.2; omega)]
        rw [Fin.sum_univ_one]
      rw [hsum]; exact ℓ0.2
    have happ : appF F (mark (k + 2) (mkSlot ℓ0 (mkSlot ℓ1 u)) (B0 (k + 2))) =
        stepOne ℓ0.1 (only 2 F) 1 (0, ()) g' := by
      rw [mark_B0 k ℓ0 ℓ1 u]
      exact (stepOne_only2 F ℓ0.1 g' hl0).symm
    rw [happ]
    ring
  rw [sum_slots_succ2]
  rw [Finset.sum_congr rfl fun ℓ0 _ => Finset.sum_congr rfl fun ℓ1 _ =>
    Finset.sum_congr rfl fun u _ => hterm ℓ0 ℓ1 u]
  rw [Finset.sum_comm]
  set A : FFam := avg (k + 2) (W (k + 2)) (only 2 F) with hA
  have hℓ1 : ∀ ℓ1 : Fin (k + 1),
      (∑ ℓ0 : Fin (k + 2), ∑ u : Slots k,
          W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 * (weight W k u *
            stepOne ℓ0.1 (only 2 F) 1 (0, ())
              (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k))))) =
        W (k + 1) ℓ1.1 * ((∑ u : Slots k, weight W k u) *
          ∑ ℓ0 : Fin (k + 2), W (k + 2) ℓ0.1 * stepOne ℓ0.1 (only 2 F) 1 (0, ())
            (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k))) := by
    intro ℓ1
    set g' : Fin 2 → ℕ := split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)
    have hin : ∀ ℓ0 : Fin (k + 2),
        (∑ u : Slots k, W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 * (weight W k u *
            stepOne ℓ0.1 (only 2 F) 1 (0, ()) g'))) =
          W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 * ((∑ u : Slots k, weight W k u) *
            stepOne ℓ0.1 (only 2 F) 1 (0, ()) g')) := by
      intro ℓ0
      calc (∑ u : Slots k, W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 * (weight W k u *
              stepOne ℓ0.1 (only 2 F) 1 (0, ()) g')))
          = (W (k + 2) ℓ0.1 * W (k + 1) ℓ1.1) *
              ∑ u : Slots k, weight W k u * stepOne ℓ0.1 (only 2 F) 1 (0, ()) g' := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by ring
        _ = (W (k + 2) ℓ0.1 * W (k + 1) ℓ1.1) *
              ((∑ u : Slots k, weight W k u) * stepOne ℓ0.1 (only 2 F) 1 (0, ()) g') := by
            rw [Finset.sum_mul]
        _ = W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 * ((∑ u : Slots k, weight W k u) *
              stepOne ℓ0.1 (only 2 F) 1 (0, ()) g')) := by ring
    rw [Finset.sum_congr rfl fun ℓ0 _ => hin ℓ0]
    have hcalc : (∑ ℓ0 : Fin (k + 2), W (k + 2) ℓ0.1 * (W (k + 1) ℓ1.1 *
            ((∑ u : Slots k, weight W k u) *
              stepOne ℓ0.1 (only 2 F) 1 (0, ()) g'))) =
        W (k + 1) ℓ1.1 * ((∑ u : Slots k, weight W k u) *
            ∑ ℓ0 : Fin (k + 2), W (k + 2) ℓ0.1 * stepOne ℓ0.1 (only 2 F) 1 (0, ()) g') := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ0 _ => by ring
    exact hcalc
  rw [Finset.sum_congr rfl fun ℓ1 _ => hℓ1 ℓ1]
  have hc2 : ((k + 2 : ℕ) : ℂ) = (k : ℂ) + 2 := by push_cast; ring
  have hstep : ∀ ℓ1 : Fin (k + 1),
      (∑ ℓ0 : Fin (k + 2), W (k + 2) ℓ0.1 * stepOne ℓ0.1 (only 2 F) 1 (0, ())
          (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k))) =
        ((k : ℂ) + 2) * A 1 (0, ()) (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)) := by
    intro ℓ1
    rw [sum_Fin_mul_stepOne (k + 2) (W (k + 2)) (only 2 F) 1 (0, ())
      (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)), hc2, ← hA]
  have hstep1 : ∀ ℓ1 : Fin (k + 1),
      A 1 (0, ()) (split 0 ℓ1.1 (k - ℓ1.1) (fun _ : Fin 1 => k)) =
        stepOne ℓ1.1 (only 1 A) 0 () (fun _ : Fin 1 => k) := fun ℓ1 =>
    (stepOne_only1 (m := k + 2) (by omega) ℓ1.1 (by have := ℓ1.2; omega) A).symm
  rw [Finset.sum_congr rfl fun ℓ1 _ => by rw [hstep ℓ1, hstep1 ℓ1]]
  have hc1 : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  have hcoll : (∑ ℓ1 : Fin (k + 1), W (k + 1) ℓ1.1 * ((∑ u : Slots k, weight W k u) *
        (((k : ℂ) + 2) * stepOne ℓ1.1 (only 1 A) 0 () (fun _ : Fin 1 => k)))) =
      (∑ u : Slots k, weight W k u) * ((k : ℂ) + 2) * (((k : ℂ) + 1) *
        avg (k + 1) (W (k + 1)) (only 1 A) 0 () (fun _ : Fin 1 => k)) := by
    rw [show (∑ ℓ1 : Fin (k + 1), W (k + 1) ℓ1.1 * ((∑ u : Slots k, weight W k u) *
          (((k : ℂ) + 2) * stepOne ℓ1.1 (only 1 A) 0 () (fun _ : Fin 1 => k)))) =
        ((∑ u : Slots k, weight W k u) * ((k : ℂ) + 2)) *
          ∑ ℓ1 : Fin (k + 1), W (k + 1) ℓ1.1 *
            stepOne ℓ1.1 (only 1 A) 0 () (fun _ : Fin 1 => k) from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ1 _ => ?_
      ring]
    rw [show (∑ ℓ1 : Fin (k + 1), W (k + 1) ℓ1.1 *
            stepOne ℓ1.1 (only 1 A) 0 () (fun _ : Fin 1 => k)) =
        (((k : ℂ) + 1)) * avg (k + 1) (W (k + 1)) (only 1 A) 0 () (fun _ : Fin 1 => k) from by
      rw [sum_Fin_mul_stepOne (k + 1) (W (k + 1)) (only 1 A) 0 () (fun _ : Fin 1 => k), hc1]]
  rw [hcoll]
  have hprod : (∏ N ∈ Icc 1 k, (N : ℂ)⁻¹ * ∑ l ∈ range N, W N l) =
      ((k.factorial : ℕ) : ℂ)⁻¹ * ∑ u : Slots k, weight W k u := by
    rw [Finset.prod_mul_distrib, prod_Icc_inv k, prod_Icc_sum_weight W k]
  rw [hprod]
  have hfac : (((k + 2).factorial : ℕ) : ℂ) =
      ((k : ℂ) + 2) * ((k : ℂ) + 1) * ((k.factorial : ℕ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hknz : ((k.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero k)
  have h1 : ((k : ℂ) + 2) ≠ 0 := by
    have : k + 2 ≠ 0 := by omega
    exact_mod_cast this
  have h2 : ((k : ℂ) + 1) ≠ 0 := by
    have : k + 1 ≠ 0 := by omega
    exact_mod_cast this
  field_simp

/-- `avg` distributes over finite combinations. -/
lemma avg_sum (N : ℕ) (w : ℕ → ℂ) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (Φ : ι → FFam) :
    avg N w (∑ i ∈ t, c i • Φ i) = ∑ i ∈ t, c i • avg N w (Φ i) := by
  funext j s g
  have hstep : ∀ l : ℕ, stepOne l (∑ i ∈ t, c i • Φ i) j s g =
      ∑ i ∈ t, c i * stepOne l (Φ i) j s g := by
    intro l
    have e : (∑ i ∈ t, c i • Φ i) = fun j' u g' => ∑ x ∈ t, c x * Φ x j' u g' := by
      funext j' u g'
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, stepOne_sum_mul]
  have hL : avg N w (∑ i ∈ t, c i • Φ i) j s g =
      ∑ l ∈ range N, ∑ i ∈ t, (N : ℂ)⁻¹ * (w l * (c i * stepOne l (Φ i) j s g)) := by
    unfold avg
    simp only [hstep, Finset.mul_sum]
  have hR : (∑ i ∈ t, c i • avg N w (Φ i)) j s g =
      ∑ l ∈ range N, ∑ i ∈ t, (N : ℂ)⁻¹ * (w l * (c i * stepOne l (Φ i) j s g)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, avg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL, hR]

/-- `runB` distributes over finite combinations. -/
lemma runB_sum (W : ℕ → ℕ → ℂ) : ∀ (x N : ℕ) {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (Φ : ι → FFam),
    runB W x N (∑ i ∈ t, c i • Φ i) = ∑ i ∈ t, c i • runB W x N (Φ i)
  | 0, _, _, _, _, _ => rfl
  | x + 1, N, ι, t, c, Φ => by
    rw [runB, avg_sum]
    exact runB_sum W x (N - 1) t c (fun i => avg N (W N) (Φ i))

/-- `avg` in the form of a finite combination. -/
lemma avg_eq_sum_smul (N : ℕ) (w : ℕ → ℂ) (Φ : FFam) :
    avg N w Φ = ∑ l ∈ range N, ((N : ℂ)⁻¹ * w l) • stepOne l Φ := by
  funext j s g
  simp only [avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `appF` of a finite combination. -/
lemma appF_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ) (Φ : ι → FFam) (st : St) :
    appF (∑ i ∈ t, c i • Φ i) st = ∑ i ∈ t, c i * appF (Φ i) st := by
  simp only [appF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The weighted sum over the first `x` positions exchanges with `runB`. -/
lemma sum_prefix_runB (W : ℕ → ℕ → ℂ) (m : ℕ) (B0' : Fin m → Bool) :
    ∀ (x : ℕ) (Φ : FFam),
    ∑ s : Slots (m + x), weight W (m + x) s *
        appF (preOp m x s Φ) (mark m (tailOf m x s) B0') =
      (((m + x).factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹ *
        ∑ t : Slots m, weight W m t *
          appF (runB W x (m + x) Φ) (mark m t B0') := by
  intro x
  induction x with
  | zero =>
    intro Φ
    have hf : ((m.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero m)
    have hfac : (((m + 0).factorial : ℕ) : ℂ) = ((m.factorial : ℕ) : ℂ) := rfl
    rw [hfac, mul_inv_cancel₀ hf, one_mul]
    rfl
  | succ x ih =>
    intro Φ
    have hrec : ∀ t : Slots m,
        ((1 + m + x : ℕ) : ℂ) * appF (runB W (x + 1) (m + (x + 1)) Φ) (mark m t B0') =
          ∑ l ∈ range (m + x + 1),
            W (m + x + 1) l * appF (runB W x (m + x) (stepOne l Φ)) (mark m t B0') := by
      intro t
      have hN : m + (x + 1) = m + x + 1 := by omega
      rw [show m + (x + 1) = (m + x) + 1 from rfl, runB]
      change ((1 + m + x : ℕ) : ℂ) *
        appF (runB W x (m + x) (avg (m + x + 1) (W (m + x + 1)) Φ)) (mark m t B0') = _
      rw [avg_eq_sum_smul, runB_sum, appF_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hne : ((1 + m + x : ℕ) : ℂ) ≠ 0 := by
        have hpos : 1 + m + x ≠ 0 := by omega
        exact_mod_cast hpos
      have hNc : (((m + x + 1 : ℕ)) : ℂ) = ((1 + m + x : ℕ) : ℂ) :=
        congrArg (fun t : ℕ => (t : ℂ)) (by omega)
      calc ((1 + m + x : ℕ) : ℂ) *
            ((((m + x + 1 : ℕ) : ℂ)⁻¹ * W (m + x + 1) l) *
              appF (runB W x (m + x) (stepOne l Φ)) (mark m t B0'))
          = (((1 + m + x : ℕ) : ℂ) * (((m + x + 1 : ℕ) : ℂ)⁻¹)) *
              (W (m + x + 1) l *
                appF (runB W x (m + x) (stepOne l Φ)) (mark m t B0')) := by ring
        _ = 1 * (W (m + x + 1) l *
                appF (runB W x (m + x) (stepOne l Φ)) (mark m t B0')) := by
              rw [hNc, mul_inv_cancel₀ hne]
        _ = _ := one_mul _
    have hsplit : (∑ s : Slots (m + (x + 1)), weight W (m + (x + 1)) s *
        appF (preOp m (x + 1) s Φ) (mark m (tailOf m (x + 1) s) B0')) =
        ∑ l : Fin (m + x + 1), ∑ s' : Slots (m + x),
          weight W (m + x + 1) (mkSlot l s') *
            appF (preOp m x s' (stepOne l.1 Φ)) (mark m (tailOf m x s') B0') := by
      change (∑ p : Fin (m + x + 1) × Slots (m + x), weight W (m + x + 1) (mkSlot p.1 p.2) *
        appF (preOp m x p.2 (stepOne p.1.1 Φ)) (mark m (tailOf m x p.2) B0')) = _
      rw [Fintype.sum_prod_type]
    rw [hsplit]
    have hstep : ∀ l : Fin (m + x + 1),
        (∑ s' : Slots (m + x), weight W (m + x + 1) (mkSlot l s') *
            appF (preOp m x s' (stepOne l.1 Φ)) (mark m (tailOf m x s') B0')) =
          W (m + x + 1) l.1 * (∑ s' : Slots (m + x), weight W (m + x) s' *
            appF (preOp m x s' (stepOne l.1 Φ)) (mark m (tailOf m x s') B0')) := by
      intro l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [weight_mkSlot, mul_assoc]
    rw [Finset.sum_congr rfl fun l _ => hstep l]
    have hih : ∀ l : Fin (m + x + 1),
        (∑ s' : Slots (m + x), weight W (m + x) s' *
            appF (preOp m x s' (stepOne l.1 Φ)) (mark m (tailOf m x s') B0')) =
          (((m + x).factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹ *
            ∑ t : Slots m, weight W m t *
              appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0') := fun l => ih _
    rw [Finset.sum_congr rfl fun l _ => by rw [hih l]]
    have hpair : (∑ l : Fin (m + x + 1), W (m + x + 1) l.1 *
          ((((m + x).factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹ *
            ∑ t : Slots m, weight W m t *
              appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0'))) =
        (((m + x).factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹ *
          ∑ l : Fin (m + x + 1), ∑ t : Slots m, W (m + x + 1) l.1 *
            (weight W m t * appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0')) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hpair]
    have hcomm : (∑ l : Fin (m + x + 1), ∑ t : Slots m, W (m + x + 1) l.1 *
          (weight W m t * appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0'))) =
        ((1 + m + x : ℕ) : ℂ) *
          ∑ t : Slots m, weight W m t * appF (runB W (x + 1) (m + (x + 1)) Φ) (mark m t B0') := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hr : ((1 + m + x : ℕ) : ℂ) * appF (runB W (x + 1) (m + (x + 1)) Φ) (mark m t B0') =
          ∑ l : Fin (m + x + 1), W (m + x + 1) l.1 *
            appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0') := by
        rw [hrec t]
        exact (Fin.sum_univ_eq_sum_range (fun l => W (m + x + 1) l *
          appF (runB W x (m + x) (stepOne l Φ)) (mark m t B0')) (m + x + 1)).symm
      have e1 : (∑ l : Fin (m + x + 1), W (m + x + 1) l.1 *
            (weight W m t * appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0'))) =
          weight W m t * (∑ l : Fin (m + x + 1), W (m + x + 1) l.1 *
            appF (runB W x (m + x) (stepOne l.1 Φ)) (mark m t B0')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [e1, ← hr]
      ring
    rw [hcomm]
    have hfac : (((m + (x + 1)).factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹ =
        ((1 + m + x : ℕ) : ℂ) * ((((m + x).factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹) := by
      have h1 : 1 + m + x = (m + x) + 1 := by omega
      rw [show m + (x + 1) = 1 + m + x from by omega, h1, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    ring

/-! ## Occurrences with adjacent last two positions -/

/-- A finset of positions whose two largest elements are adjacent. -/
def posAdj {n : ℕ} (P : Finset (Fin n)) : Prop :=
  ∃ p : Fin n, ∃ hp : p.1 + 1 < n, p ∈ P ∧ (⟨p.1 + 1, hp⟩ : Fin n) ∈ P ∧
    ∀ q ∈ P, q.1 ≤ p.1 + 1

/-- The last two entries of a tuple are adjacent. -/
def adjIdx {n k : ℕ} (hk : 2 ≤ k) (idx : Fin k → Fin n) : Prop :=
  (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1

lemma isOccGen_lastAdj_iff {k n : ℕ} (hk : 2 ≤ k) (pat : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin n)) {idx : Fin k → Fin n} (hidx : StrictMono idx) :
    LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) σ idx ↔
      LehmerHomomesy.isOccGen pat (fun _ => false) σ idx ∧ adjIdx hk idx := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun _ h => absurd h Bool.false_ne_true, h3⟩, ?_⟩
    have h := h2 ⟨k - 2, by omega⟩ (by simp [LehmerAdj.lastAdj]; omega)
    have e1 : (⟨(⟨k - 2, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) =
        ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1] at h
    exact h
  · rintro ⟨⟨h1, -, h3⟩, hadj⟩
    refine ⟨h1, fun i hi => ?_, h3⟩
    have hi' : i.1 + 2 = k := by simpa [LehmerAdj.lastAdj] using hi
    have e1 : (⟨i.1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
    have e2 : (⟨i.1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1, e2]
    exact hadj

lemma posAdj_iff_orderEmb {n k : ℕ} (hk : 2 ≤ k) {P : Finset (Fin n)} (hP : P.card = k) :
    posAdj P ↔
      (P.orderEmbOfFin hP ⟨k - 1, by omega⟩).1 =
        (P.orderEmbOfFin hP ⟨k - 2, by omega⟩).1 + 1 := by
  set e := P.orderEmbOfFin hP with he
  constructor
  · rintro ⟨p, hp, hpP, hp1P, hmax⟩
    have hmem : ∀ q ∈ P, ∃ a : Fin k, e a = q := by
      intro q hq
      have hq' : q ∈ Set.range e := by
        rw [show Set.range e = (P : Set (Fin n)) from Finset.range_orderEmbOfFin P hP]; exact hq
      obtain ⟨a, ha⟩ := hq'
      exact ⟨a, ha⟩
    have hlast : e ⟨k - 1, by omega⟩ = ⟨p.1 + 1, hp⟩ := by
      apply Fin.ext
      have h1 : (e ⟨k - 1, by omega⟩).1 ≤ p.1 + 1 :=
        hmax _ (Finset.orderEmbOfFin_mem P hP _)
      have h2 : p.1 + 1 ≤ (e ⟨k - 1, by omega⟩).1 := by
        obtain ⟨a, ha⟩ := hmem _ hp1P
        have ha' : a ≤ ⟨k - 1, by omega⟩ := by
          rw [Fin.le_def]; have := a.2; simp; omega
        have h3 := e.monotone ha'
        rw [ha] at h3
        exact Fin.le_def.mp h3
      simp only [Fin.val_mk]
      omega
    have hlast2 : e ⟨k - 2, by omega⟩ = p := by
      by_contra hne
      have hlt : (e ⟨k - 2, by omega⟩).1 < p.1 + 1 := by
        have h1 : e ⟨k - 2, by omega⟩ < e ⟨k - 1, by omega⟩ :=
          e.strictMono (by rw [Fin.lt_def]; simp; omega)
        rw [hlast] at h1
        exact h1
      have hle : (e ⟨k - 2, by omega⟩).1 ≤ p.1 := by omega
      have hltp : e ⟨k - 2, by omega⟩ < p := by
        rw [Fin.lt_def]
        have hne' : (e ⟨k - 2, by omega⟩).1 ≠ p.1 := by
          intro hval
          exact hne (Fin.ext hval)
        omega
      obtain ⟨a, ha⟩ := hmem _ hpP
      have h1 : e ⟨k - 2, by omega⟩ < e a := by rw [ha]; exact hltp
      have h2 : e a < e ⟨k - 1, by omega⟩ := by
        rw [ha, hlast]; exact Fin.lt_def.mpr (by simp)
      have h1' : (⟨k - 2, by omega⟩ : Fin k) < a := e.lt_iff_lt.mp h1
      have h2' : a < (⟨k - 1, by omega⟩ : Fin k) := e.lt_iff_lt.mp h2
      rw [Fin.lt_def] at h1' h2'
      simp only at h1' h2'
      omega
    rw [hlast, hlast2]
  · intro hadj
    set p := e ⟨k - 2, by omega⟩ with hp
    have hp1 : p.1 + 1 < n := by
      have h1 : (e ⟨k - 1, by omega⟩).1 < n := (e ⟨k - 1, by omega⟩).2
      rw [hadj] at h1
      exact h1
    refine ⟨p, hp1, Finset.orderEmbOfFin_mem P hP _, ?_, ?_⟩
    · have heq : (⟨p.1 + 1, hp1⟩ : Fin n) = e ⟨k - 1, by omega⟩ :=
        Fin.ext (by rw [Fin.val_mk]; exact hadj.symm)
      rw [heq]
      exact Finset.orderEmbOfFin_mem P hP _
    · intro q hq
      have hq' : q ∈ Set.range e := by
        rw [show Set.range e = (P : Set (Fin n)) from Finset.range_orderEmbOfFin P hP]; exact hq
      obtain ⟨a, ha⟩ := hq'
      have ha' : a ≤ ⟨k - 1, by omega⟩ := by
        rw [Fin.le_def]; have := a.2; simp; omega
      have h3 : e a ≤ e ⟨k - 1, by omega⟩ := e.monotone ha'
      have h4 : q.1 ≤ (e ⟨k - 1, by omega⟩).1 := by
        rw [← ha]
        exact Fin.le_def.mp h3
      have h5 : (e ⟨k - 1, by omega⟩).1 = p.1 + 1 := hadj
      calc q.1 ≤ (e ⟨k - 1, by omega⟩).1 := h4
        _ = p.1 + 1 := h5

open Classical in
/-- The sum of vincular pattern counts with adjacent last two letters equals a sum over
marked subsets whose two largest positions are adjacent. -/
lemma occSum_lastAdj {k n : ℕ} (hk : 2 ≤ k) (c : Equiv.Perm (Fin k) → ℂ) (s : Slots n) :
    (∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ)) =
      ∑ B : Fin n → Bool, if posAdj (posSet B) then appF (ffamOf k c) (mark n s B) else 0 := by
  classical
  let Q : (Fin k → Fin n) → Prop := fun idx => StrictMono idx ∧ adjIdx hk idx
  have hocc : ∀ pat : Equiv.Perm (Fin k),
      (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ) =
        ∑ idx : Fin k → Fin n,
          if LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s) idx then
            (1 : ℂ) else 0 := by
    intro pat
    unfold LehmerHomomesy.occGen
    rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin k → Fin n)))
      (p := LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s))
      (f := fun _ => (1 : ℂ))]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hL : (∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ)) =
      ∑ idx : Fin k → Fin n, ∑ pat : Equiv.Perm (Fin k),
        c pat * (if LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s) idx then
          (1 : ℂ) else 0) := by
    calc (∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ))
        = ∑ pat, ∑ idx : Fin k → Fin n,
            c pat * (if LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s) idx then
              (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun pat _ => ?_
          rw [hocc pat, Finset.mul_sum]
      _ = ∑ idx : Fin k → Fin n, ∑ pat : Equiv.Perm (Fin k),
            c pat * (if LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s) idx then
              (1 : ℂ) else 0) := Finset.sum_comm
  have hzero : ∀ idx ∉ Finset.univ.filter Q,
      (∑ pat : Equiv.Perm (Fin k),
        c pat * (if LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s) idx then
          (1 : ℂ) else 0)) = 0 := by
    intro idx hnot
    have hQ : ¬ Q idx := by simpa using hnot
    refine Finset.sum_eq_zero fun pat _ => ?_
    rw [if_neg, mul_zero]
    intro ho
    exact hQ ⟨ho.1, ((isOccGen_lastAdj_iff hk pat (patOf n s) ho.1).mp ho).2⟩
  have hbij : (∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool =>
        posAdj (posSet B) ∧ (posSet B).card = k), appF (ffamOf k c) (mark n s B)) =
      ∑ idx ∈ Finset.univ.filter Q, ∑ pat : Equiv.Perm (Fin k),
        c pat * (if LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) (patOf n s) idx then
          (1 : ℂ) else 0) := by
    refine Finset.sum_bij
      (fun B hB => ((posSet B).orderEmbOfFin (Finset.mem_filter.1 hB).2.2 : Fin k → Fin n))
      ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨hp, hcard⟩ := (Finset.mem_filter.1 hB).2
      have hmono : StrictMono ((posSet B).orderEmbOfFin hcard) :=
        ((posSet B).orderEmbOfFin hcard).strictMono
      have hadj : adjIdx hk ((posSet B).orderEmbOfFin hcard) :=
        (posAdj_iff_orderEmb hk hcard).mp hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono, hadj⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      have hP : posSet B₁ = posSet B₂ := by
        rw [← Finset.image_orderEmbOfFin_univ (posSet B₁) (Finset.mem_filter.1 hB₁).2.2,
          ← Finset.image_orderEmbOfFin_univ (posSet B₂) (Finset.mem_filter.1 hB₂).2.2, heq]
      funext p
      have hp : (B₁ p = true) ↔ (B₂ p = true) := by
        have := Finset.ext_iff.1 hP p
        simpa [posSet] using this
      cases h1 : B₁ p <;> cases h2 : B₂ p <;> simp_all
    · intro idx hidx
      have hQ : Q idx := by simpa using (Finset.mem_filter.1 hidx).2
      have hmono : StrictMono idx := hQ.1
      have hadj : adjIdx hk idx := hQ.2
      let B : Fin n → Bool := fun p => decide (p ∈ Finset.univ.image idx)
      have hPB : posSet B = Finset.univ.image idx := by
        ext p; simp [posSet, B]
      have hcard : (posSet B).card = k := by
        rw [hPB, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
          Fintype.card_fin]
      have huniq : (idx : Fin k → Fin n) = ((posSet B).orderEmbOfFin hcard : Fin k → Fin n) :=
        Finset.orderEmbOfFin_unique hcard
          (fun x => by rw [hPB]; exact Finset.mem_image_of_mem idx (Finset.mem_univ x)) hmono
      have hpos : posAdj (posSet B) := by
        rw [posAdj_iff_orderEmb hk hcard]
        rw [← huniq]
        exact hadj
      refine ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos, hcard⟩, ?_⟩
      exact huniq.symm
    · intro B hB
      obtain ⟨hp, hcard⟩ := (Finset.mem_filter.1 hB).2
      set idx := (posSet B).orderEmbOfFin hcard
      have hmono : StrictMono idx := idx.strictMono
      have hadj : adjIdx hk idx := (posAdj_iff_orderEmb hk hcard).mp hp
      obtain ⟨hcard', hpat, _⟩ := mark_sem n s B
      have hj : (mark n s B).1 = k := hcard'.symm.trans hcard
      have hocc := isOccGen_of_mark_sem s B (mark n s B).2.1 hcard' hpat hj
      have hpat_eq : appF (ffamOf k c) (mark n s B) =
          c (hj ▸ patOf (mark n s B).1 (mark n s B).2.1) := by
        simp [appF, ffamOf, hj]
      rw [hpat_eq]
      symm
      rw [Finset.sum_eq_single (hj ▸ patOf (mark n s B).1 (mark n s B).2.1)]
      · rw [if_pos ((isOccGen_lastAdj_iff hk _ (patOf n s) hmono).mpr ⟨hocc, hadj⟩), mul_one]
      · intro pat _ hne
        rw [if_neg, mul_zero]
        intro ho
        have hclass := ((isOccGen_lastAdj_iff hk pat (patOf n s) hmono).mp ho).1
        exact hne (perm_eq_of_lt_iff fun a b => by
          rw [← hclass.2.2 a b, hocc.2.2 a b])
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, ← Finset.sum_subset (Finset.filter_subset Q (Finset.univ : Finset (Fin k → Fin n)))
    (fun idx _ hnot => hzero idx hnot), ← hbij]
  have hsum : (∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool => posAdj (posSet B)),
        appF (ffamOf k c) (mark n s B)) =
      ∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool =>
        posAdj (posSet B) ∧ (posSet B).card = k), appF (ffamOf k c) (mark n s B) := by
    symm
    apply Finset.sum_subset
    · intro B hB
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hB).2.1⟩
    · intro B hB hnot
      have hpos : posAdj (posSet B) := (Finset.mem_filter.1 hB).2
      have hne : (posSet B).card ≠ k := fun h =>
        hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos, h⟩)
      obtain ⟨hcard, _, _⟩ := mark_sem n s B
      have hne' : (mark n s B).1 ≠ k := fun h => hne (hcard.trans h)
      simp [appF, ffamOf, hne']
  rw [← hsum]
  exact Finset.sum_filter (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun B => posAdj (posSet B)) (f := fun B => appF (ffamOf k c) (mark n s B))

/-- The Boolean masks agreeing with `B0 m` on the last `m` positions. -/
def agree {n m : ℕ} (hm : m ≤ n) (B : Fin n → Bool) : Prop :=
  ∀ p : Fin m, B ⟨p.1 + (n - m), by have := p.2; omega⟩ = B0 m p

/-- If `a < n - b` then `a + b < n`. -/
lemma add_lt_of_lt_sub {n a b : ℕ} (h : a < n - b) : a + b < n := by
  have hb : b ≤ n := by
    by_contra hc
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    omega
  have h1 := Nat.add_lt_add_right h b
  rwa [Nat.sub_add_cancel hb] at h1

/-- The witness of the adjacency property from an agreement with `B0 m`. -/
lemma agree_witness {n m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m) {B : Fin n → Bool}
    (h : agree hm B) :
    (⟨n - m, by omega⟩ : Fin n) ∈ posSet B ∧
      (⟨n - m + 1, by omega⟩ : Fin n) ∈ posSet B ∧
      ∀ q ∈ posSet B, q.1 ≤ n - m + 1 := by
  have hmem_of : ∀ p : Fin m, B ⟨p.1 + (n - m), by have := p.2; omega⟩ = B0 m p := h
  refine ⟨?_, ?_, ?_⟩
  · have h0 : B ⟨0 + (n - m), by have := (⟨0, by omega⟩ : Fin m).2; omega⟩ = B0 m ⟨0, by omega⟩ :=
      hmem_of ⟨0, by omega⟩
    have hB0 : B0 m ⟨0, by omega⟩ = true := by simp [B0]
    have he : (⟨0 + (n - m), by omega⟩ : Fin n) = ⟨n - m, by omega⟩ :=
      Fin.ext (Nat.zero_add (n - m))
    have hB : B ⟨n - m, by omega⟩ = true := by
      calc B ⟨n - m, by omega⟩ = B ⟨0 + (n - m), by omega⟩ := by rw [he]
        _ = B0 m ⟨0, by omega⟩ := h0
        _ = true := hB0
    simp [posSet, hB]
  · have h1 : B ⟨1 + (n - m), by have := (⟨1, by omega⟩ : Fin m).2; omega⟩ =
        B0 m ⟨1, by omega⟩ := hmem_of ⟨1, by omega⟩
    have hB0 : B0 m ⟨1, by omega⟩ = true := by simp [B0]
    have he : (⟨1 + (n - m), by omega⟩ : Fin n) = ⟨n - m + 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    have hB : B ⟨n - m + 1, by omega⟩ = true := by
      calc B ⟨n - m + 1, by omega⟩ = B ⟨1 + (n - m), by omega⟩ := by rw [he]
        _ = B0 m ⟨1, by omega⟩ := h1
        _ = true := hB0
    simp [posSet, hB]
  · intro q hq
    by_contra hc
    have hqB : B q = true := by simpa [posSet] using hq
    have hq_lt : q.1 < n := q.2
    have hq_gt : n - m + 1 < q.1 := by omega
    have hpos : n - m < q.1 := by omega
    let p' : Fin m := ⟨q.1 - (n - m), by omega⟩
    have hval : p'.1 + (n - m) = q.1 := by simp only [p']; omega
    have h' : B ⟨p'.1 + (n - m), by have := p'.2; omega⟩ = B0 m p' := hmem_of p'
    have he : (⟨p'.1 + (n - m), by have := p'.2; omega⟩ : Fin n) = q :=
      Fin.ext hval
    rw [he] at h'
    have hp2 : ¬ p'.1 < 2 := by simp only [p']; omega
    have hB0 : B0 m p' = false := by simp [B0, hp2]
    rw [hB0] at h'
    exact absurd h'.symm (by simp [hqB])

/-- A mask agrees with `B0 m` for some `m` exactly when its two largest marked positions are
adjacent. -/
lemma posAdj_iff_exists_agree {n : ℕ} (B : Fin n → Bool) :
    posAdj (posSet B) ↔ ∃ m : {m : ℕ // m ∈ Icc 2 n}, agree (mem_Icc.mp m.2).2 B := by
  constructor
  · rintro ⟨p, hp, hpP, hp1P, hmax⟩
    have hBp : B p = true := by simpa [posSet] using hpP
    have hBp1 : B ⟨p.1 + 1, hp⟩ = true := by simpa [posSet] using hp1P
    have hm2 : 2 ≤ n - p.1 := by omega
    have hmle : n - p.1 ≤ n := Nat.sub_le _ _
    refine ⟨⟨n - p.1, mem_Icc.mpr ⟨hm2, hmle⟩⟩, ?_⟩
    intro p'
    have hnm : n - (n - p.1) = p.1 := Nat.sub_sub_self (by omega)
    have hbound1 : p'.1 + p.1 < n := by
      apply add_lt_of_lt_sub
      have := p'.2
      omega
    have hq : (⟨p'.1 + (n - (n - p.1)), by have := p'.2; omega⟩ : Fin n) =
        (⟨p'.1 + p.1, hbound1⟩ : Fin n) := by
      apply Fin.ext
      simp only [Fin.val_mk]
      rw [hnm]
    rw [hq]
    simp only [B0]
    by_cases h0 : p'.1 = 0
    · have hlt : p'.1 < 2 := by omega
      rw [decide_eq_true hlt]
      have he : (⟨p'.1 + p.1, hbound1⟩ : Fin n) = p := by
        apply Fin.ext; simp only [Fin.val_mk]; rw [h0]; simp
      rw [he, hBp]
    · by_cases h1 : p'.1 = 1
      · have hlt : p'.1 < 2 := by omega
        rw [decide_eq_true hlt]
        have he : (⟨p'.1 + p.1, hbound1⟩ : Fin n) = ⟨p.1 + 1, hp⟩ := by
          apply Fin.ext; simp only [Fin.val_mk]; rw [h1]; omega
        rw [he, hBp1]
      · have hlt : ¬ p'.1 < 2 := by omega
        rw [decide_eq_false hlt]
        by_contra hc
        have hmem : (⟨p'.1 + p.1, hbound1⟩ : Fin n) ∈ posSet B := by
          simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using hc
        have hle := hmax _ hmem
        simp only [Fin.val_mk] at hle
        omega
  · rintro ⟨⟨m, hm⟩, hag⟩
    have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
    have hmn : m ≤ n := (mem_Icc.mp hm).2
    obtain ⟨hP, hQ, hmax⟩ := agree_witness hmn hm2 hag
    have hpos : n - m + 1 < n := by omega
    refine ⟨⟨n - m, by omega⟩, hpos, ?_, ?_, hmax⟩
    · exact hP
    · exact hQ

/-- At most one `m` places the last two marks in the same adjacent pair. -/
lemma agree_unique {n : ℕ} (B : Fin n → Bool) {m₁ m₂ : ℕ}
    (h₁ : m₁ ∈ Icc 2 n) (h₂ : m₂ ∈ Icc 2 n)
    (ha₁ : agree (mem_Icc.mp h₁).2 B) (ha₂ : agree (mem_Icc.mp h₂).2 B) : m₁ = m₂ := by
  have hmn₁ : m₁ ≤ n := (mem_Icc.mp h₁).2
  have hmn₂ : m₂ ≤ n := (mem_Icc.mp h₂).2
  have hm2₁ : 2 ≤ m₁ := (mem_Icc.mp h₁).1
  have hm2₂ : 2 ≤ m₂ := (mem_Icc.mp h₂).1
  obtain ⟨hP₁, hQ₁, hmax₁⟩ := agree_witness hmn₁ hm2₁ ha₁
  obtain ⟨hP₂, hQ₂, hmax₂⟩ := agree_witness hmn₂ hm2₂ ha₂
  have h1 : (⟨n - m₂ + 1, by omega⟩ : Fin n).1 ≤ n - m₁ + 1 := hmax₁ _ hQ₂
  have h2 : (⟨n - m₁ + 1, by omega⟩ : Fin n).1 ≤ n - m₂ + 1 := hmax₂ _ hQ₁
  simp only [Fin.val_mk] at h1 h2
  omega

open Classical in
/-- Splitting the sum over masks with adjacent last two marks by the position of the second
last mark. -/
lemma sum_posAdj_split {n : ℕ} (F : (Fin n → Bool) → ℂ) :
    (∑ B : Fin n → Bool, if posAdj (posSet B) then F B else 0) =
      ∑ m : {m : ℕ // m ∈ Icc 2 n}, ∑ B : Fin n → Bool,
        if agree (mem_Icc.mp m.2).2 B then F B else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hp : posAdj (posSet B)
  · obtain ⟨⟨m₀, hm₀⟩, hag⟩ := (posAdj_iff_exists_agree B).mp hp
    rw [if_pos hp]
    rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
    · rw [if_pos hag]
    · intro m hm hne
      rw [if_neg]
      intro hc
      exact hne (Subtype.ext (agree_unique B m.2 hm₀ hc hag))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hp]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro hc
    exact hp ((posAdj_iff_exists_agree B).mpr ⟨m, hc⟩)

open Classical in
/-- The weighted sum over words whose mask is fixed to `B0'` on the last `m` positions. -/
lemma sum_prefix_mark_ge (W : ℕ → ℕ → ℂ) (Φ : FFam) (m n : ℕ) (hmn : m ≤ n)
    (B0' : Fin m → Bool) :
    (∑ s : Slots n, weight W n s *
        ∑ B : Fin n → Bool, if ∀ p : Fin m,
          B ⟨p.1 + (n - m), by have := p.2; omega⟩ = B0' p
          then appF Φ (mark n s B) else 0) =
      (((n.factorial : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)⁻¹) *
        ∑ t : Slots m, weight W m t * appF (runB W (n - m) n Φ) (mark m t B0') := by
  obtain ⟨x, rfl⟩ : ∃ x, n = m + x := ⟨n - m, by omega⟩
  have hx : m + x - m = x := by omega
  have hcond : ∀ B : Fin (m + x) → Bool,
      ((∀ p : Fin m, B ⟨p.1 + (m + x - m), by have := p.2; omega⟩ = B0' p) ↔
       (∀ p : Fin m, B ⟨p.1 + x, by have := p.2; omega⟩ = B0' p)) := by
    intro B
    refine forall_congr' fun p => ?_
    have he : (⟨p.1 + (m + x - m), by have := p.2; omega⟩ : Fin (m + x)) =
        ⟨p.1 + x, by have := p.2; omega⟩ := by
      apply Fin.ext
      show p.1 + (m + x - m) = p.1 + x
      rw [hx]
    rw [he]
  have hsumB : ∀ s : Slots (m + x),
      (∑ B : Fin (m + x) → Bool, if ∀ p : Fin m,
          B ⟨p.1 + (m + x - m), by have := p.2; omega⟩ = B0' p
          then appF Φ (mark (m + x) s B) else 0) =
      ∑ B : Fin (m + x) → Bool, if ∀ p : Fin m,
          B ⟨p.1 + x, by have := p.2; omega⟩ = B0' p
          then appF Φ (mark (m + x) s B) else 0 := by
    intro s
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases h : (∀ p : Fin m, B ⟨p.1 + x, by have := p.2; omega⟩ = B0' p)
    · rw [if_pos ((hcond B).mpr h), if_pos h]
    · rw [if_neg (fun hc => h ((hcond B).mp hc)), if_neg h]
  rw [Finset.sum_congr rfl fun s _ => by rw [hsumB s]]
  rw [Finset.sum_congr rfl fun s _ => by
    rw [show weight W (m + x) s * (∑ B : Fin (m + x) → Bool, if ∀ p : Fin m,
          B ⟨p.1 + x, by have := p.2; omega⟩ = B0' p
          then appF Φ (mark (m + x) s B) else 0) =
        weight W (m + x) s * appF (preOp m x s Φ) (mark m (tailOf m x s) B0') from by
      rw [mark_split Φ m x s B0']]]
  rw [hx]
  exact sum_prefix_runB W m B0' x Φ

/-- **Counting identity.** The weighted sum of vincular pattern counts whose last two letters
are adjacent equals the sum of the averaged recursion terms obtained by forcing the last two
marked letters to the adjacent places with `m` and `m - 1` ranks. -/
theorem sum_weight_vinc {k n : ℕ} (hk : 2 ≤ k) (W : ℕ → ℕ → ℂ)
    (c : Equiv.Perm (Fin k) → ℂ) :
    ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ s : Slots n, (∏ p : Fin n, W (n - p.1) (entry n s p)) *
        ∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ) =
      ∑ m ∈ Finset.Icc 2 n, (∏ N ∈ Finset.Icc 1 (m - 2), (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N, W N l) *
        avg (m - 1) (W (m - 1))
          (only 1 (avg m (W m) (only 2 (runB W (n - m) n (ffamOf k c))))) 0 () (fun _ => m - 2) := by
  classical
  let Φ : FFam := ffamOf k c
  let R : ℕ → ℂ := fun m =>
    (∏ N ∈ Finset.Icc 1 (m - 2), (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N, W N l) *
      avg (m - 1) (W (m - 1))
        (only 1 (avg m (W m) (only 2 (runB W (n - m) n Φ)))) 0 () (fun _ => m - 2)
  have hL : (∑ s : Slots n, (∏ p : Fin n, W (n - p.1) (entry n s p)) *
        ∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ)) =
      ∑ s : Slots n, weight W n s *
        ∑ B : Fin n → Bool, if posAdj (posSet B) then appF Φ (mark n s B) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := occSum_lastAdj hk c s
    rw [h]
    rfl
  have hterm : ∀ m : {m : ℕ // m ∈ Finset.Icc 2 n},
      (∑ s : Slots n, weight W n s *
        ∑ B : Fin n → Bool,
          if agree (mem_Icc.mp m.2).2 B then appF Φ (mark n s B) else 0) =
      ((n.factorial : ℕ) : ℂ) * R m.1 := by
    intro m
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp m.2
    have h1 : (∑ s : Slots n, weight W n s *
        ∑ B : Fin n → Bool, if agree hm2 B then appF Φ (mark n s B) else 0) =
        (((n.factorial : ℕ) : ℂ) * ((m.1.factorial : ℕ) : ℂ)⁻¹) *
          ∑ t : Slots m.1, weight W m.1 t *
            appF (runB W (n - m.1) n Φ) (mark m.1 t (B0 m.1)) := by
      have h0 := sum_prefix_mark_ge W Φ m.1 n hm2 (B0 m.1)
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases h : agree hm2 B
      · exact (if_pos h).trans (if_pos h).symm
      · exact (if_neg h).trans (if_neg h).symm
    have hR : R m.1 = ((m.1.factorial : ℕ) : ℂ)⁻¹ * (∑ t : Slots m.1, weight W m.1 t *
          appF (runB W (n - m.1) n Φ) (mark m.1 t (B0 m.1))) := by
      rw [show R m.1 = _ from rfl]
      exact (sum_tail_B0 W m.1 hm1 (runB W (n - m.1) n Φ)).symm
    have hmfac : ((m.1.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero m.1)
    have h2' : (∑ t : Slots m.1, weight W m.1 t *
          appF (runB W (n - m.1) n Φ) (mark m.1 t (B0 m.1))) =
        ((m.1.factorial : ℕ) : ℂ) * R m.1 := by
      calc (∑ t : Slots m.1, weight W m.1 t *
            appF (runB W (n - m.1) n Φ) (mark m.1 t (B0 m.1)))
          = (((m.1.factorial : ℕ) : ℂ) * ((m.1.factorial : ℕ) : ℂ)⁻¹) *
              (∑ t : Slots m.1, weight W m.1 t *
                appF (runB W (n - m.1) n Φ) (mark m.1 t (B0 m.1))) := by
              rw [mul_inv_cancel₀ hmfac, one_mul]
        _ = ((m.1.factorial : ℕ) : ℂ) * (((m.1.factorial : ℕ) : ℂ)⁻¹ *
              (∑ t : Slots m.1, weight W m.1 t *
                appF (runB W (n - m.1) n Φ) (mark m.1 t (B0 m.1)))) := by ring
        _ = ((m.1.factorial : ℕ) : ℂ) * R m.1 := by rw [← hR]
    rw [h1, h2']
    calc (((n.factorial : ℕ) : ℂ) * ((m.1.factorial : ℕ) : ℂ)⁻¹) *
          (((m.1.factorial : ℕ) : ℂ) * R m.1)
        = ((n.factorial : ℕ) : ℂ) *
            ((((m.1.factorial : ℕ) : ℂ)⁻¹ * ((m.1.factorial : ℕ) : ℂ)) * R m.1) := by ring
      _ = ((n.factorial : ℕ) : ℂ) * R m.1 := by rw [inv_mul_cancel₀ hmfac, one_mul]
  calc ((n.factorial : ℕ) : ℂ)⁻¹ *
        ∑ s : Slots n, (∏ p : Fin n, W (n - p.1) (entry n s p)) *
          ∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) (patOf n s) : ℂ)
      = ((n.factorial : ℕ) : ℂ)⁻¹ *
          ∑ s : Slots n, weight W n s *
            ∑ B : Fin n → Bool, if posAdj (posSet B) then appF Φ (mark n s B) else 0 := by
        rw [hL]
    _ = ((n.factorial : ℕ) : ℂ)⁻¹ *
          ∑ s : Slots n, weight W n s *
            ∑ m : {m : ℕ // m ∈ Finset.Icc 2 n}, ∑ B : Fin n → Bool,
              if agree (mem_Icc.mp m.2).2 B then appF Φ (mark n s B) else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sum_posAdj_split (F := fun B => appF Φ (mark n s B))]
    _ = ((n.factorial : ℕ) : ℂ)⁻¹ *
          ∑ m : {m : ℕ // m ∈ Finset.Icc 2 n}, ∑ s : Slots n, weight W n s *
            ∑ B : Fin n → Bool, if agree (mem_Icc.mp m.2).2 B then appF Φ (mark n s B) else 0 := by
        congr 1
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ((n.factorial : ℕ) : ℂ)⁻¹ *
          ∑ m : {m : ℕ // m ∈ Finset.Icc 2 n}, ((n.factorial : ℕ) : ℂ) * R m.1 := by
        congr 1
        exact Finset.sum_congr rfl fun m _ => hterm m
    _ = ((n.factorial : ℕ) : ℂ)⁻¹ *
          (((n.factorial : ℕ) : ℂ) * ∑ m : {m : ℕ // m ∈ Finset.Icc 2 n}, R m.1) := by
        congr 1
        rw [Finset.mul_sum]
    _ = ∑ m : {m : ℕ // m ∈ Finset.Icc 2 n}, R m.1 := by
        have hnfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_ne_zero n)
        rw [← mul_assoc, inv_mul_cancel₀ hnfac, one_mul]
    _ = ∑ m ∈ Finset.Icc 2 n, R m := by
        exact Finset.sum_coe_sort (Finset.Icc 2 n) R

end LehmerLim
