import Proofs.LehmerChar_Bulk

/-!
The sum of the tail coefficients for the mask `1 ⋯ 1 0 1`.

A placement is given by the start `j` of the first block and the start `s` of
the final pair. Only `s = n - 2` and `s = n - 3` contribute. When the first
block lies left of the window, the coefficient does not depend on `j` and is
given by the bulk sums; the remaining `2 D - 5` placements are bounded
trivially. This bounds `n` in terms of the bulk sums.
-/

namespace LehmerHomomesy

open Finset

theorem pow_ite_sg (p : Prop) [Decidable p] :
    (-1 : ℚ) ^ (if p then 1 else 0) = ((sg p : ℤ) : ℚ) := by
  by_cases h : p
  · rw [if_pos h, sg_pos h]; norm_num
  · rw [if_neg h, sg_neg h]; norm_num

theorem phiDR_eq_prod {r D : ℕ} (h2 : 2 ≤ D) (q : Fin D → Fin r) (ρ : Equiv.Perm (Fin r)) :
    phiDR h2 q ρ = ((sg (ρ (q ⟨D - 1, by omega⟩) < ρ (q ⟨D - 2, by omega⟩)) *
      ∏ o : Fin (D - 1), sg (ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩)) : ℤ) : ℚ) := by
  unfold phiDR
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum, pow_ite_sg]
  push_cast
  congr 1
  exact Finset.prod_congr rfl fun o _ => pow_ite_sg _

theorem phiDR_A {r t : ℕ} (h2 : 2 ≤ t + 3) (q : Fin (t + 3) → Fin r) (ρ : Equiv.Perm (Fin r)) :
    phiDR h2 q ρ = (((∏ i : Fin t, sg (ρ (q ⟨i.1 + 1, by omega⟩) < ρ (q ⟨0, by omega⟩))) *
      (sg (ρ (q ⟨t + 2, by omega⟩) < ρ (q ⟨t + 1, by omega⟩)) *
        (sg (ρ (q ⟨t + 1, by omega⟩) < ρ (q ⟨0, by omega⟩)) *
          sg (ρ (q ⟨t + 2, by omega⟩) < ρ (q ⟨0, by omega⟩)))) : ℤ) : ℚ) := by
  rw [phiDR_eq_prod]
  congr 1
  have h : (∏ o : Fin (t + 3 - 1), sg (ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩))) =
      ∏ o : Fin (t + 1 + 1), sg (ρ (q ⟨o.1 + 1, by omega⟩) < ρ (q ⟨0, by omega⟩)) := rfl
  rw [h, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  change sg (ρ (q ⟨t + 2, _⟩) < ρ (q ⟨t + 1, _⟩)) * _ = _
  ring

theorem phiDR_B {r t : ℕ} (h2 : 2 ≤ t + 4) (q : Fin (t + 4) → Fin r) (ρ : Equiv.Perm (Fin r)) :
    phiDR h2 q ρ = (((∏ i : Fin t, sg (ρ (q ⟨i.1 + 1, by omega⟩) < ρ (q ⟨0, by omega⟩))) *
      (sg (ρ (q ⟨t + 3, by omega⟩) < ρ (q ⟨t + 2, by omega⟩)) *
        (sg (ρ (q ⟨t + 1, by omega⟩) < ρ (q ⟨0, by omega⟩)) *
          sg (ρ (q ⟨t + 2, by omega⟩) < ρ (q ⟨0, by omega⟩)) *
          sg (ρ (q ⟨t + 3, by omega⟩) < ρ (q ⟨0, by omega⟩)))) : ℤ) : ℚ) := by
  rw [phiDR_eq_prod]
  congr 1
  have h : (∏ o : Fin (t + 4 - 1), sg (ρ (q ⟨o.1 + 1, by have := o.2; omega⟩) < ρ (q ⟨0, by omega⟩))) =
      ∏ o : Fin (t + 1 + 1 + 1), sg (ρ (q ⟨o.1 + 1, by omega⟩) < ρ (q ⟨0, by omega⟩)) := rfl
  rw [h, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  change sg (ρ (q ⟨t + 3, _⟩) < ρ (q ⟨t + 2, _⟩)) * _ = _
  ring

theorem posTailD_eq_posOfIdxD {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (t : ℕ) (ht : t < D)
    (a : Fin k) (h : (idx a).1 = n - D + t) : posTailD hn idx t ht = posOfIdxD hn idx a := by
  apply (tailEmbD hn idx).injective
  rw [tailEmbD_apply_posOfIdxD, tailEmbD_apply_posTailD]
  exact Fin.ext h.symm

theorem posTailD_inj {n k D : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) {t s : ℕ} (ht : t < D)
    (hs : s < D) (h : posTailD hn idx t ht = posTailD hn idx s hs) : t = s := by
  by_contra hne
  exact posTailD_ne hn idx t s ht hs hne h

/-- The coefficient of a placement whose first block lies left of the window
and whose final pair sits at the last two positions. -/
theorem coeff_bulkA {n k D t : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) (hDt : D = t + 3)
    (hk : 2 ≤ k) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) (hs : StrictMono idx)
    (h1 : (idx ⟨k - 2, by omega⟩).1 = n - 2) (h2 : (idx ⟨k - 1, by omega⟩).1 = n - 1)
    (h3 : ∀ a : Fin k, a.1 + 2 < k → (idx a).1 < n - D) :
    tailCoeffD hD (by omega) hn pat idx =
      ((sumA t k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1 : ℤ) : ℚ) /
        ((k + D - 2).factorial : ℚ) := by
  classical
  have hcase : ∀ a : Fin k, (idx a).1 < n - D ∨ (idx a).1 = n - 2 ∨ (idx a).1 = n - 1 := by
    intro a
    rcases Nat.lt_or_ge (a.1 + 2) k with h | h
    · exact Or.inl (h3 a h)
    · have ha := a.2
      rcases (by omega : a.1 = k - 2 ∨ a.1 = k - 1) with h' | h'
      · exact Or.inr (Or.inl (by rw [← h1]; exact congrArg (fun b => (idx b).1) (Fin.ext h')))
      · exact Or.inr (Or.inr (by rw [← h2]; exact congrArg (fun b => (idx b).1) (Fin.ext h')))
  have hused : usedTailD D idx = {D - 2, D - 1} := by
    ext s
    unfold usedTailD
    rw [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hs, a, ha⟩
      rcases hcase a with h | h | h <;> omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, _, by rw [h1]; omega⟩
      · exact ⟨by omega, _, by rw [h2]; omega⟩
  have hr : tailCardD hn idx = k + D - 2 := by
    rw [tailCardD_eq_add hn idx hs, hused, card_pair (by omega)]
  have hnot : ∀ s, s < D - 2 → ¬ UsesTailD D idx s := by
    rintro s hs ⟨a, ha⟩
    rcases hcase a with h | h | h <;> omega
  have hne : ∀ s (h : s < D - 2) a, posTailD hn idx s (by omega) ≠ posOfIdxD hn idx a :=
    fun s h a he => posOfIdxD_ne_posTailD hn idx s (by omega) (hnot s h) a he.symm
  have key := sum_bulkA (r := tailCardD hn idx) (t := t) (by rw [hr]; omega) pat
    ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
    (fun i : Fin t => posTailD hn idx (i.1 + 1) (by omega)) (posTailD hn idx 0 (by omega))
    (posOfIdxD hn idx)
    (fun i j h => Fin.ext (by have := posTailD_inj hn idx _ _ h; omega))
    (posOfIdxD_injective hn idx hs)
    (fun i h => by have := posTailD_inj hn idx _ _ h; omega)
    (fun i a => hne _ (by omega) a) (fun a h => hne 0 (by omega) a h.symm)
  have hsum : (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
      summandRD (by omega : 2 ≤ D) hn pat idx ρ) =
      ((sumA t k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1 : ℤ) : ℚ) := by
    rw [← key, Int.cast_sum]
    refine sum_congr rfl fun ρ _ => ?_
    unfold summandRD
    split_ifs with hm
    · subst hDt
      rw [phiDR_A]
      have e1 := posTailD_eq_posOfIdxD hn idx (t + 1) (by omega) ⟨k - 2, by omega⟩
        (by rw [h1]; omega)
      have e2 := posTailD_eq_posOfIdxD hn idx (t + 2) (by omega) ⟨k - 1, by omega⟩
        (by rw [h2]; omega)
      unfold windowEmbD
      simp only
      rw [e1, e2]
    · simp
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx, hsum, hr]

/-- The coefficient of a placement whose first block lies left of the window
and whose final pair is followed by one free position. -/
theorem coeff_bulkB {n k D t : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) (hDt : D = t + 4)
    (hk : 2 ≤ k) (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) (hs : StrictMono idx)
    (h1 : (idx ⟨k - 2, by omega⟩).1 = n - 3) (h2 : (idx ⟨k - 1, by omega⟩).1 = n - 2)
    (h3 : ∀ a : Fin k, a.1 + 2 < k → (idx a).1 < n - D) :
    tailCoeffD hD (by omega) hn pat idx =
      ((sumB t k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1 : ℤ) : ℚ) /
        ((k + D - 2).factorial : ℚ) := by
  classical
  have hcase : ∀ a : Fin k, (idx a).1 < n - D ∨ (idx a).1 = n - 3 ∨ (idx a).1 = n - 2 := by
    intro a
    rcases Nat.lt_or_ge (a.1 + 2) k with h | h
    · exact Or.inl (h3 a h)
    · have ha := a.2
      rcases (by omega : a.1 = k - 2 ∨ a.1 = k - 1) with h' | h'
      · exact Or.inr (Or.inl (by rw [← h1]; exact congrArg (fun b => (idx b).1) (Fin.ext h')))
      · exact Or.inr (Or.inr (by rw [← h2]; exact congrArg (fun b => (idx b).1) (Fin.ext h')))
  have hused : usedTailD D idx = {D - 3, D - 2} := by
    ext s
    unfold usedTailD
    rw [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hs, a, ha⟩
      rcases hcase a with h | h | h <;> omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, _, by rw [h1]; omega⟩
      · exact ⟨by omega, _, by rw [h2]; omega⟩
  have hr : tailCardD hn idx = k + D - 2 := by
    rw [tailCardD_eq_add hn idx hs, hused, card_pair (by omega)]
  have hnot : ∀ s, s < D → s ≠ D - 3 → s ≠ D - 2 → ¬ UsesTailD D idx s := by
    rintro s hs h h' ⟨a, ha⟩
    rcases hcase a with h | h | h <;> omega
  have hne : ∀ s (h : s < D) (_ : s ≠ D - 3) (_ : s ≠ D - 2) a,
      posTailD hn idx s h ≠ posOfIdxD hn idx a :=
    fun s h h' h'' a he => posOfIdxD_ne_posTailD hn idx s h (hnot s h h' h'') a he.symm
  have key := sum_bulkB (r := tailCardD hn idx) (t := t) (by rw [hr]; omega) pat
    ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
    (fun i : Fin t => posTailD hn idx (i.1 + 1) (by omega)) (posTailD hn idx 0 (by omega))
    (posTailD hn idx (t + 3) (by omega)) (posOfIdxD hn idx)
    (fun i j h => Fin.ext (by have := posTailD_inj hn idx _ _ h; omega))
    (posOfIdxD_injective hn idx hs)
    (fun i h => by have := posTailD_inj hn idx _ _ h; omega)
    (fun i h => by have := posTailD_inj hn idx _ _ h; omega)
    (fun i a => hne _ (by omega) (by omega) (by omega) a)
    (fun a h => hne 0 (by omega) (by omega) (by omega) a h.symm)
    (fun a h => hne (t + 3) (by omega) (by omega) (by omega) a h.symm)
    (fun h => by have := posTailD_inj hn idx _ _ h; omega)
  have hsum : (∑ ρ : Equiv.Perm (Fin (tailCardD hn idx)),
      summandRD (by omega : 2 ≤ D) hn pat idx ρ) =
      ((sumB t k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1 : ℤ) : ℚ) := by
    rw [← key, Int.cast_sum]
    refine sum_congr rfl fun ρ _ => ?_
    unfold summandRD
    split_ifs with hm
    · subst hDt
      rw [phiDR_B]
      have e1 := posTailD_eq_posOfIdxD hn idx (t + 1) (by omega) ⟨k - 2, by omega⟩
        (by rw [h1]; omega)
      have e2 := posTailD_eq_posOfIdxD hn idx (t + 2) (by omega) ⟨k - 1, by omega⟩
        (by rw [h2]; omega)
      unfold windowEmbD
      simp only
      rw [e1, e2]
    · simp
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx, hsum, hr]

/-! ### Placements -/

/-- Placement with first block starting at `j` and final pair starting at `s`. -/
def pl {n k : ℕ} (hn : 0 < n) (j s : ℕ) (a : Fin k) : Fin n :=
  if h : (if a.1 + 2 < k then j + a.1 else s + (a.1 + 2 - k)) < n then ⟨_, h⟩ else ⟨0, hn⟩

theorem pl_val {n k : ℕ} (hn : 0 < n) {j s : ℕ} (hs : s + 2 ≤ n) (hj : j + (k - 2) ≤ s)
    (a : Fin k) : (pl hn j s a : Fin n).1 = if a.1 + 2 < k then j + a.1 else s + (a.1 + 2 - k) := by
  unfold pl
  rw [dif_pos]
  have := a.2
  split_ifs <;> omega

theorem sum_placements {n k : ℕ} (hn : 0 < n) (hk : 4 ≤ k) (adj : Fin (k - 1) → Bool)
    (hb : ∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) (hx : adj ⟨k - 3, by omega⟩ = false)
    (hy : adj ⟨k - 2, by omega⟩ = true) (f : (Fin k → Fin n) → ℚ) (s : ℕ) (hs : s + 2 ≤ n)
    [DecidablePred fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx] :
    ∑ idx ∈ (univ.filter fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx).filter
        (fun idx => (idx ⟨k - 2, by omega⟩).1 = s), f idx =
      ∑ j ∈ range (s + 3 - k), f (pl hn j s) := by
  have hblock : ∀ idx : Fin k → Fin n, Respects adj idx → ∀ i (hi : i + 2 < k),
      (idx ⟨i, by omega⟩).1 = (idx ⟨0, by omega⟩).1 + i := by
    intro idx hidx i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hidx ⟨i, by omega⟩ (hb _ (by simp only; omega)), ih (by omega)]
      omega
  symm
  refine sum_nbij' (fun j => pl hn j s) (fun idx => (idx ⟨0, by omega⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    have hv := pl_val (k := k) hn hs (j := j) (by omega)
    rw [mem_filter, mem_filter]
    refine ⟨⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro a b hab
      rw [Fin.lt_def, hv, hv]
      have h1 := a.2
      have h2 := b.2
      rw [Fin.lt_def] at hab
      split_ifs <;> omega
    · intro i hi
      rw [hv, hv]
      have h1 := i.2
      have h2 : i.1 ≠ k - 3 := by
        intro h
        rw [show i = ⟨k - 3, by omega⟩ from Fin.ext h, hx] at hi
        exact Bool.false_ne_true hi
      simp only
      split_ifs <;> omega
    · rw [hv]
      simp only
      rw [if_neg (by omega)]
      omega
  · intro idx hidx
    rw [mem_filter, mem_filter] at hidx
    obtain ⟨⟨-, hmono, hres⟩, hlast⟩ := hidx
    rw [mem_range]
    have h1 := hblock idx hres (k - 3) (by omega)
    have h2 : (idx ⟨k - 3, by omega⟩).1 < (idx ⟨k - 2, by omega⟩).1 :=
      hmono (by rw [Fin.lt_def]; simp only; omega)
    omega
  · intro j hj
    rw [mem_range] at hj
    rw [pl_val hn hs (by omega), if_pos (by simp only; omega)]
    rfl
  · intro idx hidx
    rw [mem_filter, mem_filter] at hidx
    obtain ⟨⟨-, hmono, hres⟩, hlast⟩ := hidx
    have h1 := hblock idx hres (k - 3) (by omega)
    have h2 : (idx ⟨k - 3, by omega⟩).1 < (idx ⟨k - 2, by omega⟩).1 :=
      hmono (by rw [Fin.lt_def]; simp only; omega)
    have h3 := hres ⟨k - 2, by omega⟩ hy
    simp only at h3
    funext a
    apply Fin.ext
    rw [pl_val hn hs (by omega)]
    have ha := a.2
    split_ifs with h
    · exact (hblock idx hres a.1 h).symm
    · rcases (by omega : a.1 = k - 2 ∨ a.1 = k - 1) with h' | h'
      · rw [show a = ⟨k - 2, by omega⟩ from Fin.ext h', hlast]
        simp only
        omega
      · rw [show a = ⟨k - 2 + 1, by omega⟩ from Fin.ext (by simp only; omega), h3, hlast]
        simp only
        omega
  · intro j _
    rfl

theorem abs_sum_sub_le {N M : ℕ} (f : ℕ → ℚ) (c B : ℚ) (hc : ∀ j < M, f j = c)
    (hB : ∀ j, j < M + N → |f j| ≤ B) : |∑ j ∈ range (M + N), f j - M * c| ≤ N * B := by
  rw [sum_range_add, sum_congr rfl fun j hj => hc j (mem_range.1 hj), sum_const, card_range,
    nsmul_eq_mul, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul (range N) (fun x => |f (M + x)|) B
    fun x hx => hB _ (by have := mem_range.1 hx; omega)
  rwa [card_range, nsmul_eq_mul] at h

/-- Homomesy for the mask `1 ⋯ 1 0 1` bounds the bulk sums. -/
theorem slope_bound {n k D M : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hk : 4 ≤ k)
    (hM : n = k + M + (D - 3)) (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hb : ∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) (hx : adj ⟨k - 3, by omega⟩ = false)
    (hy : adj ⟨k - 2, by omega⟩ = true)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    (M : ℤ) * |sumA (D - 3) k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1 +
        sumB (D - 4) k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1| * k.factorial ≤
      (2 * D - 5 : ℤ) * (k + D - 2).factorial := by
  classical
  have hn : D ≤ n := by omega
  have hn0 : 0 < n := by omega
  have h0 := sum_tailCoeffD_eq_zero_of_homomesic hD hD4 hn pat adj hhom
  set F := univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx) with hF
  set f := tailCoeffD hD (by omega : 2 ≤ D) hn pat with hf
  set A := sumA (D - 3) k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1
  set B := sumB (D - 4) k (pat ⟨k - 2, by omega⟩).1 (pat ⟨k - 1, by omega⟩).1
  have hsplit : ∑ idx ∈ F, f idx =
      ∑ idx ∈ F.filter (fun idx => (idx ⟨k - 2, by omega⟩).1 = n - 2), f idx +
        ∑ idx ∈ F.filter (fun idx => (idx ⟨k - 2, by omega⟩).1 = n - 3), f idx := by
    rw [sum_filter (s := F), sum_filter (s := F), ← sum_add_distrib]
    refine sum_congr rfl fun idx hidx => ?_
    rw [hF, mem_filter] at hidx
    obtain ⟨-, hmono, hres⟩ := hidx
    have h3 := hres ⟨k - 2, by omega⟩ hy
    simp only at h3
    have h4 := (idx ⟨k - 2 + 1, by omega⟩).2
    by_cases h1 : (idx ⟨k - 2, by omega⟩).1 = n - 2
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : (idx ⟨k - 2, by omega⟩).1 = n - 3
      · rw [if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        have hle : ∀ a : Fin k, (idx a).1 < n - 2 := by
          intro a
          have := hmono.monotone (show a ≤ ⟨k - 2 + 1, by omega⟩ by
            rw [Fin.le_def]; simp only; have := a.2; omega)
          rw [Fin.le_def] at this
          omega
        refine tailCoeffD_eq_zero_of_not_use hD hD4 hn pat idx hmono ?_ ?_
        · rintro ⟨a, ha⟩
          have := hle a
          omega
        · rintro ⟨a, ha⟩
          have := hle a
          omega
  have hmonoPl : ∀ j s, s + 2 ≤ n → j + (k - 2) ≤ s → StrictMono (pl (k := k) hn0 j s) := by
    intro j s hs hj a b hab
    rw [Fin.lt_def, pl_val hn0 hs hj, pl_val hn0 hs hj]
    have h1 := a.2
    have h2 := b.2
    rw [Fin.lt_def] at hab
    split_ifs <;> omega
  rw [hsplit, sum_placements hn0 hk adj hb hx hy f (n - 2) (by omega),
    sum_placements hn0 hk adj hb hx hy f (n - 3) (by omega),
    show n - 2 + 3 - k = M + (D - 2) by omega, show n - 3 + 3 - k = M + (D - 3) by omega] at h0
  have hA := abs_sum_sub_le (N := D - 2) (M := M) (fun j => f (pl hn0 j (n - 2)))
    ((A : ℚ) / ((k + D - 2).factorial : ℚ)) (1 / (k.factorial : ℚ))
    (by
      intro j hj
      have hv := pl_val (k := k) hn0 (s := n - 2) (by omega) (j := j) (by omega)
      refine coeff_bulkA hD hD4 hn (by omega) (by omega) pat _
        (hmonoPl _ _ (by omega) (by omega)) ?_ ?_ ?_
      · rw [hv]; simp only; rw [if_neg (by omega)]; omega
      · rw [hv]; simp only; rw [if_neg (by omega)]; omega
      · intro a ha
        rw [hv, if_pos ha]; omega)
    (fun j hj => abs_tailCoeffD_le hD hD4 hn pat _ (hmonoPl _ _ (by omega) (by omega)))
  have hB := abs_sum_sub_le (N := D - 3) (M := M) (fun j => f (pl hn0 j (n - 3)))
    ((B : ℚ) / ((k + D - 2).factorial : ℚ)) (1 / (k.factorial : ℚ))
    (by
      intro j hj
      have hv := pl_val (k := k) hn0 (s := n - 3) (by omega) (j := j) (by omega)
      refine coeff_bulkB hD hD4 hn (by omega) (by omega) pat _
        (hmonoPl _ _ (by omega) (by omega)) ?_ ?_ ?_
      · rw [hv]; simp only; rw [if_neg (by omega)]; omega
      · rw [hv]; simp only; rw [if_neg (by omega)]; omega
      · intro a ha
        rw [hv, if_pos ha]; omega)
    (fun j hj => abs_tailCoeffD_le hD hD4 hn pat _ (hmonoPl _ _ (by omega) (by omega)))
  have hk0 : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hr0 : (0 : ℚ) < (k + D - 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hsum : |(M : ℚ) * ((A : ℚ) + B) / ((k + D - 2).factorial : ℚ)| ≤
      (2 * D - 5 : ℚ) * (1 / (k.factorial : ℚ)) := by
    have e : (M : ℚ) * ((A : ℚ) + B) / ((k + D - 2).factorial : ℚ) =
        -((∑ j ∈ range (M + (D - 2)), f (pl hn0 j (n - 2)) -
            M * ((A : ℚ) / ((k + D - 2).factorial : ℚ))) +
          (∑ j ∈ range (M + (D - 3)), f (pl hn0 j (n - 3)) -
            M * ((B : ℚ) / ((k + D - 2).factorial : ℚ)))) := by
      linear_combination h0
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add hA hB).trans (le_of_eq ?_))
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [abs_div, abs_of_pos hr0, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ M),
    div_le_iff₀ hr0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hk0] at hsum
  exact_mod_cast hsum

end LehmerHomomesy
