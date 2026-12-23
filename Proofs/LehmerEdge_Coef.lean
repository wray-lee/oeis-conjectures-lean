import Proofs.LehmerEdge_Val

/-!
The coefficient of a placement for a window of arbitrary length `D`.

Let `a` be the number of pattern letters to the left of position `n - D`. The
coefficient is a signed combination of values attached to single pattern
letters: the letter at `n - D` if the placement uses that position, and the
`a` letters to its left if it does not.
-/

namespace LehmerHomomesy

open Finset

/-- Product of comparison signs with the pattern letters of index at least `a`. -/
noncomputable def fw {k : ℕ} (pat : Equiv.Perm (Fin k)) (a x : ℕ) : ℤ :=
  ∏ i ∈ univ.filter (fun i : Fin k => a ≤ i.1), sg ((pat i).1 < x)

/-- Value of the letter `v` when a free letter follows the pattern, whose last
letter is `u`. -/
noncomputable def val1 (t k v u : ℕ) : ℤ :=
  ∑ x ∈ range (k + 1), sg (x ≤ u) * (sg (x ≤ v) * G t (k + 1) (if x ≤ v then v + 1 else v))

section

variable {n k D a : ℕ} (hn : D ≤ n) (idx : Fin k → Fin n) (hs : StrictMono idx)

theorem posTailD_lt_posOfIdxD (h0 : 0 < D) (i : Fin k) :
    posTailD hn idx 0 h0 < posOfIdxD hn idx i ↔ n - D < (idx i).1 := by
  rw [← (tailEmbD hn idx).lt_iff_lt, tailEmbD_apply_posOfIdxD, tailEmbD_apply_posTailD, Fin.lt_def]
  rfl

theorem posTailD_lt (h0 : 0 < D) (t : ℕ) (ht : t < D) :
    posTailD hn idx 0 h0 < posTailD hn idx t ht ↔ 0 < t := by
  rw [← (tailEmbD hn idx).lt_iff_lt, tailEmbD_apply_posTailD, tailEmbD_apply_posTailD, Fin.lt_def]
  simp only
  omega

theorem exists_posTailD (x : Fin (tailCardD hn idx)) (hx : ∀ i, posOfIdxD hn idx i ≠ x) :
    ∃ t, ∃ ht : t < D, x = posTailD hn idx t ht := by
  have hmem : tailEmbD hn idx x ∈ tailFinsetD hn idx := orderEmbOfFin_mem _ _ _
  unfold tailFinsetD at hmem
  rcases mem_union.1 hmem with h | h
  · obtain ⟨i, -, hi⟩ := mem_image.1 h
    refine absurd ((tailEmbD hn idx).injective ?_) (hx i)
    rw [tailEmbD_apply_posOfIdxD, hi]
  · rw [mem_tailD hn] at h
    have h2 := (tailEmbD hn idx x).2
    refine ⟨(tailEmbD hn idx x).1 - (n - D), by omega, (tailEmbD hn idx).injective ?_⟩
    rw [tailEmbD_apply_posTailD]
    apply Fin.ext
    simp only
    omega

theorem gt_posTailD (h0 : 0 < D) (x : Fin (tailCardD hn idx)) (h : posTailD hn idx 0 h0 < x) :
    ∃ t, ∃ ht : t < D, 0 < t ∧ x = posTailD hn idx t ht := by
  rw [← (tailEmbD hn idx).lt_iff_lt, tailEmbD_apply_posTailD, Fin.lt_def] at h
  simp only at h
  have h2 := (tailEmbD hn idx x).2
  refine ⟨(tailEmbD hn idx x).1 - (n - D), by omega, by omega, (tailEmbD hn idx).injective ?_⟩
  rw [tailEmbD_apply_posTailD]
  apply Fin.ext
  simp only
  omega

theorem phiDR_window (h2 : 2 ≤ D) (ρ : Equiv.Perm (Fin (tailCardD hn idx))) :
    phiDR h2 (windowEmbD hn idx) ρ =
      ((sg (ρ (posTailD hn idx (D - 1) (by omega)) < ρ (posTailD hn idx (D - 2) (by omega))) *
        ∏ x ∈ univ.filter (posTailD hn idx 0 (by omega) < ·),
          sg (ρ x < ρ (posTailD hn idx 0 (by omega))) : ℤ) : ℚ) := by
  classical
  rw [phiDR_eq_prod]
  congr 2
  have hset : univ.filter (posTailD hn idx 0 (by omega) < ·) =
      univ.image (fun o : Fin (D - 1) => posTailD hn idx (o.1 + 1) (by have := o.2; omega)) := by
    ext x
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨t, ht, h0, rfl⟩ := gt_posTailD hn idx (by omega) x h
      refine ⟨⟨t - 1, by omega⟩, mem_univ _, ?_⟩
      congr 1
      simp only
      omega
    · rintro ⟨o, -, rfl⟩
      exact ⟨mem_univ _, (posTailD_lt hn idx (by omega) _ _).2 (Nat.succ_pos _)⟩
  rw [hset, prod_image]
  · rfl
  · intro o _ o' _ h
    have := posTailD_inj hn idx _ _ h
    exact Fin.ext (by omega)

include hs

theorem tailCardD_eq_of_left (ha : a ≤ k) (hleft : ∀ i : Fin k, (idx i).1 < n - D ↔ i.1 < a) :
    tailCardD hn idx = a + D := by
  have h1 := tailCardD_eq_add hn idx hs
  have h2 := nonTailCountD_add_card_usedTailD hn idx hs
  have h3 : nonTailCountD D idx = a := by
    unfold nonTailCountD
    rw [filter_congr fun i _ => hleft i]
    have h : (univ.filter fun i : Fin k => i.1 < a).card = min k a := Fin.card_filter_val_lt
    rw [h, min_eq_right ha]
  omega

end

open Classical in
/-- The match condition with the sign of the last two letters. -/
noncomputable def Phi0 {k : ℕ} (h2 : 2 ≤ k) (pat : Equiv.Perm (Fin k))
    (R : Fin k → Fin k → Prop) : ℤ :=
  if ∀ i j, R i j ↔ pat i < pat j then
    sg (R ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩) else 0

open Classical in
/-- The match condition with the sign of a free letter against the last letter. -/
noncomputable def Phi1 {k : ℕ} (h2 : 2 ≤ k) (pat : Equiv.Perm (Fin k))
    (R : Fin (k + 1) → Fin (k + 1) → Prop) : ℤ :=
  if ∀ i j : Fin k, R i.succ j.succ ↔ pat i < pat j then
    sg (R 0 (Fin.succ ⟨k - 1, by omega⟩)) else 0

theorem sum_core0 {k : ℕ} (h2 : 2 ≤ k) (pat : Equiv.Perm (Fin k)) (X : Equiv.Perm (Fin k) → ℤ) :
    ∑ τ : Equiv.Perm (Fin k), Phi0 h2 pat (fun i j => τ i < τ j) * X τ =
      sg (pat ⟨k - 1, by omega⟩ < pat ⟨k - 2, by omega⟩) * X pat := by
  classical
  unfold Phi0
  simp only [ite_mul, zero_mul]
  exact sum_match pat fun τ => sg (τ ⟨k - 1, by omega⟩ < τ ⟨k - 2, by omega⟩) * X τ

theorem sum_core1 {k : ℕ} (h2 : 2 ≤ k) (pat : Equiv.Perm (Fin k))
    (X : Equiv.Perm (Fin (k + 1)) → ℤ) :
    ∑ τ : Equiv.Perm (Fin (k + 1)), Phi1 h2 pat (fun i j => τ i < τ j) * X τ =
      ∑ x : Fin (k + 1), sg (x.1 ≤ (pat ⟨k - 1, by omega⟩).1) * X (insertFirst x pat) := by
  classical
  rw [sum_perm_succ]
  refine sum_congr rfl fun x _ => ?_
  unfold Phi1
  simp only [insertFirst_zero, insertFirst_succ, Fin.succAbove_lt_succAbove_iff, ite_mul, zero_mul,
    lt_succAbove_iff_val]
  exact sum_match pat fun τ => sg (x.1 ≤ (τ ⟨k - 1, by omega⟩).1) * X (insertFirst x τ)

theorem card_filter_ge {k a : ℕ} (ha : a ≤ k) :
    (univ.filter fun i : Fin k => a ≤ i.1).card = k - a := by
  have h1 : (univ.filter fun i : Fin k => i.1 < a).card = min k a := Fin.card_filter_val_lt
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun i => i.1 < a)
  rw [h1, min_eq_right ha, card_univ, Fintype.card_fin] at h2
  rw [filter_congr fun i _ => (not_lt (a := i.1) (b := a)).symm]
  omega

/-- The factor of the letter itself is trivial. -/
theorem fw_self {k : ℕ} (pat : Equiv.Perm (Fin k)) (a : Fin k) :
    ∏ i ∈ univ.filter (fun i : Fin k => a.1 < i.1), sg (pat i < pat a) =
      fw pat a.1 (pat a).1 := by
  unfold fw
  refine prod_subset (fun i hi => ?_) fun i hi hi' => ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.le⟩
  · have h1 := (mem_filter.1 hi).2
    have h2 : ¬ a.1 < i.1 := fun h => hi' (mem_filter.2 ⟨mem_univ _, h⟩)
    have : i = a := Fin.ext (by omega)
    subst this
    exact sg_neg (lt_irrefl _)

section

variable {n k D a : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) (hk : 2 ≤ k)
  (pat : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) (hs : StrictMono idx)

include hs in
theorem le_tailCardD : k ≤ tailCardD hn idx := by
  have := Fintype.card_le_of_injective _ (posOfIdxD_injective hn idx hs)
  rwa [Fintype.card_fin, Fintype.card_fin] at this

include hs in
theorem lt_tailCardD (x : Fin (tailCardD hn idx)) (hx : ∀ i, posOfIdxD hn idx i ≠ x) :
    k + 1 ≤ tailCardD hn idx := by
  have h : Function.Injective (Fin.cons x (posOfIdxD hn idx) : Fin (k + 1) → _) := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨i, hi⟩ => hx i hi, posOfIdxD_injective hn idx hs⟩
  have := Fintype.card_le_of_injective _ h
  rwa [Fintype.card_fin, Fintype.card_fin] at this

include hs in
/-- Position `n - D` carries letter `a`; the last two letters sit at the end. -/
theorem coeff_used0 (ha : a < k) (hleft : ∀ i : Fin k, (idx i).1 < n - D ↔ i.1 < a)
    (hp : (idx ⟨a, ha⟩).1 = n - D) (h1 : (idx ⟨k - 2, by omega⟩).1 = n - 2)
    (h2 : (idx ⟨k - 1, by omega⟩).1 = n - 1) :
    tailCoeffD hD (by omega) hn pat idx =
      ((sg (pat ⟨k - 1, by omega⟩ < pat ⟨k - 2, by omega⟩) *
        (fw pat a (pat ⟨a, ha⟩).1 * G (a + D - k) k (pat ⟨a, ha⟩).1) : ℤ) : ℚ) /
        ((a + D).factorial : ℚ) := by
  classical
  have hr := tailCardD_eq_of_left hn idx hs ha.le hleft
  have hle := le_tailCardD hn idx hs
  have hz0 := posTailD_eq_posOfIdxD hn idx 0 (by omega) ⟨a, ha⟩ (by rw [hp]; omega)
  have e1 := posTailD_eq_posOfIdxD hn idx (D - 1) (by omega) ⟨k - 1, by omega⟩ (by rw [h2]; omega)
  have e2 := posTailD_eq_posOfIdxD hn idx (D - 2) (by omega) ⟨k - 2, by omega⟩ (by rw [h1]; omega)
  have key := (sum_used (t := a + D - k) (by omega) (posOfIdxD hn idx)
    (posOfIdxD_injective hn idx hs) ⟨a, ha⟩ (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := exists_posTailD hn idx x hx
      rw [← hz0, posTailD_lt hn idx (by omega)]
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      exact hx _ hz0.symm) (Phi0 hk pat)).trans (sum_core0 hk pat _)
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx]
  congr 1
  · have hset : (univ.filter fun i => posOfIdxD hn idx ⟨a, ha⟩ < posOfIdxD hn idx i) =
        univ.filter fun i : Fin k => a < i.1 :=
      filter_congr fun i _ => by rw [posOfIdxD_lt_iff hn idx hs, Fin.lt_def]
    rw [hset, fw_self pat ⟨a, ha⟩] at key
    rw [← key, Int.cast_sum]
    refine sum_congr rfl fun ρ _ => ?_
    unfold summandRD MatchesR Phi0
    split_ifs with hm
    · rw [phiDR_window hn idx (by omega), e1, e2, hz0]
      simp only [mul_comm]
    · simp
  · rw [hr]

include hs in
/-- Position `n - D` is free; the last two letters sit at the end. -/
theorem coeff_unused0 (ha : a ≤ k) (hleft : ∀ i : Fin k, (idx i).1 < n - D ↔ i.1 < a)
    (hp : ∀ i, (idx i).1 ≠ n - D) (h1 : (idx ⟨k - 2, by omega⟩).1 = n - 2)
    (h2 : (idx ⟨k - 1, by omega⟩).1 = n - 1) :
    tailCoeffD hD (by omega) hn pat idx =
      ((sg (pat ⟨k - 1, by omega⟩ < pat ⟨k - 2, by omega⟩) *
        ∑ i ∈ univ.filter (fun i : Fin k => i.1 < a),
          fw pat a (pat i).1 * G (a + D - k - 1) k (pat i).1 : ℤ) : ℚ) /
        ((a + D).factorial : ℚ) := by
  classical
  have hr := tailCardD_eq_of_left hn idx hs ha hleft
  have hzc : ∀ i, posOfIdxD hn idx i ≠ posTailD hn idx 0 (by omega) :=
    posOfIdxD_ne_posTailD hn idx 0 (by omega) fun ⟨i, hi⟩ => hp i (by omega)
  have hle := lt_tailCardD hn idx hs _ hzc
  have e1 := posTailD_eq_posOfIdxD hn idx (D - 1) (by omega) ⟨k - 1, by omega⟩ (by rw [h2]; omega)
  have e2 := posTailD_eq_posOfIdxD hn idx (D - 2) (by omega) ⟨k - 2, by omega⟩ (by rw [h1]; omega)
  have hset : (univ.filter fun i => posTailD hn idx 0 (by omega) < posOfIdxD hn idx i) =
      univ.filter fun i : Fin k => a ≤ i.1 :=
    filter_congr fun i _ => by
      rw [posTailD_lt_posOfIdxD]
      have := hleft i
      have := hp i
      omega
  have key := (sum_unused (t := a + D - k - 1) (by omega) (posOfIdxD hn idx)
    (posOfIdxD_injective hn idx hs) (posTailD hn idx 0 (by omega)) hzc (by
      intro x hx hx0
      obtain ⟨t, ht, rfl⟩ := exists_posTailD hn idx x hx
      rw [posTailD_lt hn idx (by omega)]
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      exact hx0 rfl) (by
      rw [hset, card_filter_ge ha]
      obtain ⟨d, hd⟩ := hD
      exact ⟨d - 1, by omega⟩) (Phi0 hk pat)).trans (sum_core0 hk pat _)
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx]
  congr 1
  · have hc : (univ.filter fun i : Fin k => a ≤ i.1)ᶜ = univ.filter fun i : Fin k => i.1 < a := by
      ext i; simp
    rw [hset, hc] at key
    unfold fw
    simp only [Fin.lt_def] at key ⊢
    rw [← key, Int.cast_sum]
    refine sum_congr rfl fun ρ _ => ?_
    unfold summandRD MatchesR Phi0
    simp only [Fin.lt_def]
    split_ifs with hm
    · rw [phiDR_window hn idx (by omega), e1, e2]
      simp only [mul_comm, Fin.lt_def]
    · simp
  · rw [hr]

include hs in
/-- Position `n - D` carries letter `a`; the last letter sits at `n - 2`. -/
theorem coeff_used1 (ha : a < k) (hleft : ∀ i : Fin k, (idx i).1 < n - D ↔ i.1 < a)
    (hp : (idx ⟨a, ha⟩).1 = n - D) (h2 : (idx ⟨k - 1, by omega⟩).1 = n - 2) :
    tailCoeffD hD (by omega) hn pat idx =
      ((fw pat a (pat ⟨a, ha⟩).1 *
        val1 (a + D - k - 1) k (pat ⟨a, ha⟩).1 (pat ⟨k - 1, by omega⟩).1 : ℤ) : ℚ) /
        ((a + D).factorial : ℚ) := by
  classical
  have hr := tailCardD_eq_of_left hn idx hs ha.le hleft
  have hlast : ∀ i, (idx i).1 ≤ n - 2 := by
    intro i
    rw [← h2]
    exact hs.monotone (Fin.le_def.2 (by simp only; omega))
  have hlc : ∀ i, posOfIdxD hn idx i ≠ posTailD hn idx (D - 1) (by omega) :=
    posOfIdxD_ne_posTailD hn idx (D - 1) (by omega) fun ⟨i, hi⟩ => by have := hlast i; omega
  have hle := lt_tailCardD hn idx hs _ hlc
  have hz0 := posTailD_eq_posOfIdxD hn idx 0 (by omega) ⟨a, ha⟩ (by rw [hp]; omega)
  have e2 := posTailD_eq_posOfIdxD hn idx (D - 2) (by omega) ⟨k - 1, by omega⟩ (by rw [h2]; omega)
  have key := (sum_used (t := a + D - k - 1) (N := k + 1) (by omega)
    (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx))
    (by rw [Fin.cons_injective_iff]
        exact ⟨fun ⟨i, hi⟩ => hlc i hi, posOfIdxD_injective hn idx hs⟩) (Fin.succ ⟨a, ha⟩) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := exists_posTailD hn idx x fun i => by
        have := hx i.succ
        rwa [Fin.cons_succ] at this
      rw [Fin.cons_succ, ← hz0, posTailD_lt hn idx (by omega)]
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      have := hx (Fin.succ ⟨a, ha⟩)
      rw [Fin.cons_succ] at this
      exact this hz0.symm) (Phi1 hk pat)).trans (sum_core1 hk pat _)
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx]
  congr 1
  · have hset : (univ.filter fun i => posOfIdxD hn idx ⟨a, ha⟩ < posOfIdxD hn idx i) =
        univ.filter fun i : Fin k => a < i.1 :=
      filter_congr fun i _ => by rw [posOfIdxD_lt_iff hn idx hs, Fin.lt_def]
    have hval : ∑ x : Fin (k + 1), sg (x.1 ≤ (pat ⟨k - 1, by omega⟩).1) *
        ((∏ i ∈ univ.filter (fun i : Fin (k + 1) =>
          (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
            Fin (k + 1) → Fin (tailCardD hn idx)) (Fin.succ ⟨a, ha⟩) <
          (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
            Fin (k + 1) → Fin (tailCardD hn idx)) i),
          sg (insertFirst x pat i < insertFirst x pat (Fin.succ ⟨a, ha⟩))) *
          G (a + D - k - 1) (k + 1) (insertFirst x pat (Fin.succ ⟨a, ha⟩)).1) =
        fw pat a (pat ⟨a, ha⟩).1 *
          val1 (a + D - k - 1) k (pat ⟨a, ha⟩).1 (pat ⟨k - 1, by omega⟩).1 := by
      unfold val1
      rw [← Fin.sum_univ_eq_sum_range (fun x => sg (x ≤ (pat ⟨k - 1, by omega⟩).1) *
        (sg (x ≤ (pat ⟨a, ha⟩).1) * G (a + D - k - 1) (k + 1)
          (if x ≤ (pat ⟨a, ha⟩).1 then (pat ⟨a, ha⟩).1 + 1 else (pat ⟨a, ha⟩).1))) (k + 1), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_filter, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, insertFirst_zero, insertFirst_succ,
        Fin.succAbove_lt_succAbove_iff, lt_succAbove_iff_val, succAbove_val']
      rw [← prod_filter, hset, fw_self pat ⟨a, ha⟩, if_pos]
      · ring
      · rw [← hz0, posTailD_lt hn idx (by omega)]
        omega
    rw [hval] at key
    rw [← key, Int.cast_sum]
    refine sum_congr rfl fun ρ _ => ?_
    unfold summandRD MatchesR Phi1
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs with hm
    · rw [phiDR_window hn idx (by omega), e2, hz0]
      simp only [mul_comm]
    · simp
  · rw [hr]

include hs in
/-- Position `n - D` is free; the last letter sits at `n - 2`. -/
theorem coeff_unused1 (ha : a ≤ k) (hleft : ∀ i : Fin k, (idx i).1 < n - D ↔ i.1 < a)
    (hp : ∀ i, (idx i).1 ≠ n - D) (h2 : (idx ⟨k - 1, by omega⟩).1 = n - 2) :
    tailCoeffD hD (by omega) hn pat idx =
      ((∑ i ∈ univ.filter (fun i : Fin k => i.1 < a), fw pat a (pat i).1 *
        val1 (a + D - k - 2) k (pat i).1 (pat ⟨k - 1, by omega⟩).1 : ℤ) : ℚ) /
        ((a + D).factorial : ℚ) := by
  classical
  have hr := tailCardD_eq_of_left hn idx hs ha hleft
  have hlast : ∀ i, (idx i).1 ≤ n - 2 := by
    intro i
    rw [← h2]
    exact hs.monotone (Fin.le_def.2 (by simp only; omega))
  have hlc : ∀ i, posOfIdxD hn idx i ≠ posTailD hn idx (D - 1) (by omega) :=
    posOfIdxD_ne_posTailD hn idx (D - 1) (by omega) fun ⟨i, hi⟩ => by have := hlast i; omega
  have hzc : ∀ i, posOfIdxD hn idx i ≠ posTailD hn idx 0 (by omega) :=
    posOfIdxD_ne_posTailD hn idx 0 (by omega) fun ⟨i, hi⟩ => hp i (by omega)
  have hzl : posTailD hn idx (D - 1) (by omega) ≠ posTailD hn idx 0 (by omega) := fun h => by
    have := posTailD_inj hn idx _ _ h
    omega
  have hinj : Function.Injective (Fin.cons (posTailD hn idx (D - 1) (by omega))
      (posOfIdxD hn idx) : Fin (k + 1) → Fin (tailCardD hn idx)) := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨i, hi⟩ => hlc i hi, posOfIdxD_injective hn idx hs⟩
  have hzc' : ∀ i, (Fin.cons (posTailD hn idx (D - 1) (by omega))
      (posOfIdxD hn idx) : Fin (k + 1) → Fin (tailCardD hn idx)) i ≠
        posTailD hn idx 0 (by omega) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; exact hzl
    · rw [Fin.cons_succ]; exact hzc j
  have hle : k + 1 + 1 ≤ tailCardD hn idx := by
    have h : Function.Injective (Fin.cons (posTailD hn idx 0 (by omega))
        (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
          Fin (k + 1) → Fin (tailCardD hn idx)) : Fin (k + 1 + 1) → _) := by
      rw [Fin.cons_injective_iff]
      exact ⟨fun ⟨i, hi⟩ => hzc' i hi, hinj⟩
    have := Fintype.card_le_of_injective _ h
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  have e2 := posTailD_eq_posOfIdxD hn idx (D - 2) (by omega) ⟨k - 1, by omega⟩ (by rw [h2]; omega)
  have hiff : ∀ i : Fin k, posTailD hn idx 0 (by omega) < posOfIdxD hn idx i ↔ a ≤ i.1 := by
    intro i
    rw [posTailD_lt_posOfIdxD]
    have := hleft i
    have := hp i
    omega
  have h0l : posTailD hn idx 0 (by omega) < posTailD hn idx (D - 1) (by omega) :=
    (posTailD_lt hn idx (by omega) _ _).2 (by omega)
  have hcard : (univ.filter fun i : Fin (k + 1) => posTailD hn idx 0 (by omega) <
      (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
        Fin (k + 1) → Fin (tailCardD hn idx)) i).card = k - a + 1 := by
    rw [card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hiff]
    rw [if_pos h0l, ← card_filter, card_filter_ge ha, add_comm]
  have key := (sum_unused (t := a + D - k - 2) (N := k + 1) (by omega)
    (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx)) hinj
    (posTailD hn idx 0 (by omega)) hzc' (by
      intro x hx hx0
      obtain ⟨t, ht, rfl⟩ := exists_posTailD hn idx x fun i => by
        have := hx i.succ
        rwa [Fin.cons_succ] at this
      rw [posTailD_lt hn idx (by omega)]
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      exact hx0 rfl) (by
      rw [hcard]
      obtain ⟨d, hd⟩ := hD
      exact ⟨d - 1, by omega⟩) (Phi1 hk pat)).trans (sum_core1 hk pat _)
  rw [tailCoeffD_eq_div_sum hD hD4 hn pat idx]
  congr 1
  · have hval : ∑ x : Fin (k + 1), sg (x.1 ≤ (pat ⟨k - 1, by omega⟩).1) *
        ∑ i ∈ (univ.filter (fun i : Fin (k + 1) => posTailD hn idx 0 (by omega) <
          (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
            Fin (k + 1) → Fin (tailCardD hn idx)) i))ᶜ,
          (∏ j ∈ univ.filter (fun i : Fin (k + 1) => posTailD hn idx 0 (by omega) <
            (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
              Fin (k + 1) → Fin (tailCardD hn idx)) i),
            sg (insertFirst x pat j < insertFirst x pat i)) *
          G (a + D - k - 2) (k + 1) (insertFirst x pat i).1 =
        ∑ i ∈ univ.filter (fun i : Fin k => i.1 < a), fw pat a (pat i).1 *
          val1 (a + D - k - 2) k (pat i).1 (pat ⟨k - 1, by omega⟩).1 := by
      have hstep : ∀ x : Fin (k + 1), sg (x.1 ≤ (pat ⟨k - 1, by omega⟩).1) *
        ∑ i ∈ (univ.filter (fun i : Fin (k + 1) => posTailD hn idx 0 (by omega) <
          (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
            Fin (k + 1) → Fin (tailCardD hn idx)) i))ᶜ,
          (∏ j ∈ univ.filter (fun i : Fin (k + 1) => posTailD hn idx 0 (by omega) <
            (Fin.cons (posTailD hn idx (D - 1) (by omega)) (posOfIdxD hn idx) :
              Fin (k + 1) → Fin (tailCardD hn idx)) i),
            sg (insertFirst x pat j < insertFirst x pat i)) *
          G (a + D - k - 2) (k + 1) (insertFirst x pat i).1 =
        ∑ i ∈ univ.filter (fun i : Fin k => i.1 < a), fw pat a (pat i).1 *
          (sg (x.1 ≤ (pat ⟨k - 1, by omega⟩).1) * (sg (x.1 ≤ (pat i).1) *
            G (a + D - k - 2) (k + 1) (if x.1 ≤ (pat i).1 then (pat i).1 + 1 else (pat i).1))) := by
        intro x
        rw [compl_filter, sum_filter, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hiff, h0l, not_true_eq_false, if_false, zero_add,
          not_le]
        rw [← sum_filter, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [prod_filter, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, insertFirst_zero, insertFirst_succ, hiff,
          Fin.succAbove_lt_succAbove_iff, lt_succAbove_iff_val, succAbove_val']
        rw [← prod_filter, if_pos h0l]
        unfold fw
        simp only [Fin.lt_def]
        ring
      rw [sum_congr rfl fun x _ => hstep x, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      congr 1
      unfold val1
      rw [← Fin.sum_univ_eq_sum_range (fun x => sg (x ≤ (pat ⟨k - 1, by omega⟩).1) *
        (sg (x ≤ (pat i).1) * G (a + D - k - 2) (k + 1)
          (if x ≤ (pat i).1 then (pat i).1 + 1 else (pat i).1))) (k + 1)]
    rw [hval] at key
    rw [← key, Int.cast_sum]
    refine sum_congr rfl fun ρ _ => ?_
    unfold summandRD MatchesR Phi1
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs with hm
    · rw [phiDR_window hn idx (by omega), e2]
      simp only [mul_comm]
    · simp
  · rw [hr]

end

end LehmerHomomesy
