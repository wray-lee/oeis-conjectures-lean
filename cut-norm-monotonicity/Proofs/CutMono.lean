import Papers.arxiv_2406_04728.OpenProblems
import Proofs.CutTab

/-!
# The norm of a weighted cut function is not monotone in the edge weights

Open Problem 1 of Section 8 of Bérczi, Gehér, Imolay, Lovász and Schwarcz, *Monotonic
decompositions of submodular set functions* (arXiv:2406.04728), asks whether the minimum
`‖d_w‖₊` of `φ₁(V)` over the monotonic sum-decompositions `d_w = φ₁ + φ₂` of a weighted graph cut
function is monotone in the nonnegative edge weights `w`. It is not: on seven vertices there are
weights with values in `{0, 1, 2}` and norm `19`, and the norm becomes `77/4` when an edge of
weight `1` is deleted.
-/

open MeasureTheory Papers.arxiv_2406_04728 Finset

universe u

namespace CutMono

section Bits

variable {V : Type*} (ι : Fin 7 ↪ V)

open Classical in
/-- The bit mask of the trace of `X` on the seven chosen vertices. -/
noncomputable def mask (X : Set V) : ℕ := Nat.ofBits fun i : Fin 7 ↦ decide (ι i ∈ X)

/-- The set of chosen vertices with bit mask `x`. -/
def ofMask (x : ℕ) : Set V := {v | ∃ i : Fin 7, ι i = v ∧ x.testBit i = true}

theorem mask_lt (X : Set V) : mask ι X < 128 := Nat.ofBits_lt_two_pow _

theorem testBit_mask (X : Set V) (i : Fin 7) : (mask ι X).testBit i = true ↔ ι i ∈ X := by
  classical
  unfold mask
  rw [Nat.testBit_ofBits_lt _ _ i.2]
  simp

theorem eq_of_bits {x y : ℕ} (hx : x < 128) (hy : y < 128)
    (h : ∀ i : Fin 7, x.testBit i = y.testBit i) : x = y := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < 7
  · exact h ⟨i, hi⟩
  · have h7 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx h7), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy h7)]

theorem mask_union (X Y : Set V) : mask ι (X ∪ Y) = mask ι X ||| mask ι Y := by
  refine eq_of_bits (mask_lt ι _) (Nat.or_lt_two_pow (n := 7) (mask_lt ι X) (mask_lt ι Y)) fun i ↦ ?_
  rw [Bool.eq_iff_iff, testBit_mask, Nat.testBit_or, Bool.or_eq_true, testBit_mask, testBit_mask]
  rfl

theorem mask_inter (X Y : Set V) : mask ι (X ∩ Y) = mask ι X &&& mask ι Y := by
  refine eq_of_bits (mask_lt ι _) (Nat.and_lt_two_pow (n := 7) _ (mask_lt ι Y)) fun i ↦ ?_
  rw [Bool.eq_iff_iff, testBit_mask, Nat.testBit_and, Bool.and_eq_true, testBit_mask, testBit_mask]
  rfl

theorem mem_ofMask (x : ℕ) (i : Fin 7) : ι i ∈ ofMask ι x ↔ x.testBit i = true := by
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [← ι.injective hj]
  · exact fun h ↦ ⟨i, rfl, h⟩

theorem mask_ofMask {x : ℕ} (hx : x < 128) : mask ι (ofMask ι x) = x :=
  eq_of_bits (mask_lt ι _) hx fun i ↦ by rw [Bool.eq_iff_iff, testBit_mask, mem_ofMask]

theorem ofMask_union (x y : ℕ) : ofMask ι x ∪ ofMask ι y = ofMask ι (x ||| y) := by
  ext v
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;> exact ⟨i, hi, by simp [Nat.testBit_or, h]⟩
  · rintro ⟨i, hi, h⟩
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.imp (fun h ↦ ⟨i, hi, h⟩) fun h ↦ ⟨i, hi, h⟩

theorem ofMask_inter (x y : ℕ) : ofMask ι x ∩ ofMask ι y = ofMask ι (x &&& y) := by
  ext v
  constructor
  · rintro ⟨⟨i, hi, h⟩, ⟨j, hj, h'⟩⟩
    obtain rfl : i = j := ι.injective (hi.trans hj.symm)
    exact ⟨i, hi, by simp [Nat.testBit_and, h, h']⟩
  · rintro ⟨i, hi, h⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact ⟨⟨i, hi, h.1⟩, ⟨i, hi, h.2⟩⟩

theorem ofMask_zero : ofMask ι 0 = ∅ := by
  ext v
  simp [ofMask]

end Bits

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] (ι : Fin 7 ↪ V)

/-- The edge weights of the example on a vertex set containing the seven chosen vertices. -/
noncomputable def wt (t : ℕ) (e : Sym2 V) : ℝ :=
  ((pairs t).map fun p ↦ if s(ι p.1, ι p.2.1) = e then (p.2.2 : ℝ) else 0).sum

theorem pairs_ne (t : ℕ) : ∀ p ∈ pairs t, p.1 ≠ p.2.1 := by
  intro p hp
  unfold pairs at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact (by decide : (0 : Fin 7) ≠ 1)
  · clear * - hp
    revert p
    decide

theorem wt_nonneg (t : ℕ) (e : Sym2 V) : 0 ≤ wt ι t e := by
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem wt_le (e : Sym2 V) : wt ι 0 e ≤ wt ι 1 e := by
  unfold wt pairs
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
  refine add_le_add ?_ le_rfl
  dsimp only
  split_ifs <;> norm_num

theorem sum_edges (l : List (Fin 7 × Fin 7 × ℕ)) (hl : ∀ p ∈ l, p.1 ≠ p.2.1)
    (s : Finset (Sym2 V)) (hs : ∀ e, ¬ e.IsDiag → e ∈ s) (c : Sym2 V → Prop) [DecidablePred c] :
    (∑ e ∈ s, if c e then (l.map fun p ↦
      if s(ι p.1, ι p.2.1) = e then (p.2.2 : ℝ) else 0).sum else 0) =
      (l.map fun p ↦ if c s(ι p.1, ι p.2.1) then (p.2.2 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]
    have hp : s(ι p.1, ι p.2.1) ∈ s := hs _ fun h ↦
      hl p List.mem_cons_self (ι.injective (Sym2.mk_isDiag_iff.1 h))
    rw [← Finset.sum_ite_eq_of_mem s s(ι p.1, ι p.2.1)
      (fun e ↦ if c e then (p.2.2 : ℝ) else 0) hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : c e <;> by_cases h2 : s(ι p.1, ι p.2.1) = e <;> simp [h1, h2]

theorem graphCut_wt (t : ℕ) (X : Set V) :
    graphCut (⊤ : SimpleGraph V) (wt ι t) X = cutN t (mask ι X) := by
  classical
  rw [graphCut_apply]
  have h := sum_edges ι (pairs t) (pairs_ne t) (⊤ : SimpleGraph V).edgeFinset
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v => simpa using he) (isCutEdge X)
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr (by congr!) fun e _ ↦ ?_
    by_cases hc : isCutEdge X e <;> simp [hc, wt]
  · unfold cutN
    rw [Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    have h1 := testBit_mask ι X p.1
    have h2 := testBit_mask ι X p.2.1
    simp only [Function.comp_apply, isCutEdge_mk_iff, ← h1, ← h2]
    cases (mask ι X).testBit p.1 <;> cases (mask ι X).testBit p.2.1 <;> simp

/-- Upper bound from a checked table. -/
theorem norm_le {t D : ℕ} (hD : 0 < D) {F : ℕ} (hF : Good t D F) :
    sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) (wt ι t)) ≤ (ent F 127 : ℝ) / D := by
  obtain ⟨h0, hm, hs⟩ := hF
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hu : mask ι (Set.univ : Set V) = 127 :=
    eq_of_bits (mask_lt ι _) (by norm_num) fun i ↦ by
      rw [Bool.eq_iff_iff, testBit_mask]
      simpa using (by decide : ∀ i : Fin 7, Nat.testBit 127 i = true) i
  have he : mask ι (∅ : Set V) = 0 :=
    eq_of_bits (mask_lt ι _) (by norm_num) fun i ↦ by
      rw [Bool.eq_iff_iff, testBit_mask]
      simp
  have key := sumDecompMin_le_of_isSumDecompOn (α := V) isSetAlgebra_univ
    (φ := graphCut (⊤ : SimpleGraph V) (wt ι t))
    (φ₁ := fun X ↦ (ent F (mask ι X) : ℝ) / D)
    (φ₂ := fun X ↦ (cutN t (mask ι X) : ℝ) - (ent F (mask ι X) : ℝ) / D)
  have key' := key ?_
  · simpa only [hu] using key'
  · refine ⟨fun A _ B _ ↦ ?_, fun A _ B _ ↦ ?_, fun A _ B _ h ↦ ?_, fun A _ B _ h ↦ ?_, ?_, ?_,
      fun X _ ↦ ?_⟩
    · have := (hs _ (mask_lt ι A) _ (mask_lt ι B)).1
      simp only [mask_union, mask_inter]
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) hD'.le
    · have := (hs _ (mask_lt ι A) _ (mask_lt ι B)).2
      simp only [mask_union, mask_inter]
      have h' : (D : ℝ) * cutN t (mask ι A ||| mask ι B) + D * cutN t (mask ι A &&& mask ι B) +
          ent F (mask ι A) + ent F (mask ι B) ≤ D * cutN t (mask ι A) +
          D * cutN t (mask ι B) + ent F (mask ι A ||| mask ι B) +
          ent F (mask ι A &&& mask ι B) := by exact_mod_cast this
      rw [← mul_le_mul_iff_right₀ hD']
      field_simp
      linarith
    · have h1 : mask ι A &&& mask ι B = mask ι A := by
        rw [← mask_inter, Set.inter_eq_left.2 h]
      have := (hm _ (mask_lt ι A) _ (mask_lt ι B) h1).1
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) hD'.le
    · have h1 : mask ι A &&& mask ι B = mask ι A := by
        rw [← mask_inter, Set.inter_eq_left.2 h]
      have := (hm _ (mask_lt ι A) _ (mask_lt ι B) h1).2
      have h' : (D : ℝ) * cutN t (mask ι B) + ent F (mask ι A) ≤
          D * cutN t (mask ι A) + ent F (mask ι B) := by exact_mod_cast this
      change (_ : ℝ) - _ / D ≤ _ - _ / D
      rw [← mul_le_mul_iff_right₀ hD']
      field_simp
      linarith
    · simp [he, h0]
    · simp [he, h0, show cutN t 0 = 0 by simp [cutN, pairs]]
    · rw [graphCut_wt]
      ring

/-- The symmetrized decomposition, read on bit masks. -/
theorem symm_facts {t : ℕ} {φ₁ φ₂ : Set V → ℝ}
    (h : IsSumDecompOn Set.univ (graphCut (⊤ : SimpleGraph V) (wt ι t)) φ₁ φ₂) :
    ∃ g : ℕ → ℝ, g 127 ≤ 2 * φ₁ Set.univ ∧
      (∀ x y, x ||| y = y → y < 128 → g x ≤ g y) ∧
      (∀ x y, x < 128 → y < 128 → g (x ||| y) + g (x &&& y) ≤ g x + g y) ∧
      ∀ x < 128, g x + g (127 - x) = g 127 + 2 * cutN t x := by
  obtain ⟨s1, s2, m1, m2, e1, e2, hd⟩ := h
  have hd' : ∀ x < 128, φ₁ (ofMask ι x) + φ₂ (ofMask ι x) = cutN t x := fun x hx ↦ by
    rw [← hd _ (Set.mem_univ _), graphCut_wt, mask_ofMask ι hx]
  have hsub : ∀ x y, x ||| y = y → ofMask ι x ⊆ ofMask ι y := fun x y hxy ↦ by
    rw [← hxy, ← ofMask_union]
    exact Set.subset_union_left
  have c127 : cutN t 127 = 0 := by simp [cutN, pairs, Nat.testBit]
  have c0 : cutN t 0 = 0 := by simp [cutN, pairs]
  have hor : ∀ x < 128, ∀ y < 128,
      (127 - (x ||| y) = (127 - x) &&& (127 - y)) ∧
        (127 - (x &&& y) = (127 - x) ||| (127 - y)) := fun x hx y hy ↦ by
    have ho : x ||| y < 128 := Nat.or_lt_two_pow (n := 7) hx hy
    have ha : x &&& y < 128 := Nat.and_lt_two_pow (n := 7) x hy
    constructor
    · refine eq_of_bits (by omega) (Nat.and_lt_two_pow (n := 7) _ (by omega)) fun i ↦ ?_
      rw [compl_mask _ ho, Nat.testBit_or, Nat.testBit_and, compl_mask _ hx, compl_mask _ hy,
        Bool.not_or]
    · refine eq_of_bits (by omega) (Nat.or_lt_two_pow (n := 7) (by omega) (by omega)) fun i ↦ ?_
      rw [compl_mask _ ha, Nat.testBit_and, Nat.testBit_or, compl_mask _ hx, compl_mask _ hy,
        Bool.not_and]
  refine ⟨fun x ↦ φ₁ (ofMask ι x) + φ₂ (ofMask ι (127 - x)) - φ₂ (ofMask ι 127), ?_, ?_, ?_, ?_⟩
  · have h1 := hd' 127 (by norm_num)
    have h2 := m1 (Set.mem_univ (ofMask ι 127)) (Set.mem_univ _) (Set.subset_univ _)
    rw [c127] at h1
    simp only [Nat.sub_self, ofMask_zero, e2]
    push_cast at h1
    linarith
  · intro x y hxy hy
    have hx : x < 128 := lt_of_le_of_lt (hxy ▸ Nat.left_le_or) hy
    have h1 := m1 (Set.mem_univ _) (Set.mem_univ _) (hsub x y hxy)
    have h3 : (127 - y) ||| (127 - x) = 127 - x := by
      have := (hor x hx y hy).1
      rw [hxy] at this
      rw [this, Nat.or_comm]
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases (127 - x).testBit i <;> simp
    have h2 := m2 (Set.mem_univ _) (Set.mem_univ _) (hsub _ _ h3)
    simp only
    linarith
  · intro x y hx hy
    have h1 := s1 (Set.mem_univ (ofMask ι x)) (Set.mem_univ (ofMask ι y))
    have h2 := s2 (Set.mem_univ (ofMask ι (127 - x))) (Set.mem_univ (ofMask ι (127 - y)))
    rw [ofMask_union, ofMask_inter] at h1 h2
    rw [← (hor x hx y hy).1, ← (hor x hx y hy).2] at h2
    simp only
    linarith
  · intro x hx
    have h1 := hd' x hx
    have h2 := hd' (127 - x) (by omega)
    have h3 : cutN t (127 - x) = cutN t x := by
      unfold cutN
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      rw [compl_mask x hx, compl_mask x hx]
      cases x.testBit p.1 <;> cases x.testBit p.2.1 <;> rfl
    have h4 := hd' 127 (by norm_num)
    rw [c127] at h4
    rw [h3] at h2
    have h5 : 127 - (127 - x) = x := by omega
    simp only [h5, Nat.sub_self, ofMask_zero, e2]
    push_cast at h4
    linarith

/-- Lower bound for `t = 1`: the cut with bit mask `44` has weight `19`. -/
theorem lower1 (g : ℕ → ℝ)
    (hm : ∀ x y, x ||| y = y → y < 128 → g x ≤ g y)
    (hc : ∀ x < 128, g x + g (127 - x) = g 127 + 2 * cutN 1 x) : 38 ≤ g 127 := by
  have h1 : g 44 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h2 : g 83 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have e : g 44 + g 83 = g 127 + 38 :=
    (hc 44 (by norm_num)).trans (by rw [show cutN 1 44 = 19 by decide +kernel]; norm_num)
  linarith

/-- Dual certificate for `t = 0`. -/
theorem lower0 (g : ℕ → ℝ)
    (hm : ∀ x y, x ||| y = y → y < 128 → g x ≤ g y)
    (hs : ∀ x y, x < 128 → y < 128 → g (x ||| y) + g (x &&& y) ≤ g x + g y)
    (hc : ∀ x < 128, g x + g (127 - x) = g 127 + 2 * cutN 0 x) : 77 / 2 ≤ g 127 := by
  have h0 : g 126 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h1 : g 125 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h2 : g 123 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h3 : g 119 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h4 : g 111 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h5 : g 95 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h6 : g 63 ≤ g 127 := hm _ _ (by decide) (by norm_num)
  have h7 : g 30 + g 10 ≤ g 14 + g 26 :=
    hs 14 26 (by norm_num) (by norm_num)
  have h8 : g 95 + g 23 ≤ g 31 + g 87 :=
    hs 31 87 (by norm_num) (by norm_num)
  have h9 : g 63 + g 27 ≤ g 31 + g 59 :=
    hs 31 59 (by norm_num) (by norm_num)
  have h10 : g 62 + g 28 ≤ g 30 + g 60 :=
    hs 30 60 (by norm_num) (by norm_num)
  have h11 : g 127 + g 31 ≤ g 63 + g 95 :=
    hs 63 95 (by norm_num) (by norm_num)
  have h12 : g 57 + g 40 ≤ g 41 + g 56 :=
    hs 41 56 (by norm_num) (by norm_num)
  have h13 : g 63 + g 43 ≤ g 47 + g 59 :=
    hs 47 59 (by norm_num) (by norm_num)
  have h14 : g 127 + g 47 ≤ g 63 + g 111 :=
    hs 63 111 (by norm_num) (by norm_num)
  have h15 : g 121 + g 49 ≤ g 57 + g 113 :=
    hs 57 113 (by norm_num) (by norm_num)
  have h16 : g 127 + g 59 ≤ g 63 + g 123 :=
    hs 63 123 (by norm_num) (by norm_num)
  have h17 : g 126 + g 60 ≤ g 62 + g 124 :=
    hs 62 124 (by norm_num) (by norm_num)
  have h18 : g 127 + g 62 ≤ g 63 + g 126 :=
    hs 63 126 (by norm_num) (by norm_num)
  have h19 : g 103 + g 67 ≤ g 71 + g 99 :=
    hs 71 99 (by norm_num) (by norm_num)
  have h20 : g 126 + g 78 ≤ g 94 + g 110 :=
    hs 94 110 (by norm_num) (by norm_num)
  have h21 : g 118 + g 84 ≤ g 86 + g 116 :=
    hs 86 116 (by norm_num) (by norm_num)
  have h22 : g 127 + g 87 ≤ g 95 + g 119 :=
    hs 95 119 (by norm_num) (by norm_num)
  have h23 : g 127 + g 94 ≤ g 95 + g 126 :=
    hs 95 126 (by norm_num) (by norm_num)
  have h24 : g 111 + g 99 ≤ g 103 + g 107 :=
    hs 103 107 (by norm_num) (by norm_num)
  have h25 : g 117 + g 100 ≤ g 101 + g 116 :=
    hs 101 116 (by norm_num) (by norm_num)
  have h26 : g 127 + g 103 ≤ g 111 + g 119 :=
    hs 111 119 (by norm_num) (by norm_num)
  have h27 : g 109 + g 104 ≤ g 105 + g 108 :=
    hs 105 108 (by norm_num) (by norm_num)
  have h28 : g 123 + g 105 ≤ g 107 + g 121 :=
    hs 107 121 (by norm_num) (by norm_num)
  have h29 : g 127 + g 107 ≤ g 111 + g 123 :=
    hs 111 123 (by norm_num) (by norm_num)
  have h30 : g 125 + g 108 ≤ g 109 + g 124 :=
    hs 109 124 (by norm_num) (by norm_num)
  have h31 : g 127 + g 110 ≤ g 111 + g 126 :=
    hs 111 126 (by norm_num) (by norm_num)
  have h32 : g 119 + g 116 ≤ g 117 + g 118 :=
    hs 117 118 (by norm_num) (by norm_num)
  have h33 : g 125 + g 116 ≤ g 117 + g 124 :=
    hs 117 124 (by norm_num) (by norm_num)
  have h34 : g 127 + g 117 ≤ g 119 + g 125 :=
    hs 119 125 (by norm_num) (by norm_num)
  have h35 : g 127 + g 124 ≤ g 125 + g 126 :=
    hs 125 126 (by norm_num) (by norm_num)
  have e0 : g 10 + g 117 = g 127 + 28 :=
    (hc 10 (by norm_num)).trans (by rw [show cutN 0 10 = 14 by decide +kernel]; norm_num)
  have e1 : g 14 + g 113 = g 127 + 30 :=
    (hc 14 (by norm_num)).trans (by rw [show cutN 0 14 = 15 by decide +kernel]; norm_num)
  have e2 : g 23 + g 104 = g 127 + 36 :=
    (hc 23 (by norm_num)).trans (by rw [show cutN 0 23 = 18 by decide +kernel]; norm_num)
  have e3 : g 26 + g 101 = g 127 + 30 :=
    (hc 26 (by norm_num)).trans (by rw [show cutN 0 26 = 15 by decide +kernel]; norm_num)
  have e4 : g 27 + g 100 = g 127 + 38 :=
    (hc 27 (by norm_num)).trans (by rw [show cutN 0 27 = 19 by decide +kernel]; norm_num)
  have e5 : g 28 + g 99 = g 127 + 36 :=
    (hc 28 (by norm_num)).trans (by rw [show cutN 0 28 = 18 by decide +kernel]; norm_num)
  have e6 : g 40 + g 87 = g 127 + 32 :=
    (hc 40 (by norm_num)).trans (by rw [show cutN 0 40 = 16 by decide +kernel]; norm_num)
  have e7 : g 41 + g 86 = g 127 + 32 :=
    (hc 41 (by norm_num)).trans (by rw [show cutN 0 41 = 16 by decide +kernel]; norm_num)
  have e8 : g 43 + g 84 = g 127 + 36 :=
    (hc 43 (by norm_num)).trans (by rw [show cutN 0 43 = 18 by decide +kernel]; norm_num)
  have e9 : g 49 + g 78 = g 127 + 34 :=
    (hc 49 (by norm_num)).trans (by rw [show cutN 0 49 = 17 by decide +kernel]; norm_num)
  have e10 : g 56 + g 71 = g 127 + 30 :=
    (hc 56 (by norm_num)).trans (by rw [show cutN 0 56 = 15 by decide +kernel]; norm_num)
  have e11 : g 60 + g 67 = g 127 + 36 :=
    (hc 60 (by norm_num)).trans (by rw [show cutN 0 60 = 18 by decide +kernel]; norm_num)
  linear_combination
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + 1/4 * h7 + 1/4 * h8 + 1/4 * h9 + 1/4 * h10 + 1/2 * h11
      + 1/4 * h12 + 1/4 * h13 + 1/4 * h14 + 1/4 * h15 + 1/2 * h16 + 1/2 * h17 + 1/4 * h18
      + 1/4 * h19 + 1/4 * h20 + 1/4 * h21 + 1/2 * h22 + 1/4 * h23 + 1/2 * h24 + 1/4 * h25
      + 1/4 * h26 + 1/4 * h27 + 1/4 * h28 + 3/4 * h29 + 1/4 * h30 + 1/4 * h31 + 1/4 * h32
      + 1/4 * h33 + 1/2 * h34 + h35 + (-1/4) * e0 + 1/4 * e1 + (-1/4) * e2 + 1/4 * e3
      + (-1/4) * e4 + (-1/4) * e5 + (-1/4) * e6 + 1/4 * e7 + (-1/4) * e8 + (-1/4) * e9
      + 1/4 * e10 + (-1/4) * e11

/-- Lower bound from an inequality for the symmetrized decompositions. -/
theorem le_norm {t : ℕ} {c : ℝ} (H : ∀ g : ℕ → ℝ,
    (∀ x y, x ||| y = y → y < 128 → g x ≤ g y) →
    (∀ x y, x < 128 → y < 128 → g (x ||| y) + g (x &&& y) ≤ g x + g y) →
    (∀ x < 128, g x + g (127 - x) = g 127 + 2 * cutN t x) → 2 * c ≤ g 127) :
    c ≤ sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) (wt ι t)) := by
  refine le_sumDecompMin_of_forall ?_ ?_
  · exact exists_isSumDecompOn_of_finite
      (isSubmodularOn_graphCut _ fun e _ ↦ wt_nonneg ι t e) (graphCut_empty _ _)
  · intro φ₁ φ₂ h
    obtain ⟨g, g1, g2, g3, g4⟩ := symm_facts ι h
    linarith [H g g2 g3 g4]

/-- The norm of the example is `19`. -/
theorem norm_one : sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) (wt ι 1)) = 19 := by
  refine le_antisymm ((norm_le ι one_pos good1).trans
    (by rw [show ent tab1 127 = 19 by decide +kernel]; norm_num)) (le_norm ι ?_)
  intro g hm hs hc
  linarith [lower1 g hm hc]

/-- After the deletion of the edge of weight `1` the norm is `77/4`. -/
theorem norm_zero : sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) (wt ι 0)) = 77 / 4 := by
  refine le_antisymm ((norm_le ι (by norm_num) good0).trans
    (by rw [show ent tab0 127 = 77 by decide +kernel]; norm_num)) (le_norm ι ?_)
  intro g hm hs hc
  linarith [lower0 g hm hs hc]

end Cut

/-- On every vertex set with at least seven elements the norm is not monotone. -/
theorem exists_not_monotone (V : Type*) [Fintype V] [DecidableEq V] (hV : 7 ≤ Fintype.card V) :
    ∃ w w' : Sym2 V → ℝ, (∀ e, 0 ≤ w' e ∧ w' e ≤ w e) ∧
      sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) w) = 19 ∧
      sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) w') = 77 / 4 := by
  obtain ⟨ι⟩ : Nonempty (Fin 7 ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using hV)
  exact ⟨wt ι 1, wt ι 0, fun e ↦ ⟨wt_nonneg ι 0 e, wt_le ι e⟩, norm_one ι, norm_zero ι⟩

/-- Open Problem 1 of arXiv:2406.04728 has a negative answer. -/
theorem not_monotonicityConjecture : ¬ CutSumDecompMonotonicityConjecture.{u} := by
  intro h
  obtain ⟨w, w', hw, h1, h2⟩ := exists_not_monotone (ULift.{u} (Fin 7)) (by simp)
  have := h (ULift.{u} (Fin 7)) ⊤ w w' fun e _ ↦ hw e
  rw [h1, h2] at this
  norm_num at this

end CutMono
