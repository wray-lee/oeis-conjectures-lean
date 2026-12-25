import Proofs.ContactCore
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Symmetries of contact statistics

Theorems 2.1 and 2.2 of Elizalde and Rubey: the pair (top, bottom) has a symmetric joint
distribution, and the pairs (bottom, left) and (top, right) have the same joint distribution.
The first theorem has a short inductive proof, the second one follows from the corank-nullity
formula by rotation. The reflection that exchanges north and east steps is also treated here.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

lemma mem_Paths {m : ℕ} {P : Finset ℕ} : P ∈ Paths m T B ↔
    P ⊆ range m ∧ P.card = T.card ∧ ∀ i ≤ m, ht B i ≤ ht P i ∧ ht P i ≤ ht T i := by
  simp [Paths, Nat.lt_succ_iff]

/-! ### Rotation -/

/-- Rotation by 180 degrees. -/
def rv (m : ℕ) (S : Finset ℕ) : Finset ℕ := (range m).filter fun i => m - 1 - i ∈ S

lemma mem_rv {m i : ℕ} {S : Finset ℕ} : i ∈ rv m S ↔ i < m ∧ m - 1 - i ∈ S := by simp [rv]

lemma rv_sub (m : ℕ) (S : Finset ℕ) : rv m S ⊆ range m := filter_subset _ _

lemma rv_rv {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) : rv m (rv m S) = S := by
  ext i
  rw [mem_rv, mem_rv]
  constructor
  · rintro ⟨h1, -, h2⟩
    rwa [show m - 1 - (m - 1 - i) = i by omega] at h2
  · intro h1
    have := mem_range.1 (h h1)
    exact ⟨this, by omega, by rwa [show m - 1 - (m - 1 - i) = i by omega]⟩

lemma ht_rv {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) : ∀ i ≤ m,
    ht (rv m S) i + ht S (m - i) = S.card := by
  intro i
  induction i with
  | zero => intro _; simp [ht_eq_card h]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : m - i = m - (i + 1) + 1 := by omega
    have h3 : m - 1 - i = m - (i + 1) := by omega
    by_cases h4 : m - (i + 1) ∈ S
    · rw [ht_succ_mem (mem_rv.2 ⟨by omega, h3 ▸ h4⟩)]
      rw [h2, ht_succ_mem h4] at h1
      omega
    · rw [ht_succ_notMem fun h5 => h4 (h3 ▸ (mem_rv.1 h5).2)]
      rw [h2, ht_succ_notMem h4] at h1
      omega

lemma card_rv {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) : (rv m S).card = S.card := by
  have := ht_rv h m le_rfl
  rw [ht_eq_card (rv_sub m S)] at this
  simpa using this

lemma rv_mem_Paths {m : ℕ} {P : Finset ℕ} (h : Region m T B) (hP : P ∈ Paths m T B) :
    rv m P ∈ Paths m (rv m B) (rv m T) := by
  obtain ⟨h1, h2, h3⟩ := mem_Paths.1 hP
  refine mem_Paths.2 ⟨rv_sub m P, by rw [card_rv h1, card_rv h.subB, h2, h.card], fun i hi => ?_⟩
  have h4 := h3 (m - i) (by omega)
  have h5 := ht_rv h1 i hi
  have h6 := ht_rv h.subT i hi
  have h7 := ht_rv h.subB i hi
  have h8 := h.card
  omega

lemma Region.rv {m : ℕ} (h : Region m T B) : Region m (rv m B) (rv m T) where
  subT := rv_sub m B
  subB := rv_sub m T
  card := by rw [card_rv h.subB, card_rv h.subT, h.card]
  lt i h1 h2 := by
    have h4 := h.lt (m - i) (by omega) (by omega)
    have h6 := ht_rv h.subT i h2.le
    have h7 := ht_rv h.subB i h2.le
    have h8 := h.card
    omega

lemma ht_rv_eq_iff {m i : ℕ} {P Q : Finset ℕ} (hP : P ⊆ range m) (hQ : Q ⊆ range m)
    (hc : P.card = Q.card) (hi : i < m) (hs : i ∈ P ↔ i ∈ Q) :
    ht (rv m P) (m - 1 - i) = ht (rv m Q) (m - 1 - i) ↔ ht P i = ht Q i := by
  have h1 := ht_rv hP (m - 1 - i) (by omega)
  have h2 := ht_rv hQ (m - 1 - i) (by omega)
  rw [show m - (m - 1 - i) = i + 1 by omega] at h1 h2
  by_cases h : i ∈ P
  · rw [ht_succ_mem h] at h1; rw [ht_succ_mem (hs.1 h)] at h2; omega
  · rw [ht_succ_notMem h] at h1; rw [ht_succ_notMem fun h' => h (hs.2 h')] at h2; omega

lemma ec_rv {m : ℕ} {P Q : Finset ℕ} (hP : P ⊆ range m) (hQ : Q ⊆ range m)
    (hc : P.card = Q.card) : ec m (rv m P) (rv m Q) = ec m P Q := by
  symm
  refine card_nbij' (fun i => m - 1 - i) (fun i => m - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range, mem_rv] at hi ⊢
    rw [ht_rv_eq_iff hP hQ hc hi.1 (by tauto), show m - 1 - (m - 1 - i) = i by omega]
    exact ⟨by omega, fun h => hi.2.1 h.2, fun h => hi.2.2.1 h.2, hi.2.2.2⟩
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range, mem_rv] at hi ⊢
    have h1 : m - 1 - i ∉ P := fun h => hi.2.1 ⟨hi.1, h⟩
    have h2 : m - 1 - i ∉ Q := fun h => hi.2.2.1 ⟨hi.1, h⟩
    have h3 := ht_rv_eq_iff hP hQ hc (i := m - 1 - i) (by omega) (by tauto)
    rw [show m - 1 - (m - 1 - i) = i by omega] at h3
    exact ⟨by omega, h1, h2, h3.1 hi.2.2.2⟩
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hi
    simp only; omega
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hi
    simp only; omega

lemma nc_rv {m : ℕ} {P Q : Finset ℕ} (hP : P ⊆ range m) (hQ : Q ⊆ range m)
    (hc : P.card = Q.card) : nc m (rv m P) (rv m Q) = nc m P Q := by
  symm
  refine card_nbij' (fun i => m - 1 - i) (fun i => m - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range, mem_rv] at hi ⊢
    rw [ht_rv_eq_iff hP hQ hc hi.1 (by tauto), show m - 1 - (m - 1 - i) = i by omega]
    exact ⟨by omega, ⟨by omega, hi.2.1⟩, ⟨by omega, hi.2.2.1⟩, hi.2.2.2⟩
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range, mem_rv] at hi ⊢
    have h3 := ht_rv_eq_iff hP hQ hc (i := m - 1 - i) (by omega) (by tauto)
    rw [show m - 1 - (m - 1 - i) = i by omega] at h3
    exact ⟨by omega, hi.2.1.2, hi.2.2.1.2, h3.1 hi.2.2.2⟩
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hi
    simp only; omega
  · intro i hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hi
    simp only; omega

lemma sum_Paths_rv {M : Type*} [AddCommMonoid M] {m : ℕ} (h : Region m T B) (f : Finset ℕ → M) :
    ∑ P ∈ Paths m (rv m B) (rv m T), f P = ∑ P ∈ Paths m T B, f (rv m P) := by
  have h1 : ∀ P ∈ Paths m (rv m B) (rv m T), rv m P ∈ Paths m T B := by
    intro P hP
    have := rv_mem_Paths h.rv hP
    rwa [rv_rv h.subT, rv_rv h.subB] at this
  refine sum_nbij' (rv m) (rv m) h1 (fun P hP => rv_mem_Paths h hP)
    (fun P hP => rv_rv (mem_Paths.1 hP).1) (fun P hP => rv_rv (mem_Paths.1 hP).1) fun P hP => ?_
  rw [rv_rv (mem_Paths.1 hP).1]

lemma rk_rv {m : ℕ} (h : Region m T B) {A : Finset ℕ} (hA : A ⊆ range m) :
    rk m (rv m B) (rv m T) (rv m A) = rk m T B A := by
  have key : ∀ {P A : Finset ℕ}, P ⊆ range m → A ⊆ range m →
      (rv m P ∩ rv m A).card = (P ∩ A).card := by
    intro P A hP hA
    rw [← card_rv (S := P ∩ A) (inter_subset_left.trans hP)]
    congr 1
    ext i
    simp only [mem_inter, mem_rv]; tauto
  refine le_antisymm (Finset.sup_le fun P hP => ?_) (Finset.sup_le fun P hP => ?_)
  · have h1 := rv_mem_Paths h.rv hP
    rw [rv_rv h.subT, rv_rv h.subB] at h1
    have h2 := key (mem_Paths.1 hP).1 (rv_sub m A)
    rw [rv_rv hA] at h2
    simp only [← h2]
    exact Finset.le_sup (f := fun P => (P ∩ A).card) h1
  · simp only [← key (mem_Paths.1 hP).1 hA]
    exact Finset.le_sup (f := fun P => (P ∩ rv m A).card) (rv_mem_Paths h hP)

section ring

variable {R : Type*} [CommRing R]

/-- Theorem 2.2 of Elizalde and Rubey, as an identity of polynomials. -/
theorem sum_top_right (x y : R) {m : ℕ} (h : Region m T B) :
    ∑ P ∈ Paths m T B, y ^ ec m P T * x ^ nc m P B =
      ∑ P ∈ Paths m T B, y ^ ec m P B * x ^ nc m P T := by
  have h1 := contact_formula (x - 1) (y - 1) h
  have h2 := contact_formula (x - 1) (y - 1) h.rv
  simp only [add_sub_cancel] at h1 h2
  rw [sum_Paths_rv h] at h2
  rw [h1]
  refine (sum_congr rfl fun P hP => ?_).trans (h2.trans ?_)
  · obtain ⟨h3, h4, -⟩ := mem_Paths.1 hP
    rw [ec_rv h3 h.subT h4, nc_rv h3 h.subB (h4.trans h.card)]
  · refine sum_nbij' (rv m) (rv m) (fun A _ => mem_powerset.2 (rv_sub m A))
      (fun A _ => mem_powerset.2 (rv_sub m A)) (fun A hA => rv_rv (mem_powerset.1 hA))
      (fun A hA => rv_rv (mem_powerset.1 hA)) fun A hA => ?_
    have h3 := mem_powerset.1 hA
    have h4 := rk_rv h (rv_sub m A)
    rw [rv_rv h3] at h4
    rw [h4, card_rv h3, card_rv h.subB, h.card]

/-! ### The symmetry of top and bottom contacts -/

/-- Weight of an east step: `x` for bottom contacts and `y` for top contacts. -/
def eBT (T B : Finset ℕ) (x y : R) (j g : ℕ) : R :=
  (if j ∉ B ∧ g = ht B j then x else 1) * (if j ∉ T ∧ g = ht T j then y else 1)

/-- The sum over the partial paths to a point. -/
def V (T B : Finset ℕ) (x y : R) (i h : ℕ) : R := W T B (eBT T B x y) (fun _ _ => 1) i h

lemma V_north {i h : ℕ} (x y : R) (h1 : Reg T B (i + 1) (h + 1)) :
    V T B x y (i + 1) (h + 1) = V T B x y i (h + 1) * eBT T B x y i (h + 1) + V T B x y i h := by
  rw [V, W_succ_succ _ _ h1, mul_one]; rfl

lemma V_of_not {i h : ℕ} (x y : R) (h1 : ¬ Reg T B i h) : V T B x y i h = 0 := W_of_not_reg _ _ h1

theorem V_symm (hO : Ord T B) (x y : R) : ∀ i,
    (∀ h, Reg T B i h → Reg T B i (h + 1) →
      (x - 1) * V T B x y i (h + 1) - V T B x y i h =
        (y - 1) * V T B y x i (h + 1) - V T B y x i h) ∧
    V T B x y i (ht T i) = V T B y x i (ht T i) := by
  intro i
  induction i with
  | zero =>
    refine ⟨fun h _ h2 => ?_, ?_⟩
    · have := h2.2; simp at this
    · simp [V, W_zero]
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hB := ht_step B i
    have hT := ht_step T i
    have hBT := hO i
    -- the statement for a north step
    have key : ∀ h, Reg T B i h → Reg T B (i + 1) (h + 1) →
        (x - 1) * V T B x y (i + 1) (h + 1) - x * V T B x y i h =
          (y - 1) * V T B y x (i + 1) (h + 1) - y * V T B y x i h := by
      intro h h1 h2
      rw [V_north x y h2, V_north y x h2]
      by_cases h3 : Reg T B i (h + 1)
      · have h4 := ih1 h h1 h3
        have hb : ¬ (i ∉ B ∧ h + 1 = ht B i) := fun h5 => by have := h1.1; omega
        by_cases h5 : i ∉ T ∧ h + 1 = ht T i
        · have h6 := ih2
          rw [← h5.2] at h6
          simp only [eBT, if_neg hb, if_pos h5]
          linear_combination h4 + (x - 1) * (y - 1) * h6
        · simp only [eBT, if_neg hb, if_neg h5]
          linear_combination h4
      · have h5 : h = ht T i := by
          have := h1.1; have := h1.2
          by_contra h6
          exact h3 ⟨by omega, by omega⟩
        rw [V_of_not x y h3, V_of_not y x h3]
        subst h5
        linear_combination -ih2
    have first : ∀ h, Reg T B (i + 1) h → Reg T B (i + 1) (h + 1) →
        (x - 1) * V T B x y (i + 1) (h + 1) - V T B x y (i + 1) h =
          (y - 1) * V T B y x (i + 1) (h + 1) - V T B y x (i + 1) h := by
      intro h h1 h2
      have h3 : Reg T B i h := ⟨by have := h1.1; omega, by have := h2.2; omega⟩
      have h4 := key h h3 h2
      have ht' : ¬ (i ∉ T ∧ h = ht T i) := fun h5 => by
        have := ht_succ_notMem h5.1; have := h2.2; omega
      by_cases h5 : 1 ≤ h ∧ Reg T B i (h - 1)
      · obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        have h6 : Reg T B i h := h5.2
        have h7 := key h h6 h1
        have hb : ¬ (i ∉ B ∧ h + 1 = ht B i) := fun h5 => by have := h6.1; omega
        have e1 := V_north x y h1
        have e2 := V_north y x h1
        simp only [eBT, if_neg hb, if_neg ht', mul_one] at e1 e2
        linear_combination h4 + h7 - x * e1 + y * e2
      · have hb : i ∉ B ∧ h = ht B i := by
          have h7 : h = ht B i := by
            by_contra h6
            exact h5 ⟨by have := h3.1; omega, by have := h3.1; omega, by have := h3.2; omega⟩
          exact ⟨fun h6 => by have := h1.1; rw [ht_succ_mem h6] at this; omega, h7⟩
        have e : ∀ x y : R, V T B x y (i + 1) h = V T B x y i h * x := by
          intro x y
          rcases h with _ | h
          · rw [V, W_succ_zero _ _ h1, eBT, if_pos hb, if_neg ht', mul_one]; rfl
          · rw [V_north x y h1, V_of_not x y (h := h) fun h6 => h5 ⟨by omega, h6⟩, eBT, if_pos hb,
              if_neg ht', mul_one, add_zero]
        rw [e x y, e y x]
        linear_combination h4
    refine ⟨first, ?_⟩
    by_cases h1 : i ∈ T
    · have h2 : Reg T B (i + 1) (ht T i + 1) := by
        have := ht_succ_mem h1; exact ⟨by omega, by omega⟩
      have h3 : ¬ Reg T B i (ht T i + 1) := fun h => by have := h.2; omega
      rw [ht_succ_mem h1, V_north x y h2, V_north y x h2, V_of_not x y h3, V_of_not y x h3, ih2]
      ring
    · have hT' := ht_succ_notMem h1
      rw [hT']
      have h2 : Reg T B (i + 1) (ht T i) := ⟨by have := hO (i + 1); omega, by omega⟩
      by_cases h3 : 1 ≤ ht T i ∧ Reg T B i (ht T i - 1)
      · obtain ⟨h, hh⟩ : ∃ k, ht T i = k + 1 := ⟨ht T i - 1, by omega⟩
        rw [hh] at h2 h3 ih2 ⊢
        have h4 : Reg T B i h := h3.2
        have hb : ¬ (i ∉ B ∧ h + 1 = ht B i) := fun h5 => by have := h4.1; omega
        have h5 := ih1 h h4 ⟨by have := h4.1; omega, by omega⟩
        rw [V_north x y h2, V_north y x h2, eBT, eBT, if_neg hb, if_pos ⟨h1, hh.symm⟩, if_neg hb,
          if_pos ⟨h1, hh.symm⟩]
        linear_combination (x + y - 1) * ih2 - h5
      · have hb : i ∉ B ∧ ht T i = ht B i := by
          have h7 : ht T i = ht B i := by
            by_contra h6
            exact h3 ⟨by omega, by omega, by omega⟩
          refine ⟨fun h6 => ?_, h7⟩
          have := h2.1; rw [ht_succ_mem h6] at this; omega
        have e : ∀ x y : R, V T B x y (i + 1) (ht T i) = V T B x y i (ht T i) * (x * y) := by
          intro x y
          have e1 : eBT T B x y i (ht T i) = x * y := by rw [eBT, if_pos hb, if_pos ⟨h1, rfl⟩]
          rcases h4 : ht T i with _ | h
          · rw [h4] at h2 e1
            rw [V, W_succ_zero _ _ h2, e1]; rfl
          · rw [h4] at h2 e1 h3
            rw [V_north x y h2, V_of_not x y (h := h) fun h6 => h3 ⟨by omega, h6⟩, e1, add_zero]
        rw [e x y, e y x, ih2]
        ring

/-- Theorem 2.1 of Elizalde and Rubey, as an identity of polynomials. -/
theorem sum_top_bot (x y : R) {m : ℕ} (h : Region m T B) :
    ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ ec m P T =
      ∑ P ∈ Paths m T B, y ^ ec m P B * x ^ ec m P T := by
  have key : ∀ x y : R, V T B x y m (ht T m) =
      ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ ec m P T := by
    intro x y
    rw [ht_eq_card h.subT]
    change ∑ P ∈ Paths m T B, wt (eBT T B x y) (fun _ _ => 1) m P = _
    refine sum_congr rfl fun P _ => ?_
    rw [wt, ec, ec, ← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ P <;> simp [hj, eBT]
  rw [← key, ← key, (V_symm h.ord x y m).2]

end ring

/-! ### Reflection -/

/-- The path with north and east steps exchanged. -/
def rf (m : ℕ) (S : Finset ℕ) : Finset ℕ := range m \ S

lemma mem_rf {m i : ℕ} {S : Finset ℕ} : i ∈ rf m S ↔ i < m ∧ i ∉ S := by simp [rf]

lemma rf_sub (m : ℕ) (S : Finset ℕ) : rf m S ⊆ range m := sdiff_subset

lemma rf_rf {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) : rf m (rf m S) = S :=
  Finset.sdiff_sdiff_eq_self h

lemma ht_rf (m : ℕ) (S : Finset ℕ) : ∀ i ≤ m, ht (rf m S) i + ht S i = i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    by_cases h2 : i ∈ S
    · rw [ht_succ_mem h2, ht_succ_notMem fun h3 => (mem_rf.1 h3).2 h2]; omega
    · rw [ht_succ_notMem h2, ht_succ_mem (mem_rf.2 ⟨by omega, h2⟩)]; omega

lemma card_rf {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) : (rf m S).card + S.card = m := by
  have := ht_rf m S m le_rfl
  rwa [ht_eq_card h, ht_eq_card (rf_sub m S)] at this

lemma Region.rf {m : ℕ} (h : Region m T B) : Region m (rf m B) (rf m T) where
  subT := rf_sub m B
  subB := rf_sub m T
  card := by
    have := card_rf h.subB; have := card_rf h.subT; have := h.card; omega
  lt i h1 h2 := by
    have := h.lt i h1 h2; have := ht_rf m T i h2.le; have := ht_rf m B i h2.le; omega

lemma rf_mem_Paths {m : ℕ} {P : Finset ℕ} (h : Region m T B) (hP : P ∈ Paths m T B) :
    rf m P ∈ Paths m (rf m B) (rf m T) := by
  obtain ⟨h1, h2, h3⟩ := mem_Paths.1 hP
  refine mem_Paths.2 ⟨rf_sub m P, ?_, fun i hi => ?_⟩
  · have := card_rf h.subB; have := card_rf h1; have := h.card; omega
  · have := h3 i hi; have := ht_rf m T i hi; have := ht_rf m B i hi; have := ht_rf m P i hi
    omega

lemma ec_rf (m : ℕ) (P Q : Finset ℕ) : ec m (rf m P) (rf m Q) = nc m P Q := by
  rw [ec, nc]
  congr 1
  refine filter_congr fun i hi => ?_
  have hi := mem_range.1 hi
  have := ht_rf m P i hi.le
  have := ht_rf m Q i hi.le
  rw [mem_rf, mem_rf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by tauto, by tauto, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by tauto, by tauto, by omega⟩

lemma nc_rf (m : ℕ) (P Q : Finset ℕ) : nc m (rf m P) (rf m Q) = ec m P Q := by
  rw [ec, nc]
  congr 1
  refine filter_congr fun i hi => ?_
  have hi := mem_range.1 hi
  have := ht_rf m P i hi.le
  have := ht_rf m Q i hi.le
  rw [mem_rf, mem_rf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by tauto, by tauto, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by tauto, by tauto, by omega⟩

/-- The number of paths with given values of two statistics. -/
def cnt (m : ℕ) (T B : Finset ℕ) (f g : Finset ℕ → ℕ) (a b : ℕ) : ℕ :=
  ((Paths m T B).filter fun P => f P = a ∧ g P = b).card

lemma cnt_rf {m : ℕ} (h : Region m T B) (f g : Finset ℕ → ℕ) (a b : ℕ) :
    cnt m (rf m B) (rf m T) f g a b = cnt m T B (fun P => f (rf m P)) (fun P => g (rf m P)) a b := by
  have h1 : ∀ P ∈ Paths m (rf m B) (rf m T), rf m P ∈ Paths m T B := by
    intro P hP
    have := rf_mem_Paths h.rf hP
    rwa [rf_rf h.subT, rf_rf h.subB] at this
  refine card_nbij' (rf m) (rf m) ?_ ?_ ?_ ?_
  · intro P hP
    have hP := mem_filter.1 (mem_coe.1 hP)
    refine mem_coe.2 (mem_filter.2 ⟨h1 P hP.1, ?_⟩)
    simp only [rf_rf (mem_Paths.1 hP.1).1]; exact hP.2
  · intro P hP
    have hP := mem_filter.1 (mem_coe.1 hP)
    exact mem_coe.2 (mem_filter.2 ⟨rf_mem_Paths h hP.1, hP.2⟩)
  · intro P hP
    exact rf_rf (mem_Paths.1 (mem_filter.1 (mem_coe.1 hP)).1).1
  · intro P hP
    exact rf_rf (mem_Paths.1 (mem_filter.1 (mem_coe.1 hP)).1).1

/-! ### Joint distributions and polynomials -/

open Polynomial in
/-- The coefficients of the generating polynomial are the numbers of paths. -/
lemma coeff_gen (m : ℕ) (T B : Finset ℕ) (f g : Finset ℕ → ℕ) (a b : ℕ) :
    ((∑ P ∈ Paths m T B, (X : ℤ[X][X]) ^ f P * (C X) ^ g P).coeff a).coeff b =
      (cnt m T B f g a b : ℤ) := by
  rw [finsetSum_coeff, finsetSum_coeff, cnt, card_filter]
  push_cast
  refine sum_congr rfl fun P _ => ?_
  rw [← C_pow, coeff_X_pow_mul']
  by_cases h1 : f P = a
  · subst h1
    rw [if_pos le_rfl, Nat.sub_self, coeff_C_zero, coeff_X_pow]
    simp [eq_comm]
  · by_cases h3 : f P ≤ a
    · rw [if_pos h3, coeff_C_ne_zero (by omega)]; simp [h1]
    · simp [h3, h1]

open Polynomial in
/-- **Theorem 2.2 of Elizalde and Rubey.** -/
theorem cnt_top_right {m : ℕ} (h : Region m T B) (a b : ℕ) :
    cnt m T B (fun P => ec m P T) (fun P => nc m P B) a b =
      cnt m T B (fun P => ec m P B) (fun P => nc m P T) a b := by
  have := congrArg (fun p : ℤ[X][X] => (p.coeff a).coeff b) (sum_top_right (C X) X h)
  simp only [coeff_gen] at this
  exact_mod_cast this

open Polynomial in
/-- **Theorem 2.1 of Elizalde and Rubey.** -/
theorem cnt_top_bot {m : ℕ} (h : Region m T B) (a b : ℕ) :
    cnt m T B (fun P => ec m P T) (fun P => ec m P B) a b =
      cnt m T B (fun P => ec m P B) (fun P => ec m P T) a b := by
  have h1 := sum_top_bot (X : ℤ[X][X]) (C X) h
  have h2 : ∑ P ∈ Paths m T B, (C X : ℤ[X][X]) ^ ec m P B * X ^ ec m P T =
      ∑ P ∈ Paths m T B, (X : ℤ[X][X]) ^ ec m P T * (C X) ^ ec m P B :=
    sum_congr rfl fun P _ => mul_comm _ _
  rw [h2] at h1
  have := congrArg (fun p : ℤ[X][X] => (p.coeff a).coeff b) h1
  simp only [coeff_gen] at this
  exact_mod_cast this.symm

end Contacts
