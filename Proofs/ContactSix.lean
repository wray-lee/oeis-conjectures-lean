import Proofs.ContactNeck

/-!
# Conjecture 6.6 of Elizalde and Rubey, reduced to a statement about tight sets

If the pairs (bottom, left) and (bottom, top) have the same joint distribution, then there is
exactly one tight set of every rank, and so there is exactly one neck.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

/-- There is exactly one tight set of every rank. -/
structure OneTight (m : ℕ) (T B : Finset ℕ) : Prop where
  len : m = 2 * T.card
  le : ∀ A ⊆ range m, A.card ≤ 2 * rk m T B A
  ex : ∀ k ≤ T.card, ∃ A, Tight m T B A ∧ rk m T B A = k
  uniq : ∀ A A', Tight m T B A → Tight m T B A' → rk m T B A = rk m T B A' → A = A'

/-! ### Paths all of whose east steps are contacts -/

section ring

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The weight of an east step that has to be a contact. -/
def eC (T B : Finset ℕ) (x y : R) (j g : ℕ) : R :=
  if j ∉ B ∧ g = ht B j then x else if j ∉ T ∧ g = ht T j then y else 0

lemma W_contact (x y : R) (hR : Region m T B) (h0 : 0 < T.card) : ∀ i ≤ m, ∀ h, Reg T B i h →
    W T B (eC T B x y) (fun _ _ => 1) i h =
      if h = ht T i then ∑ a ∈ range (i - h + 1), x ^ a * y ^ (i - h - a) else x ^ (i - h) := by
  intro i
  induction i with
  | zero =>
    intro _ h hr
    obtain rfl : h = 0 := by have := hr.2; simpa using this
    simp [W_zero]
  | succ i ih =>
    intro hi h hr
    have ih := ih (by omega)
    obtain ⟨g1, g2⟩ := id hr
    have sT := ht_step T i
    have sB := ht_step B i
    have mT : i ∈ T ↔ ht T (i + 1) = ht T i + 1 := mem_iff_ht
    have mB : i ∈ B ↔ ht B (i + 1) = ht B i + 1 := mem_iff_ht
    have hlt := fun h1 : 0 < i => hR.lt i h1 (by omega)
    have z1 : i = 0 → ht T i = 0 ∧ ht B i = 0 := by rintro rfl; simp
    have hpos : 0 < ht T (i + 1) := by
      by_cases h1 : i + 1 = m
      · rw [h1, ht_eq_card hR.subT]; exact h0
      · have := hR.lt (i + 1) (by omega) (by omega); omega
    rcases h with _ | h
    · have hw : eC T B x y i 0 = x := by
        unfold eC
        exact ite_eq_left ⟨by rw [mB]; omega, by omega⟩
      rw [W_succ_zero _ _ hr, ih 0 ⟨by omega, by omega⟩, hw,
        ite_eq_right (by omega : ¬ 0 = ht T (i + 1))]
      by_cases h1 : 0 = ht T i
      · obtain rfl : i = 0 := by
          by_contra h2
          have := hlt (by omega); omega
        simp
      · rw [ite_eq_right h1]; simp [pow_succ]
    · rw [W_succ_succ _ _ hr, mul_one, show i + 1 - (h + 1) = i - h by omega]
      by_cases h1 : h + 1 = ht T (i + 1)
      · rw [ite_eq_left h1]
        by_cases h2 : i ∈ T
        · have h3 := mT.1 h2
          rw [W_of_not_reg _ _ (h := h + 1) fun h4 => by have := h4.2; omega, zero_mul, zero_add,
            ih h ⟨by omega, by omega⟩, ite_eq_left (by omega)]
        · have h3 : ht T i = h + 1 := by rw [mT] at h2; omega
          have h5 : 0 < i := by by_contra h6; have := z1 (by omega); omega
          have h4 := hlt h5
          have h7 := ht_lip T (Nat.zero_le i)
          simp only [ht_zero] at h7
          rw [ih (h + 1) ⟨by omega, by omega⟩, ite_eq_left h3.symm, ih h ⟨by omega, by omega⟩,
            ite_eq_right (by omega), eC, ite_eq_right (by omega), ite_eq_left ⟨h2, h3.symm⟩]
          obtain ⟨c, hc⟩ : ∃ c, i - h = c + 1 := ⟨i - h - 1, by omega⟩
          rw [show i - (h + 1) = c by omega, hc, sum_range_succ _ (c + 1), sum_mul, Nat.sub_self,
            pow_zero, mul_one]
          congr 1
          refine sum_congr rfl fun a ha => ?_
          have := mem_range.1 ha
          rw [show c + 1 - a = c - a + 1 by omega, pow_succ, mul_assoc]
      · rw [ite_eq_right h1]
        have h5 : 0 < i := by by_contra h6; have := z1 (by omega); omega
        have h4 := hlt h5
        by_cases h2 : h + 1 = ht B i
        · have h3 : i ∉ B := by rw [mB]; omega
          have h7 := ht_lip B (Nat.zero_le i)
          simp only [ht_zero] at h7
          rw [W_of_not_reg _ _ (h := h) fun h6 => by have := h6.1; omega, add_zero,
            ih (h + 1) ⟨by omega, by omega⟩, ite_eq_right (by omega), eC, ite_eq_left ⟨h3, h2⟩,
            ← pow_succ]
          congr 1; omega
        · have h3 : eC T B x y i (h + 1) = 0 := by
            rw [eC, ite_eq_right (by omega), ite_eq_right]
            rintro ⟨h6, h7⟩
            rw [mT] at h6; omega
          rw [h3, mul_zero, zero_add, ih h ⟨by omega, by omega⟩, ite_eq_right (by omega)]

/-- All east steps are contacts. -/
def AllC (m : ℕ) (T B P : Finset ℕ) : Prop :=
  ∀ j ∈ range m, j ∉ P → (j ∉ B ∧ ht P j = ht B j) ∨ (j ∉ T ∧ ht P j = ht T j)

instance (P : Finset ℕ) : Decidable (AllC m T B P) := by unfold AllC; infer_instance

lemma not_both (hR : Region m T B) (hm : 2 ≤ m) {j g : ℕ} (hj : j < m)
    (h1 : j ∉ B ∧ g = ht B j) (h2 : j ∉ T ∧ g = ht T j) : False := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · have := hR.lt 1 (by omega) (by omega)
    have h3 := ht_succ_notMem h1.1
    have h4 := ht_succ_notMem h2.1
    simp only [ht_zero, zero_add] at h3 h4
    omega
  · have := hR.lt j h0 hj; omega

lemma wt_contact (x y : R) (hR : Region m T B) (hm : 2 ≤ m) (P : Finset ℕ) :
    wt (eC T B x y) (fun _ _ => 1) m P =
      if AllC m T B P then x ^ ec m P B * y ^ ec m P T else 0 := by
  have h1 : wt (eC T B x y) (fun _ _ => 1) m P = (∏ j ∈ range m,
      if j ∈ P then (1 : R) else eBT T B x y j (ht P j)) * ∏ j ∈ range m,
      if j ∉ P → (j ∉ B ∧ ht P j = ht B j) ∨ (j ∉ T ∧ ht P j = ht T j) then (1 : R) else 0 := by
    rw [wt, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    by_cases h2 : j ∈ P
    · simp [h2]
    · by_cases h3 : j ∉ B ∧ ht P j = ht B j
      · have h4 := fun h4 => not_both hR hm (mem_range.1 hj) h3 h4
        rw [ite_eq_right h2, ite_eq_right h2, eC, eBT, ite_eq_left h3, ite_eq_left h3, ite_eq_right h4,
          ite_eq_left fun _ => Or.inl h3, mul_one, mul_one]
      · by_cases h4 : j ∉ T ∧ ht P j = ht T j
        · rw [ite_eq_right h2, ite_eq_right h2, eC, eBT, ite_eq_right h3, ite_eq_right h3, ite_eq_left h4,
            ite_eq_left h4, ite_eq_left fun _ => Or.inr h4, mul_one, one_mul]
        · have h5 : ¬ (j ∉ P → (j ∉ B ∧ ht P j = ht B j) ∨ (j ∉ T ∧ ht P j = ht T j)) :=
            fun h5 => (h5 h2).elim h3 h4
          rw [ite_eq_right h5, mul_zero, ite_eq_right h2, eC, ite_eq_right h3, ite_eq_right h4]
  have h2 : (∏ j ∈ range m, if j ∈ P then (1 : R) else eBT T B x y j (ht P j)) =
      x ^ ec m P B * y ^ ec m P T := by
    rw [ec, ec, ← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ P <;> simp [hj, eBT]
  rw [h1, h2, prod_boole]
  by_cases h3 : AllC m T B P
  · rw [ite_eq_left (show ∀ i ∈ range m, _ from h3), ite_eq_left h3, mul_one]
  · rw [ite_eq_right h3]
    refine (congrArg _ (ite_eq_right ?_)).trans (mul_zero _)
    exact h3

end ring

lemma ec_add_le {m : ℕ} (hR : Region m T B) (hm : 2 ≤ m) {P : Finset ℕ} (hP : P ⊆ range m) :
    ec m P B + ec m P T + P.card ≤ m ∧ (ec m P B + ec m P T + P.card = m → AllC m T B P) := by
  set F := (range m).filter fun i => i ∉ P ∧ i ∉ B ∧ ht P i = ht B i with hF
  set G := (range m).filter fun i => i ∉ P ∧ i ∉ T ∧ ht P i = ht T i with hG
  have h1 : Disjoint F G := by
    rw [disjoint_left]
    intro j h2 h3
    have h2 := mem_filter.1 h2
    have h3 := mem_filter.1 h3
    exact not_both hR hm (mem_range.1 h2.1) h2.2.2 h3.2.2
  have h2 : F ∪ G ⊆ range m \ P := by
    intro j hj
    rcases mem_union.1 hj with h3 | h3 <;>
      exact mem_sdiff.2 ⟨(mem_filter.1 h3).1, (mem_filter.1 h3).2.1⟩
  have h3 := card_le_card h2
  have h4 := card_le_card hP
  have h5 : ec m P B = F.card := rfl
  have h6 : ec m P T = G.card := rfl
  rw [card_union_of_disjoint h1, card_sdiff_of_subset hP, card_range] at h3
  rw [card_range] at h4
  refine ⟨by omega, fun h7 j hj hjP => ?_⟩
  have h8 : F ∪ G = range m \ P := eq_of_subset_of_card_le h2 (by
    rw [card_union_of_disjoint h1, card_sdiff_of_subset hP, card_range]; omega)
  have h9 : j ∈ F ∪ G := by rw [h8]; exact mem_sdiff.2 ⟨hj, hjP⟩
  rcases mem_union.1 h9 with h9 | h9
  · exact Or.inl (mem_filter.1 h9).2.2
  · exact Or.inr (mem_filter.1 h9).2.2

open Polynomial in
lemma coeff_card {α : Type*} (S : Finset α) (f g : α → ℕ) (a b : ℕ) :
    ((∑ P ∈ S, (X : ℤ[X][X]) ^ f P * (C X) ^ g P).coeff a).coeff b =
      ((S.filter fun P => f P = a ∧ g P = b).card : ℤ) := by
  rw [finsetSum_coeff, finsetSum_coeff, card_filter]
  push_cast
  refine sum_congr rfl fun A _ => ?_
  rw [← C_pow, coeff_X_pow_mul']
  by_cases h1 : f A = a
  · subst h1
    rw [ite_eq_left le_rfl, Nat.sub_self, coeff_C_zero, coeff_X_pow]
    simp [eq_comm]
  · by_cases h3 : f A ≤ a
    · rw [ite_eq_left h3, coeff_C_ne_zero (by omega)]; simp [h1]
    · simp [h3, h1]

open Polynomial in
/-- There is exactly one path with `a` top and `b` bottom contacts if `a + b` is maximal. -/
lemma cnt_max {m : ℕ} (hR : Region m T B) (hm : 2 ≤ m) (h0 : 0 < T.card) {a b : ℕ}
    (hab : a + b + T.card = m) :
    ((Paths m T B).filter fun P => ec m P T = a ∧ ec m P B = b).card = 1 := by
  have h1 := W_contact (C X : ℤ[X][X]) X hR h0 m le_rfl T.card hR.reg_end
  rw [ite_eq_left (ht_eq_card hR.subT).symm, W, ← Paths_eq,
    sum_congr rfl fun P _ => wt_contact (C X : ℤ[X][X]) X hR hm P, ← sum_filter] at h1
  have h2 := congrArg (fun p : ℤ[X][X] => (p.coeff a).coeff b) h1
  simp only [mul_comm ((C X : ℤ[X][X]) ^ _)] at h2
  rw [coeff_card, coeff_card] at h2
  have h3 : (range (m - T.card + 1)).filter (fun i => m - T.card - i = a ∧ i = b) = {b} := by
    ext i; simp only [mem_filter, mem_range, mem_singleton]; omega
  rw [h3, card_singleton, filter_filter] at h2
  refine Eq.trans ?_ (Nat.cast_injective (R := ℤ) h2)
  congr 1
  ext P
  simp only [mem_filter]
  constructor
  · rintro ⟨h4, h5, h6⟩
    have h7 := mem_Paths.1 h4
    exact ⟨h4, (ec_add_le hR hm h7.1).2 (by omega), h5, h6⟩
  · rintro ⟨h4, -, h5⟩; exact ⟨h4, h5⟩

/-! ### Consequences of the equidistribution -/

lemma Equi.len {m : ℕ} (h : Equi m T B) (hR : Region m T B) : m = 2 * T.card := by
  have h1 := (cnt_pos (f := fun P => ec m P B) (g := fun P => nc m P T)).2 ⟨T, T_mem hR, rfl, rfl⟩
  rw [h] at h1
  obtain ⟨P, hP, -, h2⟩ := cnt_pos.1 h1
  have h3 := (cnt_pos (f := fun P => ec m P B) (g := fun P => ec m P T)).2 ⟨B, B_mem hR, rfl, rfl⟩
  rw [← cnt_top_bot hR] at h3
  obtain ⟨Q, hQ, h4, h5⟩ := cnt_pos.1 h3
  have h6 := (cnt_pos (f := fun P => ec m P B) (g := fun P => ec m P T)).2 ⟨Q, hQ, h5, h4⟩
  rw [← h] at h6
  obtain ⟨S, hS, -, h7⟩ := cnt_pos.1 h6
  have hP := mem_Paths.1 hP
  have hS := mem_Paths.1 hS
  have h8 := ec_le m (Q := T) hP.1
  have h9 := nc_le m S T
  have h10 := nc_self hR.subT
  have h11 := ec_self hR.subB
  have h12 := hR.card
  omega

open Polynomial in
lemma Equi.N_eq {m : ℕ} (h : Equi m T B) (hR : Region m T B) (a b : ℕ) :
    N m T B a b = ∑ P ∈ Paths m T B, (ec m P T).choose a * (ec m P B).choose b := by
  have h1 := contact_formula (X : ℤ[X][X]) (C X) hR
  rw [h.sum_eq] at h1
  have h2 := congrArg (fun p : ℤ[X][X] => (p.coeff a).coeff b) h1
  rw [coeff_sets, finsetSum_coeff, finsetSum_coeff] at h2
  rw [← Nat.cast_inj (R := ℤ), ← h2]
  push_cast
  refine sum_congr rfl fun P _ => ?_
  have h3 : (1 + C X : ℤ[X][X]) ^ ec m P B = C ((1 + X) ^ ec m P B) := by simp
  rw [h3, coeff_C_mul, coeff_one_add_X_pow, ← C_eq_natCast, mul_comm, coeff_C_mul,
    coeff_one_add_X_pow]

lemma Equi.oneTight {m : ℕ} (h : Equi m T B) (hR : Region m T B) (h0 : 0 < T.card) :
    OneTight m T B := by
  have hlen := h.len hR
  have hb : ∀ P ∈ Paths m T B, ec m P B + ec m P T ≤ T.card := fun P hP => by
    have h1 := mem_Paths.1 hP
    have := (ec_add_le hR (by omega) h1.1).1
    omega
  have top : ∀ a b, T.card < a + b → N m T B a b = 0 := by
    intro a b hab
    rw [h.N_eq hR]
    refine sum_eq_zero fun P hP => ?_
    have := hb P hP
    rcases Nat.lt_or_ge (ec m P T) a with h1 | h1
    · rw [Nat.choose_eq_zero_of_lt h1, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (show ec m P B < b by omega), mul_zero]
  have one : ∀ a b, a + b = T.card → N m T B a b = 1 := by
    intro a b hab
    rw [h.N_eq hR, ← cnt_max hR (by omega) h0 (show a + b + T.card = m by omega), card_filter]
    refine sum_congr rfl fun P hP => ?_
    have := hb P hP
    by_cases h1 : ec m P T = a ∧ ec m P B = b
    · rw [ite_eq_left h1, h1.1, h1.2, Nat.choose_self, Nat.choose_self]
    · rw [ite_eq_right h1]
      rcases Nat.lt_or_ge (ec m P T) a with h2 | h2
      · rw [Nat.choose_eq_zero_of_lt h2, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (show ec m P B < b by omega), mul_zero]
  refine ⟨hlen, fun A hA => ?_, fun k hk => ?_, fun A A' hA hA' hr => ?_⟩
  · by_contra h1
    have h2 := rk_le (T := T) (B := B) m A
    have h3 := rk_le_card (T := T) (B := B) m A
    have h4 := (N_pos (T := T) (B := B)).2 ⟨A, hA, rfl, rfl⟩
    rw [top _ _ (by omega)] at h4
    omega
  · obtain ⟨A, h2, h3, h4⟩ := N_pos.1 (by rw [one (T.card - k) k (by omega)]; exact one_pos)
    have h5 := rk_le (T := T) (B := B) m A
    have h6 := rk_le_card (T := T) (B := B) m A
    exact ⟨A, ⟨h2, by omega⟩, by omega⟩
  · have h5 := rk_le (T := T) (B := B) m A
    have h2 := (one (T.card - rk m T B A) (rk m T B A) (by omega)).le
    rw [N, card_le_one] at h2
    exact h2 A (mem_filter.2 ⟨mem_powerset.2 hA.1, rfl, by have := hA.2; omega⟩) A'
      (mem_filter.2 ⟨mem_powerset.2 hA'.1, by omega, by have := hA'.2; omega⟩)

/-! ### The neck -/

lemma OneTight.top {m : ℕ} (h : OneTight m T B) (hR : Region m T B) {i : ℕ} (hi : i ≤ m) :
    i ≤ 2 * ht T i := by
  have := h.le (range i) (range_subset_range.2 hi)
  rwa [rk_prefix hR hi, card_range] at this

lemma OneTight.bot {m : ℕ} (h : OneTight m T B) (hR : Region m T B) {i : ℕ} (hi : i ≤ m) :
    2 * ht B i ≤ i := by
  have h1 := h.le (range m \ range i) sdiff_subset
  have h2 := rk_suffix hR hi
  have h3 := h.len
  rw [card_sdiff_of_subset (range_subset_range.2 hi), card_range, card_range] at h1
  omega

/-- A neck gives a tight set of rank one. -/
lemma OneTight.neck_tight {m g : ℕ} (h : OneTight m T B) (hg : 2 * g + 2 ≤ m)
    (h1 : ht B (2 * g) = g) (h2 : ht T (2 * g + 2) = g + 1) :
    Tight m T B {2 * g, 2 * g + 1} ∧ rk m T B {2 * g, 2 * g + 1} = 1 := by
  have h3 : ({2 * g, 2 * g + 1} : Finset ℕ) ⊆ range m := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    exact mem_range.2 (by omega)
  have h4 : ({2 * g, 2 * g + 1} : Finset ℕ).card = 2 := card_pair (by omega)
  have h5 := h.le _ h3
  have h6 : rk m T B {2 * g, 2 * g + 1} ≤ 1 := by
    refine Finset.sup_le fun P hP => ?_
    obtain ⟨-, -, h7⟩ := mem_Paths.1 hP
    have h8 := (h7 (2 * g) (by omega)).1
    have h9 := (h7 (2 * g + 2) hg).2
    by_contra h10
    have h11 : P ∩ {2 * g, 2 * g + 1} = {2 * g, 2 * g + 1} :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have h12 := inter_eq_right.1 h11
    have h13 := ht_succ_mem (h12 (show 2 * g ∈ _ by simp))
    have h14 := ht_succ_mem (h12 (show 2 * g + 1 ∈ _ by simp))
    rw [show 2 * g + 1 + 1 = 2 * g + 2 by omega] at h14
    omega
  exact ⟨⟨h3, by omega⟩, by omega⟩

lemma OneTight.neck_unique {m g k : ℕ} (h : OneTight m T B) (hg : 2 * g + 2 ≤ m)
    (h1 : ht B (2 * g) = g) (h2 : ht T (2 * g + 2) = g + 1) (hk : 2 * k + 2 ≤ m)
    (h3 : ht B (2 * k) = k) (h4 : ht T (2 * k + 2) = k + 1) : g = k := by
  have h5 := h.neck_tight hg h1 h2
  have h6 := h.neck_tight hk h3 h4
  have h7 := h.uniq _ _ h5.1 h6.1 (by omega)
  have h8 : 2 * g ∈ ({2 * k, 2 * k + 1} : Finset ℕ) := by rw [← h7]; simp
  simp only [mem_insert, mem_singleton] at h8
  omega

lemma OneTight.neck_exists {m : ℕ} (h : OneTight m T B) (hR : Region m T B) (h0 : 0 < T.card) :
    ∃ k, 2 * k + 2 ≤ m ∧ ht B (2 * k) = k ∧ ht T (2 * k + 2) = k + 1 := by
  obtain ⟨A, hA, hr⟩ := h.ex 1 h0
  obtain ⟨e, f, hef, rfl⟩ : ∃ e f, e < f ∧ A = {e, f} := by
    obtain ⟨x, y, hxy, h8⟩ := card_eq_two.1 (show A.card = 2 by rw [hA.2, hr])
    rcases Nat.lt_or_ge x y with h9 | h9
    · exact ⟨x, y, h9, h8⟩
    · exact ⟨y, x, by omega, by rw [h8, pair_comm]⟩
  have hf : f < m := mem_range.1 (hA.1 (by simp))
  have hO := hR.ord
  have t1 := h.top hR (show e + 1 ≤ m by omega)
  have t10 := h.top hR (show f + 1 ≤ m by omega)
  have t11 := h.bot hR (show e ≤ m by omega)
  have key : ht T (f + 1) ≤ ht B e + 1 := by
    by_contra hn
    have h1 : Reach T B {e, f} 0 0 0 := ⟨∅, by simp [PP_zero], Nat.zero_le _⟩
    have h1 := h1.follow hO (Nat.zero_le e)
    have t2 := hR.lt (e + 1) (by omega) (by omega)
    have t3 := ht_step B e
    have h2 := h1.north_mem ⟨by omega, by omega⟩ (by simp)
    have h3 := h2.follow hO (show e + 1 ≤ f by omega)
    have t4 := ht_step B f
    have t5 := h.bot hR hf.le
    have t6 : ht B f + 1 ≤ ht T (f + 1) := by
      rcases Nat.lt_or_ge (f + 1) m with h4 | h4
      · have := hR.lt (f + 1) (by omega) h4
        omega
      · have h5 : f + 1 = m := by omega
        have h6 := ht_eq_card hR.subT
        have h7 := h.len
        rw [h5, h6]
        omega
    have h4 := h3.north_mem ⟨by omega, by omega⟩ (by simp)
    have h5 := h4.follow hO (show f + 1 ≤ m by omega)
    have t7 := ht_eq_card hR.subB
    have t8 := hR.card
    have t9 := ht_mono T (show f + 1 ≤ m by omega)
    rw [ht_eq_card hR.subT] at t9
    have h6 : max (max (max 0 (ht B e) + 1) (ht B f) + 1) (ht B m) = T.card := by omega
    rw [h6] at h5
    have := h5.le_rk
    omega
  have h1 : e = 2 * ht B e := by omega
  refine ⟨ht B e, by omega, by rw [← h1], ?_⟩
  rw [show 2 * ht B e + 2 = f + 1 by omega]; omega

/-! ### The conjecture -/

/-- Next to an interior neck, one of the boundaries touches the diagonal again. This is proved in
`Proofs.ContactTouch` (`touchLemma`). -/
def TouchLemma : Prop :=
  ∀ (m k : ℕ) (T B : Finset ℕ), Region m T B → OneTight m T B → 1 ≤ k → 2 * k + 2 < m →
    ht B (2 * k) = k → ht T (2 * k + 2) = k + 1 →
      ht B (2 * k - 2) = k - 1 ∨ ht T (2 * k + 4) = k + 2

/-- The implication (i) ⇒ (v) of Conjecture 6.6, under the hypothesis `TouchLemma`. The version
without this hypothesis is `equi_staircase_all`. -/
theorem equi_staircase (hC : TouchLemma) {m : ℕ} (hR : Region m T B) (hE : Equi m T B) :
    ∃ n, m = 2 * n ∧ (T = evens n ∨ B = odds n) := by
  have hlen := hE.len hR
  refine ⟨T.card, hlen, ?_⟩
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · left
    rw [h0, card_eq_zero.1 h0]; rfl
  have hO := hE.oneTight hR h0
  have hF := hE.onCurve hR hlen
  obtain ⟨k, hk, h1, h2⟩ := hO.neck_exists hR h0
  have hN : ∀ g, g ≠ k → 2 * g + 2 ≤ m → ht B (2 * g) = g → ht T (2 * g + 2) = g + 1 → False :=
    fun g hg h3 h4 h5 => hg (hO.neck_unique h3 h4 h5 hk h1 h2)
  have dT : ∀ i ≤ m, i ≤ 2 * ht T i := fun i hi => hO.top hR hi
  have dB : ∀ i ≤ m, 2 * ht B i ≤ i := fun i hi => hO.bot hR hi
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Or.inl (end_case hR hF hlen dT dB h2.le fun g hg => hN g (by omega))
  rcases hk.eq_or_lt with hk1 | hk1
  · right
    have hc := hR.card
    have rB := fun i (hi : i ≤ m) => ht_rv hR.subB i hi
    have rT := fun i (hi : i ≤ m) => ht_rv hR.subT i hi
    have h3 : rv m B = evens (rv m B).card := by
      refine end_case hR.rv (hF.rv hR) (by rw [card_rv hR.subB]; omega) (fun i hi => ?_)
        (fun i hi => ?_) ?_ fun g hg hg2 h4 h5 => ?_
      · have := rB i hi; have := dB (m - i) (by omega); omega
      · have := rT i hi; have := dT (m - i) (by omega); omega
      · have := rB 2 (by omega)
        rw [show m - 2 = 2 * k by omega] at this; omega
      · have h6 := rT (2 * g) (by omega)
        have h7 := rB (2 * g + 2) (by omega)
        refine hN (T.card - 1 - g) (by omega) (by omega) ?_ ?_
        · rw [show 2 * (T.card - 1 - g) = m - (2 * g + 2) by omega]; omega
        · rw [show 2 * (T.card - 1 - g) + 2 = m - 2 * g by omega]; omega
    rw [card_rv hR.subB, ← hc] at h3
    rw [← rv_rv hR.subB, h3, ← rv_evens, ← hlen]
  · exfalso
    rcases hC m k T B hR hO hk0 hk1 h1 h2 with h3 | h3
    · exact no_left hR hF dT dB hk0 hk1 h1 h2 h3 hN
    · exact no_right hR hF hlen dT dB hk0 hk1 h1 h2 h3 hN

end Contacts
