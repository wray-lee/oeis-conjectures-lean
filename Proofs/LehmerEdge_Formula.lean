import Proofs.LehmerEdge_Sum

/-!
The window sum in closed form.

The placements are collected by the number `a` of letters left of the window
and by the use of the first window position; the number of placements of each
kind is a product of two binomial coefficients.
-/

namespace LehmerHomomesy

open Finset

/-- The `i`-th letter of a pattern, zero out of range. -/
def letter {k : ℕ} (pat : Equiv.Perm (Fin k)) (i : ℕ) : ℕ :=
  if h : i < k then (pat ⟨i, h⟩).1 else 0

theorem letter_eq {k : ℕ} (pat : Equiv.Perm (Fin k)) {i : ℕ} (h : i < k) :
    letter pat i = (pat ⟨i, h⟩).1 := dif_pos h

/-- Sign of the letter value `x` against the letters of index at least `a`,
in terms of the first `a` letters. -/
noncomputable def fv (v : ℕ → ℕ) (a x : ℕ) : ℤ := (-1) ^ x * ∏ i ∈ range a, sg (v i < x)

theorem fw_eq_fv {k : ℕ} (pat : Equiv.Perm (Fin k)) {a x : ℕ} (ha : a ≤ k) (hx : x ≤ k) :
    fw pat a x = fv (letter pat) a x := by
  classical
  have hall : ∏ i : Fin k, sg ((pat i).1 < x) = (-1) ^ x := by
    rw [Equiv.prod_comp pat (fun j : Fin k => sg (j.1 < x)),
      ← prod_filter_mul_prod_filter_not univ (fun j : Fin k => j.1 < x),
      prod_congr rfl fun j hj => sg_pos (mem_filter.1 hj).2, prod_const,
      prod_congr rfl fun j hj => sg_neg (mem_filter.1 hj).2, prod_const_one, mul_one]
    have : (univ.filter fun i : Fin k => i.1 < x).card = min k x := Fin.card_filter_val_lt
    rw [this, min_eq_right hx]
  have hleft : ∏ i ∈ univ.filter (fun i : Fin k => i.1 < a), sg ((pat i).1 < x) =
      ∏ i ∈ range a, sg (letter pat i < x) := by
    rw [prod_filter, prod_congr rfl fun i _ => show (if i.1 < a then sg ((pat i).1 < x) else 1) =
      (fun j : ℕ => if j < a then sg (letter pat j < x) else 1) i.1 by
        simp only [letter_eq pat i.2, Fin.eta],
      Fin.prod_univ_eq_prod_range (fun j : ℕ => if j < a then sg (letter pat j < x) else 1) k,
      ← prod_filter]
    refine prod_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  have hsplit := prod_filter_mul_prod_filter_not univ (fun i : Fin k => i.1 < a)
    fun i => sg ((pat i).1 < x)
  have hsq : ∀ s : Finset ℕ, (∏ i ∈ s, sg (letter pat i < x)) * ∏ i ∈ s, sg (letter pat i < x) = 1 := by
    intro s
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    by_cases h : letter pat i < x
    · rw [sg_pos h]; norm_num
    · rw [sg_neg h]; norm_num
  rw [hall, hleft] at hsplit
  unfold fv fw
  rw [← hsplit, filter_congr fun i _ => (not_lt (a := i.1) (b := a)).symm]
  linear_combination -(∏ i ∈ univ.filter (fun i : Fin k => ¬ i.1 < a), sg ((pat i).1 < x)) *
    hsq (range a)

/-- Value attached to the letter `x`; `w = 1` if a free letter ends the word. -/
noncomputable def valW (k : ℕ) (e : ℤ) (u w t x : ℕ) : ℤ :=
  if w = 0 then e * G t k x else val1 t k x u

/-- Number of placements with letter `a` at `p`. -/
def cntU (m : ℕ → Bool) (K M p a : ℕ) : ℕ :=
  if a < K then comps (zc m a + 1) (p - a) * Kf (zc (fun i => m (i + a)) (K - a)) (M + a) p else 0

/-- Number of placements with `a` letters left of `p` and none at `p`. -/
def cntF (m : ℕ → Bool) (K M p : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => if m a then 0 else comps (zc m a + 2) (p - 1 - a) *
      Kf (zc (fun i => m (i + (a + 1))) (K - (a + 1)) + 1) (M + a) p

theorem initial_segment {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (i : Fin k) : P i ↔ i.1 < (univ.filter P).card := by
  constructor
  · intro h
    have hsub : univ.filter (fun j : Fin k => j.1 < i.1 + 1) ⊆ univ.filter P := fun j hj =>
      mem_filter.2 ⟨mem_univ _, hP j i (Fin.le_def.2 (Nat.lt_succ_iff.1 (mem_filter.1 hj).2)) h⟩
    have h1 := card_le_card hsub
    have h2 : (univ.filter fun j : Fin k => j.1 < i.1 + 1).card = min k (i.1 + 1) :=
      Fin.card_filter_val_lt
    have := i.2
    omega
  · intro h
    by_contra hn
    have hsub : univ.filter P ⊆ univ.filter (fun j : Fin k => j.1 < i.1) := fun j hj =>
      mem_filter.2 ⟨mem_univ _, by
        by_contra hc
        exact hn (hP i j (Fin.le_def.2 (not_lt.1 hc)) (mem_filter.1 hj).2)⟩
    have h1 := card_le_card hsub
    have h2 : (univ.filter fun j : Fin k => j.1 < i.1).card = min k i.1 := Fin.card_filter_val_lt
    have := i.2
    omega

section

variable {n K : ℕ} (adj : Fin (K + 2 - 1) → Bool)

theorem chain_iff {a p e : ℕ} {u : Bool} (ha : a ≤ K) (hp : p < e)
    (idx : Fin (K + 2) → Fin n) :
    Chain (maskOf adj) (At a p e K u) idx ↔ (StrictMono idx ∧ Respects adj idx) ∧
      ((idx ⟨K, by omega⟩).1 = e ∧ (idx ⟨K + 1, by omega⟩).1 = e + 1) ∧
      (∀ i, (idx i).1 < p ↔ i.1 < a) ∧ (if u then (idx ⟨a, by omega⟩).1 = p
        else ∀ i, (idx i).1 ≠ p) := by
  have hlink : (∀ i : Fin (K + 1), link (maskOf adj i.1) (idx i.castSucc).1 (idx i.succ).1) ↔
      StrictMono idx ∧ Respects adj idx := by
    constructor
    · intro h
      constructor
      · rw [Fin.strictMono_iff_lt_succ]
        intro i
        have := h i
        unfold link at this
        rw [Fin.lt_def]
        split_ifs at this <;> omega
      · intro i hi
        have := h ⟨i.1, i.2⟩
        rw [maskOf_apply adj (show (⟨i.1, i.2⟩ : Fin (K + 1)).1 < K + 2 - 1 from i.2)] at this
        have hi' : adj ⟨i.1, i.2⟩ = true := hi
        simp only [link, hi', if_true] at this
        exact this
    · rintro ⟨hs, hr⟩ i
      rw [maskOf_apply adj (show i.1 < K + 2 - 1 from i.2)]
      unfold link
      split_ifs with h
      · exact hr ⟨i.1, i.2⟩ h
      · exact hs (Fin.castSucc_lt_succ)
  unfold Chain
  rw [hlink]
  constructor
  · rintro ⟨hA, hs⟩
    have hK := hA ⟨K, by omega⟩
    have hK1 := hA ⟨K + 1, by omega⟩
    have e1 : (idx ⟨K, by omega⟩).1 = e := by
      simp only [At, if_true, Bool.and_eq_true, decide_eq_true_eq] at hK
      exact hK.2.1
    have e2 : (idx ⟨K + 1, by omega⟩).1 = e + 1 := by
      simp only [At, if_true, Bool.and_eq_true, decide_eq_true_eq] at hK1
      exact hK1.2.2
    have hlt : ∀ i : Fin (K + 2), i.1 < a → (idx i).1 < p := by
      intro i hi
      have := hA i
      simp only [At, hi, if_true, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have hat := hA ⟨a, by omega⟩
    have hge : ∀ i : Fin (K + 2), a ≤ i.1 → p ≤ (idx i).1 := by
      intro i hi
      have h1 : (idx ⟨a, by omega⟩).1 ≤ (idx i).1 :=
        Fin.le_def.1 (hs.1.monotone (Fin.le_def.2 hi))
      cases u <;> simp only [At, lt_irrefl, if_false, if_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.false_eq_true] at hat <;> omega
    refine ⟨hs, ⟨e1, e2⟩, fun i => ⟨fun h => ?_, hlt i⟩, ?_⟩
    · by_contra hc
      have := hge i (not_lt.1 hc)
      omega
    · cases u with
      | true =>
        simp only [At, lt_irrefl, if_false, if_true, Bool.and_eq_true, decide_eq_true_eq] at hat
        simpa using hat.1
      | false =>
        simp only [Bool.false_eq_true, if_false]
        intro i hi
        rcases Nat.lt_or_ge i.1 a with h | h
        · have := hlt i h
          omega
        · have h1 : (idx ⟨a, by omega⟩).1 ≤ (idx i).1 :=
            Fin.le_def.1 (hs.1.monotone (Fin.le_def.2 h))
          simp only [At, lt_irrefl, if_false, if_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.false_eq_true] at hat
          have := hat.1
          omega
  · rintro ⟨hs, ⟨e1, e2⟩, hleft, hu⟩
    refine ⟨fun i => ?_, hs⟩
    unfold At
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with h h' h'' <;> try rfl
      · exact decide_eq_true ((hleft i).2 h)
      · rw [if_pos h''] at hu
        rw [decide_eq_true_eq, ← hu]
        exact congrArg (fun b => (idx b).1) (Fin.ext h')
      · rw [if_neg h''] at hu
        have h1 := hu i
        have h2 := (hleft i).1.mt h
        rw [decide_eq_true_eq]
        omega
    · split_ifs with h
      · rw [decide_eq_true_eq, ← e1]
        exact congrArg (fun b => (idx b).1) (Fin.ext h)
      · rfl
    · split_ifs with h
      · rw [decide_eq_true_eq, ← e2]
        exact congrArg (fun b => (idx b).1) (Fin.ext h)
      · rfl

open Classical in
/-- Grouping the placements with a prescribed end by their type. -/
theorem sum_by_type {p e : ℕ} (hpK : p ≤ K) (hp : p < e) (f : (Fin (K + 2) → Fin n) → ℚ)
    (CU CF : ℕ → ℚ)
    (hU : ∀ a ≤ p, ∀ idx, Chain (maskOf adj) (At a p e K true) idx → f idx = CU a)
    (hF : ∀ a ≤ p, ∀ idx, Chain (maskOf adj) (At a p e K false) idx → f idx = CF a) :
    ∑ idx ∈ (univ.filter fun idx : Fin (K + 2) → Fin n => StrictMono idx ∧ Respects adj idx).filter
        (fun idx => (idx ⟨K, by omega⟩).1 = e ∧ (idx ⟨K + 1, by omega⟩).1 = e + 1), f idx =
      ∑ a ∈ range (p + 1),
        (((∑ x ∈ range n, chain n (K + 1) (maskOf adj) (At a p e K true) x : ℕ) : ℚ) * CU a +
          ((∑ x ∈ range n, chain n (K + 1) (maskOf adj) (At a p e K false) x : ℕ) : ℚ) * CF a) := by
  set F := (univ.filter fun idx : Fin (K + 2) → Fin n => StrictMono idx ∧ Respects adj idx).filter
        (fun idx => (idx ⟨K, by omega⟩).1 = e ∧ (idx ⟨K + 1, by omega⟩).1 = e + 1) with hFdef
  let typ : (Fin (K + 2) → Fin n) → ℕ × Bool := fun idx =>
    ((univ.filter fun i => (idx i).1 < p).card, decide (∃ i, (idx i).1 = p))
  have hseg : ∀ idx ∈ F, ∀ i, (idx i).1 < p ↔ i.1 < (typ idx).1 := by
    intro idx hidx i
    rw [hFdef, mem_filter, mem_filter] at hidx
    exact initial_segment (fun i => (idx i).1 < p) (fun i j hij hj =>
      lt_of_le_of_lt (Fin.le_def.1 (hidx.1.2.1.monotone hij)) hj) i
  have hmaps : ∀ idx ∈ F, typ idx ∈ range (p + 1) ×ˢ (univ : Finset Bool) := by
    intro idx hidx
    have hs := hseg idx hidx
    rw [hFdef, mem_filter, mem_filter] at hidx
    rw [mem_product, mem_range]
    refine ⟨?_, mem_univ _⟩
    by_contra hc
    have hle : ∀ i : Fin (K + 2), i.1 ≤ (idx i).1 := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h1 := ih (by omega)
        have h2 : (idx ⟨i, by omega⟩).1 < (idx ⟨i + 1, hi⟩).1 :=
          hidx.1.2.1 (by rw [Fin.lt_def]; simp only; omega)
        simp only at h1 ⊢
        omega
    have h1 := (hs ⟨p, by omega⟩).2 (by simp only; omega)
    have h2 := hle ⟨p, by omega⟩
    simp only at h2
    omega
  have hiff : ∀ a ≤ p, ∀ u idx, (idx ∈ F ∧ typ idx = (a, u)) ↔
      Chain (maskOf adj) (At a p e K u) idx := by
    intro a ha u idx
    rw [chain_iff adj (by omega) hp]
    constructor
    · rintro ⟨hidx, ht⟩
      have hs := hseg idx hidx
      rw [ht] at hs
      have ht2 := congrArg Prod.snd ht
      simp only [typ] at ht2
      rw [hFdef, mem_filter, mem_filter] at hidx
      refine ⟨hidx.1.2, hidx.2, hs, ?_⟩
      cases u with
      | true =>
        rw [decide_eq_true_eq] at ht2
        obtain ⟨i, hi⟩ := ht2
        have h1 : ¬ i.1 < a := fun h => by have := (hs i).2 h; omega
        have h2 : (idx ⟨a, by omega⟩).1 ≤ (idx i).1 :=
          Fin.le_def.1 (hidx.1.2.1.monotone (Fin.le_def.2 (not_lt.1 h1)))
        have h3 : ¬ (idx ⟨a, by omega⟩).1 < p := fun h => lt_irrefl _ ((hs _).1 h)
        rw [if_pos rfl]
        omega
      | false =>
        rw [decide_eq_false_iff_not] at ht2
        rw [if_neg (by simp)]
        exact fun i hi => ht2 ⟨i, hi⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · show (univ.filter fun i => (idx i).1 < p).card = a
        rw [filter_congr fun i _ => h3 i]
        have : (univ.filter fun i : Fin (K + 2) => i.1 < a).card = min (K + 2) a :=
          Fin.card_filter_val_lt
        rw [this]
        omega
      · show decide (∃ i, (idx i).1 = p) = u
        cases u with
        | true => exact decide_eq_true ⟨_, by simpa using h4⟩
        | false =>
          rw [if_neg (by simp)] at h4
          exact decide_eq_false fun ⟨i, hi⟩ => h4 i hi
  have hone : ∀ a ≤ p, ∀ (u : Bool) (c : ℚ),
      (∀ idx, Chain (maskOf adj) (At a p e K u) idx → f idx = c) →
      ∑ idx ∈ F.filter (fun idx => typ idx = (a, u)), f idx =
        ((∑ x ∈ range n, chain n (K + 1) (maskOf adj) (At a p e K u) x : ℕ) : ℚ) * c := by
    intro a ha u c hc
    have h1 := card_chain (n := n) (K + 1) (maskOf adj) (At a p e K u) fun _ => 1
    simp only [one_mul] at h1
    rw [← h1, sum_congr rfl fun idx hidx => hc idx ((hiff a ha u idx).1 (by
      rwa [mem_filter] at hidx)), sum_const, nsmul_eq_mul, ← card_filter]
    congr 2
    refine congrArg card ?_
    ext idx
    rw [mem_filter, hiff a ha u idx, mem_filter]
    simp
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ p := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [Fintype.sum_bool, hone a ha' true _ (hU a ha'), hone a ha' false _ (hF a ha')]

end

/-- The window sum vanishes for a homomesic pattern. -/
theorem edge_formula {n K D p M : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hK : 2 ≤ K)
    (hnp : n = p + D) (hnM : n = K + 2 + M) (hM : 1 ≤ M) (hpK : p ≤ K)
    (pat : Equiv.Perm (Fin (K + 2))) (adj : Fin (K + 2 - 1) → Bool)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    ∑ w ∈ range (if maskOf adj K then 2 else 1), ∑ a ∈ range (p + 1),
      ((cntU (maskOf adj) K (M - w) p a : ℚ) *
          ((fv (letter pat) a (letter pat a) * valW (K + 2) (sg (letter pat (K + 1) < letter pat K))
            (letter pat (K + 1)) w (a + D - (K + 2) - w) (letter pat a) : ℤ) : ℚ) /
            ((a + D).factorial : ℚ) +
        (cntF (maskOf adj) K (M - w) p a : ℚ) *
          ((∑ i ∈ range a, fv (letter pat) a (letter pat i) *
            valW (K + 2) (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) w
              (a + D - (K + 2) - 1 - w) (letter pat i) : ℤ) : ℚ) / ((a + D).factorial : ℚ)) = 0 := by
  classical
  have hn : D ≤ n := by omega
  have h0 := sum_ends_eq_zero hD hD4 hn (by omega) pat adj hhom
  have hyK : maskOf adj K = adj ⟨K + 2 - 2, by omega⟩ := by
    rw [maskOf_apply adj (show K < K + 2 - 1 by omega)]; rfl
  rw [hyK]
  rw [← h0]
  refine sum_congr rfl fun w hw => ?_
  have hw1 : w ≤ 1 := by rw [mem_range] at hw; split_ifs at hw <;> omega
  have hlK : ∀ i (h : i < K + 2), letter pat i = (pat ⟨i, h⟩).1 := fun i h => letter_eq pat h
  have hle : ∀ i, letter pat i ≤ K + 2 := by
    intro i; unfold letter; split_ifs with h
    · exact (pat _).2.le
    · omega
  -- conversion of the sums over the letters left of the window
  have hconv : ∀ (a : ℕ) (_ : a ≤ K + 2) (g : ℕ → ℤ),
      ∑ i ∈ univ.filter (fun i : Fin (K + 2) => i.1 < a), fw pat a (pat i).1 * g (pat i).1 =
        ∑ i ∈ range a, fv (letter pat) a (letter pat i) * g (letter pat i) := by
    intro a ha g
    rw [sum_filter, sum_congr rfl fun i _ => show
      (if i.1 < a then fw pat a (pat i).1 * g (pat i).1 else 0) =
      (fun j : ℕ => if j < a then fv (letter pat) a (letter pat j) * g (letter pat j) else 0) i.1 by
        simp only [hlK i.1 i.2, Fin.eta]
        rw [fw_eq_fv pat ha (pat i).2.le],
      Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < a then
        fv (letter pat) a (letter pat j) * g (letter pat j) else 0) (K + 2), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  have key := sum_by_type (n := n) adj (p := p) (e := n - 2 - w) hpK (by omega)
    (fun idx => tailCoeffD hD (by omega) hn pat idx)
    (fun a => ((fv (letter pat) a (letter pat a) *
      valW (K + 2) (sg (letter pat (K + 1) < letter pat K))
        (letter pat (K + 1)) w (a + D - (K + 2) - w) (letter pat a) : ℤ) : ℚ) /
          ((a + D).factorial : ℚ))
    (fun a => ((∑ i ∈ range a, fv (letter pat) a (letter pat i) *
      valW (K + 2) (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) w
        (a + D - (K + 2) - 1 - w) (letter pat i) : ℤ) : ℚ) / ((a + D).factorial : ℚ))
    (by
      intro a ha idx hch
      rw [chain_iff adj (by omega) (by omega)] at hch
      obtain ⟨⟨hs, hr⟩, ⟨e1, e2⟩, hleft, hu⟩ := hch
      rw [if_pos rfl] at hu
      have hleft' : ∀ i, (idx i).1 < n - D ↔ i.1 < a := fun i => by
        rw [show n - D = p by omega]; exact hleft i
      rw [hlK a (by omega), hlK K (by omega), hlK (K + 1) (by omega)]
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
      · rw [coeff_used0 hD hD4 hn (by omega) pat idx hs (by omega) hleft' (by omega)
          (by rw [← Nat.sub_zero (n - 2), ← e1]; rfl) (by
            have h : (idx ⟨K + 2 - 1, by omega⟩).1 = n - 2 - 0 + 1 := e2
            omega), fw_eq_fv pat (by omega) (pat _).2.le]
        simp only [valW, if_true, Nat.sub_zero, ← Fin.lt_def]
        congr 2
        show sg (pat ⟨K + 1, _⟩ < pat ⟨K, _⟩) * _ = _
        ring
      · rw [coeff_used1 hD hD4 hn (by omega) pat idx hs (by omega) hleft' (by omega) (by
            have h : (idx ⟨K + 2 - 1, by omega⟩).1 = n - 2 - 1 + 1 := e2
            omega), fw_eq_fv pat (by omega) (pat _).2.le]
        simp only [valW, one_ne_zero, if_false]
        rfl)
    (by
      intro a ha idx hch
      rw [chain_iff adj (by omega) (by omega)] at hch
      obtain ⟨⟨hs, hr⟩, ⟨e1, e2⟩, hleft, hu⟩ := hch
      rw [if_neg (by simp)] at hu
      have hleft' : ∀ i, (idx i).1 < n - D ↔ i.1 < a := fun i => by
        rw [show n - D = p by omega]; exact hleft i
      have hu' : ∀ i, (idx i).1 ≠ n - D := fun i => by
        rw [show n - D = p by omega]; exact hu i
      rw [← hconv a (by omega) (fun x => valW (K + 2) (sg (letter pat (K + 1) < letter pat K))
        (letter pat (K + 1)) w (a + D - (K + 2) - 1 - w) x)]
      rw [hlK K (by omega), hlK (K + 1) (by omega)]
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
      · rw [coeff_unused0 hD hD4 hn (by omega) pat idx hs (by omega) hleft' hu'
          (by rw [← Nat.sub_zero (n - 2), ← e1]; rfl) (by
            have h : (idx ⟨K + 2 - 1, by omega⟩).1 = n - 2 - 0 + 1 := e2
            omega)]
        simp only [valW, if_true, Nat.sub_zero, ← Fin.lt_def]
        congr 2
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        show sg (pat ⟨K + 1, _⟩ < pat ⟨K, _⟩) * _ = _
        ring
      · rw [coeff_unused1 hD hD4 hn (by omega) pat idx hs (by omega) hleft' hu' (by
            have h : (idx ⟨K + 2 - 1, by omega⟩).1 = n - 2 - 1 + 1 := e2
            omega)]
        simp only [valW, one_ne_zero, if_false]
        rfl)
  have hset : ((univ.filter fun idx : Fin (K + 2) → Fin n =>
      StrictMono idx ∧ Respects adj idx).filter fun idx =>
        (idx ⟨K + 2 - 2, by omega⟩).1 = n - 2 - w ∧ (idx ⟨K + 2 - 1, by omega⟩).1 = n - 1 - w) =
      (univ.filter fun idx : Fin (K + 2) → Fin n => StrictMono idx ∧ Respects adj idx).filter
        (fun idx => (idx ⟨K, by omega⟩).1 = n - 2 - w ∧ (idx ⟨K + 1, by omega⟩).1 = n - 2 - w + 1) := by
    refine filter_congr fun idx _ => ?_
    rw [show n - 1 - w = n - 2 - w + 1 by omega]
    rfl
  rw [hset, key]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ p := Nat.lt_succ_iff.1 (mem_range.1 ha)
  have hNU : ∑ x ∈ range n, chain n (K + 1) (maskOf adj) (At a p (n - 2 - w) K true) x =
      cntU (maskOf adj) K (M - w) p a := by
    unfold cntU
    by_cases haK : a < K
    · rw [if_pos haK, count_used (by omega) (by omega) (by omega) (by omega) ha' _ (by omega)]
      congr 2
      omega
    · rw [if_neg haK]
      have hc := card_chain (n := n) (K + 1) (maskOf adj) (At a p (n - 2 - w) K true) fun _ => 1
      simp only [one_mul] at hc
      rw [← hc]
      refine sum_eq_zero fun idx _ => if_neg fun hch => ?_
      rw [chain_iff adj (by omega) (by omega)] at hch
      obtain ⟨-, ⟨e1, -⟩, -, hu⟩ := hch
      rw [if_pos rfl] at hu
      have haK' : a = K := by omega
      subst haK'
      omega
  have hNF : (((∑ x ∈ range n, chain n (K + 1) (maskOf adj) (At a p (n - 2 - w) K false) x : ℕ) : ℚ) *
      (((∑ i ∈ range a, fv (letter pat) a (letter pat i) *
        valW (K + 2) (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) w
          (a + D - (K + 2) - 1 - w) (letter pat i) : ℤ) : ℚ) / ((a + D).factorial : ℚ))) =
      (cntF (maskOf adj) K (M - w) p a : ℚ) *
      (((∑ i ∈ range a, fv (letter pat) a (letter pat i) *
        valW (K + 2) (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) w
          (a + D - (K + 2) - 1 - w) (letter pat i) : ℤ) : ℚ) / ((a + D).factorial : ℚ)) := by
    cases a with
    | zero => simp
    | succ a =>
      rw [count_unused (by omega) (by omega) (by omega) (by omega) ha' _ (by omega)]
      unfold cntF
      rw [show n - 2 - w - (K - (a + 1)) - 1 = M - w + a by omega]
  rw [hNU, hNF, mul_div_assoc, mul_div_assoc]

end LehmerHomomesy
