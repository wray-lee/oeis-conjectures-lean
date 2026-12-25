import Proofs.ContactSym
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Regions whose rank function is extremal

`Tight` sets have twice as many elements as their rank. If there is exactly one tight set of every
rank, and if there are few sets with one element less, then one of the two boundaries is a
staircase.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

/-- The path `(NE)^n`. -/
def evens (n : ℕ) : Finset ℕ := (range (2 * n)).filter fun i => i % 2 = 0

/-- The path `(EN)^n`. -/
def odds (n : ℕ) : Finset ℕ := (range (2 * n)).filter fun i => i % 2 = 1

/-! ### The rank function -/

lemma rk_mono (m : ℕ) {A A' : Finset ℕ} (h : A ⊆ A') : rk m T B A ≤ rk m T B A' :=
  Finset.sup_mono_fun fun _ _ => card_le_card (inter_subset_inter_left h)

lemma rk_insert_le (m : ℕ) (A : Finset ℕ) (i : ℕ) : rk m T B (insert i A) ≤ rk m T B A + 1 := by
  refine Finset.sup_le fun P hP => ?_
  have h1 : (P ∩ insert i A).card ≤ (insert i (P ∩ A)).card := by
    refine card_le_card fun x hx => ?_
    simp only [mem_inter, mem_insert] at hx ⊢
    tauto
  have h2 := card_insert_le i (P ∩ A)
  have h3 : (P ∩ A).card ≤ rk m T B A := Finset.le_sup (f := fun P => (P ∩ A).card) hP
  omega

lemma rk_le_card (m : ℕ) (A : Finset ℕ) : rk m T B A ≤ A.card :=
  Finset.sup_le fun _ _ => card_le_card inter_subset_right

lemma rk_le (m : ℕ) (A : Finset ℕ) : rk m T B A ≤ T.card :=
  Finset.sup_le fun _ hP => (card_le_card inter_subset_left).trans (mem_Paths.1 hP).2.1.le

lemma T_mem {m : ℕ} (h : Region m T B) : T ∈ Paths m T B :=
  mem_Paths.2 ⟨h.subT, rfl, fun i _ => ⟨h.ord i, le_rfl⟩⟩

lemma B_mem {m : ℕ} (h : Region m T B) : B ∈ Paths m T B :=
  mem_Paths.2 ⟨h.subB, h.card.symm, fun i _ => ⟨le_rfl, h.ord i⟩⟩

lemma rk_prefix {m i : ℕ} (h : Region m T B) (hi : i ≤ m) : rk m T B (range i) = ht T i := by
  refine le_antisymm (Finset.sup_le fun P hP => ((mem_Paths.1 hP).2.2 i hi).2) ?_
  exact Finset.le_sup (f := fun P => (P ∩ range i).card) (T_mem h)

lemma card_suffix {m i : ℕ} {P : Finset ℕ} (hP : P ⊆ range m) :
    (P ∩ (range m \ range i)).card + ht P i = P.card := by
  have h1 : P ∩ (range m \ range i) = P \ range i := by
    ext x
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hP h.1, h.2⟩⟩
  rw [h1, ht, add_comm]
  exact card_inter_add_card_sdiff P (range i)

lemma rk_suffix {m i : ℕ} (h : Region m T B) (hi : i ≤ m) :
    rk m T B (range m \ range i) + ht B i = T.card := by
  have h1 : rk m T B (range m \ range i) ≤ T.card - ht B i := by
    refine Finset.sup_le fun P hP => ?_
    obtain ⟨h1, h2, h3⟩ := mem_Paths.1 hP
    have := card_suffix (i := i) h1
    have := (h3 i hi).1
    omega
  have h2 : (B ∩ (range m \ range i)).card ≤ rk m T B (range m \ range i) :=
    Finset.le_sup (f := fun P => (P ∩ (range m \ range i)).card) (B_mem h)
  have h3 := card_suffix (i := i) h.subB
  have h4 := h.card
  omega

/-! ### Extremal regions -/

/-- `A` has twice as many elements as its rank. -/
def Tight (m : ℕ) (T B A : Finset ℕ) : Prop := A ⊆ range m ∧ A.card = 2 * rk m T B A

/-- The conditions on the rank function that are used below. -/
structure Extremal (m : ℕ) (T B : Finset ℕ) : Prop where
  len : m = 2 * T.card
  le : ∀ A ⊆ range m, A.card ≤ 2 * rk m T B A
  ex : ∀ k ≤ T.card, ∃ A, Tight m T B A ∧ rk m T B A = k
  uniq : ∀ A A', Tight m T B A → Tight m T B A' → rk m T B A = rk m T B A' → A = A'
  few : ∀ k, ((range m).powerset.filter fun A => rk m T B A = k ∧ A.card + 1 = 2 * k).card ≤ m

lemma Extremal.step {m : ℕ} (h : Extremal m T B) {A A' : Finset ℕ} (hA : Tight m T B A)
    (hA' : Tight m T B A') (hr : rk m T B A' = rk m T B A + 1) : A ⊆ A' := by
  by_contra hn
  set k := rk m T B A
  set F := (range m).powerset.filter fun D => rk m T B D = k + 1 ∧ D.card + 1 = 2 * (k + 1)
  have h1 : A'.image (fun x => A'.erase x) ⊆ F := by
    intro D hD
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hD
    have h2 := card_erase_of_mem hx
    have h3 : A'.erase x ⊆ range m := (erase_subset _ _).trans hA'.1
    have h4 := h.le _ h3
    have h5 := rk_mono (T := T) (B := B) m (erase_subset x A')
    have h6 := hA'.2
    have h7 := card_pos.2 ⟨x, hx⟩
    exact mem_filter.2 ⟨mem_powerset.2 h3, by omega, by omega⟩
  have h2 : (range m \ A).image (fun x => insert x A) ⊆ F := by
    intro D hD
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hD
    rw [mem_sdiff] at hx
    have h2 := card_insert_of_notMem hx.2
    have h3 : insert x A ⊆ range m := insert_subset hx.1 hA.1
    have h4 := h.le _ h3
    have h5 := rk_insert_le (T := T) (B := B) m A x
    have h6 := hA.2
    exact mem_filter.2 ⟨mem_powerset.2 h3, by omega, by omega⟩
  have h3 : Disjoint (A'.image fun x => A'.erase x) ((range m \ A).image fun x => insert x A) := by
    rw [disjoint_left]
    intro D hD hD'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hD
    obtain ⟨y, hy, h4⟩ := mem_image.1 hD'
    exact hn (((subset_insert y A).trans h4.le).trans (erase_subset x A'))
  have h4 : (A'.image fun x => A'.erase x).card = A'.card := by
    refine card_image_of_injOn fun x hx y hy hxy => ?_
    by_contra hne
    have : y ∈ A'.erase x := mem_erase.2 ⟨Ne.symm hne, hy⟩
    rw [hxy] at this
    exact notMem_erase y A' this
  have h5 : ((range m \ A).image fun x => insert x A).card = m - A.card := by
    rw [card_image_of_injOn, card_sdiff_of_subset hA.1, card_range]
    intro x hx y hy hxy
    have h6 : x ∈ insert y A := by simp only at hxy; rw [← hxy]; exact mem_insert_self x A
    exact (mem_insert.1 h6).resolve_right (mem_sdiff.1 (mem_coe.1 hx)).2
  have h6 := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint h3, h4, h5] at h6
  have h7 := h.few (k + 1)
  have h8 := hA.2
  have h9 := hA'.2
  have h10 := card_le_card hA.1
  rw [card_range] at h10
  change F.card ≤ m at h7
  omega

lemma Extremal.nested {m : ℕ} (h : Extremal m T B) {A : Finset ℕ} (hA : Tight m T B A) :
    ∀ d, ∀ A', Tight m T B A' → rk m T B A' = rk m T B A + d → A ⊆ A' := by
  intro d
  induction d with
  | zero => intro A' hA' hr; exact (h.uniq A A' hA hA' (by omega)).le
  | succ d ih =>
    intro A' hA' hr
    have h1 := rk_le (T := T) (B := B) m A'
    obtain ⟨C, hC, hr'⟩ := h.ex (rk m T B A + d) (by omega)
    exact (ih C hC hr').trans (h.step hC hA' (by omega))

lemma Extremal.nested' {m : ℕ} (h : Extremal m T B) {A A' : Finset ℕ} (hA : Tight m T B A)
    (hA' : Tight m T B A') (hr : rk m T B A ≤ rk m T B A') : A ⊆ A' :=
  h.nested hA (rk m T B A' - rk m T B A) A' hA' (by omega)

lemma Extremal.top {m : ℕ} (h : Extremal m T B) (hR : Region m T B) {i : ℕ} (hi : i ≤ m) :
    i ≤ 2 * ht T i := by
  have := h.le (range i) (range_subset_range.2 hi)
  rwa [rk_prefix hR hi, card_range] at this

lemma Extremal.bot {m : ℕ} (h : Extremal m T B) (hR : Region m T B) {i : ℕ} (hi : i ≤ m) :
    2 * ht B i ≤ i := by
  have h1 := h.le (range m \ range i) sdiff_subset
  have h2 := rk_suffix hR hi
  have h3 := h.len
  rw [card_sdiff_of_subset (range_subset_range.2 hi), card_range, card_range] at h1
  omega

/-! ### Paths through given points -/

/-- There is a partial path to a point that has at least `k` north steps in `A`. -/
def Reach (T B A : Finset ℕ) (i h k : ℕ) : Prop := ∃ P ∈ PP T B i h, k ≤ (P ∩ A).card

lemma Reach.east {A : Finset ℕ} {i h k : ℕ} (hP : Reach T B A i h k) (hr : Reg T B (i + 1) h) :
    Reach T B A (i + 1) h k := by
  obtain ⟨P, h1, h2⟩ := hP
  exact ⟨P, (mem_PP_succ_east (notMem_of_mem_PP h1)).2 ⟨h1, hr⟩, h2⟩

lemma Reach.north {A : Finset ℕ} {i h k : ℕ} (hP : Reach T B A i h k)
    (hr : Reg T B (i + 1) (h + 1)) : Reach T B A (i + 1) (h + 1) k := by
  obtain ⟨P, h1, h2⟩ := hP
  exact ⟨insert i P, (mem_PP_succ_north (notMem_of_mem_PP h1)).2 ⟨h1, hr⟩,
    h2.trans (card_le_card (inter_subset_inter_right (subset_insert i P)))⟩

lemma Reach.north_mem {A : Finset ℕ} {i h k : ℕ} (hP : Reach T B A i h k)
    (hr : Reg T B (i + 1) (h + 1)) (hi : i ∈ A) : Reach T B A (i + 1) (h + 1) (k + 1) := by
  obtain ⟨P, h1, h2⟩ := hP
  have h3 := notMem_of_mem_PP h1
  refine ⟨insert i P, (mem_PP_succ_north h3).2 ⟨h1, hr⟩, ?_⟩
  rw [insert_inter_of_mem hi, card_insert_of_notMem (by simp [h3])]
  omega

/-- Go east as long as possible. -/
lemma Reach.follow {A : Finset ℕ} (hO : Ord T B) {i h k j : ℕ} (hP : Reach T B A i h k)
    (hij : i ≤ j) : Reach T B A j (max h (ht B j)) k := by
  have hr : Reg T B i h := by obtain ⟨P, h1, -⟩ := hP; exact reg_of_mem h1
  induction j, hij using Nat.le_induction with
  | base => rwa [max_eq_left hr.1]
  | succ j hj ih =>
    have h1 := ht_step B j
    have h2 := hO (j + 1)
    have h3 := ht_mono T (show i ≤ j + 1 by omega)
    have h4 := hr.2
    rcases Nat.lt_or_ge (max h (ht B j)) (ht B (j + 1)) with h5 | h5
    · have h6 : max h (ht B (j + 1)) = max h (ht B j) + 1 := by omega
      rw [h6]
      exact ih.north ⟨by omega, by omega⟩
    · have h6 : max h (ht B (j + 1)) = max h (ht B j) := by omega
      rw [h6]
      exact ih.east ⟨by omega, by omega⟩

lemma Reach.le_rk {m k : ℕ} {A : Finset ℕ} (hP : Reach T B A m T.card k) : k ≤ rk m T B A := by
  obtain ⟨P, h1, h2⟩ := hP
  exact h2.trans (Finset.le_sup (f := fun P => (P ∩ A).card) h1)

lemma prefix_mem {i m : ℕ} (h : Region m T B) (hi : i ≤ m) :
    T ∩ range i ∈ PP T B i (ht T i) := by
  refine mem_PP.2 ⟨inter_subset_right, rfl, fun j hj => ?_⟩
  have h1 : ht (T ∩ range i) j = ht T j := by
    rw [ht, inter_assoc, inter_eq_right.2 (range_subset_range.2 hj), ht]
  rw [h1]
  exact ⟨h.ord j, le_rfl⟩

/-- If a set of rank `k + 1` contains the first `2 k` steps and the steps `e < f`, then `T` is not
much higher than `B`. -/
lemma Extremal.squeeze {m : ℕ} (h : Extremal m T B) (hR : Region m T B) {A : Finset ℕ}
    {k e f : ℕ} (hk : ht T (2 * k) = k) (hA : range (2 * k) ⊆ A) (hr : rk m T B A ≤ k + 1)
    (hke : 2 * k ≤ e) (hef : e < f) (hf : f < m) (he : e ∈ A) (hfA : f ∈ A) :
    ht T (f + 1) ≤ max k (ht B e) + 1 := by
  by_contra hn
  have hO := hR.ord
  have h0 : Reach T B A (2 * k) k k := by
    refine ⟨T ∩ range (2 * k), ?_, ?_⟩
    · have := prefix_mem hR (show 2 * k ≤ m by omega)
      rwa [hk] at this
    · rw [inter_eq_left.2 (inter_subset_right.trans hA)]
      exact hk.ge
  have h1 := h0.follow hO hke
  have t1 := h.top hR (show e + 1 ≤ m by omega)
  have t2 := hR.lt (e + 1) (by omega) (by omega)
  have t3 := ht_step B e
  have h2 := h1.north_mem ⟨by omega, by omega⟩ he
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
  have h4 := h3.north_mem ⟨by omega, by omega⟩ hfA
  have h5 := h4.follow hO (show f + 1 ≤ m by omega)
  have t7 := ht_eq_card hR.subB
  have t8 := hR.card
  have t9 := ht_mono T (show f + 1 ≤ m by omega)
  rw [ht_eq_card hR.subT] at t9
  have h6 : max (max (max k (ht B e) + 1) (ht B f) + 1) (ht B m) = T.card := by omega
  rw [h6] at h5
  have := h5.le_rk
  omega

lemma eq_evens {n : ℕ} (h1 : T ⊆ range (2 * n)) (h : ∀ k ≤ n, ht T (2 * k) = k)
    (h2 : ∀ k < n, k < ht T (2 * k + 1)) : T = evens n := by
  ext i
  rw [evens, mem_filter]
  constructor
  · intro hi
    refine ⟨h1 hi, ?_⟩
    have h3 := mem_range.1 (h1 hi)
    by_contra h4
    have h5 := h2 (i / 2) (by omega)
    have h6 := h (i / 2 + 1) (by omega)
    have h7 := ht_succ_mem hi
    rw [show 2 * (i / 2) + 1 = i by omega] at h5
    rw [show 2 * (i / 2 + 1) = i + 1 by omega] at h6
    omega
  · rintro ⟨h3, h4⟩
    have h3 := mem_range.1 h3
    have h5 := h2 (i / 2) (by omega)
    have h6 := h (i / 2) (by omega)
    have h7 := ht_step T i
    rw [show 2 * (i / 2) = i by omega] at h5 h6
    exact mem_iff_ht.2 (by omega)

/-- If the first two steps form a tight set, then `T` is a staircase. -/
lemma Extremal.evens_of_first {m : ℕ} (h : Extremal m T B) (hR : Region m T B)
    (h2 : Tight m T B (range 2)) : T = evens T.card := by
  have hlen := h.len
  have hr2 : rk m T B (range 2) = 1 := by have := h2.2; rw [card_range] at this; omega
  have hm : 2 ≤ m := by simpa using card_le_card h2.1
  have key : ∀ k ≤ T.card, ht T (2 * k) = k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h3 := ih (by omega)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [← rk_prefix hR (by omega)]; exact hr2
      have h4 : rk m T B (range (2 * k)) = k := by rw [rk_prefix hR (by omega), h3]
      have h5 : Tight m T B (range (2 * k)) :=
        ⟨range_subset_range.2 (by omega), by rw [h4, card_range]⟩
      obtain ⟨A, hA, hAr⟩ := h.ex (k + 1) hk
      have h6 := h.nested' h5 hA (by omega)
      have h7 : (A \ range (2 * k)).card = 2 := by
        rw [card_sdiff_of_subset h6, hA.2, hAr, card_range]; omega
      obtain ⟨e, f, hef, h8⟩ : ∃ e f, e < f ∧ A \ range (2 * k) = {e, f} := by
        obtain ⟨x, y, hxy, h8⟩ := card_eq_two.1 h7
        rcases Nat.lt_or_ge x y with h9 | h9
        · exact ⟨x, y, h9, h8⟩
        · exact ⟨y, x, by omega, by rw [h8, pair_comm]⟩
      have he : e ∈ A \ range (2 * k) := by rw [h8]; simp
      have hf : f ∈ A \ range (2 * k) := by rw [h8]; simp
      rw [mem_sdiff, mem_range, not_lt] at he hf
      have hfm := mem_range.1 (hA.1 hf.1)
      have h9 := h.squeeze hR h3 h6 hAr.le he.2 hef hfm he.1 hf.1
      have h10 := h.top hR (show f + 1 ≤ m by omega)
      have h11 := h.bot hR (show e ≤ m by omega)
      have h12 : 2 * ht B e < e := by
        by_contra h13
        have h14 := rk_suffix hR (show e ≤ m by omega)
        have h15 : Tight m T B (range m \ range e) := by
          refine ⟨sdiff_subset, ?_⟩
          rw [card_sdiff_of_subset (range_subset_range.2 (by omega)), card_range, card_range]
          omega
        have h16 := h.nested' h2 h15 (by omega) (show 0 ∈ range 2 by simp)
        rw [mem_sdiff, mem_range, mem_range] at h16
        omega
      have h13 : f + 1 = 2 * (k + 1) := by omega
      rw [← h13]
      omega
  refine eq_evens (hlen ▸ hR.subT) key fun k hk => ?_
  have := h.top hR (show 2 * k + 1 ≤ m by omega)
  omega

lemma Extremal.rv {m : ℕ} (h : Extremal m T B) (hR : Region m T B) :
    Extremal m (rv m B) (rv m T) := by
  have hc : (Contacts.rv m B).card = T.card := by rw [card_rv hR.subB, hR.card]
  have hk : ∀ {A}, A ⊆ range m → rk m (Contacts.rv m B) (Contacts.rv m T) A =
      rk m T B (Contacts.rv m A) := by
    intro A hA
    have := rk_rv hR (rv_sub m A)
    rwa [rv_rv hA] at this
  have ht' : ∀ {A}, Tight m (Contacts.rv m B) (Contacts.rv m T) A →
      Tight m T B (Contacts.rv m A) := by
    rintro A ⟨h1, h2⟩
    exact ⟨rv_sub m A, by rw [card_rv h1, h2, hk h1]⟩
  refine ⟨by rw [hc, ← h.len], fun A hA => ?_, fun k hk' => ?_, fun A A' h1 h2 h3 => ?_,
    fun k => ?_⟩
  · rw [hk hA, ← card_rv hA]; exact h.le _ (rv_sub m A)
  · obtain ⟨A, hA, hr⟩ := h.ex k (hc ▸ hk')
    have h1 := hk (rv_sub m A)
    rw [rv_rv hA.1] at h1
    exact ⟨Contacts.rv m A, ⟨rv_sub m A, by rw [card_rv hA.1, h1, hA.2]⟩, by rw [h1, hr]⟩
  · have h4 := h.uniq _ _ (ht' h1) (ht' h2) (by rw [← hk h1.1, ← hk h2.1, h3])
    rw [← rv_rv h1.1, h4, rv_rv h2.1]
  · refine le_trans (card_le_card_of_injOn (Contacts.rv m) ?_ ?_) (h.few k)
    · intro A hA
      have hA := mem_filter.1 (mem_coe.1 hA)
      have h1 := mem_powerset.1 hA.1
      refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (rv_sub m A), ?_, ?_⟩)
      · rw [← hk h1]; exact hA.2.1
      · rw [card_rv h1]; exact hA.2.2
    · intro A hA A' hA' h1
      have hA := mem_powerset.1 (mem_filter.1 (mem_coe.1 hA)).1
      have hA' := mem_powerset.1 (mem_filter.1 (mem_coe.1 hA')).1
      rw [← rv_rv hA, h1, rv_rv hA']

lemma rv_evens (n : ℕ) : Contacts.rv (2 * n) (evens n) = odds n := by
  ext i
  rw [mem_rv, evens, odds, mem_filter, mem_filter, mem_range, mem_range]
  omega

/-- **One boundary of an extremal region is a staircase.** -/
theorem Extremal.staircase {m : ℕ} (h : Extremal m T B) (hR : Region m T B) :
    T = evens T.card ∨ B = odds T.card := by
  have hlen := h.len
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · left
    rw [h0, card_eq_zero.1 h0]; rfl
  obtain ⟨A, hA, hr⟩ := h.ex 1 h0
  obtain ⟨e, f, hef, hAe⟩ : ∃ e f, e < f ∧ A = {e, f} := by
    obtain ⟨x, y, hxy, h8⟩ := card_eq_two.1 (by rw [hA.2, hr] : A.card = 2)
    rcases Nat.lt_or_ge x y with h9 | h9
    · exact ⟨x, y, h9, h8⟩
    · exact ⟨y, x, by omega, by rw [h8, pair_comm]⟩
  have he : e ∈ A := by rw [hAe]; simp
  have hf : f ∈ A := by rw [hAe]; simp
  have hfm := mem_range.1 (hA.1 hf)
  have h1 := h.squeeze hR (k := 0) (by simp) (by simp) hr.le (by omega) hef hfm he hf
  have h2 := h.top hR (show f + 1 ≤ m by omega)
  have h3 := h.bot hR (show e ≤ m by omega)
  have h4 := rk_suffix hR (show e ≤ m by omega)
  have h5 := rk_prefix hR (show f + 1 ≤ m by omega)
  have h6 : Tight m T B (range (f + 1)) :=
    ⟨range_subset_range.2 (by omega), by rw [card_range]; omega⟩
  have h7 : Tight m T B (range m \ range e) := by
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset (range_subset_range.2 (by omega)), card_range, card_range]
    omega
  rcases Nat.le_total (rk m T B (range (f + 1))) (rk m T B (range m \ range e)) with h8 | h8
  · left
    have h9 := h.nested' h6 h7 h8 (show 0 ∈ range (f + 1) by simp)
    rw [mem_sdiff, mem_range, mem_range] at h9
    refine h.evens_of_first hR ?_
    have h10 : f + 1 = 2 := by omega
    rwa [h10] at h6
  · right
    have h9 := h.nested' h7 h6 h8 (show m - 1 ∈ range m \ range e by
      rw [mem_sdiff, mem_range, mem_range]; omega)
    rw [mem_range] at h9
    have h10 : Contacts.rv m (range m \ range e) = range 2 := by
      ext x
      rw [mem_rv, mem_sdiff, mem_range, mem_range, mem_range]
      omega
    have h11 : Tight m (Contacts.rv m B) (Contacts.rv m T) (range 2) := by
      rw [← h10]
      exact ⟨rv_sub _ _, by rw [card_rv h7.1, rk_rv hR h7.1, h7.2]⟩
    have h12 := (h.rv hR).evens_of_first hR.rv h11
    rw [card_rv hR.subB, ← hR.card] at h12
    rw [← rv_rv hR.subB, h12, hlen, rv_evens]

end Contacts
