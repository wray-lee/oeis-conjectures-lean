import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Ascent-plateaus of r-Stirling permutations

Conjectures 5.2, 5.3 and 5.4 of Elizalde, Troyka and Zhuang (arXiv:2209.12436).
-/

open Polynomial

namespace Stir

/-- An `r`-Stirling permutation of order `k`: a word with `r` copies of each of `1, …, k` in which
no letter between two copies of `a` is smaller than `a`. -/
structure IsStirling (r k : ℕ) (l : List ℕ) : Prop where
  count : ∀ i, l.count i = if 1 ≤ i ∧ i ≤ k then r else 0
  nest : ∀ a b, List.Sublist [a, b, a] l → a ≤ b

/-- The number of ascent-plateaus: positions `i` with `l (i - 1) < l i = l (i + 1)`. -/
def ascPlat : List ℕ → ℕ
  | a :: b :: c :: t => (if a < b ∧ b = c then 1 else 0) + ascPlat (b :: c :: t)
  | _ => 0

/-- The number of left ascent-plateaus: a plateau at the first position is also counted. -/
def leftAscPlat (l : List ℕ) : ℕ := ascPlat (0 :: l)

@[simp] lemma ascPlat_nil : ascPlat [] = 0 := rfl
@[simp] lemma ascPlat_one (a : ℕ) : ascPlat [a] = 0 := rfl
@[simp] lemma ascPlat_two (a b : ℕ) : ascPlat [a, b] = 0 := rfl
lemma ascPlat_cons (a b c : ℕ) (t : List ℕ) :
    ascPlat (a :: b :: c :: t) = (if a < b ∧ b = c then 1 else 0) + ascPlat (b :: c :: t) := rfl

lemma ascPlat_big {M : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ M) : ascPlat (M :: u) = ascPlat u := by
  match u with
  | [] => rfl
  | [b] => rfl
  | b :: c :: t =>
    have : ¬ M < b := not_lt.2 (h b (by simp))
    simp [ascPlat_cons, this]

lemma ascPlat_replicate {M : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ M) (r : ℕ) :
    ascPlat (List.replicate r M ++ u) = ascPlat u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, ascPlat_big, ih]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (List.eq_of_mem_replicate hx).le
    · exact h x hx

lemma ascPlat_dup (b : ℕ) (t : List ℕ) : ascPlat (b :: b :: t) = ascPlat (b :: t) := by
  match t with
  | [] => rfl
  | c :: t => simp [ascPlat_cons]

/-- Insert `r` copies of `M` at position `p`. -/
def ins (r M : ℕ) (l : List ℕ) (p : ℕ) : List ℕ := l.take p ++ (List.replicate r M ++ l.drop p)

lemma ascPlat_ins_zero {r M x : ℕ} (hr : 2 ≤ r) (hx : x < M) {u : List ℕ} (h : ∀ y ∈ u, y ≤ M) :
    ascPlat (x :: ins r M u 0) = 1 + ascPlat u := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
  have : x :: ins (2 + r) M u 0 = x :: M :: M :: (List.replicate r M ++ u) := by
    simp [ins, add_comm 2 r, List.replicate_succ]
  rw [this, ascPlat_cons, if_pos ⟨hx, rfl⟩]
  have := ascPlat_replicate h (r + 2)
  simp only [List.replicate_succ, List.cons_append] at this
  rw [this]

/-- The effect of all insertions after a nonempty prefix. -/
lemma sum_ins {r M : ℕ} (hr : 2 ≤ r) (u : List ℕ) (x : ℕ) (hx : x < M) (h : ∀ y ∈ u, y < M) :
    ∑ p ∈ Finset.range (u.length + 1), (X : ℤ[X]) ^ ascPlat (x :: ins r M u p) =
      2 * (ascPlat (x :: u) : ℤ[X]) * X ^ ascPlat (x :: u) +
        (((u.length + 1 : ℕ) : ℤ[X]) - 2 * (ascPlat (x :: u) : ℤ[X])) * X ^ (ascPlat (x :: u) + 1) := by
  induction u generalizing x with
  | nil =>
    have := ascPlat_ins_zero hr hx (u := []) (by simp)
    simp [this, ascPlat]
  | cons b t ih =>
    have hb : b < M := h b (by simp)
    have ht : ∀ y ∈ t, y < M := fun y hy => h y (by simp [hy])
    have ih := ih b hb ht
    have h0 := ascPlat_ins_zero hr hx (u := b :: t) fun y hy => (h y hy).le
    rw [List.length_cons, Finset.sum_range_succ', h0]
    have hs : ∀ p, ins r M (b :: t) (p + 1) = b :: ins r M t p := fun p => rfl
    simp only [hs]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    have hM : ∀ v, ins (2 + r') M v 0 = M :: M :: (List.replicate r' M ++ v) := by
      intro v; simp [ins, add_comm 2 r', List.replicate_succ]
    by_cases he : ∃ t', x < b ∧ t = b :: t'
    · obtain ⟨t', hxb, rfl⟩ := he
      have hs' : ∀ p, ins (2 + r') M (b :: t') (p + 1) = b :: ins (2 + r') M t' p := fun p => rfl
      have e0 : ascPlat (x :: b :: b :: t') = 1 + ascPlat (b :: t') := by
        rw [ascPlat_cons, ascPlat_dup]; simp [hxb]
      have e1 : ascPlat (b :: ins (2 + r') M (b :: t') 0) = 1 + ascPlat (b :: t') :=
        ascPlat_ins_zero hr hb fun y hy => (ht y hy).le
      have e2 : ascPlat (x :: b :: ins (2 + r') M (b :: t') 0) = 1 + ascPlat (b :: t') := by
        rw [← e1, hM, ascPlat_cons]; simp [hb.ne]
      have e3 : ∀ p, ascPlat (x :: b :: b :: ins (2 + r') M t' p) =
          1 + ascPlat (b :: b :: ins (2 + r') M t' p) := by
        intro p; rw [ascPlat_cons]; simp [hxb]
      rw [List.length_cons, Finset.sum_range_succ', e1] at ih
      rw [List.length_cons, Finset.sum_range_succ', e2, e0]
      simp only [hs', e3, ascPlat_dup b t', pow_add, pow_one, ← Finset.mul_sum] at ih ⊢
      push_cast at ih ⊢
      linear_combination (X : ℤ[X]) * ih
    · have e0 : ascPlat (x :: b :: t) = ascPlat (b :: t) := by
        match t, he with
        | [], _ => rfl
        | c :: t', he =>
          have : ¬ (x < b ∧ b = c) := fun h => he ⟨t', h.1, by rw [h.2]⟩
          rw [ascPlat_cons]; simp [this]
      have e1 : ∀ p, ascPlat (x :: b :: ins (2 + r') M t p) =
          ascPlat (b :: ins (2 + r') M t p) := by
        intro p
        match t, p, he with
        | t, 0, _ => rw [hM, ascPlat_cons]; simp [hb.ne]
        | [], p + 1, _ =>
          have : ins (2 + r') M [] (p + 1) = ins (2 + r') M [] 0 := by simp [ins]
          rw [this, hM, ascPlat_cons]; simp [hb.ne]
        | c :: t', p + 1, he =>
          have : ¬ (x < b ∧ b = c) := fun h => he ⟨t', h.1, by rw [h.2]⟩
          have h' : ins (2 + r') M (c :: t') (p + 1) = c :: ins (2 + r') M t' p := rfl
          rw [h', ascPlat_cons]; simp [this]
      simp only [e1, e0]
      rw [ih]
      push_cast
      ring

/-! ### The set of r-Stirling permutations -/

/-- All `r`-Stirling permutations of order `k`, built by insertion of the largest letter. -/
def Q (r : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (Q r k ×ˢ Finset.range (r * k + 1)).image fun x => ins r (k + 1) x.1 x.2

lemma length_ins (r M : ℕ) (l : List ℕ) (p : ℕ) : (ins r M l p).length = l.length + r := by
  have := congrArg List.length (List.take_append_drop p l)
  simp only [ins, List.length_append, List.length_replicate] at this ⊢
  omega

lemma filter_ins {r M : ℕ} {l : List ℕ} (h : M ∉ l) (p : ℕ) :
    (ins r M l p).filter (fun x => x ≠ M) = l := by
  have h1 : ∀ l' : List ℕ, List.Sublist l' l → l'.filter (fun x => x ≠ M) = l' := by
    intro l' hl
    rw [List.filter_eq_self]
    intro a ha
    simpa using fun e : a = M => h (e ▸ hl.subset ha)
  rw [ins, List.filter_append, List.filter_append, h1 _ (List.take_sublist _ _),
    h1 _ (List.drop_sublist _ _)]
  simp

lemma count_ins (r M : ℕ) (l : List ℕ) (p i : ℕ) :
    (ins r M l p).count i = l.count i + if i = M then r else 0 := by
  have h : l.count i = (l.take p).count i + (l.drop p).count i := by
    rw [← List.count_append, List.take_append_drop]
  rw [ins, List.count_append, List.count_append, List.count_replicate, h]
  by_cases hi : i = M
  · simp [hi]; ring
  · have : ¬ M = i := fun e => hi e.symm
    simp [hi, this]

lemma not_mem_of_stirling {r k i : ℕ} {l : List ℕ} (h : IsStirling r k l) (hi : k < i) : i ∉ l := by
  rw [← List.count_eq_zero, h.count, if_neg (by omega)]

lemma le_of_mem_stirling {r k i : ℕ} {l : List ℕ} (h : IsStirling r k l) (hi : i ∈ l) :
    1 ≤ i ∧ i ≤ k := by
  by_contra hc
  exact List.count_pos_iff.2 hi |>.ne' (by rw [h.count, if_neg hc])

/-- The copies of the inserted letter are consecutive. -/
lemma no_gap {r M b : ℕ} {A B : List ℕ} (hA : M ∉ A) (hB : M ∉ B) (hb : b ≠ M) :
    ¬ List.Sublist [M, b, M] (A ++ (List.replicate r M ++ B)) := by
  intro h
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.sublist_append_iff.1 h
  cases l₁ with
  | cons x l =>
    simp only [List.cons_append, List.cons.injEq] at h1
    exact hA (h2.subset (by simp [← h1.1]))
  | nil =>
    rw [List.nil_append] at h1
    subst h1
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.sublist_append_iff.1 h3
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l, z, rfl⟩
    · rw [List.append_nil] at h1
      exact hb (List.eq_of_mem_replicate (h2.subset (a := b) (by simp [← h1])))
    · have : ([M, b] : List ℕ) ++ [M] = (l₁ ++ l) ++ [z] := by simpa using h1
      have := (List.append_inj' this rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact hB (h3.subset (by simp [this]))

lemma stirling_ins {r k : ℕ} {l : List ℕ} (h : IsStirling r k l) (p : ℕ) :
    IsStirling r (k + 1) (ins r (k + 1) l p) := by
  have hM : k + 1 ∉ l := not_mem_of_stirling h (by omega)
  constructor
  · intro i
    rw [count_ins, h.count]
    split_ifs <;> omega
  · intro a b hs
    have mem_le : ∀ x ∈ ins r (k + 1) l p, x ≤ k + 1 := by
      intro x hx
      by_contra hc
      have := List.count_pos_iff.2 hx
      rw [count_ins, h.count, if_neg (by omega), if_neg (by omega)] at this
      omega
    by_cases hb : b = k + 1
    · rw [hb]; exact mem_le a (hs.subset (by simp))
    by_cases ha : a = k + 1
    · subst ha
      exact absurd hs (no_gap (fun h' => hM (List.mem_of_mem_take h'))
        (fun h' => hM (List.mem_of_mem_drop h')) hb)
    · have := hs.filter (fun x => x ≠ k + 1)
      rw [filter_ins hM] at this
      exact h.nest a b (by simpa [ha, hb] using this)

lemma exists_ins {r k : ℕ} (hr : 1 ≤ r) {l : List ℕ} (h : IsStirling r (k + 1) l) :
    ∃ l' p, p ≤ l'.length ∧ IsStirling r k l' ∧ l = ins r (k + 1) l' p := by
  have hc : l.count (k + 1) = r := by rw [h.count, if_pos (by omega)]
  have hm : k + 1 ∈ l := List.count_pos_iff.1 (by omega)
  obtain ⟨A, C, rfl, hA⟩ := List.eq_append_cons_of_mem hm
  obtain ⟨j, B, rfl, hB⟩ : ∃ j B, C = List.replicate j (k + 1) ++ B ∧ B.head? ≠ some (k + 1) := by
    clear h hc hm
    induction C with
    | nil => exact ⟨0, [], rfl, by simp⟩
    | cons c C ih =>
      by_cases hc : c = k + 1
      · obtain ⟨j, B, rfl, hB⟩ := ih
        exact ⟨j + 1, B, by rw [hc]; rfl, hB⟩
      · exact ⟨0, c :: C, rfl, by simpa using hc⟩
  have hB' : k + 1 ∉ B := by
    intro hB2
    cases B with
    | nil => simp at hB2
    | cons b B =>
      have hb : b ≠ k + 1 := by simpa using hB
      have hB3 : k + 1 ∈ B := by
        rcases List.mem_cons.1 hB2 with h' | h'
        · exact absurd h'.symm hb
        · exact h'
      have hs : List.Sublist [k + 1, b, k + 1]
          (A ++ (k + 1) :: (List.replicate j (k + 1) ++ b :: B)) := by
        refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
        refine List.Sublist.cons_cons _ ?_
        refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
        exact List.Sublist.cons_cons _ (List.singleton_sublist.2 hB3)
      have h1 := h.nest _ _ hs
      have h2 := (le_of_mem_stirling h (hs.subset (a := b) (by simp))).2
      omega
  have hj : j + 1 = r := by
    rw [List.count_append, List.count_cons_self, List.count_append, List.count_replicate_self,
      List.count_eq_zero.2 hA, List.count_eq_zero.2 hB'] at hc
    omega
  have hl : A ++ (k + 1) :: (List.replicate j (k + 1) ++ B) = ins r (k + 1) (A ++ B) A.length := by
    simp [ins, ← hj, List.replicate_succ]
  refine ⟨A ++ B, A.length, by simp, ?_, hl⟩
  have hAB : k + 1 ∉ A ++ B := by simp [hA, hB']
  constructor
  · intro i
    have h1 := h.count i
    rw [hl, count_ins] at h1
    by_cases hi : i = k + 1
    · subst hi
      rw [List.count_eq_zero.2 hAB, if_neg (by omega)]
    · rw [if_neg hi, add_zero] at h1
      rw [h1]
      split_ifs <;> omega
  · intro a b hs
    refine h.nest a b (hs.trans ?_)
    refine List.Sublist.append (List.Sublist.refl A) ?_
    exact ((List.sublist_append_right _ B).trans (List.sublist_cons_self _ _))

lemma stirling_zero {r : ℕ} {l : List ℕ} : IsStirling r 0 l ↔ l = [] := by
  constructor
  · intro h
    rw [List.eq_nil_iff_forall_not_mem]
    exact fun a => fun ha => by have := le_of_mem_stirling h ha; omega
  · rintro rfl
    refine ⟨fun i => ?_, fun a b h => by simp at h⟩
    rw [if_neg (by omega)]; rfl

lemma mem_Q {r : ℕ} (hr : 1 ≤ r) {k : ℕ} {l : List ℕ} :
    l ∈ Q r k ↔ IsStirling r k l ∧ l.length = r * k := by
  induction k generalizing l with
  | zero =>
    rw [Q, Finset.mem_singleton, stirling_zero]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [Q, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨l', p, ⟨h1, h2⟩, rfl⟩
      obtain ⟨h3, h4⟩ := ih.1 h1
      exact ⟨stirling_ins h3 p, by rw [length_ins, h4]; ring⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨l', p, hp, h3, rfl⟩ := exists_ins hr h1
      rw [length_ins] at h2
      have h4 : l'.length = r * k := by
        have : r * (k + 1) = r * k + r := by ring
        omega
      exact ⟨l', p, ⟨ih.2 ⟨h3, h4⟩, by omega⟩, rfl⟩

lemma length_of_stirling {r : ℕ} (hr : 1 ≤ r) {k : ℕ} {l : List ℕ} (h : IsStirling r k l) :
    l.length = r * k := by
  induction k generalizing l with
  | zero => rw [stirling_zero.1 h]; simp
  | succ k ih =>
    obtain ⟨l', p, hp, h3, rfl⟩ := exists_ins hr h
    rw [length_ins, ih h3]; ring

lemma coe_Q {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : (Q r k : Set (List ℕ)) = {l | IsStirling r k l} := by
  ext l
  rw [Finset.mem_coe, mem_Q hr]
  exact ⟨fun h => h.1, fun h => ⟨h, length_of_stirling hr h⟩⟩

lemma idx_ins {r M : ℕ} (hr : 1 ≤ r) {l : List ℕ} (h : M ∉ l) {p : ℕ} (hp : p ≤ l.length) :
    (ins r M l p).idxOf M = p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [ins, List.idxOf_append_of_notMem (fun h' => h (List.mem_of_mem_take h')), add_comm 1 r,
    List.replicate_succ, List.cons_append, List.idxOf_cons_self, List.length_take]
  omega

/-- Sums over the words of order `k + 1`. -/
lemma sum_Q {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (F : List ℕ → ℤ[X]) :
    ∑ l ∈ Q r (k + 1), F l =
      ∑ l ∈ Q r k, ∑ p ∈ Finset.range (r * k + 1), F (ins r (k + 1) l p) := by
  rw [Q, Finset.sum_image, Finset.sum_product]
  rintro ⟨l, p⟩ h ⟨l', p'⟩ h' e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, mem_Q hr] at h h'
  have h1 := not_mem_of_stirling h.1.1 (Nat.lt_succ_self k)
  have h2 := not_mem_of_stirling h'.1.1 (Nat.lt_succ_self k)
  have e' : ins r (k + 1) l p = ins r (k + 1) l' p' := e
  have e1 := congrArg (List.filter fun x => x ≠ k + 1) e'
  rw [filter_ins h1, filter_ins h2] at e1
  have e2 := congrArg (List.idxOf (k + 1)) e'
  rw [idx_ins hr h1 (by omega), idx_ins hr h2 (by omega)] at e2
  rw [e1, e2]

/-! ### Generating polynomials -/

/-- Generating polynomial of the ascent-plateaus. -/
noncomputable def C (r k : ℕ) : ℤ[X] := ∑ l ∈ Q r k, X ^ ascPlat l
/-- Generating polynomial of the left ascent-plateaus. -/
noncomputable def Cl (r k : ℕ) : ℤ[X] := ∑ l ∈ Q r k, X ^ leftAscPlat l

lemma coeff_sum_pow (s : Finset (List ℕ)) (g : List ℕ → ℕ) (j : ℕ) :
    (∑ l ∈ s, (X : ℤ[X]) ^ g l).coeff j = ((s.filter fun l => g l = j).card : ℤ) := by
  rw [finsetSum_coeff, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun l _ => by rw [coeff_X_pow]; simp [eq_comm]

lemma coeff_term (N a j : ℕ) (e : ℤ) :
    (((2 * (a : ℤ) + e : ℤ) : ℤ[X]) * X ^ a + (((N : ℤ) - 2 * a : ℤ) : ℤ[X]) * X ^ (a + 1)).coeff j =
      (2 * j + e) * (X ^ a : ℤ[X]).coeff j +
        if j = 0 then 0 else (N - 2 * ((j : ℤ) - 1)) * (X ^ a : ℤ[X]).coeff (j - 1) := by
  rw [coeff_add, ← C_eq_intCast, ← C_eq_intCast, coeff_C_mul, coeff_C_mul]
  simp only [coeff_X_pow]
  rcases j with _ | j
  · by_cases h : a = 0
    · subst h; simp
    · simp [Ne.symm h]
  · simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, if_false]
    by_cases h1 : j + 1 = a <;> by_cases h2 : j = a
    · omega
    · subst h1; simp
    · subst h2; simp
    · simp [h1, h2]

/-- The recurrence for left ascent-plateaus. -/
lemma coeff_Cl_succ {r : ℕ} (hr : 2 ≤ r) (k j : ℕ) :
    (Cl r (k + 1)).coeff j = 2 * j * (Cl r k).coeff j +
      if j = 0 then 0 else (r * k + 1 - 2 * ((j : ℤ) - 1)) * (Cl r k).coeff (j - 1) := by
  have h : ∀ l ∈ Q r k, (∑ p ∈ Finset.range (r * k + 1),
      (X : ℤ[X]) ^ leftAscPlat (ins r (k + 1) l p)).coeff j =
      (2 * j + 0) * (X ^ leftAscPlat l : ℤ[X]).coeff j +
        if j = 0 then 0 else
          (((r * k + 1 : ℕ) : ℤ) - 2 * ((j : ℤ) - 1)) * (X ^ leftAscPlat l : ℤ[X]).coeff (j - 1) := by
    intro l hl
    obtain ⟨h1, h2⟩ := (mem_Q (by omega)).1 hl
    rw [← coeff_term, ← h2]
    unfold leftAscPlat
    rw [sum_ins hr l 0 (by omega) fun y hy => Nat.lt_succ_of_le (le_of_mem_stirling h1 hy).2]
    push_cast
    congr 1
    ring
  rw [Cl, sum_Q (by omega), finsetSum_coeff, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    ← Finset.mul_sum, Cl, finsetSum_coeff, finsetSum_coeff]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, ← Finset.mul_sum]
    push_cast
    ring

/-- The recurrence for ascent-plateaus. -/
lemma coeff_C_succ {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (Stir.C r (k + 1)).coeff j = (2 * j + 1) * (Stir.C r k).coeff j +
      if j = 0 then 0 else (r * k - 2 * ((j : ℤ) - 1)) * (Stir.C r k).coeff (j - 1) := by
  have h : ∀ l ∈ Q r k, (∑ p ∈ Finset.range (r * k + 1),
      (X : ℤ[X]) ^ ascPlat (ins r (k + 1) l p)).coeff j =
      (2 * j + 1) * (X ^ ascPlat l : ℤ[X]).coeff j +
        if j = 0 then 0 else
          (((r * k : ℕ) : ℤ) - 2 * ((j : ℤ) - 1)) * (X ^ ascPlat l : ℤ[X]).coeff (j - 1) := by
    intro l hl
    obtain ⟨h1, h2⟩ := (mem_Q (by omega)).1 hl
    rw [← coeff_term, ← h2]
    cases l with
    | nil =>
      have : 0 < r * k := Nat.mul_pos (by omega) hk
      rw [List.length_nil] at h2
      omega
    | cons x u =>
      have h3 : ∀ y ∈ x :: u, y < k + 1 := fun y hy =>
        Nat.lt_succ_of_le (le_of_mem_stirling h1 hy).2
      rw [List.length_cons, Finset.sum_range_succ']
      have h4 : ∀ p, ins r (k + 1) (x :: u) (p + 1) = x :: ins r (k + 1) u p := fun p => rfl
      have h5 : ascPlat (ins r (k + 1) (x :: u) 0) = ascPlat (x :: u) :=
        ascPlat_replicate (fun y hy => (h3 y hy).le) r
      simp only [h4, h5]
      rw [sum_ins hr u x (h3 x (by simp)) fun y hy => h3 y (by simp [hy])]
      push_cast
      congr 1
      ring
  rw [Stir.C, sum_Q (by omega), finsetSum_coeff, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    ← Finset.mul_sum, Stir.C, finsetSum_coeff, finsetSum_coeff]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, ← Finset.mul_sum]
    push_cast
    ring

lemma Cl_zero (r : ℕ) : Cl r 0 = 1 := by simp [Cl, Q, leftAscPlat]

lemma C_one {r : ℕ} : Stir.C r 1 = 1 := by
  have h : Q r 1 = {List.replicate r 1} := by
    ext l; simp [Q, ins, eq_comm]
  have h2 := ascPlat_replicate (M := 1) (u := []) (by simp) r
  rw [List.append_nil] at h2
  simp [Stir.C, h, h2]

lemma coeff_Cl_big {r : ℕ} (hr : 2 ≤ r) (k j : ℕ) (h : k < j) : (Cl r k).coeff j = 0 := by
  induction k generalizing j with
  | zero => rw [Cl_zero, coeff_one, if_neg (by omega)]
  | succ k ih =>
    rw [coeff_Cl_succ hr, ih j (by omega), if_neg (by omega), ih (j - 1) (by omega)]
    ring

lemma coeff_Cl_top {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (Cl r k).coeff k = ((∏ j ∈ Finset.range k, ((r - 2) * j + 1) : ℕ) : ℤ) := by
  induction k with
  | zero => simp [Cl_zero]
  | succ k ih =>
    rw [coeff_Cl_succ hr, coeff_Cl_big hr k _ (by omega), if_neg (by omega), Nat.add_sub_cancel, ih,
      Finset.prod_range_succ]
    push_cast [Nat.cast_sub hr]
    ring

lemma coeff_Cl_sub (k : ℕ) :
    (Cl 3 (k + 1)).coeff k = (((k + 1).factorial * (k + 1).choose 2 : ℕ) : ℤ) := by
  induction k with
  | zero => rw [coeff_Cl_succ (by omega)]; simp
  | succ k ih =>
    have h1 : (Cl 3 (k + 1)).coeff (k + 1) = ((k + 1).factorial : ℤ) := by
      rw [coeff_Cl_top (by omega)]
      congr 1
      have : ∀ n, ∏ j ∈ Finset.range n, ((3 - 2) * j + 1) = n.factorial := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring
      exact this _
    have h2 : ((k + 1).choose 2 : ℤ) * 2 = (k + 1) * k := by
      have h3 := Nat.choose_two_right (k + 1)
      have h4 : (k + 1).choose 2 * 2 = (k + 1) * k := by
        rw [h3, Nat.add_sub_cancel]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
      exact_mod_cast h4
    have h5 : (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right]
    rw [coeff_Cl_succ (by omega), if_neg (by omega), Nat.add_sub_cancel, ih, h1, h5,
      Nat.factorial_succ (k + 1)]
    push_cast
    linear_combination ((k + 1).factorial : ℤ) * h2

lemma coeff_C_one {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (Stir.C r (k + 1)).coeff 0 = 1 ∧
      4 * (Stir.C r (k + 1)).coeff 1 = (3 ^ (k + 1) - 2 * ((k + 1 : ℕ) : ℤ) - 1) * r := by
  induction k with
  | zero => simp [C_one, coeff_one]
  | succ k ih =>
    constructor
    · rw [coeff_C_succ hr (by omega), ih.1]; simp
    · rw [coeff_C_succ hr (by omega), if_neg one_ne_zero, Nat.sub_self, ih.1]
      have := ih.2
      push_cast at this ⊢
      linear_combination 3 * this

/-! ### The three conjectures -/

lemma ncard_eq {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (g : List ℕ → ℕ) (j : ℕ) :
    ({l | IsStirling r k l ∧ g l = j}.ncard : ℤ) = (∑ l ∈ Q r k, (X : ℤ[X]) ^ g l).coeff j := by
  rw [coeff_sum_pow, ← Set.ncard_coe_finset]
  congr 2
  ext l
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Q hr]
  exact ⟨fun h => ⟨⟨h.1, length_of_stirling hr h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- **Conjecture 5.2**, for `r`-Stirling permutations. -/
theorem conjecture_5_2 {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    4 * ({l | IsStirling r k l ∧ ascPlat l = 1}.ncard : ℤ) = (3 ^ k - 2 * k - 1) * r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [ncard_eq (by omega)]
  exact (coeff_C_one hr k).2

/-- **Conjecture 5.3**, for `r`-Stirling permutations. -/
theorem conjecture_5_3 {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    {l | IsStirling r k l ∧ leftAscPlat l = k}.ncard =
      ∏ j ∈ Finset.range k, ((r - 2) * j + 1) := by
  have := (ncard_eq (by omega) k leftAscPlat k).trans (coeff_Cl_top hr k)
  exact_mod_cast this

/-- **Conjecture 5.4**, for `3`-Stirling permutations. -/
theorem conjecture_5_4 {k : ℕ} (hk : 1 ≤ k) :
    {l | IsStirling 3 k l ∧ leftAscPlat l = k - 1}.ncard = k.factorial * k.choose 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have := (ncard_eq (by omega) (k + 1) leftAscPlat k).trans (coeff_Cl_sub k)
  exact_mod_cast this

end Stir
