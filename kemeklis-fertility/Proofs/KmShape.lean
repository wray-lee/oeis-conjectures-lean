import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-! The two-term recursion on windows of a sequence `g`, and the words of large fertility. -/

namespace Km

/-- One step of the recursion, from the values of the window without its first letter (`t`) and
without its last letter (`i`). -/
def stp (p0 p1 q s r : ℕ) (t i : ℕ × ℕ) : ℕ × ℕ :=
  ((if p0 < p1 ∧ p1 < r then t.1 else 0) + (if p0 < s ∧ s < r then t.2 else 0),
    (if s < p0 ∧ p0 < r then 0 else i.1) + (if s < q ∧ q < r then 0 else i.2))

/-- The pair of counts for the window of length `n` starting at `i`. -/
def W (g : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | 1, _ => (0, 1)
  | 2, _ => (0, 1)
  | k + 3, i => stp (g i) (g (i + 1)) (g (i + k)) (g (i + k + 1)) (g (i + k + 2))
      (W g (k + 2) (i + 1)) (W g (k + 2) i)

/-- The fertility of a window. -/
def F (g : ℕ → ℕ) (n i : ℕ) : ℕ := (W g n i).1 + (W g n i).2

/-- The window is increasing. -/
def Inc (g : ℕ → ℕ) (n i : ℕ) : Prop := ∀ j, i ≤ j → j + 1 < i + n → g j < g (j + 1)

variable {g : ℕ → ℕ}

theorem Inc.lt {n i : ℕ} (h : Inc g n i) {a b : ℕ}
    (ha : i ≤ a) (hab : a < b) (hb : b < i + n) :
    g a < g b := by
  induction b, hab using Nat.le_induction with
  | base => exact h a ha hb
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega) hb)

theorem Inc.tail {n i : ℕ} (h : Inc g (n + 1) i) : Inc g n (i + 1) :=
  fun j h1 h2 => h j (by omega) (by omega)

theorem Inc.init {n i : ℕ} (h : Inc g (n + 1) i) : Inc g n i :=
  fun j h1 h2 => h j h1 (by omega)

theorem Inc.cons {n i : ℕ} (h : Inc g n (i + 1)) (h0 : g i < g (i + 1)) : Inc g (n + 1) i := by
  intro j h1 h2
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · exact h0
  · exact h j h1 (by omega)

theorem Inc.snoc {n i : ℕ} (h : Inc g (n + 1) i) (h0 : g (i + n) < g (i + n + 1)) :
    Inc g (n + 2) i := by
  intro j h1 h2
  by_cases hj : j = i + n
  · subst hj; exact h0
  · exact h j h1 (by omega)

theorem F_le (k i : ℕ) : F g (k + 3) i ≤ F g (k + 2) (i + 1) + F g (k + 2) i := by
  simp only [F, W, stp]
  split_ifs <;> omega

theorem W_snd_le (k i : ℕ) : (W g (k + 3) i).2 ≤ F g (k + 2) i := by
  simp only [F, W, stp]
  split_ifs <;> omega

theorem W_inc : ∀ (k i : ℕ), Inc g (k + 3) i → W g (k + 3) i = (2 ^ k, 2 ^ k)
  | 0, i, h => by
    have h1 := h i (by omega) (by omega)
    have h2 := h (i + 1) (by omega) (by omega)
    simp only [W, stp, Nat.add_zero, h1, h2, h1.not_gt, and_self, false_and, ite_true, ite_false]
    rfl
  | k + 1, i, h => by
    have h1 : g i < g (i + 1) := h.lt (by omega) (by omega) (by omega)
    have h2 : g (i + 1) < g (i + (k + 1) + 2) := h.lt (by omega) (by omega) (by omega)
    have h3 : g i < g (i + (k + 1) + 1) := h.lt (by omega) (by omega) (by omega)
    have h4 : g (i + (k + 1) + 1) < g (i + (k + 1) + 2) := h.lt (by omega) (by omega) (by omega)
    have h5 : g (i + (k + 1)) < g (i + (k + 1) + 1) := h.lt (by omega) (by omega) (by omega)
    rw [W, W_inc k _ h.tail, W_inc k _ h.init]
    simp only [stp, h1, h2, h3, h4, h3.not_gt, h5.not_gt, and_self, false_and, ite_true, ite_false]
    rw [pow_succ, Nat.mul_two]

/-- Increasing up to a descent at the last letter. -/
theorem W_drop : ∀ (k i : ℕ), Inc g (k + 2) i → ¬ g (i + k + 1) < g (i + k + 2) →
    W g (k + 3) i = (0, 2 ^ k)
  | 0, i, h, hr => by
    have h1 := h i (by omega) (by omega)
    simp only [Nat.add_zero] at hr
    simp only [W, stp, Nat.add_zero, hr, h1.not_gt, and_false, false_and, ite_false]
    rfl
  | k + 1, i, h, hr => by
    have h3 : g i < g (i + (k + 1) + 1) := h.lt (by omega) (by omega) (by omega)
    have h5 : g (i + (k + 1)) < g (i + (k + 1) + 1) := h.lt (by omega) (by omega) (by omega)
    have e : ∀ j, i + 1 + k + j = i + (k + 1) + j := fun j => by omega
    rw [W, W_drop k (i + 1) h.tail (by rw [e, e]; exact hr), W_inc k _ h]
    simp only [stp, hr, h3.not_gt, h5.not_gt, and_false, false_and, ite_false, ite_self]
    rw [pow_succ, Nat.mul_two]

theorem F_inc {k i : ℕ} (h : Inc g (k + 3) i) : F g (k + 3) i = 2 ^ (k + 1) := by
  rw [F, W_inc k i h, pow_succ, Nat.mul_two]

theorem F_drop {k i : ℕ} (h : Inc g (k + 2) i) (hr : ¬ g (i + k + 1) < g (i + k + 2)) :
    F g (k + 3) i = 2 ^ k := by
  rw [F, W_drop k i h hr, Nat.zero_add]

/-- A word that is not increasing has fertility at most `2 ^ (n - 3)`. -/
theorem F_le_of_not_inc : ∀ (k i : ℕ), ¬ Inc g (k + 3) i → F g (k + 3) i ≤ 2 ^ k
  | 0, i, h => by
    have h' : ¬ (g i < g (i + 1) ∧ g (i + 1) < g (i + 2)) := by
      rintro ⟨h1, h2⟩
      apply h
      intro j hj1 hj2
      have : j = i ∨ j = i + 1 := by omega
      rcases this with rfl | rfl
      · exact h1
      · exact h2
    simp only [F, W, stp, Nat.add_zero, h', ite_false]
    split_ifs <;> simp
  | k + 1, i, h => by
    by_cases hi : Inc g (k + 3) i
    · have hr : ¬ g (i + (k + 1) + 1) < g (i + (k + 1) + 2) := fun hr => h (Inc.snoc hi hr)
      exact (F_drop hi hr).le
    · have h1 := F_le_of_not_inc k i hi
      by_cases ht : Inc g (k + 3) (i + 1)
      · have h0 : ¬ g i < g (i + 1) := fun h0 => h (ht.cons h0)
        have h2 := W_snd_le (g := g) (k + 1) i
        have h3 : (W g (k + 1 + 3) i).1 ≤ 2 ^ k := by
          rw [W, W_inc k _ ht]
          simp only [stp, h0, false_and, ite_false]
          split_ifs <;> simp
        have h4 : F g (k + 1 + 2) i ≤ 2 ^ k := h1
        rw [F, pow_succ]
        omega
      · have h2 := F_le_of_not_inc k (i + 1) ht
        have h3 := F_le (g := g) (k + 1) i
        have h4 : F g (k + 1 + 2) i ≤ 2 ^ k := h1
        have h5 : F g (k + 1 + 2) (i + 1) ≤ 2 ^ k := h2
        rw [pow_succ]
        omega

/-- A descent followed by an increasing word loses at least one. -/
theorem F_head : ∀ (k i : ℕ), Inc g (k + 3) (i + 1) → g (i + 1) < g i →
    F g (k + 4) i + 1 ≤ 2 ^ (k + 1)
  | 0, i, h, h0 => by
    have h1 := h (i + 1) (by omega) (by omega)
    have h2 := h (i + 2) (by omega) (by omega)
    simp only [F, W, stp, Nat.add_zero, h0.not_gt, h0, false_and, true_and, ite_false]
    split_ifs <;> simp_all
  | k + 1, i, h, h0 => by
    have h1 := F_head k i h.init h0
    have h2 := W_snd_le (g := g) (k + 2) i
    have h3 : (W g (k + 2 + 3) i).1 ≤ 2 ^ (k + 1) := by
      rw [W, W_inc (k + 1) _ h]
      simp only [stp, h0.not_gt, false_and, ite_false]
      split_ifs <;> simp
    have h4 : F g (k + 2 + 2) i + 1 ≤ 2 ^ (k + 1) := h1
    change (W g (k + 2 + 3) i).1 + (W g (k + 2 + 3) i).2 + 1 ≤ _
    rw [pow_succ 2 (k + 1)]
    omega

/-- Increasing, with the largest letter moved two places before the end. -/
def X (g : ℕ → ℕ) (k i : ℕ) : Prop :=
  Inc g (k + 2) i ∧ g (i + k) < g (i + k + 2) ∧ g (i + k + 2) < g (i + k + 3) ∧
    g (i + k + 3) < g (i + k + 1)

theorem F_X : ∀ (k i : ℕ), X g k i → F g (k + 4) i = 2 ^ (k + 1)
  | 0, i, ⟨h, h1, h2, h3⟩ => by
    have h0 := h i (by omega) (by omega)
    simp only [Nat.add_zero] at h1 h2 h3
    have e : i + 1 + 1 = i + 2 := rfl
    have e' : i + 1 + 2 = i + 3 := rfl
    simp only [F, W, stp, Nat.add_zero, Nat.zero_add, e, e']
    split_ifs <;> omega
  | k + 1, i, ⟨h, h1, h2, h3⟩ => by
    have a1 : g i < g (i + 1) := h.lt (by omega) (by omega) (by omega)
    have a2 : g (i + 1) ≤ g (i + (k + 1)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_rfl
      · exact (h.lt (by omega) (by omega) (by omega)).le
    have e : ∀ j, i + 1 + k + j = i + (k + 1) + j := fun j => by omega
    have ht : F g (k + 4) (i + 1) = 2 ^ (k + 1) :=
      F_X k (i + 1) ⟨h.tail, by rw [e]; rw [show i + 1 + k = i + (k + 1) by omega]; exact h1,
        by rw [e, e]; exact h2, by rw [e, e]; exact h3⟩
    have hi : F g (k + 1 + 3) i = 2 ^ (k + 1) := F_drop h (by omega)
    change F g (k + 2 + 3) i = _
    have b1 : g (i + (k + 2)) = g (i + (k + 1) + 1) := rfl
    have b2 : g (i + (k + 2) + 1) = g (i + (k + 1) + 2) := rfl
    have b3 : g (i + (k + 2) + 2) = g (i + (k + 1) + 3) := rfl
    simp only [F] at ht hi ⊢
    rw [W]
    simp only [stp, b1, b2, b3]
    rw [ite_eq_left ⟨a1, by omega⟩, ite_eq_left ⟨by omega, h2⟩, ite_eq_right (by omega),
      ite_eq_right (by omega), pow_succ 2 (k + 1)]
    have ht' : (W g (k + 2 + 2) (i + 1)).1 + (W g (k + 2 + 2) (i + 1)).2 = 2 ^ (k + 1) := ht
    have hi' : (W g (k + 2 + 2) i).1 + (W g (k + 2 + 2) i).2 = 2 ^ (k + 1) := hi
    omega

/-- The stable words: the first letter is small, and deleting the last letter gives a word of
fertility exactly `2 ^ (n - 3)`. Here the length is `k + 5`. -/
def Q (g : ℕ → ℕ) (k i : ℕ) : Prop :=
  g i < g (i + 1) ∧ g i < g (i + k + 3) ∧ g (i + 1) < g (i + k + 4) ∧
    g (i + k + 3) < g (i + k + 4) ∧
    ¬ (g (i + k + 3) < g (i + k + 2) ∧ g (i + k + 2) < g (i + k + 4)) ∧
    ((Inc g (k + 3) i ∧ ¬ g (i + k + 2) < g (i + k + 3)) ∨ X g k i)

theorem F_Q {k i : ℕ} (h : Q g k i) : F g (k + 5) i = F g (k + 4) (i + 1) + 2 ^ (k + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hi : F g (k + 4) i = 2 ^ (k + 1) := by
    rcases h6 with ⟨h6, h7⟩ | h6
    · exact F_drop (k := k + 1) h6 h7
    · exact F_X k i h6
  have hi' : (W g (k + 2 + 2) i).1 + (W g (k + 2 + 2) i).2 = 2 ^ (k + 1) := hi
  change F g (k + 2 + 3) i = _
  simp only [F]
  rw [W]
  have b1 : g (i + (k + 2)) = g (i + k + 2) := rfl
  have b2 : g (i + (k + 2) + 1) = g (i + k + 3) := rfl
  have b3 : g (i + (k + 2) + 2) = g (i + k + 4) := rfl
  simp only [stp, b1, b2, b3]
  rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left ⟨h2, h4⟩,
    ite_eq_right (by omega), ite_eq_right h5, hi']

theorem Q_cons {k i : ℕ} (h : Q g k (i + 1)) (h0 : g i < g (i + 1)) : Q g (k + 1) i := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : ∀ j, i + 1 + k + j = i + (k + 1) + j := fun j => by omega
  rw [e] at h2 h3
  rw [e, e] at h4
  rw [e, e, e] at h5
  refine ⟨h0, h0.trans h2, h2.trans h4, h4, h5, ?_⟩
  rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7, h8, h9⟩
  · rw [e, e] at h7
    exact Or.inl ⟨h6.cons h0, h7⟩
  · rw [e, show i + 1 + k = i + (k + 1) by omega] at h7
    rw [e, e] at h8 h9
    exact Or.inr ⟨h6.cons h0, h7, h8, h9⟩

/-- Letters in the window are distinct. -/
def Nd (g : ℕ → ℕ) (n i : ℕ) : Prop :=
  ∀ a b, i ≤ a → a < b → b < i + n → g a ≠ g b

/-- Classification of the words with fertility at least `2 ^ (n - 3) - 5`, and the gap itself. -/
def Cl (g : ℕ → ℕ) (k i : ℕ) : Prop :=
  2 ^ (k + 2) ≤ F g (k + 5) i + 5 → ¬ Inc g (k + 5) i →
    2 ^ (k + 2) ≠ F g (k + 5) i + 5 ∧
      (Inc g (k + 4) (i + 1) ∨ Inc g (k + 4) i ∨ Q g k i)

/-- An ascent, a descent, then increasing: the loss grows with the length. -/
theorem F_second (base : ∀ i, Nd g 10 i → Cl g 5 i) : ∀ (k i : ℕ), Nd g (k + 10) i →
    Inc g (k + 8) (i + 2) → g i < g (i + 1) → g (i + 2) < g (i + 1) →
      F g (k + 10) i + 6 ≤ 2 ^ (k + 7)
  | 0, i, hn, h, h0, h1 => by
    by_contra hc
    have hc' : ¬ F g 10 i + 6 ≤ 2 ^ 7 := hc
    have hinc : ∀ n, 1 < n → ¬ Inc g n (i + 1) := fun n hn' h' =>
      absurd (h' (i + 1) (by omega) (by omega)) h1.not_gt
    have hinc' : ∀ n, 2 < n → ¬ Inc g n i := fun n hn' h' =>
      absurd (h' (i + 1) (by omega) (by omega)) h1.not_gt
    obtain ⟨-, h2 | h2 | h2⟩ := base i hn (by change 2 ^ 7 ≤ F g 10 i + 5; omega)
      (hinc' _ (by omega))
    · exact hinc _ (by omega) h2
    · exact hinc' _ (by omega) h2
    · obtain ⟨-, -, -, -, -, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := h2
      · exact hinc' _ (by omega) h3
      · exact hinc' _ (by omega) h3
  | k + 1, i, hn, h, h0, h1 => by
    have h2 := F_second base k i (fun a b x y z => hn a b x y (by omega)) h.init h0 h1
    have h3 : F g (k + 6 + 4) (i + 1) + 1 ≤ 2 ^ (k + 6 + 1) := F_head (k + 6) (i + 1) h h1
    have h4 : F g (k + 8 + 3) i ≤ F g (k + 8 + 2) (i + 1) + F g (k + 8 + 2) i := F_le (k + 8) i
    have h5 : F g (k + 8 + 2) (i + 1) + 1 ≤ 2 ^ (k + 7) := h3
    change F g (k + 8 + 3) i + 6 ≤ 2 ^ (k + 7 + 1)
    have h6 : F g (k + 8 + 2) i + 6 ≤ 2 ^ (k + 7) := h2
    rw [pow_succ]
    omega

theorem classify (base : ∀ i, Nd g 10 i → Cl g 5 i) :
    ∀ (k i : ℕ), Nd g (k + 10) i → Cl g (k + 5) i
  | 0, i, hn => base i hn
  | k + 1, i, hn => by
    have hnt : Nd g (k + 10) (i + 1) := fun a b x y z => hn a b (by omega) y (by omega)
    have hni : Nd g (k + 10) i := fun a b x y z => hn a b x y (by omega)
    have hp : 2 ^ 7 ≤ 2 ^ (k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp7 : (2 : ℕ) ^ 7 = 128 := rfl
    intro hF hI
    change 2 ^ (k + 7 + 1) ≤ F g (k + 11) i + 5 at hF
    change ¬ Inc g (k + 11) i at hI
    change 2 ^ (k + 7 + 1) ≠ F g (k + 11) i + 5 ∧
      (Inc g (k + 10) (i + 1) ∨ Inc g (k + 10) i ∨ Q g (k + 6) i)
    rw [pow_succ] at hF ⊢
    by_cases hi : Inc g (k + 10) i
    · have hr : ¬ g (i + (k + 8) + 1) < g (i + (k + 8) + 2) :=
        fun hr => hI (Inc.snoc (n := k + 9) hi hr)
      have h1 : F g (k + 11) i = 2 ^ (k + 7 + 1) := F_drop (k := k + 8) hi hr
      rw [pow_succ] at h1
      exact ⟨by omega, Or.inr (Or.inl hi)⟩
    have hFi : F g (k + 10) i ≤ 2 ^ (k + 7) := F_le_of_not_inc (k + 7) i hi
    have hs : (W g (k + 11) i).2 ≤ F g (k + 10) i := W_snd_le (k + 8) i
    by_cases ht : Inc g (k + 10) (i + 1)
    · refine ⟨?_, Or.inl ht⟩
      have h0 : ¬ g i < g (i + 1) := fun h0 => hI (ht.cons h0)
      have h2 := classify base k i hni
      have e1 : F g (k + 11) i = (W g (k + 11) i).1 + (W g (k + 11) i).2 := rfl
      have e2 : W g (k + 11) i = stp (g i) (g (i + 1)) (g (i + (k + 8))) (g (i + (k + 8) + 1))
        (g (i + (k + 8) + 2)) (W g (k + 7 + 3) (i + 1)) (W g (k + 10) i) := rfl
      rw [W_inc (k + 7) _ ht] at e2
      by_cases hc : g i < g (i + (k + 8) + 1)
      · have h3 : g (i + (k + 8) + 1) < g (i + (k + 8) + 2) :=
          ht.lt (by omega) (by omega) (by omega)
        have h4 : g (i + (k + 8)) < g (i + (k + 8) + 1) := ht.lt (by omega) (by omega) (by omega)
        simp only [stp, h0, hc, h3, hc.not_gt, h4.not_gt, false_and, and_self, ite_true, ite_false]
          at e2
        rw [e2] at e1
        have e3 : F g (k + 10) i = (W g (k + 10) i).1 + (W g (k + 10) i).2 := rfl
        have h5 : 2 ^ (k + 7) ≠ F g (k + 10) i + 5 := by
          intro h6
          exact (h2 (by change 2 ^ (k + 7) ≤ F g (k + 10) i + 5; omega) hi).1 h6
        simp only at e1
        omega
      · simp only [stp, h0, hc, false_and, ite_false] at e2
        have h3 : (W g (k + 11) i).1 = 0 := by rw [e2]
        omega
    have hFt : F g (k + 10) (i + 1) ≤ 2 ^ (k + 7) := F_le_of_not_inc (k + 7) (i + 1) ht
    have hsum : F g (k + 11) i ≤ F g (k + 10) (i + 1) + F g (k + 10) i := F_le (k + 8) i
    by_cases h0 : g i < g (i + 1)
    · obtain ⟨h1, h2⟩ := classify base k (i + 1) hnt
        (by change 2 ^ (k + 7) ≤ F g (k + 10) (i + 1) + 5; omega) ht
      change 2 ^ (k + 7) ≠ F g (k + 10) (i + 1) + 5 at h1
      rcases h2 with h2 | h2 | h2
      · exfalso
        have h3 : ¬ g (i + 1) < g (i + 2) := fun h3 => ht (Inc.cons (i := i + 1) h2 h3)
        have h4 : g (i + 1) ≠ g (i + 2) := hn _ _ (by omega) (by omega) (by omega)
        have h5 : F g (k + 11) i + 6 ≤ 2 ^ (k + 7 + 1) :=
          F_second base (k + 1) i hn h2 h0 (by omega)
        rw [pow_succ] at h5
        omega
      · exact absurd (Inc.cons h2 h0) hi
      · have h3 : Q g (k + 6) i := Q_cons h2 h0
        have h4 : F g (k + 11) i = F g (k + 10) (i + 1) + 2 ^ (k + 7) := F_Q h3
        exact ⟨by omega, Or.inr (Or.inr h3)⟩
    · exfalso
      have e1 : F g (k + 11) i = (W g (k + 11) i).1 + (W g (k + 11) i).2 := rfl
      have e2 : W g (k + 11) i = stp (g i) (g (i + 1)) (g (i + (k + 8))) (g (i + (k + 8) + 1))
        (g (i + (k + 8) + 2)) (W g (k + 10) (i + 1)) (W g (k + 10) i) := rfl
      by_cases hti : Inc g (k + 9) (i + 1)
      · have e : ∀ j, i + 1 + (k + 7) + j = i + (k + 8) + j := fun j => by omega
        have hr : ¬ g (i + (k + 8) + 1) < g (i + (k + 8) + 2) := by
          intro hr
          exact ht (Inc.snoc (n := k + 8) hti (by
            rw [show i + 1 + (k + 8) = i + (k + 8) + 1 by omega]; exact hr))
        have h3 : (W g (k + 11) i).1 = 0 := by
          rw [e2]
          simp only [stp, h0, hr, false_and, and_false, ite_false]
        omega
      · have h3 : F g (k + 9) (i + 1) ≤ 2 ^ (k + 6) := F_le_of_not_inc (k + 6) (i + 1) hti
        have h4 : (W g (k + 10) (i + 1)).2 ≤ F g (k + 9) (i + 1) := W_snd_le (k + 7) (i + 1)
        have h5 : (W g (k + 11) i).1 ≤ (W g (k + 10) (i + 1)).2 := by
          rw [e2]
          simp only [stp, h0, false_and, ite_false]
          split_ifs <;> omega
        have h6 : 2 ^ (k + 7) = 2 ^ (k + 6) * 2 := pow_succ 2 (k + 6)
        omega

end Km
