import Proofs.ThreeRowMirror
import Proofs.ThreeRowSigma
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order

/-!
# Symmetries of adjacent pairs on three-row rectangular tableaux

Both involutions of Conjecture 6.9 and both equidistributions of Conjecture 6.7 of
S. Elizalde, *Symmetry of ascent and descent distributions on rectangular and staircase
tableaux* (arXiv:2501.07573).
-/

namespace ThreeRow

open Row

/-- Ballot words with `n` letters of each kind. -/
abbrev Tab (n : ℕ) := {w : List Row // IsBallot n w}

instance (n : ℕ) : Finite (Tab n) := by
  have h : {w : List Row | IsBallot n w} ⊆ {w | w.length = 3 * n} := by
    rintro w ⟨h1, h2, h3, -⟩
    have : ∀ l : List Row, l.length = l.count one + l.count two + l.count three := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => cases x <;> simp [ih] <;> omega
    simp only [Set.mem_setOf_eq, this w]
    omega
  exact ((List.finite_length_eq Row (3 * n)).subset h).to_subtype

/-- `b r s w`: the number of positions with letter `r` followed by letter `s`. -/
def b {n : ℕ} (r s : Row) (w : Tab n) : ℕ := adj r s w.1

/-- The number of descents. -/
def des {n : ℕ} (w : Tab n) : ℕ := b one two w + b one three w + b two three w

/-- A bijection that acts on a statistic through an involution of the values can be replaced
by an involution with the same effect on the statistic. -/
theorem exists_involution {X S : Type} (s : X → S) (t : S → S) (ht : Function.Involutive t)
    (f : X ≃ X) (hf : ∀ x, s (f x) = t (s x)) :
    ∃ g : X → X, Function.Involutive g ∧ ∀ x, s (g x) = t (s x) := by
  classical
  let lt : S → S → Prop := WellOrderingRel
  have asym : ∀ {a c}, lt a c → ¬ lt c a := fun h h' => asymm h h'
  have hf' : ∀ x, s (f.symm x) = t (s x) := by
    intro x
    have := hf (f.symm x)
    rw [f.apply_symm_apply] at this
    rw [this, ht]
  let g : X → X := fun x =>
    if lt (s x) (t (s x)) then f x else if lt (t (s x)) (s x) then f.symm x else x
  have irr : ∀ x, ¬ lt (s x) (t (s x)) → ¬ lt (t (s x)) (s x) → s x = t (s x) := by
    intro x h1 h2
    rcases trichotomous_of lt (s x) (t (s x)) with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2
  refine ⟨g, ?_, ?_⟩
  · intro x
    by_cases h1 : lt (s x) (t (s x))
    · have e : g x = f x := by simp [g, h1]
      rw [e]
      simp only [g, hf, ht (s x)]
      rw [if_neg (asym h1), if_pos h1, f.symm_apply_apply]
    · by_cases h2 : lt (t (s x)) (s x)
      · have e : g x = f.symm x := by simp [g, h1, h2]
        rw [e]
        simp only [g, hf', ht (s x)]
        rw [if_pos h2, f.apply_symm_apply]
      · have e : g x = x := by simp [g, h1, h2]
        rw [e, e]
  · intro x
    by_cases h1 : lt (s x) (t (s x))
    · have e : g x = f x := by simp [g, h1]
      rw [e, hf]
    · by_cases h2 : lt (t (s x)) (s x)
      · have e : g x = f.symm x := by simp [g, h1, h2]
        rw [e, hf']
      · have e : g x = x := by simp [g, h1, h2]
        rw [e]; exact irr x h1 h2

/-- The mirror bijection followed by reverse complementation. -/
theorem exists_alpha_equiv {n : ℕ} (hn : 0 < n) : ∃ f : Tab n ≃ Tab n, ∀ w,
    b one one (f w) = b two one w ∧ b one two (f w) = b two three w ∧
    b one three (f w) = b two two w ∧ b two one (f w) = b one one w ∧
    b two two (f w) = b one three w ∧ b two three (f w) = b one two w ∧
    b three one (f w) = b three one w ∧ b three two (f w) = b three three w ∧
    b three three (f w) = b three two w := by
  choose m hm1 hm2 hm3 using fun w : Tab n => mirror_exists hn w.2
  let f : Tab n → Tab n := fun w => ⟨(m w).reverse.map comp, (hm2 w).revComp⟩
  have hinj : Function.Injective f := by
    intro w w' h
    have h1 := congrArg Subtype.val h
    have h2 : m w = m w' := by
      have := congrArg (fun l => (l.map comp).reverse) h1
      simpa [f, Function.comp_def] using this
    have h3 := hm1 w
    rw [h2] at h3
    have := h3.inj (hm1 w')
    exact Subtype.ext (List.reverse_injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
  intro w
  have e : ∀ r s, b r s (f w) = adj (comp s) (comp r) (m w) := by
    intro r s
    simp only [b, f]
    rw [adj_map_comp, adj_reverse]
  have h1 := hm3 w one
  have h2 := hm3 w two
  have h3 := hm3 w three
  simp only [phi] at h1 h2 h3
  simp only [Equiv.ofBijective_apply, e]
  simp only [comp, b]
  exact ⟨h2.1, h2.2.1, h2.2.2, h1.1, h1.2.1, h1.2.2, h3.1, h3.2.1, h3.2.2⟩

/-- **Elizalde's Conjecture 6.9, first involution.** -/
theorem exists_alpha {n : ℕ} (hn : 0 < n) : ∃ f : Tab n → Tab n, Function.Involutive f ∧ ∀ w,
    b one one (f w) = b two one w ∧ b one two (f w) = b two three w ∧
    b one three (f w) = b two two w ∧ b two one (f w) = b one one w ∧
    b two two (f w) = b one three w ∧ b two three (f w) = b one two w ∧
    b three one (f w) = b three one w ∧ b three two (f w) = b three three w ∧
    b three three (f w) = b three two w := by
  obtain ⟨f, hf⟩ := exists_alpha_equiv hn
  let s : Tab n → Row → Row → ℕ := fun w r c => b r c w
  let t : (Row → Row → ℕ) → Row → Row → ℕ := fun M r c =>
    match r, c with
    | one, one => M two one
    | one, two => M two three
    | one, three => M two two
    | two, one => M one one
    | two, two => M one three
    | two, three => M one two
    | three, one => M three one
    | three, two => M three three
    | three, three => M three two
  have ht : Function.Involutive t := by
    intro M; funext r c; cases r <;> cases c <;> rfl
  obtain ⟨g, hg1, hg2⟩ := exists_involution s t ht f (by
    intro w; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hf w
    funext r c; cases r <;> cases c <;> assumption)
  refine ⟨g, hg1, fun w => ?_⟩
  have h := fun r c => congrFun (congrFun (hg2 w) r) c
  exact ⟨h one one, h one two, h one three, h two one, h two two, h two three,
    h three one, h three two, h three three⟩

/-- The involution exchanging `b one one` and `b one two - 1` and preserving the third
column. -/
theorem exists_sigma {n : ℕ} (hn : 0 < n) : ∃ f : Tab n → Tab n, Function.Involutive f ∧ ∀ w,
    b one one (f w) + 1 = b one two w ∧ b one two (f w) = b one one w + 1 ∧
    b one three (f w) = b one three w ∧ b two three (f w) = b two three w ∧
    b three three (f w) = b three three w := by
  choose f hf1 hf2 using fun w : Tab n => sigma_exists hn w.2
  let g : Tab n → Tab n := fun w => ⟨f w, hf1 w⟩
  refine ⟨g, ?_, ?_⟩
  · intro w
    obtain ⟨v, v', Z, e1, e2, h1, h2⟩ := hf2 w
    obtain ⟨u, u', Y, e3, e4, h3, h4⟩ := hf2 (g w)
    have e5 : v' = u := by
      have : one :: v' = one :: u := e2.symm.trans e3
      simpa using this
    subst e5
    obtain rfl := h2.unique_right h3
    rw [sw_map] at h4
    obtain rfl := h1.unique_left h4
    exact Subtype.ext (e4.trans e1.symm)
  · intro w
    obtain ⟨v, v', Z, e1, e2, h1, h2⟩ := hf2 w
    have := sigma_stats h1 h2
    simp only [b, g]
    rw [e1, e2]
    exact this

/-- **Elizalde's Conjecture 6.9, second involution.** -/
theorem exists_delta {n : ℕ} (hn : 0 < n) : ∃ f : Tab n → Tab n, Function.Involutive f ∧ ∀ w,
    b two one (f w) + 1 = b two three w ∧ b two three (f w) = b two one w + 1 ∧
    b one two (f w) = b one two w ∧ b two two (f w) = b two two w ∧
    b three two (f w) = b three two w := by
  obtain ⟨a, ha⟩ := exists_alpha_equiv hn
  obtain ⟨s, hs1, hs2⟩ := exists_sigma hn
  refine ⟨fun w => a.symm (s (a w)), fun w => by simp [hs1 (a w)], fun w => ?_⟩
  obtain ⟨h1, h2, h3, -, -, h6, -, -, h9⟩ := ha w
  obtain ⟨k1, k2, k3, -, -, k6, -, -, k9⟩ := ha (a.symm (s (a w)))
  rw [a.apply_symm_apply] at k1 k2 k3 k6 k9
  obtain ⟨p1, p2, p3, p4, p5⟩ := hs2 (a w)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem card_eq_of_involutive {X : Type} (f : X → X) (hf : Function.Involutive f)
    (p q : X → Prop) (h : ∀ x, p (f x) ↔ q x) :
    Nat.card {x // p x} = Nat.card {x // q x} :=
  Nat.card_congr ((hf.toPerm f).subtypeEquiv (fun x => by
    rw [← h]; simp [hf x]))

/-- **Elizalde's Conjecture 6.7, first statistic.** -/
theorem st1_equidistributed {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.card {w : Tab n // b one two w + b two two w + b two three w = k} =
      Nat.card {w : Tab n // des w = k} := by
  obtain ⟨f, hf, h⟩ := exists_alpha hn
  refine card_eq_of_involutive f hf _ _ fun w => ?_
  obtain ⟨-, h2, -, -, h5, h6, -⟩ := h w
  rw [h2, h5, h6, des]
  constructor <;> intro h <;> omega

/-- **Elizalde's Conjecture 6.7, second statistic.** -/
theorem st2_equidistributed {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.card {w : Tab n // b one one w + b one three w + b two three w + 1 = k} =
      Nat.card {w : Tab n // des w = k} := by
  obtain ⟨f, hf, h⟩ := exists_sigma hn
  refine card_eq_of_involutive f hf _ _ fun w => ?_
  obtain ⟨h1, -, h3, h4, -⟩ := h w
  rw [h3, h4, des]
  constructor <;> intro h <;> omega

end ThreeRow
