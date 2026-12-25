import Proofs.ShLast
import Mathlib.Data.List.GetD

/-!
# The last block of a run for in-shuffles
-/

namespace ShQ

lemma F_top (d : ℕ → ℕ) (n M x : ℕ) : F (fun M => D M) d M (n + 1) x =
    (D M)^[d 0] (F (fun M => D M) (fun i => d (i + 1)) (M - 2) n x + 2) := by
  induction n generalizing x with
  | zero => simp [F]
  | succ n ih =>
    rw [F, ih, F]
    rw [show M - 2 * (n + 1) = M - 2 - 2 * n by omega]

lemma D_symm {j c : ℕ} (e : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ 2 * j) :
    (inPos j)^[e] (2 * j + 1 - c) + (D (2 * j + 1))^[e] c = 2 * j + 1 ∧
      1 ≤ (D (2 * j + 1))^[e] c ∧ (D (2 * j + 1))^[e] c ≤ 2 * j := by
  induction e with
  | zero => simp only [Function.iterate_zero, id]; omega
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize (inPos j)^[e] (2 * j + 1 - c) = a at *
    generalize (D (2 * j + 1))^[e] c = b at *
    simp only [inPos, D]
    split_ifs <;> omega

/-- The final position, counted from the bottom, of the two cards that enter with entry `n`. -/
def G2 (t : List ℕ) (n c : ℕ) : ℕ :=
  F (fun M => D M) (fun i => t.getD i 0) (2 * t.length + 1) n
    ((D (2 * t.length + 1 - 2 * n))^[t.getD n 0] c)

lemma pos_G2 (t : List ℕ) : ∀ n < t.length, ∀ c, 1 ≤ c → c ≤ 2 →
    pos inPos t (2 * (t.length - n) + 1 - c) + G2 t n c = 2 * t.length + 1 ∧
      1 ≤ G2 t n c ∧ G2 t n c ≤ 2 * t.length := by
  induction t with
  | nil => intro n hn; simp at hn
  | cons e t ih =>
    intro n hn c h1 h2
    cases n with
    | zero =>
      have h := D_symm (j := t.length + 1) (c := c) e h1 (by omega)
      simp only [G2, F, pos, List.length_cons, Nat.sub_zero, Nat.mul_zero, List.getD_cons_zero]
      rw [ite_eq_left (by omega), pos_big t (by omega)]
      exact h
    | succ n =>
      have hn' : n < t.length := by simpa using hn
      obtain ⟨a1, a2, a3⟩ := ih n hn' c h1 h2
      have h := D_symm (j := t.length + 1) (c := G2 t n c + 2) e (by omega) (by omega)
      have g : G2 (e :: t) (n + 1) c = (D (2 * (t.length + 1) + 1))^[e] (G2 t n c + 2) := by
        simp only [G2, F_top, List.length_cons, List.getD_cons_zero, List.getD_cons_succ]
        rw [show 2 * (t.length + 1) + 1 - 2 = 2 * t.length + 1 by omega,
          show 2 * (t.length + 1) + 1 - 2 * (n + 1) = 2 * t.length + 1 - 2 * n by omega]
      rw [g]
      simp only [pos, List.length_cons]
      rw [ite_eq_left (by omega),
        show 2 * (t.length + 1 - (n + 1)) + 1 - c = 2 * (t.length - n) + 1 - c by omega,
        show pos inPos t (2 * (t.length - n) + 1 - c) =
          2 * (t.length + 1) + 1 - (G2 t n c + 2) by omega]
      exact h

lemma getD_le {t : List ℕ} (h : ∀ e ∈ t, e ≤ 2) (i : ℕ) : t.getD i 0 ≤ 2 := by
  by_cases hi : i < t.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

/-- Two blocks whose largest sizes are shuffled equally often have the same length. -/
lemma in_same {t t' : List ℕ} {r r' : List (List ℕ)} (g : Good t) (g' : Good t')
    (h0 : t.getD 0 0 = t'.getD 0 0) (h1 : t.getD 0 0 ≠ 0) (hlt : t.length < t'.length)
    (h2 : tot r + 2 * t.length = tot r' + 2 * t'.length)
    (h3 : ∀ i, 1 ≤ i → i ≤ tot r + 2 * t.length → op inPos (t :: r) i = op inPos (t' :: r') i) :
    False := by
  have hL : 1 ≤ t.length := by
    rcases t with _ | ⟨a, t⟩
    · simp at h1
    · simp
  refine no_agree (L := t.length) (r := t'.length - t.length) (d := fun i => t.getD i 0)
    (e := fun i => t'.getD i 0) (by omega) (getD_le g.1) (getD_le g'.1) h0 h1 hL ?_ ?_
  · intro hl
    rcases t with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hl
    · have h4 := g.2.2
      have h5 := g.1 a (by simp)
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at h4
      simp only [List.getD_cons_zero] at h1 ⊢
      omega
    · simp at hl
  · intro n hn c hc1 hc2
    obtain ⟨a1, a2, a3⟩ := pos_G2 t n hn c hc1 hc2
    obtain ⟨b1, b2, b3⟩ := pos_G2 t' n (by omega) c hc1 hc2
    have h := h3 (tot r + (2 * (t.length - n) + 1 - c)) (by omega) (by omega)
    simp only [op] at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      show tot r + (2 * (t.length - n) + 1 - c) - tot r' = 2 * (t'.length - n) + 1 - c by omega] at h
    have : G2 t n c = G2 t' n c := by omega
    simp only [G2] at this
    rw [show 2 * t.length + 1 + 2 * (t'.length - t.length) = 2 * t'.length + 1 by omega]
    exact this

lemma lastEq_in : LastEq inPos := by
  have two : ∀ (s : List ℕ), 1 ≤ s.length →
      inPos (s.length + 1) (inPos (s.length + 1) (2 * (s.length + 1))) + 3 =
        2 * (s.length + 1) := by
    intro s hs; simp only [inPos, D]; split_ifs <;> omega
  have one : ∀ (s : List ℕ), inPos (s.length + 1) (2 * (s.length + 1)) + 1 =
      2 * (s.length + 1) := by
    intro s; simp only [inPos, D]; split_ifs <;> omega
  have single : ∀ (r : List (List ℕ)) (t' : List ℕ) (r' : List (List ℕ)), Good t' →
      (∀ u ∈ r, Good u) → tot ([] :: r) = tot (t' :: r') →
      (∀ i, 1 ≤ i → i ≤ tot ([] :: r) →
        op inPos ([] :: r) i = op inPos (t' :: r') i) →
      size [] = size t' := by
    intro r t' r' g' gr h2 h3
    have top := h3 (tot r + 1) (by omega) (by simp [tot, size])
    rw [op_nil_top] at top
    rcases g'.kind with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
    · rfl
    · simp only [tot, size] at h2 h3
      rw [show tot r + 1 = tot r' + 2 * (s.length + 1) by omega,
        op_one r' s (by omega) (by omega)] at top
      have := one s
      omega
    · exfalso
      simp only [tot, size] at h2 h3
      have b := h3 (tot r) (by omega) (by omega)
      rw [op_low _ _ le_rfl, show tot r = tot r' + 2 * (s.length + 1) by omega,
        op_two r' s (by omega) (by omega)] at b
      have b' := two s hs
      rcases r with _ | ⟨u, r₂⟩
      · simp only [tot] at h2; omega
      rcases (gr u (by simp)).kind with rfl | ⟨s₂, rfl⟩ | ⟨s₂, rfl, hs₂⟩
      · simp only [tot, size] at h2
        rw [show tot r' + 2 * (s.length + 1) = tot r₂ + 1 by omega, op_nil_top] at b
        omega
      · simp only [tot, size] at h2
        rw [show tot r' + 2 * (s.length + 1) = tot r₂ + 2 * (s₂.length + 1) by omega,
          op_one r₂ s₂ (by omega) (by omega)] at b
        have := one s₂
        omega
      · simp only [tot, size] at h2
        rw [show tot r' + 2 * (s.length + 1) = tot r₂ + (2 * (s₂.length + 1) + 1) by omega,
          op_two_top] at b
        omega
  have mixed : ∀ (s : List ℕ) (r : List (List ℕ)) (s' : List ℕ) (r' : List (List ℕ)),
      tot ((1 :: s) :: r) = tot ((2 :: s') :: r') →
      (∀ i, 1 ≤ i → i ≤ tot ((1 :: s) :: r) →
        op inPos ((1 :: s) :: r) i = op inPos ((2 :: s') :: r') i) → False := by
    intro s r s' r' h2 h3
    simp only [tot, size] at h2 h3
    have a := h3 (tot r + 2 * (s.length + 1)) (by omega) (by omega)
    rw [op_one r s (by omega) (by omega),
      show tot r + 2 * (s.length + 1) = tot r' + (2 * (s'.length + 1) + 1) by omega,
      op_two_top] at a
    have := one s
    omega
  intro t r t' r' g g' gr gr' h2 h3
  have h3' : ∀ i, 1 ≤ i → i ≤ tot (t' :: r') → op inPos (t' :: r') i = op inPos (t :: r) i :=
    fun i h h' => (h3 i h (h2 ▸ h')).symm
  -- the same number of shuffles at the top
  have same : ∀ e s s', t = e :: s → t' = e :: s' → e ≠ 0 → size t = size t' := by
    rintro e s s' rfl rfl he
    have hl : s.length = s'.length := by
      simp only [tot, size] at h2 h3 h3'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact in_same g g' rfl (by simpa using he) (by simpa using hl)
          (by simp only [List.length_cons]; omega)
          fun i a b => h3 i a (by simp only [List.length_cons] at b; omega)
      · exact in_same g' g rfl (by simpa using he) (by simpa using hl)
          (by simp only [List.length_cons]; omega)
          fun i a b => h3' i a (by simp only [List.length_cons] at b; omega)
    simp only [size, hl]
  rcases g.kind with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
  · exact single r t' r' g' gr h2 h3
  · rcases g'.kind with rfl | ⟨s', rfl⟩ | ⟨s', rfl, hs'⟩
    · exact (single r' _ r g gr' h2.symm h3').symm
    · exact same 1 s s' rfl rfl (by omega)
    · exact (mixed s r s' r' h2 h3).elim
  · rcases g'.kind with rfl | ⟨s', rfl⟩ | ⟨s', rfl, hs'⟩
    · exact (single r' _ r g gr' h2.symm h3').symm
    · exact (mixed s' r' s r h2.symm h3').elim
    · exact same 2 s s' rfl rfl (by omega)

end ShQ
