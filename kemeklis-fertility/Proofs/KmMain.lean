import Proofs.KmBridge
import Proofs.KmGap

/-! Kemeklis's fertility conjecture (arXiv:2408.05378, Conjecture 4.1) holds for words of length at
most eight and fails for every larger length. -/

namespace Km

variable {g g' : ℕ → ℕ}

theorem abAux_eq : ∀ (k : ℕ) (l : List ℕ), l.length ≤ k + 2 →
    abAux k l = W (fun a => l.getD a 0) l.length 0
  | 0, l, h => by
    match l, h with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | _ :: _ :: _ :: _, h => simp at h
  | k + 1, l, h => by
    match l, h with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | x :: y :: z :: l, h =>
      have h1 := abAux_eq k (y :: z :: l) (by simp at h ⊢; omega)
      have h2 := abAux_eq k (x :: y :: z :: l).dropLast (by simp at h ⊢; omega)
      have e1 : W (fun a => (y :: z :: l).getD a 0) (l.length + 2) 0 =
          W (fun a => (x :: y :: z :: l).getD a 0) (l.length + 2) 1 := by
        apply W_congr
        intro a b _ _
        rw [show 1 + a = a + 1 by omega, show 1 + b = b + 1 by omega, Nat.zero_add, Nat.zero_add]
        simp only [List.getD_cons_succ]
      have e2 : W (fun a => (x :: y :: z :: l).dropLast.getD a 0) (l.length + 2) 0 =
          W (fun a => (x :: y :: z :: l).getD a 0) (l.length + 2) 0 := by
        have e : ∀ a, a < l.length + 2 →
            (x :: y :: z :: l).dropLast.getD a 0 = (x :: y :: z :: l).getD a 0 := by
          intro a ha
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_dropLast]
        apply W_congr
        intro a b ha hb
        simp only [Nat.zero_add, e a ha, e b hb]
      rw [show (x :: y :: z :: l).dropLast.length = l.length + 2 by simp, e2] at h2
      rw [show (y :: z :: l).length = l.length + 2 by simp, e1] at h1
      rw [abAux, ite_eq_right (by simp), List.tail_cons, h1, h2]
      rw [show (x :: y :: z :: l).length = l.length + 3 by simp, W]
      simp only [stp, Nat.zero_add, Nat.add_sub_cancel,
        show l.length + 3 - 2 = l.length + 1 by omega,
        show l.length + 3 - 1 = l.length + 2 by omega]

theorem fert_eq (l : List ℕ) : fert l = F (fun a => l.getD a 0) l.length 0 := by
  rw [fert, ab, abAux_eq _ _ (by omega), F]

theorem Nd_of_nodup {l : List ℕ} (h : l.Nodup) : Nd (fun a => l.getD a 0) l.length 0 := by
  intro a b _ hab hb he
  simp only at he
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
  have := (List.Nodup.getElem_inj_iff h).1 he
  omega

/-- The two patterns of the conjecture. -/
abbrev pats : Finset PatternPerm := {PatternPerm.perm213, PatternPerm.perm231}

theorem exists_window {n : ℕ} (hn : 2 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats)
    (π : Equiv.Perm (Fin n)) :
    ∃ g : ℕ → ℕ, Nd g n 0 ∧ π.consecutiveFertility {σ} = F g n 0 := by
  obtain ⟨l, rfl, h1, h2⟩ := exists_word hn σ hσ π
  exact ⟨_, Nd_of_nodup h1, h2.trans (fert_eq l)⟩

theorem rk_lt {n i b : ℕ} (hb : b < n) : rk g n i b < n := by
  have : rk g n i b < ∑ _j ∈ Finset.range n, 1 := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨b, Finset.mem_range.2 hb, by simp⟩
    split_ifs <;> omega
  simpa using this

/-- Every window with distinct letters gives a permutation with the same fertility. -/
theorem realize {n : ℕ} (hn : 2 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats) (h : Nd g n 0) :
    ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = F g n 0 := by
  have hinj : Function.Injective fun a : Fin n => (⟨rk g n 0 a, rk_lt a.2⟩ : Fin n) := by
    intro a b hab
    have hab : rk g n 0 a = rk g n 0 b := congrArg Fin.val hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    have key : g (0 + a) ≠ g (0 + b) := by
      rcases Nat.lt_or_gt_of_ne hne' with h' | h'
      · exact h _ _ (by omega) (by omega) (by omega)
      · exact (h _ _ (by omega) (by omega) (by omega)).symm
    rcases Nat.lt_or_gt_of_ne key with h' | h'
    · exact absurd ((rk_lt_iff a.2).2 h') (by omega)
    · exact absurd ((rk_lt_iff b.2).2 h') (by omega)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hw : (List.finRange n).map (fun a => rk g n 0 a.val) = rkw g n 0 := by
    apply List.ext_getElem
    · simp [rkw]
    · intro i h1 h2; simp [rkw]
  have hF : fert (rkw g n 0) = F g n 0 := by rw [fert_eq, ← fastF_eq, fastF_rkw]
  rcases Finset.mem_insert.1 hσ with rfl | h2
  · refine ⟨π, ?_⟩
    rw [fertility_213 hn, ← hF, ← hw, Equiv.Perm.toWord_def, List.map_map]
    rfl
  · rw [Finset.mem_singleton.1 h2]
    refine ⟨π.trans Fin.revPerm, ?_⟩
    rw [fertility_231 hn, ← hF, ← hw, Equiv.Perm.toWord_def, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    change (Fin.rev (Fin.rev (π a))).val = _
    rw [Fin.rev_rev]
    rfl

/-! ### The missing value -/

/-- For `n ≥ 10` and both patterns, `2 ^ (n - 3) - 5` is not a fertility. -/
theorem fertility_ne {n : ℕ} (hn : 10 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats)
    (π : Equiv.Perm (Fin n)) : π.consecutiveFertility {σ} ≠ 2 ^ (n - 3) - 5 := by
  obtain ⟨g, h1, h2⟩ := exists_window (by omega) hσ π
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have h3 := F_ne k 0 h1
  have h4 : 2 ^ 7 ≤ 2 ^ (k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h2, show k + 10 - 3 = k + 7 by omega]
  omega

/-- For `n = 9` and both patterns, 55 is not a fertility. -/
theorem fertility_ne_nine {σ : PatternPerm} (hσ : σ ∈ pats) (π : Equiv.Perm (Fin 9)) :
    π.consecutiveFertility {σ} ≠ 55 := by
  obtain ⟨g, h1, h2⟩ := exists_window (by omega) hσ π
  rw [h2]
  exact F_nine 0 h1

/-- A fertility on `n ≥ 3` letters is at most `2 ^ (n - 3)` or equal to `2 ^ (n - 2)`. -/
theorem fertility_le_or_eq {n : ℕ} (hn : 3 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats)
    (π : Equiv.Perm (Fin n)) :
    π.consecutiveFertility {σ} ≤ 2 ^ (n - 3) ∨
      π.consecutiveFertility {σ} = 2 ^ (n - 2) := by
  obtain ⟨g, -, h2⟩ := exists_window (by omega) hσ π
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [h2, show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega]
  by_cases h : Inc g (k + 3) 0
  · exact Or.inr (F_inc h)
  · exact Or.inl (F_le_of_not_inc k 0 h)

/-! ### The five values above the gap -/

theorem Q_congr {k i i' : ℕ} (H : ∀ a b, g (i + a) < g (i + b) ↔ g' (i' + a) < g' (i' + b)) :
    Q g k i ↔ Q g' k i' := by
  have hI : ∀ n, Inc g n i ↔ Inc g' n i' := fun n => Inc_congr fun a b _ _ => H a b
  exact and_congr (H 0 1) (and_congr (H 0 (k + 3)) (and_congr (H 1 (k + 4))
    (and_congr (H (k + 3) (k + 4)) (and_congr (not_congr (and_congr (H (k + 3) (k + 2))
      (H (k + 2) (k + 4)))) (or_congr (and_congr (hI _) (not_congr (H (k + 2) (k + 3))))
        (and_congr (hI _) (and_congr (H k (k + 2)) (and_congr (H (k + 2) (k + 3))
          (H (k + 3) (k + 1))))))))))

theorem Q_grow : ∀ (k i d : ℕ),
    (∀ j, i ≤ j → j < i + k → g j < g (j + 1)) → Q g 5 (i + k) →
    F g 10 (i + k) + d = 2 ^ 7 → Q g (k + 5) i ∧ F g (k + 10) i + d = 2 ^ (k + 7)
  | 0, _, _, _, h1, h2 => ⟨by simpa using h1, by simpa using h2⟩
  | k + 1, i, d, h, h1, h2 => by
    have e : i + 1 + k = i + (k + 1) := by omega
    obtain ⟨h3, h4⟩ := Q_grow k (i + 1) d (fun j x y => h j (by omega) (by omega))
      (by rw [e]; exact h1) (by rw [e]; exact h2)
    have h5 : Q g (k + 6) i := Q_cons h3 (h i le_rfl (by omega))
    have h6 : F g (k + 11) i = F g (k + 10) (i + 1) + 2 ^ (k + 7) := F_Q h5
    refine ⟨h5, ?_⟩
    change F g (k + 11) i + d = 2 ^ (k + 7 + 1)
    rw [pow_succ]
    omega

instance (g : ℕ → ℕ) (k i : ℕ) : Decidable (Q g k i) := by unfold Q X; infer_instance

/-- A stable word of length ten can be prolonged without changing the loss. -/
theorem exists_of_word (t : List ℕ) (d k : ℕ) (hl : t.length = 10) (hn : t.Nodup)
    (h0 : Q (fun a => t.getD a 0) 5 0) (hF : fastF t + d = 2 ^ 7) :
    ∃ g : ℕ → ℕ, Nd g (k + 10) 0 ∧ F g (k + 10) 0 + d = 2 ^ (k + 7) := by
  let g : ℕ → ℕ := fun j => if j < k then j else t.getD (j - k) 0 + k
  have g1 : ∀ j, j < k → g j = j := fun j hj => ite_eq_left hj
  have g2 : ∀ j, g (k + j) = t.getD j 0 + k := fun j => by
    change (if k + j < k then _ else _) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have g3 : ∀ j, k ≤ j → k ≤ g j := fun j hj => by
    obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
    rw [g2]; omega
  have H : ∀ a b, g (k + a) < g (k + b) ↔ t.getD (0 + a) 0 < t.getD (0 + b) 0 := by
    intro a b
    rw [g2, g2, Nat.zero_add, Nat.zero_add]; omega
  have hd := Nd_of_nodup hn
  rw [hl] at hd
  refine ⟨g, ?_, (Q_grow k 0 d ?_ ?_ ?_).2⟩
  · intro a b _ hab hb
    by_cases ha : a < k
    · rw [g1 a ha]
      by_cases hb' : b < k
      · rw [g1 b hb']; omega
      · have := g3 b (by omega); omega
    · obtain ⟨a, rfl⟩ : ∃ m, a = k + m := ⟨a - k, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ m, b = k + m := ⟨b - k, by omega⟩
      rw [g2, g2]
      have := hd a b (by omega) (by omega) (by omega)
      simp only at this
      omega
  · intro j _ hj
    rw [g1 j (by omega)]
    by_cases hj' : j + 1 < k
    · rw [g1 _ hj']; omega
    · have h1 : j + 1 = k := by omega
      have := g3 (j + 1) (by omega)
      omega
  · rw [Nat.zero_add]
    exact (Q_congr (g' := fun a => t.getD a 0) (i' := 0) H).2 h0
  · rw [Nat.zero_add, F_congr (g' := fun a => t.getD a 0) (i' := 0) fun a b _ _ => H a b, ← hl,
      ← fastF_eq]
    exact hF

/-- The word 4, 1, 2, 3, 5, 6, ... -/
def hd (j : ℕ) : ℕ := if j = 0 then 3 else if j ≤ 3 then j - 1 else j

theorem hd_big {j : ℕ} (h : 4 ≤ j) : hd j = j := by
  rw [hd, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem F_hd : ∀ k, F hd (k + 10) 0 + 3 = 2 ^ (k + 7)
  | 0 => by decide +kernel
  | k + 1 => by
    have ht : Inc hd (k + 10) (0 + 1) := by
      intro j h1 _
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j := by omega
      rcases this with rfl | rfl | rfl | hj
      · decide
      · decide
      · decide
      · rw [hd_big hj, hd_big (by omega)]; omega
    have h0 : ¬ hd 0 < hd (0 + 1) := by decide
    have hc : hd 0 < hd (0 + (k + 8) + 1) := by
      rw [hd_big (by omega : 4 ≤ 0 + (k + 8) + 1), show hd 0 = 3 from rfl]; omega
    have h3 : hd (0 + (k + 8) + 1) < hd (0 + (k + 8) + 2) := ht.lt (by omega) (by omega) (by omega)
    have h4 : hd (0 + (k + 8)) < hd (0 + (k + 8) + 1) := ht.lt (by omega) (by omega) (by omega)
    have e2 : W hd (k + 11) 0 = stp (hd 0) (hd (0 + 1)) (hd (0 + (k + 8))) (hd (0 + (k + 8) + 1))
      (hd (0 + (k + 8) + 2)) (W hd (k + 7 + 3) (0 + 1)) (W hd (k + 10) 0) := rfl
    rw [W_inc (k + 7) _ ht] at e2
    simp only [stp, h0, hc, h3, hc.not_gt, h4.not_gt, false_and, and_self, ite_true, ite_false]
      at e2
    have ih := F_hd k
    change (W hd (k + 11) 0).1 + (W hd (k + 11) 0).2 + 3 = 2 ^ (k + 7 + 1)
    rw [F] at ih
    rw [e2, pow_succ 2 (k + 7)]
    simp only
    omega

theorem Nd_hd (n : ℕ) : Nd hd n 0 := by
  intro a b _ hab _
  simp only [hd]
  split_ifs <;> omega

/-- For `n ≥ 10`, the values `2 ^ (n - 3) - d` with `d ≤ 4` are fertilities. -/
theorem exists_fertility_top {n : ℕ} (hn : 10 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats)
    {d : ℕ} (hd4 : d ≤ 4) :
    ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = 2 ^ (n - 3) - d := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have key : ∃ g : ℕ → ℕ, Nd g (k + 10) 0 ∧ F g (k + 10) 0 + d = 2 ^ (k + 7) := by
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact exists_of_word [0, 1, 2, 3, 4, 5, 6, 9, 7, 8] 0 k rfl (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact exists_of_word [0, 1, 2, 3, 4, 5, 9, 6, 7, 8] 1 k rfl (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact exists_of_word [0, 1, 2, 3, 4, 6, 7, 9, 5, 8] 2 k rfl (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact ⟨hd, Nd_hd _, F_hd k⟩
    · exact exists_of_word [0, 1, 2, 3, 5, 6, 7, 9, 4, 8] 4 k rfl (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
  obtain ⟨g, h1, h2⟩ := key
  obtain ⟨π, h3⟩ := realize (by omega) hσ h1
  refine ⟨π, ?_⟩
  rw [h3, show k + 10 - 3 = k + 7 by omega]
  omega

/-! ### Short words -/

/-- Words realizing all values `1, ..., 2 ^ (n - 3)` for `3 ≤ n ≤ 8`. -/
def short : List (List ℕ) :=
  [[0, 2, 1], [0, 1, 3, 2], [0, 3, 2, 1], [0, 1, 2, 4, 3], [0, 1, 4, 3, 2], [0, 2, 1, 3, 4],
   [0, 2, 4, 1, 3], [0, 1, 2, 3, 5, 4], [0, 1, 2, 5, 4, 3], [0, 1, 3, 2, 4, 5],
   [0, 1, 3, 5, 2, 4], [0, 1, 5, 4, 3, 2], [0, 2, 3, 5, 1, 4], [0, 2, 4, 1, 3, 5],
   [0, 2, 5, 1, 4, 3], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 3, 6, 5, 4], [0, 1, 2, 4, 3, 5, 6],
   [0, 1, 2, 4, 6, 3, 5], [0, 1, 2, 6, 5, 4, 3], [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 4, 6, 2, 5],
   [0, 1, 3, 5, 2, 4, 6], [0, 1, 3, 6, 2, 5, 4], [0, 1, 4, 2, 3, 5, 6], [0, 1, 4, 5, 2, 3, 6],
   [0, 1, 6, 5, 4, 3, 2], [0, 2, 3, 5, 1, 4, 6], [0, 2, 3, 6, 1, 5, 4], [0, 2, 4, 5, 1, 3, 6],
   [0, 2, 6, 1, 5, 4, 3], [0, 1, 2, 3, 4, 5, 7, 6], [0, 1, 2, 3, 4, 7, 6, 5],
   [0, 1, 2, 3, 5, 4, 6, 7], [0, 1, 2, 3, 5, 7, 4, 6], [0, 1, 2, 3, 7, 6, 5, 4],
   [0, 1, 2, 4, 3, 5, 6, 7], [0, 1, 2, 4, 5, 7, 3, 6], [0, 1, 2, 4, 6, 3, 5, 7],
   [0, 1, 2, 4, 7, 3, 6, 5], [0, 1, 2, 5, 3, 4, 6, 7], [0, 1, 2, 5, 6, 3, 4, 7],
   [0, 1, 2, 7, 6, 5, 4, 3], [0, 1, 3, 2, 4, 5, 7, 6], [0, 1, 3, 4, 6, 2, 5, 7],
   [0, 1, 3, 4, 7, 2, 6, 5], [0, 1, 3, 5, 2, 4, 6, 7], [0, 1, 3, 5, 2, 4, 7, 6],
   [0, 1, 3, 5, 6, 2, 4, 7], [0, 1, 3, 6, 2, 4, 5, 7], [0, 1, 3, 7, 2, 6, 5, 4],
   [0, 1, 4, 2, 3, 5, 7, 6], [0, 1, 4, 2, 5, 7, 3, 6], [0, 1, 4, 2, 6, 3, 5, 7],
   [0, 1, 4, 5, 2, 3, 6, 7], [0, 1, 4, 5, 2, 3, 7, 6], [0, 1, 4, 6, 2, 3, 5, 7],
   [0, 2, 1, 4, 6, 3, 5, 7], [0, 2, 4, 5, 1, 3, 7, 6], [0, 2, 4, 5, 6, 1, 3, 7],
   [1, 2, 4, 0, 3, 5, 6, 7], [3, 0, 1, 2, 4, 5, 6, 7], [4, 0, 1, 2, 3, 5, 6, 7]]

theorem short_spec : ((List.range 6).all fun m => (List.range (2 ^ m)).all fun f =>
    short.any fun w => decide (w.length = m + 3) && decide w.Nodup && decide (fastF w = f + 1)) =
      true := by decide +kernel

theorem exists_fertility_short {n : ℕ} (h3 : 3 ≤ n) (h8 : n ≤ 8)
    {σ : PatternPerm} (hσ : σ ∈ pats)
    {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 2 ^ (n - 3)) :
    ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 short_spec (n - 3) (List.mem_range.2 (by omega)))
    (f - 1) (List.mem_range.2 (by omega))
  obtain ⟨w, -, hw⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨w1, w2⟩, w3⟩ := hw
  have w1 : w.length = n := by omega
  have hd := Nd_of_nodup w2
  rw [w1] at hd
  obtain ⟨π, hπ⟩ := realize (by omega) hσ hd
  refine ⟨π, ?_⟩
  rw [hπ, ← w1, ← fastF_eq, w3]
  omega

/-! ### Main results -/

/-- The assertion of the conjecture for a fixed pattern and a fixed length holds exactly for
`n ≤ 8`. -/
theorem interval_iff {n : ℕ} (hn : 3 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats) :
    (∀ f : ℕ, 1 ≤ f → f ≤ 2 ^ (n - 3) →
      ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f) ↔ n ≤ 8 := by
  refine ⟨fun h => ?_, fun h8 f h1 h2 => exists_fertility_short hn h8 hσ h1 h2⟩
  by_contra hc
  by_cases h9 : n = 9
  · subst h9
    obtain ⟨π, hπ⟩ := h 55 (by omega) (by norm_num)
    exact fertility_ne_nine hσ π hπ
  · have h4 : 2 ^ 7 ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨π, hπ⟩ := h (2 ^ (n - 3) - 5) (by omega) (by omega)
    exact fertility_ne (by omega) hσ π hπ

/-- For `n ≥ 10`, `2 ^ (n - 3) - 5` is the largest number up to `2 ^ (n - 3)` that is not a
fertility. -/
theorem isGreatest_missing {n : ℕ} (hn : 10 ≤ n) {σ : PatternPerm} (hσ : σ ∈ pats) :
    IsGreatest {f : ℕ | f ≤ 2 ^ (n - 3) ∧
      ¬ ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f} (2 ^ (n - 3) - 5) := by
  have h4 : 2 ^ 7 ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨⟨by omega, fun ⟨π, hπ⟩ => fertility_ne hn hσ π hπ⟩, ?_⟩
  rintro f ⟨h1, h2⟩
  by_contra hc
  apply h2
  obtain ⟨π, hπ⟩ := exists_fertility_top hn hσ (d := 2 ^ (n - 3) - f) (by omega)
  exact ⟨π, by rw [hπ]; omega⟩

/-- Kemeklis's conjecture is false. -/
theorem not_kemeklisFertilityConjecture : ¬ PatternPerm.KemeklisFertilityConjecture := by
  intro h
  have h1 : PatternPerm.perm213 ∈ pats := by simp
  exact absurd ((interval_iff (n := 9) (by omega) h1).1 (h 9 (by omega) _ h1)) (by omega)

end Km

