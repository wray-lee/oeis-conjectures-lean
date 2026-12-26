import Proofs.KmListTen
import Proofs.KmListNine

/-! The missing fertilities. -/

namespace Km

variable {g g' : ℕ → ℕ}

theorem Inc_congr {n i i' : ℕ}
    (h : ∀ a b, a < n → b < n → (g (i + a) < g (i + b) ↔ g' (i' + a) < g' (i' + b))) :
    Inc g n i ↔ Inc g' n i' := by
  rw [← incB_iff, ← incB_iff]
  simp only [incB, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact forall₂_congr fun j hj => h j (j + 1) (by omega) (by omega)

theorem base_ten (i : ℕ) (hn : Nd g 10 i) : Cl g 5 i := by
  intro hF hI
  have hm := mem_S 5 10 i hn (by
    have : 2 ^ 7 ≤ F g 10 i + 5 := hF
    omega)
  have hc := List.all_eq_true.1 list_ten _ hm
  set l := rkw g 10 i with hl
  have H : ∀ a b, a < 10 → b < 10 → (g (i + a) < g (i + b) ↔ l.getD a 0 < l.getD b 0) := by
    intro a b ha hb
    have := rkw_iso (g := g) (i := i) ha hb
    rwa [Nat.zero_add, Nat.zero_add] at this
  have H0 : ∀ n, n ≤ 10 → (Inc g n i ↔ Inc (fun a => l.getD a 0) n 0) := fun n hn' =>
    Inc_congr fun a b ha hb => by rw [Nat.zero_add, Nat.zero_add]; exact H a b (by omega) (by omega)
  have H1 : Inc g 9 (i + 1) ↔ Inc (fun a => l.getD a 0) 9 1 :=
    Inc_congr fun a b ha hb => by
      rw [show i + 1 + a = i + (1 + a) by omega, show i + 1 + b = i + (1 + b) by omega]
      exact H _ _ (by omega) (by omega)
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, incB_iff, decide_eq_true_eq] at hc
  rw [hl, fastF_rkw, ← hl, ← H0 10 le_rfl, ← H0 9 (by omega), ← H1, ← H0 8 (by omega),
    ← H0 7 (by omega)] at hc
  rcases hc with hc | ⟨h1, h2⟩
  · exact absurd hc hI
  · refine ⟨h1, ?_⟩
    rcases h2 with (h2 | h2) | ⟨⟨a1, a2, a3, a4, a5⟩, h2⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨(H 0 1 (by omega) (by omega)).2 a1,
        (H 0 8 (by omega) (by omega)).2 a2,
        (H 1 9 (by omega) (by omega)).2 a3, (H 8 9 (by omega) (by omega)).2 a4, ?_, ?_⟩)
      · rintro ⟨b1, b2⟩
        exact a5 ⟨(H 8 7 (by omega) (by omega)).1 b1, (H 7 9 (by omega) (by omega)).1 b2⟩
      · rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
        · exact Or.inl ⟨b1, fun b => b2 ((H 7 8 (by omega) (by omega)).1 b)⟩
        · exact Or.inr ⟨b1, (H 5 7 (by omega) (by omega)).2 b2,
            (H 7 8 (by omega) (by omega)).2 b3,
            (H 8 6 (by omega) (by omega)).2 b4⟩

/-- No word with `n ≥ 10` distinct letters has fertility `2 ^ (n - 3) - 5`. -/
theorem F_ne (k i : ℕ) (hn : Nd g (k + 10) i) : F g (k + 10) i + 5 ≠ 2 ^ (k + 7) := by
  intro h
  by_cases hI : Inc g (k + 10) i
  · have h1 : F g (k + 10) i = 2 ^ (k + 7 + 1) := F_inc (k := k + 7) hI
    rw [h1, pow_succ] at h
    omega
  · exact (classify base_ten k i hn
      (by change 2 ^ (k + 7) ≤ F g (k + 10) i + 5; omega) hI).1 h.symm

/-- No word with nine distinct letters has fertility 55. -/
theorem F_nine (i : ℕ) (hn : Nd g 9 i) : F g 9 i ≠ 55 := by
  intro h
  have hm := mem_S 9 9 i hn (by rw [h]; omega)
  have hc := List.all_eq_true.1 list_nine _ hm
  rw [fastF_rkw] at hc
  exact of_decide_eq_true hc h

end Km
