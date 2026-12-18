import Proofs.Conj3UK_ArcsG9y

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: G10 (Lemmas 7.1, 7.2)

The four vertices of an `A` cell `w' = T a + J' d + L` have block states
`(T, J')`, `(T+1, J')`, `(T+1, J'+1)`, `(T+2, J'+1)` (all with `c = L`); those of the `B` cell
`C0 - w'` have `(q0, s0)`, `(q0+1, s0)`, `(q0+1, s0+1)`, `(q0+2, s0+1)` with
`q0 = 4k-1-T`, `s0 = 2k-2-J'`, `c = m-1-L`.  `Z_A` membership of a vertex is `kArms` at
`(q/2, s, c)`, so the crosser classification is a linear statement about `kArms`.
-/

namespace Leaper

/-- Case I, `c = l` arm of `kArms`. -/
def kAI (k j t s : ℕ) : Prop :=
  k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s + (k - 1 - j) ≤ t ∧ (k ≤ t → s + (k - 1 - j) + 1 ≤ t)

/-- Case II, `c = l` arm of `kArms`. -/
def kAII (k j t s : ℕ) : Prop :=
  j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
    (k ≤ t → t + (j - (k - 1)) ≤ s) ∧ (t < k → t + (j - (k - 1)) + 1 ≤ s) ∧ s ≤ 2 * k - 1

/-- Crossing pattern of a 4-cycle with base state `(2u+e, s)` for a membership predicate `P t s`
(`x_{v}`, `y_{v+a}`, `x_{v+b}`, `y_{v}` in this order). -/
def kCrossP (P : ℕ → ℕ → Prop) (q s : ℕ) : Prop :=
  ¬ (P (q / 2) s ↔ P ((q + 1) / 2) s) ∨
  ¬ (P ((q + 1) / 2) s ↔ P ((q + 2) / 2) (s + 1)) ∨
  ¬ (P ((q + 1) / 2) (s + 1) ↔ P ((q + 2) / 2) (s + 1)) ∨
  ¬ (P (q / 2) s ↔ P ((q + 1) / 2) (s + 1))

/-- G10 (i) core, case I. -/
theorem kG10A_I {k j T J : ℕ} (hk : 2 ≤ k) (hjc : j ≤ k - 2)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T)
    (hcross : kCrossP (kAI k j) T J) (hne : ¬ (T = 2 * k - 1 ∧ J = j)) :
    j < J + (2 * k - 1) - T := by
  obtain ⟨u, hu⟩ : ∃ u, T = 2 * u ∨ T = 2 * u + 1 := ⟨T / 2, by omega⟩
  rcases hu with rfl | rfl
  · have e1 : 2 * u / 2 = u := by omega
    have e2 : (2 * u + 1) / 2 = u := by omega
    have e3 : (2 * u + 2) / 2 = u + 1 := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAI at hcross
    omega
  · have e1 : (2 * u + 1) / 2 = u := by omega
    have e2 : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    have e3 : (2 * u + 1 + 2) / 2 = u + 1 := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAI at hcross
    omega

/-- G10 (i) core, case II. -/
theorem kG10A_II {k j T J : ℕ} (hk : 2 ≤ k) (hjc : k - 1 ≤ j) (hj : j < 2 * k - 1)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T)
    (hcross : kCrossP (kAII k j) T J) (hne : ¬ (T = 2 * k - 1 ∧ J = j)) :
    j < J + (2 * k - 1) - T := by
  obtain ⟨u, hu⟩ : ∃ u, T = 2 * u ∨ T = 2 * u + 1 := ⟨T / 2, by omega⟩
  rcases hu with rfl | rfl
  · have e1 : 2 * u / 2 = u := by omega
    have e2 : (2 * u + 1) / 2 = u := by omega
    have e3 : (2 * u + 2) / 2 = u + 1 := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAII at hcross
    omega
  · have e1 : (2 * u + 1) / 2 = u := by omega
    have e2 : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    have e3 : (2 * u + 1 + 2) / 2 = u + 1 := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAII at hcross
    omega

/-- G10 (ii) core, case I: an opposite-side (`B`) crossing cell has `sigma > j`. -/
theorem kG10B_I {k j T J : ℕ} (hk : 2 ≤ k) (hjc : j ≤ k - 2)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T)
    (hcross : kCrossP (kAI k j) (4 * k - 1 - T) (2 * k - 2 - J)) :
    j < J + (2 * k - 1) - T := by
  obtain ⟨u, hu⟩ : ∃ u, T = 2 * u ∨ T = 2 * u + 1 := ⟨T / 2, by omega⟩
  rcases hu with rfl | rfl
  · have e1 : (4 * k - 1 - 2 * u) / 2 = 2 * k - u - 1 := by omega
    have e2 : (4 * k - 1 - 2 * u + 1) / 2 = 2 * k - u := by omega
    have e3 : (4 * k - 1 - 2 * u + 2) / 2 = 2 * k - u := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAI at hcross
    omega
  · have e1 : (4 * k - 1 - (2 * u + 1)) / 2 = 2 * k - 1 - u := by omega
    have e2 : (4 * k - 1 - (2 * u + 1) + 1) / 2 = 2 * k - 1 - u := by omega
    have e3 : (4 * k - 1 - (2 * u + 1) + 2) / 2 = 2 * k - u := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAI at hcross
    omega

-- omega case split on the odd-`T` branch needs more than the default budget.
set_option maxHeartbeats 1600000 in
/-- G10 (ii) core, case II: an opposite-side crossing cell with `sigma ≤ j` has a bottom index
`J'' ∈ [J', sigma]` with `j + J'' ∈ {2k-3, 2k-2}`. -/
theorem kG10B_II {k j T J : ℕ} (hk : 2 ≤ k) (hjc : k - 1 ≤ j) (hj : j < 2 * k - 1)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T)
    (hcross : kCrossP (kAII k j) (4 * k - 1 - T) (2 * k - 2 - J))
    (hsig : J + (2 * k - 1) - T ≤ j) :
    (J ≤ 2 * k - 3 - j ∧ 2 * k - 3 - j ≤ J + (2 * k - 1) - T) ∨
      (J ≤ 2 * k - 2 - j ∧ 2 * k - 2 - j ≤ J + (2 * k - 1) - T) := by
  obtain ⟨u, hu⟩ : ∃ u, T = 2 * u ∨ T = 2 * u + 1 := ⟨T / 2, by omega⟩
  rcases hu with rfl | rfl
  · have e1 : (4 * k - 1 - 2 * u) / 2 = 2 * k - u - 1 := by omega
    have e2 : (4 * k - 1 - 2 * u + 1) / 2 = 2 * k - u := by omega
    have e3 : (4 * k - 1 - 2 * u + 2) / 2 = 2 * k - u := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAII at hcross
    omega
  · have e1 : (4 * k - 1 - (2 * u + 1)) / 2 = 2 * k - 1 - u := by omega
    have e2 : (4 * k - 1 - (2 * u + 1) + 1) / 2 = 2 * k - 1 - u := by omega
    have e3 : (4 * k - 1 - (2 * u + 1) + 2) / 2 = 2 * k - u := by omega
    unfold kCrossP at hcross
    rw [e3, e1, e2] at hcross
    unfold kAII at hcross
    omega

/-! ## Vertex level -/

theorem kite_ne_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then (1 : ℕ) else 0) ≠ (if Q then 1 else 0)) : ¬ (P ↔ Q) := by
  intro hpq
  apply h
  by_cases hp : P
  · rw [if_pos hp, if_pos (hpq.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (hpq.mpr hq))]

/-- A block vertex `q a + (s d + c)` with `q ≤ 4k` lies below `n`. -/
theorem kvert_lt_n {k d r q X : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hq : q + 1 ≤ 4 * k + 1) (hX : X < (2 * k - 1) * d + r) :
    q * ((2 * k - 1) * d + r) + X < 4 * k * (2 * k * d + r) - d := by
  have hn := k_n_eq_4k1a (k := k) (d := d) (r := r) hk hr hmr
  have h1 : (q + 1) * ((2 * k - 1) * d + r) ≤ (4 * k + 1) * ((2 * k - 1) * d + r) :=
    Nat.mul_le_mul_right _ hq
  have h2 : (q + 1) * ((2 * k - 1) * d + r) = q * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The four vertices of the 4-cycle at `v = q a + (s d + c)`. -/
theorem kvert4 {k d r q s c : ℕ} (hk : 1 ≤ k) :
    q * ((2 * k - 1) * d + r) + (s * d + c) + ((2 * k - 1) * d + r) =
        (q + 1) * ((2 * k - 1) * d + r) + (s * d + c) ∧
      q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) =
        (q + 1) * ((2 * k - 1) * d + r) + ((s + 1) * d + c) ∧
      q * ((2 * k - 1) * d + r) + (s * d + c) + ((2 * k - 1) * d + r) + (2 * k * d + r) =
        (q + 2) * ((2 * k - 1) * d + r) + ((s + 1) * d + c) := by
  have hb := k_b_def k d r hk
  have h1 : (q + 1) * ((2 * k - 1) * d + r) = q * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : (q + 2) * ((2 * k - 1) * d + r) =
      q * ((2 * k - 1) * d + r) + 2 * ((2 * k - 1) * d + r) := by
    rw [Nat.add_mul]
  have h3 : (s + 1) * d = s * d + d := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨by omega, by omega, by omega⟩

/-- `kZA` at a block vertex `q a + (s d + c)` is the `kinZA` indicator at `(q/2, s, c)`. -/
theorem kZA_q {k d r j l q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hc : c < d)
    (hsd : s * d + c < (2 * k - 1) * d + r)
    (hv : q * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d) :
    kZA k d r j l (q * ((2 * k - 1) * d + r) + (s * d + c)) =
      if kinZA k d r j l (q / 2) s c then 1 else 0 := by
  have hq : q = 2 * (q / 2) + q % 2 := by omega
  have h := kZA_state (j := j) (l := l) (t := q / 2) (e := q % 2) (s := s) (c := c) hk hd
    (by omega) hc hsd (by rw [← hq]; exact hv)
  rw [← hq] at h
  exact h

/-- A crossing 4-cycle at a block vertex gives the `kinZA` crossing pattern. -/
theorem kcross_of_vert {k d r j l q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hc : c < d)
    (hsd1 : (s + 1) * d + c < (2 * k - 1) * d + r) (hq : q + 3 ≤ 4 * k + 1)
    (hcr : let v := q * ((2 * k - 1) * d + r) + (s * d + c)
      kZA k d r j l v ≠ kZA k d r j l (v + ((2 * k - 1) * d + r)) ∨
      kZA k d r j l (v + ((2 * k - 1) * d + r)) ≠
        kZA k d r j l (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
      kZA k d r j l (v + (2 * k * d + r)) ≠
        kZA k d r j l (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
      kZA k d r j l v ≠ kZA k d r j l (v + (2 * k * d + r))) :
    kCrossP (fun t s => kinZA k d r j l t s c) q s := by
  have h3 : (s + 1) * d = s * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have hsd : s * d + c < (2 * k - 1) * d + r := by omega
  obtain ⟨e1, e2, e3⟩ := kvert4 (q := q) (s := s) (c := c) (d := d) (r := r) hk
  simp only at hcr
  rw [e3, e1, e2] at hcr
  rw [kZA_q hk hd hc hsd (kvert_lt_n hk hr hmr (by omega) hsd),
    kZA_q hk hd hc hsd (kvert_lt_n hk hr hmr (by omega) hsd),
    kZA_q hk hd hc hsd1 (kvert_lt_n hk hr hmr (by omega) hsd1),
    kZA_q hk hd hc hsd1 (kvert_lt_n hk hr hmr (by omega) hsd1)] at hcr
  have e4 : (q + 2) / 2 = (q + 2) / 2 := rfl
  unfold kCrossP
  rcases hcr with h | h | h | h
  · exact Or.inl (kite_ne_iff h)
  · exact Or.inr (Or.inl (kite_ne_iff h))
  · exact Or.inr (Or.inr (Or.inl (kite_ne_iff h)))
  · exact Or.inr (Or.inr (Or.inr (kite_ne_iff h)))

/-- For `c < m`, `kinZA` reduces to the `c = l` arm. -/
theorem kinZA_cl_I {k d r j l t s c : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : j ≤ k - 2) (hc : c < d - r) :
    kinZA k d r j l t s c ↔ c = l ∧ kAI k j t s := by
  rw [kinZA_iff_arms hk hr hmr hl]
  unfold kArms kAI
  rw [if_pos hjc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact ⟨h1, h2⟩
    · omega
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩

theorem kinZA_cl_II {k d r j l t s c : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : ¬ j ≤ k - 2) (hc : c < d - r) :
    kinZA k d r j l t s c ↔ c = l ∧ kAII k j t s := by
  rw [kinZA_iff_arms hk hr hmr hl]
  unfold kArms kAII
  rw [if_neg hjc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact ⟨h1, h2⟩
    · omega
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩

theorem kCrossP_cl {P : ℕ → ℕ → Prop} {Q : Prop} {q s : ℕ}
    (h : kCrossP (fun t s => Q ∧ P t s) q s) : Q ∧ kCrossP P q s := by
  by_cases hQ : Q
  · refine ⟨hQ, ?_⟩
    unfold kCrossP at h ⊢
    simpa [hQ] using h
  · exfalso
    unfold kCrossP at h
    simp [hQ] at h

end Leaper
