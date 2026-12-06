import Proofs.MBonacciClosedC_Closed

/-!
# Problem 52 (TCS 918 (2022)): closed c-factorization of m-bonacci words

This module states the four target results from section 5 of
`proof-main.md`: existence of a closed c-factorization, the length formula
`|c_i| = |h_{i-m+1}|` for every closed c-factorization from index
`2m-1` on, agreement of closed and ordinary c-factorizations, and sharpness
at index `2m-2`.  The required definitions live in
`Proofs.MBonacciClosedC_Basic`; the proofs use modules B-E and the
explicit factorization `Pexp` below.
-/

namespace MBonacciCC

/-! ## Factor-level lemmas -/

theorem fac_length (m j L : ℕ) : (fac m j L).length = L := by simp [fac]

theorem fac_take {m j L L' : ℕ} (h : L ≤ L') : (fac m j L').take L = fac m j L := by
  apply List.ext_getElem
  · simp [fac]; omega
  · intro t h1 h2
    simp [fac]

theorem Earlier_mono {m p L L' : ℕ} (h : L ≤ L') (hE : Earlier m p L') : Earlier m p L := by
  obtain ⟨j, hj, he⟩ := hE
  exact ⟨j, hj, by rw [← fac_take h, he, fac_take h]⟩

theorem CStep_unique {m p L L' : ℕ} (h1 : CStep m p L) (h2 : CStep m p L') : L = L' := by
  obtain ⟨hL, hA, hB⟩ := h1
  obtain ⟨hL', hA', hB'⟩ := h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hE : Earlier m p L' := by
      rcases hA' with h | ⟨h, _⟩
      · exact h
      · omega
    exact hB (Earlier_mono (by omega) hE)
  · have hE : Earlier m p L := by
      rcases hA with h | ⟨h, _⟩
      · exact h
      · omega
    exact hB' (Earlier_mono (by omega) hE)

theorem ClosedCStep_unique {m p L L' : ℕ} (h1 : ClosedCStep m p L) (h2 : ClosedCStep m p L') :
    L = L' := by
  obtain ⟨hL, hA, hB⟩ := h1
  obtain ⟨hL', hA', hB'⟩ := h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases hA' with h | ⟨h, _⟩
    · exact hB L' hlt h
    · omega
  · rcases hA with h | ⟨h, _⟩
    · exact hB' L hlt h
    · omega

theorem closed_of_CStep {m p L : ℕ} (h : CStep m p L) (hc : IsClosed (fac m p L)) :
    ClosedCStep m p L := by
  obtain ⟨hL, hA, hB⟩ := h
  refine ⟨hL, ?_, ?_⟩
  · rcases hA with hE | ⟨h1, hn⟩
    · exact Or.inl ⟨hE, hc⟩
    · exact Or.inr ⟨h1, fun L' hL' hE => hn (Earlier_mono (by omega) hE.1)⟩
  · intro L' hL' hE
    exact hB (Earlier_mono (by omega) hE.1)

theorem fac_mid {w a b c : List ℕ} (hw : Pre m w) (he : w = a ++ b ++ c) :
    fac m a.length b.length = b := by
  rw [fac_of_Pre hw (by rw [he]; simp only [List.length_append]; omega), he]
  simp

theorem mem_fac {m q L x : ℕ} (h : x ∈ fac m q L) : ∃ t < L, hw m (q + t) = x := by
  simp [fac] at h
  exact h

theorem hw_mem {w : List ℕ} (hw' : Pre m w) {t : ℕ} (ht : t < w.length) : hw m t ∈ w := by
  rw [hw' t ht]
  exact List.getElem_mem ht

/-! ## The three kinds of steps (paper Theorem 5) -/

/-- New-letter step at `|U m j|`. -/
theorem step_new (hm : 3 ≤ m) {j : ℕ} (hj : j ≤ m - 1) :
    CStep m (U m j).length 1 ∧ IsClosed (fac m (U m j).length 1) := by
  have hjm : j % m = j := Nat.mod_eq_of_lt (by omega)
  have hp : fac m (U m j).length 1 = [j] := by
    have := fac_mid (Pre_U_next (m := m) (by omega) j) (a := U m j) (b := [j]) (c := [])
      (by simp [hjm])
    simpa using this
  have hne : ¬ Earlier m (U m j).length 1 := by
    rintro ⟨q, hq, he⟩
    rw [hp] at he
    have hmem : j ∈ fac m q 1 := by rw [he]; simp
    obtain ⟨t, ht, hx⟩ := mem_fac hmem
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.add_zero] at hx
    have := hw_mem (Pre_U (m := m) (by omega) j) hq
    rw [hx] at this
    have := U_le_small (m := m) (n := j) hj j this
    omega
  refine ⟨⟨by omega, Or.inr ⟨rfl, hne⟩, fun hE => hne (Earlier_mono (by omega) hE)⟩, ?_⟩
  left
  exact fac_length _ _ _

/-- Palindromic-prefix step at `|U m j| + 1`. -/
theorem step_pal (hm : 3 ≤ m) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ m - 1) :
    CStep m ((U m j).length + 1) (U m j).length ∧
    IsClosed (fac m ((U m j).length + 1) (U m j).length) := by
  have hmid := U_mid (m := m) (by omega) hj
  have hW := Pre_U_next (m := m) (by omega) (j + 1)
  set b := (j + 1) % m with hb
  set S := (U m j).length with hS
  have hp : fac m (S + 1) S = U m j := by
    have := fac_mid hW (a := U m j ++ [j]) (b := U m j) (c := [b]) (by rw [hmid])
    simpa [hS] using this
  have hp1 : fac m (S + 1) (S + 1) = U m j ++ [b] := by
    have := fac_mid hW (a := U m j ++ [j]) (b := U m j ++ [b]) (c := []) (by rw [hmid]; simp)
    simpa [hS] using this
  have hwS : hw m S = j := by
    have := fac_mid hW (a := U m j) (b := [j]) (c := U m j ++ [b]) (by rw [hmid]; simp)
    simp [fac] at this
    exact this
  have hS1 : 1 ≤ S := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := h_length_ge (m := m) (by omega) k
    rw [hS, show U m (k + 1) = h m k ++ U m k from rfl, List.length_append]
    omega
  have hE : Earlier m (S + 1) S := by
    refine ⟨0, by omega, ?_⟩
    rw [hp]
    have := fac_mid (Pre_U (m := m) (by omega) j) (a := []) (b := U m j) (c := []) (by simp)
    simpa [hS] using this
  have hnE : ¬ Earlier m (S + 1) (S + 1) := by
    rintro ⟨q, hq, he⟩
    rw [hp1] at he
    have hmem : j ∈ fac m q (S + 1) := by
      simp only [fac, List.mem_map, List.mem_range]
      exact ⟨S - q, by omega, by rw [show q + (S - q) = S by omega]; exact hwS⟩
    rw [he] at hmem
    rcases List.mem_append.1 hmem with h1 | h1
    · have := U_le_small (m := m) (n := j) hj j h1
      omega
    · simp at h1
      rcases mod_succ_cases (m := m) (by omega) j with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [hb, h2, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rw [hb, h2] at h1
        omega
  refine ⟨⟨by omega, Or.inl hE, hnE⟩, ?_⟩
  rw [hp]
  exact closed_U hm hj1 hj

/-- General step at `|U m K|` for `K ≥ m`. -/
theorem step_gen (hm : 3 ≤ m) {K : ℕ} (hK : m ≤ K) :
    CStep m (U m K).length (h m K).length ∧ IsClosed (fac m (U m K).length (h m K).length) := by
  have hsucc := U_succ_rev (m := m) (by omega) K
  have hW := Pre_U_next (m := m) (by omega) (K + 1)
  have hW' := Pre_U (m := m) (by omega) (K + 1)
  have hp : fac m (U m K).length (h m K).length = (h m K).reverse := by
    have := fac_mid hW' (a := U m K) (b := (h m K).reverse) (c := []) (by rw [hsucc]; simp)
    simpa using this
  have hp1 : fac m (U m K).length ((h m K).length + 1) = (h m K).reverse ++ [(K + 1) % m] := by
    have := fac_mid hW (a := U m K) (b := (h m K).reverse ++ [(K + 1) % m]) (c := [])
      (by rw [hsucc]; simp)
    simpa using this
  have hhpos : 1 ≤ (h m K).length := by have := h_length_ge (m := m) (by omega) K; omega
  obtain ⟨Z, hZ⟩ : ∃ Z, U m K = Z ++ (h m K).reverse := by
    have e := h_U (m := m) (by omega) (K - m)
    rw [show m + (K - m) = K by omega] at e
    refine ⟨(U m (K - m)).reverse, ?_⟩
    rw [← U_pal (m := m) (by omega) K, ← e, List.reverse_append]
  have hE : Earlier m (U m K).length (h m K).length := by
    refine ⟨Z.length, by rw [hZ]; simp; omega, ?_⟩
    rw [hp]
    have := fac_mid (Pre_U (m := m) (by omega) K) (a := Z) (b := (h m K).reverse) (c := [])
      (by rw [hZ]; simp)
    simpa using this
  have hnE : ¬ Earlier m (U m K).length ((h m K).length + 1) := by
    rintro ⟨q, hq, he⟩
    rw [hp1] at he
    have hq' := fac_of_Pre hW' (j := q) (L := (h m K).length + 1)
      (by rw [hsucc]; simp; omega)
    rw [he] at hq'
    have hinf : (h m K).reverse ++ [(K + 1) % m] <:+: U m (K + 1) := by
      rw [hq']
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have := Lstar_rev hm (k := K + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    exact this hinf
  refine ⟨⟨hhpos, Or.inl hE, hnE⟩, ?_⟩
  rw [hp]
  exact closed_h_rev hm hK

/-! ## The explicit factorization and uniqueness -/

/-- Boundaries of the explicit factorization (paper Theorem 5). -/
def Pexp (m i : ℕ) : ℕ :=
  if 2 * m - 1 ≤ i then (U m (i - m + 1)).length
  else if i % 2 = 1 then (U m (i / 2 + 1)).length
  else if i = 0 then 0 else (U m (i / 2)).length + 1

theorem Pexp_big {m i : ℕ} (h : 2 * m - 1 ≤ i) : Pexp m i = (U m (i - m + 1)).length := by
  unfold Pexp; rw [if_pos h]

theorem Pexp_odd {m j : ℕ} (h : 2 * j + 1 < 2 * m - 1) : Pexp m (2 * j + 1) = (U m (j + 1)).length := by
  unfold Pexp
  rw [if_neg (by omega), if_pos (by omega), show (2 * j + 1) / 2 + 1 = j + 1 by omega]

theorem Pexp_zero (hm : 1 ≤ m) : Pexp m 0 = 0 := by
  unfold Pexp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem Pexp_even {m j : ℕ} (hj : 1 ≤ j) (h : 2 * j < 2 * m - 1) :
    Pexp m (2 * j) = (U m j).length + 1 := by
  unfold Pexp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 2 * j / 2 = j by omega]

theorem Pexp_step (hm : 3 ≤ m) (i : ℕ) :
    Pexp m i < Pexp m (i + 1) ∧ CStep m (Pexp m i) (Pexp m (i + 1) - Pexp m i) ∧
    IsClosed (fac m (Pexp m i) (Pexp m (i + 1) - Pexp m i)) := by
  by_cases hbig : 2 * m - 1 ≤ i
  · obtain ⟨hs, hc⟩ := step_gen hm (K := i - m + 1) (by omega)
    have h1 : Pexp m i = (U m (i - m + 1)).length := Pexp_big hbig
    have h2 : Pexp m (i + 1) = (U m (i - m + 1)).length + (h m (i - m + 1)).length := by
      rw [Pexp_big (by omega), show i + 1 - m + 1 = (i - m + 1) + 1 by omega,
        U_succ_rev (m := m) (by omega), List.length_append, List.length_reverse]
    rw [h1, h2, Nat.add_sub_cancel_left]
    exact ⟨by have := hs.1; omega, hs, hc⟩
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · obtain ⟨hs, hc⟩ := step_new hm (j := 0) (by omega)
        have h1 : Pexp m 1 = 1 := by
          rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, Pexp_odd (by omega)]
          simp [U, h]
        simp only [Nat.mul_zero, Nat.zero_add]
        rw [Pexp_zero (by omega), h1]
        simp only [show U m 0 = [] from rfl, List.length_nil] at hs hc
        exact ⟨by omega, hs, hc⟩
      · obtain ⟨hs, hc⟩ := step_pal hm (j := j) hj (by omega)
        have h1 : Pexp m (2 * j) = (U m j).length + 1 := Pexp_even hj (by omega)
        have h2 : Pexp m (2 * j + 1) = (U m j).length + 1 + (U m j).length := by
          have e : (U m (j + 1)).length = (U m j).length + 1 + (U m j).length := by
            rw [U_mid (m := m) (by omega) (show j ≤ m - 1 by omega)]
            simp only [List.length_append, List.length_singleton]
          by_cases hj' : 2 * j + 1 < 2 * m - 1
          · rw [Pexp_odd hj', e]
          · rw [Pexp_big (by omega), show 2 * j + 1 - m + 1 = j + 1 by omega, e]
        rw [h1, h2, Nat.add_sub_cancel_left]
        exact ⟨by have := hs.1; omega, hs, hc⟩
    · obtain ⟨hs, hc⟩ := step_new hm (j := j + 1) (by omega)
      have h1 : Pexp m (2 * j + 1) = (U m (j + 1)).length := Pexp_odd (by omega)
      have h2 : Pexp m (2 * j + 1 + 1) = (U m (j + 1)).length + 1 := by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Pexp_even (by omega) (by omega)]
      rw [h1, h2, Nat.add_sub_cancel_left]
      exact ⟨by omega, hs, hc⟩

theorem Pexp_CFact (hm : 3 ≤ m) : IsCFact m (Pexp m) :=
  ⟨Pexp_zero (by omega), fun i => ⟨(Pexp_step hm i).1, (Pexp_step hm i).2.1⟩⟩

theorem Pexp_ClosedCFact (hm : 3 ≤ m) : IsClosedCFact m (Pexp m) :=
  ⟨Pexp_zero (by omega), fun i =>
    ⟨(Pexp_step hm i).1, closed_of_CStep (Pexp_step hm i).2.1 (Pexp_step hm i).2.2⟩⟩

theorem eq_Pexp_of_CFact (hm : 3 ≤ m) {P : ℕ → ℕ} (hP : IsCFact m P) : ∀ i, P i = Pexp m i
  | 0 => by rw [hP.1, Pexp_zero (by omega)]
  | i + 1 => by
      have ih := eq_Pexp_of_CFact hm hP i
      have h1 := (hP.2 i).2
      have hlt := (hP.2 i).1
      rw [ih] at h1 hlt
      have := CStep_unique h1 (Pexp_step hm i).2.1
      have := (Pexp_step hm i).1
      omega

theorem eq_Pexp_of_ClosedCFact (hm : 3 ≤ m) {P : ℕ → ℕ} (hP : IsClosedCFact m P) :
    ∀ i, P i = Pexp m i
  | 0 => by rw [hP.1, Pexp_zero (by omega)]
  | i + 1 => by
      have ih := eq_Pexp_of_ClosedCFact hm hP i
      have h1 := (hP.2 i).2
      have hlt := (hP.2 i).1
      rw [ih] at h1 hlt
      have := ClosedCStep_unique h1
        (closed_of_CStep (Pexp_step hm i).2.1 (Pexp_step hm i).2.2)
      have := (Pexp_step hm i).1
      omega

/-- Problem 52 (main theorem): existence, and the length formula for every closed c-factorization. -/
theorem problem52_exists (m : ℕ) (hm : 3 ≤ m) : ∃ P, IsClosedCFact m P :=
  ⟨Pexp m, Pexp_ClosedCFact hm⟩

theorem problem52 (m : ℕ) (hm : 3 ≤ m) (P : ℕ → ℕ) (hP : IsClosedCFact m P) (i : ℕ) (hi : 2 * m - 1 ≤ i) :
    P (i + 1) - P i = (h m (i - m + 1)).length := by
  rw [eq_Pexp_of_ClosedCFact hm hP, eq_Pexp_of_ClosedCFact hm hP, Pexp_big (by omega),
    Pexp_big hi, show i + 1 - m + 1 = (i - m + 1) + 1 by omega,
    U_succ_rev (m := m) (by omega), List.length_append, List.length_reverse]
  omega

/-- The closed and the ordinary c-factorizations coincide. -/
theorem closed_eq_ordinary (m : ℕ) (hm : 3 ≤ m) (P : ℕ → ℕ) : IsClosedCFact m P ↔ IsCFact m P := by
  constructor
  · intro hP
    rw [show P = Pexp m from funext (eq_Pexp_of_ClosedCFact hm hP)]
    exact Pexp_CFact hm
  · intro hP
    rw [show P = Pexp m from funext (eq_Pexp_of_CFact hm hP)]
    exact Pexp_ClosedCFact hm

/-- Sharpness: the formula fails at i = 2m-2. -/
theorem problem52_sharp (m : ℕ) (hm : 3 ≤ m) (P : ℕ → ℕ) (hP : IsClosedCFact m P) :
    P (2 * m - 1) - P (2 * m - 2) + 1 = (h m (m - 1)).length := by
  rw [eq_Pexp_of_ClosedCFact hm hP, eq_Pexp_of_ClosedCFact hm hP, Pexp_big le_rfl,
    show 2 * m - 2 = 2 * (m - 1) by omega, Pexp_even (by omega) (by omega),
    show 2 * m - 1 - m + 1 = (m - 1) + 1 by omega,
    U_mid (m := m) (by omega) le_rfl, h_eq_U_singleton (m := m) (by omega) le_rfl]
  simp only [List.length_append, List.length_singleton]
  omega

end MBonacciCC
