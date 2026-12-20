import Proofs.KrullPudwell_UnivSwap

/-!
# Universal disproof of the Krull-Pudwell 1423 layered-optimality conjecture

Proves that for every `n >= 10`, no layered permutation `q` of `[1, ..., n]`
maximizes `occ1423 (rdl q)` among all permutations of `[1, ..., n]`.
-/

namespace KrullPudwell

private theorem exists_better_of_comp_lt {c c' : List ℕ}
    (hsum : c'.sum = c.sum) (hlt : halfScore c < halfScore c') :
    ∃ p : List ℕ, p.Perm (List.range' 1 c.sum) ∧
      occ1423 (rdl (compPerm 1 c)) < occ1423 (rdl p) := by
  refine ⟨compPerm 1 c', hsum ▸ compPerm_perm 1 c', ?_⟩
  rw [occ1423_rdl_compPerm, occ1423_rdl_compPerm]
  omega

private theorem exists_better_of_reverse {c : List ℕ}
    (h : ∃ p : List ℕ, p.Perm (List.range' 1 c.reverse.sum) ∧
      occ1423 (rdl (compPerm 1 c.reverse)) < occ1423 (rdl p)) :
    ∃ p : List ℕ, p.Perm (List.range' 1 c.sum) ∧
      occ1423 (rdl (compPerm 1 c)) < occ1423 (rdl p) := by
  obtain ⟨p, hp, hlt⟩ := h
  rw [List.sum_reverse] at hp
  rw [occ1423_rdl_compPerm, halfScore_reverse, ← occ1423_rdl_compPerm] at hlt
  exact ⟨p, hp, hlt⟩

/-- Splitting a trailing block `b >= 4` into `[b - 1, 1]` strictly increases `halfScore`. -/
private theorem split_last_better (pre : List ℕ) (b : ℕ) (hb : 4 ≤ b) :
    ∃ p : List ℕ, p.Perm (List.range' 1 (pre ++ [b]).sum) ∧
      occ1423 (rdl (compPerm 1 (pre ++ [b]))) < occ1423 (rdl p) := by
  apply exists_better_of_comp_lt (c' := pre ++ [b - 1, 1])
  · simp; omega
  · unfold halfScore
    have hsum : (pre ++ [b - 1, 1]).sum = pre.sum + b := by simp; omega
    have hsum0 : (pre ++ [b]).sum = pre.sum + b := by simp
    rw [hsum, hsum0, halfScoreAux_append, halfScoreAux_append]
    simp only [halfScoreAux, Nat.add_zero, Nat.zero_add]
    have h1 : halfVal (pre.sum + b) (pre.sum + (b - 1)) 1 = 0 := by simp [halfVal]
    rw [h1, Nat.add_zero]
    suffices hlt : 6 * halfVal (pre.sum + b) pre.sum b <
        6 * halfVal (pre.sum + b) pre.sum (b - 1) by omega
    rw [six_mul_halfVal, six_mul_halfVal]
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
    set l := pre.sum
    have hsub1 : l + (k + 4) - l - (k + 4) = 0 := by omega
    have hsub2 : l + (k + 4) - (k + 4) = l := by omega
    have hsub3 : k + 4 - 1 = k + 3 := by omega
    have hsub4 : k + 4 - 2 = k + 2 := by omega
    have hsub5 : l + (k + 4) - l - (k + 3) = 1 := by omega
    have hsub6 : l + (k + 4) - (k + 3) = l + 1 := by omega
    have hsub7 : k + 3 - 1 = k + 2 := by omega
    have hsub8 : k + 3 - 2 = k + 1 := by omega
    rw [hsub1, hsub2, hsub3, hsub4, hsub5, hsub6, hsub7, hsub8]
    have hdiff : 3 * l * 0 * ((k + 4) * (k + 3)) + l * ((k + 4) * (k + 3) * (k + 2)) +
        (k + 3) * (k + 2) * (k + 1) =
        3 * l * 1 * ((k + 3) * (k + 2)) + (l + 1) * ((k + 3) * (k + 2) * (k + 1)) := by ring
    have hpos : 0 < (k + 3) * (k + 2) * (k + 1) := by positivity
    omega

/-- Case 5: `[1, m, 1]` with `m >= 8` is strictly beaten by `[1, m - 1, 2]`. -/
private theorem case_three_ones (m : ℕ) (hm : 8 ≤ m) :
    ∃ p : List ℕ, p.Perm (List.range' 1 [1, m, 1].sum) ∧
      occ1423 (rdl (compPerm 1 [1, m, 1])) < occ1423 (rdl p) := by
  apply exists_better_of_comp_lt (c' := [1, m - 1, 2])
  · simp; omega
  · suffices hlt : 6 * halfScore [1, m, 1] < 6 * halfScore [1, m - 1, 2] by omega
    unfold halfScore
    have hs1 : ([1, m, 1] : List ℕ).sum = m + 2 := by simp; omega
    have hs2 : ([1, m - 1, 2] : List ℕ).sum = m + 2 := by simp; omega
    rw [hs1, hs2]
    simp only [halfScoreAux, Nat.add_zero, Nat.zero_add]
    have hv1 : halfVal (m + 2) 0 1 = 0 := by simp [halfVal]
    have hv2 : halfVal (m + 2) (1 + m) 1 = 0 := by simp [halfVal]
    have hv3 : halfVal (m + 2) (1 + (m - 1)) 2 = 0 := by
      unfold halfVal
      rw [show m + 2 - (1 + (m - 1)) - 2 = 0 by omega]
      simp
    simp only [hv1, hv2, hv3, Nat.zero_add, Nat.add_zero]
    rw [six_mul_halfVal, six_mul_halfVal]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
    rw [show k + 8 + 2 - 1 - (k + 8) = 1 by omega,
      show k + 8 + 2 - (k + 8) = 2 by omega,
      show k + 8 - 1 = k + 7 by omega,
      show k + 8 - 2 = k + 6 by omega,
      show k + 8 + 2 - 1 - (k + 7) = 2 by omega,
      show k + 8 + 2 - (k + 7) = 3 by omega,
      show k + 7 - 1 = k + 6 by omega,
      show k + 7 - 2 = k + 5 by omega]
    have hdiff : 3 * 1 * 1 * ((k + 8) * (k + 7)) + 2 * ((k + 8) * (k + 7) * (k + 6)) +
        (k + 7) * (k * k + 8 * k + 6) =
        3 * 1 * 2 * ((k + 7) * (k + 6)) + 3 * ((k + 7) * (k + 6) * (k + 5)) := by ring
    have hpos : 0 < (k + 7) * (k * k + 8 * k + 6) := by positivity
    omega

/-- Case 6b: `[1, a, b, 1]` with `a >= 14` and `b <= a` is strictly beaten by `[2, a - 1, b, 1]`. -/
private theorem case_four_large (a b : ℕ) (ha : 14 ≤ a) (hba : b ≤ a) :
    ∃ p : List ℕ, p.Perm (List.range' 1 [1, a, b, 1].sum) ∧
      occ1423 (rdl (compPerm 1 [1, a, b, 1])) < occ1423 (rdl p) := by
  apply exists_better_of_comp_lt (c' := [2, a - 1, b, 1])
  · simp; omega
  · unfold halfScore
    have hs1 : ([1, a, b, 1] : List ℕ).sum = a + b + 2 := by simp; omega
    have hs2 : ([2, a - 1, b, 1] : List ℕ).sum = a + b + 2 := by simp; omega
    rw [hs1, hs2]
    simp only [halfScoreAux, Nat.add_zero, Nat.zero_add]
    have hv0a : halfVal (a + b + 2) 0 1 = 0 := by simp [halfVal]
    have hv0b : halfVal (a + b + 2) 0 2 = 0 := by simp [halfVal]
    rw [hv0a, hv0b, Nat.zero_add, Nat.zero_add,
      show 2 + (a - 1) = 1 + a by omega]
    suffices hlt : 6 * halfVal (a + b + 2) 1 a < 6 * halfVal (a + b + 2) 2 (a - 1) by omega
    rw [six_mul_halfVal, six_mul_halfVal]
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 14 := ⟨a - 14, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, k + 14 = b + d := ⟨k + 14 - b, by omega⟩
    rw [show k + 14 + b + 2 - 1 - (k + 14) = b + 1 by omega,
      show k + 14 + b + 2 - (k + 14) = b + 2 by omega,
      show k + 14 - 1 = k + 13 by omega,
      show k + 14 - 2 = k + 12 by omega,
      show k + 14 + b + 2 - 2 - (k + 13) = b + 1 by omega,
      show k + 14 + b + 2 - (k + 13) = b + 3 by omega,
      show k + 13 - 1 = k + 12 by omega,
      show k + 13 - 2 = k + 11 by omega]
    have hrel : 6 * (k + 13) * (k + 14) = 6 * (k + 13) * b + 6 * (k + 13) * d := by
      rw [hd]; ring
    have hring : 3 * 1 * (b + 1) * ((k + 14) * (k + 13)) +
          (b + 2) * ((k + 14) * (k + 13) * (k + 12)) +
          (k + 13) * (k * k + 14 * k + 6) + 6 * (k + 13) * (k + 14) =
        3 * 2 * (b + 1) * ((k + 13) * (k + 12)) +
          (b + 3) * ((k + 13) * (k + 12) * (k + 11)) + 6 * (k + 13) * b := by ring
    have hpos : 0 < (k + 13) * (k * k + 14 * k + 6) := by positivity
    omega

/-- Case 6c: `[1, a, b, 1]` with `5 <= b <= a <= 13` is beaten by `[1, 2, a + b - 4, 2, 1]`. -/
private theorem case_four_small (a b : ℕ) (hb : 5 ≤ b) (hba : b ≤ a) (ha : a ≤ 13) :
    ∃ p : List ℕ, p.Perm (List.range' 1 [1, a, b, 1].sum) ∧
      occ1423 (rdl (compPerm 1 [1, a, b, 1])) < occ1423 (rdl p) := by
  apply exists_better_of_comp_lt (c' := [1, 2, a + b - 4, 2, 1])
  · simp; omega
  · interval_cases a <;> interval_cases b <;> decide

/-- Helper for Case 3: any composition of length >= 3 with last block `b >= 2` is strictly beaten. -/
private theorem case_end_ge_two {c : List ℕ} (hc : ∀ x ∈ c, 1 ≤ x) (hlen : 3 ≤ c.length)
    (hlast : 2 ≤ c.getLast (by intro h; simp [h] at hlen)) :
    ∃ p : List ℕ, p.Perm (List.range' 1 c.sum) ∧
      occ1423 (rdl (compPerm 1 c)) < occ1423 (rdl p) := by
  obtain ⟨c₁, a, b, hc_eq, hc₁_ne⟩ : ∃ c₁ a b, c = c₁ ++ [a, b] ∧ c₁ ≠ [] := by
    have hrev_len : 3 ≤ c.reverse.length := by simpa using hlen
    match hr : c.reverse with
    | b :: a :: rest =>
      have hrest : rest ≠ [] := by intro h; simp [hr, h] at hrev_len
      refine ⟨rest.reverse, a, b, ?_, by simpa using hrest⟩
      have := congrArg List.reverse hr
      simpa [List.append_assoc] using this
    | [] => simp [hr] at hrev_len
    | [_] => simp [hr] at hrev_len
  subst hc_eq
  have hb : 2 ≤ b := by simpa using hlast
  have ha : 1 ≤ a := hc a (by simp)
  have hl : 1 ≤ c₁.sum := by
    cases c₁ with
    | nil => contradiction
    | cons x xs =>
      have hx : 1 ≤ x := hc x (by simp)
      simp; omega
  by_cases hle : b ≤ 2 * c₁.sum + 1
  · have hgain : (b - 1) * (b - 2) < 2 * c₁.sum * (b - 1 + ([] : List ℕ).sum) := by
      simp only [List.sum_nil, Nat.add_zero]
      have h1 : b - 2 < 2 * c₁.sum := by omega
      have h2 : 0 < b - 1 := by omega
      calc (b - 1) * (b - 2) < (b - 1) * (2 * c₁.sum) := Nat.mul_lt_mul_of_pos_left h1 h2
        _ = 2 * c₁.sum * (b - 1) := Nat.mul_comm _ _
    simpa [List.append_assoc] using swap_exists_better c₁ [] a b ha (by omega) hgain
  · have hb4 : 4 ≤ b := by omega
    simpa [List.append_assoc] using split_last_better (c₁ ++ [a]) b hb4

/-- Helper for Case 4: any composition `1 :: m ++ [1]` with `m.length >= 3` and
`m.head >= m.getLast` is strictly beaten by swapping the boundary before `m.getLast`. -/
private theorem case_ge_five_ones {m : List ℕ} (hm : ∀ x ∈ m, 1 ≤ x) (hlen : 3 ≤ m.length)
    (hord : m.getLast (by intro h; simp [h] at hlen) ≤ m.head (by intro h; simp [h] at hlen)) :
    ∃ p : List ℕ, p.Perm (List.range' 1 (1 :: m ++ [1]).sum) ∧
      occ1423 (rdl (compPerm 1 (1 :: m ++ [1]))) < occ1423 (rdl p) := by
  obtain ⟨m₁, a, b, hm_eq, hm₁_ne⟩ : ∃ m₁ a b, m = m₁ ++ [a, b] ∧ m₁ ≠ [] := by
    have hrev_len : 3 ≤ m.reverse.length := by simpa using hlen
    match hr : m.reverse with
    | b :: a :: rest =>
      have hrest : rest ≠ [] := by intro h; simp [hr, h] at hrev_len
      refine ⟨rest.reverse, a, b, ?_, by simpa using hrest⟩
      have := congrArg List.reverse hr
      simpa [List.append_assoc] using this
    | [] => simp [hr] at hrev_len
    | [_] => simp [hr] at hrev_len
  subst hm_eq
  have ha : 1 ≤ a := hm a (by simp)
  have hb : 1 ≤ b := hm b (by simp)
  have hbl : b ≤ m₁.sum := by
    cases m₁ with
    | nil => contradiction
    | cons x xs =>
      have hxb : b ≤ x := by simpa using hord
      simp; omega
  have hgain : (b - 1) * (b - 2) < 2 * (1 :: m₁).sum * (b - 1 + ([1] : List ℕ).sum) := by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show b - 1 + 1 = b by omega]
    have h1 : b - 1 ≤ b := by omega
    have h2 : b - 2 < 2 * (1 + m₁.sum) := by omega
    calc (b - 1) * (b - 2) ≤ b * (b - 2) := Nat.mul_le_mul_right _ h1
      _ < b * (2 * (1 + m₁.sum)) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = 2 * (1 + m₁.sum) * b := Nat.mul_comm _ _
  simpa [List.cons_append, List.append_assoc] using
    swap_exists_better (1 :: m₁) [1] a b ha hb hgain

/-- Every valid composition of `n >= 10` is strictly beaten in `occ1423 (rdl ·)` by some permutation. -/
theorem exists_better_of_comp (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hn : 10 ≤ c.sum) :
    ∃ p : List ℕ, p.Perm (List.range' 1 c.sum) ∧
      occ1423 (rdl (compPerm 1 c)) < occ1423 (rdl p) := by
  match c with
  | [] => simp at hn
  | [b] =>
    simp only [List.sum_singleton] at hn
    simpa using split_last_better [] b (by omega)
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hn
    by_cases hba : a ≤ b
    · simpa using split_last_better [a] b (by omega)
    · apply exists_better_of_reverse
      simpa using split_last_better [b] a (by omega)
  | f :: x :: y :: rest =>
    have hlen : 3 ≤ (f :: x :: y :: rest).length := by simp
    set c := f :: x :: y :: rest
    have hne : c ≠ [] := by simp [c]
    by_cases he : 2 ≤ c.getLast hne
    · exact case_end_ge_two hc hlen he
    · by_cases hf : 2 ≤ f
      · apply exists_better_of_reverse
        have hlen' : 3 ≤ c.reverse.length := by simpa using hlen
        have hc' : ∀ z ∈ c.reverse, 1 ≤ z := fun z hz => hc z (List.mem_reverse.mp hz)
        have hlast' : 2 ≤ c.reverse.getLast (by intro h; simp [h] at hlen') := by
          simpa [c] using hf
        exact case_end_ge_two hc' hlen' hlast'
      · have hf1 : f = 1 := by have := hc f (by simp [c]); omega
        have he1 : c.getLast hne = 1 := by
          have := hc (c.getLast hne) (List.getLast_mem hne); omega
        obtain ⟨m, hm_eq⟩ : ∃ m : List ℕ, c = 1 :: m ++ [1] := by
          have hne2 : (x :: y :: rest) ≠ [] := by simp
          refine ⟨(x :: y :: rest).dropLast, ?_⟩
          have hdrop := List.dropLast_append_getLast hne2
          have hgl : (x :: y :: rest).getLast hne2 = 1 := by simpa [c] using he1
          rw [hgl] at hdrop
          change f :: (x :: y :: rest) = 1 :: (x :: y :: rest).dropLast ++ [1]
          rw [hf1]
          exact congrArg (1 :: ·) hdrop.symm
        rw [hm_eq] at hc hn ⊢
        have hm_pos : ∀ z ∈ m, 1 ≤ z := fun z hz => hc z (by simp [hz])
        match m with
        | [] => simp at hn
        | [u] =>
          simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
            Nat.add_zero] at hn
          exact case_three_ones u (by omega)
        | [a, b] =>
          simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
            Nat.add_zero] at hn
          have ha1 : 1 ≤ a := hm_pos a (by simp)
          have hb1 : 1 ≤ b := hm_pos b (by simp)
          have hfour : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → v ≤ u → 8 ≤ u + v →
              ∃ p : List ℕ, p.Perm (List.range' 1 [1, u, v, 1].sum) ∧
                occ1423 (rdl (compPerm 1 [1, u, v, 1])) < occ1423 (rdl p) := by
            intro u v hu hv hvu huv
            by_cases hv4 : v ≤ 4
            · have hgain : (v - 1) * (v - 2) <
                  2 * ([1] : List ℕ).sum * (v - 1 + ([1] : List ℕ).sum) := by
                simp only [List.sum_singleton]
                interval_cases v <;> omega
              simpa using swap_exists_better [1] [1] u v hu hv hgain
            · by_cases hu14 : 14 ≤ u
              · exact case_four_large u v hu14 hvu
              · exact case_four_small u v (by omega) hvu (by omega)
          by_cases hba : b ≤ a
          · exact hfour a b ha1 hb1 hba (by omega)
          · apply exists_better_of_reverse
            simpa using hfour b a hb1 ha1 (by omega) (by omega)
        | u :: v :: w :: rs =>
          set m' := u :: v :: w :: rs
          have hmlen : 3 ≤ m'.length := by simp [m']
          have hmne : m' ≠ [] := by simp [m']
          by_cases hord : m'.getLast hmne ≤ m'.head hmne
          · exact case_ge_five_ones hm_pos hmlen hord
          · apply exists_better_of_reverse
            have hrev : (1 :: m' ++ [1]).reverse = 1 :: m'.reverse ++ [1] := by
              simp [List.reverse_append]
            rw [hrev]
            have hm_pos' : ∀ z ∈ m'.reverse, 1 ≤ z := fun z hz =>
              hm_pos z (List.mem_reverse.mp hz)
            have hmlen' : 3 ≤ m'.reverse.length := by simpa using hmlen
            have hord' : m'.reverse.getLast (by intro h; simp [h] at hmlen') ≤
                m'.reverse.head (by intro h; simp [h] at hmlen') := by
              rw [List.getLast_reverse, List.head_reverse]
              omega
            exact case_ge_five_ones hm_pos' hmlen' hord'

/-- For every n >= 10, there exists a permutation p of [1, ..., n] whose reverse
double list packs strictly more occurrences of 1423 than every layered permutation
of [1, ..., n]. -/
theorem not_layered_optimal_all (n : ℕ) (hn : 10 ≤ n) :
    ∃ p : List ℕ, p.Perm (List.range' 1 n) ∧
      ∀ q : List ℕ, q.Perm (List.range' 1 n) → Layered q →
        occ1423 (rdl q) < occ1423 (rdl p) := by
  obtain ⟨c, hc, hsum, hmax⟩ := bestComposition n
  obtain ⟨p, hp, hlt⟩ := exists_better_of_comp c hc (by omega)
  rw [hsum] at hp
  exact ⟨p, hp, fun q hq hl => lt_of_le_of_lt (hmax q hq hl) hlt⟩

/-- Equivalent universal form: for every n >= 10 and every layered permutation q
of [1, ..., n], some permutation p of [1, ..., n] strictly beats q. -/
theorem exists_better_of_layered (n : ℕ) (hn : 10 ≤ n) (q : List ℕ)
    (hp : q.Perm (List.range' 1 n)) (hl : Layered q) :
    ∃ p : List ℕ, p.Perm (List.range' 1 n) ∧ occ1423 (rdl q) < occ1423 (rdl p) := by
  obtain ⟨p, hpp, hlt⟩ := not_layered_optimal_all n hn
  exact ⟨p, hpp, hlt q hp hl⟩

end KrullPudwell
