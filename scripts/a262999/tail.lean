/-! ## Reading the tables -/

theorem vA_length : vA.length = @K@ + 1 := by decide +kernel

theorem vB_length : vB.length = @M@ + 1 := by decide +kernel

/-- The list of pairs `(i, v[i])`. -/
def idx (v : List ℕ) : List (ℕ × ℕ) := List.zipWith Prod.mk (List.range v.length) v

theorem mem_idx (v : List ℕ) {i : ℕ} (hi : i < v.length) : (i, v.getD i 0) ∈ idx v := by
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [idx, hi], ?_⟩
  simp [idx, List.getElem_zipWith, List.getElem?_eq_getElem hi]

/-- `π(k(k+1)/2) = vA[k]` for `k ≤ @K@`. -/
theorem piA (k : ℕ) (hk : k ≤ @K@) : Nat.primeCounting (k * (k + 1) / 2) = vA.getD k 0 :=
  goodA _ (mem_ptsOf fA vA (by rw [vA_length]; omega))

/-- `π(m^2) = vB[m]` for `m ≤ @M@`. -/
theorem piB (m : ℕ) (hm : m ≤ @M@) : Nat.primeCounting (m ^ 2) = vB.getD m 0 :=
  goodB _ (mem_ptsOf fB vB (by rw [vB_length]; omega))

/-! ## The pair check: a sorted two-pointer merge -/

/-- Merge the sorted list `as` of `(value, k)` against `bs` of `(m, b)` whose targets `n - b`
are nondecreasing. A hit `value = n - b` is allowed only for `(k, m) = (k0, m0)`.
Recursion is on an explicit fuel argument so both lists stay in constructor form. -/
def walk (n k0 m0 : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | _ + 1, [], _ :: _ => true
  | fuel + 1, (a, k) :: as, (m, b) :: bs =>
    if a < n - b then walk n k0 m0 fuel as ((m, b) :: bs)
    else if a = n - b then (k == k0 && m == m0) && walk n k0 m0 fuel ((a, k) :: as) bs
    else walk n k0 m0 fuel ((a, k) :: as) bs

theorem walk_sound (n k0 m0 : ℕ) (fuel : ℕ) :
    ∀ as bs : List (ℕ × ℕ), as.Pairwise (fun p q => p.1 < q.1) →
      bs.Pairwise (fun p q => n - p.2 ≤ n - q.2) → walk n k0 m0 fuel as bs = true →
      ∀ mb ∈ bs, ∀ ak ∈ as, ak.1 = n - mb.2 → ak.2 = k0 ∧ mb.1 = m0 := by
  induction fuel with
  | zero =>
    intro as bs _ _ hw mb hmb
    cases bs with
    | nil => simp at hmb
    | cons _ _ => simp [walk] at hw
  | succ fuel ih =>
    intro as bs hsa hsb hw mb hmb ak hak heq
    cases bs with
    | nil => simp at hmb
    | cons x bs =>
      obtain ⟨m, b⟩ := x
      cases as with
      | nil => simp at hak
      | cons y as =>
        obtain ⟨a, k⟩ := y
        rw [List.pairwise_cons] at hsa hsb
        simp only [walk] at hw
        -- targets of `bs` are at least `n - b`; values of `as` exceed `a`
        have hmb' : mb = (m, b) ∨ (mb ∈ bs ∧ n - b ≤ n - mb.2) := by
          rcases List.mem_cons.1 hmb with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hsb.1 _ h⟩
        have hak' : ak = (a, k) ∨ (ak ∈ as ∧ a < ak.1) := by
          rcases List.mem_cons.1 hak with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hsa.1 _ h⟩
        split_ifs at hw with h1 h2
        · -- `a < n - b`: drop `(a, k)`
          rcases hak' with rfl | ⟨hak2, -⟩
          · rcases hmb' with rfl | ⟨-, hle⟩
            · simp only at heq
              omega
            · simp only at heq hle
              omega
          · exact ih as ((m, b) :: bs) hsa.2 (List.pairwise_cons.2 hsb) hw mb hmb ak hak2 heq
        · -- `a = n - b`: the hit must be the allowed one
          rw [Bool.and_eq_true] at hw
          obtain ⟨hok, hw⟩ := hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rcases hmb' with rfl | ⟨hmb2, -⟩
          · rcases hak' with rfl | ⟨-, hlt⟩
            · exact hok
            · simp only at heq
              omega
          · exact ih ((a, k) :: as) bs (List.pairwise_cons.2 hsa) hsb.2 hw mb hmb2 ak hak heq
        · -- `a > n - b`: drop `(m, b)`
          rcases hmb' with rfl | ⟨hmb2, -⟩
          · rcases hak' with rfl | ⟨-, hlt⟩
            · simp only at heq
              omega
            · simp only at heq
              omega
          · exact ih ((a, k) :: as) bs (List.pairwise_cons.2 hsa) hsb.2 hw mb hmb2 ak hak heq

/-- Sorted `(π(T_k), k)` for `1 ≤ k < @K@`. -/
def asL : List (ℕ × ℕ) := ((idx vA).filter fun p => p.1 != 0 && p.1 < @K@).map fun p => (p.2, p.1)

/-- `(m, π(m^2))` for `1 ≤ m < @M@`, largest `m` first, so targets `@N@ - π(m^2)` increase. -/
def bsL : List (ℕ × ℕ) := ((idx vB).filter fun p => p.1 != 0 && p.1 < @M@).reverse

set_option maxRecDepth 200000 in
theorem asL_chain : asL.IsChain (fun p q => p.1 < q.1) := by decide +kernel

set_option maxRecDepth 200000 in
theorem bsL_chain : bsL.IsChain (fun p q => @N@ - p.2 ≤ @N@ - q.2) := by decide +kernel

theorem asL_pairwise : asL.Pairwise (fun p q => p.1 < q.1) := by
  have : Trans (fun p q : ℕ × ℕ => p.1 < q.1) (fun p q : ℕ × ℕ => p.1 < q.1)
      (fun p q : ℕ × ℕ => p.1 < q.1) := ⟨fun h1 h2 => Nat.lt_trans h1 h2⟩
  exact List.isChain_iff_pairwise.1 asL_chain

theorem bsL_pairwise : bsL.Pairwise (fun p q => @N@ - p.2 ≤ @N@ - q.2) := by
  have : Trans (fun p q : ℕ × ℕ => @N@ - p.2 ≤ @N@ - q.2)
      (fun p q : ℕ × ℕ => @N@ - p.2 ≤ @N@ - q.2)
      (fun p q : ℕ × ℕ => @N@ - p.2 ≤ @N@ - q.2) := ⟨fun h1 h2 => Nat.le_trans h1 h2⟩
  exact List.isChain_iff_pairwise.1 bsL_chain

theorem walk_eq : walk @N@ @K0@ @M0@ 40000 asL bsL = true := by decide +kernel

theorem tri_mono {k k' : ℕ} (h : k ≤ k') : k * (k + 1) / 2 ≤ k' * (k' + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- The only pair for `n = @N@` is `(@K0@, @M0@)`. -/
theorem pairSet_eq : pairSet @N@ = {(@K0@, @M0@)} := by
  ext ⟨k, m⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, hm, heq⟩
    simp only at hk hm heq
    have hAK : vA.getD @K@ 0 = @VAK@ := by decide +kernel
    have hBM : vB.getD @M@ 0 = @VBM@ := by decide +kernel
    have hk' : k < @K@ := by
      by_contra hbig
      have hmono := Nat.monotone_primeCounting (tri_mono (show @K@ ≤ k by omega))
      rw [piA @K@ le_rfl, hAK] at hmono
      omega
    have hm' : m < @M@ := by
      by_contra hbig
      have hmono := Nat.monotone_primeCounting (Nat.pow_le_pow_left (show @M@ ≤ m by omega) 2)
      rw [piB @M@ le_rfl, hBM] at hmono
      omega
    rw [piA k hk'.le, piB m hm'.le] at heq
    have hA : (vA.getD k 0, k) ∈ asL :=
      List.mem_map.2 ⟨(k, vA.getD k 0), List.mem_filter.2
        ⟨mem_idx vA (by rw [vA_length]; omega), by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega⟩, rfl⟩
    have hB : (m, vB.getD m 0) ∈ bsL :=
      List.mem_reverse.2 (List.mem_filter.2
        ⟨mem_idx vB (by rw [vB_length]; omega), by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega⟩)
    have h := walk_sound @N@ @K0@ @M0@ 40000 asL bsL asL_pairwise bsL_pairwise walk_eq
      _ hB _ hA (by simp only; omega)
    exact h
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [piA _ (by norm_num), piB _ (by norm_num)]
    decide +kernel

/-! ## Main results -/

/-- `a(@N@) = 1`, witnessed only by `@N@ = π(@K0@·(@K0@+1)/2) + π(@M0@^2)`. -/
theorem a_eq_one : a @N@ = 1 := by
  rw [a, pairSet_eq, Set.ncard_singleton]

/-- The conjecture as printed on OEIS A262999 is false. -/
theorem not_conjecture : ¬ Conjecture := fun h => absurd (h.2 _ a_eq_one) (by decide)

/-- The conjecture stays false after adding the omitted `590` to the list. -/
theorem not_conjectureWith590 : ¬ ConjectureWith590 := fun h => absurd (h.2 _ a_eq_one) (by decide)
