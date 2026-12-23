import Proofs.LehmerChar_RootEq
import Proofs.LehmerChar_LowK

/-!
Length `k = 18`: a single vincular pattern whose mask is not `1…101` is never homomesic.

This adds one parity input to the length test of `LehmerChar_LowK`. For a used-tail set
`S` of size two, the integer `coeffInt pat S` is the sum of `(k + 1) * (k + 2)` values `±1`
(times the factor `1`), hence even. In the quadratic shape the integer
`Q = coeffInt pat {2, 3} + y * coeffInt pat {1, 2}` is therefore even, so the congruence
coming from the root equation holds modulo `2 * (m - 1)` rather than only modulo `m - 1`.
For `k = 18` this kills the single surviving triple `(b, y, m) = (15, 0, 3325)`, whose
only solutions have the odd value `Q = ±1`.

The finite test below is `lengthOK` with `noT` replaced by the parity strengthening
`parT` inside the quadratic component only; the other three components are unchanged.
Only the `|S| = 2` parity is needed for `k = 18` (the `|S| = 3` parity
`t ≡ k + 1 [mod 2]` is not used), so no further pattern information enters. The statement
is the same shape as `vincular_single_not_homomesic_of_twenty_le`, with `k = 18`.
-/

namespace LehmerHomomesy

/-! ### Parity of the size-two coefficients -/

/-- The sum of `N` integers each congruent to `1` modulo `2` is congruent to `N`.
Here the summand is `±1`, and `-1 ≡ 1 [ZMOD 2]`. -/
lemma sum_modEq_card {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≡ 1 [ZMOD 2]) :
    (∑ i ∈ s, f i) ≡ (s.card : ℤ) [ZMOD 2] := by
  classical
  have key : ∀ s : Finset ι, (∀ i ∈ s, f i ≡ 1 [ZMOD 2]) →
      (∑ i ∈ s, f i) ≡ (s.card : ℤ) [ZMOD 2] := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hf
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      rw [add_comm ((s.card : ℤ)) (1 : ℤ)]
      exact Int.ModEq.add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  exact key s hf

open Classical in
/-- A `matchSum` is congruent modulo `2` to the cardinality of its filtered set:
every summand is `±1`. -/
lemma matchSum_modEq_card {k r : ℕ} (pat : Equiv.Perm (Fin k)) (g : Fin k → Fin r)
    (p0 p1 p2 p3 : Fin r) :
    matchSum pat g p0 p1 p2 p3 ≡
      ((Finset.univ.filter (fun ρ => MatchesR pat ρ g)).card : ℤ) [ZMOD 2] := by
  classical
  unfold matchSum
  apply sum_modEq_card
  intro ρ _
  rcases chiR_eq_one_or_neg_one p0 p1 p2 p3 ρ with h | h
  · rw [if_pos h]
  · have hne : chiR p0 p1 p2 p3 ρ ≠ 1 := by
      rw [h]; norm_num
    rw [if_neg hne]
    show (-1 : ℤ) ≡ 1 [ZMOD 2]
    decide

/-- For `|S| = 2`, `coeffInt pat S` is even. At the reference size `r = k + 4 - |S| = k + 2`
the factor is `c = k! * D / r! = 1`, so `coeffInt` equals the `matchSum`, which is a sum
of `(k + 1) * (k + 2)` terms `±1`; that count is even. -/
lemma coeffInt_two_even {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) (hS2 : S.card = 2) :
    Even (coeffInt pat S) := by
  classical
  have hSle : S.card ≤ k := by omega
  obtain ⟨idx0, hmono0, hpat0⟩ :=
    exists_idx_pattern_ref (k := k) S hS4 hSle (by omega)
  have htail : tailCoeff (show 4 ≤ k + 4 by omega) pat idx0 = patCoeff pat S :=
    tailCoeff_eq_patCoeff (show 4 ≤ k + 4 by omega) pat S hS4 (by omega) (by omega)
      idx0 hmono0 hpat0
  have hrform : tailCard (show 4 ≤ k + 4 by omega) idx0 = k + 2 := by
    have hused : (usedTail idx0).card = S.card := by
      apply Finset.card_bij (fun t _ => t)
      · intro t ht
        have ht4 : t < 4 := lt_four_of_mem_usedTail idx0 t ht
        exact (hpat0 t ht4).mp ((mem_usedTail idx0 t ht4).mp ht)
      · intro t₁ _ t₂ _ h
        exact h
      · intro t ht
        have ht4 : t < 4 := hS4 t ht
        exact ⟨t, (mem_usedTail idx0 t ht4).mpr ((hpat0 t ht4).mpr ht), rfl⟩
    rw [tailCard_eq_add _ _ hmono0, hused, hS2]
    omega
  -- The cofactor: `(k+2)! ∣ k! * D` with quotient `c = 1`.
  obtain ⟨c, hc⟩ := factorial_dvd_mul_scaleD (k := k) (r := k + 2) (by omega)
  have hfac : (k + 2).factorial = k.factorial * scaleD k := by
    unfold scaleD
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hcs : c = 1 := by
    have hpos : (k + 2).factorial ≠ 0 := (Nat.factorial_pos _).ne'
    have hcc : (k + 2).factorial * c = (k + 2).factorial * 1 := by
      have e1 : (k + 2).factorial * c = k.factorial * scaleD k := hc.symm
      rw [e1, ← hfac]; ring
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hpos) hcc
  -- `coeffInt` equals the matchSum.
  have hsum : (∑ ρ : Equiv.Perm (Fin (tailCard (show 4 ≤ k + 4 by omega) idx0)),
        summandR (show 4 ≤ k + 4 by omega) pat idx0 ρ) =
      (matchSum pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
        (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) : ℚ) := by
    rw [matchSum_cast]
    apply Finset.sum_congr rfl
    intro ρ _
    unfold summandR
    split_ifs <;> simp_all
  have hval := tailCoeff_eq_div_sum (show 4 ≤ k + 4 by omega) pat idx0
  rw [htail, hsum] at hval
  have hscaled := scaled_coeffInt hk pat S hS4 (by omega)
  have hr0 : ((tailCard (show 4 ≤ k + 4 by omega) idx0).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  set M : ℤ := matchSum pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
        (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
        (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega)) with hMdef
  rw [hrform] at hval
  -- from `hscaled` and `hval`: `(coeffInt : ℚ) = (c : ℚ) * M` with `c = 1`
  have hfacq : ((k + 2).factorial : ℚ) = (k.factorial : ℚ) * (scaleD k : ℚ) := by
    exact_mod_cast hfac
  have hfac0 : ((k + 2).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hD0 : ((scaleD k : ℚ)) ≠ 0 := by
    have hpos : 0 < scaleD k := by unfold scaleD; positivity
    exact_mod_cast hpos.ne'
  have heq : (coeffInt pat S : ℚ) = (M : ℚ) := by
    rw [← hscaled, hval, hfacq]
    field_simp
  have heqz : coeffInt pat S = M := by exact_mod_cast heq
  rw [heqz]
  -- The matchSum cardinality is `(k+2)! / k! = (k+1)(k+2)`, even.
  have hginj := posOfIdx_injective (show 4 ≤ k + 4 by omega) idx0 hmono0
  have hcardq := card_matchesR_rat pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0) hginj
  simp only [hrform] at hcardq
  have hfac : ((k + 2).factorial : ℚ) / (k.factorial : ℚ) =
      (((k + 1) * (k + 2) : ℕ) : ℚ) := by
    have h1 : (k + 2).factorial = (k + 1) * (k + 2) * k.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hpos : (k.factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos k).ne'
    rw [h1]
    push_cast
    field_simp
  rw [hfac] at hcardq
  have hcardn : (Finset.univ.filter
      (fun ρ => MatchesR pat ρ (posOfIdx (show 4 ≤ k + 4 by omega) idx0))).card =
      (k + 1) * (k + 2) := by exact_mod_cast hcardq
  have hmod := matchSum_modEq_card pat (posOfIdx (show 4 ≤ k + 4 by omega) idx0)
    (posTail (show 4 ≤ k + 4 by omega) idx0 0 (by omega))
    (posTail (show 4 ≤ k + 4 by omega) idx0 1 (by omega))
    (posTail (show 4 ≤ k + 4 by omega) idx0 2 (by omega))
    (posTail (show 4 ≤ k + 4 by omega) idx0 3 (by omega))
  rw [hcardn] at hmod
  rw [← hMdef] at hmod
  have hodd : Even ((k + 1) * (k + 2)) := by
    rcases Nat.even_or_odd (k + 1) with h | h
    · exact Even.mul_right h _
    · obtain ⟨w, hw⟩ := h
      exact Even.mul_left ⟨w + 1, by omega⟩ _
  obtain ⟨u, hu⟩ := hodd
  have hu2 : (((k + 1) * (k + 2) : ℕ) : ℤ) = 2 * (u : ℤ) := by
    have hui : ((k + 1) * (k + 2) : ℤ) = (u : ℤ) + (u : ℤ) := by exact_mod_cast hu
    push_cast
    linarith [hui]
  have hdvd : (2 : ℤ) ∣ (M - (((k + 1) * (k + 2) : ℕ) : ℤ)) := by
    rw [← Int.modEq_iff_dvd]
    exact hmod.symm
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨(u : ℤ) + w, ?_⟩
  push_cast at hw hu2
  linarith [hw, hu2]

/-! ### The parity-strengthened test for `k = 18` -/

/-- No admissible `t` solves the congruence when `Q` is even: the two conditions
are tested modulo `2 * (m - 1)`. -/
def parT (k b y m d : ℕ) : Bool :=
  allLt ((2 + y) * (k + 1) + 1) fun t =>
    !( ((d + b * (k + 2) * t) % (m - 1) == 0) &&
        ((d + b * (k + 2) * t) % (2 * (m - 1)) == 0) ) &&
    !( (d % (m - 1) == b * (k + 2) * t % (m - 1)) &&
        (d % (2 * (m - 1)) == b * (k + 2) * t % (2 * (m - 1))) )

/-- The test of one divisor `m`, with `parT` in place of `noT`. -/
def divOK2 (k b m d : ℕ) : Bool :=
  (killed k m (b + 2) || parT k b 0 m d) && (killed k m (b + 1) || parT k b 1 m d)

/-- All divisors `m` of `b(b-1)(k+1)(k+2)`, with the parity test. -/
def quadOK2 (k b : ℕ) : Bool :=
  allLt 1001 fun d =>
    if d * (b * (b - 1) * ((k + 1) * (k + 2)) / d) == b * (b - 1) * ((k + 1) * (k + 2)) then
      divOK2 k b d (b * (b - 1) * ((k + 1) * (k + 2)) / d) &&
        divOK2 k b (b * (b - 1) * ((k + 1) * (k + 2)) / d) d
    else true

/-- The complete parity test for one length: `lengthOK` with `quadOK2` in place
of `quadOK`; the other three components are unchanged. -/
def lengthOK2 (k : ℕ) : Bool :=
  allLt k (fun B => killed k 0 (B + 1)) &&
  allLt (k - 1) (fun b => Nat.blt b 2 || quadOK2 k b) &&
  allLt (k - 2) (fun b => b == 0 || linOK k b) &&
  allLt (2 * ((k + 1) * (k + 2)) + 2) (fun m => m == 0 || killed k m 3)

/-- If `parT` holds and `Q` is even, no `t` solves the reduced equation. -/
lemma parT_false {k b y m d : ℕ} (hm : 1 ≤ m) {s t q : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1)) (hq : Even q)
    (h : s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1) = 0) :
    parT k b y m d = false := by
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have htn : t.natAbs < (2 + y) * (k + 1) + 1 := by
    rw [Int.abs_eq_natAbs] at ht
    have h1 : t.natAbs ≤ (2 + y) * (k + 1) := by exact_mod_cast ht
    omega
  have h1 := allLt_apply hne t.natAbs htn
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  obtain ⟨hA, hB⟩ := h1
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [Nat.cast_sub hm]; ring
  have hm2 : ((2 * (m - 1) : ℕ) : ℤ) = 2 * ((m : ℤ) - 1) := by
    push_cast [Nat.cast_sub hm]; ring
  obtain ⟨v, hv⟩ := hq
  -- the sum and the difference of `d` and `b(k+2)|t|`, now divisible by `2(m-1)`
  have hcases : (∃ r : ℤ, (d : ℤ) + b * ((k : ℤ) + 2) * t.natAbs = r * (2 * ((m : ℤ) - 1))) ∨
      (∃ r : ℤ, (d : ℤ) - b * ((k : ℤ) + 2) * t.natAbs = r * (2 * ((m : ℤ) - 1))) := by
    have hq' : q * ((m : ℤ) - 1) = v * (2 * ((m : ℤ) - 1)) := by
      rw [hv]; ring
    rcases Int.natAbs_eq t with e | e <;> rw [e] at h <;> rcases hs with rfl | rfl
    · exact Or.inl ⟨-v, by linarith [h, hq']⟩
    · exact Or.inr ⟨v, by linarith [h, hq']⟩
    · exact Or.inr ⟨-v, by linarith [h, hq']⟩
    · exact Or.inl ⟨v, by linarith [h, hq']⟩
  rw [← Int.abs_eq_natAbs t] at hcases
  rcases hcases with ⟨r, hr⟩ | ⟨r, hr⟩
  · have e1 : (d + b * (k + 2) * t.natAbs) % (m - 1) == 0 := by
      rw [beq_iff_eq]
      apply Nat.mod_eq_zero_of_dvd
      have hdvd : ((m - 1 : ℕ) : ℤ) ∣ ((d + b * (k + 2) * t.natAbs : ℕ) : ℤ) := by
        rw [hm1]
        refine ⟨2 * r, ?_⟩
        push_cast
        linear_combination hr
      exact_mod_cast hdvd
    have e2 : (d + b * (k + 2) * t.natAbs) % (2 * (m - 1)) == 0 := by
      rw [beq_iff_eq]
      apply Nat.mod_eq_zero_of_dvd
      have hdvd : ((2 * (m - 1) : ℕ) : ℤ) ∣ ((d + b * (k + 2) * t.natAbs : ℕ) : ℤ) := by
        rw [hm2]
        refine ⟨r, ?_⟩
        push_cast
        linear_combination hr
      exact_mod_cast hdvd
    rw [e1, e2] at hA
    exact absurd hA (by decide)
  · have e1 : d % (m - 1) == b * (k + 2) * t.natAbs % (m - 1) := by
      rw [beq_iff_eq]
      have hmodeq : (b * (k + 2) * t.natAbs) ≡ d [MOD (m - 1)] := by
        rw [Nat.modEq_iff_dvd, hm1]
        refine ⟨2 * r, ?_⟩
        push_cast
        linear_combination hr
      exact hmodeq.symm
    have e2 : d % (2 * (m - 1)) == b * (k + 2) * t.natAbs % (2 * (m - 1)) := by
      rw [beq_iff_eq]
      have hmodeq2 : (b * (k + 2) * t.natAbs) ≡ d [MOD 2 * (m - 1)] := by
        rw [Nat.modEq_iff_dvd, hm2]
        refine ⟨r, ?_⟩
        push_cast
        linear_combination hr
      exact hmodeq2.symm
    rw [e1, e2] at hB
    exact absurd hB (by decide)

/-! ### The parity version of `quad_false` -/

/-- The quadratic case with the parity test: additionally `Q` is even. -/
lemma quad_false2 {k b y B m : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) (hy : y ≤ 1) (hB : B + y = b + 2)
    (hkill : killed k m B = false) (hOK : quadOK2 k b = true)
    (hX : b * (b - 1) * ((k + 1) * (k + 2)) < 1001 * 1001) {s t q : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1)) (hq : Even q)
    (h : (b : ℤ) * ((b : ℤ) - 1) * (s * (((k : ℤ) + 1) * ((k : ℤ) + 2))) +
      (b : ℤ) * (((k : ℤ) + 2) * t) * (m : ℤ) + q * ((m : ℤ) * ((m : ℤ) - 1)) = 0) : False := by
  have hXz : ((b * (b - 1) * ((k + 1) * (k + 2)) : ℕ) : ℤ) =
      (b : ℤ) * ((b : ℤ) - 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
    ring
  have hdvd : m ∣ b * (b - 1) * ((k + 1) * (k + 2)) := by
    have hdz : (m : ℤ) ∣ ((b * (b - 1) * ((k + 1) * (k + 2)) : ℕ) : ℤ) := by
      rw [hXz]
      rcases hs with rfl | rfl
      · exact ⟨-((b : ℤ) * (((k : ℤ) + 2) * t) + q * ((m : ℤ) - 1)), by linear_combination h⟩
      · exact ⟨(b : ℤ) * (((k : ℤ) + 2) * t) + q * ((m : ℤ) - 1), by linear_combination -h⟩
    exact_mod_cast hdz
  obtain ⟨d, hd⟩ := hdvd
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hred : s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1) = 0 := by
    have hdz : (b : ℤ) * ((b : ℤ) - 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) = (m : ℤ) * d := by
      rw [← hXz, hd]
      push_cast
      ring
    have h2 : (m : ℤ) * (s * (d : ℤ) + (b : ℤ) * ((k : ℤ) + 2) * t + q * ((m : ℤ) - 1)) = 0 := by
      linear_combination h - s * hdz
    exact (mul_eq_zero.mp h2).resolve_left hm0
  have hpar := parT_false hm hs ht hq hred
  have hdiv : divOK2 k b m d = false := by
    unfold divOK2
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
    · rw [show b + 2 = B by omega, hkill, hpar]
      rfl
    · rw [show b + 1 = B by omega, hkill, hpar, Bool.or_false, Bool.and_false]
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [mul_zero] at hd
      have hpos : 0 < b * (b - 1) * ((k + 1) * (k + 2)) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
      omega
    · exact hd0
  unfold quadOK2 at hOK
  rcases Nat.lt_or_ge m 1001 with hlt | hge
  · have h1 := allLt_apply hOK m hlt
    rw [hd, Nat.mul_div_cancel_left d (by omega)] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
    rw [hdiv] at h1
    exact absurd h1.1 (by decide)
  · have hdlt : d < 1001 := by
      by_contra hcon
      have hle := Nat.mul_le_mul hge (not_lt.mp hcon)
      omega
    have h1 := allLt_apply hOK d hdlt
    rw [hd, Nat.mul_div_cancel _ hd0, mul_comm d m] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
    rw [hdiv] at h1
    exact absurd h1.2 (by decide)

/-! ### Root equation with the even `Q` -/

/-- The quadratic shape with the extra datum that its last coefficient is even.
This is `QuadShape` plus `Even Q`, recorded directly. -/
def QuadShapeEven {k : ℕ} (pat : Equiv.Perm (Fin k)) (m B : ℕ) : Prop :=
  ∃ b y : ℕ, ∃ s t : ℤ, 2 ≤ b ∧ b + 2 ≤ k ∧ y ≤ 1 ∧ B + y = b + 2 ∧ (s = 1 ∨ s = -1) ∧
    |t| ≤ (2 + (y : ℤ)) * ((k : ℤ) + 1) ∧
    Even (coeffInt pat {2, 3} + y * coeffInt pat {1, 2}) ∧
    (b : ℤ) * ((b : ℤ) - 1) * (s * (((k : ℤ) + 1) * ((k : ℤ) + 2))) +
      (b : ℤ) * (((k : ℤ) + 2) * t) * (m : ℤ) +
      (coeffInt pat {2, 3} + y * coeffInt pat {1, 2}) * ((m : ℤ) * ((m : ℤ) - 1)) = 0

/-- The quadratic branch of `root_equation`, with evenness of `Q` appended.
The proof is `root_equation` verbatim for the first two disjuncts, keeping the
four-way case split on the last two mask bits, and appending `coeffInt_two_even`
at each `QuadShape` construction. -/
theorem root_equation_even {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true))
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    QuadShapeEven pat (n - k) (blocksBefore (maskOf adj) k) ∨
    LinShape k (n - k) (blocksBefore (maskOf adj) k) ∨
    (blocksBefore (maskOf adj) k = 3 ∧ n - k ≤ 2 * ((k + 1) * (k + 2)) + 1) := by
  have hkn : k ≤ n := by omega
  have hm : 1 ≤ n - k := by omega
  have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
  obtain ⟨s, hs, c0⟩ := coeffInt_full_eq hk pat
  obtain ⟨t2, e2, l2⟩ := coeffInt_eq_mul hk pat {0, 2, 3} (by decide) (by decide)
  obtain ⟨t3, e3, l3⟩ := coeffInt_eq_mul hk pat {1, 2, 3} (by decide) (by decide)
  obtain ⟨t4, e4, l4⟩ := coeffInt_eq_mul hk pat {0, 1, 2} (by decide) (by decide)
  have f1 := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have f2 := scaled_coeffInt hk pat {0, 2, 3} (by decide) (by decide)
  have f3 := scaled_coeffInt hk pat {1, 2, 3} (by decide) (by decide)
  have f4 := scaled_coeffInt hk pat {0, 1, 2} (by decide) (by decide)
  have f5 := scaled_coeffInt hk pat {2, 3} (by decide) (by decide)
  have f6 := scaled_coeffInt hk pat {1, 2} (by decide) (by decide)
  have ev23 : Even (coeffInt pat {2, 3}) :=
    coeffInt_two_even hk pat {2, 3} (by decide) (by decide)
  have ev12 : Even (coeffInt pat {1, 2}) :=
    coeffInt_two_even hk pat {1, 2} (by decide) (by decide)
  have hbs1 : blocksBefore (maskOf adj) (k - 2) = blocksBefore (maskOf adj) (k - 3) +
      (if adj ⟨k - 4, by omega⟩ = false then 1 else 0) := by
    have h := blocksBefore_succ (maskOf adj) (j := k - 3) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 - 1 = k - 4 by omega,
      maskOf_apply adj (by omega)] at h
    exact h
  have hbs2 : blocksBefore (maskOf adj) k = blocksBefore (maskOf adj) (k - 2) +
      (if adj ⟨k - 3, by omega⟩ = false then 1 else 0) +
      (if adj ⟨k - 2, by omega⟩ = false then 1 else 0) := by
    have h := blocksBefore_add_step (maskOf adj) (j := k - 2) (by omega)
    rw [show k - 2 + 2 = k by omega, show k - 2 - 1 = k - 3 by omega,
      maskOf_apply adj (by omega), maskOf_apply adj (by omega)] at h
    exact h
  have hbk := blocksBefore_le (m := maskOf adj) (j := k - 2) (by omega)
  have hbk' := blocksBefore_le (m := maskOf adj) (j := k - 3) (by omega)
  have hbp : 1 ≤ blocksBefore (maskOf adj) (k - 2) := blocksBefore_pos (by omega)
  have hbp' : 1 ≤ blocksBefore (maskOf adj) (k - 3) := blocksBefore_pos (by omega)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> rfl
  have hst : |s * ((k : ℤ) + 1)| ≤ (k : ℤ) + 1 := by
    rw [abs_mul, hs1, one_mul, abs_of_nonneg (by omega)]
  obtain ⟨a1, a1'⟩ := abs_le.mp hst
  obtain ⟨a2, a2'⟩ := abs_le.mp l2
  obtain ⟨a3, a3'⟩ := abs_le.mp l3
  obtain ⟨a4, a4'⟩ := abs_le.mp l4
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by omega
  cases hx : adj ⟨k - 3, by omega⟩ with
  | true =>
    cases hw : adj ⟨k - 4, by omega⟩ with
    | true =>
      exfalso
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · refine endBlock4_single_not_homomesic hk hkn pat adj ?_ hhom
        intro i hi
        have hi1 : i.1 = k - 4 ∨ i.1 = k - 3 ∨ i.1 = k - 2 := by omega
        rcases hi1 with h | h | h
        · rw [show i = ⟨k - 4, by omega⟩ from Fin.ext h]; exact hw
        · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext h]; exact hx
        · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext h]; exact hy
      · rw [sum_eq_xw_true (by omega) hk hkn pat adj hx hw, if_neg hy, add_zero] at hz
        refine mul_ne_zero ?_ (patCoeff_full_ne_zero hk pat) hz
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
    | false =>
      right; left
      rw [sum_eq_x_true_w_false (by omega) hk hkn pat adj hx hw] at hz
      rw [hw] at hbs1
      rw [hx] at hbs2
      simp only [if_true, reduceCtorEq, if_false, add_zero] at hbs1 hbs2
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · rw [hy] at hbs2
        simp only [reduceCtorEq, if_false, add_zero] at hbs2
        rw [if_pos hy, mul_one] at hz
        have h := eq_lin (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 1, 2})
          (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 1, 2}) hbp' f1
          (by rw [mul_add, f3, f4]; push_cast; ring) (by linear_combination hz)
        rw [c0, e3, e4] at h
        refine ⟨blocksBefore (maskOf adj) (k - 3), 1, s, t3 + t4, hbp', by omega, le_rfl,
          by omega, hs, ?_⟩
        have h2 : ((k : ℤ) + 2) * ((blocksBefore (maskOf adj) (k - 3) : ℤ) * (s * ((k : ℤ) + 1)) +
            (t3 + t4) * ((n - k : ℕ) : ℤ)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left hk2
      · have hyf := Bool.eq_false_of_not_eq_true hy
        rw [hyf] at hbs2
        simp only [if_true] at hbs2
        rw [if_neg hy, mul_zero, mul_zero, add_zero] at hz
        have h := eq_lin hbp' f1 f3 hz
        rw [c0, e3] at h
        refine ⟨blocksBefore (maskOf adj) (k - 3), 0, s, t3, hbp', by omega, by omega,
          by omega, hs, ?_⟩
        have h2 : ((k : ℤ) + 2) * ((blocksBefore (maskOf adj) (k - 3) : ℤ) * (s * ((k : ℤ) + 1)) +
            t3 * ((n - k : ℕ) : ℤ)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left hk2
  | false =>
    rw [hx] at hbs2
    simp only [if_true] at hbs2
    by_cases hb1 : blocksBefore (maskOf adj) (k - 2) = 1
    · right; right
      have hall := adj_true_of_blocks_one hk adj hb1
      have hy : adj ⟨k - 2, by omega⟩ = false := by
        by_contra hne
        rw [Bool.not_eq_false] at hne
        exact hadj ⟨hall, hx, hne⟩
      have h := root_bound_b1 hk hkn pat adj hx (hall ⟨k - 4, by omega⟩ (by simp only; omega)) hy
        hb1 hhom
      rw [hy] at hbs2
      simp only [if_true] at hbs2
      refine ⟨by omega, ?_⟩
      unfold scaleD at h
      exact_mod_cast h
    · left
      have hb : 2 ≤ blocksBefore (maskOf adj) (k - 2) := by omega
      have hpas : ((n - k + blocksBefore (maskOf adj) (k - 2) - 1).choose
          (blocksBefore (maskOf adj) (k - 2) - 1) : ℚ) =
          ((n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
            (blocksBefore (maskOf adj) (k - 2) - 2) : ℚ) +
          ((n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
            (blocksBefore (maskOf adj) (k - 2) - 1) : ℚ) := by
        generalize blocksBefore (maskOf adj) (k - 2) = b at hb
        obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
        rw [show n - k + (t + 2) - 1 = (n - k + t) + 1 by omega,
          show n - k + (t + 2) - 2 = n - k + t by omega, show t + 2 - 1 = t + 1 by omega,
          show t + 2 - 2 = t by omega]
        exact_mod_cast Nat.choose_succ_succ (n - k + t) t
      cases hy : adj ⟨k - 2, by omega⟩ with
      | true =>
        have hyt : (if adj ⟨k - 2, by omega⟩ = true then (1 : ℚ) else 0) = 1 := if_pos hy
        rw [hy] at hbs2
        simp only [reduceCtorEq, if_false, add_zero] at hbs2
        cases hw : adj ⟨k - 4, by omega⟩ with
        | true =>
          rw [sum_eq_x_false_w_true (by omega) hk hkn pat adj hx hw hb, hpas, if_pos hm] at hz
          simp only [hyt, mul_one] at hz
          have h := eq_quad hb
            (q := patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} + patCoeff pat {0, 1, 2})
            (r := patCoeff pat {2, 3} + patCoeff pat {1, 2})
            (T := coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3} + coeffInt pat {0, 1, 2})
            (Q := coeffInt pat {2, 3} + coeffInt pat {1, 2}) f1
            (by rw [mul_add, mul_add, f1, f2, f4]; push_cast; ring)
            (by rw [mul_add, f5, f6]; push_cast; ring) (by linear_combination hz)
          rw [c0, e2, e4] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 1, s, s * ((k : ℤ) + 1) + t2 + t4, hb,
            by omega, le_rfl, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq1 : (coeffInt pat {2, 3} + ((1 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} + coeffInt pat {1, 2} := by simp
            rw [hq1]
            exact (ev23.add ev12)
          · push_cast
            linear_combination h
        | false =>
          rw [sum_eq_x_false_w_false (by omega) hk hkn pat adj hx hw hb] at hz
          simp only [hyt, mul_one] at hz
          have h := eq_quad hb
            (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3} + patCoeff pat {0, 1, 2})
            (r := patCoeff pat {2, 3} + patCoeff pat {1, 2})
            (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3} + coeffInt pat {0, 1, 2})
            (Q := coeffInt pat {2, 3} + coeffInt pat {1, 2}) f1
            (by rw [mul_add, mul_add, f3, f2, f4]; push_cast; ring)
            (by rw [mul_add, f5, f6]; push_cast; ring) (by linear_combination hz)
          rw [c0, e2, e3, e4] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 1, s, t3 + t2 + t4, hb,
            by omega, le_rfl, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq1 : (coeffInt pat {2, 3} + ((1 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} + coeffInt pat {1, 2} := by simp
            rw [hq1]
            exact (ev23.add ev12)
          · push_cast
            linear_combination h
      | false =>
        have hyf : (if adj ⟨k - 2, by omega⟩ = true then (1 : ℚ) else 0) = 0 :=
          if_neg (by rw [hy]; decide)
        rw [hy] at hbs2
        simp only [if_true] at hbs2
        cases hw : adj ⟨k - 4, by omega⟩ with
        | true =>
          rw [sum_eq_x_false_w_true (by omega) hk hkn pat adj hx hw hb, hpas, if_pos hm] at hz
          simp only [hyf, mul_zero, add_zero] at hz
          have h := eq_quad hb (q := patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3})
            (T := coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3}) f1
            (by rw [mul_add, f1, f2]; push_cast; ring) f5 (by linear_combination hz)
          rw [c0, e2] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 0, s, s * ((k : ℤ) + 1) + t2, hb,
            by omega, by omega, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq0 : (coeffInt pat {2, 3} + ((0 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} := by simp
            rw [hq0]
            exact ev23
          · push_cast
            linear_combination h
        | false =>
          rw [sum_eq_x_false_w_false (by omega) hk hkn pat adj hx hw hb] at hz
          simp only [hyf, mul_zero, add_zero] at hz
          have h := eq_quad hb (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3})
            (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3}) f1
            (by rw [mul_add, f3, f2]; push_cast; ring) f5 (by linear_combination hz)
          rw [c0, e2, e3] at h
          refine ⟨blocksBefore (maskOf adj) (k - 2), 0, s, t3 + t2, hb,
            by omega, by omega, by omega, hs, ?_, ?_, ?_⟩
          · push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hq0 : (coeffInt pat {2, 3} + ((0 : ℕ) : ℤ) * coeffInt pat {1, 2}) =
                coeffInt pat {2, 3} := by simp
            rw [hq0]
            exact ev23
          · push_cast
            linear_combination h

/-! ### The length `18` -/

/-- The parity test implied by homomesy for one length. -/
theorem not_homomesic_of_lengthOK2 {k n : ℕ} (hk : 4 ≤ k) (hk2 : k ≤ 32) (hn : k ≤ n)
    (hOK : lengthOK2 k = true) (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  have hkill := killed_false hk hn pat adj hhom
  have hBk : blocksBefore (maskOf adj) k ≤ k := blocksBefore_le (by omega)
  have hBp : 1 ≤ blocksBefore (maskOf adj) k := blocksBefore_pos (by omega)
  unfold lengthOK2 at hOK
  simp only [Bool.and_eq_true] at hOK
  obtain ⟨⟨⟨h0, hQ⟩, hL⟩, hO⟩ := hOK
  rcases Nat.eq_zero_or_pos (n - k) with hz | hm
  · have h1 := allLt_apply h0 (blocksBefore (maskOf adj) k - 1) (by omega)
    rw [Nat.sub_add_cancel hBp] at h1
    rw [hz, h1] at hkill
    exact absurd hkill (by decide)
  · rcases root_equation_even hk (by omega) pat adj hadj hhom with
      ⟨b, y, s, t, hb, hbk, hy, hB, hs, ht, hq, he⟩ | ⟨b, y, s, t, hb, hbk, hy, hB, hs, he⟩ |
      ⟨hB, hle⟩
    · have h1 := allLt_apply hQ b (by omega)
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · have := Nat.le_of_ble_eq_true h1
        omega
      · refine quad_false2 hm hb hy hB hkill h1 ?_ hs ht hq he
        have e1 : b * (b - 1) ≤ 30 * 29 := Nat.mul_le_mul (by omega) (by omega)
        have e2 : (k + 1) * (k + 2) ≤ 33 * 34 := Nat.mul_le_mul (by omega) (by omega)
        have e3 := Nat.mul_le_mul e1 e2
        omega
    · have h1 := allLt_apply hL b (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · exact lin_false hm hb hy hB hkill h1 hs he
    · have h1 := allLt_apply hO (n - k) (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · rw [hB, h1] at hkill
        exact absurd hkill (by decide)

/-- The parity test passes for `k = 18`. -/
lemma lengthOK2_18 : lengthOK2 18 = true := by decide +kernel

/-- For `k = 18`, a single vincular pattern whose mask is not `1…101` is never homomesic. -/
theorem vincular_single_not_homomesic_at_18 {n : ℕ} (hn : 18 ≤ n)
    (pat : Equiv.Perm (Fin 18)) (adj : Fin (18 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (18 - 1), i.1 + 3 < 18 → adj i = true) ∧
      adj ⟨18 - 3, by omega⟩ = false ∧ adj ⟨18 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_lengthOK2 (by omega) (by omega) hn lengthOK2_18 pat adj hadj

/-- For `k = 18`, a single classical pattern is never homomesic. -/
theorem classical_single_not_homomesic_at_18 {n : ℕ} (hn : 18 ≤ n)
    (pat : Equiv.Perm (Fin 18)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) :=
  vincular_single_not_homomesic_at_18 hn pat (fun _ => false) (by
    rintro ⟨-, -, h2⟩
    exact absurd h2 (by decide))

end LehmerHomomesy
