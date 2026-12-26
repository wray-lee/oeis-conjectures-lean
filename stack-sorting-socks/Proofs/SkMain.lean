import Proofs.SkGF
import Proofs.SkCons
import Proofs.SkAba
import Papers.arxiv_2408_05377.MultiplePatterns

/-!
# Two conjectures of Ganesh, Xia and Ying on stack-sorting of set partitions

The definitions and the statements of the conjectures are those of
`google-deepmind/formal-papers-2024`, directory `arxiv/2408.05377`.
-/

open Papers.arxiv_2408_05377 Finset

namespace Sock

theorem card_cons {q : List ℕ} (hq : IsStandardized q) :
    (preimageFinset (stdMap phiConsAba) q).card = fert q :=
  card_preimageFinset_stdMap_phiConsAba hq

/-- The conjectured value is an upper bound for every length. -/
theorem maxPreimages_le {n : ℕ} (hn : 1 ≤ n) : maxPreimages (stdMap phiConsAba) n ≤ a n := by
  rw [maxPreimages_def]
  refine Finset.sup_le fun q hq => ?_
  obtain ⟨h1, h2⟩ := mem_standardizedSeqs.1 hq
  rw [card_cons h2, ← h1]
  exact fert_le_a (by rintro rfl; simp at h1; omega)

theorem maxPreimages_lt {n : ℕ} (hn : 12 ≤ n) : maxPreimages (stdMap phiConsAba) n < a n := by
  rw [maxPreimages_def, Finset.sup_lt_iff]
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_standardizedSeqs.1 hq
    rw [card_cons h2, ← h1]
    exact fert_lt_a (by omega)
  · have := B_le_a (s := 0) (n := n) (by omega)
    rw [B_zero] at this
    exact this

theorem le_maxPreimages {n : ℕ} (q : List ℕ) (h1 : q.length = n) (h2 : IsStandardized q)
    (h3 : a n ≤ (fertL q).dedup.length) : a n ≤ maxPreimages (stdMap phiConsAba) n := by
  rw [maxPreimages_def]
  refine (h3.trans ((fertL_le q).trans_eq (card_cons h2).symm)).trans ?_
  exact Finset.le_sup (f := fun q ↦ (preimageFinset (stdMap phiConsAba) q).card)
    (mem_standardizedSeqs.2 ⟨h1, h2⟩)

/-- Extremal words of length at most 11. -/
def ext : ℕ → List ℕ
  | 1 => [0]
  | 2 => [0, 0]
  | 3 => [0, 1, 1]
  | 4 => [0, 1, 1, 1]
  | 5 => [0, 1, 1, 1, 1]
  | 6 => [0, 0, 1, 1, 1, 1]
  | 7 => [0, 0, 1, 1, 1, 1, 1]
  | 8 => [0, 0, 1, 1, 1, 1, 1, 1]
  | 9 => [0, 1, 1, 2, 2, 2, 2, 2, 2]
  | 10 => [0, 1, 1, 2, 2, 2, 2, 2, 2, 2]
  | 11 => [0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]
  | _ => []

theorem maxPreimages_eq_small {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 11) :
    maxPreimages (stdMap phiConsAba) n = a n := by
  refine le_antisymm (maxPreimages_le h1) (le_maxPreimages (ext n) ?_ ?_ ?_)
  · interval_cases n <;> rfl
  · rw [isStandardized_def]
    interval_cases n <;> decide +kernel
  · interval_cases n <;> decide +kernel

/-- **Theorem 1.** Let `F = 2x / (1 - 2x + √(1 - 4x³))`. The coefficient of `x^(n+1)` in `F` is at
least the maximum number of preimages of a set partition of length `n`, for every `n ≥ 1`, with
equality if and only if `n ≤ 11`. -/
theorem consAba_main {S F : PowerSeries ℚ} (h0 : PowerSeries.constantCoeff S = 1)
    (h2 : S ^ 2 = 1 - 4 * PowerSeries.X ^ 3)
    (hF : (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X) {n : ℕ} (hn : 1 ≤ n) :
    (maxPreimages (stdMap phiConsAba) n : ℚ) ≤ PowerSeries.coeff (n + 1) F ∧
      ((maxPreimages (stdMap phiConsAba) n : ℚ) = PowerSeries.coeff (n + 1) F ↔ n ≤ 11) := by
  rw [coeff_F h0 h2 hF]
  refine ⟨by exact_mod_cast maxPreimages_le hn, fun h => ?_, fun h => ?_⟩
  · by_contra hc
    exact (maxPreimages_lt (show 12 ≤ n by omega)).ne (by exact_mod_cast h)
  · exact_mod_cast maxPreimages_eq_small hn h

/-- The maximum is at most the `n`-th Fibonacci number. -/
theorem maxPreimages_le_fib {n : ℕ} (hn : 1 ≤ n) :
    maxPreimages (stdMap phiConsAba) n ≤ Nat.fib n :=
  (maxPreimages_le hn).trans (a_le_fib n hn)

/-- **Conjecture 6.1 is false.** -/
theorem not_consAba_conjecture : ¬ MaxPreimagesConsAbaGFConjecture := by
  rintro ⟨S, F, h0, h2, hF, h⟩
  have := (consAba_main h0 h2 hF (n := 12) (by omega)).2.1 (h 12 (by omega)).symm
  omega

end Sock

namespace SockA

theorem F_map {f : ℕ → ℕ} (hf : Function.Injective f) (q : List ℕ) : F (q.map f) = F q := by
  symm
  refine card_bij (fun u _ ↦ u.map f) (fun u hu ↦ ?_) (fun u _ v _ h ↦ hf.list_map h)
    (fun p hp ↦ ?_)
  · rw [mem_Fb] at hu ⊢
    rw [phiAba_map_of_injOn hf.injOn, hu]
  · rw [mem_Fb] at hp
    have h1 : ∃ u : List ℕ, u.map f = p := by
      rw [← Set.mem_range, Set.range_list_map]
      intro x hx
      rw [← mem_phiAba, hp] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := h1
    rw [phiAba_map_of_injOn hf.injOn] at hp
    exact ⟨u, mem_Fb.2 (hf.list_map hp), rfl⟩

theorem card_aba {q : List ℕ} (hq : IsStandardized q) :
    (preimageFinset (stdMap phiAba) q).card = F q :=
  card_preimageFinset_stdMap_phiAba hq

/-- The common tail `7^6 8^7 …` with `m` blocks. -/
def tail (m : ℕ) : List ℕ := (List.range m).flatMap fun i ↦ List.replicate (i + 6) (i + 6)

theorem tail_succ (m : ℕ) : tail (m + 1) = tail m ++ List.replicate (m + 5 + 1) (m + 6) := by
  simp [tail, List.range_succ]

theorem tail_lt {m x : ℕ} (hx : x ∈ tail m) : x < m + 6 := by
  simp only [tail, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
  obtain ⟨i, hi, -, rfl⟩ := hx
  omega

theorem blk_tail (m : ℕ) : Blk 6 (tail m) := by
  induction m with
  | zero => exact Blk.nil
  | succ m ih =>
    rw [tail_succ]
    exact ih.snoc _ (fun h ↦ absurd (tail_lt h) (by omega)) (by omega)

/-- Skip the letter `5`. -/
def skip (x : ℕ) : ℕ := if x < 5 then x else x + 1

theorem skip_inj : Function.Injective skip := by
  intro x y h
  unfold skip at h
  split_ifs at h <;> omega

theorem map_staircase (m : ℕ) : (staircaseSeq (m + 5)).map skip = wA ++ tail m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 5 = m + 5 + 1 by omega, staircaseSeq_succ, List.map_append, ih, tail_succ,
      List.append_assoc, List.map_replicate]
    simp [skip]

/-- The better word `1 2² 3² 4³ 5³ 6⁴ 7⁶ 8⁷ …`. -/
def better (m : ℕ) : List ℕ := wB ++ tail m

theorem std_replicate {q : List ℕ} {x : ℕ} (k : ℕ) (hq : IsStandardized q)
    (hx : x ≤ q.toFinset.card) : IsStandardized (q ++ List.replicate k x) := by
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, isStandardized_append_singleton_iff]
    refine ⟨ih, hx.trans (card_le_card fun y hy ↦ ?_)⟩
    exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hy))

theorem better_std (m : ℕ) : IsStandardized (better m) ∧ ∀ x < m + 6, x ∈ better m := by
  induction m with
  | zero => exact ⟨by rw [isStandardized_def]; decide +kernel, by decide⟩
  | succ m ih =>
    have h : better (m + 1) = better m ++ List.replicate (m + 5 + 1) (m + 6) := by
      rw [better, tail_succ, ← List.append_assoc, better]
    rw [h]
    refine ⟨std_replicate _ ih.1 ?_, fun x hx ↦ ?_⟩
    · have : range (m + 6) ⊆ (better m).toFinset := fun x hx ↦
        List.mem_toFinset.2 (ih.2 x (mem_range.1 hx))
      simpa using card_le_card this
    · rcases Nat.lt_or_ge x (m + 6) with h1 | h1
      · exact List.mem_append_left _ (ih.2 x h1)
      · obtain rfl : x = m + 6 := by omega
        exact List.mem_append_right _ (by simp)

theorem better_length (m : ℕ) : (better m).length = (m + 5) * (m + 5 + 1) / 2 := by
  have h := congrArg List.length (map_staircase m)
  rw [List.length_map, length_staircaseSeq] at h
  rw [h, better, List.length_append, List.length_append]
  rfl

/-- **Theorem 2.** For every `n ≥ 5` the word `better (n - 5)` has length `n (n + 1) / 2` and more
preimages than the staircase word `1 2² ⋯ nⁿ`. -/
theorem aba_main (m : ℕ) :
    better m ∈ standardizedSeqs ((m + 5) * (m + 5 + 1) / 2) ∧
      (preimageFinset (stdMap phiAba) (staircaseSeq (m + 5))).card <
        (preimageFinset (stdMap phiAba) (better m)).card := by
  refine ⟨mem_standardizedSeqs.2 ⟨better_length m, (better_std m).1⟩, ?_⟩
  rw [card_aba (isStandardized_staircaseSeq _), card_aba (better_std m).1, ← F_map skip_inj,
    map_staircase, better]
  exact F_append_lt (M := 6) (by decide) (by decide) (blk_tail m) h_le h_lt

/-- For every `n ≥ 5` the staircase word does not have the maximum number of preimages. -/
theorem staircase_lt_max {n : ℕ} (hn : 5 ≤ n) :
    (preimageFinset (stdMap phiAba) (staircaseSeq n)).card <
      maxPreimages (stdMap phiAba) (n * (n + 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  obtain ⟨h1, h2⟩ := aba_main m
  rw [maxPreimages_def]
  exact h2.trans_le (Finset.le_sup (f := fun q ↦ (preimageFinset (stdMap phiAba) q).card) h1)

/-- **Conjecture 6.2 is false.** -/
theorem not_staircase_conjecture : ¬ MaxPreimagesAbaStaircaseConjecture := by
  rw [maxPreimagesAbaStaircaseConjecture_iff_eq_maxPreimages]
  intro h
  exact (staircase_lt_max le_rfl).ne (h 5 (by omega))

/-- The two values at length 15. -/
theorem values_fifteen :
    (preimageFinset (stdMap phiAba) (staircaseSeq 5)).card = 13068 ∧
      (preimageFinset (stdMap phiAba) (better 0)).card = 13838 := by
  refine ⟨?_, ?_⟩
  · rw [card_aba (isStandardized_staircaseSeq _), ← F_map skip_inj, map_staircase]
    exact F_wA
  · rw [card_aba (better_std 0).1]
    exact F_wB

end SockA
