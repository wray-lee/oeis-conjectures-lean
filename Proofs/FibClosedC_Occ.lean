import Proofs.FibClosedC_Period

/-!
# Occurrence bridge for the Fibonacci word (m = 2)

This module formalises the finite-word part of the occurrence argument in
main-proof.md section 3: an occurrence is a factor equality, and the
paper's adjacent-occurrence argument uses the already proved minimal
period of r n.  The infinite block classification itself is not asserted
here.
-/

namespace MBonacciCC

/-- An occurrence in the infinite word, written with the finite factors of
MBonacciClosedC_Basic. -/
def OccAt (m p : Nat) (w : List Nat) : Prop := fac m p w.length = w

/-- Two equal factors whose starting points are less than one factor length
apart force that distance to be a period.  This is the finite-word form of
paper Lemma 2.3. -/
theorem OccAt.period_of_overlap {m p q : Nat} {w : List Nat}
    (hp : OccAt m p w) (hq : OccAt m q w) (hpq : p < q) (hgap : q - p < w.length) :
    List.HasPeriod w (q - p) := by
  have h : List.HasPeriod (fac m p w.length) (q - p) := by
    apply period_overlap_2_3
    · rw [hp, hq]
    · exact hpq
    · simpa only [hp] using hgap
  rw [hp] at h
  exact h

/-- The paper pi_m = |U_{2m-2}| = F_{2m+1} - 2. -/
def pi (m : Nat) : Nat := Nat.fib (2 * m + 1) - 2

/-- The first listed occurrence in paper Theorem 3.1: pi_m. -/
theorem occ_exists_pi (m : Nat) (hm : 1 <= m) : OccAt 2 (pi m) (x m) := by
  have hpi : pi m = (U 2 (2 * m - 2)).length := by
    rw [U2_length]
    unfold pi
    have he : 2 * m - 2 + 3 = 2 * m + 1 := by omega
    rw [he]
  have hlen : pi m + Xlen m = (U 2 (2 * m)).length := by
    rw [hpi, U2_length, U2_length]
    have he : 2 * m - 2 + 3 = 2 * m + 1 := by omega
    rw [he]
    have hf : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) :=
      Nat.fib_add_two
    have hpos : 2 <= Nat.fib (2 * m + 1) := by
      have hmono := Nat.fib_mono (show 3 <= 2 * m + 1 by omega)
      have hthree : Nat.fib 3 = 2 := rfl
      omega
    change (Nat.fib (2 * m + 1) - 2) + Nat.fib (2 * m + 2) = Nat.fib (2 * m + 3) - 2
    omega
  have hu : U 2 (2 * m) = U 2 (2 * m - 2) ++ x m := by
    have h := U2_decomp (2 * m - 2)
    have he1 : 2 * m - 2 + 2 = 2 * m := by omega
    have he2 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [he1, he2] at h
    rw [h]
    have hr : r (2 * m - 2) ++ r (2 * m - 1) = x m := by
      unfold x
      have hrec := r_recur (2 * m - 2)
      rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega,
        show 2 * m - 2 + 2 = 2 * m by omega] at hrec
      exact hrec
    rw [List.append_assoc, hr]
  have hfac := facU (2 * m) (pi m) (Xlen m) (le_of_eq hlen)
  rw [hu] at hfac
  unfold OccAt
  have hxlen : (x m).length = Xlen m := x_length m
  rw [hxlen]
  rw [hfac]
  have hdrop : (U 2 (2 * m - 2) ++ x m).drop (pi m) = x m := by
    rw [hpi]
    simp
  rw [hdrop]
  exact List.take_of_length_le (le_of_eq hxlen)

/-- No occurrence of x_m starts before pi_m. -/
theorem occ_lt_pi (m : Nat) (hm : 1 <= m) {j : Nat} (hj : j < pi m) :
    ¬ OccAt 2 j (x m) := by
  intro hocc
  have hpi := occ_exists_pi m hm
  have hgap : pi m - j < (x m).length := by
    have hxlen : (x m).length = Xlen m := x_length m
    rw [hxlen]
    unfold pi Xlen
    have hposF : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    have hf : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
    omega
  have hper := OccAt.period_of_overlap hocc hpi hj hgap
  have hpos : 0 < pi m - j := by omega
  have hlow := period_lower (2 * m) (by omega) (pi m - j) hpos hper
  have hpiY : pi m - j < Nat.fib (2 * m + 1) := by
    unfold pi
    have hposF : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    have hF : 2 <= Nat.fib (2 * m + 1) := by
      have hmono := Nat.fib_mono (show 3 <= 2 * m + 1 by omega)
      have hthree : Nat.fib 3 = 2 := rfl
      omega
    omega
  omega

/-- The arithmetic inequality used in the gap argument: X_m < 2 Y_m. -/
theorem Xlen_lt_two_Ylen (m : Nat) (hm : 1 <= m) : Xlen m < 2 * Ylen m := by
  unfold Xlen Ylen
  have hrec : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) :=
    Nat.fib_add_two
  have hlt : Nat.fib (2 * m) < Nat.fib (2 * m + 1) :=
    Nat.fib_lt_fib_succ (by omega)
  omega

/-- The initial occurrence pi_m is smaller than the least period Y_m. -/
theorem pi_lt_Ylen (m : Nat) (hm : 1 <= m) : pi m < Ylen m := by
  unfold pi Ylen
  have hpos : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
  have htwo : 2 <= Nat.fib (2 * m + 1) := by
    have hmono := Nat.fib_mono (show 3 <= 2 * m + 1 by omega)
    have hthree : Nat.fib 3 = 2 := rfl
    omega
  omega
/-- The gap argument in the completeness proof of paper Theorem 3.1.
If two occurrences are at most X_m apart, no third occurrence can lie
strictly between them: both subgaps would be periods smaller than Y_m. -/
theorem occ_no_between (m : Nat) (hm : 1 <= m) {p q j : Nat}
    (hp : OccAt 2 p (x m)) (hq : OccAt 2 q (x m)) (hj : OccAt 2 j (x m))
    (hpj : p < j) (hjq : j < q) (hgap : q - p <= Xlen m)
    (hXY : Xlen m < 2 * Ylen m) : False := by
  have hxlen : (x m).length = Xlen m := x_length m
  have h1 := OccAt.period_of_overlap hp hj hpj (by
    rw [hxlen]
    omega)
  have h2 := OccAt.period_of_overlap hj hq hjq (by
    rw [hxlen]
    omega)
  have hlow1 := period_lower (2 * m) (by omega) (j - p) (by omega) h1
  have hlow2 := period_lower (2 * m) (by omega) (q - j) (by omega) h2
  change Nat.fib (2 * m + 1) <= j - p at hlow1
  change Nat.fib (2 * m + 1) <= q - j at hlow2
  change Nat.fib (2 * m + 2) < 2 * Nat.fib (2 * m + 1) at hXY
  have hgap' : q - p <= Nat.fib (2 * m + 2) := hgap
  have hsum2 : 2 * Nat.fib (2 * m + 1) <= q - p := by omega
  omega


/-- Start of block i in the level-m block decomposition.  Block i is x_m
when hw 2 i = 0 and y_m otherwise. -/
def blockStart (m : Nat) : Nat -> Nat
  | 0 => (U 2 (2 * m)).length
  | i + 1 => blockStart m i + if hw 2 i = 0 then Xlen m else Ylen m

/-- The three occurrence families in paper Theorem 3.1. -/
def IsOccurrence (m j : Nat) : Prop :=
  j = pi m ∨
  (∃ i, hw 2 i = 0 ∧ j = blockStart m i) ∨
  (∃ i, hw 2 i = 0 ∧ hw 2 (i + 1) = 1 ∧ j = blockStart m i + Ylen m)

/-- The pi_m occurrence belongs to the classification predicate. -/
theorem isOccurrence_pi (m : Nat) : IsOccurrence m (pi m) := by
  exact Or.inl rfl


/-! ## Block decomposition and the full classification (Theorem 3.1)

The finite form of f = U_{2m} psi^m(f) is U_{2m+N} = U_{2m} ++ psi^m(U_N);
every block statement below is read off that identity. -/

theorem psiPow_nil (m : Nat) : psiPow m [] = [] := by
  induction m with
  | zero => rfl
  | succ m ih => show flatPsi (psiPow m []) = []; rw [ih]; rfl

theorem psiPow_append (m : Nat) (u v : List Nat) :
    psiPow m (u ++ v) = psiPow m u ++ psiPow m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show flatPsi (psiPow m (u ++ v)) = flatPsi (psiPow m u) ++ flatPsi (psiPow m v)
    rw [ih, flatPsi_append]

theorem psiPow_r (m n : Nat) : psiPow m (r n) = r (n + 2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show flatPsi (psiPow m (r n)) = _
    rw [ih, psi_r, show n + 2 * m + 2 = n + 2 * (m + 1) by omega]

theorem U2_shift (m : Nat) : ∀ N, U 2 (2 * m + N) = U 2 (2 * m) ++ psiPow m (U 2 N)
  | 0 => by
    show U 2 (2 * m) = U 2 (2 * m) ++ psiPow m []
    rw [psiPow_nil, List.append_nil]
  | N + 1 => by
    have e : 2 * m + (N + 1) = (2 * m + N) + 1 := by omega
    rw [e, U_succ_rev (m := 2) (by omega) (2 * m + N), U2_shift m N,
      U_succ_rev (m := 2) (by omega) N, psiPow_append]
    have hr : psiPow m (h 2 N).reverse = (h 2 (2 * m + N)).reverse := by
      have := psiPow_r m N
      unfold r at this
      rw [this, show N + 2 * m = 2 * m + N by omega]
    rw [hr, List.append_assoc]

theorem hw2_lt (i : Nat) : hw 2 i < 2 := by
  have hl : i < (h 2 (i + 1)).length := by
    have := h_length_ge (m := 2) (by omega) (i + 1); omega
  rw [Pre_h (m := 2) (by omega) (i + 1) i hl]
  exact h_lt (m := 2) (by omega) (i + 1) _ (List.getElem_mem hl)

theorem hw2_zero : hw 2 0 = 0 := rfl

theorem subst2_head (v : List Nat) : (subst 2 v)[0]? ≠ some 1 := by
  cases v with
  | nil => simp [subst_nil]
  | cons b v =>
    rw [subst_cons]
    unfold phi
    split_ifs <;> simp

theorem subst2_no11 : ∀ (v : List Nat) (k : Nat),
    (subst 2 v)[k]? = some 1 → (subst 2 v)[k + 1]? = some 1 → False
  | [], k => by simp [subst_nil]
  | a :: v, k => by
    intro h1 h2
    rw [subst_cons] at h1 h2
    by_cases ha : a + 1 < 2
    · have ha0 : a = 0 := by omega
      subst ha0
      have hp : phi 2 0 = [0, 1] := rfl
      rw [hp] at h1 h2
      rcases k with _ | _ | k
      · simp at h1
      · simp at h2; exact subst2_head v h2
      · simp at h1 h2; exact subst2_no11 v k h1 h2
    · have hp : phi 2 a = [0] := by simp [phi, ha]
      rw [hp] at h1 h2
      rcases k with _ | k
      · simp at h1
      · simp at h1 h2; exact subst2_no11 v k h1 h2

/-- The Fibonacci word has no factor 11. -/
theorem hw2_no11 (i : Nat) (h1 : hw 2 i = 1) : hw 2 (i + 1) = 0 := by
  have hlen : i + 1 < (h 2 (i + 2)).length := by
    have := h_length_ge (m := 2) (by omega) (i + 2); omega
  have e1 := Pre_h (m := 2) (by omega) (i + 2) i (by omega)
  have e2 := Pre_h (m := 2) (by omega) (i + 2) (i + 1) hlen
  have hlt := hw2_lt (i + 1)
  by_contra hne
  have h2 : hw 2 (i + 1) = 1 := by omega
  apply subst2_no11 (h 2 (i + 1)) i
  · show (h 2 (i + 2))[i]? = some 1
    rw [List.getElem?_eq_getElem (by omega), ← e1, h1]
  · show (h 2 (i + 2))[i + 1]? = some 1
    rw [List.getElem?_eq_getElem hlen, ← e2, h2]

theorem psiPow_letter_length (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2) :
    (psiPow m [a]).length = if a = 0 then Xlen m else Ylen m := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [psiPow_zero, if_pos rfl]; exact x_length m
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [psiPow_one, if_neg (by omega)]; exact y_length (k + 1) hm

theorem blockStart_succ (m i : Nat) :
    blockStart m (i + 1) = blockStart m i + if hw 2 i = 0 then Xlen m else Ylen m := rfl

theorem blockStart_eq (m : Nat) (hm : 1 ≤ m) (N : Nat) : ∀ i, i ≤ (U 2 N).length →
    blockStart m i = (U 2 (2 * m)).length + (psiPow m ((U 2 N).take i)).length
  | 0, _ => by simp [blockStart, psiPow_nil]
  | i + 1, hi => by
    have hlt : i < (U 2 N).length := by omega
    rw [blockStart_succ, blockStart_eq m hm N i (by omega), List.take_succ,
      List.getElem?_eq_getElem hlt, Option.toList_some, psiPow_append, List.length_append,
      ← Pre_U (m := 2) (by omega) N i hlt, psiPow_letter_length m hm _ (hw2_lt i)]
    omega

theorem U2_length_ge : ∀ N, N ≤ (U 2 N).length
  | 0 => Nat.zero_le _
  | N + 1 => by
    have h1 := U2_length_ge N
    have h2 : 1 ≤ (h 2 N).length := by
      have := h_length_ge (m := 2) (by omega) N; omega
    show N + 1 ≤ (h 2 N ++ U 2 N).length
    rw [List.length_append]; omega

/-- The block letters f[i], ..., f[i+n-1]. -/
def blkLetters (i n : Nat) : List Nat := (List.range n).map (fun t => hw 2 (i + t))

/-- Corollary 3.2 in finite form: from block start b_i the word reads the
blocks psi^m(f[i]) psi^m(f[i+1]) ... . -/
theorem fac_blocks (m : Nat) (hm : 1 ≤ m) (i n : Nat) :
    fac 2 (blockStart m i) (psiPow m (blkLetters i n)).length = psiPow m (blkLetters i n) := by
  obtain ⟨N, hN⟩ : ∃ N, i + n ≤ (U 2 N).length := ⟨i + n, U2_length_ge _⟩
  have hmid : blkLetters i n = ((U 2 N).drop i).take n := by
    apply List.ext_getElem
    · simp [blkLetters]; omega
    · intro t h1 h2
      simp only [blkLetters, List.getElem_map, List.getElem_range, List.getElem_take,
        List.getElem_drop]
      exact Pre_U (m := 2) (by omega) N _ _
  have hsplit : U 2 N = (U 2 N).take i ++ blkLetters i n ++ ((U 2 N).drop i).drop n := by
    rw [hmid, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hfull := U2_shift m N
  rw [hsplit, psiPow_append, psiPow_append] at hfull
  have hb := blockStart_eq m hm N i (by omega)
  have hle : blockStart m i + (psiPow m (blkLetters i n)).length ≤ (U 2 (2 * m + N)).length := by
    rw [hfull, hb]; simp only [List.length_append]; omega
  rw [facU (2 * m + N) _ _ hle, hfull, hb]
  simp only [List.append_assoc]
  have key : ∀ (A B C : List Nat), (A ++ (B ++ C)).drop (A.length + B.length) = C := by
    intro A B C; simp
  rw [key]; simp

theorem fac_shift (j a L : Nat) : fac 2 (j + a) L = (fac 2 j (a + L)).drop a := by
  apply List.ext_getElem
  · simp [fac]
  · intro t h1 h2
    simp only [fac, List.getElem_map, List.getElem_range, List.getElem_drop]
    congr 1; omega

theorem blkLetters_one (i : Nat) : blkLetters i 1 = [hw 2 i] := by simp [blkLetters]

theorem blkLetters_two (i : Nat) : blkLetters i 2 = [hw 2 i, hw 2 (i + 1)] := by
  simp [blkLetters, List.range_succ]

theorem occ_block (m : Nat) (hm : 1 ≤ m) (i : Nat) (h0 : hw 2 i = 0) :
    OccAt 2 (blockStart m i) (x m) := by
  have := fac_blocks m hm i 1
  rw [blkLetters_one, h0, psiPow_zero] at this
  exact this

theorem occ_offset (m : Nat) (hm : 1 ≤ m) (i : Nat) (h0 : hw 2 i = 0) (h1 : hw 2 (i + 1) = 1) :
    OccAt 2 (blockStart m i + Ylen m) (x m) := by
  have hf := fac_blocks m hm i 2
  have hxy : psiPow m (blkLetters i 2) = x m ++ y m := by
    rw [blkLetters_two, h0, h1, show ([0, 1] : List Nat) = [0] ++ [1] from rfl, psiPow_append,
      psiPow_zero]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [psiPow_one]; rfl
  rw [hxy] at hf
  unfold OccAt
  have hlen : (x m ++ y m).length = Ylen m + (x m).length := by
    rw [List.length_append, y_length m hm]; omega
  rw [fac_shift, ← hlen, hf, suffix_2_4 m hm]

theorem blockStart_ge (m : Nat) : ∀ i, i ≤ blockStart m i
  | 0 => Nat.zero_le _
  | i + 1 => by
    have ih := blockStart_ge m i
    have hY : 0 < Ylen m := Nat.fib_pos.mpr (by omega)
    have hX : 0 < Xlen m := Nat.fib_pos.mpr (by omega)
    rw [blockStart_succ]; split_ifs <;> omega

theorem blockStart_le_succ (m i : Nat) : blockStart m i ≤ blockStart m (i + 1) := by
  rw [blockStart_succ]; omega

theorem Ylen_le_Xlen (m : Nat) : Ylen m ≤ Xlen m := Nat.fib_mono (by omega)

theorem pi_add_X (m : Nat) (hm : 1 ≤ m) : pi m + Xlen m = blockStart m 0 := by
  show _ = (U 2 (2 * m)).length
  rw [U2_length]; unfold pi Xlen
  have hf : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
  have hpos : 2 ≤ Nat.fib (2 * m + 1) := by
    have hmono := Nat.fib_mono (show 3 ≤ 2 * m + 1 by omega)
    have hthree : Nat.fib 3 = 2 := rfl
    omega
  omega

/-- Completeness up to every x-block start (induction over x-blocks). -/
theorem xblock_complete (m : Nat) (hm : 1 ≤ m) : ∀ i, hw 2 i = 0 →
    ∀ j, OccAt 2 j (x m) → j ≤ blockStart m i → IsOccurrence m j := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi j hj hle
  have hXY := Xlen_lt_two_Ylen m hm
  have hbi := occ_block m hm i hi
  rcases Nat.lt_or_ge j (blockStart m i) with hlt | hge
  swap
  · exact Or.inr (Or.inl ⟨i, hi, by omega⟩)
  rcases i with _ | i
  · have hpi := occ_exists_pi m hm
    have hb0 := pi_add_X m hm
    rcases Nat.lt_trichotomy j (pi m) with h | h | h
    · exact absurd hj (occ_lt_pi m hm h)
    · exact Or.inl h
    · exact (occ_no_between m hm hpi hbi hj h hlt (by omega) hXY).elim
  · by_cases hp : hw 2 i = 0
    · have hb : blockStart m (i + 1) = blockStart m i + Xlen m := by
        rw [blockStart_succ, if_pos hp]
      rcases Nat.lt_or_ge (blockStart m i) j with h | h
      · exact (occ_no_between m hm (occ_block m hm i hp) hbi hj h hlt (by omega) hXY).elim
      · exact ih i (by omega) hp j hj h
    · have hp1 : hw 2 i = 1 := by have := hw2_lt i; omega
      rcases i with _ | i
      · exact absurd hw2_zero hp
      · have hq : hw 2 i = 0 := by
          have hlt2 := hw2_lt i
          by_contra hne
          have := hw2_no11 i (by omega)
          omega
        have hoff := occ_offset m hm i hq hp1
        have hb : blockStart m (i + 1 + 1) = blockStart m i + Xlen m + Ylen m := by
          rw [blockStart_succ, blockStart_succ, if_pos hq, if_neg hp]
        have hYX := Ylen_le_Xlen m
        rcases Nat.lt_trichotomy j (blockStart m i + Ylen m) with h | h | h
        · rcases Nat.lt_or_ge (blockStart m i) j with h' | h'
          · exact (occ_no_between m hm (occ_block m hm i hq) hoff hj h' h (by omega) hXY).elim
          · exact ih i (by omega) hq j hj h'
        · exact Or.inr (Or.inr ⟨i, hq, hp1, h⟩)
        · exact (occ_no_between m hm hoff hbi hj h hlt (by omega) hXY).elim

theorem occ_complete (m : Nat) (hm : 1 ≤ m) (j : Nat) (hj : OccAt 2 j (x m)) :
    IsOccurrence m j := by
  by_cases h0 : hw 2 j = 0
  · exact xblock_complete m hm j h0 j hj (blockStart_ge m j)
  · have h1 : hw 2 j = 1 := by have := hw2_lt j; omega
    exact xblock_complete m hm (j + 1) (hw2_no11 j h1) j hj
      (le_trans (blockStart_ge m j) (blockStart_le_succ m j))

theorem occ_sound (m : Nat) (hm : 1 ≤ m) (j : Nat) (h : IsOccurrence m j) :
    OccAt 2 j (x m) := by
  rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨i, h0, h1, rfl⟩
  · exact occ_exists_pi m hm
  · exact occ_block m hm i hi
  · exact occ_offset m hm i h0 h1

/-- Paper Theorem 3.1 (OCC). -/
theorem occ_iff_3_1 (m : Nat) (hm : 1 ≤ m) (j : Nat) :
    OccAt 2 j (x m) ↔ IsOccurrence m j :=
  ⟨occ_complete m hm j, occ_sound m hm j⟩

end MBonacciCC
