import Proofs.ThreeRowMain
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin

/-!
# Standard Young tableaux of shape `(n,n,n)`

The reading word is a bijection from tableaux to ballot words which preserves the number of
values `i` in row `r` such that `i + 1` is in row `s`.  The two conjectures are then stated
for tableaux.
-/

namespace ThreeRow

open Row Finset

/-- A standard Young tableau of shape `(n,n,n)`, with entries `0, …, 3n-1`. -/
structure SYT (n : ℕ) where
  /-- The entry of a cell. -/
  T : Row × Fin n ≃ Fin (3 * n)
  row_lt : ∀ r i j, i < j → T (r, i) < T (r, j)
  col_one_two : ∀ j, T (one, j) < T (two, j)
  col_two_three : ∀ j, T (two, j) < T (three, j)

open Classical in
/-- The number of `i` such that `i` is in row `r` and `i + 1` is in row `s`. -/
noncomputable def SYT.pairs {n : ℕ} (r s : Row) (t : SYT n) : ℕ :=
  ((range (3 * n)).filter fun i =>
    (∃ j, (t.T (r, j)).val = i) ∧ ∃ j, (t.T (s, j)).val = i + 1).card

/-- The number of descents of a tableau. -/
noncomputable def SYT.des {n : ℕ} (t : SYT n) : ℕ :=
  t.pairs one two + t.pairs one three + t.pairs two three

theorem count_take (r : Row) (w : List Row) (m : ℕ) :
    (w.take m).count r = ((range m).filter fun i => w[i]? = some r).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.take_add_one, List.count_append, ih, range_add_one, filter_insert]
    by_cases h : w[m]? = some r
    · rw [if_pos h, card_insert_of_notMem (by simp), h]; simp
    · rw [if_neg h]
      cases h' : w[m]? with
      | none => simp
      | some x =>
        have : x ≠ r := by rintro rfl; exact h h'
        simp [this]

theorem adj_eq_card (r s : Row) (w : List Row) :
    adj r s w = ((range w.length).filter fun i => w[i]? = some r ∧ w[i + 1]? = some s).card := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    rw [adj_cons, ih, card_filter, card_filter, List.length_cons, sum_range_succ']
    have : (if x = r then hd s l else 0) =
        if (x :: l)[0]? = some r ∧ (x :: l)[0 + 1]? = some s then 1 else 0 := by
      cases l with
      | nil => simp [hd]
      | cons y l => by_cases h1 : x = r <;> by_cases h2 : y = s <;> simp [hd, h1, h2]
    rw [this, add_comm]
    simp

theorem count_take_of_enum {n : ℕ} {r : Row} {w : List Row} {g : Fin n → ℕ} (hg : StrictMono g)
    (h : ∀ i, w[i]? = some r ↔ ∃ j, g j = i) (m : ℕ) :
    (w.take m).count r = (univ.filter fun j => g j < m).card := by
  rw [count_take, ← card_image_of_injective _ hg.injective]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_image, mem_univ, true_and, h]
  constructor
  · rintro ⟨h1, j, rfl⟩; exact ⟨j, h1, rfl⟩
  · rintro ⟨j, h1, rfl⟩; exact ⟨h1, j, rfl⟩

theorem lt_of_counts {n : ℕ} {g g' : Fin n → ℕ} (hg : StrictMono g) (hg' : StrictMono g')
    (hne : ∀ j, g j ≠ g' j)
    (h : ∀ m, (univ.filter fun j => g' j < m).card ≤ (univ.filter fun j => g j < m).card)
    (j : Fin n) : g j < g' j := by
  by_contra hlt
  have hlt' : g' j < g j := lt_of_le_of_ne (not_lt.1 hlt) (hne j).symm
  have h1 := h (g' j + 1)
  have h2 : (Iic j).card ≤ (univ.filter fun k => g' k < g' j + 1).card := by
    refine card_le_card fun k hk => ?_
    simp only [mem_filter, mem_univ, true_and]
    exact Nat.lt_succ_of_le (hg'.monotone (mem_Iic.1 hk))
  have h3 : (univ.filter fun k => g k < g' j + 1).card ≤ (Iio j).card := by
    refine card_le_card fun k hk => ?_
    simp only [mem_filter, mem_univ, true_and] at hk
    exact mem_Iio.2 (hg.lt_iff_lt.1 (by omega))
  rw [Fin.card_Iic] at h2
  rw [Fin.card_Iio] at h3
  omega

/-- The reading word of a tableau. -/
def SYT.word {n : ℕ} (t : SYT n) : List Row := List.ofFn fun i => (t.T.symm i).1

theorem SYT.word_get {n : ℕ} (t : SYT n) (r : Row) (i : ℕ) :
    t.word[i]? = some r ↔ ∃ j, (t.T (r, j)).val = i := by
  rw [SYT.word, List.getElem?_ofFn]
  constructor
  · intro h
    by_cases hi : i < 3 * n
    · rw [dif_pos hi] at h
      have h' : (t.T.symm ⟨i, hi⟩).1 = r := by simpa using h
      refine ⟨(t.T.symm ⟨i, hi⟩).2, ?_⟩
      rw [← h', Prod.mk.eta, t.T.apply_symm_apply]
    · rw [dif_neg hi] at h; cases h
  · rintro ⟨j, rfl⟩
    rw [dif_pos (t.T (r, j)).2]
    simp

theorem SYT.strictMono {n : ℕ} (t : SYT n) (r : Row) :
    StrictMono fun j => (t.T (r, j)).val := fun i j h => t.row_lt r i j h

theorem SYT.word_isBallot {n : ℕ} (t : SYT n) : IsBallot n t.word := by
  have hc := fun r m => count_take_of_enum (t.strictMono r) (t.word_get r) m
  have hn : ∀ r, t.word.count r = n := by
    intro r
    have h := hc r (3 * n)
    rw [List.take_of_length_le (by simp [SYT.word])] at h
    rw [h, filter_true_of_mem (fun j _ => (t.T (r, j)).2)]
    simp
  refine ⟨hn _, hn _, hn _, fun u hu => ?_⟩
  rw [List.prefix_iff_eq_take.1 hu, hc, hc, hc]
  constructor
  · refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact lt_trans (t.col_one_two j) hj
  · refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact lt_trans (t.col_two_three j) hj

theorem SYT.word_injective {n : ℕ} {t t' : SYT n} (h : t.word = t'.word) : t = t' := by
  have e : ∀ r, (fun j => (t.T (r, j)).val) = fun j => (t'.T (r, j)).val := by
    intro r
    refine (StrictMono.range_inj_of_wellFoundedLT (t.strictMono r) (t'.strictMono r)).1 ?_
    ext i
    simp only [Set.mem_range]
    rw [← t.word_get, ← t'.word_get, h]
  have e' : t.T = t'.T := by
    ext ⟨r, j⟩
    exact congrFun (e r) j
  cases t; cases t'; cases e'; rfl

theorem SYT.word_surjective {n : ℕ} {w : List Row} (hw : IsBallot n w) :
    ∃ t : SYT n, t.word = w := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hlen : w.length = 3 * n := by
    have : ∀ l : List Row, l.length = l.count one + l.count two + l.count three := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => cases x <;> simp [ih] <;> omega
    rw [this]; omega
  let S : Row → Finset ℕ := fun r => (range (3 * n)).filter fun i => w[i]? = some r
  have hS : ∀ r, (S r).card = n := by
    intro r
    have := count_take r w (3 * n)
    rw [List.take_of_length_le hlen.le] at this
    rw [← this]
    cases r <;> assumption
  let g : Row → Fin n → ℕ := fun r => (S r).orderEmbOfFin (hS r)
  have hmono : ∀ r, StrictMono (g r) := fun r => ((S r).orderEmbOfFin (hS r)).strictMono
  have hg : ∀ r i, w[i]? = some r ↔ ∃ j, g r j = i := by
    intro r i
    have : i ∈ Set.range (g r) ↔ i ∈ S r := by
      rw [Finset.range_orderEmbOfFin]; simp
    rw [← Set.mem_range, this]
    simp only [S, mem_filter, mem_range]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.1 h).1
  have hlt : ∀ r j, g r j < 3 * n := fun r j =>
    mem_range.1 (mem_filter.1 ((S r).orderEmbOfFin_mem (hS r) j)).1
  have hdis : ∀ r r' j j', g r j = g r' j' → r = r' := by
    intro r r' j j' h
    have a := (hg r _).2 ⟨j, rfl⟩
    have a' := (hg r' _).2 ⟨j', rfl⟩
    rw [h, a'] at a
    exact (Option.some.inj a).symm
  let f : Row × Fin n → Fin (3 * n) := fun p => ⟨g p.1 p.2, hlt p.1 p.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h' : g r j = g r' j' := congrArg Fin.val h
    obtain rfl := hdis _ _ _ _ h'
    rw [(hmono r).injective h']
  have hcard : Fintype.card (Row × Fin n) = Fintype.card (Fin (3 * n)) := by
    have : Fintype.card Row = 3 := rfl
    simp [this]
  have hbij := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  have hc := fun r m => count_take_of_enum (hmono r) (hg r) m
  let t : SYT n :=
    { T := Equiv.ofBijective f hbij
      row_lt := fun r i j h => hmono r h
      col_one_two := fun j => lt_of_counts (hmono one) (hmono two)
        (fun j h => by cases hdis _ _ _ _ h)
        (fun m => by rw [← hc, ← hc]; exact (h4 _ (List.take_prefix m w)).1) j
      col_two_three := fun j => lt_of_counts (hmono two) (hmono three)
        (fun j h => by cases hdis _ _ _ _ h)
        (fun m => by rw [← hc, ← hc]; exact (h4 _ (List.take_prefix m w)).2) j }
  refine ⟨t, List.ext_getElem? fun i => ?_⟩
  have key : ∀ r, t.word[i]? = some r ↔ w[i]? = some r := fun r => by
    rw [t.word_get, hg]; rfl
  cases h : w[i]? with
  | some r => exact (key r).2 h
  | none =>
    cases h' : t.word[i]? with
    | none => rfl
    | some r => rw [(key r).1 h'] at h; cases h

/-- Tableaux correspond to ballot words. -/
noncomputable def SYT.equiv (n : ℕ) : SYT n ≃ Tab n :=
  Equiv.ofBijective (fun t => ⟨t.word, t.word_isBallot⟩)
    ⟨fun _ _ h => SYT.word_injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, ht⟩ := SYT.word_surjective w.2
      exact ⟨t, Subtype.ext ht⟩⟩

theorem SYT.pairs_eq {n : ℕ} (r s : Row) (t : SYT n) : t.pairs r s = b r s (SYT.equiv n t) := by
  have : b r s (SYT.equiv n t) = adj r s t.word := rfl
  rw [this, adj_eq_card, SYT.pairs]
  have hl : t.word.length = 3 * n := by simp [SYT.word]
  rw [hl]
  congr 1
  ext i
  simp only [mem_filter, t.word_get]

/-- Transport of an involution from words to tableaux. -/
theorem SYT.transport {n : ℕ} {f : Tab n → Tab n} (hf : Function.Involutive f) :
    ∃ g : SYT n → SYT n, Function.Involutive g ∧
      ∀ t, SYT.equiv n (g t) = f (SYT.equiv n t) :=
  ⟨fun t => (SYT.equiv n).symm (f (SYT.equiv n t)), fun t => by simp [hf (SYT.equiv n t)],
    fun t => by simp⟩

/-- **Elizalde's Conjecture 6.9, the involution `α`.** -/
theorem conjecture_6_9_alpha {n : ℕ} (hn : 0 < n) :
    ∃ α : SYT n → SYT n, Function.Involutive α ∧ ∀ t,
      (α t).pairs one one = t.pairs two one ∧ (α t).pairs two one = t.pairs one one ∧
      (α t).pairs one two = t.pairs two three ∧ (α t).pairs two three = t.pairs one two ∧
      (α t).pairs one three = t.pairs two two ∧ (α t).pairs two two = t.pairs one three ∧
      (α t).pairs three two = t.pairs three three ∧
      (α t).pairs three three = t.pairs three two ∧
      (α t).pairs three one = t.pairs three one := by
  obtain ⟨f, hf, h⟩ := exists_alpha hn
  obtain ⟨g, hg, hg'⟩ := SYT.transport hf
  refine ⟨g, hg, fun t => ?_⟩
  simp only [SYT.pairs_eq, hg']
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h (SYT.equiv n t)
  exact ⟨a1, a4, a2, a6, a3, a5, a8, a9, a7⟩

/-- **Elizalde's Conjecture 6.9, the involution `δ`.** -/
theorem conjecture_6_9_delta {n : ℕ} (hn : 0 < n) :
    ∃ δ : SYT n → SYT n, Function.Involutive δ ∧ ∀ t,
      (δ t).pairs two one + 1 = t.pairs two three ∧
      (δ t).pairs two three = t.pairs two one + 1 ∧
      (δ t).pairs one two = t.pairs one two ∧ (δ t).pairs two two = t.pairs two two ∧
      (δ t).pairs three two = t.pairs three two := by
  obtain ⟨f, hf, h⟩ := exists_delta hn
  obtain ⟨g, hg, hg'⟩ := SYT.transport hf
  refine ⟨g, hg, fun t => ?_⟩
  simp only [SYT.pairs_eq, hg']
  exact h (SYT.equiv n t)

/-- **Conjecture 6.7 (Sulanke), first statistic**: `st₁ + 2` and the number of descents are
equidistributed. -/
theorem conjecture_6_7_st1 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.card {t : SYT n // t.pairs one two + t.pairs two two + t.pairs two three = k} =
      Nat.card {t : SYT n // t.des = k} := by
  have h := st1_equidistributed hn k
  refine Eq.trans (Nat.card_congr ((SYT.equiv n).subtypeEquiv fun t => ?_)) (h.trans
    (Nat.card_congr ((SYT.equiv n).subtypeEquiv fun t => ?_)).symm)
  · simp only [SYT.pairs_eq]
  · simp only [SYT.des, SYT.pairs_eq, des]

/-- **Conjecture 6.7 (Sulanke), second statistic** (Elizalde, Proposition 6.8). -/
theorem conjecture_6_7_st2 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.card {t : SYT n //
      t.pairs one one + t.pairs one three + t.pairs two three + 1 = k} =
      Nat.card {t : SYT n // t.des = k} := by
  have h := st2_equidistributed hn k
  refine Eq.trans (Nat.card_congr ((SYT.equiv n).subtypeEquiv fun t => ?_)) (h.trans
    (Nat.card_congr ((SYT.equiv n).subtypeEquiv fun t => ?_)).symm)
  · simp only [SYT.pairs_eq]
  · simp only [SYT.des, SYT.pairs_eq, des]

end ThreeRow
