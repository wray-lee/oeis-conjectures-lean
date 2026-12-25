import Proofs.ShMain

/-!
# The number of sortable permutations

The runs in normal form are counted by a linear recurrence of order five, so the generating function
is `(1 - 3 x ^ 2) / (1 - x - 4 x ^ 2 + 3 x ^ 3 + x ^ 4 - 2 x ^ 5)`.
-/

namespace ShQ

/-- Pairs of a nonempty tail of a block and a run in normal form. -/
def Pre (n : ℕ) : Set (List ℕ × List (List ℕ)) :=
  {x | x.1 ≠ [] ∧ (∀ e ∈ x.1, e ≤ 2) ∧ x.1.getLast? ≠ some 2 ∧ (∀ u ∈ x.2, Good u) ∧
    2 * x.1.length + tot x.2 = n}

/-- Adding an entry to a tail. -/
def ce (e : ℕ) (x : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) := (e :: x.1, x.2)

/-- Closing a block. -/
def cb (e : ℕ) (x : List ℕ × List (List ℕ)) : List (List ℕ) := (e :: x.1) :: x.2

/-- A run with an empty tail. -/
def c0 (r : List (List ℕ)) : List ℕ × List (List ℕ) := ([], r)

lemma ce_inj (e : ℕ) : Function.Injective (ce e) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa [ce] using h

lemma cb_inj (e : ℕ) : Function.Injective (cb e) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa [cb] using h

lemma c0_inj : Function.Injective c0 := by
  intro a b h; simpa [c0] using h

lemma last_cons {e : ℕ} {s : List ℕ} (hs : s ≠ []) : (e :: s).getLast? = s.getLast? := by
  rcases s with _ | ⟨a, s⟩
  · exact (hs rfl).elim
  · rw [List.getLast?_cons_cons]

lemma runs_eq (n : ℕ) : Runs (n + 3) = ((List.cons [] '' Runs (n + 2)) ∪
    (cb 1 '' (c0 '' Runs (n + 1)))) ∪ ((cb 1 '' Pre (n + 1)) ∪ (cb 2 '' Pre n)) := by
  ext r
  constructor
  · rintro ⟨g, h⟩
    rcases r with _ | ⟨t, r⟩
    · simp [tot] at h
    have gt := g t (by simp)
    have gr : ∀ u ∈ r, Good u := fun u hu => g u (by simp [hu])
    simp only [tot] at h
    rcases Good.kind gt with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
    · exact Or.inl (Or.inl ⟨r, ⟨gr, by simp only [size] at h; omega⟩, rfl⟩)
    · simp only [size] at h
      by_cases hs : s = []
      · subst hs
        exact Or.inl (Or.inr ⟨_, ⟨r, ⟨gr, by simp at h; omega⟩, rfl⟩, rfl⟩)
      · refine Or.inr (Or.inl ⟨(s, r), ⟨hs, fun e he => gt.1 e (by simp [he]), ?_, gr, ?_⟩, rfl⟩)
        · have := gt.2.2
          rwa [last_cons hs] at this
        · dsimp only; omega
    · simp only [size] at h
      have hs' : s ≠ [] := by rintro rfl; simp at hs
      refine Or.inr (Or.inr ⟨(s, r), ⟨hs', fun e he => gt.1 e (by simp [he]), ?_, gr, ?_⟩, rfl⟩)
      · have := gt.2.2
        rwa [last_cons hs'] at this
      · dsimp only; omega
  · have add : ∀ (t : List ℕ) (r : List (List ℕ)), Good t → (∀ u ∈ r, Good u) →
        tot r + size t = n + 3 → t :: r ∈ Runs (n + 3) := by
      intro t r g gr h
      refine ⟨fun u hu => ?_, h⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact g
      · exact gr u hu
    rintro ((⟨r, ⟨g, h⟩, rfl⟩ | ⟨_, ⟨r, ⟨g, h⟩, rfl⟩, rfl⟩) |
      (⟨⟨s, r⟩, ⟨h1, h2, h3, h4, h5⟩, rfl⟩ | ⟨⟨s, r⟩, ⟨h1, h2, h3, h4, h5⟩, rfl⟩))
    · exact add _ _ ⟨by simp, by simp, by simp⟩ g (by simp only [size]; omega)
    · exact add _ _ ⟨by simp [c0], by simp, by simp [c0]⟩ g (by simp only [size, c0]; simp; omega)
    · dsimp only at *
      refine add _ _ ⟨?_, by simp, by rwa [last_cons h1]⟩ h4 (by simp only [size]; omega)
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · omega
      · exact h2 e he
    · dsimp only at *
      refine add _ _ ⟨?_, by simp, by rwa [last_cons h1]⟩ h4 (by simp only [size]; omega)
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · omega
      · exact h2 e he

lemma pre_eq (n : ℕ) : Pre (n + 2) = ((ce 0 '' (c0 '' Runs n)) ∪ (ce 1 '' (c0 '' Runs n))) ∪
    ((ce 0 '' Pre n) ∪ ((ce 1 '' Pre n) ∪ (ce 2 '' Pre n))) := by
  ext ⟨t, r⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *
    rcases t with _ | ⟨e, s⟩
    · exact (h1 rfl).elim
    have he := h2 e (by simp)
    simp only [List.length_cons] at h5
    by_cases hs : s = []
    · subst hs
      have hr : r ∈ Runs n := ⟨h4, by simp at h5; omega⟩
      have he' : e ≠ 2 := by simpa using h3
      have : e = 0 ∨ e = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl (Or.inl ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · have hp : (s, r) ∈ Pre n :=
        ⟨hs, fun x hx => h2 x (by simp [hx]), by rwa [last_cons hs] at h3, h4, by dsimp only; omega⟩
      have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, hp, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, hp, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, hp, rfl⟩))
  · have one : ∀ e ≤ 1, ∀ r ∈ Runs n, ce e (c0 r) ∈ Pre (n + 2) := by
      rintro e he r ⟨g, h⟩
      refine ⟨by simp [ce], ?_, ?_, g, by simp only [ce, c0, List.length_cons, List.length_nil]; omega⟩
      · intro x hx
        simp only [ce, c0, List.mem_singleton] at hx
        omega
      · simp only [ce, c0, List.getLast?_singleton, ne_eq, Option.some.injEq]; omega
    have two : ∀ e ≤ 2, ∀ x ∈ Pre n, ce e x ∈ Pre (n + 2) := by
      rintro e he ⟨s, r⟩ ⟨h1, h2, h3, h4, h5⟩
      dsimp only at *
      refine ⟨by simp [ce], ?_, by simpa only [ce, last_cons h1] using h3, h4,
        by simp only [ce, List.length_cons]; omega⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact he
      · exact h2 x hx
    rintro ((⟨_, ⟨r, h, rfl⟩, h'⟩ | ⟨_, ⟨r, h, rfl⟩, h'⟩) | (⟨x, h, h'⟩ | (⟨x, h, h'⟩ | ⟨x, h, h'⟩)))
    · exact h' ▸ one 0 (by omega) r h
    · exact h' ▸ one 1 le_rfl r h
    · exact h' ▸ two 0 (by omega) x h
    · exact h' ▸ two 1 (by omega) x h
    · exact h' ▸ two 2 le_rfl x h

lemma tot_eq_zero {r : List (List ℕ)} (h : tot r = 0) : r = [] := by
  rcases r with _ | ⟨t, r⟩
  · rfl
  · have := size_pos t
    simp only [tot] at h
    omega

lemma runs_zero : Runs 0 = {[]} := by
  ext r
  constructor
  · rintro ⟨-, h⟩; exact tot_eq_zero h
  · rintro rfl; exact ⟨by simp, rfl⟩

lemma runs_one : Runs 1 = {[[]]} := by
  ext r
  constructor
  · rintro ⟨g, h⟩
    rcases r with _ | ⟨t, r⟩
    · simp [tot] at h
    simp only [tot] at h
    rcases Good.kind (g t (by simp)) with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
    · simp only [size] at h
      rw [tot_eq_zero (r := r) (by omega)]; rfl
    · simp only [size] at h; omega
    · simp only [size] at h; omega
  · rintro rfl; exact ⟨by simp [Good], rfl⟩

lemma runs_two : Runs 2 = {[[], []], [[1]]} := by
  ext r
  constructor
  · rintro ⟨g, h⟩
    rcases r with _ | ⟨t, r⟩
    · simp [tot] at h
    simp only [tot] at h
    rcases Good.kind (g t (by simp)) with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
    · have : r ∈ Runs 1 := ⟨fun u hu => g u (by simp [hu]), by simp only [size] at h; omega⟩
      rw [runs_one] at this
      rw [Set.mem_singleton_iff.1 this]
      exact Or.inl rfl
    · simp only [size] at h
      rw [tot_eq_zero (r := r) (by omega), List.length_eq_zero_iff.1 (show s.length = 0 by omega)]
      exact Or.inr rfl
    · simp only [size] at h; omega
  · rintro (rfl | rfl)
    · exact ⟨by simp [Good], rfl⟩
    · exact ⟨by simp [Good], rfl⟩

lemma pre_small {n : ℕ} (h : n < 2) : Pre n = ∅ := by
  ext ⟨t, r⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, -, -, -, h5⟩
  dsimp only at *
  have := List.length_pos_iff.2 h1
  omega

lemma fin_all (n : ℕ) : (Runs n).Finite ∧ (Pre n).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    constructor
    · match n, ih with
      | 0, _ => rw [runs_zero]; exact Set.finite_singleton _
      | 1, _ => rw [runs_one]; exact Set.finite_singleton _
      | 2, _ => rw [runs_two]; exact (Set.finite_singleton _).insert _
      | n + 3, ih =>
        rw [runs_eq]
        exact (((ih _ (by omega)).1.image _).union (((ih _ (by omega)).1.image _).image _)).union
          (((ih _ (by omega)).2.image _).union ((ih _ (by omega)).2.image _))
    · match n, ih with
      | 0, _ => rw [pre_small (by omega)]; exact Set.finite_empty
      | 1, _ => rw [pre_small (by omega)]; exact Set.finite_empty
      | n + 2, ih =>
        have a := (ih n (by omega)).1
        have b := (ih n (by omega)).2
        rw [pre_eq]
        exact (((a.image _).image _).union ((a.image _).image _)).union
          ((b.image _).union ((b.image _).union (b.image _)))

lemma nc_im {α β : Type*} {f : α → β} (hf : Function.Injective f) (s : Set α) :
    (f '' s).ncard = s.ncard := by
  rw [Set.ncard, Set.ncard, hf.encard_image]

lemma card_runs (n : ℕ) : (Runs (n + 3)).ncard =
    (Runs (n + 2)).ncard + (Runs (n + 1)).ncard + ((Pre (n + 1)).ncard + (Pre n).ncard) := by
  have a := (fin_all (n + 2)).1
  have b := (fin_all (n + 1)).1
  have c := (fin_all (n + 1)).2
  have d := (fin_all n).2
  rw [runs_eq, Set.ncard_union_eq ?_ ((a.image _).union ((b.image _).image _))
      ((c.image _).union (d.image _)),
    Set.ncard_union_eq ?_ (a.image _) ((b.image _).image _),
    Set.ncard_union_eq ?_ (c.image _) (d.image _),
    nc_im (fun _ _ h => (List.cons.inj h).2), nc_im (cb_inj 1), nc_im c0_inj, nc_im (cb_inj 1),
    nc_im (cb_inj 2)]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    simp [cb] at h
  · rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    simp [cb] at h
  · rw [Set.disjoint_left]
    rintro _ (⟨x, -, rfl⟩ | ⟨_, ⟨x, -, rfl⟩, rfl⟩) (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · simp [cb] at h
    · simp [cb] at h
    · simp only [cb, c0, List.cons.injEq, true_and] at h
      exact hy.1 h.1
    · simp [cb, c0] at h

lemma card_pre (n : ℕ) : (Pre (n + 2)).ncard = 2 * (Runs n).ncard + 3 * (Pre n).ncard := by
  have a := (fin_all n).1
  have b := (fin_all n).2
  have dj : ∀ (e e' : ℕ) (s s' : Set (List ℕ × List (List ℕ))), e ≠ e' →
      Disjoint (ce e '' s) (ce e' '' s') := by
    intro e e' s s' h
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h'⟩
    simp only [ce, Prod.mk.injEq, List.cons.injEq] at h'
    exact h h'.1.1.symm
  have dk : ∀ (e e' : ℕ), Disjoint (ce e '' (c0 '' Runs n)) (ce e' '' Pre n) := by
    intro e e'
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ ⟨y, hy, h'⟩
    simp only [ce, c0, Prod.mk.injEq, List.cons.injEq] at h'
    exact hy.1 h'.1.2
  have a' := fun e => (a.image c0).image (ce e)
  have b' := fun e => b.image (ce e)
  rw [pre_eq, Set.ncard_union_eq ?_ ((a' 0).union (a' 1)) ((b' 0).union ((b' 1).union (b' 2))),
    Set.ncard_union_eq (dj 0 1 _ _ (by omega)) (a' 0) (a' 1),
    Set.ncard_union_eq ?_ (b' 0) ((b' 1).union (b' 2)),
    Set.ncard_union_eq (dj 1 2 _ _ (by omega)) (b' 1) (b' 2)]
  · simp only [nc_im (ce_inj _), nc_im c0_inj]
    ring
  · exact Set.disjoint_union_right.2 ⟨dj _ _ _ _ (by omega), dj _ _ _ _ (by omega)⟩
  · exact Set.disjoint_union_left.2
      ⟨Set.disjoint_union_right.2 ⟨dk _ _, Set.disjoint_union_right.2 ⟨dk _ _, dk _ _⟩⟩,
        Set.disjoint_union_right.2 ⟨dk _ _, Set.disjoint_union_right.2 ⟨dk _ _, dk _ _⟩⟩⟩

/-- The recurrence for the number of permutations sorted by the pop shuffle queue of the
in-shuffle. -/
theorem card_rec (n : ℕ) :
    (SortSet inShuffle (n + 5)).ncard + 3 * (SortSet inShuffle (n + 2)).ncard +
        (SortSet inShuffle (n + 1)).ncard =
      (SortSet inShuffle (n + 4)).ncard + 4 * (SortSet inShuffle (n + 3)).ncard +
        2 * (SortSet inShuffle n).ncard := by
  simp only [ncard_sortSet inPos_meth lastEq_in fits_in]
  have h1 := card_runs (n + 2)
  have h2 := card_runs n
  have h3 := card_pre (n + 1)
  have h4 := card_pre n
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
  omega

/-- The first values. -/
theorem card_init : (SortSet inShuffle 0).ncard = 1 ∧ (SortSet inShuffle 1).ncard = 1 ∧
    (SortSet inShuffle 2).ncard = 2 ∧ (SortSet inShuffle 3).ncard = 3 ∧
    (SortSet inShuffle 4).ncard = 7 := by
  simp only [ncard_sortSet inPos_meth lastEq_in fits_in]
  have r0 : (Runs 0).ncard = 1 := by rw [runs_zero, Set.ncard_singleton]
  have r1 : (Runs 1).ncard = 1 := by rw [runs_one, Set.ncard_singleton]
  have r2 : (Runs 2).ncard = 2 := by rw [runs_two, Set.ncard_pair (by simp)]
  have p0 : (Pre 0).ncard = 0 := by rw [pre_small (by omega), Set.ncard_empty]
  have p1 : (Pre 1).ncard = 0 := by rw [pre_small (by omega), Set.ncard_empty]
  have h3 := card_runs 0
  have h4 := card_runs 1
  have q2 := card_pre 0
  simp only [Nat.zero_add, Nat.reduceAdd] at h3 h4 q2
  omega

end ShQ
