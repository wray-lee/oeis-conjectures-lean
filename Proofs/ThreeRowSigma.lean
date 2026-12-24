import Proofs.ThreeRowDefs

/-!
# A Narayana-type involution on three-row ballot words

A ballot word is encoded by its letters `two` and `three`.  Each of them carries a mark
telling whether it is preceded by `one`, and the `(i+1)`-st `two` also carries the bit
telling whether the `i`-th `one` ends its run.  Exchanging and negating the two bits at
every `two` exchanges the statistics `adj one one` and `adj one two - 1`.
-/

namespace ThreeRow

open Row

/-- An encoded letter `two` (with two bits) or `three` (with its mark). -/
inductive Item
  | D (m a : Bool)
  | T (m : Bool)

open Item

/-- The mark of an item. -/
def mk : Item → Bool
  | D m _ => m
  | T m => m

/-- Reading relation.  `R q l d w Z`: from the state with queue `q`, previous letter `l`
and excess `d` of twos over threes, the word `w` is encoded by `Z`. -/
inductive R : List Bool → Row → ℕ → List Row → List Item → Prop
  | nil {q l} : l ≠ one → q = [true] → R q l 0 [] []
  | oo {q q' d w Z} : q' = q ++ [false] → R q' one d w Z → R q one d (one :: w) Z
  | xo {q l d w Z} : l ≠ one → true ∈ q → R q one d w Z → R q l d (one :: w) Z
  | o2 {q q' a d w Z} : q ++ [true] = a :: q' → R q' two (d + 1) w Z →
      R q one d (two :: w) (D true a :: Z)
  | x2 {q q' l a d w Z} : l ≠ one → q = a :: q' → R q' two (d + 1) w Z →
      R q l d (two :: w) (D false a :: Z)
  | o3 {q q' d w Z} : q' = q ++ [true] → R q' three d w Z →
      R q one (d + 1) (three :: w) (T true :: Z)
  | x3 {q l d w Z} : l ≠ one → R q three d w Z → R q l (d + 1) (three :: w) (T false :: Z)

/-- The run bits stored in an encoding. -/
def bits : List Item → List Bool
  | [] => []
  | D _ a :: Z => a :: bits Z
  | T _ :: Z => bits Z

/-- The number of marked items. -/
def marks : List Item → ℕ
  | [] => 0
  | i :: Z => (if mk i then 1 else 0) + marks Z

/-- Every suffix has at least as many run ends as marks. -/
def Valid : List Item → Prop
  | [] => True
  | i :: Z => marks (i :: Z) ≤ (bits (i :: Z)).count true ∧ Valid Z

/-- The ballot condition between twos and threes. -/
def GoodD : ℕ → List Item → Prop
  | d, [] => d = 0
  | d, D _ _ :: Z => GoodD (d + 1) Z
  | d, T _ :: Z => ∃ d', d = d' + 1 ∧ GoodD d' Z

theorem R.head_marked {q l d w Z} (h : R q l d w Z) (hl : l = one) :
    ∃ i Z', Z = i :: Z' ∧ mk i = true := by
  induction h with
  | nil h => exact absurd hl h
  | oo _ _ ih => exact ih rfl
  | xo h => exact absurd hl h
  | o2 => exact ⟨_, _, rfl, rfl⟩
  | x2 h => exact absurd hl h
  | o3 => exact ⟨_, _, rfl, rfl⟩
  | x3 h => exact absurd hl h

theorem R.unique_right {q l d w Z} (h : R q l d w Z) : ∀ {Z'}, R q l d w Z' → Z = Z' := by
  induction h with
  | nil h _ => intro Z' h'; cases h'; rfl
  | oo e _ ih =>
    intro Z' h'
    cases h' with
    | oo e' h' => subst e e'; exact ih h'
    | xo h => exact absurd rfl h
  | xo h _ _ ih =>
    intro Z' h'
    cases h' with
    | oo => exact absurd rfl h
    | xo _ _ h' => exact ih h'
  | o2 e _ ih =>
    intro Z' h'
    cases h' with
    | o2 e' h' =>
      rw [e] at e'; simp at e'
      obtain ⟨rfl, rfl⟩ := e'
      rw [ih h']
    | x2 h => exact absurd rfl h
  | x2 h e _ ih =>
    intro Z' h'
    cases h' with
    | o2 => exact absurd rfl h
    | x2 _ e' h' =>
      rw [e] at e'; simp at e'
      obtain ⟨rfl, rfl⟩ := e'
      rw [ih h']
  | o3 e _ ih =>
    intro Z' h'
    cases h' with
    | o3 e' h' => subst e e'; rw [ih h']
    | x3 h => exact absurd rfl h
  | x3 h _ ih =>
    intro Z' h'
    cases h' with
    | o3 => exact absurd rfl h
    | x3 _ h' => rw [ih h']

/-- The queue followed by the bits still to come is the list of stored bits. -/
theorem R.stream {q l d w Z} (h : R q l d w Z) :
    ∃ P, q ++ P = bits Z ++ [true] ∧ P.count true = marks Z := by
  induction h with
  | nil _ h => exact ⟨[], by simp [h, bits], by simp [marks]⟩
  | oo e _ ih =>
    obtain ⟨P, h1, h2⟩ := ih
    exact ⟨false :: P, by rw [← h1, e]; simp, by simpa using h2⟩
  | xo _ _ _ ih => exact ih
  | @o2 q q' a d w Z e _ ih =>
    obtain ⟨P, h1, h2⟩ := ih
    refine ⟨true :: P, ?_, by simp [marks, mk, h2]; omega⟩
    have : q ++ true :: P = (q ++ [true]) ++ P := by simp
    rw [this, e]; simp [bits, h1]
  | x2 _ e _ ih =>
    obtain ⟨P, h1, h2⟩ := ih
    exact ⟨P, by simp [e, bits, h1], by simp [marks, mk, h2]⟩
  | o3 e _ ih =>
    obtain ⟨P, h1, h2⟩ := ih
    exact ⟨true :: P, by simp [bits, ← h1, e], by simp [marks, mk, h2]; omega⟩
  | x3 _ _ ih =>
    obtain ⟨P, h1, h2⟩ := ih
    exact ⟨P, by simp [bits, h1], by simp [marks, mk, h2]⟩

theorem R.clash {q : List Bool} {l d w Z l' d' w' Z' q'} (h : R (q ++ [false]) l d w Z)
    (h' : R q' l' d' w' Z') {b : List Bool} (e : q ++ [true] = b ++ q')
    (hb : bits Z = b ++ bits Z') : False := by
  obtain ⟨P, h1, -⟩ := h.stream
  obtain ⟨P', h2, -⟩ := h'.stream
  have h3 : q ++ ([false] ++ P) = q ++ ([true] ++ P') := by
    rw [← List.append_assoc, h1, hb, List.append_assoc, ← h2, ← List.append_assoc, ← e,
      List.append_assoc]
  simp at h3

theorem R.unique_left {q l d w Z} (h : R q l d w Z) : ∀ {w'}, R q l d w' Z → w = w' := by
  induction h with
  | nil h _ =>
    intro w' h'
    cases h' with
    | nil => rfl
    | oo => exact absurd rfl h
    | xo _ _ h' => obtain ⟨_, _, h, -⟩ := h'.head_marked rfl; cases h
  | oo e h ih =>
    intro w' h'
    subst e
    cases h' with
    | nil hx => exact absurd rfl hx
    | oo e' h' => subst e'; rw [ih h']
    | xo hx => exact absurd rfl hx
    | @o2 _ _ a _ _ _ e' h' => exact (h.clash h' (b := [a]) e' rfl).elim
    | x2 hx => exact absurd rfl hx
    | o3 e' h' => exact (h.clash h' (b := []) e'.symm rfl).elim
    | x3 hx => exact absurd rfl hx
  | xo hl _ h ih =>
    intro w' h'
    obtain ⟨_, _, e1, e2⟩ := h.head_marked rfl
    cases h' with
    | nil => cases e1
    | oo => exact absurd rfl hl
    | xo _ _ h' => rw [ih h']
    | o2 => exact absurd rfl hl
    | x2 => cases e1; cases e2
    | o3 => exact absurd rfl hl
    | x3 => cases e1; cases e2
  | o2 e h ih =>
    intro w' h'
    cases h' with
    | @oo _ _ _ _ _ e' h' => subst e'; exact (h'.clash h (b := [_]) e rfl).elim
    | xo hx => exact absurd rfl hx
    | o2 e' h' =>
      rw [e] at e'; simp at e'
      subst e'
      rw [ih h']
  | x2 hl e h ih =>
    intro w' h'
    cases h' with
    | oo => exact absurd rfl hl
    | xo _ _ h' => obtain ⟨_, _, e1, e2⟩ := h'.head_marked rfl; cases e1; cases e2
    | x2 _ e' h' =>
      rw [e] at e'; simp at e'
      subst e'
      rw [ih h']
  | o3 e h ih =>
    intro w' h'
    cases h' with
    | oo e' h' => subst e'; exact (h'.clash h (b := []) e.symm rfl).elim
    | xo hx => exact absurd rfl hx
    | o3 e' h' => subst e e'; rw [ih h']
  | x3 hl h ih =>
    intro w' h'
    cases h' with
    | oo => exact absurd rfl hl
    | xo _ _ h' => obtain ⟨_, _, e1, e2⟩ := h'.head_marked rfl; cases e1; cases e2
    | x3 _ h' => rw [ih h']

theorem R.goodD {q l d w Z} (h : R q l d w Z) : GoodD d Z := by
  induction h with
  | nil => rfl
  | oo _ _ ih => exact ih
  | xo _ _ _ ih => exact ih
  | o2 _ _ ih => exact ih
  | x2 _ _ _ ih => exact ih
  | o3 _ _ ih => exact ⟨_, rfl, ih⟩
  | x3 _ _ ih => exact ⟨_, rfl, ih⟩

/-- Outside a run of ones the queue contains a run end. -/
theorem R.true_mem {q l d w Z} (h : R q l d w Z) (hl : l ≠ one) : true ∈ q := by
  induction h with
  | nil _ h => simp [h]
  | oo => exact absurd rfl hl
  | xo _ h => exact h
  | o2 => exact absurd rfl hl
  | x2 _ e _ ih => rw [e]; exact List.mem_cons_of_mem _ (ih (by decide))
  | o3 => exact absurd rfl hl
  | x3 _ _ ih => exact ih (by decide)

theorem R.valid {q l d w Z} (h : R q l d w Z) :
    (l ≠ one → Valid Z) ∧ (l = one → Valid Z.tail) := by
  have key : ∀ {q l d w Z}, R q l d w Z → l ≠ one → marks Z ≤ (bits Z).count true := by
    intro q l d w Z h hl
    have h1 := List.count_pos_iff.2 (h.true_mem hl)
    obtain ⟨P, h2, h3⟩ := h.stream
    have := congrArg (List.count true) h2
    simp at this
    omega
  induction h with
  | nil h => exact ⟨fun _ => trivial, fun h' => absurd h' h⟩
  | oo _ _ ih => exact ⟨fun h => absurd rfl h, fun _ => ih.2 rfl⟩
  | xo hl hq h ih =>
    refine ⟨fun _ => ?_, fun h' => absurd h' hl⟩
    obtain ⟨i, Z', rfl, -⟩ := h.head_marked rfl
    exact ⟨key (R.xo hl hq h) hl, ih.2 rfl⟩
  | o2 _ _ ih => exact ⟨fun h => absurd rfl h, fun _ => ih.1 (by decide)⟩
  | x2 hl e h ih =>
    exact ⟨fun _ => ⟨key (R.x2 hl e h) hl, ih.1 (by decide)⟩, fun h' => absurd h' hl⟩
  | o3 _ _ ih => exact ⟨fun h => absurd rfl h, fun _ => ih.1 (by decide)⟩
  | x3 hl h ih =>
    exact ⟨fun _ => ⟨key (R.x3 hl h) hl, ih.1 (by decide)⟩, fun h' => absurd h' hl⟩

/-- Decoding inside a run of ones, given the decoding of the remaining items. -/
theorem decode_run {i : Item} {Z : List Item} (hi : mk i = true)
    (ih : ∀ q P l d, l ≠ one → Valid Z → GoodD d Z → q ++ P = bits Z ++ [true] →
      P.count true = marks Z → ∃ w, R q l d w Z) (hv : Valid Z) (P : List Bool) :
    ∀ q d, GoodD d (i :: Z) → q ++ P = bits (i :: Z) ++ [true] →
      P.count true = marks (i :: Z) → ∃ w, R q one d w (i :: Z) := by
  induction P with
  | nil => intro q d _ _ h; simp [marks, hi] at h; omega
  | cons b P ihP =>
    intro q d hd hq hP
    cases b with
    | false =>
      obtain ⟨w, hw⟩ := ihP (q ++ [false]) d hd (by simpa using hq) (by simpa using hP)
      exact ⟨_, R.oo rfl hw⟩
    | true =>
      have hP' : P.count true = marks Z := by simp [marks, hi] at hP; omega
      cases i with
      | D m a =>
        cases hi
        have e : q ++ [true] ++ P = a :: (bits Z ++ [true]) := by simpa [bits] using hq
        obtain ⟨q', hq'⟩ : ∃ q', q ++ [true] = a :: q' := by
          cases q with
          | nil => simp at e; exact ⟨[], by simp [e.1]⟩
          | cons b q => simp at e; exact ⟨q ++ [true], by simp [e.1]⟩
        rw [hq'] at e
        obtain ⟨w, hw⟩ := ih q' P two (d + 1) (by decide) hv hd (by simpa using e) hP'
        exact ⟨_, R.o2 hq' hw⟩
      | T m =>
        cases hi
        obtain ⟨d', rfl, hd⟩ := hd
        obtain ⟨w, hw⟩ := ih (q ++ [true]) P three d' (by decide) hv hd
          (by simpa [bits] using hq) hP'
        exact ⟨_, R.o3 rfl hw⟩

theorem decode (Z : List Item) : ∀ q P l d, l ≠ one → Valid Z → GoodD d Z →
    q ++ P = bits Z ++ [true] → P.count true = marks Z → ∃ w, R q l d w Z := by
  induction Z with
  | nil =>
    intro q P l d hl _ hd hq hP
    cases hd
    have hc := congrArg (List.count true) hq
    simp [bits, marks] at hq hP hc
    cases P with
    | nil => exact ⟨[], R.nil hl (by simpa using hq)⟩
    | cons b P =>
      cases q with
      | nil => simp at hq; simp [hq] at hP
      | cons c q => simp at hq
  | cons i Z ih =>
    intro q P l d hl hv hd hq hP
    have hmem : true ∈ q := by
      have hc := congrArg (List.count true) hq
      have := hv.1
      simp at hc
      exact List.count_pos_iff.1 (by omega)
    by_cases hi : mk i = true
    · obtain ⟨w, hw⟩ := decode_run hi ih hv.2 P q d hd hq hP
      exact ⟨_, R.xo hl hmem hw⟩
    · cases i with
      | D m a =>
        cases m with
        | true => exact absurd rfl hi
        | false =>
          cases q with
          | nil => simp at hmem
          | cons b q =>
            simp [bits] at hq
            obtain ⟨rfl, hq⟩ := hq
            obtain ⟨w, hw⟩ := ih q P two (d + 1) (by decide) hv.2 hd hq
              (by simpa [marks, mk] using hP)
            exact ⟨_, R.x2 hl rfl hw⟩
      | T m =>
        cases m with
        | true => exact absurd rfl hi
        | false =>
          obtain ⟨d', rfl, hd⟩ := hd
          obtain ⟨w, hw⟩ := ih q P three d' (by decide) hv.2 hd (by simpa [bits] using hq)
            (by simpa [marks, mk] using hP)
          exact ⟨_, R.x3 hl hw⟩

/-! ### Ballot words and the relation -/

theorem R.bal {q l d w Z} (h : R q l d w Z) :
    ∀ e, q.length = e + (if l = one then 0 else 1) → Bal e d w := by
  induction h with
  | nil hl h => intro e he; simp [h, hl] at he; exact ⟨he, rfl⟩
  | oo e _ ih => intro k hk; exact ih (k + 1) (by simpa [e] using hk)
  | xo hl _ _ ih => intro k hk; exact ih (k + 1) (by simpa [hl] using hk)
  | o2 e h ih =>
    intro k hk
    have e' := congrArg List.length e
    have := List.length_pos_of_mem (h.true_mem (by decide))
    simp at e' hk
    exact ⟨k - 1, by omega, ih _ (by simp; omega)⟩
  | x2 hl e h ih =>
    intro k hk
    have := List.length_pos_of_mem (h.true_mem (by decide))
    simp [e, hl] at hk
    exact ⟨k - 1, by omega, ih _ (by simp; omega)⟩
  | o3 e _ ih => intro k hk; exact ⟨_, rfl, ih k (by simpa [e] using hk)⟩
  | x3 hl _ ih => intro k hk; exact ⟨_, rfl, ih k (by simpa [hl] using hk)⟩

theorem encode (w : List Row) : ∀ q l d e, Bal e d w →
    q.length = e + (if l = one then 0 else 1) → (l ≠ one → ∃ q0, q = q0 ++ [true]) →
    (l = one → w ≠ []) → ∃ Z, R q l d w Z := by
  induction w with
  | nil =>
    intro q l d e h hq hl hw
    obtain ⟨rfl, rfl⟩ := h
    have hl' : l ≠ one := fun h => hw h rfl
    obtain ⟨q0, rfl⟩ := hl hl'
    simp [hl'] at hq
    exact ⟨[], R.nil hl' (by simp [hq])⟩
  | cons x w ih =>
    intro q l d e h hq hl _
    cases x with
    | one =>
      have hne : w ≠ [] := by rintro rfl; have := h.1; omega
      by_cases hl' : l = one
      · subst hl'
        obtain ⟨Z, hZ⟩ := ih (q ++ [false]) one d (e + 1) h (by simpa using hq)
          (fun h => absurd rfl h) (fun _ => hne)
        exact ⟨Z, R.oo rfl hZ⟩
      · obtain ⟨Z, hZ⟩ := ih q one d (e + 1) h (by simpa [hl'] using hq)
          (fun h => absurd rfl h) (fun _ => hne)
        obtain ⟨q0, rfl⟩ := hl hl'
        exact ⟨Z, R.xo hl' (by simp) hZ⟩
    | two =>
      obtain ⟨e', rfl, h⟩ := h
      by_cases hl' : l = one
      · subst hl'
        cases q with
        | nil => simp at hq
        | cons a q =>
          obtain ⟨Z, hZ⟩ := ih (q ++ [true]) two (d + 1) e' h (by simpa using hq)
            (fun _ => ⟨q, rfl⟩) (fun h => by cases h)
          exact ⟨_, R.o2 rfl hZ⟩
      · obtain ⟨q0, rfl⟩ := hl hl'
        cases q0 with
        | nil => simp [hl'] at hq
        | cons a q =>
          obtain ⟨Z, hZ⟩ := ih (q ++ [true]) two (d + 1) e' h (by simpa [hl'] using hq)
            (fun _ => ⟨q, rfl⟩) (fun h => by cases h)
          exact ⟨_, R.x2 hl' rfl hZ⟩
    | three =>
      obtain ⟨d', rfl, h⟩ := h
      by_cases hl' : l = one
      · subst hl'
        obtain ⟨Z, hZ⟩ := ih (q ++ [true]) three d' e h (by simpa using hq)
          (fun _ => ⟨q, rfl⟩) (fun h => by cases h)
        exact ⟨_, R.o3 rfl hZ⟩
      · obtain ⟨Z, hZ⟩ := ih q three d' e h (by simpa [hl'] using hq)
          (fun _ => hl hl') (fun h => by cases h)
        exact ⟨_, R.x3 hl' hZ⟩

/-! ### Statistics -/

/-- The number of marked twos. -/
def marksD : List Item → ℕ
  | [] => 0
  | D m _ :: Z => (if m then 1 else 0) + marksD Z
  | T _ :: Z => marksD Z

/-- The number of marked threes. -/
def marksT : List Item → ℕ
  | [] => 0
  | D _ _ :: Z => marksT Z
  | T m :: Z => (if m then 1 else 0) + marksT Z

/-- The number of unmarked threes whose predecessor is `r`. -/
def plainT (r : Row) : Row → List Item → ℕ
  | _, [] => 0
  | _, D _ _ :: Z => plainT r two Z
  | l, T m :: Z => (if m = false ∧ l = r then 1 else 0) + plainT r three Z

theorem R.adj_one_one {q l d w Z} (h : R q l d w Z) :
    adj one one (l :: w) + q.count false = (bits Z).count false := by
  induction h with
  | nil _ h => simp [adj, h, bits]
  | oo e _ ih => simp [adj, e] at ih ⊢; omega
  | xo hl _ _ ih => simpa [adj, hl] using ih
  | o2 e _ ih =>
    have := congrArg (List.count false) e
    simp [List.count_cons] at this
    simp [adj, bits, List.count_cons] at ih ⊢; omega
  | x2 hl e _ ih => simp [adj, bits, e, hl, List.count_cons] at ih ⊢; omega
  | o3 e _ ih => simpa [adj, bits, e] using ih
  | x3 hl _ ih => simpa [adj, bits, hl] using ih

theorem R.adj_one_two {q l d w Z} (h : R q l d w Z) : adj one two (l :: w) = marksD Z := by
  induction h with
  | nil => rfl
  | oo _ _ ih => simpa [adj] using ih
  | xo hl _ _ ih => simpa [adj, hl] using ih
  | o2 _ _ ih => simpa [adj, marksD] using ih
  | x2 hl _ _ ih => simpa [adj, marksD, hl] using ih
  | o3 _ _ ih => simpa [adj, marksD] using ih
  | x3 hl _ ih => simpa [adj, marksD, hl] using ih

theorem R.adj_one_three {q l d w Z} (h : R q l d w Z) :
    adj one three (l :: w) = marksT Z := by
  induction h with
  | nil => rfl
  | oo _ _ ih => simpa [adj] using ih
  | xo hl _ _ ih => simpa [adj, hl] using ih
  | o2 _ _ ih => simpa [adj, marksT] using ih
  | x2 hl _ _ ih => simpa [adj, marksT, hl] using ih
  | o3 _ _ ih => simpa [adj, marksT] using ih
  | x3 hl _ ih => simpa [adj, marksT, hl] using ih

theorem R.adj_three {r : Row} (hr : r ≠ one) {q l d w Z} (h : R q l d w Z) :
    adj r three (l :: w) = plainT r l Z := by
  induction h with
  | nil => rfl
  | oo _ _ ih => simpa [adj] using ih
  | xo hl _ h ih =>
    obtain ⟨i, Z', rfl, hi⟩ := h.head_marked rfl
    cases i <;> cases hi <;> simpa [adj, plainT] using ih
  | o2 _ _ ih => simpa [adj, plainT] using ih
  | x2 hl _ _ ih => simpa [adj, plainT, hl] using ih
  | o3 _ _ ih => simpa [adj, plainT, hr.symm] using ih
  | x3 hl _ ih => simp [adj, plainT] at ih ⊢; exact ih

/-! ### The exchange -/

/-- Exchange and negate the two bits at every `two`. -/
def sw : Item → Item
  | D m a => D (!a) (!m)
  | T m => T m

@[simp] theorem sw_sw (i : Item) : sw (sw i) = i := by cases i <;> simp [sw]

theorem sw_map (Z : List Item) : (Z.map sw).map sw = Z := by
  simp [Function.comp_def]

theorem sw_balance (Z : List Item) :
    (bits (Z.map sw)).count true + marks Z = (bits Z).count true + marks (Z.map sw) := by
  induction Z with
  | nil => rfl
  | cons i Z ih =>
    cases i with
    | D m a => cases m <;> cases a <;> simp [sw, bits, marks, mk] <;> omega
    | T m => cases m <;> simp [sw, bits, marks, mk] <;> omega

theorem sw_valid (Z : List Item) (h : Valid Z) : Valid (Z.map sw) := by
  induction Z with
  | nil => trivial
  | cons i Z ih =>
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    have h2 := sw_balance (i :: Z)
    rw [List.map_cons] at h2
    omega

theorem sw_goodD (Z : List Item) : ∀ d, GoodD d Z → GoodD d (Z.map sw) := by
  induction Z with
  | nil => intro d h; exact h
  | cons i Z ih =>
    intro d h
    cases i with
    | D m a => exact ih _ h
    | T m => obtain ⟨d', e, h⟩ := h; exact ⟨d', e, ih _ h⟩

theorem sw_marksT (Z : List Item) : marksT (Z.map sw) = marksT Z := by
  induction Z with
  | nil => rfl
  | cons i Z ih => cases i <;> simp [sw, marksT, ih]

theorem sw_plainT (r : Row) (Z : List Item) : ∀ l, plainT r l (Z.map sw) = plainT r l Z := by
  induction Z with
  | nil => intro l; rfl
  | cons i Z ih => intro l; cases i <;> simp [sw, plainT, ih]

theorem sw_marksD (Z : List Item) : marksD (Z.map sw) = (bits Z).count false := by
  induction Z with
  | nil => rfl
  | cons i Z ih =>
    cases i with
    | D m a => cases a <;> simp [sw, marksD, bits, ih]; omega
    | T m => simp [sw, marksD, bits, ih]

/-- Every encoded word has a partner whose encoding is exchanged. -/
theorem R.partner {w Z} (h : R [false] one 0 w Z) : ∃ w', R [false] one 0 w' (Z.map sw) := by
  obtain ⟨i, Z', rfl, hi⟩ := h.head_marked rfl
  have hd := h.goodD
  have hv := h.valid.2 rfl
  obtain ⟨P, hP, hc⟩ := h.stream
  cases i with
  | T m => obtain ⟨d, hd, -⟩ := hd; omega
  | D m a =>
    cases hi
    simp [bits] at hP
    obtain ⟨rfl, hP⟩ := hP
    have hb := sw_balance (D true false :: Z')
    have hd' := sw_goodD _ _ hd
    simp only [List.map_cons, sw] at hb hd' ⊢
    refine decode_run rfl (decode (Z'.map sw)) (sw_valid _ hv) (bits (Z'.map sw) ++ [true])
      [false] 0 hd' (by simp [bits]) ?_
    have hc' := congrArg (List.count true) hP
    simp [bits, marks, mk] at hb hc hc' ⊢
    omega

/-- Ballot words are the encoded words. -/
theorem isBallot_iff_R {n : ℕ} (hn : 0 < n) (w : List Row) :
    IsBallot n w ↔ ∃ v Z, w = one :: v ∧ w.count one = n ∧ R [false] one 0 v Z := by
  rw [isBallot_iff]
  constructor
  · rintro ⟨h1, h2⟩
    cases w with
    | nil => simp at h1; omega
    | cons x w =>
      cases x with
      | one =>
        have hne : w ≠ [] := by rintro rfl; have := h2.1; omega
        obtain ⟨Z, hZ⟩ := encode w [false] one 0 1 h2 rfl (fun h => absurd rfl h) (fun _ => hne)
        exact ⟨w, Z, rfl, h1, hZ⟩
      | two => obtain ⟨e, he, -⟩ := h2; omega
      | three => obtain ⟨e, he, -⟩ := h2; omega
  · rintro ⟨v, Z, rfl, h1, h⟩
    exact ⟨h1, h.bal 1 rfl⟩

theorem R.length_eq {q l d w Z} (h : R q l d w Z) :
    w.count two + w.count three = Z.length := by
  induction h <;> simp_all <;> omega

/-- The Narayana-type exchange exists for every ballot word. -/
theorem sigma_exists {n : ℕ} (hn : 0 < n) {w : List Row} (hw : IsBallot n w) :
    ∃ w', IsBallot n w' ∧ (∃ v v' Z, w = one :: v ∧ w' = one :: v' ∧
      R [false] one 0 v Z ∧ R [false] one 0 v' (Z.map sw)) := by
  obtain ⟨v, Z, rfl, h1, h⟩ := (isBallot_iff_R hn w).1 hw
  obtain ⟨v', h'⟩ := h.partner
  refine ⟨one :: v', ?_, v, v', Z, rfl, rfl, h, h'⟩
  refine (isBallot_iff_R hn _).2 ⟨v', _, rfl, ?_, h'⟩
  have a1 := h.length_eq
  have a2 := h'.length_eq
  have a3 := (bal_iff _ _ _).1 (h.bal 1 rfl)
  have a4 := (bal_iff _ _ _).1 (h'.bal 1 rfl)
  rw [List.length_map] at a2
  simp at h1 ⊢
  omega

/-- The statistics of partners. -/
theorem sigma_stats {v v' Z} (h : R [false] one 0 v Z) (h' : R [false] one 0 v' (Z.map sw)) :
    adj one one (one :: v') + 1 = adj one two (one :: v) ∧
    adj one two (one :: v') = adj one one (one :: v) + 1 ∧
    adj one three (one :: v') = adj one three (one :: v) ∧
    adj two three (one :: v') = adj two three (one :: v) ∧
    adj three three (one :: v') = adj three three (one :: v) := by
  have a := h.adj_one_one
  have a' := h'.adj_one_one
  have b := sw_marksD Z
  have b' := sw_marksD (Z.map sw)
  rw [sw_map] at b'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.adj_one_two, b', ← a']; rfl
  · rw [h'.adj_one_two, b, ← a]; rfl
  · rw [h.adj_one_three, h'.adj_one_three, sw_marksT]
  · rw [h.adj_three (by decide), h'.adj_three (by decide), sw_plainT]
  · rw [h.adj_three (by decide), h'.adj_three (by decide), sw_plainT]

end ThreeRow
