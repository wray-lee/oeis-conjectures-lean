import Proofs.GrWord

/-!
# The code of a path

The path is read with a stack: a north step creates new slots on the top of the stack, an east step
closes the slot on the top.  The code sends a slot to the row in which it is closed.
-/

open Relation

namespace Greedy

open S

variable (δ : ℕ → ℕ) (d : ℕ)

/-- Number of slots created up to row `i`; `d` slots are there from the beginning. -/
def top : ℕ → ℕ
  | 0 => d
  | i + 1 => top i + δ (i + 1)

/-- The stack after the north step number `i + 1`. -/
def push (i : ℕ) (st : List ℕ) : List ℕ := (List.range' (top δ d i) (δ (i + 1))).reverse ++ st

/-- The code of a path read from row `i` and stack `st`. -/
def cod : List S → ℕ → List ℕ → ℕ → ℕ
  | [], i, _ => fun _ => i
  | N :: w, i, st => cod w (i + 1) (push δ d i st)
  | E :: _, _, [] => fun _ => 0
  | E :: w, i, s :: st => Function.update (cod w i st) s i

/-- Stacks are decreasing and contain only slots already created. -/
structure OK (i : ℕ) (st : List ℕ) : Prop where
  sorted : st.Pairwise (· > ·)
  lt : ∀ x ∈ st, x < top δ d i

/-- The slots which are not closed yet. -/
def Dom (i : ℕ) (st : List ℕ) (x : ℕ) : Prop := x ∈ st ∨ top δ d i ≤ x

variable {δ d}

lemma top_mono : Monotone (top δ d) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

lemma mem_push {i x : ℕ} {st : List ℕ} :
    x ∈ push δ d i st ↔ (top δ d i ≤ x ∧ x < top δ d (i + 1)) ∨ x ∈ st := by
  simp [push, top, List.mem_range'_1]

lemma dom_push {i x : ℕ} {st : List ℕ} : Dom δ d (i + 1) (push δ d i st) x ↔ Dom δ d i st x := by
  have : top δ d i ≤ top δ d (i + 1) := top_mono (Nat.le_succ i)
  simp only [Dom, mem_push]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr h.1
    · exact Or.inl h
    · exact Or.inr (this.trans h)
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · rcases lt_or_ge x (top δ d (i + 1)) with h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inr h'

lemma push_length (i : ℕ) (st : List ℕ) : (push δ d i st).length = st.length + δ (i + 1) := by
  simp [push, add_comm]

lemma OK.push {i : ℕ} {st : List ℕ} (h : OK δ d i st) : OK δ d (i + 1) (push δ d i st) := by
  constructor
  · refine List.pairwise_append.2 ⟨?_, h.sorted, fun a ha b hb => ?_⟩
    · rw [List.pairwise_reverse]
      exact List.pairwise_lt_range'
    · have := h.lt b hb
      rw [List.mem_reverse, List.mem_range'_1] at ha
      show b < a
      omega
  · intro x hx
    rcases mem_push.1 hx with h' | h'
    · exact h'.2
    · exact (h.lt x h').trans_le (top_mono (Nat.le_succ i))

lemma OK.pop {i s : ℕ} {st : List ℕ} (h : OK δ d i (s :: st)) : OK δ d i st :=
  ⟨(List.pairwise_cons.1 h.sorted).2, fun x hx => h.lt x (List.mem_cons_of_mem _ hx)⟩

lemma OK.gt {i s x : ℕ} {st : List ℕ} (h : OK δ d i (s :: st)) (hx : x ∈ st) : x < s :=
  (List.pairwise_cons.1 h.sorted).1 x hx

lemma OK.dom_ne {i s x : ℕ} {st : List ℕ} (h : OK δ d i (s :: st)) (hx : Dom δ d i st x) :
    x ≠ s := by
  rintro rfl
  rcases hx with hx | hx
  · exact lt_irrefl _ (h.gt hx)
  · exact absurd (h.lt x (by simp)) (not_lt.2 hx)

lemma dom_cons {i s x : ℕ} {st : List ℕ} (hx : Dom δ d i st x) : Dom δ d i (s :: st) x :=
  hx.imp (List.mem_cons_of_mem _) id

lemma dom_of_ne {i s x : ℕ} {st : List ℕ} (hx : Dom δ d i (s :: st) x) (h : x ≠ s) :
    Dom δ d i st x :=
  hx.imp (fun h' => (List.mem_cons.1 h').resolve_left h) id

lemma fit_N {w : List S} {i : ℕ} {st : List ℕ} (h : Fit δ (N :: w) i st.length) :
    Fit δ w (i + 1) (push δ d i st).length := by
  rw [push_length]; exact h

/-- The code of a path is valid. -/
lemma cod_spec {n : ℕ} {w : List S} {i : ℕ} {st : List ℕ} (hw : Fit δ w i st.length)
    (hst : OK δ d i st) (hn : i + w.count N = n) (x : ℕ) (hx : Dom δ d i st x) :
    i ≤ cod δ d w i st x ∧ cod δ d w i st x ≤ n ∧
      (x < top δ d (cod δ d w i st x) ∨ cod δ d w i st x = n) ∧
      ∀ v, Dom δ d i st v → v < x → x < top δ d (cod δ d w i st v) →
        cod δ d w i st x ≤ cod δ d w i st v := by
  induction w generalizing i st x with
  | nil =>
    have hin : i = n := by simpa using hn
    exact ⟨le_rfl, hin.le, Or.inr hin, fun v _ _ _ => le_rfl⟩
  | cons s w ih =>
    cases s with
    | N =>
      rw [count_N] at hn
      obtain ⟨h1, h2, h3, h4⟩ := ih (fit_N hw) hst.push (by omega) x (dom_push.2 hx)
      exact ⟨(Nat.le_succ i).trans h1, h2, h3, fun v hv => h4 v (dom_push.2 hv)⟩
    | E =>
      rw [count_E] at hn
      cases st with
      | nil => exact hw.elim
      | cons s st =>
        have hw' : Fit δ w i st.length := hw
        have key := ih hw' hst.pop hn
        have hsi : s < top δ d i := hst.lt s (by simp)
        by_cases hxs : x = s
        · subst hxs
          simp only [cod, Function.update_self]
          refine ⟨le_rfl, by omega, Or.inl hsi, fun v hv hvx _ => ?_⟩
          rw [Function.update_of_ne hvx.ne]
          exact (key v (dom_of_ne hv hvx.ne)).1
        · obtain ⟨h1, h2, h3, h4⟩ := key x (dom_of_ne hx hxs)
          simp only [cod, Function.update_of_ne hxs]
          refine ⟨h1, h2, h3, fun v hv hvx hlt => ?_⟩
          by_cases hvs : v = s
          · subst hvs
            rw [Function.update_self] at hlt
            rcases dom_of_ne hx hxs with h | h
            · exact absurd (hst.gt h) (not_lt.2 hvx.le)
            · exact absurd hlt (not_lt.2 h)
          · rw [Function.update_of_ne hvs] at hlt ⊢
            exact h4 v (dom_of_ne hv hvs) hvx hlt

/-- The code determines the path. -/
lemma cod_inj {w w' : List S} {i : ℕ} {st : List ℕ} (hw : Fit δ w i st.length)
    (hw' : Fit δ w' i st.length) (hst : OK δ d i st) (hn : w.count N = w'.count N)
    (h : ∀ x, Dom δ d i st x → cod δ d w i st x = cod δ d w' i st x) : w = w' := by
  induction w generalizing w' i st with
  | nil =>
    cases w' with
    | nil => rfl
    | cons s w' =>
      cases s with
      | N => simp at hn
      | E =>
        cases st with
        | nil => exact hw'.elim
        | cons _ _ => simp at hw
  | cons s w ih =>
    cases s with
    | N =>
      cases w' with
      | nil => simp at hn
      | cons s' w' =>
        cases s' with
        | N =>
          rw [ih (fit_N hw) (fit_N hw') hst.push (by simpa using hn)
            fun x hx => h x (dom_push.1 hx)]
        | E =>
          cases st with
          | nil => exact hw'.elim
          | cons s st =>
            have hd : Dom δ d i (s :: st) s := Or.inl (by simp)
            have h1 := h s hd
            have h2 := (cod_spec (fit_N hw) hst.push rfl s (dom_push.2 hd)).1
            simp only [cod, Function.update_self] at h1
            omega
    | E =>
      cases st with
      | nil => exact hw.elim
      | cons s st =>
        have hd : Dom δ d i (s :: st) s := Or.inl (by simp)
        cases w' with
        | nil => simp at hw'
        | cons s' w' =>
          cases s' with
          | N =>
            have h1 := h s hd
            have h2 := (cod_spec (fit_N hw') hst.push rfl s (dom_push.2 hd)).1
            simp only [cod, Function.update_self] at h1
            omega
          | E =>
            rw [ih (w' := w') (i := i) (st := st) hw hw' hst.pop (by simpa using hn) fun x hx => ?_]
            have h1 := h x (dom_cons hx)
            have h2 := hst.dom_ne hx
            simpa only [cod, Function.update_of_ne h2] using h1

/-- Every valid code is the code of a path. -/
lemma cod_surj {n : ℕ} {a : ℕ → ℕ} (ha : Valid (top δ d) n a) {i : ℕ} {st : List ℕ} (hin : i ≤ n)
    (hst : OK δ d i st) (hi : ∀ x ∈ st, i ≤ a x) :
    ∃ w, Fit δ w i st.length ∧ i + w.count N = n ∧
      ∀ x, Dom δ d i st x → cod δ d w i st x = a x := by
  induction hm : n - i generalizing i st with
  | zero =>
    obtain rfl : i = n := by omega
    clear hm
    induction st with
    | nil =>
      refine ⟨[], rfl, by simp, fun x hx => ?_⟩
      have hx : top δ d i ≤ x := hx.resolve_left (by simp)
      refine ((ha.live x).resolve_left fun h => ?_).symm
      exact absurd (h.trans_le (top_mono (ha.le x))) (not_lt.2 hx)
    | cons s st ih =>
      obtain ⟨w, h1, h2, h3⟩ := ih hst.pop fun x hx => hi x (List.mem_cons_of_mem _ hx)
      refine ⟨E :: w, h1, by simpa using h2, fun x hx => ?_⟩
      by_cases hxs : x = s
      · subst hxs
        simp only [cod, Function.update_self]
        exact le_antisymm (hi x (by simp)) (ha.le x)
      · simp only [cod, Function.update_of_ne hxs]
        exact h3 x (dom_of_ne hx hxs)
  | succ m ihm =>
    have north : ∀ st : List ℕ, OK δ d i st → (∀ x ∈ st, i + 1 ≤ a x) →
        ∃ w, Fit δ w i st.length ∧ i + w.count N = n ∧
          ∀ x, Dom δ d i st x → cod δ d w i st x = a x := by
      intro st hst hi
      obtain ⟨w, h1, h2, h3⟩ := ihm (i := i + 1) (st := push δ d i st) (by omega) hst.push
        (fun x hx => by
          rcases mem_push.1 hx with h | h
          · rcases ha.live x with h' | h'
            · by_contra hlt
              have := top_mono (δ := δ) (d := d) (show a x ≤ i by omega)
              omega
            · omega
          · exact hi x h) (by omega)
      refine ⟨N :: w, ?_, by rw [count_N]; omega, fun x hx => h3 x (dom_push.2 hx)⟩
      rw [push_length] at h1; exact h1
    induction st with
    | nil => exact north [] hst (by simp)
    | cons s st ih =>
      by_cases hs : a s = i
      · obtain ⟨w, h1, h2, h3⟩ := ih hst.pop fun x hx => hi x (List.mem_cons_of_mem _ hx)
        refine ⟨E :: w, h1, by simpa using h2, fun x hx => ?_⟩
        by_cases hxs : x = s
        · subst hxs
          simp only [cod, Function.update_self]
          exact hs.symm
        · simp only [cod, Function.update_of_ne hxs]
          exact h3 x (dom_of_ne hx hxs)
      · have hs' : i < a s := lt_of_le_of_ne (hi s (by simp)) (Ne.symm hs)
        refine north _ hst fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hs'
        · refine lt_of_le_of_ne (hi x (by simp [hx])) fun h => ?_
          have := ha.nc x s (hst.gt hx) (by rw [← h]; exact hst.lt s (by simp))
          omega

end Greedy
