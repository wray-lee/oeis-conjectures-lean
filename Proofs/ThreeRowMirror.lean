import Proofs.ThreeRowDefs

/-!
# The mirror map on three-row ballot words

A two-stack algorithm.  The state is `(B, c, A)`; reading `one` pushes `three :: c` on `A`
and resets `c` to `[two]`; reading `two` pushes `c` on `B` and pops `A` into `c`; reading
`three` pops `b` from `B` and replaces `c` by `one :: (b ++ c)`.
-/

namespace ThreeRow

open Row

/-- `Run ρ B c A`: after reading the word `ρ.reverse` the state is `(B, c, A)`. -/
inductive Run : List Row → List (List Row) → List Row → List (List Row) → Prop
  | nil : Run [] [] [two] []
  | one {w B c A} : Run w B c A → Run (one :: w) B [two] ((three :: c) :: A)
  | two {w B c a A} : Run w B c (a :: A) → Run (two :: w) (c :: B) a A
  | three {w b B c A} : Run w (b :: B) c A → Run (three :: w) B (Row.one :: (b ++ c)) A

/-- The prefix code containing all segments. -/
inductive Seg : List Row → Prop
  | two : Seg [two]
  | three {x} : Seg x → Seg (three :: x)
  | one {x y} : Seg x → Seg y → Seg (one :: (x ++ y))

theorem Seg.last {x : List Row} (h : Seg x) : ∃ y, x = y ++ [Row.two] := by
  induction h with
  | two => exact ⟨[], rfl⟩
  | three _ ih => obtain ⟨y, rfl⟩ := ih; exact ⟨Row.three :: y, rfl⟩
  | @one x y _ _ _ ih => obtain ⟨z, rfl⟩ := ih; exact ⟨Row.one :: (x ++ z), by simp⟩

theorem Seg.prefix_code {x : List Row} (h : Seg x) :
    ∀ {x' y y' : List Row}, Seg x' → x ++ y = x' ++ y' → x = x' ∧ y = y' := by
  induction h with
  | two =>
    intro x' y y' h' e
    cases h' <;> simp_all
  | three _ ih =>
    intro x' y y' h' e
    cases h' with
    | two => simp at e
    | three h' => simp at e; obtain ⟨rfl, rfl⟩ := ih h' e; exact ⟨rfl, rfl⟩
    | one _ _ => simp at e
  | one _ _ ih1 ih2 =>
    intro x' y y' h' e
    cases h' with
    | two => simp at e
    | three h' => simp at e
    | one h1 h2 =>
      simp at e
      obtain ⟨rfl, e2⟩ := ih1 h1 e
      obtain ⟨rfl, rfl⟩ := ih2 h2 e2
      exact ⟨rfl, rfl⟩

theorem Seg.counts {x : List Row} (h : Seg x) :
    x.count Row.two = x.count Row.one + 1 ∧
      ∀ p s, x = p ++ s → s ≠ [] → p.count Row.two ≤ p.count Row.one := by
  induction h with
  | two =>
    refine ⟨by decide, ?_⟩
    intro p s e hs
    cases p with
    | nil => simp
    | cons a p => simp at e; exact absurd e.2.2 hs
  | three _ ih =>
    refine ⟨by simpa using ih.1, ?_⟩
    intro p s e hs
    cases p with
    | nil => simp
    | cons a p =>
      simp at e
      obtain ⟨rfl, e⟩ := e
      simpa using ih.2 p s e hs
  | @one x y _ _ ih1 ih2 =>
    refine ⟨by simp [ih1.1, ih2.1]; omega, ?_⟩
    intro p s e hs
    cases p with
    | nil => simp
    | cons a p =>
      simp at e
      obtain ⟨rfl, e⟩ := e
      rcases List.append_eq_append_iff.1 e with ⟨t, rfl, e'⟩ | ⟨t, e', rfl⟩
      · have := ih2.2 t s e' hs
        have := ih1.1
        simp; omega
      · by_cases ht : t = []
        · subst ht
          have := ih1.1
          simp at e'
          subst e'
          simp; omega
        · have := ih1.2 p t e' ht
          simp; omega

theorem Run.segs {w B c A} (h : Run w B c A) :
    (∀ b ∈ B, Seg b) ∧ Seg c ∧ (∀ a ∈ A, Seg a) := by
  induction h with
  | nil => exact ⟨by simp, Seg.two, by simp⟩
  | one _ ih =>
    refine ⟨ih.1, Seg.two, ?_⟩
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Seg.three ih.2.1
    · exact ih.2.2 a ha
  | two _ ih =>
    refine ⟨?_, ih.2.2 _ (by simp), fun a ha => ih.2.2 a (by simp [ha])⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ih.2.1
    · exact ih.1 b hb
  | three _ ih =>
    exact ⟨fun b hb => ih.1 b (by simp [hb]), Seg.one (ih.1 _ (by simp)) ih.2.1, ih.2.2⟩

/-- Every ballot continuation can be read, and both stacks are empty at the end. -/
theorem Run.exists_run (w : List Row) : ∀ {ρ B c A}, Run ρ B c A → Bal A.length B.length w →
    ∃ c', Run (w.reverse ++ ρ) [] c' [] := by
  induction w with
  | nil =>
    intro ρ B c A h hb
    obtain ⟨h1, h2⟩ := hb
    rw [List.length_eq_zero_iff] at h1 h2
    subst h1 h2
    exact ⟨c, h⟩
  | cons x w ih =>
    intro ρ B c A h hb
    rw [List.reverse_cons, List.append_assoc]
    cases x with
    | one => exact ih h.one hb
    | two =>
      obtain ⟨e, he, hb⟩ := hb
      cases A with
      | nil => simp at he
      | cons a A =>
        simp at he; subst he
        exact ih h.two hb
    | three =>
      obtain ⟨d, hd, hb⟩ := hb
      cases B with
      | nil => simp at hd
      | cons b B =>
        simp at hd; subst hd
        exact ih h.three hb

/-- The images of the previous letter. -/
def phi : Row → Row
  | one => two
  | two => three
  | three => one

/-- The first letter of the current segment remembers the last letter read. -/
theorem Run.head {w B c A} (h : Run w B c A) :
    ∃ x t c', w ++ [Row.one] = x :: t ∧ c = phi x :: c' := by
  induction h with
  | nil => exact ⟨Row.one, [], [], rfl, rfl⟩
  | @one w _ _ _ _ _ => exact ⟨Row.one, w ++ [Row.one], [], rfl, rfl⟩
  | @two w B c a A h ih =>
    have key : ∀ {w B c A}, Run w B c A → ∀ a ∈ A, ∃ t, a = Row.three :: t := by
      intro w B c A h
      induction h with
      | nil => simp
      | @one w B c A _ ih =>
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨c, rfl⟩
        · exact ih a ha
      | two _ ih => exact fun a ha => ih a (by simp [ha])
      | three _ ih => exact ih
    obtain ⟨t, rfl⟩ := key h a (by simp)
    exact ⟨Row.two, w ++ [Row.one], t, rfl, rfl⟩
  | @three w b B c A _ _ => exact ⟨Row.three, w ++ [Row.one], b ++ c, rfl, rfl⟩

/-- The algorithm is reversible. -/
theorem Run.inj {w B c A} (h : Run w B c A) : ∀ {w'}, Run w' B c A → w = w' := by
  induction h with
  | nil =>
    intro w' h'
    cases h' with
    | nil => rfl
  | one h ih =>
    intro w' h'
    generalize hc : [Row.two] = c0 at h'
    cases h' with
    | one h2 => rw [ih h2]
    | two h2 =>
      obtain ⟨x, t, c', e1, e2⟩ := (Run.two h2).head
      simp at e1; obtain ⟨rfl, -⟩ := e1; subst hc; simp [phi] at e2
    | three h2 => simp at hc
  | two h ih =>
    intro w' h'
    obtain ⟨x, t, c', e1, e2⟩ := (Run.two h).head
    simp at e1; obtain ⟨rfl, -⟩ := e1
    subst e2
    cases h' with
    | two h2 => rw [ih h2]
  | @three w b B c A h ih =>
    intro w' h'
    generalize hc : Row.one :: (b ++ c) = c0 at h'
    cases h' with
    | nil => simp at hc
    | one h2 => simp at hc
    | two h2 =>
      obtain ⟨x, t, c', e1, e2⟩ := (Run.two h2).head
      simp at e1; obtain ⟨rfl, -⟩ := e1; subst hc; simp [phi] at e2
    | @three w2 b2 _ c2 _ h2 =>
      simp at hc
      obtain ⟨rfl, rfl⟩ := (h.segs.1 b (by simp)).prefix_code (h2.segs.1 b2 (by simp)) hc
      rw [ih h2]

/-- `Good k u`: no prefix of `u` has more than `k` more threes than twos. -/
def Good : ℕ → List Row → Prop
  | _, [] => True
  | k, one :: u => Good k u
  | k, two :: u => Good (k + 1) u
  | k, three :: u => ∃ k', k = k' + 1 ∧ Good k' u

theorem good_insert_one (x y : List Row) : ∀ k, Good k (x ++ y) → Good k (x ++ one :: y) := by
  induction x with
  | nil => intro k h; exact h
  | cons a x ih =>
    intro k h
    cases a with
    | one => exact ih k h
    | two => exact ih (k + 1) h
    | three => obtain ⟨k', hk, h⟩ := h; exact ⟨k', hk, ih k' h⟩

theorem good_insert_pair (x y : List Row) :
    ∀ k, Good k (x ++ y) → Good k (x ++ two :: three :: y) := by
  induction x with
  | nil => intro k h; exact ⟨k, rfl, h⟩
  | cons a x ih =>
    intro k h
    cases a with
    | one => exact ih k h
    | two => exact ih (k + 1) h
    | three => obtain ⟨k', hk, h⟩ := h; exact ⟨k', hk, ih k' h⟩

theorem Good.prefix_le (p : List Row) : ∀ {k s}, Good k (p ++ s) →
    p.count three ≤ p.count two + k := by
  induction p with
  | nil => intro k s _; simp
  | cons a p ih =>
    intro k s h
    cases a with
    | one => simpa using ih h
    | two => have := ih (k := k + 1) h; simp; omega
    | three => obtain ⟨k', rfl, h⟩ := h; have := ih h; simp; omega

/-- The concatenation of all segments, read from the bottom of `B` to the bottom of `A`. -/
def total (B : List (List Row)) (c : List Row) (A : List (List Row)) : List Row :=
  B.reverse.flatten ++ (c ++ A.flatten)

theorem Run.good {w B c A} (h : Run w B c A) : Good 0 (total B c A) := by
  induction h with
  | nil => simp [total, Good]
  | @one w B c A _ ih =>
    have := good_insert_pair _ _ 0 ih
    simpa [total] using this
  | two _ ih => simpa [total] using ih
  | @three w b B c A _ ih =>
    simp only [total, List.reverse_cons, List.flatten_append, List.append_assoc] at ih
    have := good_insert_one _ _ 0 ih
    simpa [total] using this

theorem Run.content {w B c A} (h : Run w B c A) :
    (total B c A).count Row.one = w.count Row.three ∧
    (total B c A).count Row.two = w.count Row.one + 1 ∧
    (total B c A).count Row.three = w.count Row.one := by
  induction h with
  | nil => simp [total]
  | one _ ih => simp [total] at ih ⊢; omega
  | two _ ih => simp [total] at ih ⊢; omega
  | three _ ih => simp [total] at ih ⊢; omega

/-- Adjacent pairs inside the segments. -/
def inner (r s : Row) (B : List (List Row)) (c : List Row) (A : List (List Row)) : ℕ :=
  (B.map (adj r s)).sum + adj r s c + (A.map (adj r s)).sum

theorem Run.stats {w B c A} (h : Run w B c A) (s : Row) :
    inner Row.three (phi s) B c A = adj Row.one s (w ++ [Row.one]) ∧
    inner Row.two (phi s) B c A = adj Row.three s (w ++ [Row.one]) ∧
    inner Row.one (phi s) B c A + (B.map (hd (phi s))).sum = adj Row.two s (w ++ [Row.one]) := by
  induction h with
  | nil => simp [inner, adj]
  | one h ih =>
    obtain ⟨x, t, c', e1, rfl⟩ := h.head
    have hx : (if phi x = phi s then 1 else 0) = (if x = s then 1 else 0) := by
      cases x <;> cases s <;> decide
    simp only [List.cons_append, inner, List.map_cons, List.sum_cons] at ih ⊢
    rw [adj_cons _ _ Row.one, adj_cons _ _ Row.one, adj_cons _ _ Row.one, e1] at *
    simp [adj_cons _ _ Row.three, hd, hx, adj] at ih ⊢
    omega
  | two h ih =>
    obtain ⟨x, t, c', e1, rfl⟩ := h.head
    have hx : (if phi x = phi s then 1 else 0) = (if x = s then 1 else 0) := by
      cases x <;> cases s <;> decide
    simp only [List.cons_append, inner, List.map_cons, List.sum_cons] at ih ⊢
    rw [adj_cons _ _ Row.two, adj_cons _ _ Row.two, adj_cons _ _ Row.two, e1] at *
    simp [hd, hx] at ih ⊢
    omega
  | @three w b B c A h ih =>
    obtain ⟨x, t, c', e1, rfl⟩ := h.head
    have hx : (if phi x = phi s then 1 else 0) = (if x = s then 1 else 0) := by
      cases x <;> cases s <;> decide
    obtain ⟨b', rfl⟩ := (h.segs.1 b (by simp)).last
    have ha := fun r => adj_append r (phi s) Row.two b' (phi x :: c')
    have hh := hd_append (phi s) Row.two b' (phi x :: c')
    have h1 := adj_cons Row.one (phi s) Row.one ((b' ++ [Row.two]) ++ phi x :: c')
    have h2 := adj_cons Row.two (phi s) Row.one ((b' ++ [Row.two]) ++ phi x :: c')
    have h3 := adj_cons Row.three (phi s) Row.one ((b' ++ [Row.two]) ++ phi x :: c')
    rw [ha, hh] at h1
    rw [ha] at h2 h3
    simp only [List.cons_append, inner, List.map_cons, List.sum_cons] at ih ⊢
    rw [h1, h2, h3, adj_cons _ _ Row.three, adj_cons _ _ Row.three, adj_cons _ _ Row.three, e1]
    rw [e1] at ih
    have hd1 : hd (phi s) (phi x :: c') = if x = s then 1 else 0 := by simp only [hd, hx]
    have hd2 : hd s (x :: t) = if x = s then 1 else 0 := rfl
    rw [hd1, hd2]
    simp at ih ⊢
    omega

/-- The mirror image exists, is a ballot word, and transposes the roles of the pairs. -/
theorem mirror_exists {n : ℕ} (hn : 0 < n) {w : List Row} (hw : IsBallot n w) :
    ∃ v, Run w.reverse [] (v ++ [two]) [] ∧ IsBallot n v ∧ ∀ s,
      adj three (phi s) v = adj s one w ∧ adj two (phi s) v = adj s three w ∧
      adj one (phi s) v = adj s two w := by
  obtain ⟨h1, hb⟩ := (isBallot_iff n w).1 hw
  obtain ⟨c, hc⟩ := Run.exists_run w Run.nil hb
  rw [List.append_nil] at hc
  obtain ⟨v, rfl⟩ := hc.segs.2.1.last
  have hcont := hc.content
  have hgood := hc.good
  simp [total] at hcont hgood
  have hseg := hc.segs.2.1.counts
  have hv : IsBallot n v := by
    refine ⟨by rw [hcont.1]; exact hw.2.2.1, by omega, by omega, ?_⟩
    rintro u ⟨t, rfl⟩
    refine ⟨hseg.2 u (t ++ [two]) (by simp) (by simp), ?_⟩
    rw [List.append_assoc] at hgood
    simpa using Good.prefix_le u hgood
  refine ⟨v, hc, hv, ?_⟩
  -- the last letter of `v` is `three`
  have hlast : ∃ v', v = v' ++ [three] := by
    rcases List.eq_nil_or_concat v with rfl | ⟨p, z, rfl⟩
    · have := hv.1; simp at this; omega
    · rw [List.concat_eq_append] at hv ⊢
      obtain ⟨a1, a2, a3, a4⟩ := hv
      have := a4 p ⟨[z], rfl⟩
      cases z with
      | one => simp at a1 a2 a3; omega
      | two => simp at a1 a2 a3; omega
      | three => exact ⟨p, rfl⟩
  -- the first letter of `w` is `one`
  have hfirst : ∃ w', w = one :: w' := by
    cases w with
    | nil => simp at h1; omega
    | cons x w =>
      cases x with
      | one => exact ⟨w, rfl⟩
      | two => obtain ⟨e, he, -⟩ := hb; omega
      | three => obtain ⟨e, he, -⟩ := hb; omega
  obtain ⟨v', rfl⟩ := hlast
  obtain ⟨w', rfl⟩ := hfirst
  intro s
  have hs := hc.stats s
  have e : ∀ r, adj r s ((one :: w').reverse ++ [one]) =
      adj s r (one :: w') + (if one = r then hd s [one] else 0) := by
    intro r
    rw [← adj_reverse r s (one :: w'), List.reverse_cons, adj_append]
    simp [adj]
  have e' : ∀ r, adj r (phi s) ((v' ++ [three]) ++ [two]) =
      adj r (phi s) (v' ++ [three]) + (if three = r then hd (phi s) [two] else 0) := by
    intro r; rw [adj_append]; simp [adj]
  simp only [inner, e, e'] at hs
  cases s <;> simp [hd, phi] at hs ⊢ <;> omega

/-- The reverse complement of a ballot word is a ballot word. -/
theorem IsBallot.revComp {n : ℕ} {v : List Row} (h : IsBallot n v) :
    IsBallot n (v.reverse.map comp) := by
  have hc : ∀ (r : Row) (l : List Row), (l.map comp).count r = l.count (comp r) := by
    intro r l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.count_cons, List.count_cons, ih]
      cases a <;> cases r <;> rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [hc, comp, h3], by simp [hc, comp, h2], by simp [hc, comp, h1], ?_⟩
  intro u hu
  obtain ⟨t, ht⟩ := hu
  have hv : v = (t.reverse.map comp) ++ (u.reverse.map comp) := by
    have := congrArg (fun l => (l.map comp).reverse) ht
    simp [Function.comp_def] at this
    simpa [Function.comp_def] using this.symm
  have hp := h4 (t.reverse.map comp) ⟨_, hv.symm⟩
  rw [hv] at h1 h2 h3
  simp [hc, comp, -List.map_reverse] at h1 h2 h3 hp
  omega

end ThreeRow
