import Proofs.PpCore

/-!
# Palindromic prefixes and their extensions

For a word `D = d_1 ... d_n` the map `S D` is `T d_1 ∘ ... ∘ T d_n`, and `S D []` is the iterated
palindromic closure of `D`.  We find, for every proper prefix length, an extension that is not a
palindrome pair.
-/

namespace PalPair

open List

variable {α : Type*} [DecidableEq α]

/-- The composition of the maps `T a` for the letters `a` of `D`. -/
def S : List α → List α → List α
  | [], v => v
  | a :: D, v => T a (S D v)

theorem S_append (D E v : List α) : S (D ++ E) v = S D (S E v) := by
  induction D with
  | nil => rfl
  | cons a D ih => rw [cons_append, S, S, ih]

theorem T_append (a : α) (u v : List α) : T a (u ++ v) = psi a u ++ T a v := by simp [T]

theorem T_split (a : α) (u v : List α) : T a (u ++ a :: v) = T a u ++ T a v := by simp [T]

theorem T_infix {a : α} {p q : List α} (h : p <:+: q) : T a p <:+: T a q := by
  obtain ⟨l, r, rfl⟩ := h
  obtain ⟨t, ht⟩ : ∃ t, T a (p ++ r) = T a p ++ t := by
    cases r with
    | nil => exact ⟨[], by simp⟩
    | cons b r =>
      obtain ⟨t, ht⟩ := psi_cons_head a b r
      exact ⟨t ++ [a], by rw [T_append, T, ht, T]; simp⟩
  exact ⟨psi a l, t, by rw [append_assoc l, T_append, ht]; simp⟩

theorem S_infix (D : List α) {p q : List α} (h : p <:+: q) : S D p <:+: S D q := by
  induction D with
  | nil => exact h
  | cons a D ih => exact T_infix ih

theorem snoc_prefix_T (a x : α) (u : List α) : T a u ++ [x] <+: T a (u ++ [x]) := by
  by_cases h : x = a
  · subst h
    refine ⟨[], ?_⟩
    rw [T, T, psi_append, psi_cons_self, psi_nil, append_nil]
  · refine ⟨[a], ?_⟩
    rw [T, T, psi_append, psi_cons_ne h, psi_nil]
    simp

theorem S_snoc (D u : List α) (x : α) : S D u ++ [x] <:+: S D (u ++ [x]) := by
  induction D with
  | nil => exact infix_rfl
  | cons a D ih => exact (snoc_prefix_T a x _).isInfix.trans (T_infix ih)

theorem cons_infix_T (a x : α) (u : List α) : x :: T a u <:+: T a (x :: u) := by
  by_cases h : x = a
  · subst h; rw [T_cons_self]
  · rw [T_cons_ne h]; exact (suffix_cons a _).isInfix

theorem S_cons (D u : List α) (x : α) : x :: S D u <:+: S D (x :: u) := by
  induction D with
  | nil => exact infix_rfl
  | cons a D ih => exact (cons_infix_T a x _).trans (T_infix ih)

theorem S_perm (D : List α) {u v : List α} (h : u ~ v) : S D u ~ S D v := by
  induction D with
  | nil => exact h
  | cons a D ih => exact (Perm.flatMap_right _ ih).append_right [a]

theorem S_fresh {x : α} : ∀ {E : List α}, x ∉ E → S E [x] = S E [] ++ x :: S E []
  | [], _ => rfl
  | a :: E, h => by
    have h1 : x ≠ a := fun h2 => h (h2 ▸ mem_cons_self)
    rw [S, S_fresh (fun h2 => h (mem_cons_of_mem a h2)), S, T, psi_append, psi_cons_ne h1, T]
    simp

theorem mem_T {a x : α} {u : List α} (h : x ∈ T a u) : x = a ∨ x ∈ u := by
  induction u with
  | nil => exact Or.inl (mem_singleton.1 h)
  | cons b u ih =>
    by_cases hb : b = a
    · subst hb
      rw [T_cons_self, mem_cons] at h
      rcases h with h | h
      · exact Or.inl h
      · exact (ih h).imp_right (mem_cons_of_mem _)
    · rw [T_cons_ne hb, mem_cons, mem_cons] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ mem_cons_self)
      · exact (ih h).imp_right (mem_cons_of_mem _)

theorem mem_S {x : α} : ∀ {E : List α}, x ∈ S E [] → x ∈ E
  | [], h => h
  | a :: E, h => by
    rcases mem_T h with h | h
    · exact h ▸ mem_cons_self
    · exact mem_cons_of_mem a (mem_S h)

theorem Good.S {x : α} {s : List α} (h : Good x s) : ∀ D : List α, Good x (S D s)
  | [] => h
  | a :: D => (Good.S h D).T a

/-- A prefix of a palindromic prefix is one of them, or it is good for all letters but two. -/
theorem prefix_cases : ∀ (E w : List α), w <+: S E [] →
    (∃ E', E' <+: E ∧ w = S E' []) ∨ ∃ a b : α, ∀ x, x ≠ a → x ≠ b → Good x w
  | [], w, h => Or.inl ⟨[], prefix_rfl, prefix_nil.1 h⟩
  | a :: E, w, h => by
    rcases eq_nil_or_concat w with rfl | ⟨s, b, rfl⟩
    · exact Or.inl ⟨[], nil_prefix, rfl⟩
    rw [concat_eq_append] at h ⊢
    by_cases hb : b = a
    · subst hb
      have h' : s ++ [b] <+: psi b (S E []) ++ [b] := h
      have h1 : s <+: psi b (S E []) := by
        obtain ⟨r, hr⟩ := h'
        rcases eq_nil_or_concat r with rfl | ⟨r', e, rfl⟩
        · rw [append_nil] at hr
          exact ⟨[], by rw [append_nil]; exact (append_inj' hr rfl).1⟩
        · rw [concat_eq_append, ← append_assoc] at hr
          exact ⟨[b] ++ r', by rw [← append_assoc]; exact (append_inj' hr rfl).1⟩
      obtain ⟨r, hr⟩ := h1
      have h3 : ∀ c t, r = c :: t → c = b := by
        intro c t hc
        obtain ⟨r2, h2⟩ := h'
        rw [← hr, hc] at h2
        simp only [append_assoc, append_cancel_left_eq, cons_append, nil_append] at h2
        exact (cons.inj h2).1.symm
      obtain ⟨x', y', h4, h5, -⟩ := psi_cut hr.symm h3
      have h6 : s ++ [b] = T b x' := by rw [h5]; rfl
      rw [h6]
      rcases prefix_cases E x' ⟨y', h4.symm⟩ with ⟨E', h7, rfl⟩ | ⟨p, q, h7⟩
      · exact Or.inl ⟨b :: E', by rw [cons_prefix_cons]; exact ⟨rfl, h7⟩, rfl⟩
      · exact Or.inr ⟨p, q, fun x h8 h9 => (h7 x h8 h9).T b⟩
    · refine Or.inr ⟨a, b, fun x hxa hxb =>
        good_of_cut (u := S E []) (b := b) h.isInfix ?_ ⟨s, rfl⟩ hb hxa hxb⟩
      obtain ⟨t, ht⟩ := T_head a (S E [])
      obtain ⟨r, hr⟩ := h
      rw [S, ht] at hr
      cases s with
      | nil => exact absurd (cons.inj hr).1 hb
      | cons c s => exact ⟨s ++ [b], by rw [← (cons.inj hr).1]; rfl⟩

/-- The word contains at least three different letters. -/
def Three (E : List α) : Prop := ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, a ≠ b ∧ a ≠ c ∧ b ≠ c

omit [DecidableEq α] in
/-- Some letter has its last occurrence at least two places before the end. -/
theorem Three.split : ∀ {E : List α}, Three E →
    ∃ D y z e δ, E = D ++ y :: z :: e :: δ ∧ y ∉ z :: e :: δ
  | [], ⟨_, h, _⟩ => by simp at h
  | h :: t, ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ => by
    by_cases ht : h ∈ t
    · have hm : ∀ {x}, x ∈ h :: t → x ∈ t := fun {x} hx => by
        rcases mem_cons.1 hx with rfl | hx
        · exact ht
        · exact hx
      obtain ⟨D, y, z, e, δ, h1, h2⟩ :=
        Three.split ⟨a, hm ha, b, hm hb, c, hm hc, hab, hac, hbc⟩
      exact ⟨h :: D, y, z, e, δ, by rw [h1]; rfl, h2⟩
    · rcases t with - | ⟨z, - | ⟨e, δ⟩⟩
      · simp only [mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      · exfalso
        simp only [mem_cons, not_mem_nil, or_false] at ha hb hc
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
          first
          | exact hab (ha.trans hb.symm)
          | exact hac (ha.trans hc.symm)
          | exact hbc (hb.trans hc.symm)
      · exact ⟨[], h, z, e, δ, rfl, ht⟩

/-- After three letters, the length of a palindromic prefix plus one has a bad word. -/
theorem shift_word {E : List α} (hE : Three E) :
    ∃ y ∈ E, ∃ u, u <:+: S E [y] ∧ u.length = (S E []).length + 1 ∧ ¬ PP u := by
  obtain ⟨D, y, z, e, δ, rfl, hy⟩ := hE.split
  obtain ⟨r0, r, hr⟩ : ∃ r0 r, S (z :: e :: δ) [] = z :: r0 :: r := by
    obtain ⟨t, ht⟩ := T_head e (S δ [])
    rw [S, S, ht]
    by_cases h : e = z
    · subst h
      obtain ⟨t', ht'⟩ := T_head e t
      exact ⟨e, t', by rw [T_cons_self, ht']⟩
    · exact ⟨e, _, T_cons_ne h t⟩
  have hzy : z ≠ y := fun h => hy (h ▸ mem_cons_self)
  have h0 : r0 ≠ y := by
    rintro rfl
    exact hy (mem_S (by rw [hr]; simp))
  have hG := (good_shift (r := r) hzy h0).S D
  have hP : S (y :: z :: e :: δ) [] = y :: z :: T y (r0 :: r) := by
    rw [S, hr, T_cons_ne hzy]
  refine ⟨y, by simp, S D (z :: (T y (r0 :: r) ++ [y])) ++ [z], ?_, ?_, hG.2 0⟩
  · refine (S_snoc D _ z).trans ?_
    rw [S_append]
    refine S_infix D ?_
    have h1 : S (y :: z :: e :: δ) [y] =
        S (y :: z :: e :: δ) [] ++ S (y :: z :: e :: δ) [] := by
      rw [S, S_fresh hy, T_split]; rfl
    rw [h1, hP]
    exact ⟨[y], T y (r0 :: r), by simp⟩
  · rw [length_append, length_singleton, S_append, hP]
    refine congrArg (· + 1) (S_perm D ?_).length_eq
    exact ((perm_append_singleton y (T y (r0 :: r))).cons z).trans (Perm.swap y z _)

end PalPair
