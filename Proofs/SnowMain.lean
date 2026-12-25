import Proofs.SnowThread
import Mathlib.Data.Set.Finite.Lattice

/-!
# The number of entangled threads is a product of Motzkin numbers

Conjecture 5.8 of E. S. Egge and K. Rubin, "Snow leopard permutations and their even and odd
threads", DMTCS 18:2 (2016).
-/

namespace Snow

open Letter T

/-- The Motzkin number: the number of Motzkin paths of length "n". -/
def motzkin (n : ℕ) : ℕ := mp 0 n

/-- The number "n" is a product of Motzkin numbers. -/
def IsMotzkinProduct (n : ℕ) : Prop := ∃ s : List ℕ, n = (s.map motzkin).prod

theorem IsMotzkinProduct.one : IsMotzkinProduct 1 := ⟨[], rfl⟩

theorem IsMotzkinProduct.motz (n : ℕ) : IsMotzkinProduct (motzkin n) := ⟨[n], by simp⟩

theorem IsMotzkinProduct.mul {a b : ℕ} (ha : IsMotzkinProduct a) (hb : IsMotzkinProduct b) :
    IsMotzkinProduct (a * b) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  exact ⟨s ++ t, by simp⟩

theorem finite_size (n : ℕ) : {t : T | size t ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton leaf).subset fun t ht => ?_
    exact size_eq_zero.1 (Nat.le_zero.1 ht)
  | succ n ih =>
    refine ((Set.finite_singleton leaf).union (Set.Finite.image2 node ih ih)).subset
      fun t ht => ?_
    cases t with
    | leaf => exact Or.inl rfl
    | node p q =>
      simp only [Set.mem_setOf_eq, size] at ht
      refine Or.inr ⟨p, ?_, q, ?_, rfl⟩ <;> simp only [Set.mem_setOf_eq] <;> omega

theorem finite_e (a : Option (List ℕ)) : {t | e t = a}.Finite :=
  (finite_size (elen a)).subset fun t ht => by
    rw [Set.mem_setOf_eq] at ht ⊢
    rw [← ht, (eo_size t).1]

theorem finite_o (b : List ℕ) : {t | o t = b}.Finite :=
  (finite_size b.length).subset fun t ht => by
    rw [Set.mem_setOf_eq] at ht ⊢
    rw [← ht, (eo_size t).2.1]

theorem e_eq_iff {t t' : T} (h : t ≠ leaf) : e t' = e t ↔ t' ≠ leaf ∧ word t' = word t := by
  have h1 := (flat_ww t).2 h
  constructor
  · intro h2
    have h3 : t' ≠ leaf := by
      rintro rfl
      rw [h1] at h2; simp [e] at h2
    refine ⟨h3, ?_⟩
    rw [h1, (flat_ww t').2 h3, Option.some.injEq] at h2
    exact flat_inj (vl_ww t').2 (vl_ww t).2 h2
  · rintro ⟨h3, h4⟩
    rw [h1, (flat_ww t').2 h3, h4]

theorem finite_uw (w : Wd) : {t | t ∈ Set.univ ∧ uw t = w}.Finite :=
  (finite_size (flat w).length).subset fun t ht => by
    have h := congrArg List.length (flat_ww t).1
    rw [ht.2, length_comp, (eo_size t).2.1] at h
    exact h.ge

theorem finite_word (w : Wd) : {t | t ∈ {t : T | t ≠ leaf} ∧ word t = w}.Finite :=
  (finite_e (some (flat w))).subset fun t ht => by
    have h := (flat_ww t).2 ht.1
    rw [ht.2] at h
    exact h

/-- The word of the connector and the remaining blocks. -/
def zw : T → Wd
  | leaf => []
  | node c d => .one :: word (node c d)

theorem word_node (p q : T) : word (node p q) = uw p ++ zw q := by
  cases q <;> rfl

theorem finite_zw (w : Wd) : {t | t ∈ Set.univ ∧ zw t = w}.Finite := by
  refine ((Set.finite_singleton leaf).union (finite_word w.tail)).subset fun t ht => ?_
  cases t with
  | leaf => exact Or.inl rfl
  | node c d => exact Or.inr ⟨by simp, by rw [← ht.2]; rfl⟩

noncomputable def cU : Wd → ℕ := cnt Set.univ uw
noncomputable def cZ : Wd → ℕ := cnt Set.univ zw
noncomputable def cE : Wd → ℕ := cnt {t | t ≠ leaf} word

theorem cnt_unit : cnt (Set.univ : Set Unit) (fun _ => [one]) = sa := by
  funext w
  unfold cnt
  by_cases h : w = [one]
  · subst h
    have : {c : Unit | c ∈ Set.univ ∧ [one] = [one]} = {()} := by ext; simp
    rw [this, Set.ncard_singleton]; rfl
  · have : {c : Unit | c ∈ Set.univ ∧ [one] = w} = ∅ := by
      ext; simp [Ne.symm h]
    rw [this, Set.ncard_empty]
    match w with
    | [] => rfl
    | [one] => exact absurd rfl h
    | one :: _ :: _ => rfl
    | X _ :: _ => rfl

theorem cE_eq : cE = conv cU cZ := by
  funext w
  rw [cU, cZ, ← (cnt_prod Set.univ Set.univ uw zw finite_uw finite_zw w).2]
  rw [← Set.ncard_image_of_injective (f := fun p : T × T => node p.1 p.2)]
  · unfold cE cnt
    congr 1
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      cases t with
      | leaf => exact absurd rfl h1
      | node p q => exact ⟨(p, q), ⟨trivial, trivial, by rw [← h2, word_node]⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, ⟨_, _, h⟩, rfl⟩
      exact ⟨by simp, by rw [word_node]; exact h⟩
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    simp only [node.injEq] at h
    rw [h.1, h.2]

theorem cJ_eq (v : Wd) : cU (one :: v) = eps v + conv cE sa v := by
  rw [cE, ← cnt_unit, ← (cnt_prod _ _ word (fun _ : Unit => [one]) finite_word
    (fun w => Set.toFinite _) v).2]
  rcases v with _ | ⟨y, v⟩
  · have h1 : {p : T × Unit | p.1 ∈ {t : T | t ≠ leaf} ∧ p.2 ∈ Set.univ ∧ word p.1 ++ [one] = []}
        = ∅ := by ext; simp
    have h2 : {t | t ∈ Set.univ ∧ uw t = [one]} = {node leaf leaf} := by
      ext t
      simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, Set.mem_singleton_iff]
      match t with
      | leaf => simp [uw1]
      | node leaf leaf => simp [uw2]
      | node (node a b) leaf => simp [uw3]
      | node p (node c d) => simp [uw4]
    rw [h1, Set.ncard_empty, cU, cnt, h2, Set.ncard_singleton]; rfl
  · rw [← Set.ncard_image_of_injective (f := fun p : T × Unit => node p.1 leaf)]
    · rw [cU, cnt, eps, Nat.zero_add]
      congr 1
      ext t
      simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro h
        match t with
        | leaf => simp [uw1] at h
        | node leaf leaf => simp [uw2] at h
        | node (node a b) leaf =>
          rw [uw3, List.cons.injEq] at h
          exact ⟨(node a b, ()), ⟨by simp, h.2⟩, rfl⟩
        | node p (node c d) => simp [uw4] at h
      · rintro ⟨⟨p, _⟩, ⟨h1, h2⟩, rfl⟩
        rcases p with _ | ⟨a, b⟩
        · exact absurd rfl h1
        · simp only at h2 ⊢
          rw [uw3, h2]
    · rintro ⟨p, _⟩ ⟨p', _⟩ h
      simp only [node.injEq, and_true] at h
      rw [h]

theorem cZ_eq (v : Wd) : cZ v = eps v + consA cE v := by
  unfold cZ cnt
  match v with
  | [] =>
    have : {t | t ∈ Set.univ ∧ zw t = []} = {leaf} := by
      ext t; cases t <;> simp [zw]
    rw [this, Set.ncard_singleton]; rfl
  | one :: w =>
    have : {t | t ∈ Set.univ ∧ zw t = one :: w} = {t | t ∈ {t | t ≠ leaf} ∧ word t = w} := by
      ext t; cases t <;> simp [zw]
    rw [this, eps, Nat.zero_add]; rfl
  | X x :: w =>
    have : {t | t ∈ Set.univ ∧ zw t = X x :: w} = ∅ := by
      ext t; cases t <;> simp [zw]
    rw [this, Set.ncard_empty]; rfl

theorem gr : Gr cU cZ cE (fun v => cU (one :: v)) (fun x => cU [X x]) where
  hE := cE_eq
  hU0 := by
    have : {t | t ∈ Set.univ ∧ uw t = []} = {leaf} := by
      ext t
      match t with
      | leaf => simp [uw1]
      | node leaf leaf => simp [uw2]
      | node (node a b) leaf => simp [uw3]
      | node p (node c d) => simp [uw4]
    rw [cU, cnt, this, Set.ncard_singleton]
  hU1 _ := rfl
  hUX x v := by
    rcases v with _ | ⟨y, v⟩
    · rw [eps, mul_one]
    · have : {t | t ∈ Set.univ ∧ uw t = X x :: y :: v} = ∅ := by
        ext t
        match t with
        | leaf => simp [uw1]
        | node leaf leaf => simp [uw2]
        | node (node a b) leaf => simp [uw3]
        | node p (node c d) => simp [uw4]
      rw [eps, mul_zero, cU, cnt, this, Set.ncard_empty]
  hJ := funext cJ_eq
  hZ := funext cZ_eq

/-- The number of trees with the odd thread of a tree with at least two blocks. -/
theorem cU_X {s : T} {x : List ℕ} (h : uw s = [X x]) : cU [X x] = {t | o t = o s}.ncard := by
  obtain ⟨rfl, a, c, d, rfl⟩ := uw_X.1 h
  unfold cU cnt
  congr 1
  ext t
  simp only [Set.mem_univ, true_and, Set.mem_setOf_eq]
  rw [uw_X]
  constructor
  · intro h; exact h.1.symm
  · intro h
    refine ⟨h.symm, ?_⟩
    rcases t with _ | ⟨p, q⟩
    · have := congrArg List.length h
      rw [(eo_size _).2.1, (eo_size _).2.1] at this
      simp [size] at this
    · obtain ⟨_, h2⟩ := o_inj h
      rcases q with _ | ⟨c', d'⟩
      · have := congrArg List.length h2
        rw [(eo_size _).2.1, (eo_size _).2.1] at this
        simp [size] at this
      · exact ⟨p, c', d', rfl⟩

theorem card_e_leaf : {t | e t = e leaf}.ncard = 1 := by
  have : {t | e t = e leaf} = {leaf} := by
    ext t; cases t <;> simp [e]
  rw [this, Set.ncard_singleton]

theorem card_o_leaf : {t | o t = o leaf}.ncard = 1 := by
  have : {t | o t = o leaf} = {leaf} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have := congrArg List.length h
      rw [(eo_size _).2.1, (eo_size _).2.1] at this
      exact size_eq_zero.1 this
    · rintro rfl; rfl
  rw [this, Set.ncard_singleton]

/-- The number of trees with a given odd thread is a product over the blocks. -/
theorem card_o_node (p q : T) :
    {t | o t = o (node p q)}.ncard = {t | e t = e p}.ncard * {t | o t = o q}.ncard := by
  rw [← Set.ncard_prod, ← Set.ncard_image_of_injective (f := fun p : T × T => node p.1 p.2)]
  · congr 1
    ext t
    constructor
    · intro h
      rcases t with _ | ⟨p', q'⟩
      · have := congrArg List.length h
        rw [(eo_size _).2.1, (eo_size _).2.1] at this
        simp [size] at this
      · exact ⟨(p', q'), o_inj h, rfl⟩
    · rintro ⟨⟨p', q'⟩, ⟨h1, h2⟩, rfl⟩
      simp only [Set.mem_setOf_eq] at h1 h2 ⊢
      rw [o, o, h1, h2]
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    simp only [node.injEq] at h
    rw [h.1, h.2]

/-- The number of trees with a given even thread: a Motzkin number times the numbers for the
letters "X x" of its word. -/
theorem card_e_node {t : T} (h : t ≠ leaf) : ∃ n, n + 2 * numX (word t) = (word t).length + 1 ∧
    {t' | e t' = e t}.ncard = wprod (fun x => cU [X x]) (word t) * motzkin n := by
  have h1 : {t' | e t' = e t}.ncard = cE (word t) := by
    unfold cE cnt
    congr 1
    ext t'
    exact e_eq_iff h
  rcases gr.closed (word t) with ⟨n, hn, H⟩ | H
  · exact ⟨n, hn, by rw [h1]; exact H 0⟩
  · exfalso
    have h2 : {t' | e t' = e t}.ncard = 0 := by rw [h1]; exact H 0
    rw [Set.ncard_eq_zero (finite_e _)] at h2
    have : t ∈ {t' | e t' = e t} := rfl
    rw [h2] at this
    exact this

theorem prod_wprod {wt : List ℕ → ℕ} {w : Wd}
    (h : ∀ x, X x ∈ w → IsMotzkinProduct (wt x)) : IsMotzkinProduct (wprod wt w) := by
  induction w with
  | nil => exact .one
  | cons l w ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases l with
    | one => exact ih
    | X x => exact (h x (by simp)).mul ih

theorem main_tree (n : ℕ) : ∀ t, size t ≤ n →
    IsMotzkinProduct {t' | e t' = e t}.ncard ∧ IsMotzkinProduct {t' | o t' = o t}.ncard := by
  induction n with
  | zero =>
    intro t ht
    rw [size_eq_zero.1 (Nat.le_zero.1 ht), card_e_leaf, card_o_leaf]
    exact ⟨.one, .one⟩
  | succ n ih =>
    intro t ht
    rcases t with _ | ⟨p, q⟩
    · rw [card_e_leaf, card_o_leaf]
      exact ⟨.one, .one⟩
    · have hs : size (node p q) = size p + size q + 1 := rfl
      constructor
      · obtain ⟨m, _, h⟩ := card_e_node (t := node p q) (by simp)
        rw [h]
        refine IsMotzkinProduct.mul (prod_wprod fun x hx => ?_) (.motz m)
        obtain ⟨s, h1, h2⟩ := (sub_ww (node p q)).2 x hx
        rw [cU_X h2]
        exact (ih s (by omega)).2
      · rw [card_o_node]
        exact (ih p (by omega)).1.mul (ih q (by omega)).2

/-- For every even thread "a", the number of odd threads entangled with "a" is a product of
Motzkin numbers. -/
theorem card_odd_threads (a : Option (List ℕ)) (h : ∃ b, Entangled a b) :
    IsMotzkinProduct {b | Entangled a b}.ncard := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨t, rfl, rfl⟩ := entangled_iff.1 hb
  have h1 : {b | Entangled (e t) b} = o '' {t' | e t' = e t} := by
    ext b
    exact entangled_iff
  have hi : Set.InjOn o {t' | e t' = e t} := fun x hx y hy hxy =>
    eo_inj x y (Eq.trans hx (Eq.symm hy)) hxy
  rw [h1, hi.ncard_image]
  exact (main_tree _ t le_rfl).1

/-- For every odd thread "b", the number of even threads entangled with "b" is a product of
Motzkin numbers. -/
theorem card_even_threads (b : List ℕ) (h : ∃ a, Entangled a b) :
    IsMotzkinProduct {a | Entangled a b}.ncard := by
  obtain ⟨a, hb⟩ := h
  obtain ⟨t, rfl, rfl⟩ := entangled_iff.1 hb
  have h1 : {a | Entangled a (o t)} = e '' {t' | o t' = o t} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_image]
    rw [entangled_iff]
    exact exists_congr fun _ => and_comm
  have hi : Set.InjOn e {t' | o t' = o t} := fun x hx y hy hxy =>
    eo_inj x y hxy (Eq.trans hx (Eq.symm hy))
  rw [h1, hi.ncard_image]
  exact (main_tree _ t le_rfl).2

end Snow
