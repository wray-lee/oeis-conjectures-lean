import Proofs.PpWord
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Arnoux-Rauzy words over at least three letters do not have property PP

An infinite word has property PP if for infinitely many `n` all its factors of length `n` are
palindrome pairs (Borchert and Rampersad).  A standard episturmian word is given by a directive
sequence `d`: it is the common limit of the words `psi (d 0) (psi (d 1) (... [d n]))`.  If every
letter of `d` occurs infinitely often and there are at least three of them, then only finitely many
lengths have the property.  For the `k`-bonacci word, `k ≥ 3`, the lengths are `0, 1, 2, 4`.
-/

namespace PalPair

open List

variable {α : Type*}

/-- The list `l` is a prefix of the infinite word `w`. -/
def Pre (l : List α) (w : ℕ → α) : Prop := ∀ i (h : i < l.length), l[i] = w i

/-- The list `u` is a factor of the infinite word `w`. -/
def Fac (w : ℕ → α) (u : List α) : Prop := ∃ i, ∀ j (h : j < u.length), u[j] = w (i + j)

/-- The first `n` letters of the directive sequence. -/
def dl (d : ℕ → α) (n : ℕ) : List α := (range n).map d

theorem dl_succ (d : ℕ → α) (n : ℕ) : dl d (n + 1) = dl d n ++ [d n] := by
  simp [dl, range_succ]

theorem dl_add (d : ℕ → α) (n g : ℕ) : ∃ G, dl d (n + g) = dl d n ++ G := by
  induction g with
  | zero => exact ⟨[], by simp⟩
  | succ g ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨G ++ [d (n + g)], by rw [← Nat.add_assoc, dl_succ, hG, append_assoc]⟩

theorem mem_dl {d : ℕ → α} {n : ℕ} {x : α} : x ∈ dl d n ↔ ∃ i < n, d i = x := by
  simp [dl]

theorem Pre.of_prefix {l l' : List α} {w : ℕ → α} (h : l <+: l') (hl : Pre l' w) : Pre l w := by
  obtain ⟨r, rfl⟩ := h
  intro i hi
  rw [← hl i (by rw [length_append]; omega), getElem_append_left hi]

theorem Pre.fac {l u : List α} {w : ℕ → α} (h : u <:+: l) (hl : Pre l w) : Fac w u := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨a.length, fun j hj => ?_⟩
  rw [← hl (a.length + j) (by simp only [length_append]; omega),
    getElem_append_left (by simp only [length_append]; omega),
    getElem_append_right (by omega)]
  simp

theorem Fac.infix {l u : List α} {w : ℕ → α} {i : ℕ} (hl : Pre l w)
    (hu : ∀ j (h : j < u.length), u[j] = w (i + j)) (h : i + u.length ≤ l.length) : u <:+: l := by
  have h1 : u = (l.drop i).take u.length := by
    refine ext_getElem (by rw [length_take, length_drop]; omega) fun j h1 h2 => ?_
    rw [getElem_take, getElem_drop, hu j h1, hl]
  rw [h1]
  exact (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix

/-- A limit of a growing chain of prefixes. -/
theorem pre_limit {A : ℕ → List α} {w : ℕ → α} (hA : ∀ n m, n ≤ m → A n <+: A m)
    (hl : ∀ n, n < (A n).length) (hw : ∀ i, w i = (A i)[i]'(hl i)) (n : ℕ) : Pre (A n) w := by
  intro i hi
  rw [hw]
  rcases Nat.le_total i n with h | h
  · obtain ⟨r, hr⟩ := hA i n h
    simp only [← hr]
    rw [getElem_append_left (hl i)]
  · obtain ⟨r, hr⟩ := hA n i h
    simp only [← hr]
    rw [getElem_append_left hi]

variable [DecidableEq α]

/-- The composition `psi (d 0) ∘ ... ∘ psi (d (n - 1))`. -/
def Phi (d : ℕ → α) : ℕ → List α → List α
  | 0, u => u
  | n + 1, u => Phi d n (psi (d n) u)

/-- `w` is the standard episturmian word with directive sequence `d`. -/
def Directed (d w : ℕ → α) : Prop := ∀ n, Pre (Phi d n [d n]) w

/-- Every letter of the sequence occurs infinitely often. -/
def Recur (d : ℕ → α) : Prop := ∀ n m, ∃ k, m ≤ k ∧ d k = d n

/-- The `n`-th palindromic prefix. -/
abbrev P (d : ℕ → α) (n : ℕ) : List α := S (dl d n) []

theorem Phi_append (d : ℕ → α) (n : ℕ) (u v : List α) :
    Phi d n (u ++ v) = Phi d n u ++ Phi d n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Phi, psi_append, ih]; rfl

theorem length_psi (a : α) (u : List α) : u.length ≤ (psi a u).length := by
  induction u with
  | nil => simp
  | cons b u ih =>
    by_cases h : b = a
    · subst h; rw [psi_cons_self]; simpa using ih
    · rw [psi_cons_ne h]; simp only [length_cons]; omega

theorem length_Phi (d : ℕ → α) (n : ℕ) (u : List α) : u.length ≤ (Phi d n u).length := by
  induction n generalizing u with
  | zero => exact Nat.le_refl _
  | succ n ih => exact (length_psi _ _).trans (ih _)

theorem S_rev (D u : List α) : (S D u).reverse = S D u.reverse := by
  induction D with
  | nil => rfl
  | cons a D ih => rw [S, T_rev, ih, S]

theorem P_succ (d : ℕ → α) (n : ℕ) : P d (n + 1) = S (dl d n) [d n] := by
  rw [P, dl_succ, S_append]; rfl

theorem S_Phi (d : ℕ → α) (n : ℕ) (u : List α) : S (dl d n) u = Phi d n u ++ P d n := by
  induction n generalizing u with
  | zero => simp [dl, S, Phi, P]
  | succ n ih =>
    rw [P_succ, ih [d n], dl_succ, S_append, ih, Phi]
    change Phi d n (psi (d n) u ++ [d n]) ++ _ = _
    rw [Phi_append, append_assoc]

theorem P_step (d : ℕ → α) (n : ℕ) : P d n <+: P d (n + 1) := by
  refine ⟨(Phi d n [d n]).reverse, ?_⟩
  have h : (P d (n + 1)).reverse = P d (n + 1) := S_rev _ _
  have h' : (P d n).reverse = P d n := S_rev _ _
  rw [← h, P_succ, S_Phi, reverse_append, h']

theorem P_mono (d : ℕ → α) {n m : ℕ} (h : n ≤ m) : P d n <+: P d m := by
  induction h with
  | refl => exact prefix_rfl
  | step _ ih => exact ih.trans (P_step d _)

theorem length_P (d : ℕ → α) (n : ℕ) : n ≤ (P d n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := length_Phi d n [d n]
    rw [P_succ, S_Phi, length_append]
    simp only [length_singleton] at this
    omega

theorem Phi_prefix (d : ℕ → α) (n : ℕ) : Phi d n [d n] <+: P d (n + 1) :=
  ⟨P d n, by rw [P_succ, S_Phi]⟩

theorem Phi_step (d : ℕ → α) (n : ℕ) : Phi d (n + 1) [d (n + 1)] =
    Phi d n [d n] ++ if d (n + 1) = d n then [] else Phi d n [d (n + 1)] := by
  rw [Phi]
  split
  · next h => rw [h, psi_cons_self]; simp
  · next h => rw [psi_cons_ne h, ← Phi_append]; rfl

theorem Phi_mono (d : ℕ → α) {n m : ℕ} (h : n ≤ m) : Phi d n [d n] <+: Phi d m [d m] := by
  induction h with
  | refl => exact prefix_rfl
  | step _ ih => exact ih.trans ⟨_, (Phi_step d _).symm⟩

theorem Phi_long {d : ℕ → α} (hv : ∀ m, ∃ k, m ≤ k ∧ d (k + 1) ≠ d k) (L : ℕ) :
    ∃ m, L ≤ (Phi d m [d m]).length := by
  induction L with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk, hne⟩ := hv m
    refine ⟨k + 1, ?_⟩
    have h1 := (Phi_mono d hk).length_le
    have h2 := length_Phi d k [d (k + 1)]
    rw [Phi_step, ite_eq_right hne, length_append]
    simp only [length_singleton] at h2
    omega

theorem Directed.pre_P {d w : ℕ → α} (hw : Directed d w)
    (hv : ∀ m, ∃ k, m ≤ k ∧ d (k + 1) ≠ d k) (n : ℕ) : Pre (P d n) w := by
  obtain ⟨m, hm⟩ := Phi_long hv (P d n).length
  exact Pre.of_prefix (prefix_of_prefix_length_le
    (P_mono d (Nat.le_max_left n (m + 1)))
    ((Phi_prefix d m).trans (P_mono d (Nat.le_max_right n (m + 1)))) hm) (hw m)

/-- Every directive sequence has a standard episturmian word. -/
theorem exists_directed (d : ℕ → α) : ∃ w, Directed d w := by
  have hl : ∀ n, n < (P d (n + 1)).length := fun n => length_P d (n + 1)
  refine ⟨fun i => (P d (i + 1))[i]'(hl i), fun n => Pre.of_prefix (Phi_prefix d n) ?_⟩
  exact pre_limit (A := fun n => P d (n + 1)) (fun n m h => P_mono d (by omega)) hl
    (fun _ => rfl) n

omit [DecidableEq α] in
theorem Recur.vary {d : ℕ → α} (hd : Recur d) {i j : ℕ} (hij : d i ≠ d j) (m : ℕ) :
    ∃ k, m ≤ k ∧ d (k + 1) ≠ d k := by
  by_contra hcon
  have h1 : ∀ k, m ≤ k → d (k + 1) = d k := fun k hk => by
    by_contra h; exact hcon ⟨k, hk, h⟩
  have h2 : ∀ k, m ≤ k → d k = d m := fun k hk => by
    induction hk with
    | refl => rfl
    | step h ih => rw [h1 _ h, ih]
  obtain ⟨k, hk, h3⟩ := hd i m
  obtain ⟨l, hl, h4⟩ := hd j m
  exact hij (by rw [← h3, ← h4, h2 k hk, h2 l hl])

/-- The extended palindromic prefixes occur in the word. -/
theorem S_letter_infix {d : ℕ → α} (hd : Recur d) (n i : ℕ) :
    ∃ N, S (dl d n) [d i] <:+: P d N := by
  obtain ⟨k, hk, h⟩ := hd i n
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨G, hG⟩ := dl_add d n g
  refine ⟨n + g + 1, ?_⟩
  rw [P_succ, hG, S_append, h]
  refine S_infix _ (IsInfix.trans ?_ (S_cons G [] (d i)))
  exact IsPrefix.isInfix ⟨S G [], rfl⟩

/-- For every length there is a factor that is not a palindrome pair, except possibly after a
palindromic prefix that comes from at most two letters. -/
theorem exists_factor {d w : ℕ → α} (hw : Directed d w) (hd : Recur d) {i j k : ℕ}
    (hij : d i ≠ d j) (hik : d i ≠ d k) (hjk : d j ≠ d k) (n : ℕ) :
    (∃ u, Fac w u ∧ u.length = n + 1 ∧ ¬ PP u) ∨
      ∃ r, n = (P d r).length ∧ ¬ Three (dl d r) := by
  have hP := hw.pre_P (hd.vary hij)
  have hF : ∀ m t u, u <:+: S (dl d m) [d t] → Fac w u := fun m t u hu => by
    obtain ⟨N, hN⟩ := S_letter_infix hd m t
    exact Pre.fac (hu.trans hN) (hP N)
  have hlen : ((P d n).take n).length = n := length_take_of_le (length_P d n)
  rcases prefix_cases (dl d n) ((P d n).take n) (take_prefix _ _) with ⟨E, hE, h⟩ | ⟨a, b, h⟩
  · have hE' : E = dl d E.length := by
      have h1 := hE.length_le
      rw [prefix_iff_eq_take.1 hE]
      simp only [dl, length_map, length_range] at h1 ⊢
      rw [← map_take, take_range, length_map, length_range]
    by_cases h3 : Three E
    · left
      obtain ⟨y, hy, u, h4, h5, h6⟩ := shift_word h3
      rw [hE'] at hy h4
      obtain ⟨t, -, rfl⟩ := mem_dl.1 hy
      exact ⟨u, hF _ t u h4, by rw [h5, ← h, hlen], h6⟩
    · right
      exact ⟨E.length, by rw [P, ← hE', ← h, hlen], by rw [← hE']; exact h3⟩
  · left
    obtain ⟨t, ha, hb⟩ : ∃ t, d t ≠ a ∧ d t ≠ b := by
      by_contra hcon
      have hc : ∀ t, d t = a ∨ d t = b := fun t => by
        by_contra h; exact hcon ⟨t, fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩
      rcases hc i with h1 | h1 <;> rcases hc j with h2 | h2 <;> rcases hc k with h3 | h3 <;>
        first
        | exact hij (h1.trans h2.symm)
        | exact hik (h1.trans h3.symm)
        | exact hjk (h2.trans h3.symm)
    refine ⟨d t :: (P d n).take n, hF n t _ (IsInfix.trans ?_ (S_cons (dl d n) [] (d t))),
      by rw [length_cons, hlen], fun hp => (h (d t) ha hb).2 0 ?_⟩
    · exact IsPrefix.isInfix ((cons_prefix_cons).2 ⟨rfl, take_prefix _ _⟩)
    · exact hp.rot (isRotated_append (l := [d t]))

/-- **Main theorem.** A standard episturmian word with at least three letters, each occurring
infinitely often in the directive sequence, does not have property PP: only for finitely many
`n` are all factors of length `n` palindrome pairs. -/
theorem finite_PP {d w : ℕ → α} (hw : Directed d w) (hd : Recur d) {i j k : ℕ}
    (hij : d i ≠ d j) (hik : d i ≠ d k) (hjk : d j ≠ d k) :
    {n | ∀ u, Fac w u → u.length = n → PP u}.Finite := by
  refine (Set.finite_Iic ((P d (i + j + k + 1)).length + 1)).subset fun n hn => ?_
  rcases n with - | n
  · exact Nat.zero_le _
  rcases exists_factor hw hd hij hik hjk n with ⟨u, h1, h2, h3⟩ | ⟨r, h1, h2⟩
  · exact absurd (hn u h1 h2) h3
  · have hr : r ≤ i + j + k + 1 := by
      by_contra hcon
      exact h2 ⟨d i, mem_dl.2 ⟨i, by omega, rfl⟩, d j, mem_dl.2 ⟨j, by omega, rfl⟩,
        d k, mem_dl.2 ⟨k, by omega, rfl⟩, hij, hik, hjk⟩
    have := (P_mono d hr).length_le
    simp only [Set.mem_Iic]
    omega

/-! ### The `k`-bonacci words -/

/-- The `k`-bonacci morphism for `k = m + 3`: `i ↦ 0 (i + 1)` for `i < k - 1` and `k - 1 ↦ 0`. -/
def bonMor (m : ℕ) (u : List (Fin (m + 3))) : List (Fin (m + 3)) :=
  u.flatMap fun i => if i = Fin.last (m + 2) then [0] else [0, i + 1]

/-- The successor modulo `k`, iterated on `0`. -/
def cyc (m : ℕ) (n : ℕ) : Fin (m + 3) := (fun i => i + 1)^[n] 0

theorem cyc_succ (m n : ℕ) : cyc m (n + 1) = cyc m n + 1 := Function.iterate_succ_apply' _ _ _

theorem cyc_val (m n : ℕ) : (cyc m n).val = n % (m + 3) := by
  induction n with
  | zero => simp [cyc]
  | succ n ih => rw [cyc_succ, Fin.val_add, ih]; simp [Nat.add_mod]

theorem cyc_recur (m : ℕ) : Recur (cyc m) := fun n l =>
  ⟨n + (m + 3) * l, by have := Nat.le_mul_of_pos_left l (show 0 < m + 3 by omega); omega,
    Fin.ext (by rw [cyc_val, cyc_val, Nat.add_mul_mod_self_left])⟩

theorem cyc_ne {m i j : ℕ} (hi : i < 3) (hj : j < 3) (h : i ≠ j) : cyc m i ≠ cyc m j := by
  intro h1
  have h2 := congrArg Fin.val h1
  rw [cyc_val, cyc_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact h h2

theorem map_psi {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f) (a : α)
    (u : List α) : (psi a u).map f = psi (f a) (u.map f) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    by_cases h : b = a
    · subst h; rw [psi_cons_self, map_cons, map_cons, psi_cons_self, ih]
    · rw [psi_cons_ne h, map_cons, map_cons, map_cons, psi_cons_ne (hf.ne h), ih]

theorem bonMor_eq (m : ℕ) (u : List (Fin (m + 3))) :
    bonMor m u = psi 0 (u.map fun i => i + 1) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have h1 : bonMor m (i :: u) =
        (if i = Fin.last (m + 2) then [0] else [0, i + 1]) ++ bonMor m u := by simp [bonMor]
    rw [h1, ih, map_cons]
    by_cases h : i = Fin.last (m + 2)
    · subst h
      rw [ite_eq_left rfl, Fin.last_add_one, psi_cons_self]; rfl
    · have h2 : i + 1 ≠ 0 := fun h3 => h (by
        have h4 := congrArg Fin.val h3
        have h5 := i.isLt
        rw [Fin.val_add_one] at h4
        split at h4
        · assumption
        · simp at h4)
      rw [ite_eq_right h, psi_cons_ne h2]; rfl

theorem bonMor_iter (m n : ℕ) (u : List (Fin (m + 3))) :
    (bonMor m)^[n] u = Phi (cyc m) n (u.map (fun i => i + 1)^[n]) := by
  induction n generalizing u with
  | zero => simp [Phi]
  | succ n ih =>
    have hinj : Function.Injective (fun i : Fin (m + 3) => i + 1) := add_left_injective 1
    rw [Function.iterate_succ_apply, ih, bonMor_eq, map_psi (hinj.iterate n), map_map, Phi]
    rfl

theorem bon_eq (m n : ℕ) : (bonMor m)^[n] [0] = Phi (cyc m) n [cyc m n] := bonMor_iter m n [0]

theorem bon_length (m n : ℕ) : n < ((bonMor m)^[n] [0]).length := by
  rw [bon_eq]
  induction n with
  | zero => simp [Phi]
  | succ n ih =>
    have h : cyc m (n + 1) ≠ cyc m n := by
      rw [cyc_succ]
      intro h
      have h1 := congrArg Fin.val h
      have h2 := (cyc m n).isLt
      rw [Fin.val_add_one] at h1
      split at h1
      · next h3 => rw [h3] at h1; simp at h1
      · omega
    have h2 := length_Phi (cyc m) n [cyc m (n + 1)]
    rw [Phi_step, ite_eq_right h, length_append]
    simp only [length_singleton] at h2
    omega

/-- The `k`-bonacci word for `k = m + 3`, the fixed point of `bonMor m` that starts with `0`. -/
def bon (m : ℕ) (i : ℕ) : Fin (m + 3) := ((bonMor m)^[i] [0])[i]'(bon_length m i)

theorem bon_pre (m n : ℕ) : Pre ((bonMor m)^[n] [0]) (bon m) :=
  pre_limit (fun n k h => by rw [bon_eq, bon_eq]; exact Phi_mono _ h) (bon_length m)
    (fun _ => rfl) n

theorem bon_directed (m : ℕ) : Directed (cyc m) (bon m) := fun n => bon_eq m n ▸ bon_pre m n

omit [DecidableEq α] in
theorem pp_short : ∀ {u : List α}, u.length ≤ 2 → PP u
  | [], _ => ⟨[], [], rfl, rfl, rfl⟩
  | [x], _ => ⟨[x], [], rfl, rfl, rfl⟩
  | [x, y], _ => ⟨[x], [y], rfl, rfl, rfl⟩
  | _ :: _ :: _ :: _, h => by simp at h

theorem desub {a p t : α} (hp : p ≠ a) (ht : t ≠ a) (v : List α)
    (h : [p, a, a, t] <:+: T a v) : [p, a, t] <:+: v := by
  induction v with
  | nil =>
    have := h.length_le
    simp [T] at this
  | cons e v ih =>
    by_cases he : e = a
    · subst he
      rw [T_cons_self, infix_cons_iff, cons_prefix_cons] at h
      rcases h with h | h
      · exact absurd h.1 hp
      · exact infix_cons (ih h)
    · rw [T_cons_ne he, infix_cons_iff, infix_cons_iff, cons_prefix_cons,
        cons_prefix_cons (a := p) (b := e)] at h
      rcases h with h | ⟨h1, h⟩ | h
      · exact absurd h.1 hp
      · subst h1
        rcases v with - | ⟨f, v⟩
        · have := h.length_le
          simp [T] at this
        by_cases hf : f = a
        · subst hf
          rw [T_cons_self, cons_prefix_cons] at h
          have h := h.2
          rcases v with - | ⟨g, v⟩
          · have := h.length_le
            simp [T] at this
          by_cases hg : g = f
          · subst hg
            obtain ⟨s, hs⟩ := T_head g v
            rw [T_cons_self, cons_prefix_cons, hs, cons_prefix_cons] at h
            exact absurd h.2.1 ht
          · rw [T_cons_ne hg, cons_prefix_cons, cons_prefix_cons] at h
            rw [h.2.1]
            exact IsPrefix.isInfix ⟨v, rfl⟩
        · rw [T_cons_ne hf, cons_prefix_cons, cons_prefix_cons] at h
          exact absurd h.2.1.symm hf
      · exact infix_cons (ih h)

/-- Factors of length four are palindrome pairs when the first two directive letters differ. -/
theorem pp_four {a b : α} (hab : a ≠ b) {v u : List α} (hu : u <:+: T a (T b v))
    (h4 : u.length = 4) : PP u := by
  obtain ⟨p, q, r, t, rfl⟩ : ∃ p q r t, u = [p, q, r, t] := by
    rcases u with - | ⟨p, - | ⟨q, - | ⟨r, - | ⟨t, - | ⟨s, u⟩⟩⟩⟩⟩ <;> simp at h4
    exact ⟨p, q, r, t, rfl⟩
  have h1 : p = a ∨ q = a := by
    by_contra h
    exact noadj (fun h1 => h (Or.inl h1)) (fun h1 => h (Or.inr h1)) _
      (IsInfix.trans ⟨[], [r, t], rfl⟩ hu)
  have h2 : q = a ∨ r = a := by
    by_contra h
    exact noadj (fun h1 => h (Or.inl h1)) (fun h1 => h (Or.inr h1)) _
      (IsInfix.trans ⟨[p], [t], rfl⟩ hu)
  have h3 : r = a ∨ t = a := by
    by_contra h
    exact noadj (fun h1 => h (Or.inl h1)) (fun h1 => h (Or.inr h1)) _
      (IsInfix.trans ⟨[p, q], [], rfl⟩ hu)
  by_cases hq : q = a
  · by_cases ht : t = a
    · subst hq; subst ht; exact ⟨[p], [_, r, _], rfl, rfl, rfl⟩
    · have hr := h3.resolve_right ht
      by_cases hp : p = a
      · subst hp; subst hr; exact ⟨[r, q, r], [t], by simp, rfl, rfl⟩
      · subst hq; subst hr
        have h5 := desub hp ht _ hu
        have hpb : p = b := by
          by_contra h
          exact noadj h hab v (IsInfix.trans ⟨[], [t], rfl⟩ h5)
        have htb : t = b := by
          by_contra h
          exact noadj hab h v (IsInfix.trans ⟨[p], [], rfl⟩ h5)
        subst hpb; subst htb
        exact ⟨[t, r, r, t], [], rfl, rfl, rfl⟩
  · have hp := h1.resolve_right hq
    have hr := h2.resolve_left hq
    subst hp; subst hr
    exact ⟨[r, q, r], [t], rfl, rfl, rfl⟩

/-- **The `k`-bonacci words, `k = m + 3 ≥ 3`.** All factors of length `n` are palindrome pairs if
and only if `n` is `0`, `1`, `2` or `4`.  The case `m = 0` is the Tribonacci word. -/
theorem bon_iff (m n : ℕ) :
    (∀ u, Fac (bon m) u → u.length = n → PP u) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 := by
  have h01 : cyc m 0 ≠ cyc m 1 := cyc_ne (by omega) (by omega) (by omega)
  have h02 : cyc m 0 ≠ cyc m 2 := cyc_ne (by omega) (by omega) (by omega)
  have h12 : cyc m 1 ≠ cyc m 2 := cyc_ne (by omega) (by omega) (by omega)
  have hP2 : dl (cyc m) 2 = [cyc m 0, cyc m 1] := rfl
  constructor
  · intro h
    rcases n with - | n
    · exact Or.inl rfl
    rcases exists_factor (bon_directed m) (cyc_recur m) h01 h02 h12 n with
      ⟨u, h1, h2, h3⟩ | ⟨r, h1, h2⟩
    · exact absurd (h u h1 h2) h3
    · have hr : r < 3 := by
        by_contra hcon
        exact h2 ⟨_, mem_dl.2 ⟨0, by omega, rfl⟩, _, mem_dl.2 ⟨1, by omega, rfl⟩,
          _, mem_dl.2 ⟨2, by omega, rfl⟩, h01, h02, h12⟩
      have l0 : (P (cyc m) 0).length = 0 := rfl
      have l1 : (P (cyc m) 1).length = 1 := rfl
      have l2 : (P (cyc m) 2).length = 3 := by
        change (T (cyc m 0) [cyc m 1]).length = 3
        rw [T_cons_ne h01.symm]; rfl
      interval_cases r <;> omega
  · intro h u hu hn
    by_cases h4 : n = 4
    · obtain ⟨i, hi⟩ := hu
      have hN := length_P (cyc m) (2 + (i + 4))
      have h5 := Fac.infix ((bon_directed m).pre_P ((cyc_recur m).vary h01) (2 + (i + 4))) hi
        (by omega)
      obtain ⟨G, hG⟩ := dl_add (cyc m) 2 (i + 4)
      rw [P, hG, S_append, hP2] at h5
      exact pp_four h01 h5 (hn.trans h4)
    · exact pp_short (by omega)

/-- **Conjecture 20 of Borchert and Rampersad** for all `k`-bonacci words with `k ≥ 3`. -/
theorem bon_not_PP (m : ℕ) : {n | ∀ u, Fac (bon m) u → u.length = n → PP u}.Finite :=
  finite_PP (bon_directed m) (cyc_recur m) (cyc_ne (i := 0) (j := 1) (by omega) (by omega)
    (by omega)) (cyc_ne (i := 0) (j := 2) (by omega) (by omega) (by omega))
    (cyc_ne (i := 1) (j := 2) (by omega) (by omega) (by omega))

end PalPair
