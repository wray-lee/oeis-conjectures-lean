import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Codes of paths and the relation that will describe the greedy order

A path is coded by a function `a : ℕ → ℕ` sending a slot to a row.  Here only the abstract
properties of such codes are used.
-/

namespace Greedy

/-- The codes: slot `x` exists from the first row `i` with `x < T i` on, it is closed in row `a x`,
and a slot which is open when a later slot is created is closed after it. -/
structure Valid (T : ℕ → ℕ) (n : ℕ) (a : ℕ → ℕ) : Prop where
  le : ∀ x, a x ≤ n
  live : ∀ x, x < T (a x) ∨ a x = n
  nc : ∀ v x, v < x → x < T (a v) → a x ≤ a v

/-- The rows in which the slots below `x` (and `x`) that are open at the creation of `x` are closed;
the last row `n` is always added. -/
def Opt (T : ℕ → ℕ) (n : ℕ) (a : ℕ → ℕ) (x l : ℕ) : Prop :=
  l = n ∨ ∃ v ≤ x, x < T l ∧ a v = l

/-- The order relation on codes. -/
def Rel (T : ℕ → ℕ) (n : ℕ) (a b : ℕ → ℕ) : Prop := ∀ x, Opt T n a x (b x)

variable {T : ℕ → ℕ} {n : ℕ} {a b c : ℕ → ℕ}

lemma Valid.self (ha : Valid T n a) (x : ℕ) : Opt T n a x (a x) :=
  (ha.live x).elim (fun h => Or.inr ⟨x, le_rfl, h, rfl⟩) Or.inl

lemma Valid.min (ha : Valid T n a) {x l : ℕ} (h : Opt T n a x l) : a x ≤ l := by
  rcases h with rfl | ⟨v, hv, h, rfl⟩
  · exact ha.le x
  · rcases hv.eq_or_lt with rfl | hv
    · exact le_rfl
    · exact ha.nc v x hv h

lemma Rel.refl (ha : Valid T n a) : Rel T n a a := ha.self

lemma Rel.trans (h : Rel T n a b) (h' : Rel T n b c) : Rel T n a c := by
  intro x
  rcases h' x with e | ⟨v, hv, hx, e⟩
  · exact Or.inl e
  · rcases h v with e' | ⟨u, hu, -, e'⟩
    · exact Or.inl (e.symm.trans e')
    · exact Or.inr ⟨u, hu.trans hv, hx, e'.trans e⟩

lemma Rel.antisymm (ha : Valid T n a) (hb : Valid T n b) (h : Rel T n a b) (h' : Rel T n b a) :
    a = b :=
  funext fun x => le_antisymm (ha.min (h x)) (hb.min (h' x))

/-- The join of two codes. -/
noncomputable def join (T : ℕ → ℕ) (n : ℕ) (a b : ℕ → ℕ) (x : ℕ) : ℕ :=
  sInf {l | Opt T n a x l ∧ Opt T n b x l}

lemma join_mem (x : ℕ) : Opt T n a x (join T n a b x) ∧ Opt T n b x (join T n a b x) :=
  Nat.sInf_mem (s := {l | Opt T n a x l ∧ Opt T n b x l}) ⟨n, Or.inl rfl, Or.inl rfl⟩

lemma join_le {x l : ℕ} (h : Opt T n a x l) (h' : Opt T n b x l) : join T n a b x ≤ l :=
  Nat.sInf_le ⟨h, h'⟩

lemma Opt.up {v x : ℕ} (h : Opt T n a v (b v)) (hv : v ≤ x) (hx : x < T (b v)) :
    Opt T n a x (b v) :=
  h.imp id fun ⟨u, hu, _, e⟩ => ⟨u, hu.trans hv, hx, e⟩

lemma join_valid : Valid T n (join T n a b) where
  le _ := join_le (Or.inl rfl) (Or.inl rfl)
  live x := (join_mem (a := a) (b := b) x).1.elim Or.inr fun ⟨_, _, h, _⟩ => Or.inl h
  nc v _ hv hx := join_le ((join_mem v).1.up hv.le hx) ((join_mem v).2.up hv.le hx)

lemma join_least (ha : Valid T n a) (hb : Valid T n b) (h : Rel T n a c) (h' : Rel T n b c) :
    Rel T n (join T n a b) c := by
  intro x
  rcases h x with e | ⟨u, hu, hx, e⟩
  · exact Or.inl e
  rcases h' x with e' | ⟨w, hw, -, e'⟩
  · exact Or.inl e'
  rcases le_total w u with hwu | hwu
  · refine Or.inr ⟨u, hu, hx, le_antisymm ?_ ?_⟩
    · exact join_le (Or.inr ⟨u, le_rfl, hu.trans_lt hx, e⟩) (Or.inr ⟨w, hwu, hu.trans_lt hx, e'⟩)
    · exact e ▸ ha.min (join_mem u).1
  · refine Or.inr ⟨w, hw, hx, le_antisymm ?_ ?_⟩
    · exact join_le (Or.inr ⟨u, hwu, hw.trans_lt hx, e⟩) (Or.inr ⟨w, le_rfl, hw.trans_lt hx, e'⟩)
    · exact e' ▸ hb.min (join_mem w).2

/-- If `a` is strictly below `b`, some slot of `a` can be moved while staying below `b`. -/
lemma exists_pick (ha : Valid T n a) (hb : Valid T n b) (h : Rel T n a b) (hne : a ≠ b) :
    ∃ v, a v < n ∧ (∀ u < v, a u ≠ a v) ∧
      ∀ k, a v < k → Rel T n (Function.update a v k) b := by
  classical
  have hlt : ∀ x, a x ≠ b x → a x < b x := fun x hx => lt_of_le_of_ne (ha.min (h x)) hx
  have hex : ∃ i x, a x = i ∧ a x ≠ b x := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    exact ⟨_, x, rfl, hx⟩
  obtain ⟨x, hx, hxb⟩ := Nat.find_spec hex
  have hmin : ∀ y, a y ≠ b y → a x ≤ a y := fun y hy => by
    rw [hx]; exact Nat.find_min' hex ⟨y, rfl, hy⟩
  have hex2 : ∃ v, a v = a x ∧ a v ≠ b v := ⟨x, rfl, hxb⟩
  obtain ⟨hv, hvb⟩ := Nat.find_spec hex2
  have hmin2 : ∀ u, a u = a x → a u ≠ b u → Nat.find hex2 ≤ u := fun u h1 h2 =>
    Nat.find_min' hex2 ⟨h1, h2⟩
  generalize Nat.find hex2 = v at hv hvb hmin2
  rw [← hv] at hmin hmin2
  have hvn : a v < n := (hlt v hvb).trans_le (hb.le v)
  have hvT : v < T (a v) := (ha.live v).resolve_right hvn.ne
  refine ⟨v, hvn, fun u hu e => ?_, fun k hk y => ?_⟩
  · have hub : a u = b u := by
      by_contra hne
      exact absurd (hmin2 u e hne) (not_le.2 hu)
    have := hb.nc u v hu (by rw [← hub, e]; exact hvT)
    have := hlt v hvb
    omega
  · rcases h y with e | ⟨u, hu, hy, e⟩
    · exact Or.inl e
    by_cases huv : u = v
    · subst huv
      have hyy : a y = b y := by
        by_contra hne
        have := hlt y hne
        have := hmin y hne
        omega
      have hyu : y ≠ u := by rintro rfl; exact hvb hyy
      exact Or.inr ⟨y, le_rfl, hy, by rw [Function.update_of_ne hyu, hyy]⟩
    · exact Or.inr ⟨u, hu, hy, by rw [Function.update_of_ne huv, e]⟩

end Greedy
