import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Finite engine for toggle identities on the trapezoid poset `T(4, b)`.

An order ideal is encoded by its row lengths `p₁ ≥ p₂ ≥ p₃ ≥ p₄ ≥ 0`, together with
`B = b + 3 ≥ p₁`.  Every toggle family used here reduces to finitely many comparisons
`xᵢ + k ≤ xⱼ + l` with `|k - l|` bounded by a cap `C`, so truncating each gap of the
chain `0 ≤ p₄ ≤ p₃ ≤ p₂ ≤ p₁ ≤ B` at `C` preserves all of them.  An identity with
weights affine in the state then holds for every `b` as soon as it holds on truncated
states and has zero slope along each truncated gap.
-/

namespace TrapezoidA4

open scoped BigOperators

/-! ### States, atoms, and affine weights -/

/-- State vector: index `0` is the constant zero, `1`-`4` are row lengths, `5` is `b + 3`. -/
def St (p₁ p₂ p₃ p₄ B : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => p₁
  | 2 => p₂
  | 3 => p₃
  | 4 => p₄
  | _ => B

/-- The comparison `x i + k ≤ x j + l`. -/
structure Atom where
  i : ℕ
  k : ℕ
  j : ℕ
  l : ℕ

def Atom.eval (x : ℕ → ℕ) (a : Atom) : Bool := Nat.ble (x a.i + a.k) (x a.j + a.l)

/-- Conjunction of disjunctions of comparisons. -/
def evalCNF (x : ℕ → ℕ) (c : List (List Atom)) : Bool := c.all fun d => d.any (Atom.eval x)

/-- Affine weight `c₀ + c₁ x₁ + ⋯ + c₅ x₅`. -/
structure Aff where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ

def Aff.add (a b : Aff) : Aff :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

def Aff.val (a : Aff) (x : ℕ → ℕ) : ℤ :=
  a.c0 + a.c1 * x 1 + a.c2 * x 2 + a.c3 * x 3 + a.c4 * x 4 + a.c5 * x 5

structure Term where
  w : Aff
  cnf : List (List Atom)

/-- Accumulated weight of the active terms. -/
def total (x : ℕ → ℕ) : List Term → Aff
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | t :: ts => bif evalCNF x t.cnf then t.w.add (total x ts) else total x ts

/-- Value of a list of terms at a state. -/
def value (x : ℕ → ℕ) : List Term → ℤ
  | [] => 0
  | t :: ts => (if evalCNF x t.cnf = true then t.w.val x else 0) + value x ts

theorem total_val (x : ℕ → ℕ) (ts : List Term) : (total x ts).val x = value x ts := by
  induction ts with
  | nil => simp [total, value, Aff.val]
  | cons t ts ih =>
    unfold total value
    cases h : evalCNF x t.cnf
    · simp [ih]
    · simp only [Bool.cond_true, ite_true, ← ih, Aff.val, Aff.add]
      ring

/-! ### Truncation of gaps -/

/-- All comparisons have constants differing by at most the cap. -/
def Atom.bounded (C : ℕ) (a : Atom) : Bool :=
  Nat.ble a.k (a.l + C) && Nat.ble (a.l + 1) (a.k + C)

def boundedTerms (C : ℕ) (ts : List Term) : Bool :=
  ts.all fun t => t.cnf.all fun d => d.all (Atom.bounded C)

/-- State built from the five gaps. -/
def G (a b c d e : ℕ) : ℕ → ℕ := St (a + b + c + d) (a + b + c) (a + b) a (a + b + c + d + e)

theorem atom_trunc {C : ℕ} (a b c d e : ℕ) {t : Atom} (ht : t.bounded C = true) :
    t.eval (G a b c d e) = t.eval (G (min a C) (min b C) (min c C) (min d C) (min e C)) := by
  obtain ⟨i, k, j, l⟩ := t
  simp only [Atom.bounded, Bool.and_eq_true, Nat.ble_eq] at ht
  obtain ⟨h1, h2⟩ := ht
  rw [Bool.eq_iff_iff]
  simp only [Atom.eval, Nat.ble_eq]
  have ha : min a C = a ∨ (C ≤ a ∧ min a C = C) := by omega
  have hb : min b C = b ∨ (C ≤ b ∧ min b C = C) := by omega
  have hc : min c C = c ∨ (C ≤ c ∧ min c C = C) := by omega
  have hd : min d C = d ∨ (C ≤ d ∧ min d C = C) := by omega
  have he : min e C = e ∨ (C ≤ e ∧ min e C = C) := by omega
  generalize min a C = a' at *
  generalize min b C = b' at *
  generalize min c C = c' at *
  generalize min d C = d' at *
  generalize min e C = e' at *
  have key : ∀ i : ℕ, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ ∃ m, i = m + 5 := by
    intro i
    rcases i with _ | _ | _ | _ | _ | m
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))))
  rcases key i with rfl | rfl | rfl | rfl | rfl | ⟨m, rfl⟩ <;>
    rcases key j with rfl | rfl | rfl | rfl | rfl | ⟨m', rfl⟩ <;>
      simp only [G, St] <;> omega

theorem evalCNF_trunc {C : ℕ} (a b c d e : ℕ) {f : List (List Atom)}
    (hf : (f.all fun d => d.all (Atom.bounded C)) = true) :
    evalCNF (G a b c d e) f =
      evalCNF (G (min a C) (min b C) (min c C) (min d C) (min e C)) f := by
  unfold evalCNF
  induction f with
  | nil => rfl
  | cons cl f ih =>
    rw [List.all_cons, Bool.and_eq_true] at hf
    rw [List.all_cons, List.all_cons, ih hf.2]
    congr 1
    have h := hf.1
    clear ih hf
    induction cl with
    | nil => rfl
    | cons t cl ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      rw [List.any_cons, List.any_cons, ih h.2, atom_trunc a b c d e h.1]

theorem total_trunc {C : ℕ} (a b c d e : ℕ) {ts : List Term}
    (hts : boundedTerms C ts = true) :
    total (G a b c d e) ts =
      total (G (min a C) (min b C) (min c C) (min d C) (min e C)) ts := by
  unfold boundedTerms at hts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at hts
    unfold total
    rw [ih hts.2, evalCNF_trunc a b c d e hts.1]

/-- Necessary conditions on the (truncated) gaps of an ideal of `T(4, b)`, `b + 3 ≥ m`. -/
def admissible (C m a b c d e : ℕ) : Bool :=
  (Nat.beq a 0 || Nat.ble 1 b) && (Nat.beq (a + b) 0 || Nat.ble 1 c) &&
  (Nat.beq (a + b + c) 0 || Nat.ble 1 d) && Nat.ble 2 (d + e) && Nat.ble 4 (c + d + e) &&
  Nat.ble 6 (b + c + d + e) &&
  (Nat.ble m (a + b + c + d + e) || Nat.beq a C || Nat.beq b C || Nat.beq c C || Nat.beq d C ||
    Nat.beq e C)

/-- Zero value, and zero slope along each truncated gap. -/
def flat (C a b c d e : ℕ) (L : Aff) : Bool :=
  decide (L.val (G a b c d e) = 0) &&
  (!Nat.beq a C || decide (L.c1 + L.c2 + L.c3 + L.c4 + L.c5 = 0)) &&
  (!Nat.beq b C || decide (L.c1 + L.c2 + L.c3 + L.c5 = 0)) &&
  (!Nat.beq c C || decide (L.c1 + L.c2 + L.c5 = 0)) &&
  (!Nat.beq d C || decide (L.c1 + L.c5 = 0)) &&
  (!Nat.beq e C || decide (L.c5 = 0))

/-- A term may still fire: no clause is refuted by comparisons between known variables. -/
def alive (known : ℕ → Bool) (x : ℕ → ℕ) (t : Term) : Bool :=
  t.cnf.all fun d => d.any fun a => !(known a.i && known a.j) || a.eval x

def known1 (i : ℕ) : Bool := Nat.beq i 0 || Nat.beq i 4
def known2 (i : ℕ) : Bool := known1 i || Nat.beq i 3
def known3 (i : ℕ) : Bool := known2 i || Nat.beq i 2
def known4 (i : ℕ) : Bool := known3 i || Nat.beq i 1

/-- Finite check for a fixed leading gap, discarding dead terms as variables get fixed. -/
def checkRow (C m : ℕ) (ts : List Term) (a : ℕ) : Bool :=
  let t1 := ts.filter (alive known1 (St 0 0 0 a 0))
  (List.range (C + 1)).all fun b =>
    let t2 := t1.filter (alive known2 (St 0 0 (a + b) a 0))
    (List.range (C + 1)).all fun c =>
      let t3 := t2.filter (alive known3 (St 0 (a + b + c) (a + b) a 0))
      (List.range (C + 1)).all fun d =>
        let t4 := t3.filter (alive known4 (St (a + b + c + d) (a + b + c) (a + b) a 0))
        (List.range (C + 1)).all fun e =>
          !admissible C m a b c d e || flat C a b c d e (total (G a b c d e) t4)

theorem total_filter (x : ℕ → ℕ) (p : Term → Bool) (ts : List Term)
    (h : ∀ t, evalCNF x t.cnf = true → p t = true) : total x (ts.filter p) = total x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases hp : p t
    · have he : evalCNF x t.cnf = false := by
        cases he : evalCNF x t.cnf
        · rfl
        · rw [h t he] at hp; cases hp
      rw [List.filter_cons_of_neg (by simp [hp]), ih]
      conv_rhs => unfold total
      rw [he]; rfl
    · rw [List.filter_cons_of_pos hp]
      unfold total
      rw [ih]

theorem alive_of_eval {known : ℕ → Bool} {x y : ℕ → ℕ}
    (hxy : ∀ i, known i = true → x i = y i) (t : Term) (h : evalCNF x t.cnf = true) :
    alive known y t = true := by
  unfold evalCNF at h
  unfold alive
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have h1 := h d hd
  rw [List.any_eq_true] at h1 ⊢
  obtain ⟨a, ha, hev⟩ := h1
  refine ⟨a, ha, ?_⟩
  cases hk : (known a.i && known a.j)
  · rfl
  · rw [Bool.and_eq_true] at hk
    unfold Atom.eval at hev ⊢
    rw [← hxy _ hk.1, ← hxy _ hk.2, hev]
    rfl

/-! ### Toggle families -/

/-- Affine comparison bound `(u, k, l)`: `x u + k ≤ t + l` below, `t + k ≤ x u + l` above. -/
structure Bound where
  u : ℕ
  k : ℕ
  l : ℕ

/-- A one-parameter family of cell sets.  The last cell is `(last, t)`, the others are
`(r, t + o)` for `(r, o) ∈ rest`; the weight is `w0 + wb * B + wt * t`. -/
structure Fam where
  w0 : ℤ
  wb : ℤ
  wt : ℤ
  last : ℕ
  rest : List (ℕ × ℕ)
  lo : Bound
  hi : Bound

/-- Neighbour condition of a cell: `e = 1` for maximal in the ideal, `e = 0` for minimal in
the complement. -/
def sideC (e r : ℕ) : List (List Atom) :=
  if e = 1 then (if r = 4 then [] else [[⟨r, 0, 0, 1⟩, ⟨r + 1, 2, r, 0⟩]])
  else (if r = 1 then [] else [[⟨r, 2, r - 1, 0⟩]])

/-- Pins of the remaining cells, each relative to the preceding one. -/
def pinC (e : ℕ) : ℕ × ℕ → List (ℕ × ℕ) → List (List Atom)
  | _, [] => []
  | q, c :: cs => [⟨c.1, c.1 + q.2, q.1, q.1 + c.2⟩] :: [⟨q.1, q.1 + c.2, c.1, c.1 + q.2⟩] ::
      (sideC e c.1 ++ pinC e c cs)

def Fam.first (f : Fam) : ℕ × ℕ := f.rest.getLastD (f.last, 0)

def Fam.anchor (f : Fam) (u : ℕ) : ℕ × ℕ := if u = 5 then f.first else (f.last, 0)

def Fam.loC (f : Fam) (e : ℕ) : List Atom :=
  [⟨f.lo.u, f.lo.k + (f.anchor f.lo.u).2 + e, (f.anchor f.lo.u).1, (f.anchor f.lo.u).1 + f.lo.l⟩]

def Fam.hiC (f : Fam) (e : ℕ) : List Atom :=
  [⟨(f.anchor f.hi.u).1, (f.anchor f.hi.u).1 + f.hi.k, f.hi.u,
    f.hi.l + (f.anchor f.hi.u).2 + e⟩]

/-- Closed condition for the family to be hit at a state. -/
def Fam.cnf (f : Fam) (e : ℕ) : List (List Atom) :=
  f.loC e :: f.hiC e :: (sideC e f.last ++ pinC e (f.last, 0) f.rest)

/-- Weight at the unique parameter `t = p_last + last - e`. -/
def Fam.aff (f : Fam) (e : ℕ) (s : ℤ) : Aff :=
  ⟨s * (f.w0 + f.wt * ((f.last : ℤ) - e)), s * (if f.last = 1 then f.wt else 0),
    s * (if f.last = 2 then f.wt else 0), s * (if f.last = 3 then f.wt else 0),
    s * (if f.last = 4 then f.wt else 0), s * f.wb⟩

def Fam.term (f : Fam) (e : ℕ) (s : ℤ) : Term := ⟨f.aff e s, f.cnf e⟩

/-- Six near-diagonal cells minus the weighted right-end pairs. -/
def targetFam : List Fam := [
  ⟨1, 0, 0, 1, [], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨1, 0, 0, 1, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 1, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 2, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 2, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-1, 0, 0, 2, [(1, 1)], ⟨5, 0, 1⟩, ⟨5, 1, 0⟩⟩,
  ⟨-2, 0, 0, 3, [(2, 1)], ⟨5, 0, 2⟩, ⟨5, 2, 0⟩⟩,
  ⟨-3, 0, 0, 4, [(3, 1)], ⟨5, 0, 3⟩, ⟨5, 3, 0⟩⟩]

/-- Toggle families whose combination equals `targetFam`. -/
def certFam : List Fam := [
  ⟨1, 0, 0, 4, [(3, 1)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 2)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 4, [(2, 1)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 2)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 3, [(1, 2)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-1, 0, 0, 3, [(2, 1), (1, 2)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 2, [(1, 2)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 2, [(1, 3)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 4, [(1, 1)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(1, 1)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(1, 2)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 2, [(1, 1)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-1, 0, 0, 3, [(2, 1), (1, 2)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨2, 0, 0, 2, [(1, 2)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 2, [(1, 3)], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨1, 0, 0, 3, [(1, 1)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 2, [(1, 1)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 2, [(1, 2)], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨1, 0, 0, 2, [(1, 1)], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1)], ⟨5, 0, 3⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1)], ⟨5, 0, 2⟩, ⟨5, 2, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1)], ⟨5, 0, 3⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 2)], ⟨5, 0, 4⟩, ⟨5, 4, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 3)], ⟨5, 0, 4⟩, ⟨5, 4, 0⟩⟩,
  ⟨1, 0, 0, 3, [(2, 2), (1, 3)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1), (1, 2)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1), (1, 4)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 3, [(2, 2), (1, 4)], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1), (1, 3)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 2), (1, 3)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1), (1, 4)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 3, [(2, 2), (1, 4)], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 2), (1, 3)], ⟨0, 4, 0⟩, ⟨5, 5, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 2), (1, 4)], ⟨0, 4, 0⟩, ⟨5, 5, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 2), (1, 5)], ⟨0, 4, 0⟩, ⟨5, 5, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 3), (1, 4)], ⟨0, 4, 0⟩, ⟨5, 5, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 3), (1, 5)], ⟨0, 4, 0⟩, ⟨5, 5, 0⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1), (1, 2)], ⟨0, 3, 0⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1), (1, 3)], ⟨0, 3, 0⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 4, [(2, 1), (1, 2)], ⟨0, 4, 0⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 4, [(2, 1), (1, 3)], ⟨0, 4, 0⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (1, 2)], ⟨0, 4, 0⟩, ⟨5, 4, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (1, 3)], ⟨0, 4, 0⟩, ⟨5, 4, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 2)], ⟨0, 4, 0⟩, ⟨5, 4, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1), (2, 3)], ⟨0, 4, 0⟩, ⟨5, 4, 0⟩⟩,
  ⟨-1, 0, 0, 4, [(3, 1), (2, 2), (1, 3)], ⟨0, 4, 0⟩, ⟨5, 4, 0⟩⟩,
  ⟨1, 0, 0, 2, [(1, 1)], ⟨0, 3, 0⟩, ⟨5, 1, 0⟩⟩,
  ⟨1, 0, 0, 3, [(1, 1)], ⟨0, 4, 0⟩, ⟨5, 2, 0⟩⟩,
  ⟨1, 0, 0, 4, [(1, 1)], ⟨0, 5, 0⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 3, [(2, 1)], ⟨0, 4, 0⟩, ⟨5, 2, 0⟩⟩,
  ⟨1, 0, 0, 4, [(2, 1)], ⟨0, 5, 0⟩, ⟨5, 3, 0⟩⟩,
  ⟨1, 0, 0, 4, [(3, 1)], ⟨0, 5, 0⟩, ⟨5, 3, 0⟩⟩]

/-- `targetFam` scaled by `b - 4`. -/
def scaledFam : List Fam := [
  ⟨-7, 1, 0, 1, [], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨-7, 1, 0, 1, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨-7, 1, 0, 1, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-7, 1, 0, 2, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨-7, 1, 0, 2, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-7, 1, 0, 3, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨7, -1, 0, 2, [(1, 1)], ⟨5, 0, 1⟩, ⟨5, 1, 0⟩⟩,
  ⟨14, -2, 0, 3, [(2, 1)], ⟨5, 0, 2⟩, ⟨5, 2, 0⟩⟩,
  ⟨21, -3, 0, 4, [(3, 1)], ⟨5, 0, 3⟩, ⟨5, 3, 0⟩⟩]

/-- Single-cell toggles with their affine coefficients. -/
def cellFam : List Fam := [
  ⟨12, -4, 0, 1, [], ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩,
  ⟨25, -7, 0, 1, [], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨22, -6, 0, 1, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨19, -5, 0, 1, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-4, -4, 4, 1, [], ⟨0, 5, 0⟩, ⟨5, 1, 1⟩⟩,
  ⟨9, -3, 0, 2, [], ⟨0, 2, 0⟩, ⟨0, 0, 2⟩⟩,
  ⟨19, -5, 0, 2, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨16, -4, 0, 2, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-7, -3, 4, 2, [], ⟨0, 5, 0⟩, ⟨5, 2, 1⟩⟩,
  ⟨6, -2, 0, 3, [], ⟨0, 3, 0⟩, ⟨0, 0, 3⟩⟩,
  ⟨13, -3, 0, 3, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-10, -2, 4, 3, [], ⟨0, 5, 0⟩, ⟨5, 3, 1⟩⟩,
  ⟨3, -1, 0, 4, [], ⟨0, 4, 0⟩, ⟨0, 0, 4⟩⟩,
  ⟨-13, -1, 4, 4, [], ⟨0, 5, 0⟩, ⟨5, 4, 1⟩⟩]

/-- The four rows of the down-degree, scaled by `4 + b`. -/
def degFam : List Fam := [
  ⟨1, 1, 0, 1, [], ⟨0, 1, 0⟩, ⟨5, 1, 1⟩⟩,
  ⟨1, 1, 0, 2, [], ⟨0, 2, 0⟩, ⟨5, 2, 1⟩⟩,
  ⟨1, 1, 0, 3, [], ⟨0, 3, 0⟩, ⟨5, 3, 1⟩⟩,
  ⟨1, 1, 0, 4, [], ⟨0, 4, 0⟩, ⟨5, 4, 1⟩⟩]

/-- `targetFam` counted by removals, minus the certificate toggles. -/
def termsA : List Term :=
  targetFam.map (fun f => f.term 1 1) ++
    (certFam.map (fun f => f.term 0 (-1)) ++ certFam.map (fun f => f.term 1 1))

/-- `(4 + b) ddeg - 4b - (4 - b) target` minus the single-cell toggles. -/
def termsB : List Term :=
  degFam.map (fun f => f.term 1 1) ++ (⟨⟨12, 0, 0, 0, 0, -4⟩, []⟩ ::
    (scaledFam.map (fun f => f.term 1 1) ++
      (cellFam.map (fun f => f.term 0 (-1)) ++ cellFam.map (fun f => f.term 1 1))))

theorem boundedA : boundedTerms 6 termsA = true := by decide +kernel
theorem boundedB : boundedTerms 7 termsB = true := by decide +kernel

end TrapezoidA4
