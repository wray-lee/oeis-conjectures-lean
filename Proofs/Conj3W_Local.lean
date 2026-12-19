import Proofs.Conj3W_Model
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup

/-!
# Beluhov Conjecture 3, alpha = 3: local tables (group B)

- `w3_rows`, `w3_enum`: enumerator completeness and duplicate-freeness.
- `w3_masks_inj`, `w3_letters`: admissible letter occurrences.
- `w3_return`: return states.
- `w3_ports`, `w3_extend`, `w3_ghost`: interface colouring.
-/

namespace Leaper

def w3OK (p : w3Spec) (m : ℕ) : Prop := m < 2^(2*p.1) ∧
  ∀ i < p.1, ∀ s < 2, m.testBit (2*i+s) = true → s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s

def w3Out (m i : ℕ) : ℕ := (m.testBit (2*i)).toNat + (m.testBit (2*i+1)).toNat

def w3Pairs (h : ℕ) : Finset (ℕ × ℕ) := (Finset.range h).product (Finset.range 2)

def w3In (p : w3Spec) (m j : ℕ) : ℕ := ((w3Pairs p.1).filter fun e =>
  m.testBit (2*e.1+e.2) = true ∧ e.1+p.2.2 = j+e.2).card

def w3Next (p : w3Spec) (m : ℕ) : List ℕ := (List.range p.2.1).map (w3In p m)

def w3Row (p : w3Spec) (z : List ℕ) (m : ℕ) : Prop := w3OK p m ∧ z.length = p.1 ∧
  ∀ i < p.1, z[i]?.getD 0 + w3Out m i = 2

def w3Run : List w3Spec → List ℕ → List ℕ → List ℕ → Prop
  | [], z, [], y => z = y
  | p::ps, z, m::ms, y => w3Row p z m ∧ w3Run ps (w3Next p m) ms y
  | _, _, _, _ => False

/-! Executable enumerators. -/

def w3OKb (p : w3Spec) (m : ℕ) : Bool :=
  Nat.blt m (2^(2*p.1)) &&
    (List.range p.1).all fun i =>
      (List.range 2).all fun s =>
        !m.testBit (2*i+s) || (Nat.ble s (i+p.2.2) && Nat.blt (i+p.2.2) (p.2.1+s))

def w3Rowb (p : w3Spec) (z : List ℕ) (m : ℕ) : Bool :=
  Nat.ble p.1 z.length && Nat.ble z.length p.1 && w3OKb p m &&
    (List.range p.1).all fun i => z[i]?.getD 0 + w3Out m i == 2

def w3Rows (p : w3Spec) (z : List ℕ) : List ℕ :=
  (List.range (2^(2*p.1))).filter (w3Rowb p z)

def w3Enum : List w3Spec → List ℕ → List (List ℕ × List ℕ)
  | [], z => [([], z)]
  | p :: ps, z =>
    (w3Rows p z).flatMap fun m => (w3Enum ps (w3Next p m)).map fun q => ((m :: q.1), q.2)

theorem w3OKb_iff (p : w3Spec) (m : ℕ) : w3OKb p m = true ↔ w3OK p m := by
  simp only [w3OKb, w3OK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, ?_⟩
    intro i hi s hs hbit
    rcases hall i hi s hs with h | ⟨h1, h2⟩
    · simp [hbit] at h
    · exact ⟨h1, h2⟩
  · rintro ⟨hm, hok⟩
    refine ⟨hm, ?_⟩
    intro i hi s hs
    by_cases hb : m.testBit (2*i+s) = true
    · exact Or.inr (hok i hi s hs hb)
    · left; simpa using hb

theorem w3Rowb_iff (p : w3Spec) (z : List ℕ) (m : ℕ) : w3Rowb p z m = true ↔ w3Row p z m := by
  simp only [w3Rowb, w3Row, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq, w3OKb_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h3, by omega, h4⟩
  · rintro ⟨h3, hlen, h4⟩
    exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩

theorem w3_rows (p : w3Spec) (z : List ℕ) :
    (w3Rows p z).Nodup ∧ ∀ m, m ∈ w3Rows p z ↔ w3Row p z m := by
  refine ⟨List.Nodup.filter _ List.nodup_range, fun m => ?_⟩
  rw [w3Rows, List.mem_filter, List.mem_range, w3Rowb_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem w3_enum (ps : List w3Spec) (z : List ℕ) : (w3Enum ps z).Nodup ∧
    ∀ ms y, (ms, y) ∈ w3Enum ps z ↔ w3Run ps z ms y := by
  induction ps generalizing z with
  | nil =>
    constructor
    · simp [w3Enum]
    · intro ms y
      cases ms <;> simp [w3Enum, w3Run, eq_comm]
  | cons p ps ih =>
    have hasm : ∀ (m : ℕ) (q1 q2 : List ℕ × List ℕ),
        ((m :: q1.1 : List ℕ), q1.2) = ((m :: q2.1 : List ℕ), q2.2) → q1 = q2 := by
      intro m q1 q2 h
      obtain ⟨a1, b1⟩ := q1
      obtain ⟨a2, b2⟩ := q2
      simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact Prod.ext h.1.2 h.2
    constructor
    · rw [w3Enum, List.nodup_flatMap]
      refine ⟨fun m _ => ?_, ?_⟩
      · exact (List.nodup_map_iff (f := fun q : List ℕ × List ℕ => (m :: q.1, q.2))
          (fun a b h => hasm m a b h)).mpr (ih _).1
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [Function.onFun, List.disjoint_left]
        intro x hx1 hx2
        rw [List.mem_map] at hx1 hx2
        obtain ⟨q1, _, hq1⟩ := hx1
        obtain ⟨q2, _, hq2⟩ := hx2
        have hEq : ((w3Rows p z)[i] :: q1.1 : List ℕ) =
            ((w3Rows p z)[j] :: q2.1 : List ℕ) := by
          have e1 : (Prod.fst ((w3Rows p z)[i] :: q1.1, q1.2)) = (w3Rows p z)[i] :: q1.1 := rfl
          have e2 : (Prod.fst ((w3Rows p z)[j] :: q2.1, q2.2)) = (w3Rows p z)[j] :: q2.1 := rfl
          rw [← e1, ← e2, congrArg Prod.fst hq1, congrArg Prod.fst hq2]
        exact absurd ((List.Nodup.getElem_inj_iff (w3_rows p z).1).mp (List.cons.inj hEq).1)
          (by omega)
    · intro ms y
      rw [w3Enum, List.mem_flatMap]
      cases ms with
      | nil =>
        constructor
        · rintro ⟨m, _, hmem⟩
          simp at hmem
        · intro h
          simp [w3Run] at h
      | cons m ms =>
        constructor
        · rintro ⟨m', hm', hmem⟩
          simp only [List.mem_map] at hmem
          obtain ⟨q, hq, hqe⟩ := hmem
          simp only [Prod.mk.injEq, List.cons.injEq] at hqe
          obtain ⟨⟨hm, hq1⟩, hq2⟩ := hqe
          subst hm
          refine ⟨(w3_rows p z).2 m' |>.mp hm', ?_⟩
          simpa [hq1, hq2] using (ih _).2 q.1 q.2 |>.mp hq
        · rintro ⟨hrow, hrun⟩
          refine ⟨m, (w3_rows p z).2 m |>.mpr hrow, ?_⟩
          simp only [List.mem_map]
          exact ⟨(ms, y), (ih _).2 ms y |>.mpr hrun, rfl⟩




theorem w3_masks_inj : Function.Injective w3Masks := by
  intro a b h
  revert a b
  decide

def w3BLetter (b : Bool) (ms : List ℕ) : Bool :=
  (List.finRange 11).any fun l => (decide (l = 10) == b) && (w3Masks l == ms)



theorem w3_shift_enum (b : Bool) :
    ∀ q ∈ w3Enum (w3Shift b) [1,1,1], q.2 = [1,1,1] → w3BLetter b q.1 = true := by
  cases b <;> decide

theorem w3_mask_mem (l : w3Letter) :
    (w3Masks l, [1,1,1]) ∈ w3Enum (w3Shift (decide (l = 10))) [1,1,1] := by
  revert l
  decide

def w3RunL (ps : List w3Spec) (z ms y : List ℕ) : Bool :=
  (w3Enum ps z).any fun q => q.1 == ms && q.2 == y

theorem w3RunL_iff (ps : List w3Spec) (z ms y : List ℕ) :
    w3RunL ps z ms y = true ↔ w3Run ps z ms y := by
  rw [w3RunL, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hqe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have := (w3_enum ps z).2 q.1 q.2 |>.mp hq
    rw [h1, h2] at this
    exact this
  · intro h
    exact ⟨(ms, y), (w3_enum ps z).2 ms y |>.mpr h, by simp⟩

theorem w3_letters (b : Bool) (ms : List ℕ) :
    w3Run (w3Shift b) [1,1,1] ms [1,1,1] ↔
    ∃! l : w3Letter, decide (l = 10) = b ∧ w3Masks l = ms := by
  constructor
  · intro h
    rw [← w3RunL_iff] at h
    rw [w3RunL, List.any_eq_true] at h
    obtain ⟨q, hq, hqe⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have hmem : (ms, [1,1,1]) ∈ w3Enum (w3Shift b) [1,1,1] := by
      have e : (ms, [1,1,1]) = q := Prod.ext h1.symm h2.symm
      rw [e]; exact hq
    have hB := w3_shift_enum b (ms, [1,1,1]) hmem rfl
    rw [w3BLetter, List.any_eq_true] at hB
    obtain ⟨l, _, hl⟩ := hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨hl10, hlm⟩ := hl
    refine ⟨l, ⟨hl10, hlm⟩, ?_⟩
    intro l' hl'
    exact w3_masks_inj (hl'.2.trans hlm.symm)
  · rintro ⟨l, ⟨hl10, hlm⟩, hu⟩
    have hmem : (w3Masks l, [1,1,1]) ∈ w3Enum (w3Shift b) [1,1,1] := by
      rw [← hl10]; exact w3_mask_mem l
    rw [← w3RunL_iff, w3RunL, List.any_eq_true]
    exact ⟨(w3Masks l, [1,1,1]), hmem, by simp [hlm]⟩

/-- Return-state table (L3). -/
def w3Ends (z : List ℕ) : Prop := ∃ i ≤ 2, ∃ j ≤ 2, z = [1,i,j,1]

def w3Clean (z : List ℕ) : Prop := z = [1,0,1,1] ∨ z = [1,1,0,1]

def w3EndList : List (List ℕ) :=
  (List.range 3).flatMap fun i => (List.range 3).map fun j => [1,i,j,1]

theorem w3Ends_mem {z : List ℕ} : w3Ends z ↔ z ∈ w3EndList := by
  simp only [w3Ends, w3EndList, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, by omega, j, by omega, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, by omega, j, by omega, rfl⟩

def w3CleanB (z : List ℕ) : Bool := z == [1,0,1,1] || z == [1,1,0,1]

theorem w3CleanB_iff (z : List ℕ) : w3CleanB z = true ↔ w3Clean z := by
  simp [w3CleanB, w3Clean]

def w3RetOK (b : Bool) (z y ms : List ℕ) : Bool :=
  z.sum + y.sum == 6 &&
  (!(z.sum == 2) || (!b && y == [1,1,1,1])) &&
  (!(z.sum == 3) || (w3CleanB z && w3CleanB y &&
    w3RunL (w3Steps b).dropLast z ms.dropLast [1,1,1]))

theorem w3_return_tab (b : Bool) :
    w3EndList.all (fun z => (w3Enum (w3Steps b) z).all fun q =>
      w3EndList.all fun y => (q.2 != y) || w3RetOK b z y q.1) = true := by
  cases b <;> decide

theorem w3_return {b : Bool} {z ms y : List ℕ} (hz : w3Ends z) (hy : w3Ends y)
    (h : w3Run (w3Steps b) z ms y) : z.sum + y.sum = 6 ∧
    (z.sum = 2 → b = false ∧ y = [1,1,1,1]) ∧
    (z.sum = 3 → w3Clean z ∧ w3Clean y ∧
      w3Run (w3Steps b).dropLast z ms.dropLast [1,1,1]) := by
  have hz' := w3Ends_mem.mp hz
  have hy' := w3Ends_mem.mp hy
  have hmem : (ms, y) ∈ w3Enum (w3Steps b) z := (w3_enum _ _).2 ms y |>.mpr h
  have htab := w3_return_tab b
  rw [List.all_eq_true] at htab
  have h1 := htab z hz'
  rw [List.all_eq_true] at h1
  have h2 := h1 (ms, y) hmem
  rw [List.all_eq_true] at h2
  have h3 := h2 y hy'
  have hok : w3RetOK b z y ms = true := by
    simpa using h3
  simp only [w3RetOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, w3CleanB_iff, w3RunL_iff] at hok
  refine ⟨hok.1.1, ?_, ?_⟩
  · intro hz2
    rcases hok.1.2 with h | h
    · rw [hz2] at h; simp at h
    · exact h
  · intro hz3
    rcases hok.2 with h | h
    · rw [hz3] at h; simp at h
    · exact ⟨h.1.1, h.1.2, h.2⟩



def w3Flat (ps : List w3Spec) (ms : List ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ k p m, ps[k]? = some p → ms[k]? = some m → ∀ i < p.1, ∀ s < 2,
    m.testBit (2*i+s) = true → f k i = f (k+1) (i+p.2.2-s)
def w3Pair (t : Bool) (f : ℕ → Bool) := f 1 = f (if t then 2 else 0)
def w3Free (t : Bool) := if t then 0 else 2
def w3Ports (l : w3Letter) (a b : ℕ → Bool) := w3Pair (w3Left l) a ∧ w3Pair (w3Right l) b ∧
  a (w3Free (w3Left l)) = b (w3Free (w3Right l))

set_option maxRecDepth 8192 in
private theorem w3Gap (b : Bool) :
    ∀ q ∈ w3Enum (w3Steps false ++ w3Steps b) [1,0,0,1],
      q.2 = [1,0,0,1] → q.1[1]? = some 0 ∧ 1 < q.1.length := by
  cases b <;> decide

theorem w3_ghost (b : Bool) (ms : List ℕ)
    (h : w3Run (w3Steps false ++ w3Steps b) [1,0,0,1] ms [1,0,0,1]) (a c : Bool) :
    ∃ f, w3Flat (w3Steps false ++ w3Steps b) ms f ∧ f 0 0 = a ∧ f 0 3 = a ∧
      f ms.length 0 = c ∧ f ms.length 3 = c := by
  obtain ⟨hg, hl⟩ := w3Gap b (ms, [1,0,0,1]) (((w3_enum _ _).2 _ _).mpr h) rfl
  change ms[1]? = some 0 at hg
  change 1 < ms.length at hl
  refine ⟨fun k _ => if k ≤ 1 then a else c, ?_, rfl, rfl, ?_, ?_⟩
  · intro k p m _ hm i _ s _ hb
    by_cases hk : k = 1
    · subst k
      rw [hg] at hm
      cases hm
      simp at hb
    · dsimp
      split <;> split <;> first | rfl | omega
  · simp [show ¬ms.length ≤ 1 by omega]
  · simp [show ¬ms.length ≤ 1 by omega]

private def w3Arc (ps : List w3Spec) (ms : List ℕ) (u v : ℕ × ℕ) : Bool :=
  match ps[u.1]?, ms[u.1]? with
  | some p, some m => (List.range 2).any fun r =>
      decide (u.2 < p.1) && m.testBit (2*u.2+r) && (v == (u.1+1,u.2+p.2.2-r))
  | _, _ => false

private theorem w3Arc_eq {ps ms f} (h : w3Flat ps ms f) {u v : ℕ × ℕ}
    (e : w3Arc ps ms u v = true) : f u.1 u.2 = f v.1 v.2 := by
  unfold w3Arc at e
  split at e
  · rename_i p m hp hm
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp e
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rw [he.2]
    exact h _ _ _ hp hm _ he.1.1 _ (List.mem_range.mp hr) he.1.2
  · contradiction

private def w3Walk (ps : List w3Spec) (ms : List ℕ) (v : ℕ × ℕ) :
    ℕ × ℕ → List (ℕ × ℕ) → Bool
  | u, [] => u == v
  | u, w::ws => (w3Arc ps ms u w || w3Arc ps ms w u) && w3Walk ps ms v w ws

private theorem w3Walk_eq {ps ms f} (h : w3Flat ps ms f) {u v : ℕ × ℕ}
    {ws} (e : w3Walk ps ms v u ws = true) : f u.1 u.2 = f v.1 v.2 := by
  induction ws generalizing u with
  | nil => simp [w3Walk] at e; rw [e]
  | cons w ws ih =>
    simp only [w3Walk, Bool.and_eq_true, Bool.or_eq_true] at e
    refine Eq.trans ?_ (ih e.2)
    exact e.1.elim (w3Arc_eq h) (fun a => (w3Arc_eq h a).symm)

private def w3Routes (l : w3Letter) : List (List (ℕ × ℕ)) :=
  ([[[(0,1),(1,1),(2,0),(1,0),(0,0)],[(5,1),(4,1),(3,1),(4,2),(3,2),(4,3),(5,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,0),(4,0),(5,0)],[(0,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,1),(2,0),(1,0)],[(0,1),(1,1)],[(0,2),(1,3),(2,2),(1,2)],[(0,2),(1,3)],[(0,1),(1,1),(2,0)],[(0,2),(1,3),(2,2),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,0)],[(5,1),(4,1),(3,1)],[(5,1),(4,1),(3,1),(4,2),(3,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,0),(4,0)],[(5,1),(4,1)],[(5,1),(4,1),(3,1),(4,2)],[(5,1),(4,1),(3,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,1),(2,0),(1,0),(0,0)],[(5,1),(4,2),(3,2),(4,3),(5,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,1),(3,0),(4,0),(5,0)],[(0,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,1),(2,0),(1,0)],[(0,1),(1,1)],[(0,2),(1,3),(2,2),(1,2)],[(0,2),(1,3)],[(0,1),(1,1),(2,0)],[(0,2),(1,3),(2,2),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,1),(3,0)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1)],[(5,1),(4,2),(3,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,1),(3,0),(4,0)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,1)],[(5,1),(4,2)],[(5,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,1),(2,0),(1,0),(0,0)],[(5,1),(4,1),(3,0),(4,0),(5,0)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,2),(3,2),(4,3),(5,2)],[(0,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,1),(2,0),(1,0)],[(0,1),(1,1)],[(0,2),(1,3),(2,2),(1,2)],[(0,2),(1,3)],[(0,1),(1,1),(2,0)],[(0,2),(1,3),(2,2),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(5,1),(4,1),(3,0)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,2),(3,2)],[(5,1),(4,1),(3,0),(4,0)],[(5,1),(4,1)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,2)],[(0,2),(1,3),(2,2),(1,2),(2,1),(3,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,1),(2,1),(1,2),(2,2),(1,3),(0,2)],[(5,1),(4,1),(3,1),(4,2),(3,2),(4,3),(5,2)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)],[(0,0)],[(0,1)],[(0,1),(1,1),(2,1),(1,2),(2,2),(1,3),(0,2)],[(0,0),(1,0)],[(0,1),(1,1)],[(0,1),(1,1),(2,1),(1,2)],[(0,1),(1,1),(2,1),(1,2),(2,2),(1,3)],[(0,0),(1,0),(2,0)],[(0,1),(1,1),(2,1)],[(0,1),(1,1),(2,1),(1,2),(2,2)],[(0,0),(1,0),(2,0),(3,0)],[(5,1),(4,1),(3,1)],[(5,1),(4,1),(3,1),(4,2),(3,2)],[(0,0),(1,0),(2,0),(3,0),(4,0)],[(5,1),(4,1)],[(5,1),(4,1),(3,1),(4,2)],[(5,1),(4,1),(3,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(5,1),(4,2),(3,2),(4,3),(5,2)],[(0,2),(1,3),(2,2),(3,1),(4,1),(3,0),(4,0),(5,0)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0)],[(0,1),(1,2),(2,1),(1,1)],[(0,1),(1,2)],[(0,2),(1,3)],[(0,1),(1,2),(2,1),(1,1),(2,0)],[(0,1),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(0,2),(1,3),(2,2),(3,1),(4,1),(3,0)],[(0,2),(1,3),(2,2),(3,1)],[(5,1),(4,2),(3,2)],[(0,2),(1,3),(2,2),(3,1),(4,1),(3,0),(4,0)],[(0,2),(1,3),(2,2),(3,1),(4,1)],[(5,1),(4,2)],[(5,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(5,1),(4,1),(3,0),(4,0),(5,0)],[(0,2),(1,3),(2,2),(3,1),(4,2),(3,2),(4,3),(5,2)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0)],[(0,1),(1,2),(2,1),(1,1)],[(0,1),(1,2)],[(0,2),(1,3)],[(0,1),(1,2),(2,1),(1,1),(2,0)],[(0,1),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(5,1),(4,1),(3,0)],[(0,2),(1,3),(2,2),(3,1)],[(0,2),(1,3),(2,2),(3,1),(4,2),(3,2)],[(5,1),(4,1),(3,0),(4,0)],[(5,1),(4,1)],[(0,2),(1,3),(2,2),(3,1),(4,2)],[(0,2),(1,3),(2,2),(3,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(5,1),(4,2),(3,1),(4,1),(3,0),(4,0),(5,0)],[(0,2),(1,3),(2,2),(3,2),(4,3),(5,2)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0)],[(0,1),(1,2),(2,1),(1,1)],[(0,1),(1,2)],[(0,2),(1,3)],[(0,1),(1,2),(2,1),(1,1),(2,0)],[(0,1),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(5,1),(4,2),(3,1),(4,1),(3,0)],[(5,1),(4,2),(3,1)],[(0,2),(1,3),(2,2),(3,2)],[(5,1),(4,2),(3,1),(4,1),(3,0),(4,0)],[(5,1),(4,2),(3,1),(4,1)],[(5,1),(4,2)],[(0,2),(1,3),(2,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,2),(1,3),(0,2)],[(5,1),(4,1),(3,1),(4,2),(3,2),(4,3),(5,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,0),(4,0),(5,0)],[(0,0)],[(0,1)],[(0,1),(1,2),(2,2),(1,3),(0,2)],[(0,0),(1,0)],[(0,0),(1,0),(2,0),(1,1)],[(0,1),(1,2)],[(0,1),(1,2),(2,2),(1,3)],[(0,0),(1,0),(2,0)],[(0,0),(1,0),(2,0),(1,1),(2,1)],[(0,1),(1,2),(2,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,0)],[(5,1),(4,1),(3,1)],[(5,1),(4,1),(3,1),(4,2),(3,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,0),(4,0)],[(5,1),(4,1)],[(5,1),(4,1),(3,1),(4,2)],[(5,1),(4,1),(3,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,2),(1,3),(0,2)],[(5,1),(4,2),(3,2),(4,3),(5,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,1),(3,0),(4,0),(5,0)],[(0,0)],[(0,1)],[(0,1),(1,2),(2,2),(1,3),(0,2)],[(0,0),(1,0)],[(0,0),(1,0),(2,0),(1,1)],[(0,1),(1,2)],[(0,1),(1,2),(2,2),(1,3)],[(0,0),(1,0),(2,0)],[(0,0),(1,0),(2,0),(1,1),(2,1)],[(0,1),(1,2),(2,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,1),(3,0)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1)],[(5,1),(4,2),(3,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,1),(3,0),(4,0)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,1)],[(5,1),(4,2)],[(5,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,2),(1,3),(0,2)],[(5,1),(4,1),(3,0),(4,0),(5,0)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,2),(3,2),(4,3),(5,2)],[(0,0)],[(0,1)],[(0,1),(1,2),(2,2),(1,3),(0,2)],[(0,0),(1,0)],[(0,0),(1,0),(2,0),(1,1)],[(0,1),(1,2)],[(0,1),(1,2),(2,2),(1,3)],[(0,0),(1,0),(2,0)],[(0,0),(1,0),(2,0),(1,1),(2,1)],[(0,1),(1,2),(2,2)],[(5,1),(4,1),(3,0)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,2),(3,2)],[(5,1),(4,1),(3,0),(4,0)],[(5,1),(4,1)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,2)],[(0,0),(1,0),(2,0),(1,1),(2,1),(3,1),(4,2),(3,2),(4,3)]],
    [[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(7,1),(6,1),(5,1),(6,2),(5,2),(6,3),(7,2)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1),(4,1),(3,0),(4,0),(5,0),(6,0),(7,0)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0),(0,0)],[(0,1)],[(0,2)],[(0,1),(1,2),(2,1),(1,1),(2,0),(1,0)],[(0,1),(1,2),(2,1),(1,1)],[(0,1),(1,2)],[(0,2),(1,3)],[(0,1),(1,2),(2,1),(1,1),(2,0)],[(0,1),(1,2),(2,1)],[(0,2),(1,3),(2,2)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1),(4,1),(3,0)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1)],[(0,2),(1,3),(2,2),(3,2)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1),(4,1),(3,0),(4,0)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1),(4,1)],[(0,2),(1,3),(2,2),(3,2),(4,2)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1),(4,1),(3,0),(4,0),(5,0)],[(7,1),(6,1),(5,1)],[(7,1),(6,1),(5,1),(6,2),(5,2)],[(0,2),(1,3),(2,2),(3,2),(4,2),(3,1),(4,1),(3,0),(4,0),(5,0),(6,0)],[(7,1),(6,1)],[(7,1),(6,1),(5,1),(6,2)],[(7,1),(6,1),(5,1),(6,2),(5,2),(6,3)]]] : List (List (List (ℕ × ℕ))))[l.val]?.getD []

private def w3Link (l : w3Letter) (u v : ℕ × ℕ) :=
  (w3Routes l).any fun ws => ws.head? == some u &&
    w3Walk (w3Shift (decide (l = 10))) (w3Masks l) v u ws.tail

private theorem w3Link_eq {l : w3Letter} {f}
    (h : w3Flat (w3Shift (decide (l = 10))) (w3Masks l) f) {u v}
    (e : w3Link l u v = true) : f u.1 u.2 = f v.1 v.2 := by
  obtain ⟨_,_,hw⟩ := List.any_eq_true.mp e
  simp only [Bool.and_eq_true] at hw
  exact w3Walk_eq h hw.2

private theorem w3Links (l : w3Letter) :
    let n := (w3Masks l).length
    let ps := w3Shift (decide (l = 10))
    w3Link l (0,1) (0,if w3Left l then 2 else 0) = true ∧
    w3Link l (n,1) (n,if w3Right l then 2 else 0) = true ∧
    w3Link l (0,w3Free (w3Left l)) (n,w3Free (w3Right l)) = true ∧
    ∀ k < ps.length, ∀ i < (ps[k]?.getD (0,0,0)).1,
      w3Link l (0,1) (k,i) = true ∨ w3Link l (0,w3Free (w3Left l)) (k,i) = true ∨
      w3Link l (n,1) (k,i) = true := by
  revert l
  decide

theorem w3_ports (l : w3Letter) (f : ℕ → ℕ → Bool)
    (h : w3Flat (w3Shift (decide (l = 10))) (w3Masks l) f) :
    w3Ports l (f 0) (f (w3Masks l).length) ∧
    ∀ c : Bool, (∀ i < 3, f 0 i = c) → (∀ i < 3, f (w3Masks l).length i = c) →
      ∀ k p, (w3Shift (decide (l = 10)))[k]? = some p → ∀ i < p.1, f k i = c := by
  obtain ⟨a,b,d,e⟩ := w3Links l
  refine ⟨⟨w3Link_eq h a,w3Link_eq h b,w3Link_eq h d⟩, ?_⟩
  intro c h0 hn k p hp i hi
  have ek := e k (List.getElem?_eq_some_iff.mp hp).1
  rw [hp] at ek
  rcases ek i hi with h1 | h2 | h3
  · exact (w3Link_eq h h1).symm.trans (h0 1 (by decide))
  · exact (w3Link_eq h h2).symm.trans (h0 _ (by unfold w3Free; split <;> decide))
  · exact (w3Link_eq h h3).symm.trans (hn 1 (by decide))

private def w3Lab (l : w3Letter) (k i : ℕ) :=
  let tbl : List (List (List ℕ)) := [[[0,0,1],[0,0,1,1],[0,1,1],[1,2,2],[1,2,2,2],[1,2,2]],
    [[0,0,1],[0,0,1,1],[0,1,1],[1,1,2],[1,1,2,2],[1,2,2]],
    [[0,0,1],[0,0,1,1],[0,1,1],[2,1,1],[2,2,1,1],[2,2,1]],
    [[1,0,0],[1,0,0,0],[1,0,0],[1,2,2],[1,2,2,2],[1,2,2]],
    [[0,0,1],[0,0,0,1],[0,0,1],[1,1,2],[1,1,2,2],[1,2,2]],
    [[0,0,1],[0,0,0,1],[0,0,1],[2,1,1],[2,2,1,1],[2,2,1]],
    [[0,0,1],[0,0,0,1],[0,0,1],[2,2,1],[2,2,2,1],[2,2,1]],
    [[1,0,0],[1,1,0,0],[1,1,0],[1,2,2],[1,2,2,2],[1,2,2]],
    [[1,0,0],[1,1,0,0],[1,1,0],[1,1,2],[1,1,2,2],[1,2,2]],
    [[1,0,0],[1,1,0,0],[1,1,0],[2,1,1],[2,2,1,1],[2,2,1]],
    [[0,0,1],[0,0,0,1],[0,0,1],[1,1,1],[1,1,1],[1,2,2],[1,2,2,2],[1,2,2]]]
  ((tbl[l.val]?.getD [])[k]?.getD [])[i]?.getD 0

private def w3Paint (l : w3Letter) (k i : ℕ) : ℕ × ℕ :=
  if k = 0 then (0,i) else if k = (w3Masks l).length then (1,i) else
  match w3Lab l k i with
  | 0 => (0,1)
  | 1 => (0,w3Free (w3Left l))
  | _ => (1,1)

private def w3Root (l : w3Letter) (x : ℕ × ℕ) :=
  if x.1 = 0 then (if x.2 = w3Free (w3Left l) then 1 else 0)
  else (if x.2 = w3Free (w3Right l) then 1 else 2)

private theorem w3Paint_ok (l : w3Letter) :
    let ps := w3Shift (decide (l = 10))
    let ms := w3Masks l
    ms.length ≠ 0 ∧ ∀ k < ps.length,
      let p := ps[k]?.getD (0,0,0)
      let m := ms[k]?.getD 0
      ∀ i < p.1, ∀ r < 2, m.testBit (2*i+r) = true →
        let u := w3Paint l k i
        let v := w3Paint l (k+1) (i+p.2.2-r)
        u.2 < 3 ∧ v.2 < 3 ∧ w3Root l u = w3Root l v := by
  revert l
  decide

theorem w3_extend (l : w3Letter) (a b : ℕ → Bool) (h : w3Ports l a b) :
    ∃ f, w3Flat (w3Shift (decide (l = 10))) (w3Masks l) f ∧ f 0 = a ∧ f (w3Masks l).length = b := by
  let col := fun x : ℕ × ℕ => if x.1 = 0 then a x.2 else b x.2
  let root := fun j : ℕ => if j = 0 then a 1 else if j = 1 then a (w3Free (w3Left l)) else b 1
  have hc (x : ℕ × ℕ) (hx : x.2 < 3) : col x = root (w3Root l x) := by
    obtain ⟨k,i⟩ := x
    change i < 3 at hx
    unfold w3Ports w3Pair at h
    rcases h with ⟨h1,h2,h3⟩
    by_cases hk : k = 0 <;> cases hl : w3Left l <;> cases hr : w3Right l <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [col,root,w3Root,w3Free,hk,hl,hr] at h1 h2 h3 ⊢ <;> first | assumption | symm; assumption
  obtain ⟨hne,ht⟩ := w3Paint_ok l
  refine ⟨fun k i => col (w3Paint l k i), ?_, ?_, ?_⟩
  · intro k p m hp hm i hi r hr hb
    have ht' := ht k (List.getElem?_eq_some_iff.mp hp).1
    rw [hp,hm] at ht'
    obtain ⟨hu,hv,he⟩ := ht' i hi r hr hb
    exact (hc _ hu).trans ((congrArg root he).trans (hc _ hv).symm)
  · funext i; simp [w3Paint,col]
  · funext i; simp [w3Paint,col,hne]

#print axioms w3_extend
#print axioms w3_ports
#print axioms w3_rows
#print axioms w3_enum
#print axioms w3_masks_inj
#print axioms w3_letters
#print axioms w3_return
#print axioms w3_ghost
end Leaper
