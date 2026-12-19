import Proofs.Conj5W_Model
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise

namespace Leaper

def w5OK (p : w5Spec) (m : ℕ) : Prop := m < 2^(2*p.1) ∧
  ∀ i < p.1, ∀ s < 2, m.testBit (2*i+s) = true → s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s

def w5Out (m i : ℕ) : ℕ := (m.testBit (2*i)).toNat + (m.testBit (2*i+1)).toNat

def w5Pairs (h : ℕ) : Finset (ℕ × ℕ) := (Finset.range h).product (Finset.range 2)

def w5In (p : w5Spec) (m j : ℕ) : ℕ := ((w5Pairs p.1).filter fun e =>
  m.testBit (2*e.1+e.2) = true ∧ e.1+p.2.2 = j+e.2).card

def w5InF (p : w5Spec) (m j : ℕ) : ℕ :=
  (List.range p.1).foldl (fun acc i =>
    acc + (if m.testBit (2*i) && decide (i+p.2.2 = j) then 1 else 0) +
        (if m.testBit (2*i+1) && decide (i+p.2.2 = j+1) then 1 else 0)) 0

def w5Next (p : w5Spec) (m : ℕ) : List ℕ := (List.range p.2.1).map (w5InF p m)

def w5Row (p : w5Spec) (z : List ℕ) (m : ℕ) : Prop := w5OK p m ∧ z.length = p.1 ∧
  ∀ i < p.1, z[i]?.getD 0 + w5Out m i = 2

def w5Run : List w5Spec → List ℕ → List ℕ → List ℕ → Prop
  | [], z, [], y => z = y
  | p::ps, z, m::ms, y => w5Row p z m ∧ w5Run ps (w5Next p m) ms y
  | _, _, _, _ => False

/-! Executable enumerators. -/

def w5OKb (p : w5Spec) (m : ℕ) : Bool :=
  Nat.blt m (2^(2*p.1)) &&
    (List.range p.1).all fun i =>
      (List.range 2).all fun s =>
        !m.testBit (2*i+s) || (Nat.ble s (i+p.2.2) && Nat.blt (i+p.2.2) (p.2.1+s))

def w5Rowb (p : w5Spec) (z : List ℕ) (m : ℕ) : Bool :=
  Nat.ble p.1 z.length && Nat.ble z.length p.1 && w5OKb p m &&
    (List.range p.1).all fun i => z[i]?.getD 0 + w5Out m i == 2

def w5Rows (p : w5Spec) (z : List ℕ) : List ℕ :=
  (List.range (2^(2*p.1))).filter (w5Rowb p z)

def w5PickB (p : w5Spec) (z : List ℕ) (i : ℕ) : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)].filter fun q =>
    (!q.1 || decide (i+p.2.2 < p.2.1)) &&
    (!q.2 || decide (1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1)) &&
    (q.1.toNat + q.2.toNat + z[i]?.getD 0 == 2)

def w5RowsFAux (p : w5Spec) (z : List ℕ) : ℕ → List (Fin (2*p.1) → Bool)
  | 0 => [fun _ => false]
  | k+1 => (w5RowsFAux p z k).flatMap fun g => (w5PickB p z k).map fun q =>
      fun j => if j.val = 2*k then q.1 else if j.val = 2*k+1 then q.2 else g j

def w5RowsF (p : w5Spec) (z : List ℕ) : List ℕ :=
  if z.length = p.1 then (w5RowsFAux p z p.1).map Nat.ofBits else []

def w5EnumF : List w5Spec → List ℕ → List (List ℕ × List ℕ)
  | [], z => [([], z)]
  | p :: ps, z =>
    (w5RowsF p z).flatMap fun m => (w5EnumF ps (w5Next p m)).map fun q => ((m :: q.1), q.2)

def w5Enum : List w5Spec → List ℕ → List (List ℕ × List ℕ)
  | [], z => [([], z)]
  | p :: ps, z =>
    (w5Rows p z).flatMap fun m => (w5Enum ps (w5Next p m)).map fun q => ((m :: q.1), q.2)

theorem w5OKb_iff (p : w5Spec) (m : ℕ) : w5OKb p m = true ↔ w5OK p m := by
  simp only [w5OKb, w5OK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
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

theorem w5Rowb_iff (p : w5Spec) (z : List ℕ) (m : ℕ) : w5Rowb p z m = true ↔ w5Row p z m := by
  simp only [w5Rowb, w5Row, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq, w5OKb_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h3, by omega, h4⟩
  · rintro ⟨h3, hlen, h4⟩
    exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩

theorem w5_rows (p : w5Spec) (z : List ℕ) :
    (w5Rows p z).Nodup ∧ ∀ m, m ∈ w5Rows p z ↔ w5Row p z m := by
  refine ⟨List.Nodup.filter _ List.nodup_range, fun m => ?_⟩
  rw [w5Rows, List.mem_filter, List.mem_range, w5Rowb_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem w5_pickB_iff {p : w5Spec} {z : List ℕ} {i : ℕ} {b0 b1 : Bool} :
    (b0, b1) ∈ w5PickB p z i ↔ (b0 = true → i+p.2.2 < p.2.1) ∧
    (b1 = true → 1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1) ∧
    b0.toNat + b1.toNat + z[i]?.getD 0 = 2 := by
  cases b0 <;> cases b1 <;> simp [w5PickB] <;> tauto

theorem w5_pickB_spec {p : w5Spec} {z : List ℕ} {i : ℕ} {b0 b1 : Bool}
    (h : (b0, b1) ∈ w5PickB p z i) :
    (b0 = true → i+p.2.2 < p.2.1) ∧ (b1 = true → 1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1) ∧
    b0.toNat + b1.toNat + z[i]?.getD 0 = 2 := w5_pickB_iff.mp h

theorem w5_aux_spec {p : w5Spec} {z : List ℕ} (k : ℕ) (hk : k ≤ p.1) (f : Fin (2*p.1) → Bool)
    (hf : f ∈ w5RowsFAux p z k) :
    (∀ i (hi : i < k), (f ⟨2*i, by omega⟩, f ⟨2*i+1, by omega⟩) ∈ w5PickB p z i) ∧
    (∀ j, 2*k ≤ j.val → f j = false) := by
  induction k generalizing f with
  | zero =>
    simp only [w5RowsFAux, List.mem_singleton] at hf
    subst hf
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, fun j _ => rfl⟩
  | succ k ih =>
    simp only [w5RowsFAux, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨g, hg, q, hq, rfl⟩ := hf
    obtain ⟨hgspec, hgzero⟩ := ih (by omega) g hg
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · by_cases hik : i = k
      · subst hik
        dsimp only
        rw [if_pos rfl, if_neg (by omega), if_pos rfl]
        simpa using hq
      · have hik' : i < k := by omega
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hgspec i hik'
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      exact hgzero j (by omega)

theorem w5_aux_complete {p : w5Spec} {z : List ℕ} (k : ℕ) (hk : k ≤ p.1) (f : Fin (2*p.1) → Bool)
    (hf0 : ∀ i (hi : i < k), (f ⟨2*i, by omega⟩, f ⟨2*i+1, by omega⟩) ∈ w5PickB p z i)
    (hfzero : ∀ j, 2*k ≤ j.val → f j = false) : f ∈ w5RowsFAux p z k := by
  induction k generalizing f with
  | zero =>
    simp only [w5RowsFAux, List.mem_singleton]
    funext j
    exact hfzero j (Nat.zero_le _)
  | succ k ih =>
    simp only [w5RowsFAux, List.mem_flatMap, List.mem_map]
    refine ⟨fun j => if j.val < 2*k then f j else false, ?_,
      (f ⟨2*k, by omega⟩, f ⟨2*k+1, by omega⟩), hf0 k (by omega), ?_⟩
    · apply ih (by omega) _
      · intro i hi
        have h2i : (⟨2*i, by omega⟩ : Fin (2*p.1)).val < 2*k := by simp; omega
        have h2i1 : (⟨2*i+1, by omega⟩ : Fin (2*p.1)).val < 2*k := by simp; omega
        rw [if_pos h2i, if_pos h2i1]
        exact hf0 i (by omega)
      · intro j hj
        rw [if_neg (by omega)]
    · funext j
      dsimp only
      by_cases h1 : j.val = 2*k
      · rw [if_pos h1]
        congr 1
        exact Fin.ext h1.symm
      · by_cases h2 : j.val = 2*k+1
        · rw [if_neg h1, if_pos h2]
          congr 1
          exact Fin.ext h2.symm
        · by_cases h3 : j.val < 2*k
          · rw [if_neg h1, if_neg h2, if_pos h3]
          · rw [if_neg h1, if_neg h2, if_neg h3, hfzero j (by omega)]

theorem w5_rowsF_iff {p : w5Spec} {z : List ℕ} {m : ℕ} :
    m ∈ w5RowsF p z ↔ w5Row p z m := by
  unfold w5RowsF
  split_ifs with hz
  · rw [List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨hspec, -⟩ := w5_aux_spec p.1 (le_refl _) f hf
      refine ⟨⟨Nat.ofBits_lt_two_pow f, ?_⟩, hz, ?_⟩
      · intro i hi s hs hb
        have h2 : 2*i+s < 2*p.1 := by omega
        have hbit : (Nat.ofBits f).testBit (2*i+s) = f ⟨2*i+s, h2⟩ := Nat.testBit_ofBits_lt f _ _
        rw [hbit] at hb
        have hp := w5_pickB_spec (hspec i hi)
        rcases (by omega : s = 0 ∨ s = 1) with rfl|rfl
        · have e : (⟨2*i+0, h2⟩ : Fin (2*p.1)) = ⟨2*i, by omega⟩ := Fin.ext (by simp)
          rw [e] at hb
          exact ⟨Nat.zero_le _, by simpa using hp.1 hb⟩
        · exact hp.2.1 hb
      · intro i hi
        have hp := w5_pickB_spec (hspec i hi)
        have e0 : (Nat.ofBits f).testBit (2*i) = f ⟨2*i, by omega⟩ := Nat.testBit_ofBits_lt f _ _
        have e1 : (Nat.ofBits f).testBit (2*i+1) = f ⟨2*i+1, by omega⟩ := Nat.testBit_ofBits_lt f _ _
        show z[i]?.getD 0 + w5Out (Nat.ofBits f) i = 2
        rw [w5Out, e0, e1]
        omega
    · rintro ⟨hok, -, hrow2⟩
      refine ⟨fun j => m.testBit j.val, ?_, ?_⟩
      · apply w5_aux_complete p.1 (le_refl _)
        · intro i hi
          have hb0 : m.testBit (2*i) = true → i+p.2.2 < p.2.1 := fun hb => (hok.2 i hi 0 (by omega) hb).2
          have hb1 : m.testBit (2*i+1) = true → 1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1 :=
            fun hb => hok.2 i hi 1 (by omega) hb
          have hr := hrow2 i hi
          rw [w5Out] at hr
          have e0 : m.testBit (⟨2*i, by omega⟩ : Fin (2*p.1)).val = m.testBit (2*i) := rfl
          have e1 : m.testBit (⟨2*i+1, by omega⟩ : Fin (2*p.1)).val = m.testBit (2*i+1) := rfl
          rw [e0, e1] at ⊢
          apply w5_pickB_iff.mpr
          refine ⟨fun hb => hb0 hb, fun hb => hb1 hb, ?_⟩
          omega
        · intro j hj
          have hlt : m < 2^(2*p.1) := hok.1
          have hle : (2:ℕ)^(2*p.1) ≤ 2^j.val := Nat.pow_le_pow_right (by decide) hj
          have hlt2 : m < 2^j.val := lt_of_lt_of_le hlt hle
          exact Nat.testBit_eq_false_of_lt hlt2
      · have h := Nat.ofBits_testBit m (2*p.1)
        rw [Nat.mod_eq_of_lt hok.1] at h
        exact h
  · constructor
    · intro hmem; simp at hmem
    · intro hrow; exact absurd hrow.2.1 hz

theorem w5_enumF_mem (ps : List w5Spec) (z ms y : List ℕ) :
    (ms, y) ∈ w5EnumF ps z ↔ w5Run ps z ms y := by
  induction ps generalizing z ms y with
  | nil => cases ms <;> simp [w5EnumF, w5Run, eq_comm]
  | cons p ps ih =>
    rw [w5EnumF, List.mem_flatMap]
    cases ms with
    | nil => simp [w5Run]
    | cons m ms =>
      constructor
      · rintro ⟨m', hm', hmem⟩
        simp only [List.mem_map] at hmem
        obtain ⟨q, hq, hqe⟩ := hmem
        simp only [Prod.mk.injEq, List.cons.injEq] at hqe
        obtain ⟨⟨hm, hq1⟩, hq2⟩ := hqe
        subst hm
        refine ⟨w5_rowsF_iff.mp hm', ?_⟩
        simpa [hq1, hq2] using (ih _ _ _).mp hq
      · rintro ⟨hrow, hrun⟩
        refine ⟨m, w5_rowsF_iff.mpr hrow, ?_⟩
        simp only [List.mem_map]
        exact ⟨(ms, y), (ih _ _ _).mpr hrun, rfl⟩

def w5RunB : List w5Spec → List ℕ → List ℕ → List ℕ → Bool
  | [], z, [], y => z == y
  | p::ps, z, m::ms, y => w5Rowb p z m && w5RunB ps (w5Next p m) ms y
  | _, _, _, _ => false

theorem w5RunB_iff (ps : List w5Spec) (z ms y : List ℕ) :
    w5RunB ps z ms y = true ↔ w5Run ps z ms y := by
  induction ps generalizing z ms y with
  | nil =>
    cases ms with
    | nil =>
      show (z == y) = true ↔ z = y
      simp only [beq_iff_eq]
    | cons m ms => simp [w5RunB, w5Run]
  | cons p ps ih =>
    cases ms with
    | nil => simp only [w5RunB, w5Run, Bool.false_eq_true, false_iff]
    | cons m ms =>
      constructor
      · intro h
        simp only [w5RunB, Bool.and_eq_true] at h
        exact ⟨(w5Rowb_iff _ _ _).mp h.1, (ih _ _ _).mp h.2⟩
      · intro h
        obtain ⟨h1, h2⟩ := h
        simp only [w5RunB, Bool.and_eq_true]
        exact ⟨(w5Rowb_iff _ _ _).mpr h1, (ih _ _ _).mpr h2⟩

def w5RunLF (ps : List w5Spec) (z ms y : List ℕ) : Bool :=
  (w5EnumF ps z).any fun q => q.1 == ms && q.2 == y

theorem w5RunLF_iff (ps : List w5Spec) (z ms y : List ℕ) :
    w5RunLF ps z ms y = true ↔ w5Run ps z ms y := by
  rw [w5RunLF, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hqe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have := (w5_enumF_mem ps z q.1 q.2).mp hq
    rw [h1, h2] at this
    exact this
  · intro h
    exact ⟨(ms, y), (w5_enumF_mem ps z ms y).mpr h, by simp⟩

theorem w5_enum (ps : List w5Spec) (z : List ℕ) : (w5Enum ps z).Nodup ∧
    ∀ ms y, (ms, y) ∈ w5Enum ps z ↔ w5Run ps z ms y := by
  induction ps generalizing z with
  | nil =>
    constructor
    · simp [w5Enum]
    · intro ms y
      cases ms <;> simp [w5Enum, w5Run, eq_comm]
  | cons p ps ih =>
    have hasm : ∀ (m : ℕ) (q1 q2 : List ℕ × List ℕ),
        ((m :: q1.1 : List ℕ), q1.2) = ((m :: q2.1 : List ℕ), q2.2) → q1 = q2 := by
      intro m q1 q2 h
      obtain ⟨a1, b1⟩ := q1
      obtain ⟨a2, b2⟩ := q2
      simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact Prod.ext h.1.2 h.2
    constructor
    · rw [w5Enum, List.nodup_flatMap]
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
        have hEq : ((w5Rows p z)[i] :: q1.1 : List ℕ) =
            ((w5Rows p z)[j] :: q2.1 : List ℕ) := by
          have e1 : (Prod.fst ((w5Rows p z)[i] :: q1.1, q1.2)) = (w5Rows p z)[i] :: q1.1 := rfl
          have e2 : (Prod.fst ((w5Rows p z)[j] :: q2.1, q2.2)) = (w5Rows p z)[j] :: q2.1 := rfl
          rw [← e1, ← e2, congrArg Prod.fst hq1, congrArg Prod.fst hq2]
        exact absurd ((List.Nodup.getElem_inj_iff (w5_rows p z).1).mp (List.cons.inj hEq).1)
          (by omega)
    · intro ms y
      rw [w5Enum, List.mem_flatMap]
      cases ms with
      | nil =>
        constructor
        · rintro ⟨m, _, hmem⟩
          simp at hmem
        · intro h
          simp [w5Run] at h
      | cons m ms =>
        constructor
        · rintro ⟨m', hm', hmem⟩
          simp only [List.mem_map] at hmem
          obtain ⟨q, hq, hqe⟩ := hmem
          simp only [Prod.mk.injEq, List.cons.injEq] at hqe
          obtain ⟨⟨hm, hq1⟩, hq2⟩ := hqe
          subst hm
          refine ⟨(w5_rows p z).2 m' |>.mp hm', ?_⟩
          simpa [hq1, hq2] using (ih _).2 q.1 q.2 |>.mp hq
        · rintro ⟨hrow, hrun⟩
          refine ⟨m, (w5_rows p z).2 m |>.mpr hrow, ?_⟩
          simp only [List.mem_map]
          exact ⟨(ms, y), (ih _).2 ms y |>.mpr hrun, rfl⟩

#time
theorem w5_masks_inj : Function.Injective w5Masks := by
  intro a b h
  revert a b
  decide +kernel

def w5BLetter (b : Bool) (ms : List ℕ) : Bool :=
  (List.finRange 127).any fun l => (decide (l = 126) == b) && (w5Masks l == ms)

#time
theorem w5_shift_enumF (b : Bool) :
    ∀ q ∈ w5EnumF (w5Shift b) [1,1,1,1,1], q.2 = [1,1,1,1,1] → w5BLetter b q.1 = true := by
  cases b <;> decide +kernel

#time
theorem w5_shift_enum (b : Bool) :
    ∀ q ∈ w5Enum (w5Shift b) [1,1,1,1,1], q.2 = [1,1,1,1,1] → w5BLetter b q.1 = true := by
  intro q hq h2
  exact w5_shift_enumF b q ((w5_enumF_mem _ _ _ _).mpr ((w5_enum _ _).2 _ _ |>.mp hq)) h2

#time
theorem w5_mask_mem (l : w5Letter) :
    (w5Masks l, [1,1,1,1,1]) ∈ w5Enum (w5Shift (decide (l = 126))) [1,1,1,1,1] := by
  have h : ∀ l : w5Letter, w5RunB (w5Shift (decide (l = 126))) [1,1,1,1,1] (w5Masks l) [1,1,1,1,1] = true := by
    decide +kernel
  exact (w5_enum _ _).2 _ _ |>.mpr ((w5RunB_iff _ _ _ _).mp (h l))

def w5RunL (ps : List w5Spec) (z ms y : List ℕ) : Bool :=
  (w5Enum ps z).any fun q => q.1 == ms && q.2 == y

theorem w5RunL_iff (ps : List w5Spec) (z ms y : List ℕ) :
    w5RunL ps z ms y = true ↔ w5Run ps z ms y := by
  rw [w5RunL, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hqe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have := (w5_enum ps z).2 q.1 q.2 |>.mp hq
    rw [h1, h2] at this
    exact this
  · intro h
    exact ⟨(ms, y), (w5_enum ps z).2 ms y |>.mpr h, by simp⟩

#time
theorem w5_letters (b : Bool) (ms : List ℕ) :
    w5Run (w5Shift b) [1,1,1,1,1] ms [1,1,1,1,1] ↔
    ∃! l : w5Letter, decide (l = 126) = b ∧ w5Masks l = ms := by
  constructor
  · intro h
    rw [← w5RunL_iff] at h
    rw [w5RunL, List.any_eq_true] at h
    obtain ⟨q, hq, hqe⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have hmem : (ms, [1,1,1,1,1]) ∈ w5Enum (w5Shift b) [1,1,1,1,1] := by
      have e : (ms, [1,1,1,1,1]) = q := Prod.ext h1.symm h2.symm
      rw [e]; exact hq
    have hB := w5_shift_enum b (ms, [1,1,1,1,1]) hmem rfl
    rw [w5BLetter, List.any_eq_true] at hB
    obtain ⟨l, _, hl⟩ := hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨hl10, hlm⟩ := hl
    refine ⟨l, ⟨hl10, hlm⟩, ?_⟩
    intro l' hl'
    exact w5_masks_inj (hl'.2.trans hlm.symm)
  · rintro ⟨l, ⟨hl10, hlm⟩, hu⟩
    have hmem : (w5Masks l, [1,1,1,1,1]) ∈ w5Enum (w5Shift b) [1,1,1,1,1] := by
      rw [← hl10]; exact w5_mask_mem l
    rw [← w5RunL_iff, w5RunL, List.any_eq_true]
    exact ⟨(w5Masks l, [1,1,1,1,1]), hmem, by simp [hlm]⟩

#print axioms w5_masks_inj
#print axioms w5_letters

end Leaper
