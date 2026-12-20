import Proofs.ConjAW_Model
import Proofs.ConjAW_Boxes
import Proofs.ConjAW_Cols
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise

namespace ConjAW

/-!
Local masks and enumeration for general A (the general part of the A=5 development,
with the A=5 specialisations of `w5Masks`, `w5BLetter`, `w5_letters`, `w5_shift_enum*`
and `w5_mask_mem`, and the numerical tables for `w5Shift`/`w5Masks`, replaced by the
general-A interface: the mask family `masksW`, the shift segment `shiftSpecs`, and the
cut state `[1]*cutWidth`. The statements of `masks_inj` and `letters` appear at the end
of this file; their general proofs are in the Boxes and Codec files.
-/

open Finset

variable {A : ℕ}

/-- Column specification type (forwarding `Model.specW`; corresponding to `w5Spec = ℕ×ℕ×ℕ`). -/
abbrev specAW := ℕ × ℕ × ℕ

/-- Admissible masks for a single column: `w5OK` (independent of the parameter;
`p.1`, `p.2.1`, `p.2.2` are the source height, target height and carry). -/
def okW (p : specAW) (m : ℕ) : Prop := m < 2^(2*p.1) ∧
  ∀ i < p.1, ∀ s < 2, m.testBit (2*i+s) = true → s ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+s

/-- Out-degree of source row `i` (corresponding to `w5Out`). -/
def outW (m i : ℕ) : ℕ := (m.testBit (2*i)).toNat + (m.testBit (2*i+1)).toNat

/-- All source-direction pairs (corresponding to `w5Pairs`). -/
def pairsW (h : ℕ) : Finset (ℕ × ℕ) := (Finset.range h).product (Finset.range 2)

/-- In-degree count of target row `j` (Finset version, corresponding to `w5In`). -/
def inW (p : specAW) (m j : ℕ) : ℕ := ((pairsW p.1).filter fun e =>
  m.testBit (2*e.1+e.2) = true ∧ e.1+p.2.2 = j+e.2).card

/-- In-degree count of target row `j` (List.foldl version, corresponding to `w5InF`). -/
def inFW (p : specAW) (m j : ℕ) : ℕ :=
  (List.range p.1).foldl (fun acc i =>
    acc + (if m.testBit (2*i) && decide (i+p.2.2 = j) then 1 else 0) +
        (if m.testBit (2*i+1) && decide (i+p.2.2 = j+1) then 1 else 0)) 0

/-- Next state vector (corresponding to `w5Next`). -/
def nxW (p : specAW) (m : ℕ) : List ℕ := (List.range p.2.1).map (inFW p m)

/-- Single-row condition: the out-edges of each source row are completed to 2 (corresponding to `w5Row`). -/
def rowW (p : specAW) (z : List ℕ) (m : ℕ) : Prop := okW p m ∧ z.length = p.1 ∧
  ∀ i < p.1, z[i]?.getD 0 + outW m i = 2

/-- A filling run on one segment (corresponding to `w5Run`).
`runW ps z ms y`: starting from the in-degree vector `z`, following the specification
list `ps` and the mask list `ms`, the run ends at `y`. -/
def runW : List specAW → List ℕ → List ℕ → List ℕ → Prop
  | [], z, [], y => z = y
  | p::ps, z, m::ms, y => rowW p z m ∧ runW ps (nxW p m) ms y
  | _, _, _, _ => False

/-! ## Executable enumerator (corresponding to the A=5 version; independent of the parameter). -/

def okWb (p : specAW) (m : ℕ) : Bool :=
  Nat.blt m (2^(2*p.1)) &&
    (List.range p.1).all fun i =>
      (List.range 2).all fun s =>
        !m.testBit (2*i+s) || (Nat.ble s (i+p.2.2) && Nat.blt (i+p.2.2) (p.2.1+s))

def rowWb (p : specAW) (z : List ℕ) (m : ℕ) : Bool :=
  Nat.ble p.1 z.length && Nat.ble z.length p.1 && okWb p m &&
    (List.range p.1).all fun i => z[i]?.getD 0 + outW m i == 2

def rowsW (p : specAW) (z : List ℕ) : List ℕ :=
  (List.range (2^(2*p.1))).filter (rowWb p z)

def pickBW (p : specAW) (z : List ℕ) (i : ℕ) : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)].filter fun q =>
    (!q.1 || decide (i+p.2.2 < p.2.1)) &&
    (!q.2 || decide (1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1)) &&
    (q.1.toNat + q.2.toNat + z[i]?.getD 0 == 2)

def rowsFAuxW (p : specAW) (z : List ℕ) : ℕ → List (Fin (2*p.1) → Bool)
  | 0 => [fun _ => false]
  | k+1 => (rowsFAuxW p z k).flatMap fun g => (pickBW p z k).map fun q =>
      fun j => if j.val = 2*k then q.1 else if j.val = 2*k+1 then q.2 else g j

def rowsFW (p : specAW) (z : List ℕ) : List ℕ :=
  if z.length = p.1 then (rowsFAuxW p z p.1).map Nat.ofBits else []

def enumFW : List specAW → List ℕ → List (List ℕ × List ℕ)
  | [], z => [([], z)]
  | p :: ps, z =>
    (rowsFW p z).flatMap fun m => (enumFW ps (nxW p m)).map fun q => ((m :: q.1), q.2)

def enumW : List specAW → List ℕ → List (List ℕ × List ℕ)
  | [], z => [([], z)]
  | p :: ps, z =>
    (rowsW p z).flatMap fun m => (enumW ps (nxW p m)).map fun q => ((m :: q.1), q.2)

theorem okWb_iff (p : specAW) (m : ℕ) : okWb p m = true ↔ okW p m := by
  simp only [okWb, okW, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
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

theorem rowWb_iff (p : specAW) (z : List ℕ) (m : ℕ) : rowWb p z m = true ↔ rowW p z m := by
  simp only [rowWb, rowW, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq, okWb_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h3, by omega, h4⟩
  · rintro ⟨h3, hlen, h4⟩
    exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩

theorem rowsW_spec (p : specAW) (z : List ℕ) :
    (rowsW p z).Nodup ∧ ∀ m, m ∈ rowsW p z ↔ rowW p z m := by
  refine ⟨List.Nodup.filter _ List.nodup_range, fun m => ?_⟩
  rw [rowsW, List.mem_filter, List.mem_range, rowWb_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- Single-row enumeration characterisation in `roles` form (corresponding to `w5_pickB_iff`). -/
theorem pickBW_iff {p : specAW} {z : List ℕ} {i : ℕ} {b0 b1 : Bool} :
    (b0, b1) ∈ pickBW p z i ↔ (b0 = true → i+p.2.2 < p.2.1) ∧
    (b1 = true → 1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1) ∧
    b0.toNat + b1.toNat + z[i]?.getD 0 = 2 := by
  cases b0 <;> cases b1 <;> simp [pickBW] <;> tauto

theorem pickBW_spec {p : specAW} {z : List ℕ} {i : ℕ} {b0 b1 : Bool}
    (h : (b0, b1) ∈ pickBW p z i) :
    (b0 = true → i+p.2.2 < p.2.1) ∧ (b1 = true → 1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1) ∧
    b0.toNat + b1.toNat + z[i]?.getD 0 = 2 := pickBW_iff.mp h

theorem auxW_spec {p : specAW} {z : List ℕ} (k : ℕ) (hk : k ≤ p.1) (f : Fin (2*p.1) → Bool)
    (hf : f ∈ rowsFAuxW p z k) :
    (∀ i (hi : i < k), (f ⟨2*i, by omega⟩, f ⟨2*i+1, by omega⟩) ∈ pickBW p z i) ∧
    (∀ j, 2*k ≤ j.val → f j = false) := by
  induction k generalizing f with
  | zero =>
    simp only [rowsFAuxW, List.mem_singleton] at hf
    subst hf
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, fun j _ => rfl⟩
  | succ k ih =>
    simp only [rowsFAuxW, List.mem_flatMap, List.mem_map] at hf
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

theorem auxW_complete {p : specAW} {z : List ℕ} (k : ℕ) (hk : k ≤ p.1) (f : Fin (2*p.1) → Bool)
    (hf0 : ∀ i (hi : i < k), (f ⟨2*i, by omega⟩, f ⟨2*i+1, by omega⟩) ∈ pickBW p z i)
    (hfzero : ∀ j, 2*k ≤ j.val → f j = false) : f ∈ rowsFAuxW p z k := by
  induction k generalizing f with
  | zero =>
    simp only [rowsFAuxW, List.mem_singleton]
    funext j
    exact hfzero j (Nat.zero_le _)
  | succ k ih =>
    simp only [rowsFAuxW, List.mem_flatMap, List.mem_map]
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

theorem rowsFW_iff {p : specAW} {z : List ℕ} {m : ℕ} :
    m ∈ rowsFW p z ↔ rowW p z m := by
  unfold rowsFW
  split_ifs with hz
  · rw [List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨hspec, -⟩ := auxW_spec p.1 (le_refl _) f hf
      refine ⟨⟨Nat.ofBits_lt_two_pow f, ?_⟩, hz, ?_⟩
      · intro i hi s hs hb
        have h2 : 2*i+s < 2*p.1 := by omega
        have hbit : (Nat.ofBits f).testBit (2*i+s) = f ⟨2*i+s, h2⟩ := Nat.testBit_ofBits_lt f _ _
        rw [hbit] at hb
        have hp := pickBW_spec (hspec i hi)
        rcases (by omega : s = 0 ∨ s = 1) with rfl|rfl
        · have e : (⟨2*i+0, h2⟩ : Fin (2*p.1)) = ⟨2*i, by omega⟩ := Fin.ext (by simp)
          rw [e] at hb
          exact ⟨Nat.zero_le _, by simpa using hp.1 hb⟩
        · exact hp.2.1 hb
      · intro i hi
        have hp := pickBW_spec (hspec i hi)
        have e0 : (Nat.ofBits f).testBit (2*i) = f ⟨2*i, by omega⟩ := Nat.testBit_ofBits_lt f _ _
        have e1 : (Nat.ofBits f).testBit (2*i+1) = f ⟨2*i+1, by omega⟩ := Nat.testBit_ofBits_lt f _ _
        show z[i]?.getD 0 + outW (Nat.ofBits f) i = 2
        rw [outW, e0, e1]
        omega
    · rintro ⟨hok, -, hrow2⟩
      refine ⟨fun j => m.testBit j.val, ?_, ?_⟩
      · apply auxW_complete p.1 (le_refl _)
        · intro i hi
          have hb0 : m.testBit (2*i) = true → i+p.2.2 < p.2.1 := fun hb => (hok.2 i hi 0 (by omega) hb).2
          have hb1 : m.testBit (2*i+1) = true → 1 ≤ i+p.2.2 ∧ i+p.2.2 < p.2.1+1 :=
            fun hb => hok.2 i hi 1 (by omega) hb
          have hr := hrow2 i hi
          rw [outW] at hr
          have e0 : m.testBit (⟨2*i, by omega⟩ : Fin (2*p.1)).val = m.testBit (2*i) := rfl
          have e1 : m.testBit (⟨2*i+1, by omega⟩ : Fin (2*p.1)).val = m.testBit (2*i+1) := rfl
          rw [e0, e1] at ⊢
          apply pickBW_iff.mpr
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

theorem enumFW_mem (ps : List specAW) (z ms y : List ℕ) :
    (ms, y) ∈ enumFW ps z ↔ runW ps z ms y := by
  induction ps generalizing z ms y with
  | nil => cases ms <;> simp [enumFW, runW, eq_comm]
  | cons p ps ih =>
    rw [enumFW, List.mem_flatMap]
    cases ms with
    | nil => simp [runW]
    | cons m ms =>
      constructor
      · rintro ⟨m', hm', hmem⟩
        simp only [List.mem_map] at hmem
        obtain ⟨q, hq, hqe⟩ := hmem
        simp only [Prod.mk.injEq, List.cons.injEq] at hqe
        obtain ⟨⟨hm, hq1⟩, hq2⟩ := hqe
        subst hm
        refine ⟨rowsFW_iff.mp hm', ?_⟩
        simpa [hq1, hq2] using (ih _ _ _).mp hq
      · rintro ⟨hrow, hrun⟩
        refine ⟨m, rowsFW_iff.mpr hrow, ?_⟩
        simp only [List.mem_map]
        exact ⟨(ms, y), (ih _ _ _).mpr hrun, rfl⟩

def runBW : List specAW → List ℕ → List ℕ → List ℕ → Bool
  | [], z, [], y => z == y
  | p::ps, z, m::ms, y => rowWb p z m && runBW ps (nxW p m) ms y
  | _, _, _, _ => false

theorem runBW_iff (ps : List specAW) (z ms y : List ℕ) :
    runBW ps z ms y = true ↔ runW ps z ms y := by
  induction ps generalizing z ms y with
  | nil =>
    cases ms with
    | nil =>
      show (z == y) = true ↔ z = y
      simp only [beq_iff_eq]
    | cons m ms => simp [runBW, runW]
  | cons p ps ih =>
    cases ms with
    | nil => simp only [runBW, runW, Bool.false_eq_true, false_iff]
    | cons m ms =>
      constructor
      · intro h
        simp only [runBW, Bool.and_eq_true] at h
        exact ⟨(rowWb_iff _ _ _).mp h.1, (ih _ _ _).mp h.2⟩
      · intro h
        obtain ⟨h1, h2⟩ := h
        simp only [runBW, Bool.and_eq_true]
        exact ⟨(rowWb_iff _ _ _).mpr h1, (ih _ _ _).mpr h2⟩

def runLFW (ps : List specAW) (z ms y : List ℕ) : Bool :=
  (enumFW ps z).any fun q => q.1 == ms && q.2 == y

theorem runLFW_iff (ps : List specAW) (z ms y : List ℕ) :
    runLFW ps z ms y = true ↔ runW ps z ms y := by
  rw [runLFW, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hqe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have := (enumFW_mem ps z q.1 q.2).mp hq
    rw [h1, h2] at this
    exact this
  · intro h
    exact ⟨(ms, y), (enumFW_mem ps z ms y).mpr h, by simp⟩

theorem enumW_spec (ps : List specAW) (z : List ℕ) : (enumW ps z).Nodup ∧
    ∀ ms y, (ms, y) ∈ enumW ps z ↔ runW ps z ms y := by
  induction ps generalizing z with
  | nil =>
    constructor
    · simp [enumW]
    · intro ms y
      cases ms <;> simp [enumW, runW, eq_comm]
  | cons p ps ih =>
    have hasm : ∀ (m : ℕ) (q1 q2 : List ℕ × List ℕ),
        ((m :: q1.1 : List ℕ), q1.2) = ((m :: q2.1 : List ℕ), q2.2) → q1 = q2 := by
      intro m q1 q2 h
      obtain ⟨a1, b1⟩ := q1
      obtain ⟨a2, b2⟩ := q2
      simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact Prod.ext h.1.2 h.2
    constructor
    · rw [enumW, List.nodup_flatMap]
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
        have hEq : ((rowsW p z)[i] :: q1.1 : List ℕ) =
            ((rowsW p z)[j] :: q2.1 : List ℕ) := by
          have e1 : (Prod.fst ((rowsW p z)[i] :: q1.1, q1.2)) = (rowsW p z)[i] :: q1.1 := rfl
          have e2 : (Prod.fst ((rowsW p z)[j] :: q2.1, q2.2)) = (rowsW p z)[j] :: q2.1 := rfl
          rw [← e1, ← e2, congrArg Prod.fst hq1, congrArg Prod.fst hq2]
        exact absurd ((List.Nodup.getElem_inj_iff (rowsW_spec p z).1).mp (List.cons.inj hEq).1)
          (by omega)
    · intro ms y
      rw [enumW, List.mem_flatMap]
      cases ms with
      | nil =>
        constructor
        · rintro ⟨m, _, hmem⟩
          simp at hmem
        · intro h
          simp [runW] at h
      | cons m ms =>
        constructor
        · rintro ⟨m', hm', hmem⟩
          simp only [List.mem_map] at hmem
          obtain ⟨q, hq, hqe⟩ := hmem
          simp only [Prod.mk.injEq, List.cons.injEq] at hqe
          obtain ⟨⟨hm, hq1⟩, hq2⟩ := hqe
          subst hm
          refine ⟨(rowsW_spec p z).2 m' |>.mp hm', ?_⟩
          simpa [hq1, hq2] using (ih _).2 q.1 q.2 |>.mp hq
        · rintro ⟨hrow, hrun⟩
          refine ⟨m, (rowsW_spec p z).2 m |>.mpr hrow, ?_⟩
          simp only [List.mem_map]
          exact ⟨(ms, y), (ih _).2 ms y |>.mpr hrun, rfl⟩

def runLW (ps : List specAW) (z ms y : List ℕ) : Bool :=
  (enumW ps z).any fun q => q.1 == ms && q.2 == y

theorem runLW_iff (ps : List specAW) (z ms y : List ℕ) :
    runLW ps z ms y = true ↔ runW ps z ms y := by
  rw [runLW, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hqe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hqe
    obtain ⟨h1, h2⟩ := hqe
    have := (enumW_spec ps z).2 q.1 q.2 |>.mp hq
    rw [h1, h2] at this
    exact this
  · intro h
    exact ⟨(ms, y), (enumW_spec ps z).2 ms y |>.mpr h, by simp⟩

/-! ## General mask-family interface (corresponding to `w5Masks`/`w5_letters`; statements generalised, proofs in the Boxes/Codec files). -/

/-- Cut width (forwarding `Graph.cutWidth`): the cut column has height `2⌊A/2⌋+1`
(for A=2 it is 3, for A=3 it is 3, for A=4 it is 5, for A=5 it is 5). -/
def cutWidthW (A : ℕ) : ℕ := 2 * (A / 2) + 1

/-- The all-ones in-degree vector at the cut (for A=5 this is `[1,1,1,1,1]`). -/
def onesW (A : ℕ) : List ℕ := List.replicate (cutWidthW A) 1

/-- Shift specification-word interface (forwarding `Cols.shiftSpecs`; for A=5 this is exactly `w5Shift`). -/
def shiftSpecsW (A : ℕ) (big : Bool) : List specAW := shiftSpecs A big

/-- Encoding lower bound `lo_k` (equation (L3)): `j=|k-(A-1)|`; if `j` is even then
`j/2`, and if `j` is odd then `A-(j+1)/2`. -/
def loEncW (A k : ℕ) : ℕ :=
  let j := if k ≥ A - 1 then k - (A - 1) else (A - 1) - k
  if j % 2 = 0 then j / 2 else A - (j + 1) / 2

/-- Recover the letter bits from a filling mask (the map Phi of the decoding theorem):
`p_k` is the number of `+a` edges in segment `k` (the count of bit `s=0`),
`b_k = (p_k - lo_k) XOR ((k+A) mod 2)`, where `lo_k` is given by (L3). -/
def decodeBitW (A k : ℕ) (ps : List specAW) (ms : List ℕ) : Bool :=
  let p := ps[k]?.getD (0, 0, 0)
  let m := ms[k]?.getD 0
  let cnt := ((List.range p.1).map fun i => m.testBit (2 * i)).count true
  decide (((cnt - loEncW A k) % 2 + (k + A) % 2) % 2 = 1)

/-- The general mask family (corresponding to `w5Masks`): `enumW` enumerates the fillings
from ones to ones, filtered by `decodeBitW` (computable). On the B branch two extra (VU)
steps are applied on the shift word, and Phi reads only the first `2A-1` bits, while the
corresponding segment of a B filling does not decode to all zeros; hence the B branch is
treated separately, taking the unique filling (the uniqueness in the lemma `setup:Bletter`),
rather than sharing the same filter as the S branch. -/
def masksW (A : ℕ) : Bits → List ℕ := fun x =>
  let ps := shiftSpecsW A (decide (x = letterB A))
  let cands := (enumW ps (onesW A)).filter fun q : List ℕ × List ℕ =>
    (q.2 == onesW A) &&
      (if x = letterB A then true
       else (((List.range (2 * A - 1)).map fun k => decodeBitW A k ps q.1) == x))
  (cands.map fun q : List ℕ × List ℕ => q.1)[0]?.getD []

/-- Decoded-bit list (the naming of the inline filter condition of `masksW`, first `2A-1` bits). -/
def decListW (A : ℕ) (ps : List specAW) (ms : List ℕ) : Bits :=
  (List.range (2 * A - 1)).map fun k => decodeBitW A k ps ms

theorem masksW_eq_def (A : ℕ) (x : Bits) :
    masksW A x =
      (((enumW (shiftSpecsW A (decide (x = letterB A))) (onesW A)).filter fun q =>
        (q.2 == onesW A) &&
          (if x = letterB A then true
           else (decListW A (shiftSpecsW A (decide (x = letterB A))) q.1 == x))).map
        fun q => q.1)[0]?.getD [] := rfl

theorem runW_lengthW (ps : List specAW) (z ms y : List ℕ) (h : runW ps z ms y) :
    ms.length = ps.length := by
  induction ps generalizing z ms y with
  | nil =>
    cases ms with
    | nil => rfl
    | cons m ms => simp [runW] at h
  | cons p ps ih =>
    cases ms with
    | nil => simp [runW] at h
    | cons m ms =>
      obtain ⟨-, hrun⟩ := h
      simp [ih _ _ _ hrun]

/-- `masksW` takes the first candidate: when a candidate filling exists, `masksW` is the
head mask of that candidate table and satisfies the filter condition. -/
theorem masksW_head {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x ∨ x = letterB A)
    (hex : ∃ ms : List ℕ,
      (ms, onesW A) ∈ enumW (shiftSpecsW A (decide (x = letterB A))) (onesW A) ∧
      (x = letterB A ∨ decListW A (shiftSpecsW A (decide (x = letterB A))) ms = x)) :
    ∃ m₀ : List ℕ, masksW A x = m₀ ∧
      (m₀, onesW A) ∈ enumW (shiftSpecsW A (decide (x = letterB A))) (onesW A) ∧
      (x = letterB A ∨ decListW A (shiftSpecsW A (decide (x = letterB A))) m₀ = x) := by
  obtain ⟨ms₀, henum, hcond⟩ := hex
  set ps := shiftSpecsW A (decide (x = letterB A)) with hpsdef
  set pred : List ℕ × List ℕ → Bool := fun q =>
    (q.2 == onesW A) &&
      (if x = letterB A then true else (decListW A ps q.1 == x)) with hpreddef
  have hmem0 : (ms₀, onesW A) ∈ (enumW ps (onesW A)).filter pred := by
    rw [List.mem_filter]
    refine ⟨henum, ?_⟩
    rw [hpreddef]
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨trivial, ?_⟩
    by_cases hxB : x = letterB A
    · rw [if_pos hxB]
    · rw [if_neg hxB]
      rcases hcond with h | h
      · exact absurd h hxB
      · exact show (decListW A (shiftSpecsW A (decide (x = letterB A))) ms₀ == x) = true from by
          rw [beq_iff_eq]; exact h
  have hne : ((enumW ps (onesW A)).filter pred) ≠ [] := by
    intro he
    rw [he] at hmem0
    simp at hmem0
  obtain ⟨q, qs, hqs⟩ := List.exists_cons_of_ne_nil hne
  have hqmem : q ∈ (enumW ps (onesW A)).filter pred := by rw [hqs]; exact List.mem_cons_self
  rw [List.mem_filter] at hqmem
  obtain ⟨hqenum, hqpred⟩ := hqmem
  rw [hpreddef] at hqpred
  simp only [Bool.and_eq_true, beq_iff_eq] at hqpred
  obtain ⟨hq2, hqif⟩ := hqpred
  refine ⟨q.1, ?_, ?_, ?_⟩
  · rw [masksW_eq_def, ← hpsdef, ← hpreddef, hqs]
    simp
  · have e : q = (q.1, onesW A) := Prod.ext rfl hq2
    rw [e] at hqenum
    exact hqenum
  · by_cases hxB : x = letterB A
    · exact Or.inl hxB
    · rw [if_neg hxB] at hqif
      exact Or.inr (beq_iff_eq.mp hqif)


-- ========== Bridge lemmas (names suffixed `_g`) ==========

theorem foldl_add_map_sum_local : ∀ (l : List ℕ) (f : ℕ → ℕ) (acc : ℕ),
    l.foldl (fun acc i => acc + f i) acc = acc + (l.map f).sum := by
  intro l f
  induction l with
  | nil => intro acc; simp
  | cons a t ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem map_range_sum_l : ∀ (n : ℕ) (f : ℕ → ℕ),
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem inFW_eq_sum_local (p : specAW) (m j : ℕ) :
    inFW p m j = ∑ i ∈ Finset.range p.1,
      ((m.testBit (2*i) && decide (i+p.2.2 = j)).toNat +
       (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat) := by
  unfold inFW
  have e : ∀ i : ℕ, (if m.testBit (2*i) && decide (i+p.2.2 = j) then 1 else 0) +
        (if m.testBit (2*i+1) && decide (i+p.2.2 = j+1) then 1 else 0)
      = (m.testBit (2*i) && decide (i+p.2.2 = j)).toNat +
        (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat := by
    intro i
    by_cases h0 : (m.testBit (2*i) && decide (i+p.2.2 = j)) = true <;>
    by_cases h1 : (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)) = true <;>
    simp [h0, h1]
  rw [show (fun acc i =>
        acc + (if m.testBit (2*i) && decide (i+p.2.2 = j) then 1 else 0) +
            (if m.testBit (2*i+1) && decide (i+p.2.2 = j+1) then 1 else 0))
      = (fun acc i => acc +
        ((m.testBit (2*i) && decide (i+p.2.2 = j)).toNat +
         (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat)) from
    funext fun acc => funext fun i => by have := e i; omega]
  rw [foldl_add_map_sum_local, map_range_sum_l]
  simp

theorem nxW_getD_l {p : specAW} {m : ℕ} {j : ℕ} (hj : j < p.2.1) :
    (nxW p m)[j]?.getD 0 = inFW p m j := by
  simp [nxW, hj]

/-- Every in-degree count is at most 2: at most the upper contribution at `i=j-t` and the
lower contribution at `i=j+1-t`, each at most 1. -/
theorem inFW_le_two_all (p : specAW) (m j : ℕ) : inFW p m j ≤ 2 := by
  rw [inFW_eq_sum_local]
  have hle1 : ∀ i ∈ Finset.range p.1,
      (m.testBit (2*i) && decide (i+p.2.2 = j)).toNat +
        (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat ≤
      (if i = j - p.2.2 then 1 else 0) + (if i = j + 1 - p.2.2 then 1 else 0) := by
    intro i _
    have hb0 : (m.testBit (2*i) && decide (i+p.2.2 = j)).toNat ≤
        (if i = j - p.2.2 then 1 else 0) := by
      by_cases h0 : (m.testBit (2*i) && decide (i+p.2.2 = j)) = true
      · have e0 : i = j - p.2.2 := by
          have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h0).2
          omega
        rw [if_pos e0]
        simp only [h0, Bool.toNat_true]
        omega
      · have hz : (m.testBit (2*i) && decide (i+p.2.2 = j)).toNat = 0 := by
          cases h : (m.testBit (2*i) && decide (i+p.2.2 = j)) with
          | false => rfl
          | true => exact absurd h h0
        rw [hz]; exact Nat.zero_le _
    have hb1 : (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat ≤
        (if i = j + 1 - p.2.2 then 1 else 0) := by
      by_cases h1 : (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)) = true
      · have e1 : i = j + 1 - p.2.2 := by
          have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
          omega
        rw [if_pos e1]
        simp only [h1, Bool.toNat_true]
        omega
      · have hz : (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat = 0 := by
          cases h : (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)) with
          | false => rfl
          | true => exact absurd h h1
        rw [hz]; exact Nat.zero_le _
    exact Nat.add_le_add hb0 hb1
  refine le_trans (Finset.sum_le_sum hle1) ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range p.1, (if i = j - p.2.2 then (1:ℕ) else 0)) ≤ 1 := by
    by_cases hc : j - p.2.2 < p.1
    · have hsingle : (∑ i ∈ Finset.range p.1, (if i = j - p.2.2 then (1:ℕ) else 0)) =
          (if j - p.2.2 = j - p.2.2 then (1:ℕ) else 0) := by
        refine Finset.sum_eq_single (j - p.2.2) ?_ ?_
        · intro b _ hb
          exact if_neg hb
        · intro hmem
          exact absurd (Finset.mem_range.mpr hc) hmem
      rw [hsingle]
      simp
    · have hz : (∑ i ∈ Finset.range p.1, (if i = j - p.2.2 then (1:ℕ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact if_neg (by omega)
      omega
  have h2 : (∑ i ∈ Finset.range p.1, (if i = j + 1 - p.2.2 then (1:ℕ) else 0)) ≤ 1 := by
    by_cases hc : j + 1 - p.2.2 < p.1
    · have hsingle : (∑ i ∈ Finset.range p.1, (if i = j + 1 - p.2.2 then (1:ℕ) else 0)) =
          (if j + 1 - p.2.2 = j + 1 - p.2.2 then (1:ℕ) else 0) := by
        refine Finset.sum_eq_single (j + 1 - p.2.2) ?_ ?_
        · intro b _ hb
          exact if_neg hb
        · intro hmem
          exact absurd (Finset.mem_range.mpr hc) hmem
      rw [hsingle]
      simp
    · have hz : (∑ i ∈ Finset.range p.1, (if i = j + 1 - p.2.2 then (1:ℕ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact if_neg (by omega)
      omega
  omega

def boxVecL (w : ℕ) (z : List ℕ) (i : Fin w) := z[i.val]?.getD 0

theorem rowW_realised_l {p : specAW} {m : ℕ} {z : List ℕ} (h : rowW p z m) :
    realisedMask (t := p.2.2) (boxVecL p.1 z) (boxVecL p.2.1 (nxW p m))
      (fun i => m.testBit (2*i.val)) := by
  have hr (i : Fin p.1) := h.2.2 i.val i.isLt
  simp only [outW] at hr
  have hu (i : Fin p.1) : m.testBit (2*i.val) = true → upIn p.2.1 p.2.2 i.val :=
    fun b => (h.1.2 _ i.isLt 0 (by decide) b).2
  have hl (i : Fin p.1) : m.testBit (2*i.val+1) = true → lowIn p.2.1 p.2.2 i.val := by
    intro b
    have := h.1.2 _ i.isLt 1 (by decide) b
    unfold lowIn; omega
  unfold realisedMask boxVecL
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; have := hr i; omega
  · intro i
    have e := hr i
    have a := hu i
    have b := hl i
    cases x : m.testBit (2*i.val) <;> cases y : m.testBit (2*i.val+1) <;>
      simp [x,y] at e a b ⊢ <;> (try split_ifs) <;> omega
  · intro i
    have e := hr i
    have a := hu i
    have b := hl i
    cases x : m.testBit (2*i.val) <;> cases y : m.testBit (2*i.val+1) <;>
      simp [x,y,bit] at e a b ⊢ <;> (try split_ifs) <;> first | assumption | omega | simp_all
  · intro i hi _
    have e := hr i
    cases x : m.testBit (2*i.val) <;> cases y : m.testBit (2*i.val+1) <;> simp [x,y,hi] at e ⊢
  · intro i hi
    have e := hr i
    cases x : m.testBit (2*i.val) <;> cases y : m.testBit (2*i.val+1) <;> simp [x,y,hi] at e ⊢
  · funext j
    rw [nxW_getD_l j.isLt, inFW_eq_sum_local, ← Fin.sum_univ_eq_sum_range]
    unfold targetOf
    apply Finset.sum_congr rfl
    intro i _
    have e := hr i
    have a : (1 ≤ i.val + p.2.2 ∧ j.val = i.val + p.2.2 - 1) ↔ i.val + p.2.2 = j.val + 1 := by omega
    simp only [rowC_decomp, a, eq_comm (a := j.val)]
    cases x : m.testBit (2*i.val) <;> cases y : m.testBit (2*i.val+1) <;>
      simp [x,y,bit] at e ⊢ <;> (try split_ifs) <;> simp_all [Bool.toNat] <;> omega

theorem nxW_apply {p : specAW} {m : ℕ} {j : ℕ} (hj : j < p.2.1) :
    (nxW p m)[j]?.getD 0 =
      ((List.range p.1).map fun i => (m.testBit (2*i) && decide (i+p.2.2 = j)).toNat +
        (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat).sum := by
  rw [nxW_getD_l hj, inFW_eq_sum_local, map_range_sum_l]

theorem count_up_eq {p : specAW} {m : ℕ} :
    ((List.range p.1).map fun i => m.testBit (2 * i)).count true =
      ((List.range p.1).map fun i => (m.testBit (2*i) && decide (i+p.2.2 = i+p.2.2)).toNat).sum := by
  have aux : ∀ (n s : ℕ),
      (((List.range n).map fun i => m.testBit (2 * (s + i))).count true) =
        ((List.range n).map fun i => (m.testBit (2 * (s + i)) && decide (s + i + p.2.2 = s + i + p.2.2)).toNat).sum := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.count_append]
      have h1 : (List.map (fun i => m.testBit (2 * (s + i))) [n]).count true =
          (List.map (fun i => (m.testBit (2 * (s + i)) && decide (s + i + p.2.2 = s + i + p.2.2)).toNat) [n]).sum := by
        cases h : m.testBit (2 * (s + n)) <;> simp [h]
      rw [ih s, h1]
  have := aux p.1 0
  simpa using this

-- ========== `shiftSpecs` entrywise bridge ==========

theorem shiftSpecs_eq_rotate (hA : 2 ≤ A) (big : Bool) :
    shiftSpecs A big = (segSpecs A big).rotate ((segSpecs A big).length - (A - 2)) := by
  unfold shiftSpecs
  rw [List.rotate_eq_drop_append_take]
  have h := segSpecs_length A hA big
  omega

theorem segSpecs_get_shift (hA : 2 ≤ A) {big : Bool} {k : ℕ}
    (hk : k < 2 * A - 1 + 2 * (if big then 1 else 0)) :
    (shiftSpecs A big)[k]? =
      (segSpecs A big)[(k + ((segSpecs A big).length - (A - 2))) % (segSpecs A big).length]? := by
  have hlen : (segSpecs A big).length = 2 * A - 1 + 2 * (if big then 1 else 0) :=
    segSpecs_length A hA big
  have hk' : k < (segSpecs A big).length := by omega
  rw [shiftSpecs_eq_rotate hA big, List.getElem?_rotate hk']

/-- Piecewise specification (same shape as the right-hand side of `segSpecs_get`; parameter denoted `j`). -/
def pwSpec (A : ℕ) (big : Bool) (j : ℕ) : ℕ × ℕ × ℕ :=
  if j = 0 then specD A
  else if j = 1 then specU A
  else if (big ∧ j = 2) then specV A
  else if (big ∧ j = 3) then specU A
  else if j = (2 * A - 1 + 2 * (if big then 1 else 0)) - 1 then specE A
  else if Even (j - (2 + 2 * (if big then 1 else 0))) then specE A else specD A

theorem segSpecs_get_pw (hA : 2 ≤ A) {big : Bool} {k : ℕ}
    (hk : k < 2 * A - 1 + 2 * (if big then 1 else 0)) :
    (segSpecs A big)[k]? = some (pwSpec A big k) :=
  segSpecs_get hA hk

theorem shiftSpecs_get_pw (hA : 2 ≤ A) {big : Bool} {k : ℕ}
    (hk : k < 2 * A - 1 + 2 * (if big then 1 else 0)) :
    (shiftSpecs A big)[k]? = some (pwSpec A big ((k + ((segSpecs A big).length - (A - 2))) % (segSpecs A big).length)) := by
  rw [segSpecs_get_shift hA hk]
  have hj : (k + ((segSpecs A big).length - (A - 2))) % (segSpecs A big).length
      < 2 * A - 1 + 2 * (if big then 1 else 0) := by
    have hlen := segSpecs_length A hA big
    have hpos : 0 < (segSpecs A big).length := by omega
    have := Nat.mod_lt (k + ((segSpecs A big).length - (A - 2))) hpos
    omega
  exact segSpecs_get_pw hA hj

theorem pwSpec_false_mk (hA : 2 ≤ A) (j : ℕ) :
    pwSpec A false j = if j = 0 then specD A
      else if j = 1 then specU A
      else if j = (2 * A - 1) - 1 then specE A
      else if Even (j - 2) then specE A else specD A := by
  unfold pwSpec
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, add_zero]

/-- Image of the left shift: the starting point of the specification. When the segment index is
`j=(k+A+1)%N` (with `N=2A-1`), `pwSpec false j = specTable (regime k)`; the branch of `j` is
determined regime by regime by omega. -/
theorem shiftSpecs_false_get_spec (hA : 2 ≤ A) (k : ℕ) (hk : k < 2 * A - 1) :
    (shiftSpecs A false)[k]? = some (spec A k) := by
  have hrep : (shiftSpecs A false)[k]? = some (pwSpec A false ((k + (A + 1)) % (2 * A - 1))) := by
    have h := shiftSpecs_get_pw (A := A) hA (big := false) (k := k) (by simpa using hk)
    have hlen : (segSpecs A false).length = 2 * A - 1 := by
      have h2 := segSpecs_length A hA false
      simpa using h2
    rw [hlen] at h
    have heq : (k + (2 * A - 1 - (A - 2))) % (2 * A - 1) = (k + (A + 1)) % (2 * A - 1) := by
      congr 2
      omega
    rw [heq] at h
    exact h
  rw [hrep, spec_regimes A k hk]
  set N := 2 * A - 1 with hNdef
  set j := (k + (A + 1)) % N with hjdef
  have hNpos : 0 < N := by omega
  have hjlt : j < N := Nat.mod_lt _ hNpos
  have hjeq : j = k + A + 1 ∨ j = k + A + 1 - N := by
    have h2 : k + (A + 1) < 2 * N := by omega
    have hmod := Nat.mod_add_div (k + (A + 1)) N
    have hdiv : (k + (A + 1)) / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
    have hcases : (k + (A + 1)) / N = 0 ∨ (k + (A + 1)) / N = 1 := by
      rcases Nat.eq_zero_or_pos ((k + (A + 1)) / N) with hz | hz
      · exact Or.inl hz
      · have h1 : (k + (A + 1)) / N = 1 := by omega
        exact Or.inr h1
    rcases hcases with hd | hd
    · left
      rw [hjdef]
      have hlt : k + (A + 1) < N := by
        have h4 : (k + (A + 1)) / N = 0 := hd
        rw [Nat.div_eq_zero_iff] at h4
        omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · right
      rw [hjdef]
      have h5 : (k + (A + 1)) % N + N * 1 = k + (A + 1) := by
        have := hmod
        rw [hd] at this
        omega
      omega
  unfold pwSpec regime specTable specD specU specE specV
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  by_cases h1 : k < A - 1
  · rw [if_pos h1]
    by_cases hp : (k + A) % 2 = 1
    · rw [if_pos hp]
      -- R1b = (A,A+1,1) = specE; in one of the two branches for j, the last entry E or the Even branch
      have hjE : j = 2 * A - 1 + 2 * 0 - 1 ∨ Even (j - (2 + 2 * 0)) := by
        rcases hjeq with h | h
        · right
          have hjval : j = k + A + 1 := h
          have hm2 : (k + A) % 2 = 1 := hp
          have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
          have hdiv2 : (k + A + 1) / 2 = (k + A - 1) / 2 + 1 := by omega
          rw [Nat.even_iff]
          omega
        · right
          have hjval : j = k + A + 1 - N := h
          have hm2 : (k + A) % 2 = 1 := hp
          have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
          rw [Nat.even_iff]
          omega
      rcases hjE with h | h
      · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_pos h]
      · by_cases hlast : j = 2 * A - 1 + 2 * 0 - 1
        · have hj01 : ¬ j = 0 ∧ ¬ j = 1 := by
            have hpar : (k + A) % 2 = 1 := hp
            have hN2 : N = 2 * A - 1 := hNdef
            have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
            have hmod2 : (k + (A + 1)) % N + N * ((k + (A + 1)) / N) = k + (A + 1) := Nat.mod_add_div _ _
            have hdiv2 : (k + (A + 1)) / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            constructor
            · intro hc
              rw [hjdef] at hc
              have hcases2 : (k + (A + 1)) / N = 0 ∨ (k + (A + 1)) / N = 1 := by
                have hq3 : (k + (A + 1)) / N < 2 := hdiv2
                rcases Nat.eq_zero_or_pos ((k + (A + 1)) / N) with hz | hz
                · exact Or.inl hz
                · have h1q : (k + (A + 1)) / N = 1 := by omega
                  exact Or.inr h1q
              rcases hcases2 with hd | hd
              · have hlt : k + (A + 1) < N := by
                  have h4 : (k + (A + 1)) / N = 0 := hd
                  rw [Nat.div_eq_zero_iff] at h4
                  omega
                rw [Nat.mod_eq_of_lt hlt] at hc
                omega
              · have h5 : (k + (A + 1)) % N + N * 1 = k + (A + 1) := by
                  rw [hd] at hmod2
                  omega
                omega
            · intro hc
              rw [hjdef] at hc
              have hcases2 : (k + (A + 1)) / N = 0 ∨ (k + (A + 1)) / N = 1 := by
                have hq3 : (k + (A + 1)) / N < 2 := hdiv2
                rcases Nat.eq_zero_or_pos ((k + (A + 1)) / N) with hz | hz
                · exact Or.inl hz
                · have h1q : (k + (A + 1)) / N = 1 := by omega
                  exact Or.inr h1q
              rcases hcases2 with hd | hd
              · have hlt : k + (A + 1) < N := by
                  have h4 : (k + (A + 1)) / N = 0 := hd
                  rw [Nat.div_eq_zero_iff] at h4
                  omega
                rw [Nat.mod_eq_of_lt hlt] at hc
                omega
              · have h5 : (k + (A + 1)) % N + N * 1 = k + (A + 1) := by
                  rw [hd] at hmod2
                  omega
                omega
          rw [if_neg hj01.1, if_neg hj01.2, if_pos hlast]
        · have hj01 : ¬ j = 0 ∧ ¬ j = 1 := by
            have hpar : (k + A) % 2 = 1 := hp
            have hN2 : N = 2 * A - 1 := hNdef
            have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
            have hmod2 : (k + (A + 1)) % N + N * ((k + (A + 1)) / N) = k + (A + 1) := Nat.mod_add_div _ _
            have hdiv2 : (k + (A + 1)) / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            constructor
            · intro hc
              rw [hjdef] at hc
              have hcases2 : (k + (A + 1)) / N = 0 ∨ (k + (A + 1)) / N = 1 := by
                have hq3 : (k + (A + 1)) / N < 2 := hdiv2
                rcases Nat.eq_zero_or_pos ((k + (A + 1)) / N) with hz | hz
                · exact Or.inl hz
                · have h1q : (k + (A + 1)) / N = 1 := by omega
                  exact Or.inr h1q
              rcases hcases2 with hd | hd
              · have hlt : k + (A + 1) < N := by
                  have h4 : (k + (A + 1)) / N = 0 := hd
                  rw [Nat.div_eq_zero_iff] at h4
                  omega
                rw [Nat.mod_eq_of_lt hlt] at hc
                omega
              · have h5 : (k + (A + 1)) % N + N * 1 = k + (A + 1) := by
                  rw [hd] at hmod2
                  omega
                omega
            · intro hc
              rw [hjdef] at hc
              have hcases2 : (k + (A + 1)) / N = 0 ∨ (k + (A + 1)) / N = 1 := by
                have hq3 : (k + (A + 1)) / N < 2 := hdiv2
                rcases Nat.eq_zero_or_pos ((k + (A + 1)) / N) with hz | hz
                · exact Or.inl hz
                · have h1q : (k + (A + 1)) / N = 1 := by omega
                  exact Or.inr h1q
              rcases hcases2 with hd | hd
              · have hlt : k + (A + 1) < N := by
                  have h4 : (k + (A + 1)) / N = 0 := hd
                  rw [Nat.div_eq_zero_iff] at h4
                  omega
                rw [Nat.mod_eq_of_lt hlt] at hc
                omega
              · have h5 : (k + (A + 1)) % N + N * 1 = k + (A + 1) := by
                  rw [hd] at hmod2
                  omega
                omega
          rw [if_neg hj01.1, if_neg hj01.2, if_neg hlast, if_pos h]
    · rw [if_neg hp]
      -- R1a = (A+1,A,0) = specD; the j=0 or odd branch
      have hjD : j = 0 ∨ ¬ Even (j - (2 + 2 * 0)) := by
        rcases hjeq with h | h
        · right
          intro he
          obtain ⟨m, hm⟩ := he
          have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
          have hm2 : (k + A) % 2 = 0 := by omega
          omega
        · left
          have hN2 : N = 2 * A - 1 := hNdef
          have hkk : k < A - 1 := h1
          have hA2 : 2 ≤ A := hA
          rw [h, hN2]
          omega
      rcases hjD with h | h
      · rw [if_pos h]
      · by_cases hlast : j = 2 * A - 1 + 2 * 0 - 1
        · omega
        · have hj01 : ¬ j = 0 := by
            intro hj0
            rw [hj0] at h
            simp at h
          have hj11 : ¬ j = 1 := by
            intro hj1
            rw [hj1] at h
            simp at h
          rw [if_neg hj01, if_neg hj11, if_neg hlast, if_neg h]
  · by_cases h2 : k = A - 1
    · subst h2
      rw [if_neg h1, if_pos rfl]
      -- R2 = (A,A,0) = specU; when N=2A-1 and k=A-1, then k+A+1=2A=N+1, hence j=1
      have hj1 : j = 1 := by
        rcases hjeq with h | h <;> omega
      rw [if_neg (by omega : ¬ j = 0), if_pos hj1]
    · by_cases h3 : k = A
      · have hj2 : j = 2 := by
          rcases hjeq with h | h <;> omega
        subst h3
        rw [if_neg h1, if_neg h2, if_pos rfl]
        by_cases hlast : j = 2 * k - 1 + 2 * 0 - 1
        · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_pos hlast]
        · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_neg hlast]
          simp [hj2]
      · have hgt : A < k := by omega
        by_cases hp : (k + A) % 2 = 1
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos hp]
          -- R4a=(A+1,A,0)=specD
          have hjD : j = 0 ∨ ¬ Even (j - (2 + 2 * 0)) := by
            rcases hjeq with h | h
            · right
              intro he
              obtain ⟨m, hm⟩ := he
              have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
              have hm2 : (k + A) % 2 = 0 := by omega
              omega
            · right
              intro he
              obtain ⟨m, hm⟩ := he
              have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
              have hm2 : (k + A) % 2 = 0 := by omega
              have hN2 : N = 2 * A - 1 := hNdef
              omega
          rcases hjD with h | h
          · rw [if_pos h]
          · by_cases hlast : j = 2 * A - 1 + 2 * 0 - 1
            · omega
            · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_neg hlast, if_neg h]
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg hp]
          -- R4b=(A,A+1,1)=specE
          have hjE : j = 2 * A - 1 + 2 * 0 - 1 ∨ Even (j - (2 + 2 * 0)) := by
            rcases hjeq with h | h
            · right
              have hjval : j = k + A + 1 := h
              have hm2 : (k + A) % 2 = 0 := by omega
              have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
              rw [Nat.even_iff]
              omega
            · right
              have hjval : j = k + A + 1 - N := h
              have hm2 : (k + A) % 2 = 0 := by omega
              have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
              rw [Nat.even_iff]
              omega
          rcases hjE with h | h
          · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_pos h]
          · by_cases hlast : j = 2 * A - 1 + 2 * 0 - 1
            · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_pos hlast]
            · rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_neg hlast, if_pos h]

/-- Entrywise bridge for the B-branch shift: the `k`-th entry of `shiftSpecs A true` is `TBspec A k`
(with `j=(k+A+3)%Nb` and `Nb=2A+1`). -/
theorem shiftSpecs_true_get_spec (hA : 2 ≤ A) (k : ℕ) (hk : k < 2 * A + 1) :
    (shiftSpecs A true)[k]? = some (TBspec A k) := by
  have hrep : (shiftSpecs A true)[k]? = some (pwSpec A true ((k + (A + 3)) % (2 * A + 1))) := by
    have hk' : k < 2 * A - 1 + 2 * (if true then 1 else 0) := by
      simp only [↓reduceIte]
      omega
    have h := shiftSpecs_get_pw (A := A) hA (big := true) (k := k) hk'
    have hlen : (segSpecs A true).length = 2 * A + 1 := by
      have h2 := segSpecs_length A hA true
      simp only [↓reduceIte] at h2
      omega
    rw [hlen] at h
    have heq : (k + (2 * A + 1 - (A - 2))) % (2 * A + 1) = (k + (A + 3)) % (2 * A + 1) := by
      congr 2
      omega
    rw [heq] at h
    exact h
  rw [hrep]
  set Nb := 2 * A + 1 with hNbdef
  set j := (k + (A + 3)) % Nb with hjdef
  have hNbpos : 0 < Nb := by omega
  have hjlt : j < Nb := Nat.mod_lt _ hNbpos
  have hjeq : j = k + A + 3 ∨ j = k + A + 3 - Nb := by
    have h2 : k + (A + 3) < 2 * Nb := by omega
    have hmod := Nat.mod_add_div (k + (A + 3)) Nb
    have hdiv : (k + (A + 3)) / Nb < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
    have hcases : (k + (A + 3)) / Nb = 0 ∨ (k + (A + 3)) / Nb = 1 := by
      rcases Nat.eq_zero_or_pos ((k + (A + 3)) / Nb) with hz | hz
      · exact Or.inl hz
      · have h1 : (k + (A + 3)) / Nb = 1 := by omega
        exact Or.inr h1
    rcases hcases with hd | hd
    · left
      rw [hjdef]
      have hlt : k + (A + 3) < Nb := by
        have h4 : (k + (A + 3)) / Nb = 0 := hd
        rw [Nat.div_eq_zero_iff] at h4
        omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · right
      rw [hjdef]
      have h5 : (k + (A + 3)) % Nb + Nb * 1 = k + (A + 3) := by
        have hh := hmod
        rw [hd] at hh
        omega
      omega
  unfold pwSpec TBspec HB tB specD specU specV specE
  by_cases hltA : k < A
  · rw [if_pos (by omega : k ≤ A), if_pos (by omega : k + 1 ≤ A), if_neg (by omega : ¬ k = A), if_pos hltA]
    -- TBspec = spec A k = (Lvec A k, Lvec A (k+1), tK A k); pwSpec j with j=(k+A+3)%Nb
    by_cases h1 : k < A - 1
    · -- R1a/R1b by parity
      by_cases hp : (k + A) % 2 = 1
      · -- R1b: spec=(A,A+1,1)=specE; j: Even(j-4) or last
        have hjE : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1 ∨ Even (j - (2 + 2 * (if true = true then 1 else 0))) := by
          rcases hjeq with h | h
          · right
            rw [Nat.even_iff]
            have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
            omega
          · right
            rw [Nat.even_iff]
            have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
            have hN2 : Nb = 2 * A + 1 := hNbdef
            omega
        have hj01 : ¬ j = 0 ∧ ¬ j = 1 ∧ ¬ (true ∧ j = 2) ∧ ¬ (true ∧ j = 3) := by
          have hpar : (k + A) % 2 = 1 := hp
          have hN2 : Nb = 2 * A + 1 := hNbdef
          have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
          have hmod2 : (k + (A + 3)) % Nb + Nb * ((k + (A + 3)) / Nb) = k + (A + 3) := Nat.mod_add_div _ _
          have hdiv2 : (k + (A + 3)) / Nb < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hcases2 : (k + (A + 3)) / Nb = 0 ∨ (k + (A + 3)) / Nb = 1 := by
            rcases Nat.eq_zero_or_pos ((k + (A + 3)) / Nb) with hz | hz
            · exact Or.inl hz
            · have h1q : (k + (A + 3)) / Nb = 1 := by omega
              exact Or.inr h1q
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hc
            rw [hjdef] at hc
            rcases hcases2 with hd | hd
            · have hlt : k + (A + 3) < Nb := by
                have h4 : (k + (A + 3)) / Nb = 0 := hd
                rw [Nat.div_eq_zero_iff] at h4
                omega
              rw [Nat.mod_eq_of_lt hlt] at hc
              omega
            · have h5 : (k + (A + 3)) % Nb + Nb * 1 = k + (A + 3) := by
                rw [hd] at hmod2
                omega
              omega
          · intro hc
            rw [hjdef] at hc
            rcases hcases2 with hd | hd
            · have hlt : k + (A + 3) < Nb := by
                have h4 : (k + (A + 3)) / Nb = 0 := hd
                rw [Nat.div_eq_zero_iff] at h4
                omega
              rw [Nat.mod_eq_of_lt hlt] at hc
              omega
            · have h5 : (k + (A + 3)) % Nb + Nb * 1 = k + (A + 3) := by
                rw [hd] at hmod2
                omega
              omega
          · intro hc
            have hc2 : j = 2 := hc.2
            rw [hjdef] at hc2
            rcases hcases2 with hd | hd
            · have hlt : k + (A + 3) < Nb := by
                have h4 : (k + (A + 3)) / Nb = 0 := hd
                rw [Nat.div_eq_zero_iff] at h4
                omega
              rw [Nat.mod_eq_of_lt hlt] at hc2
              omega
            · have h5 : (k + (A + 3)) % Nb + Nb * 1 = k + (A + 3) := by
                rw [hd] at hmod2
                omega
              omega
          · intro hc
            have hc2 : j = 3 := hc.2
            rw [hjdef] at hc2
            rcases hcases2 with hd | hd
            · have hlt : k + (A + 3) < Nb := by
                have h4 : (k + (A + 3)) / Nb = 0 := hd
                rw [Nat.div_eq_zero_iff] at h4
                omega
              rw [Nat.mod_eq_of_lt hlt] at hc2
              omega
            · have h5 : (k + (A + 3)) % Nb + Nb * 1 = k + (A + 3) := by
                rw [hd] at hmod2
                omega
              omega
        rcases hjE with h | h
        · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_pos h]
          -- goal: specE = (Lvec..) with R1b values; close by Lvec lemmas
          have e1 : Lvec A k = A := by rw [Lvec_lt (by omega : k < A), if_neg (by omega)]
          have e2 : Lvec A (k + 1) = A + 1 := by rw [Lvec_lt (by omega : k + 1 < A), if_pos (by omega)]
          unfold tK
          rw [e1, e2, if_pos rfl]
        · have e1 : Lvec A k = A := by rw [Lvec_lt (by omega : k < A), if_neg (by omega)]
          have e2 : Lvec A (k + 1) = A + 1 := by rw [Lvec_lt (by omega : k + 1 < A), if_pos (by omega)]
          by_cases hlast : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1
          · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_pos hlast]
            have ht : tK A k = 1 := by simp [tK, e1, e2]
            rw [e1, e2, ht]
          · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_neg hlast, if_pos h]
            have ht : tK A k = 1 := by simp [tK, e1, e2]
            rw [e1, e2, ht]
      · -- R1a: spec=(A+1,A,0)=specD
        have hjD : j = 0 ∨ ¬ Even (j - (2 + 2 * (if true = true then 1 else 0))) := by
          rcases hjeq with h | h
          · right
            intro he
            rw [Nat.even_iff] at he
            simp only [↓reduceIte] at he
            have hdm : 2 * ((k + A) / 2) + (k + A) % 2 = k + A := Nat.div_add_mod (k + A) 2
            omega
          · left
            have hN2 : Nb = 2 * A + 1 := hNbdef
            omega
        have e1 : Lvec A k = A + 1 := by rw [Lvec_lt (by omega : k < A), if_pos (by omega)]
        have e2 : Lvec A (k + 1) = A := by rw [Lvec_lt (by omega : k + 1 < A), if_neg (by omega)]
        rcases hjD with h | h
        · rw [if_pos h]
          unfold tK
          rw [e1, e2, if_neg (by omega : ¬ (A : ℕ) = A + 1 + 1)]
        · have hj01 : ¬ j = 0 ∧ ¬ j = 1 ∧ ¬ (true ∧ j = 2) ∧ ¬ (true ∧ j = 3) := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro hc; rw [hc] at h; simp at h
            · intro hc; rw [hc] at h; simp at h
            · intro hc; rw [hc.2] at h; simp at h
            · intro hc; rw [hc.2] at h; simp at h
          by_cases hlast : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1
          · omega
          · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_neg hlast, if_neg h]
            unfold tK
            rw [e1, e2, if_neg (by omega : ¬ (A : ℕ) = A + 1 + 1)]
    · -- k = A-1: R2 spec=(A,A,0)=specU; TBspec_lt still; j=(2A+2)%Nb=1? k=A-1: k+A+3=2A+2, %Nb=1 -> specU (j=1 branch)
      have hke : k = A - 1 := by omega
      have hj1 : j = 1 := by
        rcases hjeq with h | h
        · omega
        · have hN2 : Nb = 2 * A + 1 := hNbdef
          omega
      have e1 : Lvec A k = A := by rw [hke, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      have e2 : Lvec A (k + 1) = A := by rw [show k + 1 = A by omega, Lvec_self]
      rw [if_neg (by omega : ¬ j = 0), if_pos hj1]
      unfold tK
      rw [e1, e2, if_neg (by omega : ¬ (A : ℕ) = A + 1)]
  · by_cases hce : k = A
    · have hj2 : j = 2 := by
        rcases hjeq with h | h
        · have hN2 : Nb = 2 * A + 1 := hNbdef
          omega
        · have hN2 : Nb = 2 * A + 1 := hNbdef
          omega
      subst hce
      rw [if_pos (le_refl k), if_neg (by omega : ¬ k + 1 ≤ k), if_pos rfl]
      rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1), if_pos ⟨rfl, hj2⟩]
      have e1c : Lvec k (k + 1 - 2) = k := by
        rw [show k + 1 - 2 = k - 1 by omega, Lvec_lt (by omega : k - 1 < k), if_neg (by omega)]
      rw [Lvec_self, e1c, if_pos rfl]
    · by_cases hce1 : k = A + 1
      · subst hce1
        rw [if_neg (by omega : ¬ A + 1 ≤ A), if_neg (by omega : ¬ A + 1 + 1 ≤ A), if_neg (by omega : ¬ A + 1 = A),
          if_neg (by omega : ¬ A + 1 < A)]
        have hj3 : j = 3 := by
          rcases hjeq with h | h
          · have hN2 : Nb = 2 * A + 1 := hNbdef
            omega
          · have hN2 : Nb = 2 * A + 1 := hNbdef
            omega
        rw [show A + 1 - 2 = A - 1 by omega, show A + 1 + 1 - 2 = A by omega]
        rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1),
          if_neg (by omega : ¬ (true ∧ j = 2)), if_pos ⟨rfl, hj3⟩]
        have e1 : Lvec A (A - 1) = A := by rw [Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
        have e2 : Lvec A A = A := Lvec_self A
        have ht1 : tK A (A - 1) = 0 := by
          unfold tK
          rw [show A - 1 + 1 = A by omega, Lvec_self, e1, if_neg (by omega)]
        rw [e1, e2, ht1]
      · -- k ≥ A+2: TBspec = spec A (k-2); set k' = k-2, reuse false-style regime analysis on k'
        have hk2 : A + 2 ≤ k := by omega
        rw [if_neg (by omega : ¬ k ≤ A), if_neg (by omega : ¬ k + 1 ≤ A), if_neg (by omega : ¬ k = A),
          if_neg (by omega : ¬ k < A), show k + 1 - 2 = k - 2 + 1 by omega]
        -- k' = k-2 ∈ [A, Nb); spec A k' regimes: k'=A (R3), k'>A parity (R4a/R4b).
        -- j = (k+A+3)%Nb = (k'+A+5)%Nb. Branch by k'=A vs parity.
        have hN2 : Nb = 2 * A + 1 := hNbdef
        have hdm' : 2 * (((k - 2) + A) / 2) + ((k - 2) + A) % 2 = (k - 2) + A := Nat.div_add_mod _ _
        by_cases hke : k - 2 = A
        · -- R3: spec=(A,A+1,1)=specE; j=(A+A+3)%Nb=2? k=A+2: j=(2A+5)%(2A+1)=4. Even(4-4)=Even 0? pwSpec big: j=4 -> last? j≠2,3 and j≠Nb-1 (2A), Even(j-4)=Even 0 true -> specE. Good.
          have hjE : Even (j - (2 + 2 * (if true = true then 1 else 0))) := by
            rw [Nat.even_iff]
            simp only [↓reduceIte]
            rcases hjeq with h | h <;> omega
          have hj01 : ¬ j = 0 ∧ ¬ j = 1 ∧ ¬ (true ∧ j = 2) ∧ ¬ (true ∧ j = 3) := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro hc; rcases hjeq with h | h <;> omega
            · intro hc; rcases hjeq with h | h <;> omega
            · intro hc; rcases hjeq with h | h <;> omega
            · intro hc; rcases hjeq with h | h <;> omega
          have e1 : Lvec A (k - 2) = A := by rw [hke, Lvec_self]
          have e2 : Lvec A (k - 2 + 1) = A + 1 := by
            rw [hke]
            rw [show A + 1 = A + 1 by rfl, Lvec_gt (by omega : A < A + 1), if_pos (by omega)]
          by_cases hlast : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1
          · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_pos hlast]
            have ht : tK A (k - 2) = 1 := by simp [tK, e1, e2]
            rw [e1, e2, ht]
          · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_neg hlast, if_pos hjE]
            have ht : tK A (k - 2) = 1 := by simp [tK, e1, e2]
            rw [e1, e2, ht]
        · have hgt' : A < k - 2 := by omega
          by_cases hp : ((k - 2) + A) % 2 = 1
          · -- R4a: spec=(A+1,A,0)=specD
            have hjD : j = 0 ∨ ¬ Even (j - (2 + 2 * (if true = true then 1 else 0))) := by
              rcases hjeq with h | h
              · right
                intro he
                rw [Nat.even_iff] at he
                simp only [↓reduceIte] at he
                omega
              · right
                intro he
                rw [Nat.even_iff] at he
                simp only [↓reduceIte] at he
                omega
            have e1 : Lvec A (k - 2) = A + 1 := by
              rw [Lvec_gt hgt', if_pos (by omega)]
            have e2 : Lvec A (k - 2 + 1) = A := by
              have h1' : A < k - 2 + 1 := by omega
              rw [Lvec_gt h1', if_neg (by omega)]
            rcases hjD with h | h
            · rw [if_pos h]
              unfold tK
              rw [e1, e2, if_neg (by omega : ¬ (A : ℕ) = A + 1 + 1)]
            · have hj01 : ¬ j = 0 ∧ ¬ j = 1 ∧ ¬ (true ∧ j = 2) ∧ ¬ (true ∧ j = 3) := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro hc; rw [hc] at h; simp at h
                · intro hc; rw [hc] at h; simp at h
                · intro hc; rw [hc.2] at h; simp at h
                · intro hc; rw [hc.2] at h; simp at h
              by_cases hlast : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1
              · omega
              · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_neg hlast, if_neg h]
                unfold tK
                rw [e1, e2, if_neg (by omega : ¬ (A : ℕ) = A + 1 + 1)]
          · -- R4b: spec=(A,A+1,1)=specE
            have hjE : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1 ∨ Even (j - (2 + 2 * (if true = true then 1 else 0))) := by
              rcases hjeq with h | h
              · right
                rw [Nat.even_iff]
                simp only [↓reduceIte]
                omega
              · right
                rw [Nat.even_iff]
                simp only [↓reduceIte]
                omega
            have e1 : Lvec A (k - 2) = A := by
              rw [Lvec_gt hgt', if_neg (by omega)]
            have e2 : Lvec A (k - 2 + 1) = A + 1 := by
              have h1' : A < k - 2 + 1 := by omega
              rw [Lvec_gt h1', if_pos (by omega)]
            have hj01 : ¬ j = 0 ∧ ¬ j = 1 ∧ ¬ (true ∧ j = 2) ∧ ¬ (true ∧ j = 3) :=
              ⟨by intro hc; rcases hjeq with h | h <;> omega,
               by intro hc; rcases hjeq with h | h <;> omega,
               by intro hc; rcases hjeq with h | h <;> omega,
               by intro hc; rcases hjeq with h | h <;> omega⟩
            rcases hjE with h | h
            · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_pos h]
              unfold tK
              rw [e1, e2, if_pos rfl]
            · by_cases hlast : j = (2 * A - 1 + 2 * (if true = true then 1 else 0)) - 1
              · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_pos hlast]
                unfold tK
                rw [e1, e2, if_pos rfl]
              · rw [if_neg hj01.1, if_neg hj01.2.1, if_neg hj01.2.2.1, if_neg hj01.2.2.2, if_neg hlast, if_pos h]
                unfold tK
                rw [e1, e2, if_pos rfl]


-- ========== Endpoints / strings / box bridges / state bridges ==========

/-- `cutWidthW A = Lvec A 0`. -/
theorem cutWidthW_eq_Lvec0 (hA : 2 ≤ A) : cutWidthW A = Lvec A 0 := by
  unfold cutWidthW
  rw [Lvec_lt (by omega : 0 < A)]
  simp only [Nat.zero_mod, Nat.mod_zero]
  by_cases hpar : (0 : ℕ) % 2 = A % 2
  · rw [if_pos hpar]
    have hAeven : A % 2 = 0 := by omega
    omega
  · rw [if_neg hpar]
    have hAodd : A % 2 = 1 := by omega
    have hdiv : A / 2 * 2 + 1 = A := by omega
    omega

/-- The boxVec image of `onesW A` is the constant 1 (in dimension `Lvec A 0`). -/
theorem boxVec_onesW (hA : 2 ≤ A) :
    boxVecL (Lvec A 0) (onesW A) = fun _ => 1 := by
  funext i
  unfold boxVecL onesW
  have hi : i.val < cutWidthW A := by
    rw [cutWidthW_eq_Lvec0 hA]
    exact i.isLt
  rw [List.getElem?_replicate_of_lt hi]
  rfl

/-- The boxVec image of `onesW A` is likewise the constant 1 in dimension `Lvec A (2A-1)` (the symmetric endpoint). -/
theorem boxVec_onesW_end (hA : 2 ≤ A) :
    boxVecL (Lvec A (2 * A - 1)) (onesW A) = fun _ => 1 := by
  have hsymm : Lvec A (2 * A - 1) = Lvec A 0 := by
    have h := Lvec_symm A 0 (by omega)
    simpa using h
  rw [hsymm]
  exact boxVec_onesW hA

/-- Characterisation of membership in `strings`: length `n` and `k` occurrences of `true` iff `x ∈ strings n k`. -/
theorem mem_strings_iff : ∀ (n k : ℕ) (x : Bits),
    x ∈ strings n k ↔ x.length = n ∧ x.count true = k := by
  intro n
  induction n with
  | zero =>
    intro k x
    rw [strings]
    by_cases hk : k == 0
    · rw [if_pos hk]
      rw [beq_iff_eq] at hk
      subst hk
      simp only [List.mem_singleton]
      constructor
      · intro h
        subst h
        exact ⟨rfl, rfl⟩
      · rintro ⟨hlen, -⟩
        exact List.length_eq_zero_iff.mp hlen
    · rw [if_neg hk]
      simp only [List.mem_nil_iff, false_iff]
      rw [beq_iff_eq] at hk
      rintro ⟨hlen, hcount⟩
      have hx : x = [] := List.length_eq_zero_iff.mp hlen
      subst hx
      simp at hcount
      omega
  | succ n ih =>
    intro k x
    rw [strings, List.mem_append]
    constructor
    · rintro (hx | hx)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have h := (ih k y).mp hy
        exact ⟨by simp [h.1], by simp [h.2]⟩
      · by_cases hk0 : (k == 0) = true
        · rw [beq_iff_eq] at hk0
          subst hk0
          simp at hx
        · rw [if_neg hk0] at hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have hkpos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · subst h; simp at hk0
            · exact h
          have h := (ih (k - 1) y).mp hy
          exact ⟨by simp [h.1], by simp [h.2]; omega⟩
    · rintro ⟨hlen, hcount⟩
      cases x with
      | nil => simp at hlen
      | cons b y =>
        simp only [List.length_cons] at hlen
        have hylen : y.length = n := by omega
        rw [List.count_cons] at hcount
        cases b with
        | false =>
          left
          rw [List.mem_map]
          exact ⟨y, (ih k y).mpr ⟨hylen, by simpa using hcount⟩, rfl⟩
        | true =>
          right
          have hkpos : 0 < k := by
            have hc1 := hcount
            have hif : (if ((true == true) = true) then (1 : ℕ) else 0) = 1 := by simp
            rw [hif] at hc1
            omega
          have hkne : ¬ (k == 0) = true := by
            rw [beq_iff_eq]
            omega
          rw [if_neg hkne, List.mem_map]
          refine ⟨y, (ih (k - 1) y).mpr ⟨hylen, ?_⟩, rfl⟩
          have hif : (if ((true == true) = true) then (1 : ℕ) else 0) = 1 := by simp
          rw [hif] at hcount
          omega

/-- The length and the count of `isS`. -/
theorem isS_length {x : Bits} (hx : isS A x) : x.length = 2 * A - 1 :=
  ((mem_strings_iff _ _ _).mp hx).1

theorem isS_count {x : Bits} (hx : isS A x) : x.count true = A - 1 :=
  ((mem_strings_iff _ _ _).mp hx).2

/-- Length `2A-1` with `A-1` occurrences of `true` implies `isS`. -/
theorem isS_of_length_count {x : Bits} (hlen : x.length = 2 * A - 1) (hcount : x.count true = A - 1) :
    isS A x :=
  (mem_strings_iff _ _ _).mpr ⟨hlen, hcount⟩


-- ========== Box bridges: endpoints in boxes, sigma double-box completion ==========

theorem Qk_zero (hA : 2 ≤ A) : Qk A 0 = Lvec A 0 := by
  unfold Qk
  have hn : nK A 0 = 1 := by unfold nK; omega
  rw [hn]
  simp only [Nat.sub_self, zero_mul, add_zero]
  have hge := Lvec_ge A 0
  omega

theorem pref_const_one {w j : ℕ} (hj : j ≤ w) :
    pref (fun _ : Fin w => (1 : ℕ)) j = j :=
  count_lt_one hj

/-- The single point of BoxR_0: `ones ∈ InBoxR A 0`. -/
theorem inBoxR_zero (hA : 2 ≤ A) : InBoxR A 0 (fun _ : Fin (Lvec A 0) => (1 : ℕ)) := by
  constructor
  · rw [pref_const_one (le_refl _), Qk_zero hA]
  · intro j hj
    have hRlo : Rlo A 0 j = RloHalf A 0 j := by unfold Rlo; rw [if_pos (by omega : 0 < A)]
    have hRhi : Rhi A 0 j = RhiHalf A 0 j := by unfold Rhi; rw [if_pos (by omega : 0 < A)]
    rw [hRlo, hRhi, pref_const_one hj]
    rcases vK_cases A 0 with hv | hv
    · rw [RloHalf_of_v0 hv, RhiHalf_of_v0 hv, Qk_zero hA]
      omega
    · rw [RloHalf_of_v2 hv, RhiHalf_of_v2 hv]
      have hL0 : Lvec A 0 = A := by
        rw [Lvec_lt (by omega : 0 < A), if_neg (by
          have hv2 : vK A 0 = 2 := hv
          unfold vK at hv2
          split at hv2
          · omega
          · omega)]
      have hjA : j ≤ A := by omega
      omega

/-- dagger of const 1 is const 1. -/
theorem dagger_const_one {n : ℕ} :
    dagger (fun _ : Fin n => (1 : ℕ)) = fun _ => 1 := by
  funext i
  simp [dagger]

/-- The single point of BoxC_N: `ones ∈ InBoxC A (2A-1)` (the mirror of BoxR_0). -/
theorem inBoxC_end (hA : 2 ≤ A) : InBoxC A (2 * A - 1) (fun _ : Fin (Lvec A (2 * A - 1)) => (1 : ℕ)) := by
  have hkm : kMir A (2 * A - 1) = 0 := by unfold kMir; omega
  have hL : Lvec A (2 * A - 1) = Lvec A 0 := by
    have h := Lvec_symm A 0 (by omega)
    simpa using h
  have hmir := inBoxC_of_inBoxR_mirror (A := A) (k := 2 * A - 1)
    (s := fun _ : Fin (Lvec A 0) => (1 : ℕ))
    (by omega) (by omega) (by omega) hL.symm (fun _ => by omega)
    (by rw [hkm]; exact inBoxR_zero hA)
  rw [dagger_const_one, ← hL] at hmir
  exact hmir

/-- The pure-definition condition (ha) for sigma is equivalent to the standard existence condition:
`min k (A-1) - S < nK A k` iff `lo + (min k (A-1)-S) < hi`. -/
theorem sigma_ha_iff {A k S : ℕ} :
    loK A k + (min k (A - 1) - S) < hiK A k ↔ min k (A - 1) - S < nK A k := by
  unfold hiK
  omega

/-- The first-half double-box property of sigma (in standard existence-condition form). -/
theorem sigma_inBoxR (hA : 2 ≤ A) {k : ℕ} (hkA : k < A) {S : ℕ}
    (hS : min k (A - 1) - S < nK A k) : InBoxR A k (sigma (A := A) k S) :=
  sigma_inBoxR_half hA hkA (by omega) (sigma_ha_iff.mpr hS)

theorem sigma_inBoxC (hA : 2 ≤ A) {k : ℕ} (hkA : k < A) {S : ℕ}
    (hS : min k (A - 1) - S < nK A k) : InBoxC A k (sigma (A := A) k S) :=
  sigma_inBoxC_half hA hkA (by omega) (sigma_ha_iff.mpr hS)


-- ========== `runW_drop` and the stepwise `rowW` ==========

theorem runW_drop_spec : ∀ {ps : List specAW} {z ms y : List ℕ} (k : ℕ),
    runW ps z ms y → ∃ z' ms', runW (ps.drop k) z' ms' y ∧ ms' = ms.drop k := by
  intro ps z ms y k
  induction k generalizing ps z ms y with
  | zero =>
    intro h
    exact ⟨z, ms, by simpa using h, rfl⟩
  | succ k ih =>
    intro h
    cases ps with
    | nil =>
      cases ms with
      | nil => simp only [runW] at h; subst h; exact ⟨z, [], by simp [runW], rfl⟩
      | cons m ms => simp [runW] at h
    | cons p ps =>
      cases ms with
      | nil => simp [runW] at h
      | cons m ms =>
        obtain ⟨hrow, hrun⟩ := h
        obtain ⟨z', ms', hrun', hdrop⟩ := ih hrun
        exact ⟨z', ms', by simpa using hrun', by simp [hdrop]⟩

/-- The `rowW` step at step `k`, together with the dropped tail run after it. -/
theorem runW_step_row {ps : List specAW} {z ms y : List ℕ} (h : runW ps z ms y)
    (k : ℕ) {p : specAW} {m : ℕ} (hp : ps[k]? = some p) (hm : ms[k]? = some m) :
    ∃ z0, rowW p z0 m ∧ runW (ps.drop (k + 1)) (nxW p m) (ms.drop (k + 1)) y := by
  obtain ⟨z0, ms0, hrun0, hdrop0⟩ := runW_drop_spec k h
  have hp0 : (ps.drop k)[0]? = some p := by
    rw [List.getElem?_drop]
    simp only [Nat.add_zero]
    exact hp
  have hm0 : ms0[0]? = some m := by
    rw [hdrop0, List.getElem?_drop]
    simp only [Nat.add_zero]
    exact hm
  cases hpsd : ps.drop k with
  | nil => rw [hpsd] at hp0; simp at hp0
  | cons p0 ps0 =>
    cases hmsd : ms0 with
    | nil => rw [hmsd] at hm0; simp at hm0
    | cons m0 ms0 =>
      rw [hpsd] at hp0
      rw [hmsd] at hm0
      have hp0' : p0 = p := Option.some.inj hp0
      have hm0' : m0 = m := Option.some.inj hm0
      subst hp0'; subst hm0'
      rw [hpsd, hmsd] at hrun0
      refine ⟨z0, hrun0.1, ?_⟩
      have e1 : ps.drop (k + 1) = ps0 := by
        rw [← List.drop_drop, hpsd]
        rfl
      have e2 : ms.drop (k + 1) = ms0 := by
        rw [← List.drop_drop, ← hdrop0, hmsd]
        rfl
      rw [e1, e2]
      exact hrun0.2

-- ========== Chunk A: sigma endpoints, ofFn bridge, mask determination, run uniqueness ==========

/-- `sigma A 0 0` is the constant 1. -/
theorem sigma_zero_l (hA : 2 ≤ A) : sigma (A := A) 0 0 = fun _ => 1 := by
  funext i
  unfold sigma
  have hn : nK A 0 = 1 := by unfold nK; omega
  have h2 : 2 * loK A 0 + nK A 0 = Lvec A 0 := two_loK_add_nK (by omega) (by omega)
  have hmin : min 0 (A - 1) = 0 := by omega
  by_cases h1 : i.val < loK A 0
  · simp [h1]
  · by_cases h2' : i.val < hiK A 0
    · simp only [h1, ↓reduceIte, h2']
      have ha : i.val = loK A 0 + (min 0 (A - 1) - 0) := by
        rw [hmin]
        simp only [Nat.sub_zero, add_zero]
        unfold hiK at h2'
        omega
      rw [if_pos ha]
    · simp [h1, h2']

/-- `sigma A (2A-1) (A-1)` is the constant 1. -/
theorem sigma_end_l (hA : 2 ≤ A) : sigma (A := A) (2 * A - 1) (A - 1) = fun _ => 1 := by
  funext i
  unfold sigma
  have hn : nK A (2 * A - 1) = 1 := by unfold nK; omega
  have h2 : 2 * loK A (2 * A - 1) + nK A (2 * A - 1) = Lvec A (2 * A - 1) :=
    two_loK_add_nK (by omega) (by omega)
  have hmin : min (2 * A - 1) (A - 1) = A - 1 := by omega
  by_cases h1 : i.val < loK A (2 * A - 1)
  · simp [h1]
  · by_cases h2' : i.val < hiK A (2 * A - 1)
    · simp only [h1, ↓reduceIte, h2']
      have ha : i.val = loK A (2 * A - 1) + (min (2 * A - 1) (A - 1) - (A - 1)) := by
        rw [hmin]
        simp only [Nat.sub_self, add_zero]
        unfold hiK at h2'
        omega
      rw [if_pos ha]
    · simp [h1, h2']

/-- Recovery of `ofFn` under boxVec. -/
theorem boxVecL_ofFn {n : ℕ} (f : Fin n → ℕ) :
    boxVecL n (List.ofFn f) = f := by
  funext i
  unfold boxVecL
  rw [List.getElem?_ofFn]
  simp [i.isLt]

/-- `List.ofFn` under `getD` (when `i<n`). -/
theorem ofFn_getD {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn f)[i]?.getD 0 = f ⟨i, hi⟩ := by
  rw [List.getElem?_ofFn]
  simp [hi]

/-- Longest common prefix row: two `runW` runs with the same `ps`/`ms` have equal starting states (rows determine the run). -/
theorem runW_unique_start_l : ∀ {ps : List specAW} {z z' ms y : List ℕ},
    runW ps z ms y → runW ps z' ms y → z = z' := by
  intro ps
  induction ps with
  | nil =>
    intro z z' ms y h h'
    cases ms with
    | nil => simp [runW] at h h'; rw [h, h']
    | cons m ms => simp [runW] at h
  | cons p ps ih =>
    intro z z' ms y h h'
    cases ms with
    | nil => simp [runW] at h
    | cons m ms =>
      obtain ⟨hrow, hrun⟩ := h
      obtain ⟨hrow', hrun'⟩ := h'
      have hlen : z.length = p.1 := hrow.2.1
      have hlen' : z'.length = p.1 := hrow'.2.1
      have hlen_eq : z.length = z'.length := by rw [hlen, hlen']
      apply List.ext_getElem hlen_eq
      intro i hi1 hi2
      have hi1' : i < p.1 := by omega
      have e1 := hrow.2.2 i hi1'
      have e2 := hrow'.2.2 i hi1'
      have hg1 : z[i]?.getD 0 = z[i] := by
        rw [List.getElem?_eq_getElem hi1]
        simp
      have hg2 : z'[i]?.getD 0 = z'[i] := by
        rw [List.getElem?_eq_getElem hi2]
        simp
      omega

-- ========== (G) conditional hypothesis (proved in Boxes) and the conditional reductions of Chunks B/C ==========
/- L1-L4 are proved in `ConjAW_Boxes`; here they are stated as explicit hypotheses.
The tightened form of StepHyp requires `S ≤ min k (A-1)` for admissible parameters.
-/

abbrev FwdRHyp (A : ℕ) : Prop :=
  ∀ (k : ℕ), k < 2 * A - 1 → ∀ (s : Fin (Lvec A k) → ℕ)
    (tau : Fin (Lvec A (k + 1)) → ℕ) (u : Fin (Lvec A k) → Bool),
    realisedMask (t := tK A k) s tau u → InBoxR A k s → InBoxR A (k + 1) tau

abbrev BwdCHyp (A : ℕ) : Prop :=
  ∀ (k : ℕ), k < 2 * A - 1 → ∀ (s : Fin (Lvec A k) → ℕ)
    (tau : Fin (Lvec A (k + 1)) → ℕ) (u : Fin (Lvec A k) → Bool),
    realisedMask (t := tK A k) s tau u → InBoxC A (k + 1) tau → InBoxC A k s

abbrev KHyp (A : ℕ) : Prop :=
  ∀ (k : ℕ), k ≤ 2 * A - 1 → ∀ (s : Fin (Lvec A k) → ℕ),
    (∀ i, s i ≤ 2) →
    ((InBoxR A k s ∧ InBoxC A k s) ↔
      ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧ s = sigma (A := A) k S)

abbrev StepHyp (A : ℕ) : Prop :=
  ∀ (k : ℕ), k < 2 * A - 1 → ∀ (S S' : ℕ) (u : Fin (Lvec A k) → Bool)
    (m : ℕ),
    S ≤ min k (A - 1) → min k (A - 1) - S < nK A k →
    S' ≤ min (k + 1) (A - 1) → min (k + 1) (A - 1) - S' < nK A (k + 1) →
    realisedMask (t := tK A k) (sigma (A := A) k S) (sigma (A := A) (k + 1) S') u →
    (u = fun i => m.testBit (2 * i.val)) →
    (S' = S ∨ S' = S + 1) ∧
      ((((((List.range (Lvec A k)).map fun i => m.testBit (2 * i)).count true - loEncW A k) % 2 + (k + A) % 2) % 2 = 1)
        ↔ S' = S + 1)

abbrev StepExHyp (A : ℕ) : Prop :=
  ∀ (k : ℕ), k < 2 * A - 1 → ∀ (S : ℕ) (b : Bool),
    S ≤ min k (A - 1) → min k (A - 1) - S < nK A k →
    S + b.toNat ≤ min (k + 1) (A - 1) → min (k + 1) (A - 1) - (S + b.toNat) < nK A (k + 1) →
    ∃ m, rowW (spec A k) (List.ofFn (sigma (A := A) k S)) m ∧
      boxVecL (Lvec A (k + 1)) (nxW (spec A k) m) = sigma (A := A) (k + 1) (S + b.toNat) ∧
      ((((((List.range (Lvec A k)).map fun i => m.testBit (2 * i)).count true - loEncW A k) % 2 + (k + A) % 2) % 2 = 1)
        ↔ b = true)

-- ---- State sequences: pure function definitions (avoiding `Classical.choose`) ----
def stateSeqW (ps : List specAW) (z ms : List ℕ) : ℕ → List ℕ
  | 0 => z
  | k + 1 => stateSeqW (ps.drop 1) (nxW (ps[0]?.getD (0, 0, 0)) (ms[0]?.getD 0)) (ms.drop 1) k

theorem stateSeqW_zero (ps : List specAW) (z ms : List ℕ) : stateSeqW ps z ms 0 = z := rfl

theorem runW_stateSeq_get {ps : List specAW} {z ms y : List ℕ} {k : ℕ} {p : specAW} {m : ℕ}
    (h : runW ps z ms y) (hp : ps[k]? = some p) (hm : ms[k]? = some m) :
    rowW p (stateSeqW ps z ms k) m ∧ stateSeqW ps z ms (k + 1) = nxW p m := by
  induction k generalizing ps z ms with
  | zero =>
    cases ps with
    | nil => simp at hp
    | cons p0 ps =>
      cases ms with
      | nil => simp at hm
      | cons m0 ms =>
        have hp' : p0 = p := Option.some.inj (by simpa using hp)
        have hm' : m0 = m := Option.some.inj (by simpa using hm)
        subst hp'; subst hm'
        simp only [runW] at h
        refine ⟨h.1, ?_⟩
        rfl
  | succ k ih =>
    cases ps with
    | nil => simp at hp
    | cons p0 ps =>
      cases ms with
      | nil => simp at hm
      | cons m0 ms =>
        simp only [runW] at h
        have hp' : ps[k]? = some p := by
          rwa [List.getElem?_cons_succ] at hp
        have hm' : ms[k]? = some m := by
          rwa [List.getElem?_cons_succ] at hm
        obtain ⟨hr, hs⟩ := ih h.2 hp' hm'
        constructor
        · have e : stateSeqW (p0 :: ps) z (m0 :: ms) (k + 1) =
              stateSeqW ps (nxW p0 m0) ms k := rfl
          rw [e]; exact hr
        · have e2 : stateSeqW (p0 :: ps) z (m0 :: ms) (k + 1 + 1) =
              stateSeqW ps (nxW p0 m0) ms (k + 1) := rfl
          rw [e2]
          exact hs

/-- The `realisedMask` form of `rowW` at specification `k`. -/
theorem rowW_realised_spec {k : ℕ} {z : List ℕ} {m : ℕ} (hrow : rowW (spec A k) z m) :
    realisedMask (t := tK A k) (boxVecL (Lvec A k) z)
      (boxVecL (Lvec A (k + 1)) (nxW (spec A k) m))
      (fun i => m.testBit (2 * i.val)) := rowW_realised_l hrow

theorem length_stateSeqW {ps : List specAW} {z ms y : List ℕ} {k : ℕ} {p : specAW} {m : ℕ}
    (h : runW ps z ms y) (hp : ps[k]? = some p) (hm : ms[k]? = some m) :
    (stateSeqW ps z ms k).length = p.1 := by
  obtain ⟨hrow, -⟩ := runW_stateSeq_get h hp hm
  exact hrow.2.1

/-- Entrywise S-branch specifications (`shiftSpecs_false_get_spec`). -/
theorem shiftSpecsW_false_get (hA : 2 ≤ A) (k : ℕ) (hk : k < 2 * A - 1) :
    (shiftSpecsW A false)[k]? = some (spec A k) := by
  unfold shiftSpecsW
  exact shiftSpecs_false_get_spec hA k hk

theorem shiftSpecsW_false_length (hA : 2 ≤ A) :
    (shiftSpecsW A false).length = 2 * A - 1 := by
  have hs := shiftSpecs_length (A := A) hA false
  unfold shiftSpecsW
  simpa using hs

/-- Given a run, forward induction over the R boxes: the state `boxVec` at each column lies in `BoxR` (`FwdR`). -/
theorem state_inBoxR_of (hA : 2 ≤ A) (hF : FwdRHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A))
    (k : ℕ) (hk : k ≤ 2 * A - 1) :
    InBoxR A k (boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k)) := by
  induction k with
  | zero =>
    rw [stateSeqW_zero, boxVec_onesW hA]
    exact inBoxR_zero hA
  | succ k ih =>
    have hk' : k ≤ 2 * A - 1 := by omega
    have hklt : k < 2 * A - 1 := by omega
    have ihk := ih hk'
    have hp : (shiftSpecsW A false)[k]? = some (spec A k) :=
      shiftSpecsW_false_get hA k hklt
    have hms : ms[k]? = some (ms[k]?.getD 0) := by
      have hlen : ms.length = (shiftSpecsW A false).length := runW_lengthW _ _ _ _ h
      have hpos : k < ms.length := by
        rw [hlen, shiftSpecsW_false_length hA]; exact hklt
      rw [List.getElem?_eq_getElem hpos]
      simp
    obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
    have hreal := rowW_realised_spec (A := A) hrowk
    rw [← hnext] at hreal
    exact hF k hklt _ _ _ hreal ihk

theorem stateSeqW_end {ps : List specAW} {z ms y : List ℕ}
    (h : runW ps z ms y) : stateSeqW ps z ms ps.length = y := by
  induction ps generalizing z ms y with
  | nil =>
    cases ms with
    | nil => simpa [runW, stateSeqW] using h
    | cons m ms => simp [runW] at h
  | cons p ps ih =>
    cases ms with
    | nil => simp [runW] at h
    | cons m ms =>
      simp only [runW] at h
      have e : stateSeqW (p :: ps) z (m :: ms) ((p :: ps).length) =
          stateSeqW ps (nxW p m) ms ps.length := by
        simp only [List.length_cons]
        rfl
      rw [e]
      exact ih h.2

/-- Given a run, backward induction over the C boxes: the state `boxVec` at each column lies in `BoxC` (`BwdC` plus the endpoint). -/
theorem state_inBoxC_of (hA : 2 ≤ A) (hB : BwdCHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A))
    (k : ℕ) (hk : k ≤ 2 * A - 1) :
    InBoxC A k (boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k)) := by
  -- Induction on `(2A-1)-k`: from the endpoint backwards
  have key : ∀ j, j ≤ 2 * A - 1 →
      InBoxC A (2 * A - 1 - j)
        (boxVecL (Lvec A (2 * A - 1 - j))
          (stateSeqW (shiftSpecsW A false) (onesW A) ms (2 * A - 1 - j))) := by
    intro j hj
    induction j with
    | zero =>
      have hN : 2 * A - 1 - 0 = 2 * A - 1 := by omega
      rw [hN]
      -- Terminal state = ones: the last state of `runW`
      have hfin : stateSeqW (shiftSpecsW A false) (onesW A) ms (2 * A - 1) = onesW A := by
        have e := stateSeqW_end h
        rwa [shiftSpecsW_false_length hA] at e
      rw [hfin, boxVec_onesW_end hA]
      exact inBoxC_end hA
    | succ j ih =>
      -- Column `k = N-(j+1)`, `N=2A-1`; the state at `k+1` is known to lie in BoxC (the induction hypothesis ih), and BwdC is used to infer backwards
      set N := 2 * A - 1 with hNdef
      have hkj : N - (j + 1) + 1 = N - j := by omega
      have hih := ih (by omega)
      have hklt : N - (j + 1) < N := by omega
      -- hih : InBoxC A (N-j) (boxVec .. (stateSeqW .. (N-j)))
      have hp : (shiftSpecsW A false)[N - (j + 1)]? = some (spec A (N - (j + 1))) :=
        shiftSpecsW_false_get hA _ (by omega)
      have hms : ms[N - (j + 1)]? = some (ms[N - (j + 1)]?.getD 0) := by
        have hlen : ms.length = (shiftSpecsW A false).length := runW_lengthW _ _ _ _ h
        have hpos : N - (j + 1) < ms.length := by
          rw [hlen, shiftSpecsW_false_length hA]; omega
        rw [List.getElem?_eq_getElem hpos]
        simp
      obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
      have hreal := rowW_realised_spec (A := A) hrowk
      rw [← hnext] at hreal
      have hih' : InBoxC A (N - (j + 1) + 1)
          (boxVecL (Lvec A (N - (j + 1) + 1))
            (stateSeqW (shiftSpecsW A false) (onesW A) ms (N - (j + 1) + 1))) := by
        rwa [hkj]
      exact hB (N - (j + 1)) (by omega) _ _ _ hreal hih'
  have := key (2 * A - 1 - k) (by omega)
  rwa [show 2 * A - 1 - (2 * A - 1 - k) = k by omega] at this

/-- Consistency of `decodeBitW` with the counting formula of StepHyp (when the `k`-th entry of `ps` is `spec A k`). -/
theorem decodeBitW_iff_count {k : ℕ} {ps : List specAW} {ms : List ℕ}
    (hp : ps[k]? = some (spec A k)) :
    decodeBitW A k ps ms = true ↔
      (((((List.range (Lvec A k)).map fun i => (ms[k]?.getD 0).testBit (2 * i)).count true -
        loEncW A k) % 2 + (k + A) % 2) % 2 = 1) := by
  unfold decodeBitW
  rw [hp]
  simp only [Option.getD_some, spec]
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact decide_eq_true h

/-- Chunk B by direct induction: the state has sigma form, together with the S count and the admissible domain. -/
theorem state_sigma_ind (hA : 2 ≤ A) (hF : FwdRHyp A) (hB : BwdCHyp A)
    (hK : KHyp A) (hStep : StepHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A)) :
    ∀ k, k ≤ 2 * A - 1 →
    ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧
      boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) =
        sigma (A := A) k S ∧
      S = ((List.range k).map fun j => decodeBitW A j (shiftSpecsW A false) ms).count true := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, by omega, by unfold nK; omega,
      by rw [stateSeqW_zero, boxVec_onesW hA, sigma_zero_l hA], by simp⟩
  | succ k ih =>
    intro hk
    have hk' : k ≤ 2 * A - 1 := by omega
    have hklt : k < 2 * A - 1 := by omega
    obtain ⟨S, hSle, hSlt, hstate, hScount⟩ := ih hk'
    -- The `rowW` step at the current step
    have hp : (shiftSpecsW A false)[k]? = some (spec A k) :=
      shiftSpecsW_false_get hA k hklt
    have hms : ms[k]? = some (ms[k]?.getD 0) := by
      have hlen : ms.length = (shiftSpecsW A false).length := runW_lengthW _ _ _ _ h
      have hpos : k < ms.length := by
        rw [hlen, shiftSpecsW_false_length hA]; exact hklt
      rw [List.getElem?_eq_getElem hpos]
      simp
    obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
    have hreal := rowW_realised_spec (A := A) hrowk
    rw [hstate, ← hnext] at hreal
    -- The sigma parameters of the next state: from K (hR and hC come from the one-directional inductions; entries at most 2 come from `inFW_le_two_all`)
    have hsle2 : ∀ i : Fin (Lvec A (k + 1)),
        boxVecL (Lvec A (k + 1)) (stateSeqW (shiftSpecsW A false) (onesW A) ms (k + 1)) i ≤ 2 := by
      intro i
      have hnx := (runW_stateSeq_get h hp hms).2
      unfold boxVecL
      rw [hnx]
      have hi : i.val < (spec A k).2.1 := i.isLt
      rw [nxW_getD_l hi]
      exact inFW_le_two_all _ _ _
    have hkapp := hK (k + 1) hk _ hsle2
    obtain ⟨S', hS'le', hS'lt, hsig'⟩ := hkapp.mp
        ⟨state_inBoxR_of hA hF h (k + 1) hk, state_inBoxC_of hA hB h (k + 1) hk⟩
    rw [hsig'] at hreal
    have hreal' : realisedMask (t := tK A k) (sigma (A := A) k S) (sigma (A := A) (k + 1) S')
        (fun i : Fin (Lvec A k) => (ms[k]?.getD 0).testBit (2 * i.val)) := hreal
    -- StepHyp requires the admissible domain for S'; the new form of KHyp already gives `S' ≤ min`, so this branch always holds (the degenerate branch is kept for safety)
    by_cases hS'le : S' ≤ min (k + 1) (A - 1)
    -- Note: `hS'le'` is already the upper bound given by the new form of KHyp; the degenerate branch is unreachable, and `hS'le` is used by omega in the first branch

    · have hstep := hStep k hklt S S' (fun i : Fin (Lvec A k) => (ms[k]?.getD 0).testBit (2 * i.val)) (ms[k]?.getD 0) hSle hSlt hS'le hS'lt hreal' rfl
      have hinc := hstep.1
      have hpar := hstep.2
      have hdec : decodeBitW A k (shiftSpecsW A false) ms = true ↔ S' = S + 1 := by
        rw [decodeBitW_iff_count hp]
        exact hpar
      refine ⟨S', hS'le, hS'lt, hsig', ?_⟩
      rw [List.range_succ, List.map_append, List.count_append, ← hScount]
      simp only [List.map_cons, List.map_nil, List.count_nil, List.count_cons, List.count_nil, add_zero]
      by_cases hd : decodeBitW A k (shiftSpecsW A false) ms = true
      · have hinc' : S' = S + 1 := hdec.mp hd
        rw [hd]
        simp [hinc']
      · have hb : decodeBitW A k (shiftSpecsW A false) ms = false := by
          cases h2 : decodeBitW A k (shiftSpecsW A false) ms with
          | false => rfl
          | true => exact absurd h2 hd
        have hinc' : S' = S ∨ S' = S + 1 := hinc
        have hne : S' ≠ S + 1 := fun e => hd (hdec.mpr e)
        rw [hb]
        simp
        omega
    · -- Degenerate S': `sigma(k+1,S') = sigma(k+1,min)`; change of parameter
      have hminlt : min (k + 1) (A - 1) - min (k + 1) (A - 1) < nK A (k + 1) := by
        simp only [Nat.sub_self]
        unfold nK; omega
      have hsigmin : boxVecL (Lvec A (k + 1))
            (stateSeqW (shiftSpecsW A false) (onesW A) ms (k + 1)) =
          sigma (A := A) (k + 1) (min (k + 1) (A - 1)) := by
        rw [hsig']
        funext i
        unfold sigma
        have e1 : min (k + 1) (A - 1) - S' = 0 := by omega
        have e2 : min (k + 1) (A - 1) - min (k + 1) (A - 1) = 0 := by omega
        rw [e1, e2]
      have hstep := hStep k hklt S (min (k + 1) (A - 1)) (fun i : Fin (Lvec A k) => (ms[k]?.getD 0).testBit (2 * i.val)) (ms[k]?.getD 0) hSle hSlt (le_refl _) hminlt (by rw [hsig'.symm.trans hsigmin] at hreal; exact hreal) rfl
      have hinc := hstep.1
      have hpar := hstep.2
      have hdec : decodeBitW A k (shiftSpecsW A false) ms = true ↔
          min (k + 1) (A - 1) = S + 1 := by
        rw [decodeBitW_iff_count hp]
        exact hpar
      refine ⟨min (k + 1) (A - 1), le_refl _, hminlt, hsigmin, ?_⟩
      rw [List.range_succ, List.map_append, List.count_append, ← hScount]
      simp only [List.map_cons, List.map_nil, List.count_nil, List.count_cons, List.count_nil, add_zero]
      by_cases hd : decodeBitW A k (shiftSpecsW A false) ms = true
      · have hinc' : min (k + 1) (A - 1) = S + 1 := hdec.mp hd
        rw [hd]
        simp [hinc']
      · have hb : decodeBitW A k (shiftSpecsW A false) ms = false := by
          cases h2 : decodeBitW A k (shiftSpecsW A false) ms with
          | false => rfl
          | true => exact absurd h2 hd
        have hne : min (k + 1) (A - 1) ≠ S + 1 := fun e => hd (hdec.mpr e)
        have hle : min (k + 1) (A - 1) ≤ S + 1 := by
          have hm1 : min (k + 1) (A - 1) ≤ min k (A - 1) + 1 := by omega
          omega
        have heq : min (k + 1) (A - 1) = S := by omega
        rw [hb]
        simp
        omega

/-- Uniqueness of `u` for `realisedMask` (the `t=0`, `w=v+1` form): the prefix formula fixes the interior rows; row 0 uses `row0`, and the last row uses the total sum. -/
theorem realisedMask_u_unique_t0 {v : ℕ} {s : Fin (v + 1) → ℕ} {tau : Fin v → ℕ}
    {u u' : Fin (v + 1) → Bool}
    (h : realisedMask (t := 0) s tau u) (h' : realisedMask (t := 0) s tau u') :
    u = u' := by
  funext i
  by_cases hi0 : i.val = 0
  · have ei : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [ei]
    by_cases hv : v = 0
    · subst hv
      have hr := h.2.2.1 ⟨0, by omega⟩
      have hsle := h.1 ⟨0, by omega⟩
      rw [if_neg (by simp [lowIn]), if_neg (by simp [upIn])] at hr
      simp only [add_zero] at hr
      have hs2 : s ⟨0, by omega⟩ = 2 := by omega
      have hf := h.2.2.2.2.1 ⟨0, by omega⟩ hs2
      have hf' := h'.2.2.2.2.1 ⟨0, by omega⟩ hs2
      rw [hf, hf']
    · have hr := h.2.2.1 ⟨0, by omega⟩
      have hr' := h'.2.2.1 ⟨0, by omega⟩
      have hu : upIn v 0 0 := by unfold upIn; simp; omega
      rw [if_neg (by simp [lowIn]), if_pos hu] at hr hr'
      have e : bit (u ⟨0, by omega⟩) = bit (u' ⟨0, by omega⟩) := by omega
      cases hu2 : u ⟨0, by omega⟩ <;> cases hu3 : u' ⟨0, by omega⟩ <;> simp_all [bit] <;> try omega <;> omega
  · by_cases hilast : i.val = v
    · have ei : i = ⟨v, by omega⟩ := Fin.ext hilast
      rw [ei]
      have hr := h.2.2.1 ⟨v, by omega⟩
      have hr' := h'.2.2.1 ⟨v, by omega⟩
      have hsle := h.1 ⟨v, by omega⟩
      have hlow : lowIn v 0 v := by unfold lowIn; omega
      have hup : ¬ upIn v 0 v := by unfold upIn; omega
      rw [if_pos hlow, if_neg hup] at hr hr'
      simp only [add_zero] at hr hr'
      have e : bit (u ⟨v, by omega⟩) = bit (u' ⟨v, by omega⟩) := by
        by_cases hs2 : s ⟨v, by omega⟩ = 2
        · have hf := h.2.2.2.2.1 ⟨v, by omega⟩ hs2
          have hf' := h'.2.2.2.2.1 ⟨v, by omega⟩ hs2
          rw [hf, hf']
        · have hb1 := bit_le_one (u ⟨v, by omega⟩)
          have hb2 := bit_le_one (u' ⟨v, by omega⟩)
          omega
      cases hu2 : u ⟨v, by omega⟩ <;> cases hu3 : u' ⟨v, by omega⟩ <;> simp_all [bit] <;> try omega
    · have h1 := lemmaP_t0 h (show 1 ≤ i.val by omega) (show i.val ≤ v - 1 by omega)
      have h2 := lemmaP_t0 h' (show 1 ≤ i.val by omega) (show i.val ≤ v - 1 by omega)
      have ei : (⟨i.val, i.isLt⟩ : Fin (v + 1)) = i := Fin.eta _ _
      rw [ei] at h1 h2
      have e : bit (u i) = bit (u' i) := by omega
      cases hu : u i <;> cases hu' : u' i <;> simp [hu, hu', bit] at e ⊢


/-- Uniqueness of `u` for `realisedMask` (the `t=1`, `v=w+1` form). -/
theorem realisedMask_u_unique_t1 {w : ℕ} {s : Fin w → ℕ} {tau : Fin (w + 1) → ℕ}
    {u u' : Fin w → Bool}
    (h : realisedMask (v := w + 1) (t := 1) s tau u)
    (h' : realisedMask (v := w + 1) (t := 1) s tau u') :
    u = u' := by
  funext i
  have h1 := lemmaP_t1 h (show 1 ≤ i.val + 1 by omega) (show i.val + 1 ≤ w by omega)
  have h2 := lemmaP_t1 h' (show 1 ≤ i.val + 1 by omega) (show i.val + 1 ≤ w by omega)
  have ei : (⟨i.val + 1 - 1, by omega⟩ : Fin w) = i := Fin.eta _ _
  rw [ei] at h1 h2
  have e : bit (u i) = bit (u' i) := by omega
  cases hu : u i <;> cases hu' : u' i <;> simp_all [bit]

/-- The two-term formula for `target_j` when `t=0` (the up term at `i=j` and the low term at `i=j+1`). -/
theorem targetOf_t0 {v : ℕ} (s : Fin v → ℕ) (u : Fin v → Bool) {j : ℕ} (hj : j < v) :
    targetOf 0 s u ⟨j, hj⟩ =
      bit (u ⟨j, hj⟩) +
        (if hj1 : j + 1 < v then (2 - s ⟨j + 1, hj1⟩) - bit (u ⟨j + 1, hj1⟩) else 0) := by
  unfold targetOf
  simp only [Fin.val_mk]
  have hne : ∀ i : Fin v, i.val ≠ j → i.val ≠ j + 1 →
      rowC s u 0 i j = 0 := by
    intro i hi hi1
    apply rowC_eq_zero
    · simp only [Nat.add_zero]
      intro h
      exact hi h.symm
    · rintro ⟨-, h⟩
      simp only [Nat.add_zero] at h
      omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨j, hj⟩)]
  have h1 : rowC s u 0 ⟨j, hj⟩ j = bit (u ⟨j, hj⟩) := by
    apply rowC_upper
    simp
  rw [h1]
  by_cases hj1 : j + 1 < v
  · rw [dif_pos hj1]
    have h2 : ∑ i ∈ Finset.univ.erase ⟨j, hj⟩, rowC s u 0 i j =
        rowC s u 0 ⟨j + 1, hj1⟩ j := by
      rw [Finset.sum_eq_single ⟨j + 1, hj1⟩]
      · intro i hi hne2
        simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hi
        apply hne i
        · intro hval
          exact hi.1 (Fin.ext hval)
        · intro hval
          exact hne2 (Fin.ext hval)
      · intro hmem
        simp at hmem
    rw [h2]
    have h3 : rowC s u 0 ⟨j + 1, hj1⟩ j =
        (2 - s ⟨j + 1, hj1⟩) - bit (u ⟨j + 1, hj1⟩) := by
      apply rowC_lower
      · simp
      · constructor
        · simp
        · simp
    rw [h3]
  · rw [dif_neg hj1]
    congr 1
    apply Finset.sum_eq_zero
    · intro i hi
      apply hne i
      · intro hval
        exact (Finset.mem_erase.mp hi).1 (Fin.ext hval)
      · intro hval
        have hlt := i.isLt
        omega

/-- Uniqueness of `u` for `realisedMask` (the `t=0`, `w=v` form, `specU`): anchor at row 0 plus induction on the differences of `target`. -/
theorem realisedMask_u_unique_t0_eq {v : ℕ} {s : Fin v → ℕ} {tau : Fin v → ℕ}
    {u u' : Fin v → Bool}
    (h : realisedMask (t := 0) s tau u) (h' : realisedMask (t := 0) s tau u') :
    u = u' := by
  have htar : targetOf 0 s u = tau := h.2.2.2.2.2
  have htar' : targetOf 0 s u' = tau := h'.2.2.2.2.2
  have key : ∀ j (hj : j < v), bit (u ⟨j, hj⟩) = bit (u' ⟨j, hj⟩) := by
    intro j hj
    induction j with
    | zero =>
      have hr := h.2.2.1 ⟨0, hj⟩
      have hr' := h'.2.2.1 ⟨0, hj⟩
      have hup : upIn v 0 0 := by unfold upIn; omega
      rw [if_neg (by simp [lowIn]), if_pos hup] at hr hr'
      omega
    | succ j ih =>
      have hjv : j < v := by omega
      have ih' := ih hjv
      have e1 := targetOf_t0 s u hjv
      have e2 := targetOf_t0 s u' hjv
      rw [htar] at e1; rw [htar'] at e2
      rw [dif_pos (show j + 1 < v from hj)] at e1 e2
      have hrow := h.2.2.1 ⟨j + 1, hj⟩
      have hrow' := h'.2.2.1 ⟨j + 1, hj⟩
      have hup : upIn v 0 (j + 1) := by unfold upIn; omega
      have hlow : lowIn v 0 (j + 1) := by unfold lowIn; omega
      rw [if_pos hlow, if_pos hup] at hrow hrow'
      have hsle := h.1 ⟨j + 1, hj⟩
      omega
  funext i
  have e := key i.val i.isLt
  have ei : (⟨i.val, i.isLt⟩ : Fin v) = i := Fin.eta _ _
  rw [ei] at e
  cases hu : u i <;> cases hu' : u' i <;> simp_all [bit]

/-- Uniqueness of the endpoint sigma parameter: `sigma(N,S)` all ones implies `S = A-1`. -/
theorem sigma_end_eq_of_const (hA : 2 ≤ A) {S : ℕ} (hS : S ≤ A - 1)
    (h : sigma (A := A) (2 * A - 1) S = fun _ => (1 : ℕ)) : S = A - 1 := by
  by_contra hne
  have hlt : S < A - 1 := by omega
  set N := 2 * A - 1 with hNdef
  have hnK : nK A N = 1 := by unfold nK; omega
  have hL : Lvec A N = 2 * loK A N + 1 := by
    have h2 := two_loK_add_nK (show 1 ≤ A by omega) (show N ≤ 2 * A - 1 by omega)
    rw [hnK] at h2
    omega
  have hi : hiK A N = loK A N + 1 := by unfold hiK; rw [hnK]
  have heq := congrFun h ⟨loK A N, by omega⟩
  rw [sigma_apply] at heq
  have h1 : ¬ loK A N < loK A N := by omega
  have h2' : loK A N < hiK A N := by rw [hi]; omega
  rw [if_neg h1, if_pos h2'] at heq
  have h3 : (⟨loK A N, by omega⟩ : Fin (Lvec A N)).val ≠
      loK A N + (min N (A - 1) - S) := by
    have hm : min N (A - 1) = A - 1 := by omega
    rw [hm]
    show loK A N ≠ loK A N + (A - 1 - S)
    omega
  rw [if_neg h3] at heq
  rcases vK_cases A N with hv | hv
  · rw [hv] at heq; omega
  · rw [hv] at heq; omega

/-- First part of `G_classify_S` (for those already completed in `_of` form, not counted again): gives `isS`. -/
theorem isS_decList_of (hA : 2 ≤ A) (hF : FwdRHyp A) (hB : BwdCHyp A)
    (hK : KHyp A) (hStep : StepHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A)) :
    isS A (decListW A (shiftSpecsW A false) ms) := by
  obtain ⟨S, hSle, -, hstate, hScount⟩ :=
    state_sigma_ind hA hF hB hK hStep h (2 * A - 1) (le_refl _)
  have hfin : boxVecL (Lvec A (2 * A - 1))
        (stateSeqW (shiftSpecsW A false) (onesW A) ms (2 * A - 1)) =
      fun _ => (1 : ℕ) := by
    have e := stateSeqW_end h
    rw [shiftSpecsW_false_length hA] at e
    rw [e]
    exact boxVec_onesW_end hA
  rw [hfin] at hstate
  have hSeq : S = A - 1 := by
    have hle : S ≤ A - 1 := by
      have hm : min (2 * A - 1) (A - 1) = A - 1 := by omega
      omega
    exact sigma_end_eq_of_const hA hle hstate.symm
  apply isS_of_length_count
  · unfold decListW; simp
  · unfold decListW
    rw [← hScount, hSeq]

end ConjAW
