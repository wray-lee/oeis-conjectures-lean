import Proofs.ConjAW_Boxes
import Proofs.ConjAW_Routes
import Mathlib.Data.Finset.Card

namespace ConjAW

open Finset

/-!
Flat colourings, ports and end vectors for general A: `flatW`,
`endsW`, `endsListW` and `retOKW` generalise the A=5 notions, with
the same total-sum constant 6 as in the return theorem
(`ConjAW_Return`). The bounds `endsW_two` and `endsW_sum2` need a
double-indexed Finset sum in general form; `returnW` depends on them.
-/

/-- Flat colouring: the two ends of every mask-selected edge have
    equal colours (corresponding to `w5Flat`). -/
def flatW (ps : List specAW) (ms : List ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ k p m, ps[k]? = some p → ms[k]? = some m → ∀ i < p.1, ∀ s < 2,
    m.testBit (2*i+s) = true → f k i = f (k+1) (i+p.2.2-s)

/-- End vector (corresponding to `w5Ends`): length A+1, both ends
    1, the A-1 interior entries each at most 2. -/
def endsW (A : ℕ) (z : List ℕ) : Prop :=
  z.length = A + 1 ∧ z[0]?.getD 0 = 1 ∧ z[A]?.getD 0 = 1 ∧
  ∀ i < A + 1, z[i]?.getD 0 ≤ 2

theorem sum_eq_sum_range {z : List ℕ} :
    z.sum = ∑ i ∈ Finset.range z.length, z[i]?.getD 0 := by
  induction z with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, ih]
    rw [Finset.sum_range_succ']
    simp [List.getElem?_cons_succ]
    omega

/-- Lower bound on the end-vector sum (corresponding to
    `w5G_ends_two`). -/
theorem endsW_two {A : ℕ} (hA : 2 ≤ A) {z : List ℕ} (h : endsW A z) : 2 ≤ z.sum := by
  obtain ⟨hlen, h0, hAend, -⟩ := h
  have hsum : z.sum = ∑ i ∈ Finset.range (A + 1), z[i]?.getD 0 := by
    rw [sum_eq_sum_range, hlen]
  rw [hsum]
  have hle : z[0]?.getD 0 + z[A]?.getD 0 ≤ ∑ i ∈ Finset.range (A + 1), z[i]?.getD 0 := by
    have hsub : ({0, A} : Finset ℕ) ⊆ Finset.range (A + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_range]
      rcases hi with rfl | rfl <;> omega
    have hne : (0 : ℕ) ≠ A := by omega
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => z[i]?.getD 0) hsub
      (s := ({0, A} : Finset ℕ)) (t := Finset.range (A + 1))
      (fun i _ _ => Nat.zero_le _)
    simp only [Finset.sum_pair hne] at hpair
    exact hpair
  omega

/-- Uniqueness of the sum-2 end vector (general form of
    `w5G_ends_sum2`): the ends are 1 and the interior is 0. -/
theorem endsW_sum2 {A : ℕ} (hA : 2 ≤ A) {z : List ℕ} (h : endsW A z)
    (hs : z.sum = 2) : ∀ i < A + 1, z[i]?.getD 0 = if i = 0 ∨ i = A then 1 else 0 := by
  obtain ⟨hlen, h0, hAend, -⟩ := h
  intro i hi
  have hsum : z.sum = ∑ j ∈ Finset.range (A + 1), z[j]?.getD 0 := by
    rw [sum_eq_sum_range, hlen]
  by_cases hcase : i = 0 ∨ i = A
  · simp only [hcase, if_true]
    rcases hcase with rfl | rfl
    · exact h0
    · exact hAend
  · simp only [hcase, if_false]
    push_neg at hcase
    obtain ⟨hi0, hiA⟩ := hcase
    have hne0 : (0 : ℕ) ≠ A := by omega
    have hsub : ({0, A, i} : Finset ℕ) ⊆ Finset.range (A + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]
      rcases hj with rfl | rfl | rfl <;> omega
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => z[i]?.getD 0) hsub
      (s := ({0, A, i} : Finset ℕ)) (t := Finset.range (A + 1))
      (fun j _ _ => Nat.zero_le _)
    have hneAi : (A : ℕ) ≠ i := fun hh => hiA hh.symm
    have hnotmem : (0 : ℕ) ∉ ({A, i} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨fun hh => hne0 hh, fun hh => hi0 hh.symm⟩
    rw [Finset.sum_insert hnotmem, Finset.sum_pair hneAi] at hpair
    omega

/-- All interiors: the lists of length n with entries at most 2. -/
def endInteriors : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range 3).flatMap fun v => (endInteriors n).map (v :: ·)

theorem mem_endInteriors {n : ℕ} {t : List ℕ} :
    t ∈ endInteriors n ↔ t.length = n ∧ ∀ i < n, t[i]?.getD 0 ≤ 2 := by
  induction n generalizing t with
  | zero =>
    constructor
    · intro h
      simp only [endInteriors, List.mem_singleton] at h
      subst h
      exact ⟨rfl, fun i hi => by omega⟩
    · rintro ⟨hlen, -⟩
      have : t = [] := List.length_eq_zero_iff.mp hlen
      simp [endInteriors, this]
  | succ n ih =>
    constructor
    · intro h
      simp only [endInteriors, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨v, hv, t', ht', rfl⟩ := h
      rw [ih] at ht'
      refine ⟨by simp [ht'.1], ?_⟩
      intro i hi
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.getD_some]; omega
      | succ i =>
        simp only [List.getElem?_cons_succ]
        exact ht'.2 i (by simp at hi ⊢; omega)
    · rintro ⟨hlen, hb⟩
      obtain ⟨v, t', rfl⟩ : ∃ v t', t = v :: t' := by
        cases t with
        | nil => simp at hlen
        | cons v t' => exact ⟨v, t', rfl⟩
      simp only [endInteriors, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨v, ?_, t', ?_, rfl⟩
      · have := hb 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.getD_some] at this
        omega
      · rw [ih]
        refine ⟨by simpa using hlen, fun i hi => ?_⟩
        have := hb (i + 1) (by simp only [List.length_cons] at hlen ⊢; omega)
        simpa [List.getElem?_cons_succ] using this

def endsListW (A : ℕ) : List (List ℕ) :=
  (endInteriors (A - 1)).map fun t => 1 :: (t ++ [1])

theorem endsW_mem_iff {A : ℕ} (hA : 1 ≤ A) {z : List ℕ} :
    endsW A z ↔ z ∈ endsListW A := by
  constructor
  · intro h
    obtain ⟨hlen, h0, hAend, hb⟩ := h
    obtain ⟨a, z', rfl⟩ := List.exists_cons_of_ne_nil (l := z) (by
      rintro rfl; simp at hlen)
    simp only [List.getElem?_cons_zero, Option.getD_some] at h0
    subst h0
    refine List.mem_map.mpr ⟨z'.dropLast, ?_, ?_⟩
    · rw [mem_endInteriors]
      constructor
      · have h1 : z'.length = A := by simpa using hlen
        rw [List.length_dropLast]; omega
      · intro i hi
        have hzlen : z'.length = A := by simpa using hlen
        have hA1 : A - 1 = z'.length - 1 := by omega
        rw [List.getElem?_dropLast]
        by_cases hlt : i < z'.length - 1
        · simp only [hlt, if_true, List.getElem?_cons_succ]
          exact hb (i + 1) (by omega)
        · simp only [hlt, if_false, Option.getD_none]
          omega
    · have hzlen : z'.length = A := by simpa using hlen
      have hlast : z'.getLast (by intro hh; rw [hh] at hzlen; simp at hzlen; omega) = 1 := by
        have h1 : (1 :: z')[A]?.getD 0 = 1 := hAend
        have hlt : A - 1 < z'.length := by omega
        have h2 : z'[A - 1]? = some 1 := by
          have hidx : A = (A - 1) + 1 := by omega
          have htmp := hAend
          rw [hidx] at htmp
          simp only [List.getElem?_cons_succ] at htmp
          have h3 : z'[A - 1]?.getD 0 = 1 := htmp
          rw [List.getElem?_eq_getElem hlt] at h3
          rw [List.getElem?_eq_getElem hlt]
          exact congrArg some h3
        rw [List.getLast_eq_getElem]
        have e : z'.length - 1 = A - 1 := by omega
        have hproof : z'.length - 1 < z'.length := by omega
        simp only [e]
        rw [List.getElem?_eq_getElem hlt] at h2
        simp only [Option.some.injEq] at h2
        exact h2
      have hdecomp := List.dropLast_append_getLast (l := z') (by intro hh; rw [hh] at hzlen; simp at hzlen; omega)
      rw [hlast] at hdecomp
      show 1 :: (z'.dropLast ++ [1]) = 1 :: z'
      rw [hdecomp]
  · intro h
    simp only [endsListW, List.mem_map] at h
    obtain ⟨t, ht, rfl⟩ := h
    rw [mem_endInteriors] at ht
    obtain ⟨htlen, htb⟩ := ht
    refine ⟨?_, by simp, ?_, ?_⟩
    · simp [htlen]; omega
    · have hA1 : A = t.length + 1 := by omega
      conv_lhs => rw [hA1]
      simp [List.getElem?_cons_succ, List.getElem?_append_right]
    · intro i hi
      cases i with
      | zero => simp
      | succ i =>
        by_cases hcase : i < A - 1
        · have := htb i hcase
          have hlt : i < t.length := by omega
          have e : (1 :: (t ++ [1]))[i + 1]?.getD 0 = t[i]?.getD 0 := by
            simp only [List.getElem?_cons_succ]
            rw [List.getElem?_append_left hlt]
          rw [e]; exact this
        · have hiA : i = A - 1 := by omega
          have hlen2 : t.length = A - 1 := htlen
          have e : (1 :: (t ++ [1]))[i + 1]?.getD 0 = 1 := by
            have hidx : i + 1 = t.length + 1 := by omega
            rw [hidx]
            simp only [List.getElem?_cons_succ]
            rw [List.getElem?_append_right (by omega)]
            simp
          rw [e]
          omega
/-- Return predicate (corresponding to `w5RetOK`): the three
    conditions on the total sum 6, starting sum 2 and starting sum
    3. The all-ones middle segment ends at `L-(A-2)` (see `returnW`
    in `ConjAW_Return`; at A=5 this is the triple-dropLast
    identity). -/
def retOKW (A : ℕ) (big : Bool) (z y ms : List ℕ) : Bool :=
  z.sum + y.sum == 6 &&
  (!(z.sum == 2) || (!big && ms[1]? == some 0)) &&
  (!(z.sum == 3) || runLFW ((segSpecs A big).take ((segSpecs A big).length - (A - 2)))
    z (ms.take ((segSpecs A big).length - (A - 2))) (onesW A))

/-- Port-pairing invariance (general form of `w5Pair`): colours are
    equal along link pairings, stated via `mateOf`, with layer bound
    cutWidth. -/
def pairW (links : Links) (w : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ i < w, f i = f (mateOf links i)

/-- Double port condition (corresponding to `w5Ports`): left and
    right pairing invariance, and equal colours at the free points. -/
def portsW (A : ℕ) (x : Bits) (a b : ℕ → Bool) : Prop :=
  pairW (leftLinks A x) (cutWidthW A) a ∧ pairW (rightLinks A x) (cutWidthW A) b ∧
  a (freeOf (leftLinks A x) (cutWidthW A)) = b (freeOf (rightLinks A x) (cutWidthW A))

/-- Root map (corresponding to `w5Root`): sends (col,row) to port
    coordinates. Column 0 goes to the left pairing; the last column
    sends the free point to the left free point and all other rows
    to the right pairing. -/
def rootW (A : ℕ) (x : Bits) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then (0, mateOf (leftLinks A x) p.2)
  else if p.2 = freeOf (rightLinks A x) (cutWidthW A)
    then (0, freeOf (leftLinks A x) (cutWidthW A))
  else (1, mateOf (rightLinks A x) p.2)

theorem foldl_add_map_sum : ∀ (l : List ℕ) (f : ℕ → ℕ) (acc : ℕ),
    l.foldl (fun acc i => acc + f i) acc = acc + (l.map f).sum := by
  intro l f
  induction l with
  | nil => intro acc; simp
  | cons a t ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem map_range_sum : ∀ (n : ℕ) (f : ℕ → ℕ),
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem inFW_eq_sum (p : specAW) (m j : ℕ) :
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
  rw [foldl_add_map_sum, map_range_sum]
  simp


theorem sum_range_testBit {n a b : ℕ} (hbn : b < n) {m : ℕ} :
    (∑ j ∈ Finset.range n, (m.testBit a && decide (b = j)).toNat) = (m.testBit a).toNat := by
  by_cases hb : m.testBit a = true
  · simp only [hb, Bool.true_and]
    by_cases hbn : b < n
    · rw [Finset.sum_eq_single b (fun j _ hj => by simp [Ne.symm hj])
        (by simp [Finset.mem_range.mpr hbn])]
      simp
    · exact absurd hbn (by omega)
  · have : ∀ j ∈ Finset.range n, (m.testBit a && decide (b = j)).toNat = 0 := by
      intro j _
      simp [hb]
    rw [Finset.sum_congr rfl this]
    simp [hb]

theorem sum_range_testBit_succ {n a b : ℕ} (hb0 : 0 < b) (hbn : b - 1 < n) {m : ℕ} :
    (∑ j ∈ Finset.range n, (m.testBit a && decide (b = j + 1)).toNat) = (m.testBit a).toNat := by
  have e : ∀ j : ℕ, (m.testBit a && decide (b = j + 1)).toNat
      = (m.testBit a && decide (b - 1 = j)).toNat := by
    intro j
    by_cases hd : b = j + 1
    · have hd2 : b - 1 = j := by omega
      simp [hd, hd2]
    · have hd2 : ¬(b - 1 = j) := by
        intro hh
        apply hd
        omega
      simp [hd, hd2]
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  exact sum_range_testBit (n := n) (a := a) (b := b - 1) hbn (m := m)


theorem sum_inFW {p : specAW} {m : ℕ} (hok : okW p m) :
    ∑ j ∈ Finset.range p.2.1, inFW p m j = ∑ i ∈ Finset.range p.1, outW m i := by
  simp_rw [inFW_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  unfold outW
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hbn : i + p.2.2 < p.2.1
    · exact sum_range_testBit (n := p.2.1) (a := 2*i) (b := i + p.2.2) hbn (m := m)
    · have hbit : m.testBit (2*i) = false := by
        by_contra hb
        have hh := hok.2 i hi 0 (by omega) (by simpa using hb)
        omega
      simp [hbit]
  · by_cases hb0 : 0 < i + p.2.2
    · by_cases hbn : i + p.2.2 - 1 < p.2.1
      · exact sum_range_testBit_succ (n := p.2.1) (a := 2*i+1) (b := i + p.2.2) hb0 hbn (m := m)
      · have hbit : m.testBit (2*i+1) = false := by
          by_contra hb
          have hh := hok.2 i hi 1 (by omega) (by simpa using hb)
          omega
        simp [hbit]
    · have hbz : i + p.2.2 = 0 := by omega
      have hbit : m.testBit (2*i+1) = false := by
        by_contra hb
        have hh := hok.2 i hi 1 (by omega) (by simpa using hb)
        omega
      simp [hbit, hbz]

theorem inFW_le_two {p : specAW} {m : ℕ} (hok : okW p m) {j : ℕ} (hj : j < p.2.1) :
    inFW p m j ≤ 2 := by
  rw [inFW_eq_sum]
  have hle : ∀ i ∈ Finset.range p.1,
      (m.testBit (2*i) && decide (i+p.2.2 = j)).toNat +
      (m.testBit (2*i+1) && decide (i+p.2.2 = j+1)).toNat ≤
      (if i + p.2.2 = j then 1 else 0) + (if i + p.2.2 = j + 1 then 1 else 0) := by
    intro i _
    by_cases hd0 : i + p.2.2 = j <;> by_cases hd1 : i + p.2.2 = j + 1 <;>
    simp only [hd0, hd1, decide_true, decide_false, if_true, if_false] <;>
    cases hb0 : m.testBit (2*i) <;> cases hb1 : m.testBit (2*i+1) <;> simp [hb0, hb1]
  refine le_trans (Finset.sum_le_sum hle) ?_
  rw [Finset.sum_add_distrib]
  have sb1 : (∑ i ∈ Finset.range p.1, (if i + p.2.2 = j then 1 else 0))
      = (Finset.filter (fun i => i + p.2.2 = j) (Finset.range p.1)).card := by
    rw [Finset.sum_boole]
    simp
  have sb2 : (∑ i ∈ Finset.range p.1, (if i + p.2.2 = j + 1 then 1 else 0))
      = (Finset.filter (fun i => i + p.2.2 = j + 1) (Finset.range p.1)).card := by
    rw [Finset.sum_boole]
    simp
  rw [sb1, sb2]
  have e1 : Finset.filter (fun i => i + p.2.2 = j) (Finset.range p.1) ⊆ {j - p.2.2} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_singleton]
    omega
  have e2 : Finset.filter (fun i => i + p.2.2 = j + 1) (Finset.range p.1) ⊆ {j + 1 - p.2.2} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_singleton]
    omega
  have c1 : (Finset.filter (fun i => i + p.2.2 = j) (Finset.range p.1)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card e1) ?_
    simp
  have c2 : (Finset.filter (fun i => i + p.2.2 = j + 1) (Finset.range p.1)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card e2) ?_
    simp
  omega

theorem step_sum {p : specAW} {z y : List ℕ} {m : ℕ}
    (hrow : rowW p z m) (hnx : y = nxW p m) :
    y.sum + z.sum = 2 * p.1 := by
  subst hnx
  obtain ⟨hok, hlen, hrow2⟩ := hrow
  have h1 : (nxW p m).sum = ∑ j ∈ Finset.range p.2.1, inFW p m j := by
    rw [sum_eq_sum_range]
    have hlen : (nxW p m).length = p.2.1 := by simp [nxW]
    rw [hlen]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [nxW, List.getElem?_map, hj]
  rw [h1]
  have h2 : z.sum = ∑ i ∈ Finset.range p.1, z[i]?.getD 0 := by
    rw [sum_eq_sum_range, hlen]
  have hsumIn : ∑ j ∈ Finset.range p.2.1, inFW p m j
      = ∑ i ∈ Finset.range p.1, outW m i := sum_inFW hok
  rw [hsumIn]
  have h3 : ∀ i ∈ Finset.range p.1, z[i]?.getD 0 + outW m i = 2 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    exact hrow2 i hi
  have h4 : ∑ i ∈ Finset.range p.1, (z[i]?.getD 0 + outW m i) = 2 * p.1 := by
    rw [Finset.sum_congr rfl h3]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_add_distrib] at h4
  omega

/-- Length of the state produced by one step. -/
theorem nxW_lengthW {p : specAW} {m : ℕ} : (nxW p m).length = p.2.1 := by
  simp [nxW]

/-- Component of the next state, when the target index is in range. -/
theorem nxW_getD {p : specAW} {m : ℕ} {j : ℕ} (hj : j < p.2.1) :
    (nxW p m)[j]?.getD 0 = inFW p m j := by
  simp [nxW, hj]

theorem runW_take {ps : List specAW} {z ms y : List ℕ} {k : ℕ}
    (h : runW ps z ms y) :
    ∃ w, runW (ps.take k) z (ms.take k) w ∧ runW (ps.drop k) w (ms.drop k) y := by
  induction ps generalizing z ms k with
  | nil =>
    cases ms with
    | nil =>
      have hy : z = y := h
      exact ⟨z, by simp [runW], by simp [runW, hy]⟩
    | cons m _ => simp [runW] at h
  | cons p ps ih =>
    cases k with
    | zero => exact ⟨z, by simp [runW], by simpa using h⟩
    | succ k =>
      cases ms with
      | nil => simp [runW] at h
      | cons m t =>
        obtain ⟨r, h1, h2⟩ := ih h.2 (k := k)
        exact ⟨r, ⟨h.1, h1⟩, h2⟩

-- `runW_append` is provided transitively by `ConjAW_PairRule` via `ConjAW_Routes`.

theorem runW_length {ps : List specAW} {z ms y : List ℕ} (h : runW ps z ms y) :
    ps.length = ms.length := by
  induction ps generalizing z ms with
  | nil =>
    cases ms with
    | nil => rfl
    | cons _ _ => simp [runW] at h
  | cons _ ps ih =>
    cases ms with
    | nil => simp [runW] at h
    | cons _ t => simp [ih h.2]


#print axioms endsW_two
#print axioms endsW_sum2

def boxVec (w : ℕ) (z : List ℕ) (i : Fin w) := z[i.val]?.getD 0

theorem rowW_realised {p : specAW} {m : ℕ} {z : List ℕ} (h : rowW p z m) :
    realisedMask (t := p.2.2) (boxVec p.1 z) (boxVec p.2.1 (nxW p m))
      (fun i => m.testBit (2*i.val)) := by
  have hr (i : Fin p.1) := h.2.2 i.val i.isLt
  simp only [outW] at hr
  have hu (i : Fin p.1) : m.testBit (2*i.val) = true → upIn p.2.1 p.2.2 i.val :=
    fun b => (h.1.2 _ i.isLt 0 (by decide) b).2
  have hl (i : Fin p.1) : m.testBit (2*i.val+1) = true → lowIn p.2.1 p.2.2 i.val := by
    intro b
    have := h.1.2 _ i.isLt 1 (by decide) b
    unfold lowIn; omega
  unfold realisedMask boxVec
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
    rw [nxW_getD j.isLt, inFW_eq_sum, ← Fin.sum_univ_eq_sum_range]
    unfold targetOf
    apply Finset.sum_congr rfl
    intro i _
    have e := hr i
    have a : (1 ≤ i.val + p.2.2 ∧ j.val = i.val + p.2.2 - 1) ↔ i.val + p.2.2 = j.val + 1 := by omega
    simp only [rowC_decomp, a, eq_comm (a := j.val)]
    cases x : m.testBit (2*i.val) <;> cases y : m.testBit (2*i.val+1) <;>
      simp [x,y,bit] at e ⊢ <;> (try split_ifs) <;> simp_all [Bool.toNat] <;> omega
#print axioms rowW_realised
end ConjAW
