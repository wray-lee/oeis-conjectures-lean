import Proofs.LehmerHomomesy_Bridge
import Proofs.LehmerHomomesy_Obstruction4
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The 14 exceptional points for a single vincular pattern of length four
(mask `001` at `n = 7, 9` and mask `100` at `n = 8`) where the orbit
character sum vanishes. At each point the two Lehmer-rotation orbits
witnessed below have different `occGen` sums, so the statistic is not
homomesic. The counts are the pure `Nat` computations in this file,
closed by `decide +kernel` and transferred through the list bridge.
-/

/- The length-seven evaluations and `except7_*` are in `LehmerChar_Except7`;
keep them there so that this file rebuilds quickly within the memory cap. -/

namespace LehmerCharExcept

open LehmerHomomesy

/-- Adjacency mask from three booleans `(a₀, a₁, a₂)`. -/
def adjOf (a₀ a₁ a₂ : Bool) : Fin (4 - 1) → Bool
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨_+3, h⟩ => absurd h (by omega)

/-- Quadruple indicator: increasing positions, mask restrictions, pattern `q`. -/
def quadHit (a₀ a₁ a₂ : Bool) (q : Nat) (p : List Nat) (i j k l : Nat) : Nat :=
  if (a₂ = false || l = k + 1) ∧ (a₁ = false || k = j + 1) ∧ (a₀ = false || j = i + 1)
      ∧ WitnessData.patIdx4 (WitnessData.getAt p i) (WitnessData.getAt p j)
          (WitnessData.getAt p k) (WitnessData.getAt p l) = q then 1 else 0

/-- `occGen` count on one-line lists, as nested `List.range` sums. -/
def countOcc (a₀ a₁ a₂ : Bool) (q : Nat) (p : List Nat) : Nat :=
  (List.range p.length).foldl (fun v i =>
    (List.range p.length).foldl (fun w j => if i < j then
      (List.range p.length).foldl (fun u k => if j < k then
        (List.range p.length).foldl (fun t l => if k < l then
          t + quadHit a₀ a₁ a₂ q p i j k l else t) u
        else u) w
      else w) v) 0

/-- Orbit sum of `countOcc` over the Lehmer orbit of `code` in `S_n`. -/
def orbitOccSum (n period : Nat) (a₀ a₁ a₂ : Bool) (q : Nat) (code : List Nat) : Nat :=
  WitnessData.sumScalarOverOrbit (countOcc a₀ a₁ a₂ q) (WitnessData.orbitPerms n period code)

/-- `occGen (pat4 q) adjOf σ` as a nested `Fin n` indicator sum. -/
theorem occGen_adjOf_sum {n : ℕ} (a₀ a₁ a₂ : Bool) (q : Fin 24) (σ : Equiv.Perm (Fin n)) :
    (occGen (pat4 q) (adjOf a₀ a₁ a₂) σ : ℤ) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a < b ∧ b < c ∧ c < d ∧
            (a₂ = false || d.1 = c.1 + 1) ∧ (a₁ = false || c.1 = b.1 + 1) ∧
            (a₀ = false || b.1 = a.1 + 1) ∧
            WitnessData.patIdx4 (σ a).1 (σ b).1 (σ c).1 (σ d).1 = q.1 then (1 : ℤ) else 0 := by
  classical
  have hcard : occGen (pat4 q) (adjOf a₀ a₁ a₂) σ =
      ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
        fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
          (a₂ = false || t.2.2.2.1 = t.2.2.1.1 + 1) ∧ (a₁ = false || t.2.2.1.1 = t.2.1.1 + 1) ∧
          (a₀ = false || t.2.1.1 = t.1.1 + 1) ∧
          WitnessData.patIdx4 (σ t.1).1 (σ t.2.1).1 (σ t.2.2.1).1 (σ t.2.2.2).1 = q.1).card := by
    unfold occGen
    have hiff : ∀ idx : Fin 4 → Fin n, isOccGen (pat4 q) (adjOf a₀ a₁ a₂) σ idx ↔
        idx 0 < idx 1 ∧ idx 1 < idx 2 ∧ idx 2 < idx 3 ∧
          (a₂ = false || (idx 3).1 = (idx 2).1 + 1) ∧ (a₁ = false || (idx 2).1 = (idx 1).1 + 1) ∧
          (a₀ = false || (idx 1).1 = (idx 0).1 + 1) ∧
          WitnessData.patIdx4 (σ (idx 0)).1 (σ (idx 1)).1 (σ (idx 2)).1 (σ (idx 3)).1 = q.1 := by
      intro idx
      rw [isOccGen4_iff]
      have e0 : adjOf a₀ a₁ a₂ ⟨0, by omega⟩ = a₀ := rfl
      have e1 : adjOf a₀ a₁ a₂ ⟨1, by omega⟩ = a₁ := rfl
      have e2 : adjOf a₀ a₁ a₂ ⟨2, by omega⟩ = a₂ := rfl
      rw [e0, e1, e2]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨h1, h2, h3, ?_, ?_, ?_, h4⟩
        · cases a₂ with
          | false => simp
          | true => simp [h7 rfl]
        · cases a₁ with
          | false => simp
          | true => simp [h6 rfl]
        · cases a₀ with
          | false => simp
          | true => simp [h5 rfl]
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨h1, h2, h3, h7, ?_, ?_, ?_⟩
        · intro h
          rw [Bool.or_eq_true] at h6
          cases h6 with
          | inl hh => simp [h] at hh
          | inr hh => exact of_decide_eq_true hh
        · intro h
          rw [Bool.or_eq_true] at h5
          cases h5 with
          | inl hh => simp [h] at hh
          | inr hh => exact of_decide_eq_true hh
        · intro h
          rw [Bool.or_eq_true] at h4
          cases h4 with
          | inl hh => simp [h] at hh
          | inr hh => exact of_decide_eq_true hh
    apply Finset.card_bij (fun idx _ => (idx 0, idx 1, idx 2, idx 3))
    · intro idx hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff idx).mp (Finset.mem_filter.mp hidx).2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      funext x
      fin_cases x
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2.1
      · exact hab.2.2.2
    · intro t ht
      exact ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff _).mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩
  rw [hcard, Finset.card_filter]
  push_cast
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- The list count `countOcc` agrees with `occGen` on permutation lists. -/

theorem countOcc_permList {n : ℕ} (a₀ a₁ a₂ : Bool) (q : Fin 24) (σ : Equiv.Perm (Fin n)) :
    countOcc a₀ a₁ a₂ q.1 (permList σ) = occGen (pat4 q) (adjOf a₀ a₁ a₂) σ := by
  classical
  have hlen : (permList σ).length = n := permList_length σ
  have hfold : ∀ (g : ℕ → ℕ → ℕ → ℕ → ℕ),
      (List.range n).foldl (fun v i =>
        (List.range n).foldl (fun w j => if i < j then
          (List.range n).foldl (fun u k => if j < k then
            (List.range n).foldl (fun t l => if k < l then t + g i j k l else t) u
            else u) w
          else w) v) 0 =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1 then g a.1 b.1 c.1 d.1 else 0 := by
    intro g
    -- Convert folds to sums level by level.
    have e4 : ∀ (acc : ℕ) (i j k : ℕ),
        (List.range n).foldl (fun t l => if k < l then t + g i j k l else t) acc =
          acc + ∑ d : Fin n, if k < d.1 then g i j k d.1 else 0 := by
      intro acc i j k
      have : ∀ (l : List ℕ) (a : ℕ), l.foldl (fun t x => if k < x then t + g i j k x else t) a =
          a + (l.map (fun x => if k < x then g i j k x else 0)).sum := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x xs ih =>
          intro a
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hx : k < x
          · rw [if_pos hx, if_pos hx, ih]
            omega
          · rw [if_neg hx, if_neg hx, ih]
            omega
      rw [this]
      rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
    have e3 : ∀ (acc : ℕ) (i j : ℕ),
        (List.range n).foldl (fun u k => if j < k then
          (List.range n).foldl (fun t l => if k < l then t + g i j k l else t) u
          else u) acc =
          acc + ∑ c : Fin n, ∑ d : Fin n, if j < c.1 ∧ c.1 < d.1 then g i j c.1 d.1 else 0 := by
      intro acc i j
      have : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun u k => if j < k then
            (List.range n).foldl (fun t x => if k < x then t + g i j k x else t) u else u) a =
            a + (l.map (fun k => if j < k then
              ∑ d : Fin n, if k < d.1 then g i j k d.1 else 0 else 0)).sum := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x xs ih =>
          intro a
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hx : j < x
          · rw [if_pos hx, if_pos hx, e4 a i j x, ih]
            omega
          · rw [if_neg hx, if_neg hx, ih]
            omega
      rw [this]
      rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
      congr 1
      apply Finset.sum_congr rfl; intro c _
      by_cases hc : j < c.1
      · rw [if_pos hc]
        apply Finset.sum_congr rfl; intro d _
        by_cases hd : c.1 < d.1
        · simp only [show j < c.1 ∧ c.1 < d.1 from ⟨hc, hd⟩, ↓reduceIte, hd, ite_eq_left, true_and]
        · simp only [show ¬ (j < c.1 ∧ c.1 < d.1) from fun hh => hd hh.2, ↓reduceIte, hd, ite_eq_right, and_false]
      · rw [if_neg hc]
        refine (Finset.sum_eq_zero (fun d _ => ?_)).symm
        simp only [show ¬ (j < c.1 ∧ c.1 < d.1) from fun hh => hc hh.1, ↓reduceIte]
    have e2 : ∀ (acc : ℕ) (i : ℕ),
        (List.range n).foldl (fun w j => if i < j then
          (List.range n).foldl (fun u k => if j < k then
            (List.range n).foldl (fun t l => if k < l then t + g i j k l else t) u
            else u) w
          else w) acc =
          acc + ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if i < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1 then g i b.1 c.1 d.1 else 0 := by
      intro acc i
      have : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun w j => if i < j then
            (List.range n).foldl (fun u k => if j < k then
              (List.range n).foldl (fun t x => if k < x then t + g i j k x else t) u
              else u) w
            else w) a =
            a + (l.map (fun j => if i < j then
              ∑ c : Fin n, ∑ d : Fin n, if j < c.1 ∧ c.1 < d.1 then g i j c.1 d.1 else 0
              else 0)).sum := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x xs ih =>
          intro a
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hx : i < x
          · rw [if_pos hx, if_pos hx, e3 a i x, ih]
            omega
          · rw [if_neg hx, if_neg hx, ih]
            omega
      rw [this]
      rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
      congr 1
      apply Finset.sum_congr rfl; intro b _
      by_cases hb : i < b.1
      · rw [if_pos hb]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro d _
        by_cases hc : b.1 < c.1 ∧ c.1 < d.1
        · simp only [show i < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1 from ⟨hb, hc.1, hc.2⟩, ↓reduceIte,
            show b.1 < c.1 ∧ c.1 < d.1 from hc, ite_eq_left, true_and]
        · simp only [show ¬ (i < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1) from
            fun hh => hc ⟨hh.2.1, hh.2.2⟩, ↓reduceIte,
            show ¬ (b.1 < c.1 ∧ c.1 < d.1) from hc, ite_eq_right, and_false]
      · rw [if_neg hb]
        refine (Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => ?_))).symm
        simp only [show ¬ (i < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1) from fun hh => hb hh.1, ↓reduceIte]
    have e1 : (List.range n).foldl (fun v i =>
        (List.range n).foldl (fun w j => if i < j then
          (List.range n).foldl (fun u k => if j < k then
            (List.range n).foldl (fun t l => if k < l then t + g i j k l else t) u
            else u) w
          else w) v) 0 =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1 then g a.1 b.1 c.1 d.1 else 0 := by
      have : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun v i =>
            (List.range n).foldl (fun w j => if i < j then
              (List.range n).foldl (fun u k => if j < k then
                (List.range n).foldl (fun t x => if k < x then t + g i j k x else t) u
                else u) w
              else w) v) a =
            a + (l.map (fun i => ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              if i < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1 then g i b.1 c.1 d.1 else 0)).sum := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x xs ih =>
          intro a
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [e2 a x, ih]
          omega
      rw [this]
      rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
      omega
    exact e1
  unfold countOcc
  rw [hlen, hfold]
  have hocc := occGen_adjOf_sum a₀ a₁ a₂ q σ
  apply Nat.cast_injective (R := ℤ)
  rw [hocc]
  push_cast
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  unfold quadHit
  rw [getAt_permList σ a.1 a.2, getAt_permList σ b.1 b.2, getAt_permList σ c.1 c.2,
    getAt_permList σ d.1 d.2]
  by_cases h : a < b ∧ b < c ∧ c < d
  · have hab : a.1 < b.1 := h.1
    have hbc : b.1 < c.1 := h.2.1
    have hcd : c.1 < d.1 := h.2.2
    have h1 : (a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1) := ⟨hab, hbc, hcd⟩
    simp only [h, h1, and_true, ↓reduceIte]
    by_cases hq : WitnessData.patIdx4 (σ a).1 (σ b).1 (σ c).1 (σ d).1 = q.1 ∧
        (a₂ = false || d.1 = c.1 + 1) ∧ (a₁ = false || c.1 = b.1 + 1) ∧
        (a₀ = false || b.1 = a.1 + 1)
    · simp only [hq.2.2.2, hq.2.2.1, hq.2.1, hq.1, and_true, ↓reduceIte, Nat.cast_one]
    · have hnot : ¬ ((a₂ = false || d.1 = c.1 + 1) ∧ (a₁ = false || c.1 = b.1 + 1) ∧
          (a₀ = false || b.1 = a.1 + 1) ∧
          WitnessData.patIdx4 (σ a).1 (σ b).1 (σ c).1 (σ d).1 = q.1) :=
        fun hh => hq ⟨hh.2.2.2, hh.1, hh.2.1, hh.2.2.1⟩
      simp only [hnot, ↓reduceIte, Nat.cast_zero, if_false, and_true, true_and, and_false]
  · have h1 : ¬ (a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1) := fun hh => h ⟨hh.1, hh.2.1, hh.2.2⟩
    have hnot : ¬ (a < b ∧ b < c ∧ c < d ∧ (a₂ = false || d.1 = c.1 + 1) ∧
        (a₁ = false || c.1 = b.1 + 1) ∧ (a₀ = false || b.1 = a.1 + 1) ∧
        WitnessData.patIdx4 (σ a).1 (σ b).1 (σ c).1 (σ d).1 = q.1) :=
      fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1⟩
    simp only [h, h1, hnot, and_false, ↓reduceIte, Nat.cast_zero]


/-- Orbit sum of `occGen` over a Lehmer orbit, as a list computation. -/
theorem orbit_sum_occGen {n : Nat} (a₀ a₁ a₂ : Bool) (q : Fin 24) (ck : LehmerCode n)
    (period : Nat) (hper : orbitPeriod n = period) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv n).symm ck), (occGen (pat4 q) (adjOf a₀ a₁ a₂) σ : ℤ)) =
      (orbitOccSum n period a₀ a₁ a₂ q.1 (codeList ck) : ℤ) := by
  rw [sum_orbitFinset_eq_sum_range, hper]
  have hper' : ∑ k ∈ Finset.range period, (occGen (pat4 q) (adjOf a₀ a₁ a₂)
        ((lehmerRot ^ k) ((lehmerEquiv n).symm ck)) : ℤ) =
      ∑ k ∈ Finset.range period,
        ((countOcc a₀ a₁ a₂ q.1 (permList ((lehmerRot ^ k) ((lehmerEquiv n).symm ck)))) : ℤ) := by
    apply Finset.sum_congr rfl; intro j _
    rw [countOcc_permList]
  rw [hper', ← Nat.cast_sum, ← sumScalar_foldl_range]
  rfl

/-- Codes of the witness orbits at each `n` (list form). -/
def zeroCode (n : Nat) : List Nat := List.replicate n 0

/-- Code with a single `1` at position `t`. -/
def unitCode (n t : Nat) : List Nat :=
  (List.range n).map fun i => if i = t then 1 else 0

/-- Lehmer codes used below, as `LehmerCode n` values. -/
def codeZero (n : Nat) : LehmerCode n := fun _ => ⟨0, by omega⟩

def codeUnit (n t : Nat) (ht : t + 1 < n) : LehmerCode n :=
  fun j => ⟨if j.1 = t then 1 else 0, by
    have hj : j.1 < n := j.2
    by_cases h : j.1 = t
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      omega⟩

theorem codeList_codeZero (n : Nat) : codeList (codeZero n) = zeroCode n := by
  simp [codeList, codeZero, zeroCode]

theorem codeList_codeUnit (n t : Nat) (ht : t + 1 < n) :
    codeList (codeUnit n t ht) = unitCode n t := by
  apply List.ext_getElem
  · simp [codeList, unitCode]
  · intro i hi1 hi2
    simp only [codeList, List.getElem_ofFn, unitCode, List.getElem_map, List.getElem_range, codeUnit]

theorem orbitPeriod_seven : orbitPeriod 7 = 420 := by decide
theorem orbitPeriod_eight : orbitPeriod 8 = 840 := by decide
theorem orbitPeriod_nine : orbitPeriod 9 = 2520 := by decide

/-- Rotating a code list `k` times (list mirror of `lehmerRotateCode ^ k`). -/
def rotN (n k : Nat) (code : List Nat) : List Nat :=
  ((List.range k).foldl (fun c _ => WitnessData.rotCode n c) code)

theorem rotN_zero (n : Nat) (code : List Nat) : rotN n 0 code = code := rfl

theorem rotN_one (n : Nat) (code : List Nat) : rotN n 1 code = WitnessData.rotCode n code := rfl

theorem rotN_succ (n k : Nat) (code : List Nat) :
    rotN n (k + 1) code = WitnessData.rotCode n (rotN n k code) := by
  simp only [rotN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rotN_add (n a b : Nat) (code : List Nat) :
    rotN n (a + b) code = rotN n b (rotN n a code) := by
  induction b generalizing code with
  | zero => simp [rotN_zero]
  | succ b ih =>
    have e : a + (b + 1) = (a + b) + 1 := by omega
    rw [e, rotN_succ, ih, rotN_succ]

theorem orbitCodesAux_eq_map_rotN (n : Nat) (code : List Nat) (m : Nat) :
    WitnessData.orbitCodesAux n code m = (List.range m).map (fun j => rotN n j code) := by
  induction m generalizing code with
  | zero => rfl
  | succ m ih =>
    have h1 : WitnessData.orbitCodesAux n code (m + 1) =
        code :: WitnessData.orbitCodesAux n (WitnessData.rotCode n code) m := rfl
    rw [h1, ih]
    have h2 : (List.range (m + 1)).map (fun j => rotN n j code) =
        code :: (List.range m).map (fun j => rotN n (j + 1) code) := by
      have hr : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
        have hgen : ∀ (k : Nat), List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
          intro k
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_range]
            by_cases hi : i = 0
            · simp [hi]
            · have hi' : i - 1 < k := by
                have h1 : i < k + 1 := by simpa using hi1
                omega
              have e : i = (i - 1) + 1 := by omega
              conv_lhs => rw [e]
              simp only [List.getElem_cons, List.getElem_map, List.getElem_range]
              rw [dif_neg hi]
        exact hgen m
      rw [hr]
      simp only [List.map_cons, List.map_map, Function.comp_def, rotN_zero]
    rw [h2]
    congr 1
    apply List.map_congr_left
    intro j _
    show rotN n j (WitnessData.rotCode n code) = rotN n (j + 1) code
    have e : j + 1 = 1 + j := by omega
    rw [e, rotN_add, rotN_one]

/-- Head-tail split of orbit codes: `a + b` codes are the first `a` followed by
`b` codes starting from the `a`-fold rotation. -/
theorem orbitCodesAux_add (n a b : Nat) (code : List Nat) :
    WitnessData.orbitCodesAux n code (a + b) =
      WitnessData.orbitCodesAux n code a ++ WitnessData.orbitCodesAux n (rotN n a code) b := by
  rw [orbitCodesAux_eq_map_rotN, orbitCodesAux_eq_map_rotN, orbitCodesAux_eq_map_rotN,
    List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  show rotN n (a + j) code = rotN n j (rotN n a code)
  rw [rotN_add]

/-- Splitting a scalar orbit sum at `a + b` steps. -/
theorem sumScalarOverOrbit_orbitPerms_add (f : List Nat → Nat) (n a b : Nat) (code : List Nat) :
    WitnessData.sumScalarOverOrbit f (WitnessData.orbitPerms n (a + b) code) =
      WitnessData.sumScalarOverOrbit f (WitnessData.orbitPerms n a code) +
        WitnessData.sumScalarOverOrbit f (WitnessData.orbitPerms n b (rotN n a code)) := by
  have hfold : ∀ (l : List (List Nat)) (acc : Nat),
      List.foldl (fun acc p => acc + f p) acc l = acc + List.foldl (fun acc p => acc + f p) 0 l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      have e2 : List.foldl (fun acc p => acc + f p) (0 + f p) ps =
          f p + List.foldl (fun acc p => acc + f p) 0 ps := by simpa using ih (f p)
      have e1 : List.foldl (fun acc p => acc + f p) (acc + f p) ps =
          (acc + f p) + List.foldl (fun acc p => acc + f p) 0 ps := ih (acc + f p)
      simp only [List.foldl_cons, e1, e2]
      omega
  unfold WitnessData.sumScalarOverOrbit WitnessData.orbitPerms WitnessData.orbitCodes
  rw [orbitCodesAux_add, List.map_append, List.foldl_append, hfold]

/-- Generic non-homomesic criterion from two orbit sums. -/
theorem not_homomesic_of_orbit_sums {n period s₁ s₂ : Nat} (a₀ a₁ a₂ : Bool) (q : Fin 24)
    (ck₁ ck₂ : LehmerCode n) (hper : orbitPeriod n = period) (hne : s₁ ≠ s₂)
    (h₁ : orbitOccSum n period a₀ a₁ a₂ q.1 (codeList ck₁) = s₁)
    (h₂ : orbitOccSum n period a₀ a₁ a₂ q.1 (codeList ck₂) = s₂) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4 q) (adjOf a₀ a₁ a₂) σ : ℤ)) := by
  intro hf
  have heq := (isHomomesicZ_iff_sum_eq _).mp hf ((lehmerEquiv n).symm ck₁) ((lehmerEquiv n).symm ck₂)
  have hg₁ := orbit_sum_occGen (n := n) a₀ a₁ a₂ q ck₁ period hper
  have hg₂ := orbit_sum_occGen (n := n) a₀ a₁ a₂ q ck₂ period hper
  rw [sum_orbitFinset_eq_sum_range] at hg₁ hg₂
  rw [hper] at hg₁ hg₂ heq
  rw [hg₁, h₁, hg₂, h₂] at heq
  exact hne (Nat.cast_injective heq)

end LehmerCharExcept
