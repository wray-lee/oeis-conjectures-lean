import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Sort

/-!
# Hyper-Zeckendorf representations: Conjecture 4.3 of Ball, Chaiser, Dustin, Edgar, Lagarde

T. Ball, R. Chaiser, D. Dustin, T. Edgar, P. Lagarde, *Some combinatorics from Zeckendorf
representations*, Involve 12(7) (2019) 1241–1260, DOI 10.2140/involve.2019.12.1241, §4.

The paper writes `n ⊙ m` for the digitwise sum of the Zeckendorf representations of `n` and `m`
(no carrying), `Hz(n) = {l ⊙ (n - l) : 0 ≤ l ≤ n}` and `hz(n) = |Hz(n)|`, with Fibonacci numbers
`f_1 = 1, f_2 = 2, f_i = f_{i-1} + f_{i-2}`. Figure 8 lists `hz` in rows: row `y` (the first row is
`y = 0`) holds `hz(n)` for `f_{y+1} ≤ n < f_{y+2}`, so it has `f_y` entries, and `T(y, ℓ)` is its
`ℓ`-th entry (`ℓ ≥ 1`).

Encoding. Mathlib's `Nat.zeckendorf n` is the list of indices `i ≥ 2` with `n = ∑ fib i`, so the
paper's `f_i` is `fib (i + 1)`. A digit vector with digits in `{0, 1, 2}` is recorded as the
multiset of indices, a digit `2` being an index of multiplicity two. Positions are shifted by one
relative to the paper, which does not affect any statement below.
-/

namespace HyperZeck

open Nat

/-- `l ⊙ m`: digitwise sum of the Zeckendorf representations, as a multiset of Fibonacci indices. -/
def odot (l m : ℕ) : Multiset ℕ := (zeckendorf l : Multiset ℕ) + (zeckendorf m : Multiset ℕ)

/-- `Hz(n) = {l ⊙ (n - l) : 0 ≤ l ≤ n}`. -/
def Hz (n : ℕ) : Finset (Multiset ℕ) := (Finset.range (n + 1)).image fun l => odot l (n - l)

/-- `hz(n) = |Hz(n)|`. -/
def hz (n : ℕ) : ℕ := (Hz n).card

/-- The paper's Fibonacci numbers: `f 1 = 1`, `f 2 = 2`, `f i = f (i - 1) + f (i - 2)`. -/
def f (i : ℕ) : ℕ := fib (i + 1)

/-- `T(y, ℓ)`, the `ℓ`-th entry of row `y` of Figure 8; defined for `1 ≤ ℓ ≤ f y`. -/
def T (y ℓ : ℕ) : ℕ := hz (f (y + 1) + ℓ - 1)

/-- Conjecture 4.3(1): for all `n ≥ 1`, `T(n, 1) = T(n, f_n)`. -/
def Conjecture43_1 : Prop := ∀ n, 1 ≤ n → T n 1 = T n (f n)

/-- Conjecture 4.3(2): `T(n, ℓ) + T(n + 1, ℓ) = T(n + 3, ℓ)` whenever `T(n, ℓ)` is defined. -/
def Conjecture43_2 : Prop := ∀ n ℓ, 1 ≤ ℓ → ℓ ≤ f n → T n ℓ + T (n + 1) ℓ = T (n + 3) ℓ

/-- Digit vectors with digits in `{0, 1, 2}`, positions `≥ 2`, in which every digit `2` has
digit `0` on both sides. -/
def Admissible (L : Multiset ℕ) : Prop :=
  (∀ i ∈ L, 2 ≤ i) ∧ (∀ i, L.count i ≤ 2) ∧
    ∀ i, L.count i = 2 → L.count (i + 1) = 0 ∧ L.count (i - 1) = 0

/-! ## Auxiliary definitions and lemmas -/

/-- `g m` is the paper's `f_m`. -/
def g (m : ℕ) : ℕ := fib (m + 1)

lemma g_add_two (m : ℕ) : g (m + 2) = g m + g (m + 1) := by
  simp [g, fib_add_two]

lemma g_pos (m : ℕ) : 0 < g m := by simp [g]

/-- Value of a digit vector: `∑ i * fib i` over the multiset. -/
def val (L : Multiset ℕ) : ℕ := (L.map fib).sum

lemma val_odot (l m : ℕ) : val (odot l m) = l + m := by
  have h1 : (Multiset.map fib (↑l.zeckendorf : Multiset ℕ)).sum = l := by
    rw [Multiset.map_coe, Multiset.sum_coe, Nat.sum_zeckendorf_fib]
  have h2 : (Multiset.map fib (↑m.zeckendorf : Multiset ℕ)).sum = m := by
    rw [Multiset.map_coe, Multiset.sum_coe, Nat.sum_zeckendorf_fib]
  simp only [val, odot, Multiset.map_add, Multiset.sum_add, h1, h2]

/-- If `0` is not an index of `L` and `val L = 0` then `L = 0`. -/
lemma val_zero {L : Multiset ℕ} (h0 : ∀ i ∈ L, i ≠ 0) (h : val L = 0) : L = 0 := by
  induction L using Multiset.induction with
  | empty => rfl
  | cons a s ih =>
    exfalso
    have hv : fib a + (Multiset.map fib s).sum = 0 := by simpa [val] using h
    have : fib a = 0 := by omega
    exact h0 a (Multiset.mem_cons_self ..) (Nat.fib_eq_zero.mp this)

lemma val_pos {L : Multiset ℕ} (h0 : ∀ i ∈ L, i ≠ 0) (h : L ≠ 0) : 0 < val L := by
  induction L using Multiset.induction with
  | empty => exact absurd rfl h
  | cons a s ih =>
    have ha0 : a ≠ 0 := h0 a (Multiset.mem_cons_self ..)
    have hsa : ∀ i ∈ s, i ≠ 0 := fun i hi => h0 i (Multiset.mem_cons_of_mem hi)
    have : 0 < fib a := by rw [Nat.fib_pos]; omega
    have hs : 0 ≤ (Multiset.map fib s).sum := Nat.zero_le _
    simp only [val, Multiset.map_cons, Multiset.sum_cons]
    omega

/-! ### Basic facts about Zeckendorf representations

`List.IsZeckendorfRep l` says that `l`, followed by a sentinel `0`, is a chain for the relation
`b + 2 ≤ a`; i.e. `l` is strictly decreasing with gaps at least `2`, and its last entry is at
least `2`. -/

lemma IsZeckendorfRep.tail {l : List ℕ} (h : l.IsZeckendorfRep) : l.tail.IsZeckendorfRep := by
  cases l with
  | nil => simp [List.IsZeckendorfRep]
  | cons b l' =>
    have hc : List.IsChain (fun a b => b + 2 ≤ a) (b :: (l' ++ [0])) := h
    rw [List.isChain_cons] at hc
    exact hc.2

/-- **Key structural fact.** A Zeckendorf representation is `Nodup`. -/
lemma nodup_zeckendorf (l : ℕ) : (zeckendorf l).Nodup := by
  have h : (zeckendorf l).IsZeckendorfRep := isZeckendorfRep_zeckendorf l
  suffices ∀ {L : List ℕ}, L.IsZeckendorfRep → L.Nodup from this h
  intro L hL
  induction L with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have hl : l.IsZeckendorfRep := IsZeckendorfRep.tail hL
    refine List.nodup_cons.2 ⟨?_, ih hl⟩
    have hchain : List.IsChain (fun x y => y + 2 ≤ x) (a :: (l ++ [0])) := hL
    rw [List.isChain_cons] at hchain
    intro hmem
    cases l with
    | nil => simp at hmem
    | cons b l' =>
      -- `hmem : a ∈ b :: l'`, and `hchain` gives `b + 2 ≤ a`, so `b ≠ a`
      simp only [List.mem_cons] at hmem
      have hb : b ∈ (b :: l' ++ [0]).head? := by simp
      have hrel := hchain.1 b hb
      rcases hmem with rfl | hmem
      · omega
      · -- every entry of `l'` is strictly less than `b`, hence less than `a`
        have hchain' : List.IsChain (fun x y => y + 2 ≤ x) (b :: (l' ++ [0])) := hchain.2
        -- a standard induction: all entries after a strictly-decreasing chain are smaller
        have hall : ∀ {L : List ℕ} {b : ℕ}, List.IsChain (fun x y => y + 2 ≤ x) (b :: (L ++ [0])) →
            ∀ x ∈ L, x < b := by
          intro L
          induction L with
          | nil => intro b _ x hx; simp at hx
          | cons c L' ih =>
            intro b hc x hx
            have hrel2 : c + 2 ≤ b := (List.isChain_cons.1 hc).1 c (by simp)
            have hc' : List.IsChain (fun x y => y + 2 ≤ x) (c :: (L' ++ [0])) :=
              (List.isChain_cons.1 hc).2
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · have := ih hc' x hx
              omega
        have hlt : a < b := hall hchain' a hmem
        omega

/-- Every entry of a Zeckendorf representation is at least `2`. -/
lemma zeckendorf_entries_ge_two (l : ℕ) : ∀ i ∈ zeckendorf l, 2 ≤ i := by
  suffices ∀ {L : List ℕ}, L.IsZeckendorfRep → ∀ i ∈ L, 2 ≤ i by
    exact this (isZeckendorfRep_zeckendorf l)
  intro L hL
  induction L with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    have hl : l.IsZeckendorfRep := IsZeckendorfRep.tail hL
    have hchain : List.IsChain (fun x y => y + 2 ≤ x) (a :: (l ++ [0])) := hL
    rw [List.isChain_cons] at hchain
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · -- `a ≥ b + 2` for the next entry `b`, or `a ≥ 0 + 2` if there is none
      cases l with
      | nil =>
        have h0 : (0 : ℕ) ∈ ([] ++ [0] : List ℕ).head? := by simp
        have := hchain.1 0 h0
        omega
      | cons b l' =>
        have hb : b ∈ (b :: l' ++ [0]).head? := by simp
        have := hchain.1 b hb
        omega
    · exact ih hl i hi

/-- Purely combinatorial fact: in a chain `c :: (l' ++ [0])` for `y + 2 ≤ x`, every entry of
`l'` is at most `c - 2`. -/
lemma chain_all_le {c : ℕ} {l' : List ℕ}
    (hc : List.IsChain (fun x y => y + 2 ≤ x) (c :: (l' ++ [0]))) :
    ∀ x ∈ l', x + 2 ≤ c := by
  induction l' generalizing c with
  | nil => intro x hx; simp at hx
  | cons d l'' ih =>
    have hrel : d + 2 ≤ c := (List.isChain_cons.1 hc).1 d (by simp)
    have hc' : List.IsChain (fun x y => y + 2 ≤ x) (d :: (l'' ++ [0])) :=
      (List.isChain_cons.1 hc).2
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hrel
    · have := ih hc' x hx
      omega

/-- In a chain `c :: (l' ++ [0])` the entry `c` is at least `2`. -/
lemma chain_head_ge {c : ℕ} {l' : List ℕ}
    (hc : List.IsChain (fun x y => y + 2 ≤ x) (c :: (l' ++ [0]))) : 2 ≤ c := by
  cases l' with
  | nil =>
    have := (List.isChain_cons.1 hc).1 0 (by simp)
    omega
  | cons d l'' =>
    have h := (List.isChain_cons.1 hc).1 d (by simp)
    omega

/-- Every entry of a Zeckendorf representation is at least `2`. -/
lemma IsZeckendorfRep.entries_ge_two {L : List ℕ} (hL : L.IsZeckendorfRep) :
    ∀ i ∈ L, 2 ≤ i := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    have hchain : List.IsChain (fun x y => y + 2 ≤ x) (a :: (l ++ [0])) := hL
    have ha : 2 ≤ a := chain_head_ge hchain
    have hl : l.IsZeckendorfRep := IsZeckendorfRep.tail hL
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact ih hl i hi

/-- **Key ordering fact.** If `i < j` are both entries of a Zeckendorf representation, then
`i + 2 ≤ j`: entries are strictly decreasing, so smaller entries occur further down. -/
lemma IsZeckendorfRep.rel_mem {L : List ℕ} (hL : L.IsZeckendorfRep) :
    ∀ {i j : ℕ}, i ∈ L → j ∈ L → i < j → i + 2 ≤ j := by
  induction L with
  | nil => intro i j hi; simp at hi
  | cons a l ih =>
    intro i j hi hj hij
    have hl : l.IsZeckendorfRep := IsZeckendorfRep.tail hL
    have hchain : List.IsChain (fun x y => y + 2 ≤ x) (a :: (l ++ [0])) := hL
    have hle := chain_all_le hchain
    have hi_cases : i = a ∨ i ∈ l := by
      simpa only [List.mem_cons] using hi
    have hj_cases : j = a ∨ j ∈ l := by
      simpa only [List.mem_cons] using hj
    rcases hi_cases with rfl | hi_mem
    · rcases hj_cases with rfl | hj_mem
      · omega
      · have h1 := hle j hj_mem
        omega
    · rcases hj_cases with hj_eq | hj_mem
      · subst hj_eq
        have h1 := hle i hi_mem
        omega
      · exact ih hl hi_mem hj_mem hij

/-- A Zeckendorf representation has no two consecutive integers as entries. -/
lemma IsZeckendorfRep.not_mem_succ {L : List ℕ} (hL : L.IsZeckendorfRep) {i : ℕ}
    (hi : i ∈ L) : i + 1 ∉ L := by
  intro hmem
  have := IsZeckendorfRep.rel_mem hL hi hmem (by omega)
  omega

lemma IsZeckendorfRep.not_mem_pred {L : List ℕ} (hL : L.IsZeckendorfRep) {i : ℕ}
    (hi : i ∈ L) : i - 1 ∉ L := by
  intro hmem
  have hi2 : 2 ≤ i := IsZeckendorfRep.entries_ge_two hL i hi
  have hlt : i - 1 < i := by omega
  have := IsZeckendorfRep.rel_mem hL hmem hi hlt
  omega

/-- `odot l m` is always admissible. -/
lemma Admissible_of_odot (l m : ℕ) : Admissible (odot l m) := by
  have hL : (zeckendorf l).IsZeckendorfRep := isZeckendorfRep_zeckendorf l
  have hR : (zeckendorf m).IsZeckendorfRep := isZeckendorfRep_zeckendorf m
  constructor
  · intro i hi
    rw [odot, Multiset.mem_add] at hi
    rcases hi with hi | hi
    · exact zeckendorf_entries_ge_two l i (by simpa using hi)
    · exact zeckendorf_entries_ge_two m i (by simpa using hi)
  constructor
  · intro i
    rw [odot, Multiset.count_add]
    have h1 : Multiset.count i (↑(zeckendorf l) : Multiset ℕ) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp (by simpa using nodup_zeckendorf l) i
    have h2 : Multiset.count i (↑(zeckendorf m) : Multiset ℕ) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp (by simpa using nodup_zeckendorf m) i
    omega
  · intro i hi
    rw [odot, Multiset.count_add] at hi
    have h1 : Multiset.count i (↑(zeckendorf l) : Multiset ℕ) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp (by simpa using nodup_zeckendorf l) i
    have h2 : Multiset.count i (↑(zeckendorf m) : Multiset ℕ) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp (by simpa using nodup_zeckendorf m) i
    have hc1 : Multiset.count i (↑(zeckendorf l) : Multiset ℕ) = 1 := by omega
    have hc2 : Multiset.count i (↑(zeckendorf m) : Multiset ℕ) = 1 := by omega
    have hc1' : (zeckendorf l : Multiset ℕ).count i = 1 := hc1
    have hc2' : (zeckendorf m : Multiset ℕ).count i = 1 := hc2
    have hmem1 : i ∈ zeckendorf l := Multiset.count_pos.mp (by rw [hc1']; exact one_pos)
    have hmem2 : i ∈ zeckendorf m := Multiset.count_pos.mp (by rw [hc2']; exact one_pos)
    constructor
    · -- `i + 1` is in neither list
      have hnot1 : i + 1 ∉ zeckendorf l := IsZeckendorfRep.not_mem_succ hL hmem1
      have hnot2 : i + 1 ∉ zeckendorf m := IsZeckendorfRep.not_mem_succ hR hmem2
      rw [odot, Multiset.count_eq_zero, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe]
      push_neg
      exact ⟨hnot1, hnot2⟩
    · have hnot1 : i - 1 ∉ zeckendorf l := IsZeckendorfRep.not_mem_pred hL hmem1
      have hnot2 : i - 1 ∉ zeckendorf m := IsZeckendorfRep.not_mem_pred hR hmem2
      rw [odot, Multiset.count_eq_zero, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe]
      push_neg
      exact ⟨hnot1, hnot2⟩

/-- **Forward direction of the structure theorem.** -/
lemma mem_Hz_admissible {n : ℕ} {L : Multiset ℕ} (h : L ∈ Hz n) : Admissible L := by
  obtain ⟨l, _hl, rfl⟩ := Finset.mem_image.mp h
  exact Admissible_of_odot l (n - l)

/-! ### Splitting an admissible digit vector into two Zeckendorf representations -/

/-- A `ZRep` multiset is a Zeckendorf representation in digit-vector form: all indices are `≥ 2`,
no index is repeated, and no two consecutive indices occur. -/
def ZRep (S : Multiset ℕ) : Prop :=
  (∀ i ∈ S, 2 ≤ i) ∧ (∀ i, S.count i ≤ 1) ∧
    ∀ i, S.count i = 1 → S.count (i + 1) = 0 ∧ S.count (i - 1) = 0

lemma isChain_of_gap {l : List ℕ}
    (hgap : ∀ i j : Fin l.length, i < j → l.get j + 2 ≤ l.get i) :
    List.IsChain (fun a b => b + 2 ≤ a) l := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have h1 : (⟨i, by omega⟩ : Fin l.length) < ⟨i + 1, hi⟩ := by simp
  have := hgap ⟨i, by omega⟩ ⟨i + 1, hi⟩ h1
  rw [List.get_eq_getElem, List.get_eq_getElem] at this
  exact this

lemma ZRep.nodup_sort {S : Multiset ℕ} (h : ZRep S) : S.sort (· ≥ ·) |>.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  rw [← Multiset.coe_count, Multiset.sort_eq]
  exact h.2.1 a

lemma ZRep.sort_pairwise_gt {S : Multiset ℕ} (h : ZRep S) :
    S.sort (· ≥ ·) |>.Pairwise (· > ·) := by
  have hp := Multiset.pairwise_sort S (· ≥ ·)
  have hn := ZRep.nodup_sort h
  rw [List.pairwise_iff_getElem] at hp ⊢
  intro i j hi hj hij
  have h1 : (S.sort (· ≥ ·))[i] ≥ (S.sort (· ≥ ·))[j] := hp i j hi hj hij
  have h2 : (S.sort (· ≥ ·))[i] ≠ (S.sort (· ≥ ·))[j] := by
    intro heq
    have hn := ZRep.nodup_sort h
    have := (List.Nodup.getElem_inj_iff hn).mp heq
    omega
  omega

lemma ZRep.gap {S : Multiset ℕ} (h : ZRep S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hlt : y < x) : y + 2 ≤ x := by
  have hx1 : 1 ≤ S.count x := Multiset.count_pos.mpr hx
  have hxc : S.count x = 1 := le_antisymm (h.2.1 x) hx1
  have hy1 : 1 ≤ S.count y := Multiset.count_pos.mpr hy
  rcases Nat.lt_or_ge (y + 1) x with hlt2 | hge2
  · exact hlt2
  · have hyx : y + 1 = x := by omega
    have h1 : S.count (y + 1) = 1 := by rw [hyx]; exact hxc
    have hzero : S.count (y + 1) = 0 := (h.2.2 y (le_antisymm (h.2.1 y) hy1)).1
    omega

lemma ZRep.isZeckendorfRep_sort {S : Multiset ℕ} (h : ZRep S) :
    (S.sort (· ≥ ·)).IsZeckendorfRep := by
  have hp := ZRep.sort_pairwise_gt h
  have hgap : ∀ i j : Fin (S.sort (· ≥ ·)).length, i < j →
      (S.sort (· ≥ ·)).get j + 2 ≤ (S.sort (· ≥ ·)).get i := by
    intro i j hij
    have hmem : (S.sort (· ≥ ·)).get i ∈ S := by
      rw [← Multiset.mem_sort (r := (· ≥ ·))]
      exact List.get_mem _ _
    have hmem2 : (S.sort (· ≥ ·)).get j ∈ S := by
      rw [← Multiset.mem_sort (r := (· ≥ ·))]
      exact List.get_mem _ _
    have hlt : (S.sort (· ≥ ·)).get j < (S.sort (· ≥ ·)).get i := by
      have h1 : (S.sort (· ≥ ·)).get i ≥ (S.sort (· ≥ ·)).get j := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact le_of_lt (List.pairwise_iff_getElem.1 hp i j i.isLt j.isLt hij)
      have hne : (S.sort (· ≥ ·)).get i ≠ (S.sort (· ≥ ·)).get j := by
        intro heq
        have hn := ZRep.nodup_sort h
        have := (List.Nodup.get_inj_iff hn).mp heq
        exact absurd this (ne_of_lt hij)
      omega
    exact ZRep.gap h hmem hmem2 hlt
  have hchain := isChain_of_gap hgap
  have hge : ∀ i ∈ S.sort (· ≥ ·), 2 ≤ i := by
    intro i hi
    rw [Multiset.mem_sort] at hi
    exact h.1 i hi
  rw [List.IsZeckendorfRep]
  refine hchain.append (List.isChain_singleton _) ?_
  intro x hx y hy
  simp only [List.head?_cons, Option.mem_some_iff] at hy
  subst hy
  have hxmem : x ∈ S.sort (· ≥ ·) := List.mem_of_mem_getLast? hx
  have := hge x hxmem
  omega

/-- Every `ZRep` multiset is the Zeckendorf representation of its own value. -/
lemma ZRep.zeckendorf_val {S : Multiset ℕ} (h : ZRep S) :
    (zeckendorf (val S) : Multiset ℕ) = S := by
  have hrep := ZRep.isZeckendorfRep_sort h
  have h2 : ((S.sort (· ≥ ·)) : Multiset ℕ) = S := Multiset.sort_eq S (· ≥ ·)
  have hval : ((S.sort (· ≥ ·)).map fib).sum = val S := by
    simp only [val]
    conv_rhs => rw [← h2]
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [← hval, zeckendorf_sum_fib hrep, h2]

lemma val_add (A B : Multiset ℕ) : val (A + B) = val A + val B := by
  simp [val, Multiset.map_add, Multiset.sum_add]

lemma exists_max (L : Multiset ℕ) (h : L ≠ 0) : ∃ i ∈ L, ∀ j ∈ L, j ≤ i := by
  have hne : L.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨x, by simpa using hx⟩
  refine ⟨L.toFinset.max' hne, ?_, ?_⟩
  · simpa using Finset.max'_mem _ hne
  · intro j hj
    exact Finset.le_max' _ j (by simpa using hj)

lemma ZRep.add {A : Multiset ℕ} (h : ZRep A) {i : ℕ}
    (hi : A.count i = 0) (hsucc : A.count (i + 1) = 0) (hpred : A.count (i - 1) = 0)
    (h2 : 2 ≤ i) : ZRep (i ::ₘ A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases Multiset.mem_cons.mp hj with rfl | hj
    · exact h2
    · exact h.1 j hj
  · intro j
    by_cases hji : j = i
    · rw [hji, Multiset.count_cons_self, hi]
    · rw [Multiset.count_cons_of_ne hji]
      exact h.2.1 j
  · intro j hj
    by_cases hji : j = i
    · subst hji
      constructor
      · rw [Multiset.count_cons_of_ne (show j + 1 ≠ j by omega), hsucc]
      · rw [Multiset.count_cons_of_ne (show j - 1 ≠ j by omega), hpred]
    · rw [Multiset.count_cons_of_ne hji] at hj
      have hz := h.2.2 j hj
      constructor
      · by_cases hjs : j + 1 = i
        · exfalso
          have h1 : j = i - 1 := by omega
          rw [h1] at hj
          omega
        · rw [Multiset.count_cons_of_ne hjs]
          exact hz.1
      · by_cases hjp : j - 1 = i
        · exfalso
          have h1 : j = i + 1 := by omega
          rw [h1] at hj
          omega
        · rw [Multiset.count_cons_of_ne hjp]
          exact hz.2

lemma sum_erase_lt {L : Multiset ℕ} {i : ℕ} (hi : i ∈ L) (hpos : 0 < i) :
    (L.erase i).sum < L.sum := by
  conv_rhs => rw [← Multiset.cons_erase hi]
  rw [Multiset.sum_cons]
  omega

lemma admissible_erase {L : Multiset ℕ} (h : Admissible L) (i : ℕ) :
    Admissible (L.erase i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj; exact h.1 j (Multiset.mem_of_mem_erase hj)
  · intro j
    by_cases hji : j = i
    · subst hji
      rw [Multiset.count_erase_self]
      have := h.2.1 j
      omega
    · rw [Multiset.count_erase_of_ne hji]
      exact h.2.1 j
  · intro j hj
    by_cases hji : j = i
    · subst hji
      rw [Multiset.count_erase_self] at hj
      have := h.2.1 j
      omega
    · rw [Multiset.count_erase_of_ne hji] at hj
      have hz1 := (h.2.2 j hj).1
      have hz2 := (h.2.2 j hj).2
      constructor
      · by_cases h1 : j + 1 = i
        · subst h1
          rw [Multiset.count_erase_self, hz1]
        · rw [Multiset.count_erase_of_ne h1]
          exact hz1
      · by_cases h2 : j - 1 = i
        · subst h2
          rw [Multiset.count_erase_self, hz2]
        · rw [Multiset.count_erase_of_ne h2]
          exact hz2

lemma admissible_erase_erase {L : Multiset ℕ} (h : Admissible L) (i : ℕ) :
    Admissible ((L.erase i).erase i) :=
  admissible_erase (admissible_erase h i) i

/-- **The combinatorial core of the structure theorem.** An admissible digit vector is the
pointwise sum of two Zeckendorf digit vectors. -/
theorem split_admissible : ∀ L : Multiset ℕ, Admissible L →
    ∃ A B : Multiset ℕ, ZRep A ∧ ZRep B ∧ A + B = L := by
  suffices key : ∀ n, ∀ L : Multiset ℕ, L.sum = n → Admissible L →
      ∃ A B : Multiset ℕ, ZRep A ∧ ZRep B ∧ A + B = L by
    intro L hL
    exact key L.sum L rfl hL
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hL
    by_cases h0 : L = 0
    · subst h0
      exact ⟨0, 0, ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, by simp⟩
    · obtain ⟨i, himem, hmax⟩ := exists_max L h0
      have hi2 : 2 ≤ i := hL.1 i himem
      have hipos : 0 < i := by omega
      by_cases hc1 : L.count i = 1
      · have hL' : Admissible (L.erase i) := admissible_erase hL i
        have hsumlt : (L.erase i).sum < n := by
          rw [← hn]; exact sum_erase_lt himem hipos
        obtain ⟨A, B, hA, hB, hAB⟩ := ih (L.erase i).sum hsumlt (L.erase i) rfl hL'
        have hle : L.count (i - 1) ≤ 1 := by
          rcases Nat.eq_or_lt_of_le (hL.2.1 (i - 1)) with heq | hlt
          · by_contra hcon
            have h2 := hL.2.2 (i - 1) heq
            rw [show i = (i - 1) + 1 by omega] at hc1
            omega
          · omega
        by_cases hAc : A.count (i - 1) = 0
        · have hAi : A.count i = 0 := by
            have h1 : (L.erase i).count i = 0 := by
              rw [Multiset.count_erase_self]; omega
            have h2 : (A + B).count i = 0 := by rw [hAB]; exact h1
            rw [Multiset.count_add] at h2
            omega
          have hAsucc : A.count (i + 1) = 0 := by
            have h1 : (A + B).count (i + 1) = 0 := by
              rw [hAB]
              have hnot : (i + 1) ∉ L := by
                intro hcon
                have := hmax _ hcon
                omega
              rw [Multiset.count_eq_zero]
              intro hcon
              exact hnot (Multiset.mem_of_mem_erase hcon)
            rw [Multiset.count_add] at h1
            omega
          refine ⟨i ::ₘ A, B, ZRep.add hA hAi hAsucc hAc hi2, hB, ?_⟩
          rw [Multiset.cons_add, hAB, Multiset.cons_erase himem]
        · have hBc : B.count (i - 1) = 0 := by
            have h2 : (A + B).count (i - 1) = (L.erase i).count (i - 1) := by rw [hAB]
            rw [Multiset.count_add] at h2
            rw [Multiset.count_erase_of_ne (by omega : i - 1 ≠ i)] at h2
            have hle' : L.count (i - 1) ≤ 1 := by
              rcases Nat.eq_or_lt_of_le (hL.2.1 (i - 1)) with heq | hlt
              · by_contra hcon
                have h3 := hL.2.2 (i - 1) heq
                rw [show i = (i - 1) + 1 by omega] at hc1
                omega
              · omega
            omega
          have hBi : B.count i = 0 := by
            have h1 : (L.erase i).count i = 0 := by
              rw [Multiset.count_erase_self]; omega
            have h2 : (A + B).count i = 0 := by rw [hAB]; exact h1
            rw [Multiset.count_add] at h2
            omega
          have hBsucc : B.count (i + 1) = 0 := by
            have h1 : (A + B).count (i + 1) = 0 := by
              rw [hAB]
              have hnot : (i + 1) ∉ L := by
                intro hcon
                have := hmax _ hcon
                omega
              rw [Multiset.count_eq_zero]
              intro hcon
              exact hnot (Multiset.mem_of_mem_erase hcon)
            rw [Multiset.count_add] at h1
            omega
          refine ⟨A, i ::ₘ B, hA, ZRep.add hB hBi hBsucc hBc hi2, ?_⟩
          rw [Multiset.add_cons, hAB, Multiset.cons_erase himem]
      · have hc2 : L.count i = 2 := by
          have hle := hL.2.1 i
          have hpos : 0 < L.count i := Multiset.count_pos.mpr himem
          omega
        have hpredL : L.count (i - 1) = 0 := (hL.2.2 i hc2).2
        have hsuccL : L.count (i + 1) = 0 := (hL.2.2 i hc2).1
        have hL' : Admissible ((L.erase i).erase i) := admissible_erase_erase hL i
        have hsumlt : ((L.erase i).erase i).sum < n := by
          rw [← hn]
          have h1 : ((L.erase i).erase i).sum < (L.erase i).sum := by
            apply sum_erase_lt
            · apply Multiset.count_pos.mp
              rw [Multiset.count_erase_self]; omega
            · omega
          exact lt_trans h1 (sum_erase_lt himem hipos)
        obtain ⟨A, B, hA, hB, hAB⟩ := ih _ hsumlt _ rfl hL'
        have h2i : ∀ j, ((L.erase i).erase i).count j = (A + B).count j := by
          intro j; rw [hAB]
        have hAi : A.count i = 0 := by
          have h1 : ((L.erase i).erase i).count i = 0 := by
            rw [Multiset.count_erase_self, Multiset.count_erase_self]; omega
          rw [h2i] at h1; rw [Multiset.count_add] at h1; omega
        have hBi : B.count i = 0 := by
          have h1 : ((L.erase i).erase i).count i = 0 := by
            rw [Multiset.count_erase_self, Multiset.count_erase_self]; omega
          rw [h2i] at h1; rw [Multiset.count_add] at h1; omega
        have hAsucc : A.count (i + 1) = 0 := by
          have h1 : ((L.erase i).erase i).count (i + 1) = 0 := by
            rw [Multiset.count_erase_of_ne (by omega), Multiset.count_erase_of_ne (by omega)]
            exact hsuccL
          rw [h2i] at h1; rw [Multiset.count_add] at h1; omega
        have hBsucc : B.count (i + 1) = 0 := by
          have h1 : ((L.erase i).erase i).count (i + 1) = 0 := by
            rw [Multiset.count_erase_of_ne (by omega), Multiset.count_erase_of_ne (by omega)]
            exact hsuccL
          rw [h2i] at h1; rw [Multiset.count_add] at h1; omega
        have hApred : A.count (i - 1) = 0 := by
          have h1 : ((L.erase i).erase i).count (i - 1) = 0 := by
            rw [Multiset.count_erase_of_ne (by omega), Multiset.count_erase_of_ne (by omega)]
            exact hpredL
          rw [h2i] at h1; rw [Multiset.count_add] at h1; omega
        have hBpred : B.count (i - 1) = 0 := by
          have h1 : ((L.erase i).erase i).count (i - 1) = 0 := by
            rw [Multiset.count_erase_of_ne (by omega), Multiset.count_erase_of_ne (by omega)]
            exact hpredL
          rw [h2i] at h1; rw [Multiset.count_add] at h1; omega
        refine ⟨i ::ₘ A, i ::ₘ B, ZRep.add hA hAi hAsucc hApred hi2,
          ZRep.add hB hBi hBsucc hBpred hi2, ?_⟩
        rw [Multiset.cons_add, Multiset.add_cons, hAB]
        have hmem2 : i ∈ L.erase i := by
          apply Multiset.count_pos.mp
          rw [Multiset.count_erase_self]; omega
        rw [Multiset.cons_erase hmem2, Multiset.cons_erase himem]

/-- **Structure theorem** (a formula for `hz`, asked for after Conjecture 4.3): `Hz(n)` is
exactly the set of admissible digit vectors of value `n`. -/
theorem mem_Hz_iff (n : ℕ) (L : Multiset ℕ) :
    L ∈ Hz n ↔ Admissible L ∧ (L.map fib).sum = n := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    refine ⟨Admissible_of_odot l (n - l), ?_⟩
    have hln : l ≤ n := by
      have := Finset.mem_range.mp hl
      omega
    have hv := val_odot l (n - l)
    simp only [val] at hv
    omega
  · rintro ⟨hAdm, hval⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := split_admissible L hAdm
    have hv : val A + val B = val L := by rw [← val_add, hAB]
    have hvL : val L = n := hval
    have hAzeck : (zeckendorf (val A) : Multiset ℕ) = A := ZRep.zeckendorf_val hA
    have hsub : n - val A = val B := by omega
    have hBzeck : (zeckendorf (n - val A) : Multiset ℕ) = B := by
      rw [hsub]
      exact ZRep.zeckendorf_val hB
    refine Finset.mem_image.mpr ⟨val A, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [odot, hAzeck, hBzeck, hAB]

/-! ## Counting admissible digit vectors by top position

Route for Conjecture 4.3(2) (see `.scratch/jisprove/pick-r8/involve-2019-zeckendorf-conj43.md`
§3.2–3.4): `E p n` counts admissible digit vectors of value `n` whose positions are all `≤ p`,
`B p n` additionally requires the top digit to be `≤ 1`. One proves the two recursions
`B p (n + f p) = E (p-1) (n + f p) + B (p-1) n`, `E p (n + 2 f p) = B p (n + 2 f p) + E (p-2) n`,
the range identity `E p n = hz n` for `n < f (p+1)`, the vanishing lemmas `E k (f (k+3) + r) = 0`
and `B k (f (k+2) + r) = 0`, and then the window identity `hz (f k + r) + hz (f (k+1) + r) =
hz (f (k+3) + r)`, which is Conjecture 4.3(2) after the substitution `k = n + 2`, `r = ℓ - 1`. -/

section Counting

/-- `SuppUpTo p L`: every entry of `L` is at most `p`. -/
def SuppUpTo (p : ℕ) (L : Multiset ℕ) : Prop := ∀ i ∈ L, i ≤ p

/-- `E p n`: the number of admissible digit vectors of value `n` supported on positions `≤ p`. -/
noncomputable def E (p n : ℕ) : ℕ := by
  classical
  exact ((Hz n).filter (SuppUpTo p)).card

/-- `B p n`: as `E p n`, but the top digit (position `p`) is not `2`. -/
noncomputable def B (p n : ℕ) : ℕ := by
  classical
  exact ((Hz n).filter (fun L => SuppUpTo p L ∧ L.count p ≤ 1)).card

/-- The finset underlying `E p n`. -/
noncomputable def EN (p n : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (Hz n).filter (SuppUpTo p)

lemma EN_card (p n : ℕ) : (EN p n).card = E p n := rfl

/-- Vectors of value `N` supported on `≤ p` whose top digit is `0`. -/
noncomputable def B0 (p N : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 0)

/-- Vectors of value `N` supported on `≤ p` whose top digit is `1`. -/
noncomputable def B1 (p N : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 1)

/-- Vectors of value `N` supported on `≤ p` whose top digit is `2`. -/
noncomputable def B2 (p N : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 2)

lemma val_cons (i : ℕ) (L : Multiset ℕ) : val (i ::ₘ L) = fib i + val L := by
  simp [val, Multiset.map_cons, Multiset.sum_cons]

lemma val_eq_fib_add_erase {i : ℕ} {L : Multiset ℕ} (hi : i ∈ L) :
    val L = fib i + val (L.erase i) := by
  conv_lhs => rw [← Multiset.cons_erase hi]
  rw [val_cons]

lemma fib_le_val {i : ℕ} {L : Multiset ℕ} (hi : i ∈ L) : fib i ≤ val L := by
  induction L using Multiset.induction with
  | empty => simp at hi
  | cons a s ih =>
    rw [Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · rw [val_cons]; omega
    · have h1 := ih hi
      rw [val_cons]
      omega

lemma val_of_mem_Hz {n : ℕ} {L : Multiset ℕ} (h : L ∈ Hz n) : val L = n := by
  rw [mem_Hz_iff] at h
  simpa [val] using h.2

lemma supp_of_val_lt {p : ℕ} {L : Multiset ℕ} (h : val L < fib (p + 1)) : SuppUpTo p L := by
  intro i hi
  by_contra hcon
  have h1 : fib (p + 1) ≤ fib i := fib_mono (by omega)
  have h2 := fib_le_val hi
  omega

lemma supp_of_le {p q : ℕ} {L : Multiset ℕ} (h : SuppUpTo p L) (hpq : p ≤ q) : SuppUpTo q L :=
  fun i hi => le_trans (h i hi) hpq

lemma supp_erase_self {p : ℕ} {L : Multiset ℕ} (h : SuppUpTo p L) :
    SuppUpTo p (L.erase p) := fun i hi => h i (Multiset.mem_of_mem_erase hi)

lemma supp_erase {p : ℕ} {L : Multiset ℕ} (h : SuppUpTo p L) (hc : (L.erase p).count p = 0) :
    SuppUpTo (p - 1) (L.erase p) := by
  intro i hi
  have h1 : i ≤ p := h i (Multiset.mem_of_mem_erase hi)
  have h2 : i ≠ p := by
    intro hpe
    subst hpe
    exact absurd hi (Multiset.count_eq_zero.mp hc)
  omega

lemma admissible_of_mem_Hz {n : ℕ} {L : Multiset ℕ} (h : L ∈ Hz n) : Admissible L :=
  ((mem_Hz_iff n L).mp h).1

/-- Adjoining a fresh digit `i` (as a `1`) to an admissible vector: no neighbour may carry a `2`. -/
lemma admissible_cons {L : Multiset ℕ} (h : Admissible L) {i : ℕ} (h2 : 2 ≤ i)
    (hi : L.count i = 0) (hsucc : L.count (i + 1) ≤ 1) (hpred : L.count (i - 1) ≤ 1) :
    Admissible (i ::ₘ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [Multiset.mem_cons] at hj
    rcases hj with rfl | hj
    · exact h2
    · exact h.1 j hj
  · intro j
    by_cases hji : j = i
    · subst hji
      rw [Multiset.count_cons_self, hi]
      omega
    · rw [Multiset.count_cons_of_ne hji]
      exact h.2.1 j
  · intro j hj
    by_cases hji : j = i
    · subst hji
      rw [Multiset.count_cons_self] at hj
      omega
    rw [Multiset.count_cons_of_ne hji] at hj
    have hz := h.2.2 j hj
    constructor
    · by_cases hs : j + 1 = i
      · exfalso
        have hje : j = i - 1 := by omega
        rw [hje] at hj
        omega
      · rw [Multiset.count_cons_of_ne hs]
        exact hz.1
    · by_cases hp : j - 1 = i
      · exfalso
        have hje : j = i + 1 := by omega
        rw [hje] at hj
        omega
      · rw [Multiset.count_cons_of_ne hp]
        exact hz.2

/-- Adjoining a second copy of `i` to a vector already containing exactly one `i`, with both
neighbours empty. -/
lemma admissible_cons_one {L : Multiset ℕ} (h : Admissible L) {i : ℕ} (h2 : 2 ≤ i)
    (hi : L.count i = 1) (hsucc : L.count (i + 1) = 0) (hpred : L.count (i - 1) = 0) :
    Admissible (i ::ₘ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [Multiset.mem_cons] at hj
    rcases hj with rfl | hj
    · exact h2
    · exact h.1 j hj
  · intro j
    by_cases hji : j = i
    · subst j
      rw [Multiset.count_cons_self, hi]
    · rw [Multiset.count_cons_of_ne hji]
      exact h.2.1 j
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [Multiset.count_cons_self] at hj
      constructor
      · rw [Multiset.count_cons_of_ne (show i + 1 ≠ i by omega), hsucc]
      · rw [Multiset.count_cons_of_ne (show i - 1 ≠ i by omega), hpred]
    rw [Multiset.count_cons_of_ne hji] at hj
    have hz := h.2.2 j hj
    constructor
    · by_cases hs : j + 1 = i
      · exfalso
        have : j = i - 1 := by omega
        rw [this] at hj
        omega
      · rw [Multiset.count_cons_of_ne (show j + 1 ≠ i from hs)]
        exact hz.1
    · by_cases hp : j - 1 = i
      · exfalso
        have : j = i + 1 := by omega
        rw [this] at hj
        omega
      · rw [Multiset.count_cons_of_ne (show j - 1 ≠ i from hp)]
        exact hz.2

/-- Adjoining two copies of a fresh digit `i`. -/
lemma admissible_cons_two {L : Multiset ℕ} (h : Admissible L) {i : ℕ} (h2 : 2 ≤ i)
    (hi : L.count i = 0) (hsucc : L.count (i + 1) = 0) (hpred : L.count (i - 1) = 0) :
    Admissible (i ::ₘ i ::ₘ L) := by
  have h1 : Admissible (i ::ₘ L) := admissible_cons h h2 hi (by omega) (by omega)
  have hci : (i ::ₘ L).count i = 1 := by
    rw [Multiset.count_cons_self, hi]
  have hcs : (i ::ₘ L).count (i + 1) = 0 := by
    rw [Multiset.count_cons_of_ne (show i + 1 ≠ i by omega), hsucc]
  have hcp : (i ::ₘ L).count (i - 1) = 0 := by
    rw [Multiset.count_cons_of_ne (show i - 1 ≠ i by omega), hpred]
  exact admissible_cons_one h1 h2 hci hcs hcp

/-- **Range identity.** `E p n = hz n` for `n < fib (p+1)`. -/
lemma E_of_lt (p n : ℕ) (h : n < fib (p + 1)) : E p n = hz n := by
  classical
  unfold E hz
  congr 1
  apply Finset.filter_true_of_mem
  intro L hL
  apply supp_of_val_lt
  rw [val_of_mem_Hz hL]
  exact h

/-- **Range identity for `B`.** `B p n = hz n` for `n < fib (p+1)`. -/
lemma B_of_lt (p n : ℕ) (h : n < fib (p + 1)) : B p n = hz n := by
  classical
  unfold B hz
  congr 1
  apply Finset.filter_true_of_mem
  intro L hL
  have hv : val L = n := val_of_mem_Hz hL
  have hsupp : SuppUpTo p L := by
    apply supp_of_val_lt; rw [hv]; exact h
  refine ⟨hsupp, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : p ∈ L := Multiset.count_pos.mp (by omega)
  have hadm : 2 ≤ p := (admissible_of_mem_Hz hL).1 p hmem
  have h2 : 2 * fib p ≤ val L := by
    have h3 : fib p ≤ val (L.erase p) := fib_le_val (Multiset.count_pos.mp (by
      rw [Multiset.count_erase_self]; omega))
    have h4 := val_eq_fib_add_erase hmem
    have h5 := fib_le_val hmem
    have : val L = fib p + val (L.erase p) := h4
    omega
  rw [hv] at h2
  have hfp : fib (p + 1) ≤ 2 * fib p := by
    have h6 : fib (p + 1) = fib p + fib (p - 1) := by
      have h7 := fib_add_two (n := p - 1)
      rw [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h7
      omega
    have h8 : fib (p - 1) ≤ fib p := fib_mono (by omega)
    omega
  omega

/-! #### Splitting `B` and `E` by the top digit -/

lemma B_eq (p N : ℕ) : B p N = (B0 p N).card + (B1 p N).card := by
  classical
  unfold B B0 B1
  have h : (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p ≤ 1)
      = (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 0) ∪
        (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 1) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hZ, hS, hc⟩
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (L.count p)) with h0 | h1
      · exact Or.inl ⟨hZ, hS, h0.symm⟩
      · exact Or.inr ⟨hZ, hS, by omega⟩
    · rintro (⟨hZ, hS, h0⟩ | ⟨hZ, hS, h1⟩)
      · exact ⟨hZ, hS, by omega⟩
      · exact ⟨hZ, hS, by omega⟩
  have hd : Disjoint ((Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 0))
      ((Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 1)) := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [h, Finset.card_union_of_disjoint hd]

lemma E_eq (p N : ℕ) : E p N = B p N + (B2 p N).card := by
  classical
  have hsub : (Hz N).filter (SuppUpTo p)
      = (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p ≤ 1)
        ∪ (Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 2) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hZ, hS⟩
      have hc : L.count p ≤ 2 := (admissible_of_mem_Hz hZ).2.1 p
      rcases Nat.lt_or_ge (L.count p) 2 with h | h
      · exact Or.inl ⟨hZ, hS, by omega⟩
      · exact Or.inr ⟨hZ, hS, by omega⟩
    · rintro (⟨hZ, hS, _⟩ | ⟨hZ, hS, _⟩)
      · exact ⟨hZ, hS⟩
      · exact ⟨hZ, hS⟩
  have hd : Disjoint ((Hz N).filter (fun L => SuppUpTo p L ∧ L.count p ≤ 1))
      ((Hz N).filter (fun L => SuppUpTo p L ∧ L.count p = 2)) := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  unfold E B B2
  rw [hsub, Finset.card_union_of_disjoint hd]

/-- Vectors with top digit `2` have value at least `2 * fib p`. -/
lemma B2_eq_zero (p N : ℕ) (h : N < 2 * fib p) : (B2 p N).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨L, hL⟩
  simp only [B2, Finset.mem_filter] at hL
  obtain ⟨hHz, hS, hc⟩ := hL
  have hv := val_of_mem_Hz hHz
  have hmem : p ∈ L := Multiset.count_pos.mp (by omega)
  have h2 : 2 * fib p ≤ val L := by
    have h3 : fib p ≤ val (L.erase p) := fib_le_val (Multiset.count_pos.mp (by
      rw [Multiset.count_erase_self]; omega))
    have h4 := val_eq_fib_add_erase hmem
    have h5 := fib_le_val hmem
    omega
  omega

/-! #### Recursions -/

/-- Restricting from `≤ p` to `≤ p-1` is the identity on vectors with no `p`. -/
lemma filter_supp_pred {p N : ℕ} {L : Multiset ℕ} (_hL : L ∈ Hz N) (hS : SuppUpTo p L)
    (hc : L.count p = 0) : SuppUpTo (p - 1) L := by
  intro i hi
  have h1 : i ≤ p := hS i hi
  have h2 : i ≠ p := by
    intro hpe
    subst hpe
    exact absurd (Multiset.count_pos.mpr hi) (by omega)
  omega

/-- `B0 p N` is `E (p-1) N` when `N` is large enough that a support-`≤p` vector can't use `p`
trivially — in fact `B0 p N` and `E (p-1) N` coincide whenever `p ≥ 2`. -/
lemma B0_eq_E (p N : ℕ) (hp : 2 ≤ p) : (B0 p N).card = E (p - 1) N := by
  classical
  unfold B0 E
  congr 1
  ext L
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hZ, hS, hc⟩
    exact ⟨hZ, filter_supp_pred hZ hS hc⟩
  · rintro ⟨hZ, hS⟩
    have hle : SuppUpTo p L := supp_of_le hS (by omega)
    refine ⟨hZ, hle, ?_⟩
    by_contra hcon
    have hmem : p ∈ L := Multiset.count_pos.mp (by omega)
    have := hS p hmem
    omega

/-- Vectors of value `n` supported on `≤ p-1` whose digit `p-1` is at most `1`. -/
noncomputable def Ene (p n : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (Hz n).filter (fun L => SuppUpTo (p - 1) L ∧ L.count (p - 1) ≤ 1)

lemma Ene_eq_B (p n : ℕ) (_hp : 2 ≤ p) : (Ene p n).card = B (p - 1) n := by
  classical
  unfold Ene B
  congr 1

/-- A vector of value `n + fib p` with top digit exactly `1` at `p` is `p ::ₘ L'` where `L'` has
value `n`, support `≤ p - 1`, and neighbours of `p` (in `L'`) carry no `2`. -/
lemma B1_image (p n : ℕ) (hp : 2 ≤ p) :
    B1 p (n + fib p) = (Ene p n).image (fun L => p ::ₘ L) := by
  classical
  ext M
  rw [show Ene p n = (Hz n).filter (fun L => SuppUpTo (p - 1) L ∧ L.count (p - 1) ≤ 1)
      from rfl]
  simp only [B1, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hZ, hS, hc⟩
    have hvalM : val M = n + fib p := val_of_mem_Hz hZ
    have hadm := admissible_of_mem_Hz hZ
    have hmem : p ∈ M := Multiset.count_pos.mp (by omega)
    have h4 : val M = fib p + val (M.erase p) := val_eq_fib_add_erase hmem
    have hvalM' : (M.map fib).sum = n + fib p := hvalM
    have h4' : (M.map fib).sum = fib p + ((M.erase p).map fib).sum := h4
    have hval_erase : val (M.erase p) = n := by
      show ((M.erase p).map fib).sum = n
      omega
    have hcnt1 : M.count p = 1 := hc
    refine ⟨M.erase p, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [mem_Hz_iff]
        exact ⟨admissible_erase hadm p, by simpa [val] using hval_erase⟩
      · apply supp_erase hS
        rw [Multiset.count_erase_self]; omega
      · -- `M` has a `1` at `p`, so admissibility forbids a `2` at `p-1`
        have hcount : (M.erase p).count (p - 1) = M.count (p - 1) :=
          Multiset.count_erase_of_ne (show p - 1 ≠ p by omega) M
        rw [hcount]
        rcases Nat.lt_or_ge (M.count (p - 1)) 2 with h | h
        · omega
        · have h2e : M.count (p - 1) = 2 := by
            have := hadm.2.1 (p - 1); omega
          have hz := (hadm.2.2 (p - 1) h2e).1
          rw [show p - 1 + 1 = p by omega] at hz
          omega
    · rw [Multiset.cons_erase hmem]
  · rintro ⟨L, ⟨hZ, hS, hc⟩, rfl⟩
    have hvalL : val L = n := val_of_mem_Hz hZ
    have hadm := admissible_of_mem_Hz hZ
    have hpL : p ∉ L := fun hmem => by
      have := hS p hmem; omega
    have hcnt : L.count p = 0 := Multiset.count_eq_zero.mpr hpL
    have hne2 : L.count (p + 1) = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hmem
      have := hS (p + 1) hmem
      omega
    have hne1 : L.count (p - 1) ≤ 1 := hc
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_Hz_iff]
      refine ⟨admissible_cons hadm (by omega) hcnt (by omega) (by omega), ?_⟩
      have hv : ((p ::ₘ L).map fib).sum = fib p + (L.map fib).sum := by
        simp
      have hvL : (L.map fib).sum = n := hvalL
      show ((p ::ₘ L).map fib).sum = n + fib p
      omega
    · intro i hi
      rw [Multiset.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_rfl
      · have h := hS i hi; omega
    · rw [Multiset.count_cons_self, hcnt]

/-- **Recursion for `B`.** `B p (n + fib p) = E (p-1) (n + fib p) + B (p-1) n`. -/
theorem B_rec (p n : ℕ) (hp : 2 ≤ p) :
    B p (n + fib p) = E (p - 1) (n + fib p) + B (p - 1) n := by
  classical
  rw [B_eq, B0_eq_E p _ hp, B1_image p n hp,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h), Ene_eq_B p n hp]


/-- A vector with top digit `2` at `p` and value `N = n + 2 * fib p` (with `n < fib (p+1)`) is
`p ::ₘ p ::ₘ L'` with `L' ∈ Hz n` and support `≤ p - 2`. -/
lemma B2_image (p n : ℕ) (hp : 2 ≤ p) :
    B2 p (n + 2 * fib p) = (EN (p - 2) n).image (fun L => p ::ₘ p ::ₘ L) := by
  classical
  ext M
  constructor
  · rintro hM
    simp only [B2, Finset.mem_filter] at hM
    obtain ⟨hZ, hS, hc⟩ := hM
    have hvM : val M = n + 2 * fib p := val_of_mem_Hz hZ
    have hadm := admissible_of_mem_Hz hZ
    have hmem1 : p ∈ M := Multiset.count_pos.mp (by omega)
    have hM1 : M.count p = 2 := hc
    -- erase one `p`, then another
    have hmem2 : p ∈ M.erase p := by
      apply Multiset.count_pos.mp
      rw [Multiset.count_erase_self]; omega
    have herase2 : M.erase p = p ::ₘ (M.erase p).erase p := (Multiset.cons_erase hmem2).symm
    have hval_dec : val M = fib p + val (M.erase p) := val_eq_fib_add_erase hmem1
    have hval_dec2 : val (M.erase p) = fib p + val ((M.erase p).erase p) :=
      val_eq_fib_add_erase hmem2
    have hval2 : val ((M.erase p).erase p) = n := by
      have hvM' : (M.map fib).sum = n + 2 * fib p := hvM
      have e1 : (M.map fib).sum = fib p + ((M.erase p).map fib).sum := hval_dec
      have e2 : ((M.erase p).map fib).sum = fib p + (((M.erase p).erase p).map fib).sum :=
        hval_dec2
      show (((M.erase p).erase p).map fib).sum = n
      omega
    have hadm' : Admissible ((M.erase p).erase p) :=
      admissible_erase (admissible_erase hadm p) p
    have hsupp' : SuppUpTo (p - 2) ((M.erase p).erase p) := by
      intro i hi
      have h1 : i ≤ p := hS i (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi))
      have h2 : i ≠ p := by
        intro hpe
        rw [hpe] at hi
        have hp1 : 0 < ((M.erase p).erase p).count p := Multiset.count_pos.mpr hi
        rw [Multiset.count_erase_self, Multiset.count_erase_self] at hp1
        omega
      have h3 : i ≠ p - 1 := by
        intro hpe
        rw [hpe] at hi
        have hzi := (hadm.2.2 p hM1).2
        have hpos : 0 < ((M.erase p).erase p).count (p - 1) := Multiset.count_pos.mpr hi
        rw [Multiset.count_erase_of_ne (show p - 1 ≠ p by omega),
          Multiset.count_erase_of_ne (show p - 1 ≠ p by omega)] at hpos
        omega
      omega
    refine Finset.mem_image.mpr ⟨(M.erase p).erase p, ?_, ?_⟩
    · simp only [EN, Finset.mem_filter]
      exact ⟨(mem_Hz_iff n _).mpr ⟨hadm', by simpa [val] using hval2⟩, hsupp'⟩
    · -- reassemble: p ::ₘ p ::ₘ (M.erase p).erase p = M
      rw [← herase2, Multiset.cons_erase hmem1]
  · intro hM
    obtain ⟨L, hL, hLM⟩ := Finset.mem_image.mp hM
    rw [← hLM]
    clear hLM
    obtain ⟨hZ, hS⟩ := Finset.mem_filter.mp hL
    have hvalL : val L = n := val_of_mem_Hz hZ
    have hadm := admissible_of_mem_Hz hZ
    -- support of L is ≤ p-2, so `p` and `p-1` are absent from L
    have hpL : p ∉ L := fun hmem => by
      have := hS p hmem; omega
    have hpredL : p - 1 ∉ L := fun hmem => by
      have := hS (p - 1) hmem; omega
    have hcntp : L.count p = 0 := Multiset.count_eq_zero.mpr hpL
    have hcntpred : L.count (p - 1) = 0 := Multiset.count_eq_zero.mpr hpredL
    have hsuccL : L.count (p + 1) = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hmem
      have := hS (p + 1) hmem
      omega
    have hcons : Admissible (p ::ₘ p ::ₘ L) :=
      admissible_cons_two hadm (by omega) hcntp hsuccL hcntpred
    simp only [B2, Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_Hz_iff]
      refine ⟨hcons, ?_⟩
      have hv2 : ((p ::ₘ p ::ₘ L).map fib).sum = fib p + (fib p + (L.map fib).sum) := by simp
      have hvL : (L.map fib).sum = n := hvalL
      show ((p ::ₘ p ::ₘ L).map fib).sum = n + 2 * fib p
      omega
    · intro i hi
      rcases Multiset.mem_cons.mp hi with h1 | h1
      · subst h1; exact le_rfl
      rcases Multiset.mem_cons.mp h1 with h2 | h2
      · subst h2; exact le_rfl
      · have := hS i h2; omega
    · rw [Multiset.count_cons_self, Multiset.count_cons_self, hcntp]

/-- **Recursion for `E`.** -/
theorem E_rec (p n : ℕ) (hp : 2 ≤ p) :
    E p (n + 2 * fib p) = B p (n + 2 * fib p) + E (p - 2) n := by
  classical
  rw [E_eq, B2_image p n hp, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  rw [EN_card]

/-! #### Value bounds -/

lemma sum_erase_of_count_zero {L : Multiset ℕ} {i : ℕ} (h : L.count i = 0) :
    (L.map fib).sum = ((L.erase i).map fib).sum := by
  have hpL : i ∉ L := Multiset.count_eq_zero.mp h
  rw [Multiset.erase_of_notMem hpL]

lemma sum_erase_of_count_one {L : Multiset ℕ} {i : ℕ} (h : L.count i = 1) :
    (L.map fib).sum = fib i + ((L.erase i).map fib).sum := by
  have hmem : i ∈ L := Multiset.count_pos.mp (by omega)
  conv_lhs => rw [← Multiset.cons_erase hmem]
  simp [Multiset.map_cons, Multiset.sum_cons]

lemma sum_erase_of_count_two {L : Multiset ℕ} {i : ℕ} (h : L.count i = 2) :
    (L.map fib).sum = fib i + (fib i + (((L.erase i).erase i).map fib).sum) := by
  have hmem1 : i ∈ L := Multiset.count_pos.mp (by omega)
  have hmem2 : i ∈ L.erase i := by
    apply Multiset.count_pos.mp; rw [Multiset.count_erase_self]; omega
  conv_lhs => rw [← Multiset.cons_erase hmem1]
  conv_lhs => rw [← Multiset.cons_erase hmem2]
  simp [Multiset.map_cons, Multiset.sum_cons]

/-- With count `p = 2` and admissibility, `(L.erase p).erase p` is supported on `≤ p - 2`. -/
lemma supp_erase_two {p : ℕ} {L : Multiset ℕ} (hL : Admissible L) (hS : SuppUpTo p L)
    (hc : L.count p = 2) : SuppUpTo (p - 2) ((L.erase p).erase p) := by
  intro i hi
  have h1 : i ≤ p := hS i (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi))
  have h2 : i ≠ p := by
    intro hpe
    rw [hpe] at hi
    have hp1 : 0 < ((L.erase p).erase p).count p := Multiset.count_pos.mpr hi
    rw [Multiset.count_erase_self, Multiset.count_erase_self] at hp1
    omega
  have h3 : i ≠ p - 1 := by
    intro hpe
    have hmem : p - 1 ∈ (L.erase p).erase p := by rwa [hpe] at hi
    have hmem' : p - 1 ∈ L := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hmem)
    have hpos : 0 < L.count (p - 1) := Multiset.count_pos.mpr hmem'
    have hz := (hL.2.2 p hc).2
    omega
  omega

/-- **Value bound for `E`.** An admissible vector supported on `≤ p` has value at most
`2 * fib (p + 1) - 2`. -/
theorem sum_le_of_supp : ∀ p (L : Multiset ℕ), Admissible L → SuppUpTo p L →
    (L.map fib).sum + 2 ≤ 2 * fib (p + 1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro L hL hS
    rcases Nat.lt_or_ge p 2 with hp | hp
    · have hEmpty : L = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
        have h1 : 2 ≤ i := hL.1 i hi
        have h2 : i ≤ p := hS i hi
        omega
      subst hEmpty
      simp
      have := fib_pos (n := p + 1)
      omega
    · have hp2 : 2 ≤ p := hp
      have hp3 : 2 ≤ p := hp2
      have hbound := hL.2.1 p
      rcases Nat.lt_or_ge (L.count p) 2 with hlt | hge
      · -- count p ≤ 1
        have hcnt : L.count p ≤ 1 := by omega
        have hSupp' : SuppUpTo (p - 1) (L.erase p) := by
          intro i hi
          have h1 : i ≤ p := hS i (Multiset.mem_of_mem_erase hi)
          have h2 : i ≠ p := by
            intro hpe
            rw [hpe] at hi
            have := Multiset.count_pos.mpr hi
            rw [Multiset.count_erase_self] at this
            omega
          omega
        have hadm' : Admissible (L.erase p) := admissible_erase hL p
        have hIH := ih (p - 1) (by omega) (L.erase p) hadm' hSupp'
        have hstep : (p - 1) + 1 = p := by omega
        rw [hstep] at hIH
        have hIH' : ((L.erase p).map fib).sum + 2 ≤ 2 * fib p := hIH
        have hfib : fib p ≤ 2 * fib (p - 1) := by
          have h1 : fib p = fib (p - 1) + fib (p - 2) := by
            have := fib_add_two (n := p - 2)
            rw [show p - 2 + 2 = p by omega, show p - 2 + 1 = p - 1 by omega] at this
            omega
          have h2 : fib (p - 2) ≤ fib (p - 1) := fib_mono (by omega)
          omega
        have hfin : fib (p + 1) = fib p + fib (p - 1) := by
          have := fib_add_two (n := p - 1)
          rw [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at this
          omega
        rcases Nat.eq_or_lt_of_le (Nat.zero_le (L.count p)) with h0 | h1
        · rw [sum_erase_of_count_zero h0.symm]
          omega
        · have h1' : L.count p = 1 := by omega
          rw [sum_erase_of_count_one h1']
          omega
      · -- count p = 2
        have hc2 : L.count p = 2 := by omega
        have hadm2 : Admissible ((L.erase p).erase p) := admissible_erase_erase hL p
        have hSupp2 : SuppUpTo (p - 2) ((L.erase p).erase p) := supp_erase_two hL hS hc2
        have hIH := ih (p - 2) (by omega) ((L.erase p).erase p) hadm2 hSupp2
        have hstep : (p - 2) + 1 = p - 1 := by omega
        rw [hstep] at hIH
        rw [sum_erase_of_count_two hc2]
        have hIH' : ((((L.erase p).erase p)).map fib).sum + 2 ≤ 2 * fib (p - 1) := hIH
        have hfib : fib (p + 1) = fib p + fib (p - 1) := by
          have := fib_add_two (n := p - 1)
          rw [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at this
          omega
        have hfib2 : fib p ≤ fib (p + 1) := fib_mono (by omega)
        omega

/-- **Value bound for `B`.** An admissible vector supported on `≤ p` with top digit at most `1`
has value at most `fib (p + 2) - 2`. -/
theorem sum_le_of_supp_B : ∀ p (L : Multiset ℕ), Admissible L → SuppUpTo p L →
    L.count p ≤ 1 → 2 ≤ p → (L.map fib).sum + 2 ≤ fib (p + 2) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro L hL hS hc hp
    have hp2 : 2 ≤ p := hp
    have hfin2 : fib (p + 2) = fib (p + 1) + fib p := by
      have := fib_add_two (n := p)
      omega
    rcases Nat.eq_or_lt_of_le (Nat.zero_le (L.count p)) with h0 | h1
    · -- top digit 0: support is ≤ p-1
      have hSupp' : SuppUpTo (p - 1) L := by
        intro i hi
        have h1 : i ≤ p := hS i hi
        have h2 : i ≠ p := by
          intro hpe
          rw [hpe] at hi
          have := Multiset.count_pos.mpr hi
          omega
        omega
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · -- p = 2: support ≤ 1 forces L = 0
        have hEmpty : L = 0 := by
          by_contra hne
          obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
          have h1 : 2 ≤ i := hL.1 i hi
          have h2 : i ≤ p - 1 := hSupp' i hi
          omega
        subst hEmpty
        simp only [Multiset.map_zero, Multiset.sum_zero]
        have h1 : fib 4 ≤ fib (p + 2) := fib_mono (by omega)
        have h2 : fib 4 = 3 := by decide
        omega
      · have hb := sum_le_of_supp (p - 1) L hL hSupp'
        have hstep : (p - 1) + 1 = p := by omega
        rw [hstep] at hb
        have hpm : fib p ≤ fib (p + 1) := fib_mono (by omega)
        omega
    · -- top digit 1: erase it
      have h1' : L.count p = 1 := by omega
      have hSupp' : SuppUpTo (p - 1) (L.erase p) := by
        intro i hi
        have h1 : i ≤ p := hS i (Multiset.mem_of_mem_erase hi)
        have h2 : i ≠ p := by
          intro hpe
          rw [hpe] at hi
          have := Multiset.count_pos.mpr hi
          rw [Multiset.count_erase_self] at this
          omega
        omega
      have hadm' : Admissible (L.erase p) := admissible_erase hL p
      have hc' : (L.erase p).count (p - 1) ≤ 1 := by
        rw [Multiset.count_erase_of_ne (show p - 1 ≠ p by omega)]
        rcases Nat.lt_or_ge (L.count (p - 1)) 2 with h2 | h2
        · omega
        · exfalso
          have h2' : L.count (p - 1) = 2 := by
            have := hL.2.1 (p - 1); omega
          have hz := (hL.2.2 (p - 1) h2').1
          rw [show p - 1 + 1 = p by omega] at hz
          omega
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · -- p = 2: `L = {2}`, sum = 1 ≤ fib 4 - 2 = 1
        have hsum1 : (L.map fib).sum = fib p := by
          rw [sum_erase_of_count_one h1']
          have hempty : L.erase p = 0 := by
            by_contra hne
            obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
            have h1i : 2 ≤ i := hL.1 i (Multiset.mem_of_mem_erase hi)
            have h2i : i ≤ p - 1 := hSupp' i hi
            omega
          rw [hempty]
          simp
        have hp2' : p = 2 := by omega
        subst hp2'
        have hf2 : fib 2 = 1 := by decide
        have hf4 : fib 4 = 3 := by decide
        rw [hsum1, hf2, hf4]
      · have hIH := ih (p - 1) (by omega) (L.erase p) hadm' hSupp' hc' (by omega)
        have hstep : (p - 1) + 2 = p + 1 := by omega
        rw [hstep] at hIH
        rw [sum_erase_of_count_one h1']
        omega

/-- **Vanishing of `E`.** No vector supported on `≤ k` has value `fib (k+3) + r` when `k ≥ 1` and
`r < fib (k+1)`; this covers `k ≥ 1` including the small cases. -/
theorem E_vanishes (k r : ℕ) (hr : r < fib (k + 1)) :
    E k (fib (k + 3) + r) = 0 := by
  classical
  unfold E
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨L, hL⟩
  simp only [Finset.mem_filter] at hL
  obtain ⟨hZ, hS⟩ := hL
  have hadm := admissible_of_mem_Hz hZ
  have hb : (L.map fib).sum + 2 ≤ 2 * fib (k + 1) := sum_le_of_supp k L hadm hS
  have hval : (L.map fib).sum = fib (k + 3) + r := val_of_mem_Hz hZ
  -- for `k = 0,1` the support forces `L = 0`, contradiction with value
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hEmpty : L = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 : 2 ≤ i := hadm.1 i hi
      have h2 : i ≤ k := hS i hi
      omega
    subst hEmpty
    simp only [Multiset.map_zero, Multiset.sum_zero] at hval
    have hp : 0 < fib (k + 3) := fib_pos.mpr (by omega)
    omega
  -- for `k ≥ 2`: `fib (k+3) > 2 fib (k+1) - 2`
  have hbig : fib (k + 3) > 2 * fib (k + 1) - 2 := by
    have e1 : fib (k + 3) = fib (k + 1) + fib (k + 2) := by
      have h := fib_add_two (n := k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h
      exact h
    have e2 : fib (k + 2) = fib k + fib (k + 1) := by
      have h := fib_add_two (n := k); omega
    have hkpos : 0 < fib k := fib_pos.mpr (by omega)
    omega
  omega

/-- **Vanishing of `B`.** No vector supported on `≤ k` with top digit `≤ 1` has value
`fib (k+2) + r`; in particular `B k (fib (k+2) + r) = 0`. -/
theorem B_vanishes (k r : ℕ) : B k (fib (k + 2) + r) = 0 := by
  classical
  unfold B
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨L, hL⟩
  simp only [Finset.mem_filter] at hL
  obtain ⟨hZ, hS, hc⟩ := hL
  have hval := val_of_mem_Hz hZ
  have hv' : (L.map fib).sum = fib (k + 2) + r := hval
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- support ≤ 1
    have hEmpty : L = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 : 2 ≤ i := (admissible_of_mem_Hz hZ).1 i hi
      have h2 : i ≤ k := hS i hi
      omega
    subst hEmpty
    simp only [Multiset.map_zero, Multiset.sum_zero] at hv'
    have := fib_pos (n := k + 2)
    omega
  · have hb := sum_le_of_supp_B k L (admissible_of_mem_Hz hZ) hS hc hk
    omega

/-! ### Lemma 1 (top-digit decomposition) and the window identity -/

/-- A digit vector with a `K` and value `fib K + m < 2 * fib K` has exactly one `K` and its
K-erasure has value `m`. -/
lemma Hz_top_one {K m : ℕ} {L : Multiset ℕ} (hL : L ∈ Hz (fib K + m)) (hK : 2 ≤ K)
    (hm : m < fib (K - 1)) (hc : 1 ≤ L.count K) : L.count K = 1 ∧ L.erase K ∈ Hz m := by
  have hadm := admissible_of_mem_Hz hL
  have hval : (L.map fib).sum = fib K + m := val_of_mem_Hz hL
  have hmem : K ∈ L := Multiset.count_pos.mp (by omega)
  have hsub : (L.map fib).sum = fib K + ((L.erase K).map fib).sum :=
    val_eq_fib_add_erase hmem
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have h2 : L.count K ≥ 2 := by omega
    have hmem2 : K ∈ L.erase K := by
      apply Multiset.count_pos.mp
      rw [Multiset.count_erase_self]
      omega
    have hsub2 : ((L.erase K).map fib).sum
        = fib K + (((L.erase K).erase K).map fib).sum := val_eq_fib_add_erase hmem2
    have hTeq : ((L.erase K).map fib).sum = m := by omega
    have h4 : 2 * fib K ≤ (L.map fib).sum := by
      have h6 : 0 ≤ (((L.erase K).erase K).map fib).sum := Nat.zero_le _
      omega
    have h7 : 2 * fib K ≤ fib K + m := by
      have := h4
      rw [hval] at this
      exact this
    have hmle : m < fib K := lt_of_lt_of_le hm (fib_mono (by omega))
    omega
  · rw [mem_Hz_iff]
    refine ⟨admissible_erase hadm K, ?_⟩
    show ((L.erase K).map fib).sum = m
    omega

/-- **Lemma 1.** For `2 ≤ K` and `m < fib K`: `hz (fib K + m) = hz m + E (K-1) (fib K + m)`. -/
theorem hz_split (K m : ℕ) (hK : 2 ≤ K) (hm : m < fib (K - 1)) :
    hz (fib K + m) = hz m + E (K - 1) (fib K + m) := by
  classical
  -- split `Hz` by whether `K` occurs
  have hdecomp : (Hz (fib K + m)).filter (fun L => L.count K = 0)
      ∪ (Hz (fib K + m)).filter (fun L => L.count K ≥ 1) = Hz (fib K + m) := by
    ext L
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (L.count K)) with h0 | h1
      · exact Or.inl ⟨h, h0.symm⟩
      · exact Or.inr ⟨h, by omega⟩
  have hdisj : Disjoint ((Hz (fib K + m)).filter (fun L => L.count K = 0))
      ((Hz (fib K + m)).filter (fun L => L.count K ≥ 1)) := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hcard : hz (fib K + m)
      = ((Hz (fib K + m)).filter (fun L => L.count K = 0)).card
      + ((Hz (fib K + m)).filter (fun L => L.count K ≥ 1)).card := by
    unfold hz
    conv_lhs => rw [← hdecomp]
    rw [Finset.card_union_of_disjoint hdisj]
  -- count-0 part is `E (K-1)`
  have h0part : ((Hz (fib K + m)).filter (fun L => L.count K = 0)).card = E (K - 1) (fib K + m) := by
    unfold E
    congr 1
    ext L
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hZ, hc⟩
      have hsuppK : SuppUpTo K L := by
        apply supp_of_val_lt
        rw [val_of_mem_Hz hZ]
        have hfib : fib (K + 1) = fib K + fib (K - 1) := by
          have := fib_add_two (n := K - 1)
          rw [show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at this
          omega
        omega
      refine ⟨hZ, ?_⟩
      intro i hi
      have h1 : i ≤ K := hsuppK i hi
      have h2 : i ≠ K := by
        intro hpe
        rw [hpe] at hi
        have := Multiset.count_pos.mpr hi
        omega
      omega
    · rintro ⟨hZ, hS⟩
      have hKnot : K ∉ L := fun hmem => by
        have h1 : K ≤ K - 1 := hS K hmem
        omega
      exact ⟨hZ, Multiset.count_eq_zero.mpr hKnot⟩
  -- count-≥1 part bijects with `Ene K m` (vectors supported on `≤ K-1` whose `K-1` digit is `≤ 1`)
  have h1part : ((Hz (fib K + m)).filter (fun L => L.count K ≥ 1)).card = (Ene K m).card := by
    apply Finset.card_bij (fun L _ => L.erase K)
    · rintro L hL
      simp only [Finset.mem_filter] at hL
      obtain ⟨hc1, hEr⟩ := Hz_top_one hL.1 hK hm hL.2
      have hEr' : L.erase K ∈ Hz m := hEr
      simp only [Ene, Finset.mem_filter]
      refine ⟨hEr', ?_, ?_⟩
      · -- support ≤ K-1
        intro i hi
        have hvEr : val (L.erase K) = m := val_of_mem_Hz hEr'
        have h1 : i ≤ K := supp_of_val_lt (by
          have hv : val (L.erase K) = m := hvEr
          have hfm : m < fib K := lt_of_lt_of_le hm (fib_mono (by omega))
          have hfK : fib K ≤ fib (K + 1) := fib_mono (by omega)
          omega) i hi
        have h2 : i ≠ K := by
          intro hpe
          rw [hpe] at hi
          have := Multiset.count_pos.mpr hi
          rw [Multiset.count_erase_self] at this
          omega
        omega
      · -- count (K-1) ≤ 1 in `L.erase K`
        rw [Multiset.count_erase_of_ne (show K - 1 ≠ K by omega)]
        rcases Nat.lt_or_ge (L.count (K - 1)) 2 with h2 | h2
        · omega
        · exfalso
          have h2' : L.count (K - 1) = 2 := by
            have := (admissible_of_mem_Hz hL.1).2.1 (K - 1)
            omega
          have hz := ((admissible_of_mem_Hz hL.1).2.2 (K - 1) h2').1
          rw [show K - 1 + 1 = K by omega, hc1] at hz
          omega
    · rintro L1 h1 L2 h2 heq
      simp only [Finset.mem_filter] at h1 h2
      have hc1 : L1.count K = 1 := (Hz_top_one h1.1 hK hm h1.2).1
      have hc2 : L2.count K = 1 := (Hz_top_one h2.1 hK hm h2.2).1
      have hm1 : K ∈ L1 := Multiset.count_pos.mp (by omega)
      have hm2 : K ∈ L2 := Multiset.count_pos.mp (by omega)
      rw [← Multiset.cons_erase hm1, ← Multiset.cons_erase hm2, heq]
    · rintro M hM
      simp only [Ene, Finset.mem_filter] at hM
      obtain ⟨hMZ, hMsupp, hMpred⟩ := hM
      have hMval : (M.map fib).sum = m := val_of_mem_Hz hMZ
      have hMadm := admissible_of_mem_Hz hMZ
      have hKnot : K ∉ M := fun hmem => by
        have h1 : K ≤ K - 1 := hMsupp K hmem
        omega
      have hcntK : M.count K = 0 := Multiset.count_eq_zero.mpr hKnot
      have hsucc : M.count (K + 1) ≤ 1 := by
        have h1 : K + 1 ∉ M := fun hmem => by
          have h2 : K + 1 ≤ K - 1 := hMsupp (K + 1) hmem
          omega
        rw [Multiset.count_eq_zero.mpr h1]
        omega
      have hmemK : K ::ₘ M ∈ Hz (fib K + m) := by
        rw [mem_Hz_iff]
        refine ⟨admissible_cons hMadm hK hcntK hsucc hMpred, ?_⟩
        show (Multiset.map fib (K ::ₘ M)).sum = fib K + m
        rw [Multiset.map_cons, Multiset.sum_cons, hMval]
      refine ⟨K ::ₘ M, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨hmemK, ?_⟩
        rw [Multiset.count_cons_self, hcntK]
      · rw [Multiset.erase_cons_head]
  -- rewrite the `B`-part as `hz m`
  have hBpart : (Ene K m).card = hz m := by
    rw [Ene_eq_B K m hK]
    apply B_of_lt
    exact lt_of_lt_of_le hm (fib_mono (by omega))
  rw [hcard, h0part, h1part, hBpart]
  omega

/-- **Window identity (Theorem B).** For `2 ≤ c`, `r < fib (c-1)`:
`hz (fib c + r) + hz (fib (c+1) + r) = hz (fib (c+3) + r)`. -/
theorem window (c r : ℕ) (hc : 2 ≤ c) (hr : r < fib (c - 1)) :
    hz (fib c + r) + hz (fib (c + 1) + r) = hz (fib (c + 3) + r) := by
  classical
  have hrc : r < fib (c - 1) := hr
  set N := fib (c + 3) + r with hN
  -- Lemma 1 at the three arguments
  have h1 : hz (fib c + r) = hz r + E (c - 1) (fib c + r) := hz_split c r hc hrc
  have h2 : hz (fib (c + 1) + r) = hz r + E c (fib (c + 1) + r) :=
    hz_split (c + 1) r (by omega) (by rw [show (c+1)-1 = c by omega]; exact lt_of_lt_of_le hr (fib_mono (by omega)))
  have h3 : hz N = hz r + E (c + 2) N :=
    hz_split (c + 3) r (by omega) (by
      rw [show (c+3)-1 = c+2 by omega]
      exact lt_of_lt_of_le hr (fib_mono (by omega)))
  -- fib identities
  have hfib3 : fib (c + 3) = fib (c + 2) + fib (c + 1) := by
    have h := fib_add_two (n := c + 1)
    rw [show c + 1 + 2 = c + 3 by omega, show c + 1 + 1 = c + 2 by omega] at h
    omega
  have hfib2 : fib (c + 2) = fib c + fib (c + 1) := by
    have h := fib_add_two (n := c)
    omega
  -- `N < 2 * fib (c+2)`, so `E (c+2) N = B (c+2) N`
  have hNlt : N < 2 * fib (c + 2) := by
    have hc1 : fib (c + 1) < fib (c + 2) := by
      exact fib_lt_fib_succ (n := c + 1) (by omega)
    have hr2 : r < fib c := lt_of_lt_of_le hr (fib_mono (by omega))
    rw [hN, hfib3, hfib2]
    omega
  have hEB : E (c + 2) N = B (c + 2) N := by
    rw [E_eq, B2_eq_zero _ _ hNlt]
    omega
  -- chain of recurrences
  have hBrec2 : B (c + 2) N = E (c + 1) N + B (c + 1) (fib (c + 1) + r) := by
    have h := B_rec (c + 2) (fib (c + 1) + r) (by omega)
    rw [show fib (c + 1) + r + fib (c + 2) = N by rw [hN, hfib3]; omega] at h
    exact h
  have hErec1 : E (c + 1) N = B (c + 1) N + E (c - 1) (fib c + r) := by
    have h := E_rec (c + 1) (fib c + r) (by omega)
    rw [show fib c + r + 2 * fib (c + 1) = N by
      rw [hN, hfib3, hfib2]; omega] at h
    rw [show (c + 1) - 2 = c - 1 by omega] at h
    exact h
  have hBrec1 : B (c + 1) N = E c N + B c (fib (c + 2) + r) := by
    have h := B_rec (c + 1) (fib (c + 2) + r) (by omega)
    rw [show fib (c + 2) + r + fib (c + 1) = N by rw [hN, hfib3]; omega] at h
    exact h
  have hBrec0 : B (c + 1) (fib (c + 1) + r) = E c (fib (c + 1) + r) + B c r := by
    have h := B_rec (c + 1) r (by omega)
    rw [show r + fib (c + 1) = fib (c + 1) + r by omega] at h
    exact h
  -- vanishing
  have hEv : E c N = 0 := by
    have h := E_vanishes c r (lt_of_lt_of_le hr (fib_mono (by omega)))
    have hN' : fib (c + 3) + r = N := hN.symm
    rw [hN'] at h
    exact h
  have hBv : B c (fib (c + 2) + r) = 0 := B_vanishes c r
  have hBr : B c r = hz r := by
    apply B_of_lt
    exact lt_of_lt_of_le hr (fib_mono (by omega))
  -- assemble
  have key : E (c + 2) N = E (c - 1) (fib c + r) + E c (fib (c + 1) + r) + hz r := by
    rw [hEB, hBrec2, hErec1, hBrec1, hBrec0, hEv, hBv, hBr]
    ring
  rw [h1, h2, h3, key]
  ring

/-- `E p n` vanishes above its maximum value `2 * fib (p+1) - 2`. -/
theorem E_zero_high (p n : ℕ) (h : 2 * fib (p + 1) < n + 2) : E p n = 0 := by
  classical
  unfold E
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨L, hL⟩
  simp only [Finset.mem_filter] at hL
  obtain ⟨hZ, hS⟩ := hL
  have hval : (L.map fib).sum = n := val_of_mem_Hz hZ
  have hb := sum_le_of_supp p L (admissible_of_mem_Hz hZ) hS
  omega

/-- `B p n` vanishes above its maximum value `fib (p+2) - 2`. -/
theorem B_zero_high (p n : ℕ) (hp : 2 ≤ p) (h : fib (p + 2) < n + 2) : B p n = 0 := by
  classical
  unfold B
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨L, hL⟩
  simp only [Finset.mem_filter] at hL
  obtain ⟨hZ, hS, hc⟩ := hL
  have hval : (L.map fib).sum = n := val_of_mem_Hz hZ
  have hb := sum_le_of_supp_B p L (admissible_of_mem_Hz hZ) hS hc hp
  omega

/-! ### Conjecture 4.3(1): the top-digit split of `hz (fib (m+1) - 1)` -/

/-- **Lemma S.** For `m ≥ 5`, splitting `fib (m+1) - 1 = fib m + (fib (m-1) - 1)` by the top
digit `m` leaves only two nonzero branches: digit `1` (giving `hz (fib (m-1) - 1)`) and digit
`0` followed by `2` at `m-1` (giving `E (m-3) (fib (m-2) - 1)`). -/
theorem hz_fib_sub_one_three (m : ℕ) (hm : 5 ≤ m) :
    hz (fib (m + 1) - 1) = hz (fib (m - 1) - 1) + E (m - 3) (fib (m - 2) - 1) := by
  classical
  set N := fib (m + 1) - 1 with hN
  have hm2 : 2 ≤ m := by omega
  have hm1 : 2 ≤ m - 1 := by omega
  have hfm : fib m = fib (m - 1) + fib (m - 2) := by
    have h := fib_add_two (n := m - 2)
    rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h
    omega
  have hNdef : N = fib m + fib (m - 1) - 1 := by
    rw [hN]
    have h := fib_add_two (n := m - 1)
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h
    omega
  have hposm : 0 < fib m := fib_pos.mpr (by omega)
  have hposm1 : 0 < fib (m - 1) := fib_pos.mpr (by omega)
  have hposm2 : 0 < fib (m - 2) := fib_pos.mpr (by omega)
  have hE : E m N = hz N := by
    apply E_of_lt
    rw [hN]
    omega
  have hB2m : (B2 m N).card = 0 := by
    apply B2_eq_zero
    rw [hNdef]
    omega
  have hB0m : (B0 m N).card = E (m - 1) N := B0_eq_E m N hm2
  have hB1m : (B1 m N).card = B (m - 1) (fib (m - 1) - 1) := by
    have hNshape : N = (fib (m - 1) - 1) + fib m := by rw [hNdef]; omega
    rw [hNshape, B1_image m (fib (m - 1) - 1) hm2,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Ene_eq_B m (fib (m - 1) - 1) hm2]
  have hBm1_eq : B (m - 1) (fib (m - 1) - 1) = hz (fib (m - 1) - 1) := by
    apply B_of_lt
    rw [show m - 1 + 1 = m by omega]
    omega
  have hBm1_0 : B (m - 1) N = 0 := by
    have hB0 : (B0 (m - 1) N).card = E (m - 2) N := B0_eq_E (m - 1) N hm1
    have hE0 : E (m - 2) N = 0 := by
      apply E_zero_high
      rw [hNdef, show m - 2 + 1 = m - 1 by omega]
      omega
    have hB1 : (B1 (m - 1) N).card = 0 := by
      have hNshape : N = (fib m - 1) + fib (m - 1) := by rw [hNdef]; omega
      rw [hNshape, B1_image (m - 1) (fib m - 1) hm1,
        Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Ene_eq_B (m - 1) (fib m - 1) hm1]
      apply B_zero_high (m - 2) (fib m - 1) (by omega)
      have hmm : m - 2 + 2 = m := by omega
      rw [hmm]
      omega
    rw [B_eq, hB0, hB1, hE0]
  have hB2m1 : (B2 (m - 1) N).card = E (m - 3) (fib (m - 2) - 1) := by
    have hNshape : N = (fib (m - 2) - 1) + 2 * fib (m - 1) := by
      rw [hNdef, hfm]; omega
    rw [hNshape, B2_image (m - 1) (fib (m - 2) - 1) hm1,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h), EN_card,
      show (m - 1) - 2 = m - 3 by omega]
  have hErec : E (m - 1) N = E (m - 3) (fib (m - 2) - 1) := by
    rw [E_eq (m - 1) N, hBm1_0, hB2m1]
    omega
  rw [← hE, E_eq m N, hB2m, Nat.add_zero, B_eq, hB0m, hB1m, hErec, hBm1_eq]
  omega

/-- Padovan recurrence for `a_m = hz (fib (m+1) - 1)`. -/
theorem hz_fib_sub_one_rec (m : ℕ) (hm : 5 ≤ m) :
    hz (fib (m + 1) - 1) = hz (fib (m - 1) - 1) + hz (fib (m - 2) - 1) := by
  have h := hz_fib_sub_one_three m hm
  have hE : E (m - 3) (fib (m - 2) - 1) = hz (fib (m - 2) - 1) := by
    apply E_of_lt
    rw [show m - 3 + 1 = m - 2 by omega]
    have := fib_pos (n := m - 2)
    omega
  rw [h, hE]

/-- Padovan recurrence for `b_m = hz (fib m)` (the window identity at `r = 0`). -/
theorem hz_fib_rec (m : ℕ) (hm : 5 ≤ m) :
    hz (fib m) = hz (fib (m - 2)) + hz (fib (m - 3)) := by
  have hw := window (m - 3) 0 (by omega) (by
    rw [show m - 3 - 1 = m - 4 by omega]
    have : 0 < fib (m - 4) := fib_pos.mpr (by omega)
    omega)
  simp only [Nat.add_zero] at hw
  rw [show m - 3 + 1 = m - 2 by omega, show m - 3 + 3 = m by omega] at hw
  omega

/-- **Conjecture 4.3(1), core identity.** For `m ≥ 2`, `hz (fib (m+1) - 1) = hz (fib m)`. -/
theorem hz_fib_sub_one_eq (m : ℕ) (hm : 2 ≤ m) : hz (fib (m + 1) - 1) = hz (fib m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 7 with h7 | h7
    · have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · have h5 : 5 ≤ m := by omega
      have hPm := hz_fib_sub_one_rec m h5
      have ih2 := ih (m - 2) (by omega) (by omega)
      have ih3 := ih (m - 3) (by omega) (by omega)
      have hQm := hz_fib_rec m h5
      rw [show m - 2 + 1 = m - 1 by omega] at ih2
      rw [show m - 3 + 1 = m - 2 by omega] at ih3
      omega

end Counting

theorem conjecture43_2 : Conjecture43_2 := by
  intro n ℓ h1 h2
  -- `T y ℓ = hz (fib (y+2) + ℓ - 1)`
  have hT : ∀ y, T y ℓ = hz (fib (y + 2) + ℓ - 1) := by
    intro y
    unfold T f
    congr 1
  rw [hT n, hT (n + 1), hT (n + 3)]
  -- `window (n+2) (ℓ-1)`
  have hwin := window (n + 2) (ℓ - 1) (by omega) (by
    have hfn : ℓ ≤ fib (n + 1) := h2
    have hsub : (n + 2) - 1 = n + 1 := by omega
    rw [hsub]
    omega)
  -- align indices: `n+2+1 = n+3`, `n+2+3 = n+5`
  have e2 : fib (n + 2 + 1) + (ℓ - 1) = fib (n + 3) + ℓ - 1 := by
    rw [show n + 2 + 1 = n + 3 by omega]; omega
  have e3 : fib (n + 2 + 3) + (ℓ - 1) = fib (n + 5) + ℓ - 1 := by
    rw [show n + 2 + 3 = n + 5 by omega]; omega
  have e1 : fib (n + 2) + (ℓ - 1) = fib (n + 2) + ℓ - 1 := by omega
  rw [e1, e2, e3] at hwin
  -- `hwin : hz(fib(n+2)+ℓ-1) + hz(fib(n+3)+ℓ-1) = hz(fib(n+5)+ℓ-1)`
  -- goal: `hz(fib(n+2)+ℓ-1) + hz(fib(n+3)+ℓ-1) = hz(fib(n+5)+ℓ-1)`
  exact hwin


theorem conjecture43_1 : Conjecture43_1 := by
  intro n hn
  have hpos : 0 < fib (n + 2) := fib_pos.mpr (by omega)
  have hT1 : T n 1 = hz (fib (n + 2)) := by
    unfold T f
    rw [show n + 1 + 1 = n + 2 by omega,
      show fib (n + 2) + 1 - 1 = fib (n + 2) by omega]
  have hT2 : T n (f n) = hz (fib (n + 3) - 1) := by
    unfold T f
    have e1 : fib (n + 1 + 1) = fib (n + 2) := by rw [show n + 1 + 1 = n + 2 by omega]
    have e3 : fib (n + 3) = fib (n + 2) + fib (n + 1) := by
      have h := fib_add_two (n := n + 1)
      rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h
      omega
    have e4 : fib (n + 2) + fib (n + 1) - 1 = fib (n + 3) - 1 := by rw [e3]
    rw [e1, e4]
  rw [hT1, hT2]
  simpa [show n + 2 + 1 = n + 3 by omega] using (hz_fib_sub_one_eq (n + 2) (by omega)).symm

end HyperZeck

#print axioms HyperZeck.mem_Hz_iff
#print axioms HyperZeck.conjecture43_2
#print axioms HyperZeck.conjecture43_1
