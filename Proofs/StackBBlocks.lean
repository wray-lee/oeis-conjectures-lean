import Proofs.StackBOrder
import Proofs.StackBTree
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-!
# The structure theorem for `s_B`

A signed left half `f` splits at its right-to-left minima `c` into blocks `B c`, all entries
of `B` exceeding `c`.  Its image under `s_B` is obtained by listing the blocks by decreasing
`|c|` and replacing each block by `chunk`: the preorder reading of the block when `c < 0`,
and the mirror image of that reading when `c > 0`.
-/

namespace StackB

open T

/-- A block `(c, t)`: its minimum `c` and the increasing tree `t` of the entries before `c`. -/
abbrev Blk := ℤ × T

def blk (b : Blk) : List ℤ := ino b.2 ++ [b.1]

/-- Reverse a list and negate its entries. -/
def mir (l : List ℤ) : List ℤ := (l.map fun x => -x).reverse

/-- Contribution of a block to the left half of `s_B(w)`. -/
def chunk (b : Blk) : List ℤ := if b.1 < 0 then b.1 :: pre b.2 else mir (b.1 :: pre b.2)

def out (S : List Blk) : List ℤ := S.flatMap chunk

def els (S : List Blk) : List ℤ := S.flatMap blk

def Good (b : Blk) : Prop := b.1 ≠ 0 ∧ Heap b.2 ∧ ∀ x ∈ ino b.2, b.1 < x

/-- Block data of an element of `B_n`, listed by decreasing `|c|`. -/
structure Valid (n : ℕ) (S : List Blk) : Prop where
  dec : S.Pairwise fun p q => |q.1| < |p.1|
  good : ∀ b ∈ S, Good b
  len : (els S).length = n
  nodup : ((els S).map abs).Nodup
  rng : ∀ x ∈ els S, 1 ≤ |x| ∧ |x| ≤ n

/-- The blocks sorted by their minima. -/
def srt (S : List Blk) : List Blk := S.mergeSort fun p q => decide (p.1 ≤ q.1)

/-- The signed left half with block data `S`. -/
def word (S : List Blk) : List ℤ := els (srt S)

lemma els_cons (b : Blk) (S : List Blk) : els (b :: S) = ino b.2 ++ b.1 :: els S := by
  simp [els, blk]

lemma out_cons (b : Blk) (S : List Blk) : out (b :: S) = chunk b ++ out S := by simp [out]

lemma srt_perm (S : List Blk) : (srt S).Perm S := List.mergeSort_perm S _

lemma word_perm (S : List Blk) : (word S).Perm (els S) := (srt_perm S).flatMap_right blk

lemma srt_sorted {S : List Blk} (h : S.Pairwise fun p q => |q.1| < |p.1|) :
    (srt S).Pairwise fun p q => p.1 < q.1 := by
  have h1 : (srt S).Pairwise fun p q => p.1 ≤ q.1 := by
    have := List.pairwise_mergeSort (le := fun p q : Blk => decide (p.1 ≤ q.1))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) S
    exact this.imp (fun h => by simpa using h)
  have h2 : (srt S).Pairwise fun p q => p.1 ≠ q.1 := by
    have h3 : S.Pairwise fun p q => p.1 ≠ q.1 :=
      h.imp (fun {p q} h e => by rw [e] at h; exact lt_irrefl _ h)
    exact ((srt_perm S).pairwise_iff (fun {x y} h => Ne.symm h)).mpr h3
  exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 h.2)

lemma mem_blk {b : Blk} {x : ℤ} : x ∈ blk b ↔ x ∈ b.1 :: pre b.2 := by
  simp only [blk, List.mem_append, List.mem_singleton, List.mem_cons, (pre_perm b.2).mem_iff]
  tauto

lemma le_of_mem_blk {b : Blk} (h : Good b) {x : ℤ} (hx : x ∈ blk b) : b.1 ≤ x := by
  simp only [blk, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact (h.2.2 x hx).le
  · exact le_rfl

lemma length_chunk (b : Blk) : (chunk b).length = (blk b).length := by
  unfold chunk mir blk
  split_ifs <;> simp [(pre_perm b.2).length_eq]

lemma length_out : ∀ S : List Blk, (out S).length = (els S).length
  | [] => rfl
  | b :: S => by
    have := length_out S
    simp only [out, els, List.flatMap_cons, List.length_append, length_chunk] at *
    omega

lemma mem_mir {l : List ℤ} {x : ℤ} : x ∈ mir l ↔ -x ∈ l := by
  simp only [mir, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨-x, h, by simp⟩

lemma mir_pairwise {n : ℕ} {f : Fin n → ℤ} {l : List ℤ} (h : l.Pairwise (BefV n f)) :
    (mir l).Pairwise (BefV n f) := by
  unfold mir
  rw [List.pairwise_reverse, List.pairwise_map]
  exact h.imp (fun h => BefV_neg h)

/-! ### Positions -/

lemma fullVal_inj {n : ℕ} {f : Fin n → ℤ} (h0 : ∀ i, f i ≠ 0)
    (h1 : ∀ i j, |f i| = |f j| → i = j) : Function.Injective (fullVal n f) := by
  intro P Q hPQ
  have hP := P.isLt
  have hQ := Q.isLt
  have side : ∀ R : Fin (2 * n), ∃ p : Fin n, (R.val = p.val ∧ fullVal n f R = f p) ∨
      (R.val = 2 * n - 1 - p.val ∧ fullVal n f R = - f p) := by
    intro R
    have hR := R.isLt
    by_cases h : R.val < n
    · exact ⟨⟨R.val, h⟩, Or.inl ⟨rfl, fullVal_left rfl⟩⟩
    · have e : R.val = 2 * n - 1 - (2 * n - 1 - R.val) := by omega
      exact ⟨⟨2 * n - 1 - R.val, by omega⟩, Or.inr ⟨e, fullVal_right e⟩⟩
  obtain ⟨p, hp⟩ := side P
  obtain ⟨q, hq⟩ := side Q
  have hpq : p = q := by
    apply h1
    rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩ <;>
      rw [hp, hq] at hPQ
    · rw [hPQ]
    · rw [hPQ, abs_neg]
    · rw [← hPQ, abs_neg]
    · rw [neg_inj.mp hPQ]
  subst hpq
  have := h0 p
  apply Fin.ext
  rcases hp with ⟨a, hp⟩ | ⟨a, hp⟩ <;> rcases hq with ⟨b, hq⟩ | ⟨b, hq⟩ <;> rw [hp, hq] at hPQ <;>
    omega

lemma sufMin_pos {n : ℕ} {f : Fin n → ℤ} {A E C : List ℤ} {c : ℤ}
    (hf : List.ofFn f = A ++ (E ++ c :: C)) (hE : ∀ x ∈ E, c ≤ x) (hC : ∀ x ∈ C, c ≤ x) :
    ∀ x ∈ E ++ [c], ∃ p, f p = x ∧ SufMin n f p c := by
  have hlen : n = A.length + (E.length + (C.length + 1)) := by
    have := congrArg List.length hf
    simp at this; omega
  have hget : ∀ (i : ℕ) (h : i < n), A.length ≤ i → f ⟨i, h⟩ = (E ++ c :: C)[i - A.length]'(by
      simp only [List.length_append, List.length_cons]; omega) := by
    intro i h hi
    have : (List.ofFn f)[i]'(by simpa using h) = f ⟨i, h⟩ := by simp
    rw [← this]; simp only [hf]
    rw [List.getElem_append_right hi]
  have hmin : ∀ k : Fin n, A.length ≤ k.val → c ≤ f k := by
    intro k hk
    have h1 := hget k.val k.isLt hk
    have h2 : f k ∈ E ++ c :: C := by
      rw [show f k = f ⟨k.val, k.isLt⟩ from rfl, h1]; exact List.getElem_mem _
    simp only [List.mem_append, List.mem_cons] at h2
    rcases h2 with h2 | h2 | h2
    · exact hE _ h2
    · exact h2.ge
    · exact hC _ h2
  have hc : f ⟨A.length + E.length, by omega⟩ = c := by
    rw [hget _ _ (by omega)]
    simp
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < E.length + 1 := by simpa using hi
  refine ⟨⟨A.length + i, by omega⟩, ?_, ⟨⟨A.length + E.length, by omega⟩, ?_, hc⟩, ?_⟩
  · rw [hget _ _ (by omega)]
    simp only [Nat.add_sub_cancel_left]
    have : E ++ c :: C = (E ++ [c]) ++ C := by simp
    simp only [this]
    rw [List.getElem_append_left hi]
  · exact Fin.le_def.mpr (by simp only; omega)
  · intro k hk
    exact hmin k (by have := Fin.le_def.mp hk; simp only at this; omega)

/-- The preorder reading of a contiguous factor is sorted for `BefV`. -/
lemma pre_pairwise {n : ℕ} {f : Fin n → ℤ} (hinj : Function.Injective (fullVal n f)) :
    ∀ (t : T) (A C : List ℤ), List.ofFn f = A ++ (ino t ++ C) → Heap t →
      (pre t).Pairwise (BefV n f)
  | nil, _, _, _, _ => List.Pairwise.nil
  | node l a r, A, C, hf, ⟨h1, h2, h3, h4⟩ => by
    simp only [ino] at hf
    simp only [pre, List.pairwise_cons, List.pairwise_append, List.mem_append]
    refine ⟨?_, pre_pairwise hinj l A (a :: ino r ++ C) (by rw [hf]; simp) h3,
      pre_pairwise hinj r (A ++ ino l ++ [a]) C (by rw [hf]; simp) h4, ?_⟩
    · rintro x (hx | hx)
      · obtain ⟨U, V, hUV⟩ := List.append_of_mem ((pre_perm l).mem_iff.mp hx)
        refine BefV_min_left hinj (A := A ++ U) (M := V) (C := ino r ++ C) (by rw [hf, hUV]; simp) ?_
        intro k hk
        exact h1 k (by rw [hUV]; simp only [List.mem_append]; exact Or.inr hk)
      · have hx' := (pre_perm r).mem_iff.mp hx
        obtain ⟨U, V, hUV⟩ := List.append_of_mem hx'
        exact BefV_of_le hinj (A := A ++ ino l) (M := U) (C := V ++ C) (by rw [hf, hUV]; simp)
          ⟨a, by simp, (h2 x hx').le⟩
    · intro x hx y hy
      have hy' := (pre_perm r).mem_iff.mp hy
      obtain ⟨U, V, hUV⟩ := List.append_of_mem ((pre_perm l).mem_iff.mp hx)
      obtain ⟨U', V', hUV'⟩ := List.append_of_mem hy'
      exact BefV_of_le hinj (A := A ++ U) (M := V ++ a :: U') (C := V' ++ C)
        (by rw [hf, hUV, hUV']; simp) ⟨a, by simp, (h2 y hy').le⟩

lemma lab_rev {n : ℕ} {f : Fin n → ℤ} {P : Fin (2 * n)} {s : ℤ} (h : Lab n f P s) :
    Lab n f (rev n P) (-s) := by
  rcases h with ⟨p, hp, hs⟩ | ⟨p, hp, hs⟩
  · exact Or.inr ⟨p, by rw [rev_val, hp], by rwa [neg_neg]⟩
  · exact Or.inl ⟨p, by have := p.isLt; rw [rev_val, hp]; omega, hs⟩

section Structure

variable {n : ℕ} {S : List Blk} {f : Fin n → ℤ}

lemma good_inj (hv : Valid n S) (hw : word S = List.ofFn f) :
    Function.Injective (fullVal n f) := by
  have hp : (List.ofFn f).Perm (els S) := hw ▸ word_perm S
  have hmem : ∀ i, f i ∈ els S := fun i => hp.mem_iff.mp (by simp)
  apply fullVal_inj
  · intro i h
    have := (hv.rng _ (hmem i)).1
    rw [h] at this; simp at this
  · intro i j hij
    have hnd : ((List.ofFn f).map abs).Nodup := (hp.map abs).nodup_iff.mpr hv.nodup
    rw [List.map_ofFn] at hnd
    exact (List.nodup_ofFn.mp hnd) hij

/-- Factorization of the word around a given block. -/
lemma word_factor (hv : Valid n S) (hw : word S = List.ofFn f) {b : Blk} (hb : b ∈ S) :
    ∃ A C, List.ofFn f = A ++ (ino b.2 ++ b.1 :: C) ∧ ∀ x ∈ C, b.1 ≤ x := by
  obtain ⟨D1, D2, hD⟩ := List.append_of_mem ((srt_perm S).mem_iff.mpr hb)
  have hs := srt_sorted hv.dec
  rw [hD, List.pairwise_append, List.pairwise_cons] at hs
  refine ⟨els D1, els D2, ?_, ?_⟩
  · rw [← hw, word, hD]; simp [els, blk]
  · intro x hx
    obtain ⟨b', hb', hx'⟩ := List.mem_flatMap.mp hx
    have h1 := hs.2.1.1 b' hb'
    have h2 := le_of_mem_blk (hv.good b' ((srt_perm S).mem_iff.mp (by rw [hD]; simp [hb']))) hx'
    omega

lemma lab_chunk (hv : Valid n S) (hw : word S = List.ofFn f) {b : Blk} (hb : b ∈ S) {z : ℤ}
    (hz : z ∈ chunk b) : ∃ P, fullVal n f P = z ∧ Lab n f P (-|b.1|) := by
  obtain ⟨A, C, hf, hC⟩ := word_factor hv hw hb
  have hpos := sufMin_pos hf (fun x hx => ((hv.good b hb).2.2 x hx).le) hC
  unfold chunk at hz
  split_ifs at hz with hc
  · obtain ⟨p, hp, hs⟩ := hpos z (mem_blk.mpr hz)
    refine ⟨⟨p.val, by omega⟩, by rw [fullVal_left (p := p) rfl, hp], Or.inl ⟨p, rfl, ?_⟩⟩
    rwa [abs_of_neg hc, neg_neg]
  · obtain ⟨p, hp, hs⟩ := hpos (-z) (mem_blk.mpr (mem_mir.mp hz))
    refine ⟨⟨2 * n - 1 - p.val, by omega⟩, by rw [fullVal_right (p := p) rfl, hp, neg_neg],
      Or.inr ⟨p, rfl, ?_⟩⟩
    rwa [neg_neg, abs_of_nonneg (not_lt.mp hc)]

lemma chunk_pairwise (hv : Valid n S) (hw : word S = List.ofFn f) {b : Blk} (hb : b ∈ S) :
    (chunk b).Pairwise (BefV n f) := by
  obtain ⟨A, C, hf, -⟩ := word_factor hv hw hb
  have hg := hv.good b hb
  have h : (b.1 :: pre b.2).Pairwise (BefV n f) := by
    have := pre_pairwise (good_inj hv hw) (node b.2 b.1 nil) A C (by rw [hf]; simp [ino])
      ⟨hg.2.2, by simp [ino], hg.2.1, trivial⟩
    simpa [pre] using this
  unfold chunk
  split_ifs
  · exact h
  · exact mir_pairwise h

lemma lab_out (hv : Valid n S) (hw : word S = List.ofFn f) {z : ℤ} (hz : z ∈ out S) :
    ∃ P s, fullVal n f P = z ∧ Lab n f P s ∧ s < 0 := by
  obtain ⟨b, hb, hz'⟩ := List.mem_flatMap.mp hz
  obtain ⟨P, hP, hl⟩ := lab_chunk hv hw hb hz'
  have := abs_pos.mpr (hv.good b hb).1
  exact ⟨P, _, hP, hl, by omega⟩

/-- **Structure theorem**: the left half of `s_B(w)` is the concatenation of the chunks. -/
theorem sBf_eq_out (hv : Valid n S) (hw : word S = List.ofFn f) :
    List.ofFn (sBf n f) = out S := by
  have hinj := good_inj hv hw
  have hlen : (out S).length = n := by rw [length_out, hv.len]
  have hout : (out S).Pairwise (BefV n f) := by
    unfold out
    rw [List.pairwise_flatMap]
    refine ⟨fun b hb => chunk_pairwise hv hw hb, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hv.dec
    intro a b ha hb hab x hx y hy
    obtain ⟨P, hP, hl⟩ := lab_chunk hv hw ha hx
    obtain ⟨Q, hQ, hl'⟩ := lab_chunk hv hw hb hy
    exact BefV_of_pos hinj hP hQ (before_of_lab hl hl' (by omega))
  have hall : (out S ++ mir (out S)).Pairwise (BefV n f) := by
    rw [List.pairwise_append]
    refine ⟨hout, mir_pairwise hout, ?_⟩
    intro x hx y hy
    obtain ⟨P, s, hP, hl, hs⟩ := lab_out hv hw hx
    obtain ⟨Q, t, hQ, hl', ht⟩ := lab_out hv hw (mem_mir.mp hy)
    exact BefV_of_pos hinj hP (Q := rev n Q) (by rw [fullVal_rev, hQ, neg_neg])
      (before_of_lab hl (lab_rev hl') (by omega))
  have hmem : ∀ x ∈ out S ++ mir (out S), ∃ P, fullVal n f P = x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨P, s, hP, -⟩ := lab_out hv hw hx
      exact ⟨P, hP⟩
    · obtain ⟨P, s, hP, -⟩ := lab_out hv hw (mem_mir.mp hx)
      exact ⟨rev n P, by rw [fullVal_rev, hP, neg_neg]⟩
  have hl2 : (out S ++ mir (out S)).length = 2 * n := by simp [mir, hlen]; omega
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    rw [List.getElem_ofFn, sBf, sBVal_list _ hl2 hmem hall]
    simp only
    rw [List.getElem_append_left h2]

end Structure

end StackB
