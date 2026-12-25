import Proofs.StackB
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Type-B stack-sorting: the postorder relation

Positional criteria for `before`, and the principle that `sBVal` is read off any list
that is pairwise sorted for `before`.
-/

namespace StackB

open Finset

lemma comp_iff (n : ℕ) (v : Fin (2 * n) → ℤ) (i j : Fin (2 * n)) :
    comp n v i j ↔ v j < v i ∧
      ∀ k l, (k = i ∨ (i < k ∧ k < j ∧ k.val < n)) → (l = j ∨ (i < l ∧ l < j ∧ n ≤ l.val)) →
        v l < v k := by
  unfold comp hiMax loMin
  rw [max'_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k l hk hl => ?_⟩
    have h3 := h2 (v l) (mem_image_of_mem v (by simpa using hl))
    rw [lt_min'_iff] at h3
    exact h3 (v k) (mem_image_of_mem v (by simpa using hk))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    rw [lt_min'_iff]
    intro b hb
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    exact h2 k l (by simpa using hk) (by simpa using hl)

lemma before_lt {n : ℕ} {v : Fin (2 * n) → ℤ} {i j : Fin (2 * n)} (h : i < j) :
    before n v i j ↔ ¬ comp n v i j := by
  unfold before; rw [if_pos (by exact h)]

lemma before_gt {n : ℕ} {v : Fin (2 * n) → ℤ} {i j : Fin (2 * n)} (h : j < i) :
    before n v i j ↔ comp n v j i := by
  unfold before; rw [if_neg (by have : j.val < i.val := h; omega)]

lemma before_irrefl {n : ℕ} {v : Fin (2 * n) → ℤ} (i : Fin (2 * n)) : ¬ before n v i i := by
  unfold before; rw [if_neg (by omega)]; exact fun h => lt_irrefl _ h.1

lemma before_asymm {n : ℕ} {v : Fin (2 * n) → ℤ} {i j : Fin (2 * n)} (h : before n v i j) :
    ¬ before n v j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [before_gt hij]; exact (before_lt hij).mp h
  · exact before_irrefl i
  · rw [before_lt hij]; exact fun h' => h' ((before_gt hij).mp h)

/-! ### Reading off `sBVal` -/

theorem sBVal_eq {n : ℕ} {v : Fin (2 * n) → ℤ} (s : Fin (2 * n) → Fin (2 * n))
    (hs : ∀ i j, i < j → before n v (s i) (s j)) (k : Fin (2 * n)) :
    sBVal n v k = v (s k) := by
  have hinj : Function.Injective s := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (hij ▸ hs i j h) (before_irrefl _)
    · exact h
    · exact absurd (hij ▸ hs j i h) (before_irrefl _)
  have hbij : Function.Bijective s := Finite.injective_iff_bijective.mp hinj
  have hrank : ∀ k, rank n v (s k) = k.val := by
    intro k
    unfold rank
    have : (univ.filter (fun j => before n v j (s k))) = (Finset.Iio k).image s := by
      ext j
      obtain ⟨i, rfl⟩ := hbij.2 j
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_Iio]
      constructor
      · intro h
        refine ⟨i, ?_, rfl⟩
        rcases lt_trichotomy i k with h' | h' | h'
        · exact h'
        · subst h'; exact absurd h (before_irrefl _)
        · exact absurd h (before_asymm (hs k i h'))
      · rintro ⟨i', hi', he⟩
        rw [← he]; exact hs i' k hi'
    rw [this, card_image_of_injective _ hinj, Fin.card_Iio]
  unfold sBVal
  congr 1
  have hall : ∀ p ∈ (List.finRange (2 * n)).filter (fun p => rank n v p == k.val), p = s k := by
    intro p hp
    obtain ⟨i, rfl⟩ := hbij.2 p
    have := (List.mem_filter.mp hp).2
    rw [hrank] at this
    have : i = k := Fin.ext (by simpa using this)
    rw [this]
  have hmem : s k ∈ (List.finRange (2 * n)).filter (fun p => rank n v p == k.val) := by
    simp [hrank]
  revert hall hmem
  cases (List.finRange (2 * n)).filter (fun p => rank n v p == k.val) with
  | nil => intro _ h; simp at h
  | cons a t => intro h _; simpa using h a (by simp)

/-- The value `x` precedes the value `y` in the postorder reading of the word of `f`. -/
def BefV (n : ℕ) (f : Fin n → ℤ) (x y : ℤ) : Prop :=
  ∀ P Q, fullVal n f P = x → fullVal n f Q = y → before n (fullVal n f) P Q

theorem sBVal_list {n : ℕ} {f : Fin n → ℤ} (l : List ℤ) (hl : l.length = 2 * n)
    (hm : ∀ x ∈ l, ∃ P, fullVal n f P = x) (hp : l.Pairwise (BefV n f)) (k : Fin (2 * n)) :
    sBVal n (fullVal n f) k = l[k.val]'(by omega) := by
  haveI : Nonempty (Fin (2 * n)) := ⟨k⟩
  choose! g hg using hm
  have h : ∀ i : Fin (2 * n), fullVal n f (g (l[i.val]'(by omega))) = l[i.val]'(by omega) :=
    fun i => hg _ (List.getElem_mem _)
  rw [sBVal_eq (fun i => g (l[i.val]'(by omega))) ?_ k]
  · exact h k
  · intro i j hij
    exact (List.pairwise_iff_getElem.mp hp i.val j.val (by omega) (by omega) hij) _ _ (h i) (h j)

/-! ### Mirror symmetry -/

lemma rev_lt_rev {n : ℕ} {i j : Fin (2 * n)} : rev n i < rev n j ↔ j < i := by
  rw [Fin.lt_def, Fin.lt_def, rev_val, rev_val]; omega

lemma comp_rev {n : ℕ} {f : Fin n → ℤ} {i j : Fin (2 * n)}
    (h : comp n (fullVal n f) i j) : comp n (fullVal n f) (rev n j) (rev n i) := by
  rw [comp_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [fullVal_rev, fullVal_rev]; omega, fun k l hk hl => ?_⟩
  have := h2 (rev n l) (rev n k) ?_ ?_
  · rw [fullVal_rev, fullVal_rev] at this; omega
  · rcases hl with rfl | ⟨a, b, c⟩
    · left; rw [rev_rev]
    · right
      refine ⟨by rw [← rev_lt_rev, rev_rev]; exact b, by rw [← rev_lt_rev, rev_rev]; exact a, ?_⟩
      rw [rev_lt]; omega
  · rcases hk with rfl | ⟨a, b, c⟩
    · left; rw [rev_rev]
    · right
      refine ⟨by rw [← rev_lt_rev, rev_rev]; exact b, by rw [← rev_lt_rev, rev_rev]; exact a, ?_⟩
      have := (rev_lt n k).not; omega

lemma before_rev {n : ℕ} {f : Fin n → ℤ} {i j : Fin (2 * n)}
    (h : before n (fullVal n f) i j) : before n (fullVal n f) (rev n j) (rev n i) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [before_lt (rev_lt_rev.mpr hij)]
    intro hc
    have := comp_rev hc
    rw [rev_rev, rev_rev] at this
    exact (before_lt hij).mp h this
  · exact absurd h (before_irrefl i)
  · rw [before_gt (rev_lt_rev.mpr hij)]
    exact comp_rev ((before_gt hij).mp h)

lemma BefV_neg {n : ℕ} {f : Fin n → ℤ} {x y : ℤ} (h : BefV n f x y) : BefV n f (-y) (-x) := by
  intro P Q hP hQ
  have := before_rev (h (rev n Q) (rev n P) (by rw [fullVal_rev, hQ, neg_neg])
    (by rw [fullVal_rev, hP, neg_neg]))
  rwa [rev_rev, rev_rev] at this

/-! ### Suffix minima decide the order between different blocks -/

/-- `s` is the minimum of `f` over the positions from `p` on. -/
def SufMin (n : ℕ) (f : Fin n → ℤ) (p : Fin n) (s : ℤ) : Prop :=
  (∃ q, p ≤ q ∧ f q = s) ∧ ∀ k, p ≤ k → s ≤ f k

/-- Signed block label of a position of the full word. -/
def Lab (n : ℕ) (f : Fin n → ℤ) (P : Fin (2 * n)) (s : ℤ) : Prop :=
  (∃ p : Fin n, P.val = p.val ∧ SufMin n f p s) ∨
    ∃ p : Fin n, P.val = 2 * n - 1 - p.val ∧ SufMin n f p (-s)

lemma fullVal_left {n : ℕ} {f : Fin n → ℤ} {P : Fin (2 * n)} {p : Fin n} (h : P.val = p.val) :
    fullVal n f P = f p := by
  unfold fullVal; rw [dif_pos (by omega)]; congr 1; exact Fin.ext h

lemma fullVal_right {n : ℕ} {f : Fin n → ℤ} {P : Fin (2 * n)} {p : Fin n}
    (h : P.val = 2 * n - 1 - p.val) : fullVal n f P = - f p := by
  have := p.isLt
  unfold fullVal; rw [dif_neg (by omega)]; congr 2; exact Fin.ext (by simp only; omega)

lemma before_left {n : ℕ} {f : Fin n → ℤ} {P Q : Fin (2 * n)} {p q : Fin n} {s t : ℤ}
    (hP : P.val = p.val) (hQ : Q.val = q.val) (hp : SufMin n f p s) (hq : SufMin n f q t)
    (hst : s < t) : before n (fullVal n f) P Q := by
  obtain ⟨⟨r, hr, hrs⟩, -⟩ := hp
  have hrq : r < q := by
    by_contra hc
    have := hq.2 r (not_lt.mp hc); omega
  have hPQ : P < Q := by rw [Fin.lt_def]; have := Fin.lt_def.mp hrq; have := Fin.le_def.mp hr; omega
  rw [before_lt hPQ, comp_iff]
  rintro ⟨-, h2⟩
  have hR : (⟨r.val, by omega⟩ : Fin (2 * n)).val = r.val := rfl
  have h3 := h2 ⟨r.val, by omega⟩ Q ?_ (Or.inl rfl)
  · rw [fullVal_left hR, fullVal_left hQ] at h3
    have := hq.2 q le_rfl; omega
  · rcases eq_or_lt_of_le hr with h | h
    · left; exact Fin.ext (by simp only; rw [hP, h])
    · right
      have h' := Fin.lt_def.mp h
      have h'' := Fin.lt_def.mp hrq
      refine ⟨Fin.lt_def.mpr (by simp only; omega), Fin.lt_def.mpr (by simp only; omega), r.isLt⟩

theorem before_of_lab {n : ℕ} {f : Fin n → ℤ} {P Q : Fin (2 * n)} {s t : ℤ}
    (hP : Lab n f P s) (hQ : Lab n f Q t) (hst : s < t) : before n (fullVal n f) P Q := by
  rcases hP with ⟨p, hp, hs⟩ | ⟨p, hp, hs⟩ <;> rcases hQ with ⟨q, hq, ht⟩ | ⟨q, hq, ht⟩
  · exact before_left hp hq hs ht hst
  · have hpn := p.isLt
    have hqn := q.isLt
    have hPQ : P < Q := Fin.lt_def.mpr (by omega)
    rw [before_lt hPQ, comp_iff]
    rintro ⟨-, h2⟩
    obtain ⟨⟨r, hr, hrs⟩, -⟩ := hs
    obtain ⟨⟨r', hr', hrs'⟩, -⟩ := ht
    have hrl := Fin.le_def.mp hr
    have hrl' := Fin.le_def.mp hr'
    have h3 := h2 ⟨r.val, by omega⟩ ⟨2 * n - 1 - r'.val, by omega⟩ ?_ ?_
    · rw [fullVal_left (P := ⟨r.val, by omega⟩) (p := r) rfl,
        fullVal_right (P := ⟨2 * n - 1 - r'.val, by omega⟩) (p := r') rfl] at h3; omega
    · rcases eq_or_lt_of_le hrl with h | h
      · left; exact Fin.ext (by simp only; omega)
      · right; exact ⟨Fin.lt_def.mpr (by simp only; omega), Fin.lt_def.mpr (by simp only; omega), r.isLt⟩
    · rcases eq_or_lt_of_le hrl' with h | h
      · left; exact Fin.ext (by simp only; omega)
      · right; exact ⟨Fin.lt_def.mpr (by simp only; omega), Fin.lt_def.mpr (by simp only; omega),
          by simp only; omega⟩
  · have hpn := p.isLt
    have hqn := q.isLt
    have hPQ : Q < P := Fin.lt_def.mpr (by omega)
    rw [before_gt hPQ, comp_iff]
    have key : ∀ k l, (k = Q ∨ (Q < k ∧ k < P ∧ k.val < n)) →
        (l = P ∨ (Q < l ∧ l < P ∧ n ≤ l.val)) → fullVal n f l < fullVal n f k := by
      intro k l hk hl
      have hk' : k.val < n ∧ q.val ≤ k.val := by
        rcases hk with rfl | ⟨a, b, c⟩
        · omega
        · have := Fin.lt_def.mp a; omega
      have hl' : n ≤ l.val ∧ l.val ≤ 2 * n - 1 - p.val := by
        rcases hl with rfl | ⟨a, b, c⟩
        · omega
        · have := Fin.lt_def.mp b; omega
      rw [fullVal_left (p := ⟨k.val, hk'.1⟩) rfl,
        fullVal_right (p := ⟨2 * n - 1 - l.val, by omega⟩) (by simp only; omega)]
      have h1 := ht.2 ⟨k.val, hk'.1⟩ (Fin.le_def.mpr hk'.2)
      have h2 := hs.2 ⟨2 * n - 1 - l.val, by omega⟩ (Fin.le_def.mpr (by simp only; omega))
      omega
    exact ⟨key Q P (Or.inl rfl) (Or.inl rfl), key⟩
  · have hpn := p.isLt
    have hqn := q.isLt
    have := before_rev (before_left (P := rev n Q) (Q := rev n P) (p := q) (q := p)
      (by rw [rev_val]; omega) (by rw [rev_val]; omega) ht hs (by omega))
    rwa [rev_rev, rev_rev] at this

/-! ### Order inside a contiguous factor of the left half -/

section Factor

variable {n : ℕ} {f : Fin n → ℤ} (hinj : Function.Injective (fullVal n f))
include hinj

lemma BefV_of_pos {x y : ℤ} {P Q : Fin (2 * n)} (hP : fullVal n f P = x)
    (hQ : fullVal n f Q = y) (h : before n (fullVal n f) P Q) : BefV n f x y := by
  intro P' Q' hP' hQ'
  rwa [hinj (hP'.trans hP.symm), hinj (hQ'.trans hQ.symm)]

/-- Positional data of a factorization `f = A ++ x :: M ++ y :: C`. -/
lemma factor_pos {A M C : List ℤ} {x y : ℤ} (hf : List.ofFn f = A ++ (x :: M ++ y :: C)) :
    ∃ P Q : Fin (2 * n), P < Q ∧ Q.val < n ∧ fullVal n f P = x ∧ fullVal n f Q = y ∧
      (∀ k : Fin (2 * n), P ≤ k → k < Q → fullVal n f k ∈ x :: M) ∧
      ∀ z ∈ x :: M, ∃ k : Fin (2 * n), P ≤ k ∧ k < Q ∧ fullVal n f k = z := by
  have hlen : n = A.length + (M.length + 1 + (C.length + 1)) := by
    have := congrArg List.length hf
    simp at this; omega
  have hget : ∀ (i : ℕ) (h : i < n), f ⟨i, h⟩ = (A ++ (x :: M ++ y :: C))[i]'(by
      simp only [List.length_append, List.length_cons]; omega) := by
    intro i h
    have : (List.ofFn f)[i]'(by simpa using h) = f ⟨i, h⟩ := by simp
    rw [← this]; simp only [hf]
  have hval : ∀ (i : ℕ) (h : i < M.length + 1),
      fullVal n f ⟨A.length + i, by omega⟩ = (x :: M)[i]'(by simpa using h) := by
    intro i h
    rw [fullVal_left (p := ⟨A.length + i, by omega⟩) rfl, hget]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simpa using h)]
  refine ⟨⟨A.length, by omega⟩, ⟨A.length + (M.length + 1), by omega⟩,
    Fin.lt_def.mpr (by simp only; omega), by simp only; omega, ?_, ?_, ?_, ?_⟩
  · have := hval 0 (by omega); simpa using this
  · rw [fullVal_left (p := ⟨A.length + (M.length + 1), by omega⟩) rfl, hget]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_right (by simp)]
    simp
  · intro k h1 h2
    have h1' := Fin.le_def.mp h1
    have h2' := Fin.lt_def.mp h2
    simp only at h1' h2'
    have := hval (k.val - A.length) (by omega)
    have hk : (⟨A.length + (k.val - A.length), by omega⟩ : Fin (2 * n)) = k :=
      Fin.ext (by simp only; omega)
    rw [hk] at this
    rw [this]; exact List.getElem_mem _
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi' : i < M.length + 1 := by simpa using hi
    exact ⟨⟨A.length + i, by omega⟩, Fin.le_def.mpr (by simp only; omega),
      Fin.lt_def.mpr (by simp only; omega), hval i hi'⟩

lemma BefV_min_left {A M C : List ℤ} {x y : ℤ} (hf : List.ofFn f = A ++ (x :: M ++ y :: C))
    (h : ∀ k ∈ x :: M, y < k) : BefV n f y x := by
  obtain ⟨P, Q, hPQ, hQn, hP, hQ, h1, -⟩ := factor_pos hinj hf
  refine BefV_of_pos hinj hQ hP ?_
  rw [before_gt hPQ, comp_iff]
  have key : ∀ k l, (k = P ∨ (P < k ∧ k < Q ∧ k.val < n)) →
      (l = Q ∨ (P < l ∧ l < Q ∧ n ≤ l.val)) → fullVal n f l < fullVal n f k := by
    intro k l hk hl
    have hl' : l = Q := by
      rcases hl with h | ⟨-, a, b⟩
      · exact h
      · have := Fin.lt_def.mp a; omega
    subst hl'
    rw [hQ]
    rcases hk with rfl | ⟨a, b, -⟩
    · exact h _ (h1 _ le_rfl hPQ)
    · exact h _ (h1 _ a.le b)
  exact ⟨key P Q (Or.inl rfl) (Or.inl rfl), key⟩

lemma BefV_of_le {A M C : List ℤ} {x y : ℤ} (hf : List.ofFn f = A ++ (x :: M ++ y :: C))
    (h : ∃ k ∈ x :: M, k ≤ y) : BefV n f x y := by
  obtain ⟨P, Q, hPQ, hQn, hP, hQ, -, h2⟩ := factor_pos hinj hf
  refine BefV_of_pos hinj hP hQ ?_
  rw [before_lt hPQ, comp_iff]
  rintro ⟨-, h3⟩
  obtain ⟨z, hz, hzy⟩ := h
  obtain ⟨k, hk1, hk2, hk3⟩ := h2 z hz
  have := h3 k Q ?_ (Or.inl rfl)
  · rw [hk3, hQ] at this; omega
  · rcases eq_or_lt_of_le hk1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hk2, by have := Fin.lt_def.mp hk2; omega⟩

end Factor

end StackB
