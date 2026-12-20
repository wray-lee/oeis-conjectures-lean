import Proofs.ConjAW_CountWork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
namespace ConjAW
open Finset
def Words (A d r : ℕ) : Set (Fin d → Bits) :=
  {w | (∀ i, if i.val < d-r then w i ∈ strings (2*A-1) (A-1) else w i = boundary A) ∧
       ∀ i j, j.val = (i.val+r)%d → compat A (w i) (w j) = true}

def Chains (A h : ℕ) : Set (List Bits) :=
  {s | s.length = h ∧ (∀ x ∈ s, x ∈ strings (2*A-1) (A-1)) ∧
    (boundary A :: (s ++ [boundary A])).IsChain (fun x y => compat A x y = true)}

theorem chains_card (A h : ℕ) (ha : 2 ≤ A) : (Chains A h).ncard = gA A h := chains_ncard A h
def len (d r j : ℕ) := (d-r)/r + if j < (d-r)%r then 1 else 0
theorem add_mul_lt {a b c k : ℕ} (h : a < b) : a + c*k < b + c*(k+1) := by
  rw [Nat.mul_succ]; omega

theorem bound {d r j : ℕ} (hp : 0 < r) (hr : r < d) (hj : j < r) (i : ℕ) :
    (j + r*i < d-r ↔ i < len d r j) ∧ (j + r*i < d ↔ i ≤ len d r j) := by
  have ht : (d-r) % r < r := Nat.mod_lt _ hp
  have hdiv : r*((d-r)/r) + (d-r) % r = d-r := Nat.div_add_mod (d-r) r
  have hd : r*((d-r)/r) + (d-r) % r + r = d := by omega
  set t := (d-r) % r
  set q := (d-r) / r
  have addL : ∀ k, j + r*k < r*q + t ↔ k < q ∨ k = q ∧ j < t := by
    intro k
    constructor
    · intro h
      rcases lt_trichotomy k q with hi | hi | hi
      · exact Or.inl hi
      · right; subst hi; exact ⟨rfl, by omega⟩
      · exfalso
        have he : q + 1 ≤ k := hi
        have a : r*(q+1) ≤ r*k := Nat.mul_le_mul_left r he
        have m : r*(q+1) = t + r*q + (r - t) := by rw [Nat.mul_succ]; omega
        omega
    · rintro (hi | ⟨rfl, hj'⟩)
      · have a : j + r*k < t + r*(k+1) := by rw [Nat.mul_succ]; omega
        have b : r*(k+1) ≤ r*q := Nat.mul_le_mul_left r hi
        omega
      · omega
  have addR : ∀ k, j + r*k < r*q + t + r ↔ k ≤ q ∨ k = q + 1 ∧ j < t := by
    intro k
    constructor
    · intro h
      rcases lt_trichotomy k (q+1) with hi | hi | hi
      · left; omega
      · right; subst hi
        refine ⟨rfl, ?_⟩
        rw [Nat.mul_succ r q] at h
        omega
      · exfalso
        have he : q + 2 ≤ k := by omega
        have a : r*(q+2) ≤ r*k := Nat.mul_le_mul_left r he
        have m1 : r*(q+2) = r*(q+1) + r := Nat.mul_succ r (q+1)
        have m2 : r*(q+1) = r*q + r := Nat.mul_succ r q
        omega
    · rintro (hi | ⟨rfl, hj'⟩)
      · have a : j + r*k < t + r*(k+1) := by rw [Nat.mul_succ]; omega
        have b : r*(k+1) ≤ r*(q+1) := Nat.mul_le_mul_left r (Nat.add_le_add_right hi 1)
        have m : r*(q+1) = r*q + r := Nat.mul_succ r q
        omega
      · rw [Nat.mul_succ r q]
        omega
  have key2 : i ≤ q ∨ i = q + 1 ∧ j < t ↔ i ≤ q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  unfold len
  change (j + r*i < d-r ↔ i < q + (if j < t then 1 else 0)) ∧
    (j + r*i < d ↔ i ≤ q + (if j < t then 1 else 0))
  have ltQ : (i < q ∨ i = q ∧ j < t) ↔ i < q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  exact ⟨by rw [← hdiv, addL i]; exact ltQ, by rw [← hd, addR i]; exact key2⟩


variable {A d r : ℕ}
def atW (A : ℕ) (W : Fin d → Bits) (x : ℕ) := if h : x < d then W ⟨x,h⟩ else boundary A
abbrev Family (A d r : ℕ) := (j : Fin r) → ↥(Chains A (len d r j.val))
def valW (F : Family A d r) (j i : ℕ) : Bits :=
  if hj : j < r then (F ⟨j,hj⟩).val[i]?.getD (boundary A) else boundary A

theorem chain_iff (s : List Bits) (h : ℕ) (hl : s.length = h) (P : ℕ → Bits)
    (hP : ∀ i ≤ h, P i = s[i]?.getD (boundary A)) :
    (boundary A :: (s ++ [boundary A])).IsChain (fun x y => compat A x y = true) ↔
    ∀ i ≤ h, compat A (if i = 0 then boundary A else P (i-1)) (P i) = true := by
  have get : ∀ i (hi : i ≤ h), (s ++ [boundary A])[i]'(by simp; omega) = P i := by
    intro i hi
    rw [hP i hi]
    by_cases he : i < s.length
    · simp [List.getElem_append_left he, List.getElem?_eq_getElem he]
    · rw [List.getElem_append_right (by omega),List.getElem?_eq_none (by omega)]
      simp [show i - s.length = 0 by omega]
  rw [List.isChain_iff_getElem]
  constructor
  · intro H i hi
    have hh := H i (by simp; omega)
    cases i with
    | zero => simpa [get 0 hi] using hh
    | succ i => simpa [get i (by omega),get (i+1) hi] using hh
  · intro H i hi
    simp at hi
    have hi' : i ≤ h := by omega
    cases i with
    | zero => simpa [get 0 hi'] using H 0 hi'
    | succ i => simpa [get i (by omega),get (i+1) hi'] using H (i+1) hi'

theorem val_chain (F : Family A d r) {j : ℕ} (hj : j < r) :
    ∀ i ≤ len d r j, compat A (if i = 0 then boundary A else valW F j (i-1)) (valW F j i) = true :=
  (chain_iff _ _ (F ⟨j,hj⟩).property.1 (valW F j) (fun i _ => by rw [valW,dif_pos hj])).mp (F ⟨j,hj⟩).property.2.2
/-- Assemble the chains into a single word: position `x` comes from
chain `x % r` at position `x / r`. -/
def glue (F : Family A d r) : Fin d → Bits := fun x => valW F (x.val % r) (x.val / r)

theorem at_glue (F : Family A d r) {x : ℕ} (hx : x < d) :
    atW A (glue F) x = valW F (x % r) (x / r) := by
  rw [atW, dif_pos hx]; rfl

/-- For `x < d`, `x` is an S position if and only if `x < d - r`. -/
theorem S_pos (hp : 0 < r) (hr : r < d) {x : ℕ} :
    x / r < len d r (x % r) ↔ x < d - r := by
  have h := (bound hp hr (Nat.mod_lt x hp) (x / r)).1
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem glue_legal (hp : 0 < r) (hr : r < d) (F : Family A d r) : glue F ∈ Words A d r := by
  have shape : ∀ x, x < d → if x < d-r then atW A (glue F) x ∈ strings (2*A-1) (A-1) else atW A (glue F) x = boundary A := by
    intro x hx
    have hm := Nat.mod_lt x hp
    have hl := (F ⟨x%r,hm⟩).property.1
    rw [at_glue F hx, valW, dif_pos hm]
    split
    · next h =>
      rw [List.getElem?_eq_getElem (by rw [hl]; exact (S_pos hp hr).mpr h)]
      exact (F ⟨x%r,hm⟩).property.2.1 _ (List.getElem_mem _)
    · next h => rw [List.getElem?_eq_none (by rw [hl]; exact Nat.le_of_not_gt (mt (S_pos hp hr).mp h))]; rfl
  refine ⟨fun i => by simpa [atW,i.isLt] using shape i.val i.isLt, ?_⟩
  suffices ∀ x, x < d → compat A (atW A (glue F) x) (atW A (glue F) ((x+r)%d)) = true by
    intro i j he
    have hh := this i.val i.isLt
    rw [← he] at hh
    simpa [atW,i.isLt,j.isLt] using hh
  intro x hx
  by_cases hs : x < d - r
  · have e : (x + r) % d = x + r := Nat.mod_eq_of_lt (by omega)
    have e1 : (x + r) % r = x % r := by rw [Nat.add_mod_right]
    have e2 : (x + r) / r = x / r + 1 := by rw [Nat.add_div_right _ hp]
    rw [e, at_glue F hx, at_glue F (by omega), e1, e2]
    have := val_chain F (Nat.mod_lt x hp) (x / r + 1)
      (by have := (S_pos hp hr).2 hs; omega)
    simpa using this
  · have e : (x + r) % d = x + r - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hj : x + r - d < r := by omega
    have hB : atW A (glue F) x = boundary A := by simpa [hs] using shape x hx
    rw [hB, e, at_glue F (by omega), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    simpa using val_chain F hj 0 (Nat.zero_le _)

def readW (A r : ℕ) (W : Fin d → Bits) (j : ℕ) := List.ofFn fun i : Fin (len d r j) => atW A W (j + r*i.val)

theorem read_chain (hp : 0 < r) (hr : r < d) {W : Fin d → Bits} (hW : W ∈ Words A d r)
    {j : ℕ} (hj : j < r) : readW A r W j ∈ Chains A (len d r j) := by
  have shape : ∀ x, x < d → if x < d-r then atW A W x ∈ strings (2*A-1) (A-1) else atW A W x = boundary A := by
    intro x hx; simpa [atW,hx] using hW.1 ⟨x,hx⟩
  have leg : ∀ x, x < d → compat A (atW A W x) (atW A W ((x+r)%d)) = true := by
    intro x hx
    have hy := Nat.mod_lt (x+r) (by omega : 0 < d)
    simpa [atW,hx,hy] using hW.2 ⟨x,hx⟩ ⟨_,hy⟩ rfl
  refine ⟨by simp [readW], ?_, ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have hb := (bound hp hr hj i.val).1.mpr i.isLt
    simpa [hb] using shape (j+r*i.val) (by omega)
  refine (chain_iff _ (len d r j) (by simp [readW]) (fun i => atW A W (j+r*i)) ?_).mpr ?_
  · intro i hi
    by_cases he : i < len d r j
    · simp [readW, List.getElem?_eq_getElem, he]
    · have hb := bound hp hr hj i
      have hh := mt hb.1.mp he
      rw [List.getElem?_eq_none (by simp [readW]; omega)]
      simpa [hh] using shape _ (hb.2.mpr hi)
  intro i hi
  have hb := bound hp hr hj
  by_cases h0 : i = 0
  · subst h0
    have hx : j + (d - r) < d := by omega
    have hB : atW A W (j + (d - r)) = boundary A := by simpa [show ¬ j + (d-r) < d-r by omega] using shape _ hx
    have e : (j + (d - r) + r) % d = j := by
      rw [show j + (d - r) + r = j + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have := leg _ hx
    rw [hB, e] at this
    simpa using this
  · have hlt : j + r*(i-1) < d - r := (hb (i-1)).1.2 (by omega)
    have e : (j + r*(i-1) + r) % d = j + r*i := by
      rw [Nat.mod_eq_of_lt (by omega)]
      have : r*(i-1) + r = r*i := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have := leg _ (by omega : j + r*(i-1) < d)
    rw [e] at this
    simpa [h0] using this

def splitW (A : ℕ) (hp : 0 < r) (hr : r < d) : ↥(Words A d r) ≃ Family A d r where
  toFun W := fun j => ⟨readW A r W.val j.val,read_chain hp hr W.property j.isLt⟩
  invFun F := ⟨glue F,glue_legal hp hr F⟩
  left_inv W := by
    refine Subtype.ext (funext fun x => ?_)
    have hm := Nat.mod_lt x.val hp
    simp only [glue, valW, dif_pos hm]
    by_cases he : x.val/r < len d r (x.val%r)
    · simp [readW,List.getElem?_eq_getElem,he,Nat.mod_add_div,atW,x.isLt]
    · rw [List.getElem?_eq_none (by simp [readW]; omega)]
      have hh := W.property.1 x
      rw [if_neg (mt (S_pos hp hr).mpr he)] at hh
      exact hh.symm
  right_inv F := by
    funext j
    apply Subtype.ext
    change readW A r (glue F) j.val = (F j).val
    apply List.ext_getElem
    · simp [readW,(F j).property.1]
    intro i hi hi'
    simp only [readW,List.length_ofFn] at hi
    have hx := (bound hp hr j.isLt i).2.mpr hi.le
    simp only [readW,List.getElem_ofFn]
    rw [at_glue F hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt,
      Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt j.isLt,Nat.zero_add,valW,dif_pos j.isLt,
      List.getElem?_eq_getElem hi']
    rfl
theorem words_card (A d r : ℕ) (ha : 2 ≤ A) (hr : 0 < r) (hlt : r < d) :
    (Words A d r).ncard = gA A ((d-r)/r+1)^((d-r)%r) * gA A ((d-r)/r)^(r-(d-r)%r) := by

  change Nat.card ↥(Words A d r) = _
  rw [Nat.card_congr (splitW A hr hlt)]
  unfold Family
  rw [Nat.card_pi]
  have hc (h : ℕ) : Nat.card ↥(Chains A h) = gA A h := chains_card A h ha
  simp only [hc]
  rw [Fin.prod_univ_eq_prod_range (fun j => gA A (len d r j)) r]
  have ht : (d-r)%r < r := Nat.mod_lt _ hr
  rw [show range r = range ((d-r)%r + (r - (d-r)%r)) by congr 1; omega, prod_range_add]
  congr 1
  · rw [prod_congr rfl fun j hj => by
      rw [len, if_pos (mem_range.1 hj)], prod_const, card_range]
  · rw [prod_congr rfl fun j _ => by
      rw [len, if_neg (by omega), Nat.add_zero], prod_const, card_range]

#print axioms chains_card
#print axioms words_card
end ConjAW
