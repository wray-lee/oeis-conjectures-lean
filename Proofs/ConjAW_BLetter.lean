import Proofs.ConjAW_Defs
import Proofs.ConjAW_LemmaP
import Proofs.ConjAW_Glue

namespace ConjAW
open Finset

/-! The left and right segments of `B` reuse the column numbering of `S`; two equal-height steps are inserted in the middle. -/

def tbHeight (A k : ℕ) : ℕ :=
  if k ≤ A then Lvec A k else if k = A + 1 then A else Lvec A (k - 2)

def tbSpec (A k : ℕ) : ℕ × ℕ × ℕ :=
  (tbHeight A k, tbHeight A (k+1),
   if k < A then tK A k else if k = A then 1 else if k = A+1 then 0 else tK A (k-2))

theorem tbSpec_left {A k : ℕ} (hk : k < A) : tbSpec A k = spec A k := by
  simp [tbSpec, tbHeight, spec, hk, hk.le, Nat.succ_le_of_lt hk]

theorem tbSpec_central (A : ℕ) :
    tbSpec A A = (A,A,1) ∧ tbSpec A (A+1) = (A,A,0) := by
  simp [tbSpec, tbHeight, Lvec_self]

theorem tbSpec_right {A k : ℕ} (hk : A ≤ k) : tbSpec A (k+2) = spec A k := by
  unfold tbSpec tbHeight spec
  split_ifs <;> first | omega | rfl

theorem tbHeight_end {A : ℕ} (ha : 2 ≤ A) : tbHeight A (2*A+1) = Lvec A 0 := by
  rw [tbHeight, if_neg (by omega), if_neg (by omega), show 2*A+1-2 = 2*A-1-0 by omega]
  exact Lvec_symm A 0 (by omega)

namespace BLetter
variable {A : ℕ}

def top (i : Fin A) : ℕ := if i.val + 1 = A then 1 else 0
def mid (i : Fin A) : ℕ := if i.val = 0 then 1 else 2
def bot (i : Fin A) : ℕ := if i.val = 0 then 1 else 0
def chain (i : Fin A) : Bool := if i.val + 1 < A then true else false
def single (i : Fin A) : Bool := if i.val = 0 then true else false

theorem chain_row (i j : Fin A) : rowC top chain 1 i j.val =
    (if i.val = j.val then 1 else 0) + (if i.val + 1 = j.val then 1 else 0) := by
  have hiA := i.isLt
  have hjA := j.isLt
  have htop : top i = if i.val + 1 = A then 1 else 0 := rfl
  have hchain : bit (chain i) = if i.val + 1 < A then 1 else 0 := by
    unfold bit chain; split <;> simp_all
  unfold rowC
  rw [htop, hchain]
  split_ifs <;> omega

theorem single_row (i j : Fin A) : rowC mid single 0 i j.val =
    if i.val = 0 then bot j else 0 := by
  unfold rowC mid bit single bot
  split_ifs <;> simp_all <;> omega

theorem chain_real : realisedMask (t := 1) (top (A := A)) (mid (A := A)) (chain (A := A)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; unfold top; split <;> omega
  · intro i; unfold top lowIn upIn; split_ifs <;> omega
  · intro i; unfold top lowIn upIn chain bit; split_ifs <;> simp_all <;> omega
  · intro i _ hi; exact if_pos hi
  · intro i; unfold top; split <;> omega
  · funext j
    unfold targetOf
    simp only [chain_row, sum_add_distrib, sum_ite_val, if_pos j.isLt]
    rw [show (∑ i : Fin A, if i.val + 1 = j.val then 1 else 0) =
        ∑ i : Fin A, if i.val = j.val - 1 then (if j.val = 0 then 0 else 1) else 0 by
          apply sum_congr rfl; intro i _; split_ifs <;> omega,
        sum_ite_val, if_pos (by omega)]
    unfold mid; split_ifs <;> omega

theorem single_real : realisedMask (t := 0) (mid (A := A)) (bot (A := A)) (single (A := A)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; unfold mid; split <;> omega
  · intro i; unfold mid lowIn upIn; split_ifs <;> omega
  · intro i; unfold mid lowIn upIn single bit; split_ifs <;> simp_all <;> omega
  · intro i; unfold mid; split <;> omega
  · intro i; unfold mid single; split <;> simp
  · funext j; unfold targetOf
    simp only [single_row, sum_ite_val]
    rw [if_pos (show 0 < A from by have h := j.isLt; omega)]

theorem central_unique (ha : 2 ≤ A) {s z y : Fin A → ℕ} {u v : Fin A → Bool}
    (hs : pref s A = 1) (h : realisedMask (t := 1) s z u)
    (g : realisedMask (t := 0) z y v) :
    s = top ∧ u = chain ∧ z = mid ∧ v = single ∧ y = bot := by
  let a : Fin A := ⟨A-1, by omega⟩
  have av : a.val = A-1 := rfl
  have ht := h.2.1 a
  unfold lowIn upIn at ht
  rw [if_neg (by omega : ¬a.val + 1 < A), if_pos (by omega)] at ht
  have hp := pref_succ s a.isLt
  rw [show a.val+1 = A by omega, hs] at hp
  have es : s = top := by
    funext i; unfold top; split
    · have e : i = a := Fin.ext (by omega)
      subst i
      have hsa : s a = s ⟨a.val, a.isLt⟩ := by rw [Fin.eta]
      omega
    · have hl := pref_mono (s := s) (show i.val+1 ≤ a.val by omega)
      rw [pref_succ s i.isLt] at hl
      have hsa : s a = s ⟨a.val, a.isLt⟩ := by rw [Fin.eta]
      have hsi : s i = s ⟨i.val, i.isLt⟩ := by rw [Fin.eta]
      omega
  subst s
  have eu : u = chain := by
    funext i; unfold chain; split
    · exact h.2.2.2.1 i (if_neg (by omega)) (by unfold upIn; omega)
    · have he := h.2.2.1 i
      rw [if_pos (by unfold lowIn; omega), if_neg (by unfold upIn; omega),
          top, if_pos (by omega)] at he
      exact (bit_eq_zero_iff _).mp (by omega)
  subst u
  have ez := h.2.2.2.2.2.symm.trans chain_real.2.2.2.2.2
  subst z
  have ev : v = single := by
    funext i; unfold single; split
    · have he := g.2.2.1 i
      rw [if_neg (by unfold lowIn; omega), if_pos (by unfold upIn; omega),
          mid, if_pos (by omega)] at he
      exact (bit_eq_one_iff _).mp (by omega)
    · exact g.2.2.2.2.1 i (if_neg (by omega))
  subst v
  exact ⟨rfl,rfl,rfl,rfl,g.2.2.2.2.2.symm.trans single_real.2.2.2.2.2⟩

theorem central_counts (ha : 2 ≤ A) :
    pref (mid (A := A)) A = 2*A-1 ∧ pref (bot (A := A)) A = 1 := by
  have h : pref (top (A := A)) A = 1 := by
    rw [pref_full]; unfold top
    simp_rw [show ∀ i : Fin A, i.val+1 = A ↔ i.val = A-1 by intro i; omega]
    rw [sum_ite_val, if_pos (by omega)]
  have e := lemmaP_total (chain_real (A := A))
  have f := lemmaP_total (single_real (A := A))
  omega

section Ports
variable {w : ℕ}

/-- Shifting the old pair with zero key by one cell: the new pair joins `0` and the old `free+1`, so the coordinate sum of every non-free pair is `w-2`. -/
def leftMap (x : Fin w) : Fin w :=
  if x.val = w-1 then x else ⟨w-2-x.val, by have h := x.isLt; omega⟩

def rightMap (x : Fin w) : Fin w :=
  if h0 : x.val = 0 then x else ⟨w-x.val, by have h := x.isLt; omega⟩

def leftPair (hw : w % 2 = 1) : Pairing w where
  σ := leftMap
  free := ⟨w-1, by omega⟩
  hσinv := by
    have hw1 : 1 ≤ w := by omega
    intro x
    have hx := x.isLt
    apply Fin.ext
    simp only [leftMap]
    split_ifs <;> simp_all <;> omega
  hfixed := by
    have hw1 : 1 ≤ w := by omega
    intro x
    have hx := x.isLt
    rw [Fin.ext_iff, Fin.ext_iff]
    unfold leftMap; split <;> simp_all <;> omega
  hfree := by simp [leftMap]

def rightPair (hw : w % 2 = 1) : Pairing w where
  σ := rightMap
  free := ⟨0, by omega⟩
  hσinv := by
    have hw1 : 1 ≤ w := by omega
    intro x
    have hx := x.isLt
    apply Fin.ext
    simp only [rightMap]
    split_ifs <;> simp_all <;> omega
  hfixed := by
    have hw1 : 1 ≤ w := by omega
    intro x
    have hx := x.isLt
    rw [Fin.ext_iff, Fin.ext_iff]
    unfold rightMap; split <;> simp_all <;> omega
  hfree := by simp [rightMap]

theorem mirror_pair (hw : w % 2 = 1) (x : Fin w) :
    ((rightPair hw).σ ⟨w-1-x.val, by have h := x.isLt; omega⟩).val =
      w-1-((leftPair hw).σ x).val := by
  have hx := x.isLt
  simp only [rightPair, leftPair, rightMap, leftMap]
  split_ifs <;> simp_all <;> omega

theorem width_odd (ha : 2 ≤ A) : Lvec A 0 % 2 = 1 := by
  rw [Lvec_lt (by omega : 0 < A)]; split <;> omega

theorem through (ha : 2 ≤ A) :
    (leftPair (width_odd ha)).free.val = Lvec A 0 - 1 ∧
    (rightPair (width_odd ha)).free.val = 0 ∧
    (leftPair (width_odd ha)).free ≠ (rightPair (width_odd ha)).free := by
  refine ⟨rfl,rfl,?_⟩
  have hge := Lvec_ge A 0
  intro heq
  have hv := congrArg Fin.val heq
  change Lvec A 0 - 1 = 0 at hv
  omega
end Ports

#print axioms tbSpec_left
#print axioms tbSpec_central
#print axioms tbSpec_right
#print axioms tbHeight_end
#print axioms chain_row
#print axioms single_row
#print axioms chain_real
#print axioms single_real
#print axioms central_unique
#print axioms central_counts
#print axioms leftPair
#print axioms rightPair
#print axioms mirror_pair
#print axioms width_odd
#print axioms through

end BLetter
end ConjAW
