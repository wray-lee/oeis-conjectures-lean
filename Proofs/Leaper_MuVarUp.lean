import Proofs.Leaper_ListCycle
import Proofs.Leaper_Bridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Upper bound for Conjecture 2: two tours at `n = 2(a + b)`

For coprime `a b` with `2 ≤ a` and `a + 2 ≤ b`, `Pi(a, b, 2s)` (`s = a + b`) carries
two distinct tours, so `muVar a b ≤ 2(a + b)`.  For `p ∈ {a, a + 1}` the tour list is
`L(p) = seg1 ++ seg2` with

- `seg1 = [(p + (k+1)a) % s | k < s]` (the `I1 = [0, s)` Lemma-1 cycle with the edge
  `(p, p+a)` deleted),
- `seg2 = [s + ((p-a + k(s-1)a) % s) | k < s]` (the `I2 = [s, 2s)` Lemma-1 cycle, stepped
  by `-a`, with the edge `(s + (p-a), s + p)` deleted),

closed by the junction edge `(p, s + (p-a))` of length `b` and the closing edge
`(s + p, p + a)` of length `b`.  The distinguishing edge is `(a, 2a)`: it lies in
`Tour(a+1)` but not in `Tour(a)`, which deletes it.
-/

namespace Leaper

open SimpleGraph

variable {a b : ℕ}

/-- Segment 1 vertex at index `k`: `(p + (k+1)a) % s` in `I1`. `a` is explicit since
it is determined by the formula, not by the type. -/
def f1 (a s p : ℕ) (hs : 0 < s) (k : Fin s) : Fin (2 * s) :=
  ⟨(p + (k.1 + 1) * a) % s, by have h := Nat.mod_lt (p + (k.1 + 1) * a) hs; omega⟩

/-- Segment 2 vertex at index `k`: `s + ((p-a + k(s-1)a) % s)` in `I2` (step `-a`). -/
def f2 (a s p : ℕ) (hs : 0 < s) (k : Fin s) : Fin (2 * s) :=
  ⟨s + ((p - a + k.1 * ((s - 1) * a)) % s),
    by have h := Nat.mod_lt (p - a + k.1 * ((s - 1) * a)) hs; omega⟩

/-- The tour list `L(p) = seg1 ++ seg2`. -/
def Llist (a s p : ℕ) (hs : 0 < s) : List (Fin (2 * s)) :=
  List.ofFn (f1 a s p hs) ++ List.ofFn (f2 a s p hs)

/-- Adjacency in `piGraph` from a value equation. -/
theorem adj_of_val {n : ℕ} {u v : Fin n} (hne : u ≠ v)
    (h : u.val + a = v.val ∨ v.val + a = u.val ∨ u.val + b = v.val ∨ v.val + b = u.val) :
    (piGraph a b n).Adj u v :=
  piGraph_adj.mpr ⟨hne, h⟩

/-- `((s-1 : ℕ) : ZMod s) = -1`. -/
theorem zmod_sub_one {s : ℕ} (hs0 : 0 < s) : ((s - 1 : ℕ) : ZMod s) = -1 := by
  rw [Nat.cast_sub hs0, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- `(x + s * y) % s = x % s`. -/
theorem mod_add_mul_self (s x y : ℕ) : (x + s * y) % s = x % s := by
  have h : (((x + s * y) % s : ℕ) : ZMod s) = ((x % s : ℕ) : ZMod s) := by
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero]
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at h2

/-- `((s-1) * a) % s = s - a`. -/
theorem mul_sub_one_mod {s : ℕ} (hs0 : 0 < s) (ha0 : 0 < a) (hsa : a ≤ s) :
    ((s - 1) * a) % s = s - a := by
  have hsm1 := zmod_sub_one hs0
  have h1 : ((((s - 1) * a : ℕ)) : ZMod s) = ((s - a : ℕ) : ZMod s) := by
    rw [Nat.cast_mul, hsm1, Nat.cast_sub hsa, ZMod.natCast_self, zero_sub]
    ring
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : s - a < s)] at h2
  exact h2

/-- The last segment-2 residue: `(p-a + (s-1)(s-1)a) % s = p`. -/
theorem seg2_last_mod {s p : ℕ} (hs0 : 0 < s) (hap : a ≤ p) (hps : p < s) :
    (p - a + (s - 1) * ((s - 1) * a)) % s = p := by
  have hsm1 := zmod_sub_one hs0
  have hm : ((((s - 1) * a : ℕ)) : ZMod s) = -(a : ZMod s) := by
    rw [Nat.cast_mul, hsm1]; ring
  have hqp : ((p - a : ℕ) : ZMod s) + (a : ZMod s) = (p : ZMod s) := by
    have h : p - a + a = p := by omega
    calc ((p - a : ℕ) : ZMod s) + (a : ZMod s) = (((p - a) + a : ℕ) : ZMod s) := by
          rw [Nat.cast_add]
      _ = (p : ZMod s) := by rw [h]
  have hcast : (((p - a + (s - 1) * ((s - 1) * a)) % s : ℕ) : ZMod s) = (p : ZMod s) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hsm1, hm]
    have e : (-1 : ZMod s) * (-(a : ZMod s)) = (a : ZMod s) := by ring
    rw [e]; exact hqp
  have h2 := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt hps] at h2
  exact h2

/-- One `t`-step modulo `s = a + b` changes the value by `a` or `b` in some direction. -/
theorem mod_step_gen {s t x : ℕ} (hs : s = a + b) (hx : x < s)
    (ht : t = a ∨ t = b ∨ t + a = s ∨ t + b = s) :
    x + a = (x + t) % s ∨ (x + t) % s + a = x ∨ x + b = (x + t) % s ∨ (x + t) % s + b = x := by
  by_cases h : x + t < s
  · rw [Nat.mod_eq_of_lt h]
    rcases ht with rfl | rfl | ht | ht
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have htb : t = b := by omega
      subst htb
      exact Or.inr (Or.inr (Or.inl rfl))
    · have hta : t = a := by omega
      subst hta
      exact Or.inl rfl
  · have e : (x + t) % s = x + t - s := by
      rw [Nat.mod_eq_sub_mod (by omega : s ≤ x + t)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    rcases ht with rfl | rfl | ht | ht
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · have htb : t = b := by omega
      subst htb
      exact Or.inr (Or.inl (by omega))
    · have hta : t = a := by omega
      subst hta
      exact Or.inr (Or.inr (Or.inr (by omega)))

/-- A nontrivial step modulo `s` moves the residue. -/
theorem mod_step_ne {s t x : ℕ} (ht0 : 0 < t) (hts : t < s) (hx : x < s) :
    (x + t) % s ≠ x := by
  intro hcon
  by_cases h : x + t < s
  · rw [Nat.mod_eq_of_lt h] at hcon; omega
  · have e : (x + t) % s = x + t - s := by
      rw [Nat.mod_eq_sub_mod (by omega : s ≤ x + t)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hcon; omega

/-- Cancellation of the unit `(a : ZMod s)` on the right. -/
theorem zmod_cancel_mul_a {s : ℕ} (hcop_as : Nat.Coprime a s) {x y : ZMod s}
    (h : x * (a : ZMod s) = y * (a : ZMod s)) : x = y := by
  have hinv := congrArg (fun z : ZMod s => z * (a : ZMod s)⁻¹) h
  simp only [mul_assoc, ZMod.coe_mul_inv_eq_one a hcop_as, mul_one] at hinv
  exact hinv

/-- Equality of residues below `s` from equality in `ZMod s`. -/
theorem nat_eq_of_zmod_eq {s x y : ℕ} (hx : x < s) (hy : y < s)
    (h : (x : ZMod s) = (y : ZMod s)) : x = y := by
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2

/-- `k * a = 0` in `ZMod s` with `k < s` forces `k = 0`. -/
theorem eq_zero_of_mul_a_eq_zero {s k : ℕ} (hs0 : 0 < s) (hcop_as : Nat.Coprime a s) (hk : k < s)
    (h : (k : ZMod s) * (a : ZMod s) = 0) : k = 0 := by
  have h0 : (k : ZMod s) = 0 :=
    zmod_cancel_mul_a hcop_as
      (show (k : ZMod s) * (a : ZMod s) = (0 : ZMod s) * (a : ZMod s) by simpa using h)
  exact nat_eq_of_zmod_eq hk hs0 (by rw [Nat.cast_zero]; exact h0)

/-- `k ↦ (p + (k+1)a) % s` is injective on `Fin s`. -/
theorem inj_f1nat {s p : ℕ} (hcop_as : Nat.Coprime a s) :
    Function.Injective (fun k : Fin s => (p + (k.1 + 1) * a) % s) := by
  intro i j hij
  have e : ∀ k : Fin s, (((p + (k.1 + 1) * a) % s : ℕ) : ZMod s) =
      (p : ZMod s) + (((k.1 : ZMod s) + 1) * (a : ZMod s)) := by
    intro k
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hcast : ((i.1 : ZMod s) + 1) * (a : ZMod s) = ((j.1 : ZMod s) + 1) * (a : ZMod s) := by
    have h2 := congrArg (fun t : ℕ => (t : ZMod s)) hij
    rw [e i, e j] at h2
    exact add_left_cancel_iff.mp h2
  have h3 : (i.1 : ZMod s) + 1 = (j.1 : ZMod s) + 1 := zmod_cancel_mul_a hcop_as hcast
  have h4 : (i.1 : ZMod s) = (j.1 : ZMod s) := add_right_cancel_iff.mp h3
  exact Fin.ext (nat_eq_of_zmod_eq i.2 j.2 h4)

/-- `k ↦ (c + k(s-1)a) % s` is injective on `Fin s`. -/
theorem inj_f2nat {s c : ℕ} (hs0 : 0 < s) (hcop_as : Nat.Coprime a s) :
    Function.Injective (fun k : Fin s => (c + k.1 * ((s - 1) * a)) % s) := by
  have hsm1 := zmod_sub_one hs0
  intro i j hij
  have e : ∀ k : Fin s, (((c + k.1 * ((s - 1) * a)) % s : ℕ) : ZMod s) =
      (c : ZMod s) + (k.1 : ZMod s) * (-(a : ZMod s)) := by
    intro k
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    rw [hsm1]; ring
  have hcast : (i.1 : ZMod s) * (-(a : ZMod s)) = (j.1 : ZMod s) * (-(a : ZMod s)) := by
    have h2 := congrArg (fun t : ℕ => (t : ZMod s)) hij
    rw [e i, e j] at h2
    exact add_left_cancel_iff.mp h2
  have h5 : (i.1 : ZMod s) * (a : ZMod s) = (j.1 : ZMod s) * (a : ZMod s) := by
    rw [mul_neg, mul_neg] at hcast; exact neg_inj.mp hcast
  exact Fin.ext (nat_eq_of_zmod_eq i.2 j.2 (zmod_cancel_mul_a hcop_as h5))

theorem ofFn_ne_nil {α : Type*} {n : ℕ} {f : Fin n → α} (hn : 0 < n) : List.ofFn f ≠ [] := by
  intro hnil
  have h := congrArg List.length hnil
  simp only [List.length_ofFn, List.length_nil] at h
  omega

theorem nodup_ofFn_f1 {s p : ℕ} (hs0 : 0 < s) (hcop_as : Nat.Coprime a s) :
    (List.ofFn (f1 a s p hs0)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_ofFn] at hij
  have hi' : i.1 < s := by
    have h := i.2
    simp only [List.length_ofFn] at h
    exact h
  have hj' : j.1 < s := by
    have h := j.2
    simp only [List.length_ofFn] at h
    exact h
  have hval : (fun k : Fin s => (p + (k.1 + 1) * a) % s) ⟨i.1, hi'⟩ =
      (fun k : Fin s => (p + (k.1 + 1) * a) % s) ⟨j.1, hj'⟩ :=
    congrArg Fin.val hij
  have h2 := inj_f1nat (s := s) (p := p) hcop_as hval
  exact Fin.ext (congrArg (fun x : Fin s => x.1) h2)

theorem nodup_ofFn_f2 {s p : ℕ} (hs0 : 0 < s) (hcop_as : Nat.Coprime a s) :
    (List.ofFn (f2 a s p hs0)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_ofFn] at hij
  have hi' : i.1 < s := by
    have h := i.2
    simp only [List.length_ofFn] at h
    exact h
  have hj' : j.1 < s := by
    have h := j.2
    simp only [List.length_ofFn] at h
    exact h
  have hval : (fun k : Fin s => (p - a + k.1 * ((s - 1) * a)) % s) ⟨i.1, hi'⟩ =
      (fun k : Fin s => (p - a + k.1 * ((s - 1) * a)) % s) ⟨j.1, hj'⟩ := by
    show (p - a + i.1 * ((s - 1) * a)) % s = (p - a + j.1 * ((s - 1) * a)) % s
    have hvv := congrArg Fin.val hij
    have e1 : ((f2 a s p hs0 ⟨i.1, hi'⟩).val) = s + ((p - a + i.1 * ((s - 1) * a)) % s) := rfl
    have e2 : ((f2 a s p hs0 ⟨j.1, hj'⟩).val) = s + ((p - a + j.1 * ((s - 1) * a)) % s) := rfl
    rw [e1, e2] at hvv
    exact Nat.add_left_cancel hvv
  have h2 := inj_f2nat (s := s) (c := p - a) hs0 hcop_as hval
  exact Fin.ext (congrArg (fun x : Fin s => x.1) h2)

/-- Segment 1 is a chain in `piGraph a b (2s)`. -/
theorem seg1_chain {s p : ℕ} (hs : s = a + b) (hs0 : 0 < s) (ha0 : 0 < a) (hb0 : 0 < b)
    (hcop_as : Nat.Coprime a s) :
    (List.ofFn (f1 a s p hs0)).IsChain (piGraph a b (2 * s)).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  have has : a < s := by omega
  have hx : (p + (i + 1) * a) % s < s := Nat.mod_lt _ hs0
  have hstep : (p + (i + 2) * a) % s = ((p + (i + 1) * a) % s + a) % s := by
    rw [show p + (i + 2) * a = (p + (i + 1) * a) + a from by ring]
    exact (Nat.mod_add_mod _ _ _).symm
  apply adj_of_val
  · intro hcon
    have hv : (p + (i + 1) * a) % s = (p + (i + 2) * a) % s := congrArg Fin.val hcon
    rw [hstep] at hv
    exact mod_step_ne ha0 has hx hv.symm
  · have hgen := mod_step_gen (s := s) (t := a) (x := (p + (i + 1) * a) % s) hs hx (Or.inl rfl)
    rw [← hstep] at hgen
    exact hgen

/-- Segment 2 is a chain in `piGraph a b (2s)`. -/
theorem seg2_chain {s p : ℕ} (hs : s = a + b) (hs0 : 0 < s) (ha0 : 0 < a) (hb0 : 0 < b)
    (hcop_as : Nat.Coprime a s) :
    (List.ofFn (f2 a s p hs0)).IsChain (piGraph a b (2 * s)).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  have has : a < s := by omega
  have hx : (p - a + i * ((s - 1) * a)) % s < s := Nat.mod_lt _ hs0
  have hstep : (p - a + (i + 1) * ((s - 1) * a)) % s =
      ((p - a + i * ((s - 1) * a)) % s + (s - a)) % s := by
    have e1 : p - a + (i + 1) * ((s - 1) * a) = (p - a + i * ((s - 1) * a)) + ((s - 1) * a) := by
      ring
    rw [e1, Nat.add_mod, mul_sub_one_mod hs0 ha0 (by omega)]
  apply adj_of_val
  · intro hcon
    have hv : s + ((p - a + i * ((s - 1) * a)) % s) =
        s + ((p - a + (i + 1) * ((s - 1) * a)) % s) := congrArg Fin.val hcon
    have hv2 : ((p - a + i * ((s - 1) * a)) % s) = ((p - a + (i + 1) * ((s - 1) * a)) % s) :=
      Nat.add_left_cancel hv
    rw [hstep] at hv2
    exact mod_step_ne (by omega : 0 < s - a) (by omega : s - a < s) hx hv2.symm
  · have hgen := mod_step_gen (s := s) (t := s - a) (x := (p - a + i * ((s - 1) * a)) % s) hs hx
      (Or.inr (Or.inr (Or.inl (by omega))))
    rw [← hstep] at hgen
    show s + ((p - a + i * ((s - 1) * a)) % s) + a = s + ((p - a + (i + 1) * ((s - 1) * a)) % s) ∨
      s + ((p - a + (i + 1) * ((s - 1) * a)) % s) + a = s + ((p - a + i * ((s - 1) * a)) % s) ∨
      s + ((p - a + i * ((s - 1) * a)) % s) + b = s + ((p - a + (i + 1) * ((s - 1) * a)) % s) ∨
      s + ((p - a + (i + 1) * ((s - 1) * a)) % s) + b = s + ((p - a + i * ((s - 1) * a)) % s)
    rcases hgen with h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem length_Llist {s p : ℕ} (hs0 : 0 < s) : (Llist a s p hs0).length = 2 * s := by
  unfold Llist
  rw [List.length_append, List.length_ofFn, List.length_ofFn]
  omega

theorem ne_nil_Llist {s p : ℕ} (hs0 : 0 < s) : Llist a s p hs0 ≠ [] := by
  intro hnil
  have h := congrArg List.length hnil
  rw [length_Llist hs0] at h
  simp only [List.length_nil] at h
  omega

theorem nodup_Llist {s p : ℕ} (hs0 : 0 < s) (hcop_as : Nat.Coprime a s) :
    (Llist a s p hs0).Nodup := by
  unfold Llist
  rw [List.nodup_append]
  refine ⟨nodup_ofFn_f1 hs0 hcop_as, nodup_ofFn_f2 hs0 hcop_as, ?_⟩
  intro x hx y hy hxy
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hy
  have hv : (p + (k.1 + 1) * a) % s = s + ((p - a + k'.1 * ((s - 1) * a)) % s) :=
    congrArg Fin.val hxy
  have hlt := Nat.mod_lt (p + (k.1 + 1) * a) hs0
  omega

theorem Llist_getElem_val_left {s p j : ℕ} (hs0 : 0 < s) (hj : j < s)
    (hjL : j < (Llist a s p hs0).length) :
    ((Llist a s p hs0)[j]'hjL).val = (p + (j + 1) * a) % s := by
  have h1 : (List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0)).length = 2 * s := by
    rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega
  have hjL2 : j < (List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0)).length := by
    rw [h1]; rw [length_Llist hs0] at hjL; omega
  have heq : (List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0))[j]'hjL2 =
      f1 a s p hs0 ⟨j, hj⟩ := by
    apply Fin.ext
    have hg := List.getElem_append_left (as := List.ofFn (f1 a s p hs0)) (bs := List.ofFn (f2 a s p hs0)) (i := j)
      (by rw [List.length_ofFn]; exact hj) (h' := hjL2)
    rw [hg, List.getElem_ofFn]
  show ((List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0))[j]'hjL2).val = (p + (j + 1) * a) % s
  rw [heq]
  show (p + (j + 1) * a) % s = (p + (j + 1) * a) % s
  rfl

theorem Llist_getElem_val_right {s p j : ℕ} (hs0 : 0 < s) (hj : s ≤ j)
    (hjL : j < (Llist a s p hs0).length) :
    ((Llist a s p hs0)[j]'hjL).val = s + ((p - a + (j - s) * ((s - 1) * a)) % s) := by
  have h1 : (List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0)).length = 2 * s := by
    rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega
  have hjL2 : j < (List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0)).length := by
    rw [h1]; rw [length_Llist hs0] at hjL; omega
  have heq : (List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0))[j]'hjL2 =
      f2 a s p hs0 ⟨j - s, by
        have hjs : j < 2 * s := by rw [length_Llist hs0] at hjL; omega
        omega⟩ := by
    apply Fin.ext
    have hg := List.getElem_append_right (as := List.ofFn (f1 a s p hs0)) (bs := List.ofFn (f2 a s p hs0)) (i := j)
      (by rw [List.length_ofFn]; exact hj) (h₂ := hjL2)
    rw [hg]; simp only [List.length_ofFn, List.getElem_ofFn]
  show ((List.ofFn (f1 a s p hs0) ++ List.ofFn (f2 a s p hs0))[j]'hjL2).val =
    s + ((p - a + (j - s) * ((s - 1) * a)) % s)
  rw [heq]
  show s + ((p - a + (j - s) * ((s - 1) * a)) % s) = s + ((p - a + (j - s) * ((s - 1) * a)) % s)
  rfl

theorem seg1_getLast_val {s p : ℕ} (hs0 : 0 < s) (hps : p < s)
    (hne : List.ofFn (f1 a s p hs0) ≠ []) :
    ((List.ofFn (f1 a s p hs0)).getLast hne).val = p := by
  have hlast : (List.ofFn (f1 a s p hs0)).getLast hne = f1 a s p hs0 ⟨s - 1, by omega⟩ := by
    simp only [List.getLast_eq_getElem hne, List.length_ofFn, List.getElem_ofFn]
  rw [hlast]
  show (p + ((s - 1) + 1) * a) % s = p
  rw [show (s - 1) + 1 = s from by omega, mod_add_mul_self, Nat.mod_eq_of_lt hps]

theorem seg2_head_val {s p : ℕ} (hs0 : 0 < s) (hps : p < s)
    (hne : List.ofFn (f2 a s p hs0) ≠ []) :
    ((List.ofFn (f2 a s p hs0)).head hne).val = s + (p - a) := by
  rw [List.head_eq_getElem_zero, List.getElem_ofFn]
  show s + ((p - a + 0 * ((s - 1) * a)) % s) = s + (p - a)
  rw [zero_mul, add_zero, Nat.mod_eq_of_lt (by omega : p - a < s)]

theorem head_Llist_val {s p : ℕ} (hs0 : 0 < s) (hne : Llist a s p hs0 ≠ []) :
    ((Llist a s p hs0).head hne).val = (p + a) % s := by
  have hne1 : List.ofFn (f1 a s p hs0) ≠ [] := ofFn_ne_nil hs0
  have h0 : (Llist a s p hs0).head hne = (Llist a s p hs0)[0]'(by rw [length_Llist hs0]; omega) :=
    List.head_eq_getElem_zero hne
  rw [h0, Llist_getElem_val_left hs0 (by omega) (by rw [length_Llist hs0]; omega)]
  show (p + (0 + 1) * a) % s = (p + a) % s
  rw [zero_add, one_mul]

theorem getLast_Llist_val {s p : ℕ} (hs0 : 0 < s) (hap : a ≤ p) (hps : p < s)
    (hne : Llist a s p hs0 ≠ []) :
    ((Llist a s p hs0).getLast hne).val = s + p := by
  have hne2 : List.ofFn (f2 a s p hs0) ≠ [] := ofFn_ne_nil hs0
  have hlast : (Llist a s p hs0).getLast hne = f2 a s p hs0 ⟨s - 1, by omega⟩ := by
    simp only [Llist, List.getLast_append_of_right_ne_nil (List.ofFn (f1 a s p hs0)) (List.ofFn (f2 a s p hs0)) hne2, List.getLast_eq_getElem, List.length_ofFn, List.getElem_ofFn]
  rw [hlast]
  show s + ((p - a + (s - 1) * ((s - 1) * a)) % s) = s + p
  rw [seg2_last_mod hs0 hap hps]

/-- The full list `L(p)` is a chain when `a ≤ p < b`. -/
theorem chain_Llist {s p : ℕ} (hs : s = a + b) (hs0 : 0 < s) (ha0 : 0 < a) (hb0 : 0 < b)
    (hcop_as : Nat.Coprime a s) (hap : a ≤ p) (hpb : p < b) :
    (Llist a s p hs0).IsChain (piGraph a b (2 * s)).Adj := by
  have hps : p < s := by omega
  have hne1 : List.ofFn (f1 a s p hs0) ≠ [] := ofFn_ne_nil hs0
  have hne2 : List.ofFn (f2 a s p hs0) ≠ [] := ofFn_ne_nil hs0
  unfold Llist
  apply isChain_append_of_adj hne1 hne2 (seg1_chain hs hs0 ha0 hb0 hcop_as)
    (seg2_chain hs hs0 ha0 hb0 hcop_as)
  apply adj_of_val
  · intro hcon
    have hv := congrArg Fin.val hcon
    rw [seg1_getLast_val hs0 hps hne1, seg2_head_val hs0 hps hne2] at hv
    omega
  · rw [seg1_getLast_val hs0 hps hne1, seg2_head_val hs0 hps hne2]
    exact Or.inr (Or.inr (Or.inl (by omega)))

/-- The closing adjacency for `L(p)` when `a ≤ p < b`. -/
theorem close_Llist {s p : ℕ} (hs : s = a + b) (hs0 : 0 < s) (hap : a ≤ p) (hpb : p < b)
    (hne : Llist a s p hs0 ≠ []) :
    (piGraph a b (2 * s)).Adj ((Llist a s p hs0).getLast hne) ((Llist a s p hs0).head hne) := by
  have hps : p < s := by omega
  have hpas : p + a < s := by omega
  apply adj_of_val
  · intro hcon
    have hv := congrArg Fin.val hcon
    rw [getLast_Llist_val hs0 hap hps hne, head_Llist_val hs0 hne,
      Nat.mod_eq_of_lt hpas] at hv
    omega
  · rw [getLast_Llist_val hs0 hap hps hne, head_Llist_val hs0 hne, Nat.mod_eq_of_lt hpas]
    exact Or.inr (Or.inr (Or.inr (by omega)))

/-- `cycleEdges (L p)` is a tour. -/
theorem isTour_Llist {s p : ℕ} (hs : s = a + b) (hs0 : 0 < s) (ha2 : 2 ≤ a) (hb2 : a + 2 ≤ b)
    (hcop_as : Nat.Coprime a s) (hap : a ≤ p) (hpb : p < b)
    (hne : Llist a s p hs0 ≠ []) (hchain : (Llist a s p hs0).IsChain (piGraph a b (2 * s)).Adj)
    (hclose : (piGraph a b (2 * s)).Adj ((Llist a s p hs0).getLast hne) ((Llist a s p hs0).head hne)) :
    IsTour (piGraph a b (2 * s)) (cycleEdges (Llist a s p hs0) hne hchain hclose) :=
  isTour_of_listCycle hne hchain hclose (nodup_Llist hs0 hcop_as) (length_Llist hs0) (by omega)

/-- Consecutive entries of a list form an infix. -/
theorem infix_pair_getElem {α : Type*} (l : List α) (i : ℕ) (h : i + 1 < l.length) :
    [l[i]'(by omega), l[i + 1]'h] <:+: l := by
  have hsplit : l = l.take i ++ [l[i]'(by omega), l[i + 1]'h] ++ l.drop (i + 2) := by
    conv_lhs => rw [← List.take_append_drop i l, ← List.take_append_drop 2 (l.drop i)]
    have htake2 : (l.drop i).take 2 = [l[i]'(by omega), l[i + 1]'h] := by
      apply List.ext_getElem
      · simp [List.length_take]; omega
      · intro j hj1 hj2
        have hj : j < 2 := by
          have h2 : ([l[i]'(by omega), l[i + 1]'h] : List α).length = 2 := rfl
          omega
        interval_cases j
        · simp [List.getElem_take, List.getElem_drop]
        · simp [List.getElem_take, List.getElem_drop]
    rw [htake2, List.append_assoc, List.drop_drop]
  exact ⟨l.take i, l.drop (i + 2), hsplit.symm⟩

/-- An infix pair is a pair of consecutive entries. -/
theorem exists_getElem_of_infix_pair {α : Type*} {l : List α} {u v : α} (h : [u, v] <:+: l) :
    ∃ k, ∃ (hk : k < l.length), ∃ (hk1 : k + 1 < l.length), l[k] = u ∧ l[k + 1] = v := by
  obtain ⟨k, hklen, hk⟩ := List.infix_iff_getElem?.mp h
  have hklen2 : k + 2 ≤ l.length := by
    have h2 := hklen
    simp only [List.length_cons, List.length_singleton] at h2
    omega
  have hkL : k < l.length := by omega
  have hkL1 : k + 1 < l.length := by omega
  refine ⟨k, hkL, hkL1, ?_, ?_⟩
  · have h0 := hk 0 (by simp)
    rw [zero_add, List.getElem?_eq_getElem hkL] at h0
    exact Option.some.inj h0
  · have h1 := hk 1 (by simp)
    rw [show (1 : ℕ) + k = k + 1 from Nat.add_comm 1 k, List.getElem?_eq_getElem hkL1] at h1
    exact Option.some.inj h1

theorem muVar_le_conj2 (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hcop : Nat.Coprime a b) :
    muVar a b ≤ ((2 * (a + b) : ℕ) : WithTop ℕ) := by
  have hs0 : 0 < a + b := by omega
  haveI : NeZero (a + b) := ⟨by omega⟩
  have hcop_as : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hcop
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have has : a < a + b := by omega
  have h2as : 2 * a < a + b := by omega
  have hsm1 : (((a + b) - 1 : ℕ) : ZMod (a + b)) = -1 := zmod_sub_one hs0
  have hne1 := ne_nil_Llist (a := a) (s := a + b) (p := a) hs0
  have hchain1 := chain_Llist rfl hs0 ha0 hb0 hcop_as le_rfl (by omega)
  have hclose1 := close_Llist rfl hs0 le_rfl (by omega) hne1
  have hne2 := ne_nil_Llist (a := a) (s := a + b) (p := a + 1) hs0
  have hchain2 := chain_Llist (p := a + 1) rfl hs0 ha0 hb0 hcop_as (by omega) (by omega)
  have hclose2 := close_Llist rfl hs0 (by omega) (by omega) hne2
  have htour1 := isTour_Llist rfl hs0 ha hab hcop_as le_rfl (by omega) hne1 hchain1 hclose1
  have htour2 := isTour_Llist rfl hs0 ha hab hcop_as (by omega) (by omega) hne2 hchain2 hclose2
  -- The position of the value `a` in segment 1 of `L(a+1)`: `k0 * a ≡ -1`.
  have hk0ex : ∃ k0 : ℕ, k0 < a + b ∧ 0 < k0 ∧ (k0 * a) % (a + b) = (a + b) - 1 := by
    set u := ZMod.unitOfCoprime a hcop_as with hu_def
    set kz : ZMod (a + b) := (-1) * ((u⁻¹ : (ZMod (a + b))ˣ) : ZMod (a + b)) with hkz
    have hu1 : ((u⁻¹ : (ZMod (a + b))ˣ) : ZMod (a + b)) * (a : ZMod (a + b)) = 1 := by
      have h : ((u⁻¹ : (ZMod (a + b))ˣ) : ZMod (a + b)) *
          ((u : (ZMod (a + b))ˣ) : ZMod (a + b)) = 1 := Units.inv_mul u
      rw [hu_def, ZMod.coe_unitOfCoprime] at h
      exact h
    have hkza : kz * (a : ZMod (a + b)) = -1 := by
      rw [hkz]
      calc (-1) * ((u⁻¹ : (ZMod (a + b))ˣ) : ZMod (a + b)) * (a : ZMod (a + b))
          = -(((u⁻¹ : (ZMod (a + b))ˣ) : ZMod (a + b)) * (a : ZMod (a + b))) := by ring
        _ = -1 := by rw [hu1]
    refine ⟨kz.val, ZMod.val_lt kz, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero
      intro hval0
      have hkz0 : kz = 0 := by
        have h1 : ((kz.val : ℕ) : ZMod (a + b)) = kz := ZMod.natCast_zmod_val kz
        rw [hval0, Nat.cast_zero] at h1
        exact h1.symm
      rw [hkz0, zero_mul] at hkza
      have hcast : (((0 : ℕ)) : ZMod (a + b)) = (((a + b) - 1 : ℕ) : ZMod (a + b)) := by
        rw [Nat.cast_zero, hsm1]; exact hkza
      have hz : (0 : ℕ) = (a + b) - 1 := nat_eq_of_zmod_eq hs0 (by omega) hcast
      omega
    · apply nat_eq_of_zmod_eq (Nat.mod_lt _ hs0) (by omega)
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, hkza, hsm1]
  obtain ⟨k0, hk0lt, hk0pos, hk0eq⟩ := hk0ex
  have hk0cast : (((k0 * a) % (a + b) : ℕ) : ZMod (a + b)) =
      (((a + b) - 1 : ℕ) : ZMod (a + b)) :=
    congrArg (fun t : ℕ => (t : ZMod (a + b))) hk0eq
  set j := k0 - 1 with hj_def
  have hj1 : j + 1 = k0 := by omega
  have hjlt : j + 1 < a + b := by omega
  have hv0 : (a + 1 + (j + 1) * a) % (a + b) = a := by
    have e1 : a + 1 + (j + 1) * a = k0 * a + (a + 1) := by rw [hj1]; ring
    apply nat_eq_of_zmod_eq (Nat.mod_lt _ hs0) has
    rw [e1, ZMod.natCast_mod, Nat.cast_add, ← ZMod.natCast_mod (k0 * a) (a + b), hk0cast, hsm1]
    push_cast
    ring
  have hv1 : (a + 1 + (j + 2) * a) % (a + b) = 2 * a := by
    have e1 : a + 1 + (j + 2) * a = k0 * a + (2 * a + 1) := by
      have hj2 : j + 2 = k0 + 1 := by omega
      rw [hj2]; ring
    apply nat_eq_of_zmod_eq (Nat.mod_lt _ hs0) h2as
    rw [e1, ZMod.natCast_mod, Nat.cast_add, ← ZMod.natCast_mod (k0 * a) (a + b), hk0cast, hsm1]
    push_cast
    ring
  have hLlen2 := length_Llist (a := a) (s := a + b) (p := a + 1) hs0
  have hjL : j < (Llist a (a + b) (a + 1) hs0).length := by rw [hLlen2]; omega
  have hj1L : j + 1 < (Llist a (a + b) (a + 1) hs0).length := by rw [hLlen2]; omega
  have hL0 : (Llist a (a + b) (a + 1) hs0)[j]'hjL = ⟨a, by omega⟩ := by
    apply Fin.ext
    rw [Llist_getElem_val_left hs0 (by omega : j < a + b) hjL]
    exact hv0
  have hL1 : (Llist a (a + b) (a + 1) hs0)[j + 1]'hj1L = ⟨2 * a, by omega⟩ := by
    apply Fin.ext
    rw [Llist_getElem_val_left hs0 hjlt hj1L]
    exact hv1
  have hinfix := infix_pair_getElem (Llist a (a + b) (a + 1) hs0) j hj1L
  rw [hL0, hL1] at hinfix
  have hmem : s(⟨a, by omega⟩, ⟨2 * a, by omega⟩) ∈
      cycleEdges (Llist a (a + b) (a + 1) hs0) hne2 hchain2 hclose2 :=
    mem_cycleEdges_of_chain hne2 hchain2 hclose2 (Or.inl hinfix)
  have hnotmem : s(⟨a, by omega⟩, ⟨2 * a, by omega⟩) ∉
      cycleEdges (Llist a (a + b) a hs0) hne1 hchain1 hclose1 := by
    apply notMem_cycleEdges hne1 hchain1 hclose1
    · rintro hinf
      obtain ⟨k, hkL, hk1L, hkeq, hk1eq⟩ := exists_getElem_of_infix_pair hinf
      have hvk : ((Llist a (a + b) a hs0)[k]'hkL).val = a := congrArg Fin.val hkeq
      have hvk1 : ((Llist a (a + b) a hs0)[k + 1]'hk1L).val = 2 * a := congrArg Fin.val hk1eq
      by_cases hcase : k + 1 < a + b
      · rw [Llist_getElem_val_left hs0 (by omega) hkL] at hvk
        have hcast : (((k + 1 : ℕ)) : ZMod (a + b)) * (a : ZMod (a + b)) = 0 := by
          have c1 : (((a + (k + 1) * a) % (a + b) : ℕ) : ZMod (a + b)) =
              (a : ZMod (a + b)) + (((k + 1 : ℕ)) : ZMod (a + b)) * (a : ZMod (a + b)) := by
            simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          have c2 := congrArg (fun t : ℕ => (t : ZMod (a + b))) hvk
          rw [c1] at c2
          have c2' := congrArg (· - (a : ZMod (a + b))) c2
          simpa using c2'
        have hz := eq_zero_of_mul_a_eq_zero hs0 hcop_as hcase hcast
        omega
      · by_cases hks : k = (a + b) - 1
        · have hk1eq' : k + 1 = a + b := by omega
          have er := Llist_getElem_val_right hs0 (p := a) (j := k + 1) (by omega) hk1L
          rw [er, hk1eq'] at hvk1
          have e0 : a - a + (a + b - (a + b)) * ((a + b - 1) * a) = 0 := by omega
          rw [e0, Nat.mod_eq_of_lt hs0, add_zero] at hvk1
          omega
        · have hks2 : a + b ≤ k := by omega
          rw [Llist_getElem_val_right hs0 hks2 hkL] at hvk
          omega
    · rintro hinf
      obtain ⟨k, hkL, hk1L, hkeq, hk1eq⟩ := exists_getElem_of_infix_pair hinf
      have hvk : ((Llist a (a + b) a hs0)[k]'hkL).val = 2 * a := congrArg Fin.val hkeq
      have hvk1 : ((Llist a (a + b) a hs0)[k + 1]'hk1L).val = a := congrArg Fin.val hk1eq
      by_cases hcase : k + 1 < a + b
      · rw [Llist_getElem_val_left hs0 (by omega) hk1L] at hvk1
        have hcast : (((k + 1 + 1 : ℕ)) : ZMod (a + b)) * (a : ZMod (a + b)) = 0 := by
          have c1 : (((a + (k + 1 + 1) * a) % (a + b) : ℕ) : ZMod (a + b)) =
              (a : ZMod (a + b)) + (((k + 1 + 1 : ℕ)) : ZMod (a + b)) * (a : ZMod (a + b)) := by
            simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          have c2 := congrArg (fun t : ℕ => (t : ZMod (a + b))) hvk1
          rw [c1] at c2
          have c2' := congrArg (· - (a : ZMod (a + b))) c2
          simpa using c2'
        by_cases hk2s : k + 1 + 1 < a + b
        · have hz := eq_zero_of_mul_a_eq_zero hs0 hcop_as hk2s hcast
          omega
        · rw [Llist_getElem_val_left hs0 (by omega) hkL] at hvk
          have hcast2 : ((2 * a : ℕ) : ZMod (a + b)) = 0 := by
            have c1 : (((a + (k + 1) * a) % (a + b) : ℕ) : ZMod (a + b)) =
                (a : ZMod (a + b)) + (((k + 1 : ℕ)) : ZMod (a + b)) * (a : ZMod (a + b)) := by
              simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
            have c2 := congrArg (fun t : ℕ => (t : ZMod (a + b))) hvk
            rw [c1, show k + 1 = (a + b) - 1 from by omega, hsm1] at c2
            have e : (a : ZMod (a + b)) + (-1) * (a : ZMod (a + b)) = 0 := by ring
            rw [e] at c2
            exact c2.symm
          have hz : 2 * a = 0 :=
            nat_eq_of_zmod_eq h2as hs0 (by rw [Nat.cast_zero]; exact hcast2)
          omega
      · by_cases hks : k = (a + b) - 1
        · have hk1eq' : k + 1 = a + b := by omega
          have er := Llist_getElem_val_right hs0 (p := a) (j := k + 1) (by omega) hk1L
          rw [er, hk1eq'] at hvk1
          have e0 : a - a + (a + b - (a + b)) * ((a + b - 1) * a) = 0 := by omega
          rw [e0, Nat.mod_eq_of_lt hs0, add_zero] at hvk1
          omega
        · have hks2 : a + b ≤ k := by omega
          rw [Llist_getElem_val_right hs0 hks2 hkL] at hvk
          omega
    · rintro ⟨h1, h2⟩
      have hv1 : ((Llist a (a + b) a hs0).getLast hne1).val = (⟨a, by omega⟩ : Fin (2 * (a + b))).val :=
        congrArg Fin.val h1.symm
      have hv2 : ((Llist a (a + b) a hs0).head hne1).val = (⟨2 * a, by omega⟩ : Fin (2 * (a + b))).val :=
        congrArg Fin.val h2.symm
      have hgl : ((Llist a (a + b) a hs0).getLast hne1).val = (a + b) + a :=
        getLast_Llist_val hs0 le_rfl (by omega) hne1
      have hhd0 := head_Llist_val hs0 hne1
      have hmod : (a + a) % (a + b) = a + a := Nat.mod_eq_of_lt (by omega)
      have hglv : ((Llist a (a + b) a hs0).getLast hne1).val = (a + b) + a := hgl
      have hhdv : ((Llist a (a + b) a hs0).head hne1).val = (a + a) % (a + b) := hhd0
      simp only [Fin.val_mk] at hv1 hv2
      omega
    · rintro ⟨h1, h2⟩
      have hv1 : ((Llist a (a + b) a hs0).getLast hne1).val = (⟨2 * a, by omega⟩ : Fin (2 * (a + b))).val :=
        congrArg Fin.val h1.symm
      have hv2 : ((Llist a (a + b) a hs0).head hne1).val = (⟨a, by omega⟩ : Fin (2 * (a + b))).val :=
        congrArg Fin.val h2.symm
      have hgl : ((Llist a (a + b) a hs0).getLast hne1).val = (a + b) + a :=
        getLast_Llist_val hs0 le_rfl (by omega) hne1
      have hhd0 := head_Llist_val hs0 hne1
      have hmod : (a + a) % (a + b) = a + a := Nat.mod_eq_of_lt (by omega)
      have hglv : ((Llist a (a + b) a hs0).getLast hne1).val = (a + b) + a := hgl
      have hhdv : ((Llist a (a + b) a hs0).head hne1).val = (a + a) % (a + b) := hhd0
      simp only [Fin.val_mk] at hv1 hv2
      omega
  have hne : cycleEdges (Llist a (a + b) (a + 1) hs0) hne2 hchain2 hclose2 ≠
      cycleEdges (Llist a (a + b) a hs0) hne1 hchain1 hclose1 :=
    tour_ne_of_mem_notMem hmem hnotmem
  exact muVar_le_of_two_tours htour2 htour1 hne

end Leaper

#print axioms Leaper.muVar_le_conj2
