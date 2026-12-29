module

public import Proofs.ZdgMain

import PaperLib.GroupTheory.Semigroup.ZeroDivisor
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Counterexample witnesses (task Part D)

Two explicit witnesses from Bender--Cappaert--DeCoste--DeMeyer (2024) and the
Khiste--Tarte--Joshi example (arXiv:2506.16919):

1. `ktj_not_isComplemented`: the zero-divisor graph of
   `Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4` is NOT complemented
   (the KTJ example therefore does not satisfy the complemented premise of
   Conjectures 1.1/1.2). The vertex `({0}, 2)` has no orthogonal partner:
   every neighbour `v` of it shares the common neighbour `(∅, 2)`, except
   `v = (∅, 2)` itself, whose common neighbour with `({0}, 2)` is
   `({1}, 2)` (both products are `(∅, 4) = 0`).

2. `nonReduced_complemented_witness`: an 8-element commutative semigroup with
   zero `T8` (multiplication table below) whose zero-divisor graph is
   complemented with clique number 3, yet `6 ≠ 0` and `6 * 6 = 0`:
   complemented plus `cliqueNum ≥ 3` does NOT imply reducedness. All finite
   checks are by kernel `decide` (using kernel verification only).
-/

public section

namespace ZdgConj11

open SimpleGraph

section KTJ

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Membership in `Semigroup.nonZeroZeroDivisors` of an explicit pair in the
KTJ semiring product, from the underlying value being nonzero and annihilated
by a fixed nonzero element. -/
theorem ktj_not_isComplemented :
    ¬ (Semigroup.zeroDivisorGraph
      (Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4)).IsComplemented := by
  classical
  intro hC
  -- The three vertices used below, as elements of the product type.
  set u0 : Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4 :=
    (⟨{0}⟩, 2) with hu0
  set c0 : Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4 :=
    (⟨∅⟩, 2) with hc0
  set c1 : Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4 :=
    (⟨{1}⟩, 2) with hc1
  have hne2 : (2 : ZMod 4) ≠ 0 := by decide
  have hu0mem : u0 ∈ Semigroup.nonZeroZeroDivisors
      (Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4) := by
    refine ⟨?_, ⟨c0, ?_, ?_⟩⟩
    · intro h
      exact hne2 (congrArg Prod.snd h)
    · intro h
      exact hne2 (congrArg Prod.snd h)
    · apply Prod.ext
      · ext x
        simp [hu0, hc0, hc1]
      · decide
  have hc0mem : c0 ∈ Semigroup.nonZeroZeroDivisors
      (Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4) := by
    refine ⟨?_, ⟨u0, ?_, ?_⟩⟩
    · intro h
      exact hne2 (congrArg Prod.snd h)
    · intro h
      exact hne2 (congrArg Prod.snd h)
    · apply Prod.ext
      · ext x
        simp [hu0, hc0, hc1]
      · decide
  have hc1mem : c1 ∈ Semigroup.nonZeroZeroDivisors
      (Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4) := by
    refine ⟨?_, ⟨u0, ?_, ?_⟩⟩
    · intro h
      exact hne2 (congrArg Prod.snd h)
    · intro h
      exact hne2 (congrArg Prod.snd h)
    · apply Prod.ext
      · ext x
        simp [hu0, hc0, hc1]
      · decide
  obtain ⟨v, hv⟩ := hC ⟨u0, hu0mem⟩
  -- hv : IsOrthogonal ⟨u0,_⟩ v; unfold adjacency of u0 and v.
  obtain ⟨hadj, hno⟩ := hv
  obtain ⟨hne, hmul⟩ := Semigroup.zeroDivisorGraph_adj.mp hadj
  -- hmul : u0 * v.1 = 0 in the product.
  have hmul2 : (2 : ZMod 4) * v.1.2 = 0 := congrArg Prod.snd hmul
  have hv2 : v.1.2 = 0 ∨ v.1.2 = 2 := by
    -- finite check on ZMod 4
    have hfin : ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 → x = 0 ∨ x = 2 := by
      decide
    exact hfin v.1.2 hmul2
  by_cases hveq : v = ⟨c0, hc0mem⟩
  · -- v = (∅,2): common neighbour is c1 = ({1},2).
    apply hno ⟨c1, hc1mem⟩
    constructor
    · rw [Semigroup.zeroDivisorGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have h2 := congrArg (fun x : Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4 => x.1.val) (congrArg Subtype.val h)
        simp [hu0, hc1] at h2
      · apply Prod.ext
        · ext x
          simp [hu0, hc0, hc1]
        · show (2 : ZMod 4) * 2 = 0
          decide +kernel
    · rw [hveq, Semigroup.zeroDivisorGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have h2 := congrArg (fun x : Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4 => x.1.val) (congrArg Subtype.val h)
        simp [hc0, hc1] at h2
      · apply Prod.ext
        · ext x
          simp [hu0, hc0, hc1]
        · show (2 : ZMod 4) * 2 = 0
          decide +kernel
  · -- v ≠ (∅,2): common neighbour is c0 = (∅,2), since v.2 ∈ {0,2}.
    apply hno ⟨c0, hc0mem⟩
    constructor
    · rw [Semigroup.zeroDivisorGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have h2 := congrArg (fun x : Semigroup.InfSemigroup (Set (Fin 3)) × ZMod 4 => x.1.val) (congrArg Subtype.val h)
        simp [hu0, hc0] at h2
      · apply Prod.ext
        · ext x
          simp [hu0, hc0, hc1]
        · show (2 : ZMod 4) * 2 = 0
          decide +kernel
    · rw [Semigroup.zeroDivisorGraph_adj]
      refine ⟨hveq, ?_⟩
      -- c0 * v = (∅, 2 * v.2) = 0 since v.2 ∈ {0,2}.
      have hprod2 : v.1.2 * (2 : ZMod 4) = 0 := by
        rcases hv2 with h0 | h2
        · rw [h0]; simp
        · rw [h2]; decide
      apply Prod.ext
      · show v.1.1 * (⟨∅⟩ : Semigroup.InfSemigroup (Set (Fin 3))) = (⟨∅⟩ : Semigroup.InfSemigroup (Set (Fin 3)))
        exact mul_zero v.1.1
      · exact hprod2

end KTJ

section T8

/-- Multiplication table of the 8-element witness `T8` on `Fin 8`. -/
def t8mul : Fin 8 → Fin 8 → Fin 8 := fun a b =>
  match a.val, b.val with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 0 | 1, 7 => 1
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 0 | 2, 4 => 2 | 2, 5 => 0 | 2, 6 => 0 | 2, 7 => 2
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 3 | 3, 4 => 3 | 3, 5 => 3 | 3, 6 => 6 | 3, 7 => 0
  | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 4 | 4, 5 => 3 | 4, 6 => 6 | 4, 7 => 2
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 0 | 5, 3 => 3 | 5, 4 => 3 | 5, 5 => 5 | 5, 6 => 6 | 5, 7 => 1
  | 6, 0 => 0 | 6, 1 => 0 | 6, 2 => 0 | 6, 3 => 6 | 6, 4 => 6 | 6, 5 => 6 | 6, 6 => 0 | 6, 7 => 0
  | 7, 0 => 0 | 7, 1 => 1 | 7, 2 => 2 | 7, 3 => 0 | 7, 4 => 2 | 7, 5 => 1 | 7, 6 => 0 | 7, 7 => 7
  | _, _ => 0

/-- Multiplication of `T8`, local to this section so that bare `*` on
`Fin 8` here is `t8mul` (shadowing core `Fin.instMul`). -/
local instance : Mul (Fin 8) := ⟨t8mul⟩

instance t8SemigroupWithZero : SemigroupWithZero (Fin 8) where
  mul := t8mul
  zero := 0
  mul_assoc := by decide
  zero_mul := by decide
  mul_zero := by decide

instance t8IsMulCommutative : IsMulCommutative (Fin 8) where
  is_comm := ⟨by decide⟩

/-- Decidability of membership in `nonZeroZeroDivisors (Fin 8)`, for the
kernel `decide` checks below. -/
instance t8DecidableMem : DecidablePred (· ∈ Semigroup.nonZeroZeroDivisors (Fin 8)) :=
  fun a => inferInstanceAs (Decidable (a ≠ 0 ∧ ∃ b : Fin 8, b ≠ 0 ∧ a * b = 0))

/-- Decidability of adjacency in the zero-divisor graph of T8. -/
instance t8DecidableAdj : DecidableRel (Semigroup.zeroDivisorGraph (Fin 8)).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.1 * v.1 = 0))

/-- Orthogonal partner table for T8 (value at 0 is irrelevant). -/
def t8partner : Fin 8 → Fin 8 := fun a =>
  match a.val with
  | 1 => 4 | 2 => 5 | 3 => 7 | 4 => 1 | 5 => 2 | 6 => 7 | 7 => 3
  | _ => 4

/-- Existence form of `t8partner_mem`: for each `a`, either `a = 0` or
`t8partner a` is a nonzero zero divisor. Decidable and checked by `decide`. -/
theorem t8partner_mem_aux : ∀ a : Fin 8, a = 0 ∨
    (t8partner a ≠ 0 ∧ ∃ b : Fin 8, b ≠ 0 ∧ t8partner a * b = 0) := by decide

/-- t8partner a is a nonzero zero divisor whenever a is. -/
theorem t8partner_mem {a : Fin 8} (ha : a ∈ Semigroup.nonZeroZeroDivisors (Fin 8)) :
    t8partner a ∈ Semigroup.nonZeroZeroDivisors (Fin 8) := by
  have hne : a ≠ 0 := ha.1
  exact (t8partner_mem_aux a).resolve_left hne

/-- Existence form of `t8_isComplemented`: for each vertex `x`, `x` is
orthogonal to the vertex built from `t8partner x.1`. Decidable on the
finite vertex type and checked by `decide`. -/
theorem t8_orth_aux_raw : ∀ a : Fin 8, a ≠ 0 →
    a * t8partner a = 0 ∧ t8partner a ≠ a ∧
    (∀ w : Fin 8, w ≠ 0 → w ≠ a → w ≠ t8partner a →
      ¬ (a * w = 0 ∧ t8partner a * w = 0)) := by
  decide

/-- The zero-divisor graph of T8 is complemented. -/
theorem t8_isComplemented :
    (Semigroup.zeroDivisorGraph (Fin 8)).IsComplemented := by
  intro x
  obtain ⟨h1, hne, h2⟩ := t8_orth_aux_raw x.1 x.2.1
  refine ⟨⟨t8partner x.1, t8partner_mem x.2⟩, ⟨⟨?_, h1⟩, ?_⟩⟩
  · exact fun h => hne (congrArg Subtype.val h).symm
  · intro w hw
    exact h2 w.1 w.2.1
      (fun hh => (Semigroup.zeroDivisorGraph_adj.mp hw.1).1 (Subtype.ext hh.symm))
      (fun hh => (Semigroup.zeroDivisorGraph_adj.mp hw.2).1 (Subtype.ext hh.symm))
      ⟨(Semigroup.zeroDivisorGraph_adj.mp hw.1).2, (Semigroup.zeroDivisorGraph_adj.mp hw.2).2⟩

/-- T8 has a nonzero nilpotent element: 6 ≠ 0 and 6 * 6 = 0. -/
theorem t8_six_ne_zero_and_mul_self :
    (6 : Fin 8) ≠ 0 ∧ (6 : Fin 8) * 6 = 0 := by decide

/-- No four pairwise distinct elements of `Fin 8` are pairwise annihilating
in `T8` (finite check by kernel `decide`). -/
theorem t8_no_four : ∀ a b c d : Fin 8,
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    a * b = 0 ∧ a * c = 0 ∧ a * d = 0 ∧ b * c = 0 ∧ b * d = 0 ∧ c * d = 0 → False := by
  decide


/-- The clique number of the zero-divisor graph of T8 is 3. -/
theorem t8_cliqueNum : (Semigroup.zeroDivisorGraph (Fin 8)).cliqueNum = 3 := by
  classical
  apply le_antisymm
  · -- Upper bound: cliqueNum ≤ 3. If a clique had ≥ 4 vertices, pick four
    -- pairwise adjacent vertices; their values are pairwise distinct
    -- nonzero elements of Fin 8 with pairwise product 0, which the
    -- finite check `t8_no_four` rules out.
    by_contra hgt
    push_neg at hgt
    obtain ⟨s, hs⟩ := (Semigroup.zeroDivisorGraph (Fin 8)).exists_isNClique_cliqueNum
    have hcard : s.card = (Semigroup.zeroDivisorGraph (Fin 8)).cliqueNum := hs.card_eq
    have h4 : 4 ≤ s.card := by omega
    have hex : ∀ {t : Finset (Semigroup.nonZeroZeroDivisors (Fin 8))} {x},
        1 < t.card → ∃ y ∈ t, y ≠ x := by
      intro t x ht
      by_contra h
      push_neg at h
      have hsub : t ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (h y hy)
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    obtain ⟨a, has⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨b, hbs, hba⟩ := hex (t := s) (x := a) (show 1 < s.card by omega)
    obtain ⟨c, hce, hcb⟩ := hex (t := s.erase a) (x := b) (by rw [Finset.card_erase_of_mem has]; omega)
    obtain ⟨d, hde, hdc⟩ := hex (t := (s.erase a).erase b) (x := c) (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbs⟩), Finset.card_erase_of_mem has]; omega)
    have hc_s : c ∈ s := Finset.mem_of_mem_erase hce
    have hc_ne_a : c ≠ a := (Finset.mem_erase.mp hce).1
    have hd_e2 : d ∈ s.erase a := Finset.mem_of_mem_erase hde
    have hd_s : d ∈ s := Finset.mem_of_mem_erase hd_e2
    have hd_ne_a : d ≠ a := (Finset.mem_erase.mp hd_e2).1
    have hd_ne_b : d ≠ b := (Finset.mem_erase.mp hde).1
    have hvalne : ∀ {u v : Semigroup.nonZeroZeroDivisors (Fin 8)}, u ≠ v → u.1 ≠ v.1 :=
      fun huv hh => huv (Subtype.ext hh)
    have hprod : ∀ {u v : Semigroup.nonZeroZeroDivisors (Fin 8)}, u ≠ v →
        u ∈ s → v ∈ s → u.1 * v.1 = 0 :=
      fun huv hu hv => (Semigroup.zeroDivisorGraph_adj.mp (hs.isClique hu hv huv)).2
    refine t8_no_four a.1 b.1 c.1 d.1 ⟨a.2.1, b.2.1, c.2.1, d.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hvalne hba.symm
    · exact hvalne hc_ne_a.symm
    · exact hvalne hd_ne_a.symm
    · exact hvalne hcb.symm
    · exact hvalne hd_ne_b.symm
    · exact hvalne hdc.symm
    · exact hprod hba.symm has hbs
    · exact hprod hc_ne_a.symm has hc_s
    · exact hprod hd_ne_a.symm has hd_s
    · exact hprod hcb.symm hbs hc_s
    · exact hprod hd_ne_b.symm hbs hd_s
    · exact hprod hdc.symm hc_s hd_s
  · have hcl : (Semigroup.zeroDivisorGraph (Fin 8)).IsClique
        ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Semigroup.nonZeroZeroDivisors (Fin 8))) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | decide
    exact hcl.card_le_cliqueNum

/-- The 8-element witness: complemented, clique number 3, nonzero nilpotent. -/
theorem nonReduced_complemented_witness :
    (Semigroup.zeroDivisorGraph (Fin 8)).IsComplemented ∧
    (Semigroup.zeroDivisorGraph (Fin 8)).cliqueNum = 3 ∧
    (6 : Fin 8) ≠ 0 ∧ (6 : Fin 8) * 6 = 0 :=
  ⟨t8_isComplemented, t8_cliqueNum, t8_six_ne_zero_and_mul_self.1,
    t8_six_ne_zero_and_mul_self.2⟩
end T8

end ZdgConj11
