import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Rev

/-!
Frozen definitions for r216-findstat494-refute: FindStat Statistic 494
(inversions of distance at most 3) does not exhibit the cyclic sieving
phenomenon under fixed-point-free involutions at `n = 30`, because
`altSum 30 = 10 (mod 31)`.
-/

namespace FindStat494

/-- The number of inversions of distance at most 3 in a permutation `σ` of
`Fin n` (FindStat Statistic 494): pairs `(i, j)` with `i < j ≤ i + 3` and
`σ i > σ j`. -/
def invLe3 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1.1 < p.2.1 ∧ p.2.1 ≤ p.1.1 + 3 ∧ σ p.2 < σ p.1).card

/-- Evaluation at `q = -1` of the generating function of FindStat Statistic 494
on `S_n`: `f_n(-1) = ∑_{σ ∈ S_n} (-1)^{invLe3 σ}`. -/
def altSum (n : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (-1 : ℤ) ^ invLe3 σ

/-- The complement map `C(σ)(i) = n - 1 - σ(i)` on `Equiv.Perm (Fin n)`. -/
def compPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ.trans Fin.revPerm

theorem compPerm_involutive {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    compPerm (compPerm σ) = σ := by
  apply Equiv.ext
  intro i
  simp only [compPerm, Equiv.trans_apply, Fin.revPerm_apply]
  rw [Fin.rev_rev]

theorem compPerm_no_fixed_point {n : ℕ} (hn0 : n ≠ 0) (hn : Even n) (σ : Equiv.Perm (Fin n)) :
    compPerm σ ≠ σ := by
  obtain ⟨k, hk⟩ := hn
  intro h
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  have h0 := congrFun (congrArg DFunLike.coe h) ⟨0, hpos⟩
  simp only [compPerm, Equiv.trans_apply, Fin.revPerm_apply] at h0
  have hval := congrArg Fin.val h0
  simp only [Fin.val_rev] at hval
  have hσ := (σ ⟨0, hpos⟩).2
  omega

end FindStat494
