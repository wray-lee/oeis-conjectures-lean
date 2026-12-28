import Proofs.InclAlg
import Proofs.InclLower
import Proofs.InclUpper

/-!
# Main theorem: the maximum order index over noncommutative inclines is n * (n - 1)

An index d > 0 works at s if PowLe n (s + d) s. Such an index exists
exactly when n * (n - 1) <= s: the upper bound (InclUpper.exists_shortens,
shifted by a common power via PowLe.add) gives one index for every such s,
and below the threshold a shift of the counterexample in InclLower
(not_shortens) contradicts any such index.
-/

namespace Incl

/-- Some d > 0 satisfies PowLe n (s + d) s iff n * (n - 1) <= s. -/
theorem max_order_index {n : Nat} (hn : 2 <= n) (s : Nat) :
    (∃ d, 0 < d ∧ PowLe n (s + d) s) ↔ n * (n - 1) <= s := by
  constructor
  · rintro ⟨d, hd, hpow⟩
    by_contra hlt
    push_neg at hlt
    set k := (n * (n - 1) - 1) - s with hk
    have hshift : PowLe n (s + d + k) (s + k) := hpow.add k
    have e1 : s + k = n * (n - 1) - 1 := by omega
    have e2 : s + d + k = n * (n - 1) - 1 + d := by omega
    rw [e1, e2] at hshift
    exact not_shortens hn (by omega) (powLe_iff_shortens.mp hshift)
  · intro hs
    obtain ⟨M, hMpos, hshort⟩ := InclUpper.exists_shortens hn
    have hpow0 : PowLe n (n * (n - 1) + M) (n * (n - 1)) := powLe_of_shortens hshort
    refine ⟨M, hMpos, ?_⟩
    have h := hpow0.add (s - n * (n - 1))
    have e2 : n * (n - 1) + (s - n * (n - 1)) = s := Nat.add_sub_cancel' hs
    have e1 : n * (n - 1) + M + (s - n * (n - 1)) = s + M := by omega
    rwa [e1, e2] at h

/-- For 3 x 3 matrices over a noncommutative incline, X ^ 11 <= X ^ 5 fails
(in general): 11 = 5 + 6, so this instance of PowLe would give a working
index at s = 5, contradicting max_order_index since 3 * 2 = 6 > 5. -/
theorem not_powLe_eleven_five : ¬ PowLe 3 11 5 := by
  intro h
  have hle : 3 * (3 - 1) <= 5 :=
    (max_order_index (n := 3) (s := 5) (by norm_num)).mp
      ⟨6, by norm_num, by simpa using h⟩
  norm_num at hle

-- powLe_three (PowLe 3 (s + 6) s for 6 <= s) is omitted on purpose: the
-- only known certificate is a length-12 walk automaton,
-- and formalizing its mask invariant plus a kernel decide is not cheap.

end Incl
