import Proofs.InclUpper1
import Proofs.InclUpper2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

open Incl InclUpperAux

namespace InclUpper

/-- Upper bound assembly: for `n ≥ 2`, every walk of length `M + n*(n-1)` on `Fin n`
has a kept subwalk of length `n*(n-1)`, for the explicit `M` below.
Step 1 (`step1_decomp`) writes the walk as `A ++ middle ++ B` where `middle` consists
of `q = n*(n-1)+2` closed blocks; Step 2 (`exists_step2_aux`) reduces the total
length to `n*(n-1)` while keeping `t ≤ q` copies of the closed walk, and
`kept_middle_aux` transports the kept subwalk back into the middle part. -/
theorem exists_shortens {n : Nat} (hn : 2 <= n) :
    ∃ M, 0 < M ∧ Shortens (Fin n) (n * (n - 1) + M) (n * (n - 1)) := by
  classical
  set q : Nat := n * (n - 1) + 2 with hqdef
  have hn0 : 0 < n := by omega
  have hq0 : 0 < q := by omega
  refine ⟨n * n.factorial * (q * n ^ (n + 1)), ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos hn0 (Nat.factorial_pos n))
      (Nat.mul_pos hq0 (Nat.pow_pos hn0))
  · intro s W hWlen
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hq : n * (n - 1) + 2 <= q := by omega
    have hW0 : W.length = n * n.factorial * (q * n ^ (n + 1)) + n * (n - 1) := by
      rw [hWlen]
      ring
    obtain ⟨v, X, A, B, d, Gs, hd1, hdn, hXclosed, hXlen, hXsimple, hAend, hBend, hGslen,
      hGaps, hWdecomp⟩ := step1_decomp hn hq hcard hW0
    obtain ⟨SA, SB, hseg⟩ := exists_seg_choice n hcard
    have hdpos : 0 < d := by omega
    have hdvdM : d ∣ n * n.factorial * (q * n ^ (n + 1)) := by
      obtain ⟨t, ht⟩ := Nat.dvd_factorial (by omega : 0 < d) hdn
      exact ⟨t * (n * (q * n ^ (n + 1))), by rw [ht]; ring⟩
    have hmid_dvd : d ∣ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten).length :=
      Nat.modEq_zero_iff_dvd.mp
        (length_middle_modEq hXlen Gs (fun G hG => (hGaps G hG).2))
    obtain ⟨tm, htm⟩ := hdvdM
    obtain ⟨tk, htk⟩ := hmid_dvd
    have hlen : W.length = (A.length + B.length) +
        (((Gs.map (fun G => X ++ G)) ++ [X]).flatten).length := by
      conv_lhs => rw [hWdecomp]
      rw [List.length_append, List.length_append]
      omega
    have heq : (A.length + B.length) + d * tk = n * (n - 1) + d * tm := by
      have e1 := hlen
      have e2 := hW0
      have e3 := htm.symm
      have e4 := htk.symm
      omega
    have hcong : (∃ t : Nat, A.length + B.length + t * d = n * (n - 1)) ∨
        (∃ h : Nat, A.length + B.length = n * (n - 1) + h * d ∧ 1 <= h) := by
      by_cases hle : A.length + B.length ≤ n * (n - 1)
      · refine Or.inl ⟨tk - tm, ?_⟩
        have hmul : (tk - tm) * d = d * tk - d * tm := by rw [Nat.sub_mul]; ring
        omega
      · push_neg at hle
        refine Or.inr ⟨tm - tk, ?_, ?_⟩
        · have hmul : (tm - tk) * d = d * tm - d * tk := by rw [Nat.sub_mul]; ring
          omega
        · have hlt1 : tk * d < tm * d := by
            have e1 : tk * d = d * tk := Nat.mul_comm _ _
            have e2 : tm * d = d * tm := Nat.mul_comm _ _
            omega
          have hlt2 : tk < tm := (Nat.mul_lt_mul_right hdpos).mp hlt1
          omega
    obtain ⟨A', B', t, hrep, htq, hKeptAB, hlenAB⟩ :=
      exists_step2_aux hn hd1 hdn hcard hq SA SB hseg hXclosed hXlen hXsimple
        (A.length + B.length) A B hAend hBend rfl hcong
    have hleg : Kept s (A ++ repList X q ++ B)
        (A ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) ++ B) :=
      kept_middle_aux hXclosed Gs (fun G hG => (hGaps G hG).1) s A B hAend q (by omega)
    rw [← hWdecomp] at hleg
    refine ⟨A' ++ repList X t ++ B', ?_, hKeptAB.trans hleg⟩
    rw [List.length_append, List.length_append, length_repList_of hXlen]
    omega

end InclUpper
