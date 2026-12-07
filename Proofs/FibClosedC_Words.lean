import Proofs.FibClosedC_Defs
import Proofs.MBonacciClosedC_Closed
import Proofs.MBonacciClosedC_U
import Proofs.MBonacciClosedC_Words
import Mathlib.Data.Nat.Fib.Basic

/-!
# Word objects for the Fibonacci-word (m = 2) closed c-factorization

This module aligns the paper word objects with the already built
h / U / subst infrastructure (main-proof.md 1, blueprint 1):

- r n := (h 2 n).reverse is the paper r_n = h_n^R, satisfying
  r_{n+2} = r_n ++ r_{n+1} and length r_n = F_{n+2}.
- psi is the per-letter double-substitution block reversed:
  psi(0) = [0,1,0] and psi(1) = [1,0]; iterating its flat map is the
  paper psi^m. The block identities are psi^m(0) = r_{2m}
  and psi^m(1) = r_{2m-1}.
- The block words for layer m are x_m = r_{2m}, y_m = r_{2m-1} with
  lengths X_m = F_{2m+2} and Y_m = F_{2m+1}. The length functions are
  named Xlen / Ylen because MBonacciClosedC_Closed already defines Y
  for a different purpose (the Cstar chain).
- U 2 is the paper U_n with U_{n+1} = U_n ++ r_n and
  length U_n = F_{n+3} - 2.
- hw_U_split records that the layer-m head U 2 (2*m) is a prefix
  of a long enough h-word and gives the factor right after it via the
  U-carrier (fac_of_Pre + U2_decomp), which is how the paper
  f = U_{2m} . psi^m(f) is used on finite prefixes.

Blueprint drift note: the blueprint writes psi(a) as phi 2 (phi 2 a)
and claims psi 1 = [1,0] together with
subst 2 (subst 2 w) = flatMap psi w and
(flatMap psi w).reverse = flatMap psi w.reverse.
With phi : Nat -> List Nat the letter map phi (phi a) does not typecheck,
and both flat-map identities are false as written (for w = [0,1] the
two sides differ). What is true and is the paper psi(w^R) = (phi^2(w))^R
is flatMap psi w.reverse = (subst 2 (subst 2 w)).reverse with the
reversed blocks used here; that is psi_rev below. The paper psi is
followed, the blueprint flat-map shorthand is not.

The blueprint hw_U_split also conjectures a bare finite equality
h 2 N = U 2 (2*m) ++ psi^m(h_S); that equality is false (the two
sides differ by 3 in length). The finite split is stated as a prefix
existence (hw_U_split) plus the U-carrier factor formulas below.
-/

namespace MBonacciCC

def r (n : Nat) : List Nat := (h 2 n).reverse

def psi (a : Nat) : List Nat := (subst 2 (subst 2 [a])).reverse

def flatPsi (w : List Nat) : List Nat := w.flatMap psi

def psiPow : Nat -> List Nat -> List Nat
  | 0, w => w
  | m + 1, w => flatPsi (psiPow m w)

def x (m : Nat) : List Nat := r (2 * m)

def y (m : Nat) : List Nat := r (2 * m - 1)

def X (m : Nat) : Nat := Nat.fib (2 * m + 2)

def Xlen (m : Nat) : Nat := Nat.fib (2 * m + 2)

def Ylen (m : Nat) : Nat := Nat.fib (2 * m + 1)

theorem h_recur2 (n : Nat) : h 2 (n + 2) = h 2 (n + 1) ++ h 2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      h 2 (k + 3) = subst 2 (h 2 (k + 2)) := rfl
      _ = subst 2 (h 2 (k + 1) ++ h 2 k) := by rw [ih]
      _ = subst 2 (h 2 (k + 1)) ++ subst 2 (h 2 k) := subst_append 2 _ _
      _ = h 2 (k + 2) ++ h 2 (k + 1) := rfl

theorem r_recur (n : Nat) : r n ++ r (n + 1) = r (n + 2) := by
  unfold r
  rw [h_recur2 n, List.reverse_append]

theorem fib_succ_succ (n : Nat) : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
  have h := Nat.fib_add_two (n := n + 1)
  simpa using h

theorem h2_length : forall n, (h 2 n).length = Nat.fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [h_recur2 n, List.length_append, h2_length (n + 1), h2_length n]
    have heq2 : n + 1 + 2 = n + 3 := by omega
    rw [heq2]
    have hfib : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have heq : n + 2 + 2 = n + 4 := by omega
    rw [heq, hfib]
    omega

theorem r_length (n : Nat) : (r n).length = Nat.fib (n + 2) := by
  unfold r
  rw [List.length_reverse, h2_length n]

theorem U2_length : forall n, (U 2 n).length = Nat.fib (n + 3) - 2
  | 0 => rfl
  | n + 1 => by
    have h2 : (U 2 (n + 1)).length = (U 2 n).length + (h 2 n).length := by
      rw [U_succ_rev (m := 2) (by omega) n]
      simp [List.length_append, List.length_reverse]
    have hfib : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have hge : 2 <= Nat.fib (n + 3) := by
      have hstrict : Nat.fib (n + 2) < Nat.fib (n + 3) :=
        Nat.fib_lt_fib_succ (n := n + 2) (by omega)
      have hone : 1 <= Nat.fib (n + 2) := by
        have hm := Nat.fib_mono (show 2 <= n + 2 by omega)
        simpa using hm
      omega
    have hU := U2_length n
    have hh := h2_length n
    have heq : n + 1 + 3 = n + 4 := by omega
    rw [h2, hU, hh, heq, hfib]
    omega

theorem U2_decomp (n : Nat) : U 2 (n + 2) = U 2 n ++ r n ++ r (n + 1) := by
  calc
    U 2 (n + 2) = U 2 (n + 1) ++ (h 2 (n + 1)).reverse := U_succ_rev (m := 2) (by omega) (n + 1)
    _ = (U 2 n ++ (h 2 n).reverse) ++ (h 2 (n + 1)).reverse := by
          rw [U_succ_rev (m := 2) (by omega) n]
    _ = U 2 n ++ ((h 2 n).reverse ++ (h 2 (n + 1)).reverse) := by rw [List.append_assoc]
    _ = U 2 n ++ (r n ++ r (n + 1)) := rfl
    _ = U 2 n ++ r n ++ r (n + 1) := by rw [List.append_assoc]

theorem psi_zero : psi 0 = [0, 1, 0] := rfl

theorem psi_one : psi 1 = [1, 0] := rfl

theorem flatPsi_nil : flatPsi [] = [] := rfl

theorem flatPsi_cons (a : Nat) (w : List Nat) : flatPsi (a :: w) = psi a ++ flatPsi w := rfl

theorem flatPsi_append (u v : List Nat) : flatPsi (u ++ v) = flatPsi u ++ flatPsi v := by
  simp [flatPsi, List.flatMap_append]

theorem psi_length (a : Nat) : (psi a).length = (subst 2 (subst 2 [a])).length := by
  unfold psi
  rw [List.length_reverse]

theorem flatPsi_length (w : List Nat) :
    (flatPsi w).length = (subst 2 (subst 2 w)).length := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [flatPsi_cons]
    have h1 : (subst 2 (subst 2 (a :: t))).length =
        (subst 2 (subst 2 [a])).length + (subst 2 (subst 2 t)).length := by
      simp only [show subst 2 (a :: t) = subst 2 [a] ++ subst 2 t from by simp [subst_append, subst_cons, subst_nil]]
      rw [subst_append]
      simp [List.length_append]
    rw [List.length_append, h1, psi_length a, ih]

theorem psi_rev (w : List Nat) :
    flatPsi w.reverse = (subst 2 (subst 2 w)).reverse := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have hrev : (a :: t).reverse = t.reverse ++ [a] := by simp
    rw [hrev, flatPsi_append]
    have hflat1 : flatPsi [a] = psi a := by simp [flatPsi]
    rw [hflat1]
    have hsub : subst 2 (subst 2 (a :: t)) =
        subst 2 (subst 2 [a]) ++ subst 2 (subst 2 t) := by
      have e1 : subst 2 (a :: t) = subst 2 [a] ++ subst 2 t := by
        simp [subst_append, subst_cons, subst_nil]
      rw [e1, subst_append]
    rw [hsub, List.reverse_append, ih]
    unfold psi
    rfl

theorem psi_r (n : Nat) : flatPsi (r n) = r (n + 2) := by
  unfold r
  rw [psi_rev]
  show (subst 2 (subst 2 (h 2 n))).reverse = (h 2 (n + 2)).reverse
  congr 1

theorem psiPow_zero : forall m, psiPow m [0] = r (2 * m)
  | 0 => rfl
  | m + 1 => by
    show flatPsi (psiPow m [0]) = r (2 * (m + 1))
    rw [psiPow_zero m, psi_r]
    have : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [this]

theorem psiPow_one : forall m, psiPow (m + 1) [1] = r (2 * (m + 1) - 1)
  | 0 => rfl
  | m + 1 => by
    show flatPsi (psiPow (m + 1) [1]) = r (2 * (m + 1 + 1) - 1)
    rw [psiPow_one m, psi_r]
    have heq : 2 * (m + 1) - 1 + 2 = 2 * (m + 1 + 1) - 1 := by omega
    rw [heq]

theorem x_length (m : Nat) : (x m).length = Xlen m := by
  unfold x Xlen
  rw [r_length]

theorem y_length (m : Nat) (hm : 1 <= m) : (y m).length = Ylen m := by
  unfold y Ylen
  rw [r_length]
  have heq : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  rw [heq]

private theorem head_reverse (w : List Nat) :
    w.reverse.head? = w.getLast? := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases ht : t with
    | nil => rfl
    | cons c v =>
      rw [show (a :: c :: v).reverse = (v.reverse ++ [c]) ++ [a] from by simp]
      rw [List.head?_append]
      simp [ih, List.getLast?_cons]

theorem x_head (m : Nat) : (x m).head? = some 0 := by
  unfold x r
  rw [head_reverse, h_last (m := 2) (by omega) (2 * m)]
  simp

theorem y_head (m : Nat) (hm : 1 <= m) : (y m).head? = some 1 := by
  unfold y r
  rw [head_reverse, h_last (m := 2) (by omega) (2 * m - 1)]
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  rw [hmod]

theorem U2_le_h (m : Nat) : (U 2 (2 * m)).length <= (h 2 (2 * m + 3)).length := by
  rw [U2_length, h2_length]
  have hmono := Nat.fib_mono (show 2 * m + 3 <= 2 * m + 3 + 2 by omega)
  omega

theorem hw_U_split (m : Nat) :
    exists w, U 2 (2 * m) ++ w <+: h 2 (2 * m + 3) := by
  have hPre : Pre 2 (U 2 (2 * m)) := Pre_U (m := 2) (by omega) (2 * m)
  have hPreH : Pre 2 (h 2 (2 * m + 3)) := Pre_h (m := 2) (by omega) (2 * m + 3)
  have hle : (U 2 (2 * m)).length <= (h 2 (2 * m + 3)).length := U2_le_h m
  have htake : (h 2 (2 * m + 3)).take (U 2 (2 * m)).length = U 2 (2 * m) := by
    apply List.ext_getElem
    · simp [hle]
    · intro k hk1 hk2
      simp only [List.getElem_take]
      have e1 := hPreH k (lt_of_lt_of_le hk2 hle)
      have e2 := hPre k hk2
      rw [← e1, ← e2]
  exact ⟨(h 2 (2 * m + 3)).drop (U 2 (2 * m)).length, ⟨[], by
    have hlen : ((h 2 (2 * m + 3)).take (U 2 (2 * m)).length).length = (U 2 (2 * m)).length := by rw [htake]
    rw [← htake, hlen, List.take_append_drop, List.append_nil]⟩⟩

theorem facU (n j L : Nat) (hjL : j + L <= (U 2 n).length) :
    fac 2 j L = ((U 2 n).drop j).take L :=
  fac_of_Pre (Pre_U (m := 2) (by omega) n) hjL

theorem facU_h (n j L : Nat) (hjL : j + L <= (h 2 n).length) :
    fac 2 j L = ((h 2 n).drop j).take L :=
  fac_of_Pre (Pre_h (m := 2) (by omega) n) hjL

theorem fac_at_U_x (m : Nat) : fac 2 (U 2 (2 * m)).length (Xlen m) = x m := by
  have hle : (U 2 (2 * m)).length + Xlen m <= (U 2 (2 * m + 2)).length := by
    rw [U2_length, U2_length]
    have hfib : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) :=
      Nat.fib_add_two
    have hfib2 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
      Nat.fib_add_two
    have heq1 : 2 * m + 2 + 3 = 2 * m + 5 := by omega
    have hge : 2 <= Nat.fib (2 * m + 3) := by
      have hm1 : Nat.fib 3 = 2 := rfl
      have hm := Nat.fib_mono (show 3 <= 2 * m + 3 by omega)
      omega
    rw [heq1, hfib, hfib2]
    unfold Xlen
    omega
  rw [facU (2 * m + 2) _ _ hle, U2_decomp]
  have hdrop : ((U 2 (2 * m) ++ r (2 * m) ++ r (2 * m + 1)).drop (U 2 (2 * m)).length) = r (2 * m) ++ r (2 * m + 1) := by
    simp [List.drop_append]
  rw [hdrop]
  have hle2 : Xlen m <= (r (2 * m)).length := by
    unfold Xlen
    rw [← r_length]
  rw [List.take_append_of_le_length hle2]
  unfold x
  have hlen : (r (2 * m)).length = Xlen m := by
    rw [r_length]
    rfl
  exact List.take_of_length_le (le_of_eq hlen)

end MBonacciCC
