import Proofs.KrullPudwell_UnivComp
import Proofs.KrullPudwell_UnivCount

/-!
# Exact block score formula for layered permutations

Proves that for any list `c` of block lengths,
`occ1423 (rdl (compPerm s c)) = 2 * halfScore c`,
together with the reversal symmetry `halfScore c.reverse = halfScore c`.
-/

namespace KrullPudwell

def halfVal (n l b : ℕ) : ℕ :=
  l * (n - l - b) * (b * (b - 1) / 2) + (n - b) * (b * (b - 1) * (b - 2) / 6)

def halfScoreAux (n l : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => halfVal n l b + halfScoreAux n (l + b) bs

def halfScore (c : List ℕ) : ℕ := halfScoreAux c.sum 0 c

theorem halfScoreAux_append (n l : ℕ) (c d : List ℕ) :
    halfScoreAux n l (c ++ d) = halfScoreAux n l c + halfScoreAux n (l + c.sum) d := by
  induction c generalizing l with
  | nil => simp [halfScoreAux]
  | cons b bs ih => simp [halfScoreAux, ih, Nat.add_assoc]

theorem halfScoreAux_reverse (n l r : ℕ) (c : List ℕ) (h : n = l + c.sum + r) :
    halfScoreAux n r c.reverse = halfScoreAux n l c := by
  induction c generalizing l with
  | nil => simp [halfScoreAux]
  | cons b bs ih =>
    rw [List.sum_cons] at h
    rw [List.reverse_cons, halfScoreAux_append, ih (l + b) (by omega), List.sum_reverse,
      halfScoreAux, halfScoreAux, halfScoreAux, Nat.add_zero, Nat.add_comm]
    unfold halfVal
    rw [show n - (r + bs.sum) - b = l by omega, show n - l - b = r + bs.sum by omega,
      Nat.mul_comm (r + bs.sum) l]

theorem halfScore_reverse (c : List ℕ) : halfScore c.reverse = halfScore c := by
  unfold halfScore
  rw [List.sum_reverse]
  exact halfScoreAux_reverse _ _ _ _ (by omega)

theorem six_mul_halfVal (n l b : ℕ) :
    6 * halfVal n l b =
      3 * l * (n - l - b) * (b * (b - 1)) + (n - b) * (b * (b - 1) * (b - 2)) := by
  unfold halfVal
  obtain ⟨k2, hk2⟩ := two_dvd_mul_pred b
  obtain ⟨k6, hk6⟩ := six_dvd_mul_pred_pred b
  rw [hk6, hk2]
  have h1 : 2 * k2 / 2 = k2 := by omega
  have h2 : 6 * k6 / 6 = k6 := by omega
  rw [h1, h2]
  ring

/-! ## Structural helpers for `compPerm` -/

theorem compPerm_append (s : ℕ) (c₁ c₂ : List ℕ) :
    compPerm s (c₁ ++ c₂) = compPerm s c₁ ++ compPerm (s + c₁.sum) c₂ := by
  induction c₁ generalizing s with
  | nil => simp [compPerm]
  | cons b bs ih =>
    simp only [List.cons_append, compPerm, List.sum_cons, List.append_assoc,
      Nat.add_assoc, ih (s + b)]

theorem mem_compPerm {s : ℕ} {c : List ℕ} {x : ℕ} (hx : x ∈ compPerm s c) :
    s ≤ x ∧ x < s + c.sum :=
  List.mem_range'_1.mp ((compPerm_perm s c).mem_iff.mp hx)

theorem rdl_append (u v : List ℕ) : rdl (u ++ v) = u ++ rdl v ++ u.reverse := by
  simp [rdl, List.reverse_append, List.append_assoc]

theorem rdl_length (u : List ℕ) : (rdl u).length = 2 * u.length := by
  simp [rdl]; omega

theorem mem_rdl {u : List ℕ} {x : ℕ} : x ∈ rdl u ↔ x ∈ u := by
  simp [rdl]

/-! ## Closed formulas for `c312` and `c1423` on `rdl (compPerm s c)` -/

def c312Formula : List ℕ → ℕ
  | [] => 0
  | b :: bs => 2 * bs.sum * (b * (b - 1) / 2) + 2 * (b * (b - 1) * (b - 2) / 6) + c312Formula bs

theorem c312_rdl_compPerm (s : ℕ) (c : List ℕ) :
    c312 (rdl (compPerm s c)) = c312Formula c := by
  induction c generalizing s with
  | nil => simp [compPerm, rdl, c312, c312Formula]
  | cons b bs ih =>
    rw [compPerm, rdl_append]
    set P := (List.range' s b).reverse
    set W := rdl (compPerm (s + b) bs)
    have hPW : AllLt P W := by
      intro x hx y hy
      have hx' := List.mem_range'_1.mp (List.mem_reverse.mp hx)
      have hy' := mem_compPerm (mem_rdl.mp hy)
      omega
    have hQW : AllLt P.reverse W := hPW.reverse_left
    rw [c312_sandwich hPW hQW, ih (s + b), show W.length = 2 * bs.sum by
      simp [W, rdl_length, compPerm_length]]
    have hPrev : P.reverse = List.range' s b := List.reverse_reverse _
    rw [hPrev, c12_range', show P ++ List.range' s b = (List.range' s b).reverse ++ List.range' s b
      from rfl, c312_rdl_range', c312Formula]
    omega

private theorem two_mul_halfScoreAux_shift (b l : ℕ) (c : List ℕ) :
    2 * halfScoreAux (b + (l + c.sum)) (l + b) c =
      2 * halfScoreAux (l + c.sum) l c + b * c312Formula c := by
  induction c generalizing l with
  | nil => simp [halfScoreAux, c312Formula]
  | cons x xs ih =>
    simp only [List.sum_cons, halfScoreAux, c312Formula]
    have hih := ih (l + x)
    rw [show l + x + xs.sum = l + (x + xs.sum) by omega,
      show l + x + b = l + b + x by omega] at hih
    have hval : 2 * halfVal (b + (l + (x + xs.sum))) (l + b) x =
        2 * halfVal (l + (x + xs.sum)) l x +
          b * (2 * xs.sum * (x * (x - 1) / 2) + 2 * (x * (x - 1) * (x - 2) / 6)) := by
      unfold halfVal
      rw [show b + (l + (x + xs.sum)) - (l + b) - x = xs.sum by omega,
        show l + (x + xs.sum) - l - x = xs.sum by omega,
        show b + (l + (x + xs.sum)) - x = b + (l + (x + xs.sum) - x) by omega]
      ring
    rw [Nat.mul_add, hval, hih]
    ring

theorem c1423_rdl_compPerm (s : ℕ) (c : List ℕ) :
    c1423 (rdl (compPerm s c)) = 2 * halfScore c := by
  induction c generalizing s with
  | nil => simp [compPerm, rdl, c1423, halfScore, halfScoreAux]
  | cons b bs ih =>
    rw [compPerm, rdl_append]
    set P := (List.range' s b).reverse
    set W := rdl (compPerm (s + b) bs)
    have hPW : AllLt P W := by
      intro x hx y hy
      have hx' := List.mem_range'_1.mp (List.mem_reverse.mp hx)
      have hy' := mem_compPerm (mem_rdl.mp hy)
      omega
    have hQW : AllLt P.reverse W := hPW.reverse_left
    rw [c1423_sandwich hPW hQW, ih (s + b), c312_rdl_compPerm,
      show P.length = b by simp [P],
      show W.length = 2 * bs.sum by simp [W, rdl_length, compPerm_length]]
    have hPrev : P.reverse = List.range' s b := List.reverse_reverse _
    rw [hPrev, show P = (List.range' s b).reverse from rfl, c12W_range', c1423_rdl_range',
      Nat.add_zero]
    unfold halfScore
    rw [List.sum_cons, halfScoreAux, Nat.zero_add]
    have hshift := two_mul_halfScoreAux_shift b 0 bs
    simp only [Nat.zero_add] at hshift
    have hhead : 2 * halfVal (b + bs.sum) 0 b =
        2 * bs.sum * (b * (b - 1) * (b - 2) / 6) := by
      unfold halfVal
      rw [show b + bs.sum - b = bs.sum by omega]
      ring
    rw [Nat.mul_add, hhead, hshift]
    ring

theorem occ1423_rdl_compPerm (s : ℕ) (c : List ℕ) :
    occ1423 (rdl (compPerm s c)) = 2 * halfScore c := by
  rw [occ1423_eq_c1423, c1423_rdl_compPerm]

end KrullPudwell
