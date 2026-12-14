import Proofs.Singmaster_Core
import Proofs.Singmaster_Cert3

/-! Kernel certificate steps (generated, chunked by decide +kernel). -/

namespace Singmaster

def S9c0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 2, 6], [2, 2, 2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 2, 2, 8], [2, 2, 2, 2, 2, 2, 2, 2, 9], [2, 2, 2, 2, 2, 2, 2, 2, 10], [2, 2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 2, 3, 6], [2, 2, 2, 2, 2, 2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 2, 3, 8], [2, 2, 2, 2, 2, 2, 2, 4, 4], [2, 2, 2, 2, 2, 2, 2, 4, 5], [2, 2, 2, 2, 2, 2, 2, 4, 6], [2, 2, 2, 2, 2, 2, 2, 4, 7], [2, 2, 2, 2, 2, 2, 2, 5, 5], [2, 2, 2, 2, 2, 2, 2, 5, 6], [2, 2, 2, 2, 2, 2, 2, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 4], [2, 2, 2, 2, 2, 2, 3, 3, 5], [2, 2, 2, 2, 2, 2, 3, 3, 6], [2, 2, 2, 2, 2, 2, 3, 4, 4], [2, 2, 2, 2, 2, 2, 3, 4, 5], [2, 2, 2, 2, 2, 2, 3, 4, 6], [2, 2, 2, 2, 2, 2, 3, 5, 5], [2, 2, 2, 2, 2, 2, 4, 4, 4], [2, 2, 2, 2, 2, 2, 4, 4, 5], [2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 3, 3, 3, 4], [2, 2, 2, 2, 2, 3, 3, 3, 5], [2, 2, 2, 2, 2, 3, 3, 4, 4], [2, 2, 2, 2, 2, 3, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 4], [2, 2, 2, 2, 3, 3, 3, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3, 3, 3, 3]]

def S9o0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 6], [2, 2, 2, 2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 2, 2, 3, 6], [2, 2, 2, 2, 2, 2, 2, 2, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 4, 5], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 3, 3, 4], [2, 2, 2, 2, 2, 2, 2, 3, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3]]

theorem step9_0 : nextLevel 27744 S9c0 = S9o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem step9 : nextLevel 27744 L9 = L10 := by
  have hL : L9 = S9c0 := rfl
  have e : nextLevel 27744 (S9c0) = S9o0 := by
    exact step9_0
  rw [hL, e]
  rfl

def F9o0 : List (List ℕ) := []

theorem fin9_0 : finishAll 27744 S9c0 = F9o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin9 : finishAll 27744 L9 = [] := by
  have hL : L9 = S9c0 := rfl
  rw [hL, fin9_0]
  rfl

def S10c0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 6], [2, 2, 2, 2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 2, 2, 3, 6], [2, 2, 2, 2, 2, 2, 2, 2, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 4, 5], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 3, 3, 4], [2, 2, 2, 2, 2, 2, 2, 3, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3]]

def S10o0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]]

theorem step10_0 : nextLevel 27744 S10c0 = S10o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem step10 : nextLevel 27744 L10 = L11 := by
  have hL : L10 = S10c0 := rfl
  have e : nextLevel 27744 (S10c0) = S10o0 := by
    exact step10_0
  rw [hL, e]
  rfl

def F10o0 : List (List ℕ) := []

theorem fin10_0 : finishAll 27744 S10c0 = F10o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin10 : finishAll 27744 L10 = [] := by
  have hL : L10 = S10c0 := rfl
  rw [hL, fin10_0]
  rfl

def S11c0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]]

def S11o0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]]

theorem step11_0 : nextLevel 27744 S11c0 = S11o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem step11 : nextLevel 27744 L11 = L12 := by
  have hL : L11 = S11c0 := rfl
  have e : nextLevel 27744 (S11c0) = S11o0 := by
    exact step11_0
  rw [hL, e]
  rfl

def F11o0 : List (List ℕ) := []

theorem fin11_0 : finishAll 27744 S11c0 = F11o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin11 : finishAll 27744 L11 = [] := by
  have hL : L11 = S11c0 := rfl
  rw [hL, fin11_0]
  rfl

def S12c0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]]

def S12o0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

theorem step12_0 : nextLevel 27744 S12c0 = S12o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem step12 : nextLevel 27744 L12 = L13 := by
  have hL : L12 = S12c0 := rfl
  have e : nextLevel 27744 (S12c0) = S12o0 := by
    exact step12_0
  rw [hL, e]
  rfl

def F12o0 : List (List ℕ) := []

theorem fin12_0 : finishAll 27744 S12c0 = F12o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin12 : finishAll 27744 L12 = [] := by
  have hL : L12 = S12c0 := rfl
  rw [hL, fin12_0]
  rfl

def S13c0 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

def S13o0 : List (List ℕ) := []

theorem step13_0 : nextLevel 27744 S13c0 = S13o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem step13 : nextLevel 27744 L13 = L14 := by
  have hL : L13 = S13c0 := rfl
  have e : nextLevel 27744 (S13c0) = S13o0 := by
    exact step13_0
  rw [hL, e]
  rfl

def F13o0 : List (List ℕ) := []

theorem fin13_0 : finishAll 27744 S13c0 = F13o0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin13 : finishAll 27744 L13 = [] := by
  have hL : L13 = S13c0 := rfl
  rw [hL, fin13_0]
  rfl

end Singmaster
