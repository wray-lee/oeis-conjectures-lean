import Proofs.LehmerEdge_Orbit

/-!
Four patterns of length seven at `n = 9` for which the window sums vanish:
masks `111101` and `111011`. Two orbits with different numbers of occurrences
show that they are not homomesic.
-/

set_option Elab.async false

namespace LehmerHomomesy

open Finset LehmerCharExcept

def mask7a : Fin (7 - 1) → Bool := fun i => !(i.1 == 4)
def mask7b : Fin (7 - 1) → Bool := fun i => !(i.1 == 3)

def T7a : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 7, 8], [1, 2, 3, 4, 5, 6, 7],
   [1, 2, 3, 4, 5, 7, 8], [2, 3, 4, 5, 6, 7, 8]]

def T7b : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 3, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7],
   [1, 2, 3, 4, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8]]

theorem ofFn_seven {n : ℕ} (idx : Fin 7 → Fin n) : List.ofFn (fun i => (idx i).1) =
    [(idx 0).1, (idx 1).1, (idx 2).1, (idx 3).1, (idx 4).1, (idx 5).1, (idx 6).1] := by
  simp [List.ofFn_succ]

theorem places7a : Places 9 7 mask7a T7a := by
  have hT : T7a = (List.range 9).flatMap fun a =>
      ((List.range 9).filter fun c => Nat.blt (a + 4) c && Nat.blt (c + 1) 9).map
        fun c => [a, a + 1, a + 2, a + 3, a + 4, c, c + 1] := by decide +kernel
  intro t
  rw [hT]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a, ha, c, ⟨hc, h⟩, rfl⟩
    rw [Bool.and_eq_true] at h
    have l1 := Nat.le_of_ble_eq_true h.1
    have l2 := Nat.le_of_ble_eq_true h.2
    refine ⟨![⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, by omega⟩, ⟨a + 3, by omega⟩, ⟨a + 4, by omega⟩, ⟨c, by omega⟩, ⟨c + 1, by omega⟩], ⟨?_, ?_⟩, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> (rw [Fin.lt_def]; simp <;> omega)
    · intro i hi
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd hi (by decide)
      · rfl
    · rw [ofFn_seven]; rfl
  · rintro ⟨idx, ⟨hs, hadj⟩, rfl⟩
    have e0 : (idx 1).1 = (idx 0).1 + 1 := hadj ⟨0, by omega⟩ rfl
    have e1 : (idx 2).1 = (idx 1).1 + 1 := hadj ⟨1, by omega⟩ rfl
    have e2 : (idx 3).1 = (idx 2).1 + 1 := hadj ⟨2, by omega⟩ rfl
    have e3 : (idx 4).1 = (idx 3).1 + 1 := hadj ⟨3, by omega⟩ rfl
    have e5 : (idx 6).1 = (idx 5).1 + 1 := hadj ⟨5, by omega⟩ rfl
    have l1 : (idx 4).1 < (idx 5).1 := hs (by decide)
    refine ⟨(idx 0).1, (idx 0).2, (idx 5).1, ⟨(idx 5).2, ?_⟩, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le ?_, Nat.ble_eq_true_of_le ?_⟩
      · omega
      · have := (idx 6).2; omega
    · rw [ofFn_seven, e5, e3, e2, e1, e0] <;> rfl

theorem places7b : Places 9 7 mask7b T7b := by
  have hT : T7b = (List.range 9).flatMap fun a =>
      ((List.range 9).filter fun c => Nat.blt (a + 3) c && Nat.blt (c + 2) 9).map
        fun c => [a, a + 1, a + 2, a + 3, c, c + 1, c + 2] := by decide +kernel
  intro t
  rw [hT]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a, ha, c, ⟨hc, h⟩, rfl⟩
    rw [Bool.and_eq_true] at h
    have l1 := Nat.le_of_ble_eq_true h.1
    have l2 := Nat.le_of_ble_eq_true h.2
    refine ⟨![⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, by omega⟩, ⟨a + 3, by omega⟩, ⟨c, by omega⟩, ⟨c + 1, by omega⟩, ⟨c + 2, by omega⟩], ⟨?_, ?_⟩, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> (rw [Fin.lt_def]; simp <;> omega)
    · intro i hi
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact absurd hi (by decide)
      · rfl
      · rfl
    · rw [ofFn_seven]; rfl
  · rintro ⟨idx, ⟨hs, hadj⟩, rfl⟩
    have e0 : (idx 1).1 = (idx 0).1 + 1 := hadj ⟨0, by omega⟩ rfl
    have e1 : (idx 2).1 = (idx 1).1 + 1 := hadj ⟨1, by omega⟩ rfl
    have e2 : (idx 3).1 = (idx 2).1 + 1 := hadj ⟨2, by omega⟩ rfl
    have e4 : (idx 5).1 = (idx 4).1 + 1 := hadj ⟨4, by omega⟩ rfl
    have e5 : (idx 6).1 = (idx 5).1 + 1 := hadj ⟨5, by omega⟩ rfl
    have l1 : (idx 3).1 < (idx 4).1 := hs (by decide)
    refine ⟨(idx 0).1, (idx 0).2, (idx 4).1, ⟨(idx 4).2, ?_⟩, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le ?_, Nat.ble_eq_true_of_le ?_⟩
      · omega
      · have := (idx 6).2; omega
    · rw [ofFn_seven, e5, e4, e2, e1, e0] <;> rfl

theorem orbit7_a0 : WitnessData.sumScalarOverOrbit (cnt T7a [3, 0, 6, 5, 1, 2, 4])
    (WitnessData.orbitPerms 9 2520 (zeroCode 9)) = 0 := by decide +kernel

theorem orbit7_a1 : WitnessData.sumScalarOverOrbit (cnt T7a [3, 0, 6, 5, 1, 2, 4])
    (WitnessData.orbitPerms 9 2520 (unitCode 9 3)) = 1 := by decide +kernel

theorem except7_a (pat : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, (pat i).1 = [1, 4, 5, 0, 6, 3, 2].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) => (occGen pat mask7a σ : ℤ)) :=
  not_homomesic_of_cnt (k := 6) (c := 3) (by omega) orbitPeriod_nine pat _ places7a (by decide)
    [3, 0, 6, 5, 1, 2, 4] rfl (symm_vals pat _ _ h (by decide)) orbit7_a0 orbit7_a1 (by decide)

theorem orbit7_b0 : WitnessData.sumScalarOverOrbit (cnt T7a [4, 2, 1, 5, 6, 0, 3])
    (WitnessData.orbitPerms 9 2520 (zeroCode 9)) = 0 := by decide +kernel

theorem orbit7_b1 : WitnessData.sumScalarOverOrbit (cnt T7a [4, 2, 1, 5, 6, 0, 3])
    (WitnessData.orbitPerms 9 2520 (unitCode 9 3)) = 2 := by decide +kernel

theorem except7_b (pat : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, (pat i).1 = [5, 2, 1, 6, 0, 3, 4].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) => (occGen pat mask7a σ : ℤ)) :=
  not_homomesic_of_cnt (k := 6) (c := 3) (by omega) orbitPeriod_nine pat _ places7a (by decide)
    [4, 2, 1, 5, 6, 0, 3] rfl (symm_vals pat _ _ h (by decide)) orbit7_b0 orbit7_b1 (by decide)

theorem orbit7_c0 : WitnessData.sumScalarOverOrbit (cnt T7b [6, 1, 0, 5, 3, 2, 4])
    (WitnessData.orbitPerms 9 2520 (zeroCode 9)) = 0 := by decide +kernel

theorem orbit7_c1 : WitnessData.sumScalarOverOrbit (cnt T7b [6, 1, 0, 5, 3, 2, 4])
    (WitnessData.orbitPerms 9 2520 (unitCode 9 5)) = 10 := by decide +kernel

theorem except7_c (pat : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, (pat i).1 = [2, 1, 5, 4, 6, 3, 0].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) => (occGen pat mask7b σ : ℤ)) :=
  not_homomesic_of_cnt (k := 6) (c := 5) (by omega) orbitPeriod_nine pat _ places7b (by decide)
    [6, 1, 0, 5, 3, 2, 4] rfl (symm_vals pat _ _ h (by decide)) orbit7_c0 orbit7_c1 (by decide)

theorem orbit7_d0 : WitnessData.sumScalarOverOrbit (cnt T7b [4, 2, 3, 5, 0, 1, 6])
    (WitnessData.orbitPerms 9 2520 (zeroCode 9)) = 0 := by decide +kernel

theorem orbit7_d1 : WitnessData.sumScalarOverOrbit (cnt T7b [4, 2, 3, 5, 0, 1, 6])
    (WitnessData.orbitPerms 9 2520 (unitCode 9 3)) = 9 := by decide +kernel

theorem except7_d (pat : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, (pat i).1 = [4, 5, 1, 2, 0, 3, 6].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) => (occGen pat mask7b σ : ℤ)) :=
  not_homomesic_of_cnt (k := 6) (c := 3) (by omega) orbitPeriod_nine pat _ places7b (by decide)
    [4, 2, 3, 5, 0, 1, 6] rfl (symm_vals pat _ _ h (by decide)) orbit7_d0 orbit7_d1 (by decide)

end LehmerHomomesy
