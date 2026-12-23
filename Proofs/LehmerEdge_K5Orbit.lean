import Proofs.LehmerEdge_Orbit

/-!
Four patterns of length five for which every window sum vanishes.

Two orbits with different numbers of occurrences show that they are not
homomesic: masks `1001` at `n = 6` and `0101` at `n = 8`.
-/

set_option Elab.async false

namespace LehmerHomomesy

open Finset LehmerCharExcept

def mask1001 : Fin (5 - 1) → Bool := fun i => i.1 == 0 || i.1 == 3
def mask0101 : Fin (5 - 1) → Bool := fun i => i.1 == 1 || i.1 == 3

/-- Both masks: three free positions `a < c < d` with gaps. -/
theorem places_iff {n : ℕ} (adj : Fin (5 - 1) → Bool) (f : ℕ → ℕ → ℕ → List ℕ)
    (g : ℕ → ℕ → ℕ → Bool)
    (h1 : ∀ idx : Fin 5 → Fin n, StrictMono idx → (∀ i : Fin (5 - 1), adj i = true →
      (idx ⟨i.1 + 1, by omega⟩).1 = (idx ⟨i.1, by omega⟩).1 + 1) →
      ∃ a < n, ∃ c < n, ∃ d < n, g a c d = true ∧ f a c d = List.ofFn fun i => (idx i).1)
    (h2 : ∀ a < n, ∀ c < n, ∀ d < n, g a c d = true → ∃ idx : Fin 5 → Fin n, (StrictMono idx ∧
      ∀ i : Fin (5 - 1), adj i = true →
        (idx ⟨i.1 + 1, by omega⟩).1 = (idx ⟨i.1, by omega⟩).1 + 1) ∧
      List.ofFn (fun i => (idx i).1) = f a c d) :
    Places n 5 adj ((List.range n).flatMap fun a => (List.range n).flatMap fun c =>
      ((List.range n).filter (g a c)).map (f a c)) := by
  intro t
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a, ha, c, hc, d, ⟨hd, hg⟩, rfl⟩
    exact h2 a ha c hc d hd hg
  · rintro ⟨idx, ⟨hs, hadj⟩, rfl⟩
    obtain ⟨a, ha, c, hc, d, hd, hg, he⟩ := h1 idx hs hadj
    exact ⟨a, ha, c, hc, d, ⟨hd, hg⟩, he⟩

theorem strictMono_vec {n : ℕ} {a b c d e : Fin n} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < e) : StrictMono ![a, b, c, d, e] := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem ofFn_five {n : ℕ} (idx : Fin 5 → Fin n) : List.ofFn (fun i => (idx i).1) =
    [(idx 0).1, (idx 1).1, (idx 2).1, (idx 3).1, (idx 4).1] := by
  simp [List.ofFn_succ]

def T1001 : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 5], [0, 1, 3, 4, 5], [1, 2, 3, 4, 5]]

def T0101 : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 5], [0, 1, 2, 5, 6], [0, 1, 2, 6, 7], [0, 2, 3, 4, 5], [0, 2,
   3, 5, 6], [0, 2, 3, 6, 7], [0, 3, 4, 5, 6], [0, 3, 4, 6, 7], [0, 4, 5, 6, 7], [1, 2, 3, 4,
   5], [1, 2, 3, 5, 6], [1, 2, 3, 6, 7], [1, 3, 4, 5, 6], [1, 3, 4, 6, 7], [1, 4, 5, 6, 7], [2,
   3, 4, 5, 6], [2, 3, 4, 6, 7], [2, 4, 5, 6, 7], [3, 4, 5, 6, 7]]

theorem places1001 : Places 6 5 mask1001 T1001 := by
  have h := places_iff (n := 6) mask1001 (fun a c d => [a, a + 1, c, d, d + 1])
    (fun a c d => Nat.blt (a + 1) c && Nat.blt c d && Nat.blt (d + 1) 6) ?_ ?_
  · convert h using 1
    decide +kernel
  · intro idx hs hadj
    have e1 : (idx 1).1 = (idx 0).1 + 1 := hadj ⟨0, by omega⟩ rfl
    have e4 : (idx 4).1 = (idx 3).1 + 1 := hadj ⟨3, by omega⟩ rfl
    have l1 : (idx 1).1 < (idx 2).1 := hs (by decide)
    have l2 : (idx 2).1 < (idx 3).1 := hs (by decide)
    refine ⟨_, (idx 0).2, _, (idx 2).2, _, (idx 3).2, ?_, ?_⟩
    · simp only [Bool.and_eq_true]
      refine ⟨⟨Nat.ble_eq_true_of_le ?_, Nat.ble_eq_true_of_le l2⟩, Nat.ble_eq_true_of_le ?_⟩
      · omega
      · have := (idx 4).2; omega
    · rw [ofFn_five, e1, e4]
  · intro a ha c hc d hd h
    simp only [Bool.and_eq_true] at h
    have l1 := Nat.le_of_ble_eq_true h.1.1
    have l2 := Nat.le_of_ble_eq_true h.1.2
    have l3 := Nat.le_of_ble_eq_true h.2
    refine ⟨![⟨a, ha⟩, ⟨a + 1, by omega⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨d + 1, by omega⟩],
      ⟨strictMono_vec ?_ ?_ ?_ ?_, ?_⟩, ?_⟩
    · exact Nat.lt_succ_self a
    · exact l1
    · exact l2
    · exact Nat.lt_succ_self d
    · intro i hi
      fin_cases i
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · rfl
    · rw [ofFn_five]; rfl

theorem places0101 : Places 8 5 mask0101 T0101 := by
  have h := places_iff (n := 8) mask0101 (fun a c d => [a, c, c + 1, d, d + 1])
    (fun a c d => Nat.blt a c && Nat.blt (c + 1) d && Nat.blt (d + 1) 8) ?_ ?_
  · convert h using 1
    decide +kernel
  · intro idx hs hadj
    have e2 : (idx 2).1 = (idx 1).1 + 1 := hadj ⟨1, by omega⟩ rfl
    have e4 : (idx 4).1 = (idx 3).1 + 1 := hadj ⟨3, by omega⟩ rfl
    have l1 : (idx 0).1 < (idx 1).1 := hs (by decide)
    have l2 : (idx 2).1 < (idx 3).1 := hs (by decide)
    refine ⟨_, (idx 0).2, _, (idx 1).2, _, (idx 3).2, ?_, ?_⟩
    · simp only [Bool.and_eq_true]
      refine ⟨⟨Nat.ble_eq_true_of_le l1, Nat.ble_eq_true_of_le ?_⟩, Nat.ble_eq_true_of_le ?_⟩
      · omega
      · have := (idx 4).2; omega
    · rw [ofFn_five, e2, e4]
  · intro a ha c hc d hd h
    simp only [Bool.and_eq_true] at h
    have l1 := Nat.le_of_ble_eq_true h.1.1
    have l2 := Nat.le_of_ble_eq_true h.1.2
    have l3 := Nat.le_of_ble_eq_true h.2
    refine ⟨![⟨a, ha⟩, ⟨c, hc⟩, ⟨c + 1, by omega⟩, ⟨d, hd⟩, ⟨d + 1, by omega⟩],
      ⟨strictMono_vec ?_ ?_ ?_ ?_, ?_⟩, ?_⟩
    · exact l1
    · exact Nat.lt_succ_self c
    · exact l2
    · exact Nat.lt_succ_self d
    · intro i hi
      fin_cases i
      · exact absurd hi (by decide)
      · rfl
      · exact absurd hi (by decide)
      · rfl
    · rw [ofFn_five]; rfl

theorem orbit_a0 : WitnessData.sumScalarOverOrbit (cnt T1001 [3, 0, 4, 1, 2])
    (WitnessData.orbitPerms 6 60 (zeroCode 6)) = 2 := by decide +kernel

theorem orbit_a1 : WitnessData.sumScalarOverOrbit (cnt T1001 [3, 0, 4, 1, 2])
    (WitnessData.orbitPerms 6 60 (unitCode 6 0)) = 3 := by decide +kernel

theorem except5_a (pat : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, (pat i).1 = [1, 3, 4, 0, 2].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 6) => (occGen pat mask1001 σ : ℤ)) := by
  exact not_homomesic_of_cnt (k := 4) (c := 0) (by omega) (by decide) pat _ places1001 (by decide) [3, 0, 4, 1, 2] rfl
    (symm_vals pat _ _ h (by decide)) orbit_a0 orbit_a1 (by decide)

theorem orbit_b0 : WitnessData.sumScalarOverOrbit (cnt T1001 [2, 1, 4, 0, 3])
    (WitnessData.orbitPerms 6 60 (zeroCode 6)) = 2 := by decide +kernel

theorem orbit_b1 : WitnessData.sumScalarOverOrbit (cnt T1001 [2, 1, 4, 0, 3])
    (WitnessData.orbitPerms 6 60 (unitCode 6 0)) = 5 := by decide +kernel

theorem except5_b (pat : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, (pat i).1 = [3, 1, 0, 4, 2].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 6) => (occGen pat mask1001 σ : ℤ)) := by
  exact not_homomesic_of_cnt (k := 4) (c := 0) (by omega) (by decide) pat _ places1001 (by decide) [2, 1, 4, 0, 3] rfl
    (symm_vals pat _ _ h (by decide)) orbit_b0 orbit_b1 (by decide)

theorem orbit_c0 : WitnessData.sumScalarOverOrbit (cnt T0101 [4, 0, 1, 2, 3])
    (WitnessData.orbitPerms 8 840 (zeroCode 8)) = 264 := by decide +kernel

theorem orbit_c1 : WitnessData.sumScalarOverOrbit (cnt T0101 [4, 0, 1, 2, 3])
    (WitnessData.orbitPerms 8 840 (unitCode 8 0)) = 238 := by decide +kernel

theorem except5_c (pat : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, (pat i).1 = [1, 2, 3, 4, 0].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 8) => (occGen pat mask0101 σ : ℤ)) := by
  exact not_homomesic_of_cnt (k := 4) (c := 0) (by omega) (by decide) pat _ places0101 (by decide) [4, 0, 1, 2, 3] rfl
    (symm_vals pat _ _ h (by decide)) orbit_c0 orbit_c1 (by decide)

theorem orbit_d0 : WitnessData.sumScalarOverOrbit (cnt T0101 [3, 2, 1, 0, 4])
    (WitnessData.orbitPerms 8 840 (zeroCode 8)) = 264 := by decide +kernel

theorem orbit_d1 : WitnessData.sumScalarOverOrbit (cnt T0101 [3, 2, 1, 0, 4])
    (WitnessData.orbitPerms 8 840 (unitCode 8 0)) = 237 := by decide +kernel

theorem except5_d (pat : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, (pat i).1 = [3, 2, 1, 0, 4].getD i.1 0) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 8) => (occGen pat mask0101 σ : ℤ)) := by
  exact not_homomesic_of_cnt (k := 4) (c := 0) (by omega) (by decide) pat _ places0101 (by decide) [3, 2, 1, 0, 4] rfl
    (symm_vals pat _ _ h (by decide)) orbit_d0 orbit_d1 (by decide)

end LehmerHomomesy
