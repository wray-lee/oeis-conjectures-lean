import Proofs.LehmerLin4

/-!
Two consequences of the classification of homomesic combinations of patterns of length four:
the same classification for length three, and the description of all sets of patterns of
length four whose total count is homomesic.
-/

namespace LehmerLin4

open LehmerHomomesy Finset

/-! ### Length three -/

theorem code_pat3 : ∀ i : Fin 6, (lehmerCodeOf (pat3 i) 0).1 = i.1 / 2 ∧
    (lehmerCodeOf (pat3 i) 1).1 = i.1 % 2 ∧ (lehmerCodeOf (pat3 i) 2).1 = 0 := by
  decide +kernel

/-- A pattern index of length four whose deletion is the length-three index `i`. -/
def up (i : Fin 6) : Fin 24 := ⟨i.1, by omega⟩

theorem del4_up (i : Fin 6) : del4 (up i) = i := Fin.ext (Nat.mod_eq_of_lt i.2)

theorem slots3_up15 : ∀ i, slots3 (dd 15) (up i) = ![2, -2, -2, 2, 0, 0] i := by decide +kernel

theorem slots3_up16 : ∀ i, slots3 (dd 16) (up i) = ![2, -2, 0, 0, -2, 2] i := by decide +kernel

theorem slots3_linear (u : Fin 24 → ℤ) (q : Fin 24) :
    slots3 u q = ∑ p, u p * slots3 (delta p) q := by
  unfold slots3
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : del4 r = del4 q
  · simp only [h, ite_true]
    exact slots_linear u r
  · simp only [h, ite_false, mul_zero, sum_const_zero]

/-- For `n ≥ 8`, a linear combination of the six classical patterns of length three is homomesic
under Lehmer code rotation if and only if its coefficients are sums of functions of the single
Lehmer digits of the pattern. -/
theorem classical3_combination_homomesic_iff {n : ℕ} (hn : 8 ≤ n)
    (c : Equiv.Perm (Fin 3) → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ pat : Equiv.Perm (Fin 3), c pat * (occClassical pat σ : ℤ)) ↔
    ∃ g : Fin 3 → ℕ → ℤ, ∀ pat, c pat = ∑ j, g j (lehmerCodeOf pat j).1 := by
  constructor
  · intro h
    let e : Fin 6 ≃ Equiv.Perm (Fin 3) :=
      Equiv.ofBijective pat3 ⟨pat3_injective, pat3_surjective⟩
    let c' : Fin 24 → ℤ := fun p => ∑ i : Fin 6, c (pat3 i) * slots3 (delta p) (up i)
    have pair : ∀ u : Fin 24 → ℤ, ∑ p, c' p * u p = ∑ i, c (pat3 i) * slots3 u (up i) := by
      intro u
      simp only [c', sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [slots3_linear u, mul_sum]
      exact sum_congr rfl fun p _ => by ring
    have h1 : IsHomomesicZ (lin c' (n := n)) := by
      refine isHomomesicZ_congr (fun σ => ?_) (isHomomesicZ_smul h ((n : ℤ) - 3))
      unfold lin
      rw [pair fun r => (occClassical (pat4 r) σ : ℤ),
        ← Equiv.sum_comp e fun pat => c pat * (occClassical pat σ : ℤ), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← expand3, del4_up, show e i = pat3 i from rfl]
      ring
    have r1 := vanish hn h1 15
    have r2 := vanish hn h1 16
    rw [pair] at r1 r2
    simp only [slots3_up15, slots3_up16, Fin.sum_univ_six, Matrix.cons_val] at r1 r2
    refine ⟨![fun a => if a = 0 then c (pat3 0) else if a = 1 then c (pat3 2) else c (pat3 4),
      fun b => if b = 0 then 0 else c (pat3 1) - c (pat3 0), fun _ => 0], ?_⟩
    intro pat
    obtain ⟨i, rfl⟩ := pat3_surjective pat
    obtain ⟨c0, c1, c2⟩ := code_pat3 i
    rw [Fin.sum_univ_three, c0, c1, c2]
    fin_cases i <;> simp <;> linarith
  · rintro ⟨g, hg⟩
    exact isHomomesicZ_congr (fun σ => sum_congr rfl fun pat _ => by rw [hg])
      (homomesic_of_digit_sum g)

/-! ### Sets of patterns of length four -/

/-- A zero-one function that is a sum of functions of three independent variables depends on
one of them only. -/
theorem zero_one_cases {z a1 a2 a3 b1 b2 e : ℤ} (hz : 0 ≤ z ∧ z ≤ 1) (h1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (h2 : 0 ≤ a2 ∧ a2 ≤ 1) (h3 : 0 ≤ a3 ∧ a3 ≤ 1) (h4 : 0 ≤ b1 ∧ b1 ≤ 1) (h5 : 0 ≤ b2 ∧ b2 ≤ 1)
    (h6 : 0 ≤ e ∧ e ≤ 1)
    (p11 : 0 ≤ a1 + b1 + z - 2 * z ∧ a1 + b1 + z - 2 * z ≤ 1)
    (p12 : 0 ≤ a1 + b2 + z - 2 * z ∧ a1 + b2 + z - 2 * z ≤ 1)
    (p21 : 0 ≤ a2 + b1 + z - 2 * z ∧ a2 + b1 + z - 2 * z ≤ 1)
    (p22 : 0 ≤ a2 + b2 + z - 2 * z ∧ a2 + b2 + z - 2 * z ≤ 1)
    (p31 : 0 ≤ a3 + b1 + z - 2 * z ∧ a3 + b1 + z - 2 * z ≤ 1)
    (p32 : 0 ≤ a3 + b2 + z - 2 * z ∧ a3 + b2 + z - 2 * z ≤ 1)
    (q1 : 0 ≤ a1 + z + e - 2 * z ∧ a1 + z + e - 2 * z ≤ 1)
    (q2 : 0 ≤ a2 + z + e - 2 * z ∧ a2 + z + e - 2 * z ≤ 1)
    (q3 : 0 ≤ a3 + z + e - 2 * z ∧ a3 + z + e - 2 * z ≤ 1)
    (r1 : 0 ≤ z + b1 + e - 2 * z ∧ z + b1 + e - 2 * z ≤ 1)
    (r2 : 0 ≤ z + b2 + e - 2 * z ∧ z + b2 + e - 2 * z ≤ 1) :
    (b1 = z ∧ b2 = z ∧ e = z) ∨ (a1 = z ∧ a2 = z ∧ a3 = z ∧ e = z) ∨
      (a1 = z ∧ a2 = z ∧ a3 = z ∧ b1 = z ∧ b2 = z) := by
  by_cases k1 : a1 = z
  · by_cases k2 : a2 = z
    · by_cases k3 : a3 = z
      · by_cases k4 : e = z
        · exact Or.inr (Or.inl ⟨k1, k2, k3, k4⟩)
        · exact Or.inr (Or.inr ⟨k1, k2, k3, by omega, by omega⟩)
      · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega, by omega⟩

/-- For `n ≥ 8`, the total count of a set `A` of classical patterns of length four is homomesic
if and only if membership in `A` depends on a single Lehmer digit of the pattern. -/
theorem classical4_set_homomesic_iff {n : ℕ} (hn : 8 ≤ n) (A : Finset (Equiv.Perm (Fin 4))) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => ∑ pat ∈ A, (occClassical pat σ : ℤ)) ↔
    ∃ (j : Fin 4) (V : Finset ℕ), ∀ pat, pat ∈ A ↔ (lehmerCodeOf pat j).1 ∈ V := by
  classical
  have hsum : ∀ σ : Equiv.Perm (Fin n), ∑ pat : Equiv.Perm (Fin 4),
      (if pat ∈ A then (1 : ℤ) else 0) * (occClassical pat σ : ℤ) =
        ∑ pat ∈ A, (occClassical pat σ : ℤ) := fun σ => by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  constructor
  · intro h
    let e : Fin 24 ≃ Equiv.Perm (Fin 4) :=
      Equiv.ofBijective pat4 ⟨pat4_injective, pat4_surjective⟩
    let C : Fin 24 → ℤ := fun q => if pat4 q ∈ A then 1 else 0
    have h1 : IsHomomesicZ (lin C (n := n)) :=
      isHomomesicZ_congr (fun σ => (hsum σ).symm.trans (Equiv.sum_comp e fun pat =>
        (if pat ∈ A then (1 : ℤ) else 0) * (occClassical pat σ : ℤ)).symm) h
    have h2 := coeff_eq (vanish hn h1)
    have hb : ∀ q, 0 ≤ C q ∧ C q ≤ 1 := fun q => by dsimp only [C]; split_ifs <;> simp
    have hm : ∀ q, pat4 q ∈ A ↔ C q = 1 := fun q => by dsimp only [C]; split_ifs <;> simp [*]
    let D : ℕ → ℤ := fun i => if hi : i < 24 then C ⟨i, hi⟩ else 0
    have hD : ∀ i (hi : i < 24), D i = C ⟨i, hi⟩ := fun i hi => dite_eq_left hi
    have hDb : ∀ i, 0 ≤ D i ∧ D i ≤ 1 := fun i => by
      dsimp only [D]; split_ifs
      · exact hb _
      · simp
    have h3 : ∀ i, i < 24 → D i = D (6 * (i / 6)) + D (2 * (i % 6 / 2)) + D (i % 2) - 2 * D 0 := by
      intro i hi
      rw [hD i hi, hD (6 * (i / 6)) (by omega), hD (2 * (i % 6 / 2)) (by omega),
        hD (i % 2) (by omega), hD 0 (by omega)]
      exact h2 ⟨i, hi⟩
    have key : (D 2 = D 0 ∧ D 4 = D 0 ∧ D 1 = D 0) ∨
        (D 6 = D 0 ∧ D 12 = D 0 ∧ D 18 = D 0 ∧ D 1 = D 0) ∨
        (D 6 = D 0 ∧ D 12 = D 0 ∧ D 18 = D 0 ∧ D 2 = D 0 ∧ D 4 = D 0) :=
      zero_one_cases (hDb 0) (hDb 6) (hDb 12) (hDb 18) (hDb 2) (hDb 4) (hDb 1)
        (h3 8 (by omega) ▸ hDb 8) (h3 10 (by omega) ▸ hDb 10) (h3 14 (by omega) ▸ hDb 14)
        (h3 16 (by omega) ▸ hDb 16) (h3 20 (by omega) ▸ hDb 20) (h3 22 (by omega) ▸ hDb 22)
        (h3 7 (by omega) ▸ hDb 7) (h3 13 (by omega) ▸ hDb 13) (h3 19 (by omega) ▸ hDb 19)
        (h3 3 (by omega) ▸ hDb 3) (h3 5 (by omega) ▸ hDb 5)
    have fin : ∀ (j : Fin 4) (s : ℕ), (∀ q : Fin 24, D q.1 = D (s * (lehmerCodeOf (pat4 q) j).1)) →
        ∃ (j : Fin 4) (V : Finset ℕ), ∀ pat, pat ∈ A ↔ (lehmerCodeOf pat j).1 ∈ V := by
      intro j s hs
      refine ⟨j, (range 4).filter fun v => D (s * v) = 1, fun pat => ?_⟩
      obtain ⟨q, rfl⟩ := pat4_surjective pat
      have hlt : (lehmerCodeOf (pat4 q) j).1 < 4 :=
        lt_of_lt_of_le (lehmerCodeOf (pat4 q) j).2 (Nat.sub_le _ _)
      rw [hm, mem_filter, mem_range, ← hs q, hD q.1 q.2]
      exact ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩
    rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4, k5⟩
    · refine fin 0 6 fun q => ?_
      have hb' : q.1 % 6 / 2 = 0 ∨ q.1 % 6 / 2 = 1 ∨ q.1 % 6 / 2 = 2 := by omega
      have he : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
      rw [(code_pat4 q).1, h3 q.1 q.2]
      rcases hb' with hb' | hb' | hb' <;> rcases he with he | he <;> rw [hb', he] <;>
        norm_num <;> linarith
    · refine fin 1 2 fun q => ?_
      have ha : q.1 / 6 = 0 ∨ q.1 / 6 = 1 ∨ q.1 / 6 = 2 ∨ q.1 / 6 = 3 := by omega
      have he : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
      rw [(code_pat4 q).2.1, h3 q.1 q.2]
      rcases ha with ha | ha | ha | ha <;> rcases he with he | he <;> rw [ha, he] <;>
        norm_num <;> linarith
    · refine fin 2 1 fun q => ?_
      have ha : q.1 / 6 = 0 ∨ q.1 / 6 = 1 ∨ q.1 / 6 = 2 ∨ q.1 / 6 = 3 := by omega
      have hb' : q.1 % 6 / 2 = 0 ∨ q.1 % 6 / 2 = 1 ∨ q.1 % 6 / 2 = 2 := by omega
      rw [(code_pat4 q).2.2.1, h3 q.1 q.2, one_mul]
      rcases ha with ha | ha | ha | ha <;> rcases hb' with hb' | hb' | hb' <;> rw [ha, hb'] <;>
        norm_num <;> linarith
  · rintro ⟨j, V, hV⟩
    refine isHomomesicZ_congr (fun σ => ?_)
      (homomesic_of_digit_sum fun i v => if i = j ∧ v ∈ V then 1 else 0)
    rw [← hsum σ]
    refine sum_congr rfl fun pat _ => ?_
    congr 1
    rw [sum_eq_single j]
    · simp only [true_and, hV]
    · intro i _ hi
      simp only [hi, false_and, ite_false]
    · exact fun h => absurd (mem_univ _) h

end LehmerLin4
