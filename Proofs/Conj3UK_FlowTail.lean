import Proofs.Conj3UK_Flow

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: flow chaining with tail exits

`kk_tail_zero` gives `kk = 0` on `[Qb, n)`, so a move landing in `[Qb, n)` is an exit just like a
move landing below `0`.  Only states `w < Qb` then need a rank.

* `kflow_bound_of_rank_tail`: the chaining theorem of `Conj3UK_Flow` with tail exits;
* `kG5_of_flow_tail`: the G5 corollary from a bound function on `[0, Qb)`.
-/

namespace Leaper

theorem kcellB_lt_Qb {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kcellB k d r t j l < kQb k d r := by
  unfold kcellB kQb
  have h2kd : 0 < 2 * k * d := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hd
  set Q := (4 * k - 2) * (2 * k * d + r) with hQ
  have hQ0 : 0 < Q := Nat.mul_pos (by omega) (by omega)
  omega

theorem kQb_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kQb k d r < 4 * k * (2 * k * d + r) - d := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb := k_cell_b_pos (k := k) (d := d) (r := r) hk hd
  omega

/-- Chaining with tail exits.  For states `w < Qb`: the chosen move is legal; its successor
row `far` is an exit (`far < 0`, or `Qb ≤ far < n` where `kk = 0`) or `far < Qb` with smaller
rank; and `wt + B far (-c) ≤ B w c`, with `B` read as `0` at both kinds of exit.  Then
`c * kk w ≤ B w c` for every `w < Qb`. -/
theorem kflow_bound_of_rank_tail {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk)
    (mv : ℕ → ℤ → KMove) (rho : ℕ → ℤ → ℕ) (B : ℕ → ℤ → ℤ)
    (hleg : ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 → KLegal k d r w (mv w c))
    (hrho : ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      knext k d r (mv w c) w < 0 ∨
        ((kQb k d r : ℤ) ≤ knext k d r (mv w c) w ∧
          knext k d r (mv w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ)) ∨
        (knext k d r (mv w c) w < (kQb k d r : ℤ) ∧
          rho (knext k d r (mv w c) w).toNat (-c) < rho w c))
    (hB : ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      kwt k d r c (mv w c) w +
        kstepVal (fun u => if u < kQb k d r then B u (-c) else 0) (knext k d r (mv w c) w) ≤
          B w c) :
    ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 → c * kk w ≤ B w c := by
  have hk1 : 1 ≤ k := by omega
  have hQn := kQb_lt_n (k := k) (d := d) (r := r) hk1 hd
  have htail := kk_tail_zero hk hd hr hmr hcop hbits
  have aux : ∀ R : ℕ, ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      rho w c < R → c * kk w ≤ B w c := by
    intro R
    induction R using Nat.strong_induction_on with
    | _ R ih =>
      intro w hw c hc hlt
      have hwn : w < 4 * k * (2 * k * d + r) - d := by omega
      have hstep := kstep_move hk hd hr hmr hbits hwn (hleg w hw c hc) hc
      have hBc := hB w hw c hc
      by_cases hneg : knext k d r (mv w c) w < 0
      · have hkz : kstepVal kk (knext k d r (mv w c) w) = 0 := kstepVal_of_neg hneg
        have hBz : kstepVal (fun u => if u < kQb k d r then B u (-c) else 0)
            (knext k d r (mv w c) w) = 0 := kstepVal_of_neg hneg
        rw [hkz, mul_zero, add_zero] at hstep
        rw [hBz, add_zero] at hBc
        exact hstep.trans hBc
      · have h0 : 0 ≤ knext k d r (mv w c) w := by omega
        set f := (knext k d r (mv w c) w).toNat with hf
        have hcast : ((f : ℕ) : ℤ) = knext k d r (mv w c) w := by
          rw [hf]
          exact Int.toNat_of_nonneg h0
        have hkv : kstepVal kk (knext k d r (mv w c) w) = kk f := kstepVal_of_nonneg h0
        have hBv : kstepVal (fun u => if u < kQb k d r then B u (-c) else 0)
            (knext k d r (mv w c) w) = if f < kQb k d r then B f (-c) else 0 :=
          kstepVal_of_nonneg h0
        rw [hkv] at hstep
        rw [hBv] at hBc
        rcases hrho w hw c hc with hneg' | ⟨hlo, hhi⟩ | ⟨hfar, hlt'⟩
        · exact absurd hneg' hneg
        · have hlo' : kQb k d r ≤ f := by
            have : ((kQb k d r : ℕ) : ℤ) ≤ ((f : ℕ) : ℤ) := by rw [hcast]; exact hlo
            exact_mod_cast this
          have hhi' : f < 4 * k * (2 * k * d + r) - d := by
            have : ((f : ℕ) : ℤ) < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ) := by
              rw [hcast]; exact hhi
            exact_mod_cast this
          have hz : kk f = 0 := htail f hlo' hhi'
          have hnf : ¬ f < kQb k d r := by omega
          rw [hz, mul_zero, add_zero] at hstep
          rw [if_neg hnf, add_zero] at hBc
          exact hstep.trans hBc
        · have hfQ : f < kQb k d r := by
            have : ((f : ℕ) : ℤ) < ((kQb k d r : ℕ) : ℤ) := by rw [hcast]; exact hfar
            exact_mod_cast this
          rw [if_pos hfQ] at hBc
          have hc' : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> simp
          have hih := ih (rho w c) hlt f hfQ (-c) hc' hlt'
          exact hstep.trans ((add_le_add (le_refl _) hih).trans hBc)
  intro w hw c hc
  exact aux (rho w c + 1) w hw c hc (by omega)

/-- G5 from a flow bound with tail exits: if `B` vanishes off cells on `[0, Qb)` and at a cell
with sign `eps(t)` obeys `B w eps(t) ≤ 1`, `B w (-eps(t)) ≤ 0`, then `kk = 0` off cells (all
`w < n`) and `kk ∈ {0, eps(t)}` on cells (both `A` and `B` cells). -/
theorem kG5_of_flow_tail {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk)
    (mv : ℕ → ℤ → KMove) (rho : ℕ → ℤ → ℕ) (B : ℕ → ℤ → ℤ)
    (hleg : ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 → KLegal k d r w (mv w c))
    (hrho : ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      knext k d r (mv w c) w < 0 ∨
        ((kQb k d r : ℤ) ≤ knext k d r (mv w c) w ∧
          knext k d r (mv w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ)) ∨
        (knext k d r (mv w c) w < (kQb k d r : ℤ) ∧
          rho (knext k d r (mv w c) w).toNat (-c) < rho w c))
    (hB : ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      kwt k d r c (mv w c) w +
        kstepVal (fun u => if u < kQb k d r then B u (-c) else 0) (knext k d r (mv w c) w) ≤
          B w c)
    (hB_off : ∀ w, w < kQb k d r → ¬ KIsCellA k d r w → ¬ KIsCellB k d r w →
      B w 1 = 0 ∧ B w (-1) = 0)
    (hB_A : ∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      B (kcellA k d r t j l) (keps t) ≤ 1 ∧ B (kcellA k d r t j l) (-(keps t)) ≤ 0)
    (hB_B : ∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      B (kcellB k d r t j l) (keps t) ≤ 1 ∧ B (kcellB k d r t j l) (-(keps t)) ≤ 0) :
    (∀ w, w < 4 * k * (2 * k * d + r) - d → ¬ KIsCellA k d r w →
        ¬ KIsCellB k d r w → kk w = 0) ∧
      (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
        kk (kcellA k d r t j l) = 0 ∨ kk (kcellA k d r t j l) = keps t) ∧
      (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
        kk (kcellB k d r t j l) = 0 ∨ kk (kcellB k d r t j l) = keps t) := by
  have hbound := kflow_bound_of_rank_tail hk hd hr hmr hcop hbits mv rho B hleg hrho hB
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hA hB'
    by_cases hwQ : w < kQb k d r
    · have h1 := hbound w hwQ 1 (Or.inl rfl)
      have h2 := hbound w hwQ (-1) (Or.inr rfl)
      obtain ⟨hz1, hz2⟩ := hB_off w hwQ hA hB'
      rw [hz1, one_mul] at h1
      rw [hz2, neg_one_mul] at h2
      omega
    · exact kk_tail_zero hk hd hr hmr hcop hbits w (by omega) hw
  · intro t j l ht ht2 hj hl
    have hw := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
      hk1 hd hr ht ht2 hj hl
    obtain ⟨hb1, hb2⟩ := hB_A t j l ht ht2 hj hl
    exact kcell_mem_of_bound (hbound (kcellA k d r t j l) hw) (keps_one_or_neg_one t) hb1 hb2
  · intro t j l ht ht2 hj hl
    have hw := kcellB_lt_Qb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l) hk1 hd
    obtain ⟨hb1, hb2⟩ := hB_B t j l ht ht2 hj hl
    exact kcell_mem_of_bound (hbound (kcellB k d r t j l) hw) (keps_one_or_neg_one t) hb1 hb2

end Leaper
