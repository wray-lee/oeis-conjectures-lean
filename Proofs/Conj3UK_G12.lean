import Proofs.Conj3UK_CloseB

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: assembly (G12)

From G5 (`kG5Prop`, taken as a hypothesis here), the up-closure `kup_A`/`kup_B` and the closed
arcs `kG11_A`/`kG11_B`: for a tour `F`, the defect sequence vanishes below `n`
(`kk_zero_of_tourK`), so `F` has the indicator table of `E` (`kind_table_of_tour`), and any two
tours coincide (`keq_tours`).
-/

namespace Leaper

open SimpleGraph

/-- Two edge sets of `piGraph a b n` with the same indicators: the first is contained in the
second. -/
theorem ksub_of_ind {n a b : ℕ} {G₁ G₂ : Finset (Sym2 (Fin n))}
    (hsub : G₁ ⊆ (piGraph a b n).edgeFinset)
    (hx : ∀ v, indA G₁ a v = indA G₂ a v) (hy : ∀ v, indB G₁ b v = indB G₂ b v) :
    G₁ ⊆ G₂ := by
  intro e he
  obtain ⟨u, w, rfl, hd⟩ := piGraph_diff_of_mem (hsub he)
  rcases hd with hd | hd | hd | hd
  · have hn : u.val + a < n := by have := w.isLt; omega
    have e1 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
    have e2 : (⟨u.val + a, hn⟩ : Fin n) = w := Fin.ext (by simp; omega)
    have h1 : indA G₁ a u.val = 1 := by rw [indA_eq_one_iff hn, e1, e2]; exact he
    rw [hx, indA_eq_one_iff hn, e1, e2] at h1
    exact h1
  · have hn : w.val + a < n := by have := u.isLt; omega
    have e1 : (⟨w.val, by omega⟩ : Fin n) = w := Fin.ext rfl
    have e2 : (⟨w.val + a, hn⟩ : Fin n) = u := Fin.ext (by simp; omega)
    have h1 : indA G₁ a w.val = 1 := by rw [indA_eq_one_iff hn, e1, e2, Sym2.eq_swap]; exact he
    rw [hx, indA_eq_one_iff hn, e1, e2, Sym2.eq_swap] at h1
    exact h1
  · have hn : u.val + b < n := by have := w.isLt; omega
    have e1 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
    have e2 : (⟨u.val + b, hn⟩ : Fin n) = w := Fin.ext (by simp; omega)
    have h1 : indB G₁ b u.val = 1 := by rw [indB_eq_one_iff hn, e1, e2]; exact he
    rw [hy, indB_eq_one_iff hn, e1, e2] at h1
    exact h1
  · have hn : w.val + b < n := by have := u.isLt; omega
    have e1 : (⟨w.val, by omega⟩ : Fin n) = w := Fin.ext rfl
    have e2 : (⟨w.val + b, hn⟩ : Fin n) = u := Fin.ext (by simp; omega)
    have h1 : indB G₁ b w.val = 1 := by rw [indB_eq_one_iff hn, e1, e2, Sym2.eq_swap]; exact he
    rw [hy, indB_eq_one_iff hn, e1, e2, Sym2.eq_swap] at h1
    exact h1

section
variable {k d r : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}

/-- A nonzero `kk` below `n` gives a bottom cell with `kk = 1` (G5 + up-closure). -/
theorem kbot_of_ne (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    {v : ℕ} (hv : v < 4 * k * (2 * k * d + r) - d) (h0 : kk v ≠ 0) :
    ∃ J L, J < 2 * k - 1 ∧ L < d - r ∧
      (kk (kcellA k d r (2 * k - 1) J L) = 1 ∨ kk (kcellB k d r (2 * k - 1) J L) = 1) := by
  have hk1 : 1 ≤ k := by omega
  by_cases hA : KIsCellA k d r v
  · obtain ⟨T, J, L, hT1, hT2, hJ, hL, rfl⟩ := hA
    have heps := (hG5.2.1 T J L hT1 hT2 hJ hL).resolve_left h0
    exact ⟨J, L, by omega, hL, Or.inl (kup_A hk1 hd hr hmr hbits hG5 hL (2 * k - 1 - T) T J
      (by omega) hT1 hJ heps J le_rfl (by omega))⟩
  by_cases hB : KIsCellB k d r v
  · obtain ⟨T, J, L, hT1, hT2, hJ, hL, rfl⟩ := hB
    have heps := (hG5.2.2 T J L hT1 hT2 hJ hL).resolve_left h0
    exact ⟨J, L, by omega, hL, Or.inr (kup_B hk1 hd hr hmr hbits hG5 hL (2 * k - 1 - T) T J
      (by omega) hT1 hJ heps J le_rfl (by omega))⟩
  exact absurd (hG5.1 v hv hA hB) h0

/-- G12: for a tour, the defect sequence vanishes below `n`. -/
theorem kk_zero_of_tourK (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hF : IsTour (piGraph ((2 * k - 1) * d + r) (2 * k * d + r)
      (4 * k * (2 * k * d + r) - d)) F) :
    ∀ v, v < 4 * k * (2 * k * d + r) - d → kk v = 0 := by
  intro v hv
  by_contra h0
  have hsubF := tour_subset_edgeFinset hF
  obtain ⟨J0, L0, hJ0, hL0, hc0⟩ := kbot_of_ne hk hd hr hmr hbits hG5 hv h0
  -- largest bottom index `j = 2k-2-i` carrying `kk = 1`, via the least `i`
  have hex : ∃ i, ∃ L, L < d - r ∧
      (kk (kcellA k d r (2 * k - 1) (2 * k - 2 - i) L) = 1 ∨
        kk (kcellB k d r (2 * k - 1) (2 * k - 2 - i) L) = 1) :=
    ⟨2 * k - 2 - J0, L0, hL0, by rw [show 2 * k - 2 - (2 * k - 2 - J0) = J0 by omega]; exact hc0⟩
  obtain ⟨i, ⟨l, hl, hc⟩, hmin⟩ : ∃ i, (∃ L, L < d - r ∧
      (kk (kcellA k d r (2 * k - 1) (2 * k - 2 - i) L) = 1 ∨
        kk (kcellB k d r (2 * k - 1) (2 * k - 2 - i) L) = 1)) ∧
      ∀ i', i' < i → ¬ ∃ L, L < d - r ∧
        (kk (kcellA k d r (2 * k - 1) (2 * k - 2 - i') L) = 1 ∨
          kk (kcellB k d r (2 * k - 1) (2 * k - 2 - i') L) = 1) := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have hi : i ≤ 2 * k - 2 - J0 := by
    by_contra hlt
    exact hmin (2 * k - 2 - J0) (by omega)
      ⟨L0, hL0, by rw [show 2 * k - 2 - (2 * k - 2 - J0) = J0 by omega]; exact hc0⟩
  have hj : 2 * k - 2 - i < 2 * k - 1 := by omega
  have hmax : ∀ J L, J < 2 * k - 1 → L < d - r → 2 * k - 2 - i < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1 := by
    intro J L hJ hL hjJ
    have hn := hmin (2 * k - 2 - J) (by omega)
    have e : 2 * k - 2 - (2 * k - 2 - J) = J := by omega
    rw [e] at hn
    exact ⟨fun h => hn ⟨L, hL, Or.inl h⟩, fun h => hn ⟨L, hL, Or.inr h⟩⟩
  obtain ⟨⟨v1, hv1, hz1⟩, ⟨v0, hv0, hz0⟩⟩ := karc_P hk hd hr hmr hj hl
  rcases hc with hcA | hcB
  · refine not_closed_of_tour hF
      (S := Finset.univ.filter (fun u : Fin (4 * k * (2 * k * d + r) - d) =>
        kZA k d r (2 * k - 2 - i) l u.val = 1))
      ⟨⟨v1, hv1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩⟩
      ⟨⟨v0, hv0⟩, fun h => by
        have := (Finset.mem_filter.mp h).2
        simp only at this
        omega⟩ ?_
    intro u hu w he
    have hu' := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      kG11_A hk hd hr hmr hbits hG5 hsubF hj hl hcA hmax u w hu' he⟩
  · have hz1' : kZB k d r (2 * k - 2 - i) l (4 * k * (2 * k * d + r) - d - 1 - v1) = 1 := by
      unfold kZB
      rw [show 4 * k * (2 * k * d + r) - d - 1 - (4 * k * (2 * k * d + r) - d - 1 - v1) = v1 by
        omega]
      exact hz1
    have hz0' : kZB k d r (2 * k - 2 - i) l (4 * k * (2 * k * d + r) - d - 1 - v0) = 0 := by
      unfold kZB
      rw [show 4 * k * (2 * k * d + r) - d - 1 - (4 * k * (2 * k * d + r) - d - 1 - v0) = v0 by
        omega]
      exact hz0
    refine not_closed_of_tour hF
      (S := Finset.univ.filter (fun u : Fin (4 * k * (2 * k * d + r) - d) =>
        kZB k d r (2 * k - 2 - i) l u.val = 1))
      ⟨⟨4 * k * (2 * k * d + r) - d - 1 - v1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1'⟩⟩
      ⟨⟨4 * k * (2 * k * d + r) - d - 1 - v0, by omega⟩, fun h => by
        have := (Finset.mem_filter.mp h).2
        simp only at this
        omega⟩ ?_
    intro u hu w he
    have hu' := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      kG11_B hk hd hr hmr hbits hG5 hsubF hj hl hcB hmax u w hu' he⟩

/-- A tour has the indicator table of `E`. -/
theorem kind_table_of_tour (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hF : IsTour (piGraph ((2 * k - 1) * d + r) (2 * k * d + r)
      (4 * k * (2 * k * d + r) - d)) F) :
    ∀ v, indA F ((2 * k - 1) * d + r) v = kxE k d r v ∧
      indB F (2 * k * d + r) v = kyE k d r v := by
  have hk1 : 1 ≤ k := by omega
  have hz := kk_zero_of_tourK hk hd hr hmr hbits hG5 hF
  obtain ⟨ha0, hb0, hab, han⟩ := k_lag_facts (k := k) (d := d) (r := r) hk1 hd
  intro v
  by_cases hv : v < 4 * k * (2 * k * d + r) - d
  · have hb := hbits v hv
    have hla : lagZK kk ((2 * k - 1) * d + r) v = 0 := by
      unfold lagZK
      split_ifs with h
      · exact hz _ (by omega)
      · rfl
    have hlb : lagZK kk (2 * k * d + r) v = 0 := by
      unfold lagZK
      split_ifs with h
      · exact hz _ (by omega)
      · rfl
    rw [hla, hlb, hz v hv] at hb
    simp only [add_zero, sub_zero] at hb
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · exact ⟨by rw [kindA_zero_of_ge (by omega), kxE_of_ge hk1 (by omega)],
      by rw [kindB_zero_of_ge (by omega), kyE_of_ge hk1 (by omega)]⟩

end

/-- Two-tour uniqueness for `k ≥ 2`, given G5 for every bits solution. -/
theorem keq_tours {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hG5 : ∀ (F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))) (kk : ℕ → ℤ),
      IsKBits k d r F kk → kG5Prop k d r kk)
    {F₁ F₂ : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))}
    (h₁ : IsTour (piGraph ((2 * k - 1) * d + r) (2 * k * d + r)
      (4 * k * (2 * k * d + r) - d)) F₁)
    (h₂ : IsTour (piGraph ((2 * k - 1) * d + r) (2 * k * d + r)
      (4 * k * (2 * k * d + r) - d)) F₂) :
    F₁ = F₂ := by
  have hk1 : 1 ≤ k := by omega
  have mk : ∀ F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d))),
      IsTour (piGraph ((2 * k - 1) * d + r) (2 * k * d + r) (4 * k * (2 * k * d + r) - d)) F →
      ∀ v, indA F ((2 * k - 1) * d + r) v = kxE k d r v ∧
        indB F (2 * k * d + r) v = kyE k d r v := by
    intro F hF
    obtain ⟨kk, hkk⟩ := kk_existsK hk1 hd F
    have hbits := bits_of_kkK hk1 hd hr hmr hkk (fun v hv =>
      kdefect_eq hk1 hd hr hmr (degEqTwo_of_tour hF) (tour_subset_edgeFinset hF) v hv)
    exact kind_table_of_tour hk hd hr hmr hbits (hG5 F kk hbits) hF
  have t1 := mk F₁ h₁
  have t2 := mk F₂ h₂
  apply Finset.Subset.antisymm
  · exact ksub_of_ind (tour_subset_edgeFinset h₁) (fun v => by rw [(t1 v).1, (t2 v).1])
      (fun v => by rw [(t1 v).2, (t2 v).2])
  · exact ksub_of_ind (tour_subset_edgeFinset h₂) (fun v => by rw [(t1 v).1, (t2 v).1])
      (fun v => by rw [(t1 v).2, (t2 v).2])

end Leaper
