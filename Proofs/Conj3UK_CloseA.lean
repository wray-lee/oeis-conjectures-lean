import Proofs.Conj3UK_Close

/-!
# G11 for a bottom `A` cell of maximal index

Fix `c = A(2k-1, j, l)` with `kk c = 1`, and assume no bottom cell (either side) with index
`> j` has `kk = 1`.  Then every slot crossing `Z_A(j,l)` carries no `F`-edge.
-/

namespace Leaper

section
variable {k d r j l : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}

/-- A crossing `A` cell with `kk ≠ 0` is the bottom cell `c`. -/
theorem konlyA_same (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hmax : ∀ J L, J < 2 * k - 1 → L < d - r → j < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1)
    {T J L : ℕ} (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r)
    (hcr : kCross4V (kZA k d r j l) k d r (kcellA k d r T J L))
    (hk0 : kk (kcellA k d r T J L) ≠ 0) :
    T = 2 * k - 1 ∧ J = j ∧ L = l := by
  have hk1 : 1 ≤ k := by omega
  by_contra hne
  obtain ⟨-, hsig⟩ := karc_G10A hk hd hr hmr hj hl hT1 hT2 hJ hL hcr hne
  have heps := (hG5.2.1 T J L hT1 hT2 hJ hL).resolve_left hk0
  have h1 := kup_A hk1 hd hr hmr hbits hG5 hL (2 * k - 1 - T) T J (by omega) hT1 hJ heps
    (J + (2 * k - 1) - T) (by omega) (by omega)
  exact (hmax _ L (by omega) hL hsig).1 h1

/-- A `B` cell crossing `Z_A` has `kk = 0` (G10 (ii) with G6, G7 and maximality). -/
theorem konlyA_opp (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hc : kk (kcellA k d r (2 * k - 1) j l) = 1)
    (hmax : ∀ J L, J < 2 * k - 1 → L < d - r → j < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1)
    {T J L : ℕ} (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r)
    (hcr : kCross4V (kZA k d r j l) k d r (kcellB k d r T J L)) :
    kk (kcellB k d r T J L) = 0 := by
  have hk1 : 1 ≤ k := by omega
  by_contra hk0
  have heps := (hG5.2.2 T J L hT1 hT2 hJ hL).resolve_left hk0
  have hup := kup_B hk1 hd hr hmr hbits hG5 hL (2 * k - 1 - T) T J (by omega) hT1 hJ heps
  by_cases hs : J + (2 * k - 1) - T ≤ j
  · obtain ⟨hLs, hw⟩ := karc_G10B hk hd hr hmr hj hl hT1 hT2 hJ hL hcr hs
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact kG7 hk hd hr hmr hbits hj hl (j1 := 2 * k - 3 - j) (by omega) hL hLs (by omega) hc
        (hup _ h1 (by omega))
    · exact kG7 hk hd hr hmr hbits hj hl (j1 := 2 * k - 2 - j) (by omega) hL hLs (by omega) hc
        (hup _ h1 (by omega))
  · exact (hmax _ L (by omega) hL (by omega)).2 (hup (J + (2 * k - 1) - T) (by omega) (by omega))

/-- `kk p = 0` at a vertex `p ≠ c` whenever any cell sitting at `p` would cross `Z_A`. -/
theorem kzeroA (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hc : kk (kcellA k d r (2 * k - 1) j l) = 1)
    (hmax : ∀ J L, J < 2 * k - 1 → L < d - r → j < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1)
    {p : ℕ} (hp : p < 4 * k * (2 * k * d + r) - d)
    (hcr : ∀ v, v = p → kCross4V (kZA k d r j l) k d r v)
    (hpc : p ≠ kcellA k d r (2 * k - 1) j l) :
    kk p = 0 := by
  by_cases hA : KIsCellA k d r p
  · obtain ⟨T, J, L, hT1, hT2, hJ, hL, rfl⟩ := hA
    by_contra hk0
    obtain ⟨h1, h2, h3⟩ := konlyA_same hk hd hr hmr hbits hG5 hj hl hmax hT1 hT2 hJ hL
      (hcr _ rfl) hk0
    subst h1 h2 h3
    exact hpc rfl
  by_cases hB : KIsCellB k d r p
  · obtain ⟨T, J, L, hT1, hT2, hJ, hL, rfl⟩ := hB
    exact konlyA_opp hk hd hr hmr hbits hG5 hj hl hc hmax hT1 hT2 hJ hL (hcr _ rfl)
  exact hG5.1 p hp hA hB

end

section
variable {k d r j l : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}

theorem kcellA_bot_ge_a (hk : 1 ≤ k) (j l : ℕ) :
    (2 * k - 1) * d + r ≤ kcellA k d r (2 * k - 1) j l := by
  unfold kcellA
  have := Nat.le_mul_of_pos_left ((2 * k - 1) * d + r) (show 0 < 2 * k - 1 by omega)
  omega

/-- G11, `x`-slots: a slot crossing `Z_A` carries no `F`-edge. -/
theorem kslotA_x (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hc : kk (kcellA k d r (2 * k - 1) j l) = 1)
    (hmax : ∀ J L, J < 2 * k - 1 → L < d - r → j < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1)
    {p : ℕ} (hpa : p + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZA k d r j l p ≠ kZA k d r j l (p + ((2 * k - 1) * d + r))) :
    indA F ((2 * k - 1) * d + r) p = 0 := by
  have hb := (hbits p (by omega)).1
  have hx0 := karc_G9x hk hd hr hmr hj hl hpa hne
  have hown := karc_own_x_A hk hd hr hmr hj hl
  have hkp : kk p = 0 := by
    apply kzeroA hk hd hr hmr hbits hG5 hj hl hc hmax (by omega)
    · intro v hv; subst hv; unfold kCross4V; exact Or.inl hne
    · intro hpw; subst hpw; exact hne hown.1
  have hlag : lagZK kk (2 * k * d + r) p = 0 := by
    unfold lagZK
    split_ifs with hbp
    · apply kzeroA hk hd hr hmr hbits hG5 hj hl hc hmax (by omega)
      · intro v hv; subst hv; unfold kCross4V
        right; right; left
        have e1 : p - (2 * k * d + r) + (2 * k * d + r) = p := by omega
        have e2 : p - (2 * k * d + r) + ((2 * k - 1) * d + r) + (2 * k * d + r) =
            p + ((2 * k - 1) * d + r) := by omega
        rw [e1, e2]; exact hne
      · intro hq
        have e1 : p = kcellA k d r (2 * k - 1) j l + (2 * k * d + r) := by omega
        apply hne; rw [e1]; exact hown.2
    · rfl
  rw [hx0, hlag, hkp] at hb
  push_cast at hb
  omega

/-- G11, `y`-slots: a slot crossing `Z_A` carries no `F`-edge (at `y_w`, `y_{w+a}` the
`E`-edge is cancelled by `kk c = 1`). -/
theorem kslotA_y (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hc : kk (kcellA k d r (2 * k - 1) j l) = 1)
    (hmax : ∀ J L, J < 2 * k - 1 → L < d - r → j < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1)
    {p : ℕ} (hpb : p + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZA k d r j l p ≠ kZA k d r j l (p + (2 * k * d + r))) :
    indB F (2 * k * d + r) p = 0 := by
  have hk1 : 1 ≤ k := by omega
  have ha0 : 0 < (2 * k - 1) * d + r := k_cell_a_pos hk1 hd
  have hb := (hbits p (by omega)).2
  have hy := karc_G9y hk hd hr hmr hj hl hpb hne
  have hwa := kcellA_bot_ge_a (d := d) (r := r) hk1 j l
  have hz_p : p ≠ kcellA k d r (2 * k - 1) j l → kk p = 0 := fun hpw =>
    kzeroA hk hd hr hmr hbits hG5 hj hl hc hmax (by omega)
      (fun v hv => by subst hv; unfold kCross4V; exact Or.inr (Or.inr (Or.inr hne))) hpw
  have hz_q : (2 * k - 1) * d + r ≤ p →
      p - ((2 * k - 1) * d + r) ≠ kcellA k d r (2 * k - 1) j l →
      kk (p - ((2 * k - 1) * d + r)) = 0 := fun hap hq =>
    kzeroA hk hd hr hmr hbits hG5 hj hl hc hmax (by omega)
      (fun v hv => by
        subst hv; unfold kCross4V; right; left
        have e1 : p - ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) = p := by omega
        have e2 : p - ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) + (2 * k * d + r) =
            p + (2 * k * d + r) := by omega
        rw [e1]; exact hne) hq
  have hE1 := kyE_le_one k d r p
  by_cases h1 : p = kcellA k d r (2 * k - 1) j l
  · have hy1 : kyE k d r p = 1 := hy.mpr (Or.inl h1)
    have hkp : kk p = 1 := by rw [h1]; exact hc
    have hlag : lagZK kk ((2 * k - 1) * d + r) p = 0 := by
      unfold lagZK; rw [if_pos (by omega)]; exact hz_q (by omega) (by omega)
    rw [hy1, hlag, hkp] at hb
    push_cast at hb
    omega
  · by_cases h2 : p = kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)
    · have hy1 : kyE k d r p = 1 := hy.mpr (Or.inr h2)
      have hlag : lagZK kk ((2 * k - 1) * d + r) p = 1 := by
        unfold lagZK; rw [if_pos (by omega)]
        have e : p - ((2 * k - 1) * d + r) = kcellA k d r (2 * k - 1) j l := by omega
        rw [e]; exact hc
      rw [hy1, hlag, hz_p h1] at hb
      push_cast at hb
      omega
    · have hy0 : kyE k d r p = 0 := by
        have : kyE k d r p ≠ 1 := fun h => (hy.mp h).elim h1 h2
        omega
      have hlag : lagZK kk ((2 * k - 1) * d + r) p = 0 := by
        unfold lagZK
        split_ifs with hap
        · exact hz_q hap (by omega)
        · rfl
      rw [hy0, hlag, hz_p h1] at hb
      push_cast at hb
      omega

/-- G11 for a bottom `A` cell of maximal index: `Z_A(j,l)` is closed in `F`. -/
theorem kG11_A (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk)
    (hsubF : F ⊆ (piGraph ((2 * k - 1) * d + r) (2 * k * d + r)
      (4 * k * (2 * k * d + r) - d)).edgeFinset)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hc : kk (kcellA k d r (2 * k - 1) j l) = 1)
    (hmax : ∀ J L, J < 2 * k - 1 → L < d - r → j < J →
      kk (kcellA k d r (2 * k - 1) J L) ≠ 1 ∧ kk (kcellB k d r (2 * k - 1) J L) ≠ 1)
    (u v : Fin (4 * k * (2 * k * d + r) - d)) (hu : kZA k d r j l u.val = 1)
    (he : s(u, v) ∈ F) : kZA k d r j l v.val = 1 :=
  kclosed_of_slots hsubF (kZA k d r j l)
    (fun _ hp hne => kslotA_x hk hd hr hmr hbits hG5 hj hl hc hmax hp hne)
    (fun _ hp hne => kslotA_y hk hd hr hmr hbits hG5 hj hl hc hmax hp hne) u v hu he

end

end Leaper
