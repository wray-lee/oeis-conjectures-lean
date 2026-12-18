import Proofs.Conj3UK_ArcsG10b
import Proofs.Conj3UK_Mirror

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: the mirrored arc `Z_B` (Lemma 8.2)

`Z_B(j,l) = M(Z_A(j,l))`, `M(v) = n - 1 - v`.  With the mirror invariance of `E`
(`kxE_mirror`, `kyE_mirror`), G9 and G10 transfer from `Z_A` to `Z_B`; the bottom cell of `Z_B`
is the `B` cell `(2k-1, j, l)` and the roles of the sides swap.
-/

namespace Leaper

/-- Indicator of the mirrored arc `Z_B(j,l)`. -/
def kZB (k d r j l v : ℕ) : ℕ := kZA k d r j l (4 * k * (2 * k * d + r) - d - 1 - v)

/-- (G9x) for `Z_B`. -/
theorem karcB_G9x {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hva : u + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZB k d r j l u ≠ kZB k d r j l (u + ((2 * k - 1) * d + r))) :
    kxE k d r u = 0 := by
  have hk1 : 1 ≤ k := by omega
  unfold kZB at hne
  have e1 : 4 * k * (2 * k * d + r) - d - 1 - u =
      (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - u) + ((2 * k - 1) * d + r) := by
    omega
  have e2 : 4 * k * (2 * k * d + r) - d - 1 - (u + ((2 * k - 1) * d + r)) =
      4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - u := by omega
  rw [e1, e2] at hne
  have h := karc_G9x hk hd hr hmr hj hl (by omega) (Ne.symm hne)
  rw [kxE_mirror hk1 hd hr hmr hva] at h
  exact h

/-- `kcellB` and `kcellA` of the same indices are mirror partners: `A + B + a + b = n - 1`. -/
theorem kcellAB_sum {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kcellA k d r t j l + kcellB k d r t j l + ((2 * k - 1) * d + r) + (2 * k * d + r) + 1 =
      4 * k * (2 * k * d + r) - d := by
  have hA := kcellA_lt_Qb hk hd hr ht ht2 hj hl
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  unfold kQb at hA hn
  unfold kcellB
  omega

/-- (G9y) for `Z_B`: a crossing `y`-slot has `kyE = 1` exactly at the bottom `B` cell `v_B`
and `v_B + a`. -/
theorem karcB_G9y {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hvb : u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZB k d r j l u ≠ kZB k d r j l (u + (2 * k * d + r))) :
    kyE k d r u = 1 ↔
      (u = kcellB k d r (2 * k - 1) j l ∨
        u = kcellB k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) := by
  have hk1 : 1 ≤ k := by omega
  unfold kZB at hne
  have e1 : 4 * k * (2 * k * d + r) - d - 1 - u =
      (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - u) + (2 * k * d + r) := by
    omega
  have e2 : 4 * k * (2 * k * d + r) - d - 1 - (u + (2 * k * d + r)) =
      4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - u := by omega
  rw [e1, e2] at hne
  have h := karc_G9y hk hd hr hmr hj hl (by omega) (Ne.symm hne)
  rw [kyE_mirror hk1 hd hr hmr hvb] at h
  rw [h]
  have hs := kcellAB_sum (t := 2 * k - 1) (j := j) (l := l) hk1 hd hr (by omega) (le_refl _)
    (by omega) hl
  constructor
  · rintro (h1 | h1)
    · right; omega
    · left; omega
  · rintro (h1 | h1)
    · right; omega
    · left; omega

/-- The four-slot crossing condition of a 4-cycle at `v` for an indicator `Z`. -/
def kCross4V (Z : ℕ → ℕ) (k d r v : ℕ) : Prop :=
  Z v ≠ Z (v + ((2 * k - 1) * d + r)) ∨
  Z (v + ((2 * k - 1) * d + r)) ≠ Z (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
  Z (v + (2 * k * d + r)) ≠ Z (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
  Z v ≠ Z (v + (2 * k * d + r))

/-- Mirror of a crossing 4-cycle: if the cell at `v` crosses `Z_B`, the partner cell at `v'`
(`v + v' + a + b = n - 1`) crosses `Z_A`. -/
theorem kCross4V_mirror {k d r j l v v' : ℕ}
    (hs : v + v' + ((2 * k - 1) * d + r) + (2 * k * d + r) + 1 = 4 * k * (2 * k * d + r) - d)
    (h : kCross4V (kZB k d r j l) k d r v) : kCross4V (kZA k d r j l) k d r v' := by
  unfold kCross4V kZB at h
  have e0 : 4 * k * (2 * k * d + r) - d - 1 - v =
      v' + ((2 * k - 1) * d + r) + (2 * k * d + r) := by omega
  have e1 : 4 * k * (2 * k * d + r) - d - 1 - (v + ((2 * k - 1) * d + r)) =
      v' + (2 * k * d + r) := by omega
  have e2 : 4 * k * (2 * k * d + r) - d - 1 - (v + (2 * k * d + r)) =
      v' + ((2 * k - 1) * d + r) := by omega
  have e3 : 4 * k * (2 * k * d + r) - d - 1 - (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) =
      v' := by omega
  rw [e3, e0, e1, e2] at h
  unfold kCross4V
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (Ne.symm h)))
  · exact Or.inr (Or.inr (Or.inr (Ne.symm h)))
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.inl (Ne.symm h))

/-- (G10 (i) for `Z_B`) A crossing `B` cell other than the bottom `B` cell `(2k-1, j, l)` has
`L = l` and `sigma > j`. -/
theorem karcB_G10_same {k d r j l T J L : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hj : j < 2 * k - 1) (hl : l < d - r)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r)
    (hcr : kCross4V (kZB k d r j l) k d r (kcellB k d r T J L))
    (hne : ¬ (T = 2 * k - 1 ∧ J = j ∧ L = l)) :
    L = l ∧ j < J + (2 * k - 1) - T := by
  have hk1 : 1 ≤ k := by omega
  have hs := kcellAB_sum hk1 hd hr hT1 hT2 hJ hL
  have h := kCross4V_mirror (v' := kcellA k d r T J L) (by omega) hcr
  exact karc_G10A hk hd hr hmr hj hl hT1 hT2 hJ hL h hne

/-- (G10 (ii) for `Z_B`) A crossing `A` cell with `sigma ≤ j` has `l + L = m - 1` and a bottom
index `J'' ∈ [J', sigma]` with `j + J'' ∈ {2k-3, 2k-2}`. -/
theorem karcB_G10_opp {k d r j l T J L : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hj : j < 2 * k - 1) (hl : l < d - r)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r)
    (hcr : kCross4V (kZB k d r j l) k d r (kcellA k d r T J L))
    (hsig : J + (2 * k - 1) - T ≤ j) :
    l + L = d - r - 1 ∧
      ((J ≤ 2 * k - 3 - j ∧ 2 * k - 3 - j ≤ J + (2 * k - 1) - T) ∨
        (J ≤ 2 * k - 2 - j ∧ 2 * k - 2 - j ≤ J + (2 * k - 1) - T)) := by
  have hk1 : 1 ≤ k := by omega
  have hs := kcellAB_sum hk1 hd hr hT1 hT2 hJ hL
  have h := kCross4V_mirror (v' := kcellB k d r T J L) (by omega) hcr
  exact karc_G10B hk hd hr hmr hj hl hT1 hT2 hJ hL h hsig

end Leaper
