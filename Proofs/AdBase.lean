import Proofs.BdMove
import Mathlib.Data.Nat.Lattice

/-!
# Affine type D: the regions of a cut

A cut is a place between two consecutive integers.  Its images under `z ↦ -z` and
`z ↦ z + (2 n + 2)` divide the integers into regions, and `rg n q z` is the number of the region
that contains `z`, for the cut between `q - 1` and `q`.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- Position of `z` with respect to the translates of the cut between `q - 1` and `q`. -/
def sg (n : ℕ) (q z : ℤ) : ℤ := (z - q) / (2 * n + 2)

/-- The number of the region of `z` with respect to the images of the cut between `q - 1`
and `q`. -/
def rg (n : ℕ) (q z : ℤ) : ℤ := sg n q z - sg n q (-z)

theorem sg_le (q z : ℤ) : (2 * n + 2) * sg n q z ≤ z - q := by
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv (z - q) (2 * n + 2)
  have r0 := Int.emod_nonneg (z - q) N0.ne'
  unfold sg; linarith

theorem sg_lt (q z : ℤ) : z - q < (2 * n + 2) * (sg n q z + 1) := by
  have N0 : (0 : ℤ) < 2 * n + 2 := by omega
  have e := Int.emod_add_mul_ediv (z - q) (2 * n + 2)
  have r0 := Int.emod_lt_of_pos (z - q) N0
  unfold sg; linarith

theorem sg_mono (q : ℤ) {z u : ℤ} (h : z ≤ u) : sg n q z ≤ sg n q u :=
  Int.ediv_le_ediv (by omega) (by omega)

theorem sg_lt_imp {q z u : ℤ} (h : sg n q z < sg n q u) : z < u := by
  by_contra hc; have := sg_mono (n := n) q (not_lt.1 hc); omega

theorem sg_shift (q z k : ℤ) : sg n q (z + (2 * n + 2) * k) = sg n q z + k := by
  unfold sg
  rw [show z + (2 * n + 2) * k - q = z - q + (2 * n + 2) * k by ring,
    Int.add_mul_ediv_left _ _ (by omega)]

theorem sg_shift' (q z k : ℤ) : sg n q (-(z + (2 * n + 2) * k)) = sg n q (-z) - k := by
  rw [show -(z + (2 * n + 2) * k) = -z + (2 * n + 2) * (-k) by ring, sg_shift]; ring

/-- `sg q z + sg q (-z)` takes two consecutive values. -/
theorem ta_le (q z u : ℤ) : sg n q z + sg n q (-z) ≤ sg n q u + sg n q (-u) + 1 := by
  have a := sg_le (n := n) q z
  have b := sg_le (n := n) q (-z)
  have c := sg_lt (n := n) q u
  have d := sg_lt (n := n) q (-u)
  have := kge (n := n) (m := sg n q z + sg n q (-z)) (k := sg n q u + sg n q (-u) + 2)
    (by linarith)
  omega

theorem rg_neg (q z : ℤ) : rg n q (-z) = -rg n q z := by unfold rg; rw [neg_neg]; ring

theorem rg_mono (q : ℤ) {z u : ℤ} (h : z ≤ u) : rg n q z ≤ rg n q u := by
  have := sg_mono (n := n) q h
  have := sg_mono (n := n) q (neg_le_neg h)
  unfold rg; omega

theorem rg_lt_imp {q z u : ℤ} (h : rg n q z < rg n q u) : z < u := by
  by_contra hc; have := rg_mono (n := n) q (not_lt.1 hc); omega

theorem rg_shift (q z k : ℤ) : rg n q (z + (2 * n + 2) * k) = rg n q z + 2 * k := by
  unfold rg; rw [sg_shift, sg_shift']; ring

theorem rg_per (q k z : ℤ) : rg n (q + (2 * n + 2) * k) z = rg n q z := by
  have h : ∀ z, sg n (q + (2 * n + 2) * k) z = sg n q z - k := by
    intro z
    unfold sg
    rw [show z - (q + (2 * n + 2) * k) = z - q + (2 * n + 2) * (-k) by ring,
      Int.add_mul_ediv_left _ _ (by omega)]; ring
  unfold rg; rw [h, h]; ring

theorem sg_refl (q z : ℤ) : sg n (1 - q) z = -sg n q (-z) - 1 := by
  have a := sg_le (n := n) q (-z)
  have b := sg_lt (n := n) q (-z)
  exact ediv_val (by linarith) (by linarith)

theorem rg_refl (q z : ℤ) : rg n (1 - q) z = rg n q z := by
  unfold rg; rw [sg_refl, sg_refl, neg_neg]; ring

/-- If the cut `q` has an image between `z - 1` and `z`, then it is an image of the cut `z`. -/
theorem rg_jump {q z : ℤ} (h : rg n q (z - 1) ≠ rg n q z) : ∀ u, rg n q u = rg n z u := by
  have key : ∀ q, sg n q (z - 1) ≠ sg n q z → ∀ u, rg n q u = rg n z u := by
    intro q h
    have h1 := sg_mono (n := n) q (show z - 1 ≤ z by omega)
    have a := sg_le (n := n) q z
    have b := sg_lt (n := n) q (z - 1)
    have c := kmul (n := n) (show sg n q (z - 1) + 1 ≤ sg n q z by omega)
    have e : z = q + (2 * n + 2) * sg n q z := by omega
    intro u
    conv_rhs => rw [e, rg_per]
  by_cases h1 : sg n q (z - 1) = sg n q z
  · have h2 : sg n q (-(z - 1)) ≠ sg n q (-z) := by unfold rg at h; omega
    intro u
    rw [← rg_refl]
    refine key (1 - q) ?_ u
    rw [sg_refl, sg_refl]; omega
  · exact key q h1

theorem sg_self (z : ℤ) : sg n z z = 0 := by unfold sg; simp

theorem sg_pred (z : ℤ) : sg n z (z - 1) = -1 :=
  ediv_val (by linarith) (by linarith)

theorem rg_self (z : ℤ) : rg n z z = rg n z (z - 1) + 1 := by
  have h : sg n z (-(z - 1)) = sg n z (-z) := by
    have h1 := sg_mono (n := n) z (show -z ≤ -(z - 1) by omega)
    by_contra hc
    have a := sg_le (n := n) z (-(z - 1))
    have b := sg_lt (n := n) z (-z)
    have c := kmul (n := n) (show sg n z (-z) + 1 ≤ sg n z (-(z - 1)) by omega)
    have e : -(z - 1) - z = (2 * n + 2) * sg n z (-(z - 1)) := by omega
    have : (2 : ℤ) ∣ 1 := ⟨(n + 1) * sg n z (-(z - 1)) + z, by linarith⟩
    omega
  unfold rg; rw [h, sg_self, sg_pred]; ring

theorem rg_step (q z : ℤ) : rg n q z = rg n q (z - 1) ∨ rg n q z = rg n q (z - 1) + 1 := by
  by_cases h : rg n q (z - 1) = rg n q z
  · exact Or.inl h.symm
  · right; rw [rg_jump h, rg_jump h, rg_self]

/-- Up to symmetry there are `n + 1` cuts. -/
theorem sum_rg (z : ℤ) : ∑ q ∈ Icc (1 : ℤ) (n + 1), rg n q z = z := by
  have key : ∀ z, ∑ q ∈ Icc (1 : ℤ) (n + 1), rg n q z =
      ∑ q ∈ Icc (1 : ℤ) (n + 1), rg n q (z - 1) + 1 := by
    intro z
    obtain ⟨q0, h0, h1⟩ : ∃ q0 ∈ Icc (1 : ℤ) (n + 1), ∀ u, rg n q0 u = rg n z u := by
      have N0 : (0 : ℤ) < 2 * n + 2 := by omega
      have e := Int.emod_add_mul_ediv z (2 * n + 2)
      have r0 := Int.emod_nonneg z N0.ne'
      have r1 := Int.emod_lt_of_pos z N0
      set r := z % (2 * n + 2)
      by_cases c0 : r = 0
      · refine ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩, fun u => ?_⟩
        rw [← e, rg_per, ← rg_refl, c0]; norm_num
      by_cases c1 : r ≤ n + 1
      · exact ⟨r, mem_Icc.2 ⟨by omega, c1⟩, fun u => by conv_rhs => rw [← e, rg_per]⟩
      · refine ⟨2 * n + 3 - r, mem_Icc.2 ⟨by omega, by omega⟩, fun u => ?_⟩
        conv_rhs => rw [← e, rg_per, ← rg_refl, ← rg_per _ 1]
        congr 1; ring
    have := sum_one (F := fun q => rg n q z) (G := fun q => rg n q (z - 1)) h0 fun q hq hne => by
      by_contra hc
      apply hne
      have h2 := rg_jump (Ne.symm hc)
      -- the cuts `q` and `q0` have the same regions
      have h3 : ∀ u, rg n q u = rg n q0 u := fun u => (h2 u).trans (h1 u).symm
      rw [mem_Icc] at hq h0
      have h4 := rg_self (n := n) q
      rw [h3, h3] at h4
      have aux : ∀ p u : ℤ, 1 ≤ p → p ≤ n + 1 → 0 ≤ u → u ≤ n + 1 →
          rg n p u = if u < p then 0 else 1 := by
        intro p u p1 p2 u1 u2
        have a2 : sg n p (-u) = -1 := ediv_val (by linarith) (by linarith)
        split_ifs with hu
        · have a1 : sg n p u = -1 := ediv_val (by linarith) (by linarith)
          unfold rg; rw [a1, a2]; ring
        · have a1 : sg n p u = 0 := ediv_val (by linarith) (by linarith)
          unfold rg; rw [a1, a2]; ring
      rw [aux q0 q h0.1 h0.2 (by omega) hq.2, aux q0 (q - 1) h0.1 h0.2 (by omega) (by omega)] at h4
      split_ifs at h4 <;> omega
    rw [this]
    simp only [h1]
    rw [rg_self]; ring
  have h0 : ∑ q ∈ Icc (1 : ℤ) (n + 1), rg n q 0 = 0 :=
    sum_eq_zero fun q _ => by unfold rg; simp
  induction z using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [key, add_sub_cancel_right, ih]
  | pred k ih => have := key (-(k : ℤ)); rw [ih] at this; linarith

/-! ### Class functions -/

/-- `F` is constant on symmetry classes. -/
def CF (n : ℕ) (F : ℤ → ℤ) : Prop := ∀ i k, Cl n i k → F i = F k

theorem cl_cases {i k : ℤ} (h : Cl n i k) : ∃ m : ℤ, i = k + (2 * n + 2) * m ∨
    i = -k + (2 * n + 2) * m := by
  rcases h with ⟨m, h⟩ | ⟨m, h⟩
  · exact ⟨m, Or.inl (by linarith)⟩
  · exact ⟨m, Or.inr (by linarith)⟩

theorem cl_shift (i m : ℤ) : Cl n (i + (2 * n + 2) * m) i := Or.inl ⟨m, by ring⟩
theorem cl_neg (i : ℤ) : Cl n (-i) i := Or.inr ⟨0, by ring⟩
theorem cl_rfl (i : ℤ) : Cl n i i := Or.inl ⟨0, by ring⟩

theorem CF.of {F : ℤ → ℤ} (h1 : ∀ i m, F (i + (2 * n + 2) * m) = F i) (h2 : ∀ i, F (-i) = F i) :
    CF n F := by
  intro i k h
  obtain ⟨m, rfl | rfl⟩ := cl_cases h
  · exact h1 _ _
  · rw [h1, h2]

theorem Cl.map (h : InC n w) {i k : ℤ} (hc : Cl n i k) : Cl n (w i) (w k) := by
  obtain ⟨m, rfl | rfl⟩ := cl_cases hc
  · rw [h.shiftk]; exact cl_shift _ _
  · rw [h.shiftk, h.odd]; exact (cl_shift _ _).trans (cl_neg _)

theorem InC.inv (h : InC n w) : InC n w⁻¹ := by
  constructor
  · intro i
    apply w.injective
    rw [h.odd]; simp
  · intro i
    apply w.injective
    rw [h.shift]; simp

theorem Cl.of_map (h : InC n w) {i k : ℤ} (hc : Cl n (w i) (w k)) : Cl n i k := by
  have := hc.map h.inv; simpa using this

theorem nd_cl {i k : ℤ} (h : Cl n i k) (hk : ¬ (2 * n + 2 : ℤ) ∣ 2 * k) :
    ¬ (2 * n + 2 : ℤ) ∣ 2 * i := by
  obtain ⟨m, rfl | rfl⟩ := cl_cases h
  · exact nd_add hk _
  · exact nd_add (nd_neg hk) _

theorem nd_map (h : InC n w) {i : ℤ} (hi : ¬ (2 * n + 2 : ℤ) ∣ 2 * i) :
    ¬ (2 * n + 2 : ℤ) ∣ 2 * w i := by
  intro hd
  have h1 : w (w i) = w i := by_contra fun hc => h.nonfix hc hd
  rw [w.injective h1] at hd; exact hi hd

/-- A sum over all classes is not changed by `w`. -/
theorem sum_map (h : InC n w) {F : ℤ → ℤ} (hF : CF n F) :
    ∑ i ∈ Icc (1 : ℤ) n, F (w i) = ∑ i ∈ Icc (1 : ℤ) n, F i := by
  have hr : ∀ i ∈ Icc (1 : ℤ) n, ∃ r ∈ Icc (1 : ℤ) n, Cl n r (w i) := fun i hi =>
    rep_cl (nd_map h (nd_win hi))
  choose! f f1 f2 using hr
  have hinj : Set.InjOn f (Icc (1 : ℤ) n : Finset ℤ) := by
    intro i hi k hk e
    have hi := mem_coe.1 hi
    have hk := mem_coe.1 hk
    have a := f2 i hi
    rw [e] at a
    exact cl_unique hi hk (Cl.of_map h (a.symm.trans (f2 k hk)))
  have him : (Icc (1 : ℤ) n).image f = Icc (1 : ℤ) n := by
    refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk; exact f1 i hi
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← him, sum_image hinj]
  exact sum_congr rfl fun i hi => (hF _ _ (f2 i hi)).symm

theorem sum_cf2 {F G : ℤ → ℤ} (hF : CF n F) (hG : CF n G) {x y : ℤ}
    (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y) (hc : ¬ Cl n x y)
    (h : ∀ i, ¬ Cl n i x → ¬ Cl n i y → F i = G i) :
    ∑ i ∈ Icc (1 : ℤ) n, F i = ∑ i ∈ Icc (1 : ℤ) n, G i + (F x - G x) + (F y - G y) := by
  obtain ⟨a, ha, hax⟩ := rep_cl hx
  obtain ⟨b, hb, hby⟩ := rep_cl hy
  have hab : a ≠ b := by rintro rfl; exact hc (hax.symm.trans hby)
  rw [sum_two (G := G) ha hb hab, hF _ _ hax, hF _ _ hby, hG _ _ hax, hG _ _ hby]
  intro i hi h1 h2
  exact h i (fun c => h1 (cl_unique hi ha (c.trans hax.symm)))
    (fun c => h2 (cl_unique hi hb (c.trans hby.symm)))

/-- The values of a nonnegative class function on four different classes. -/
theorem cf_le4 {F : ℤ → ℤ} (hF : CF n F) (h0 : ∀ i, 0 ≤ F i) {x y z u : ℤ}
    (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y)
    (hz : ¬ (2 * n + 2 : ℤ) ∣ 2 * z) (hu : ¬ (2 * n + 2 : ℤ) ∣ 2 * u)
    (xy : ¬ Cl n x y) (xz : ¬ Cl n x z) (xu : ¬ Cl n x u) (yz : ¬ Cl n y z) (yu : ¬ Cl n y u)
    (zu : ¬ Cl n z u) : F x + F y + F z + F u ≤ ∑ i ∈ Icc (1 : ℤ) n, F i := by
  obtain ⟨a, ha, a'⟩ := rep_cl hx
  obtain ⟨b, hb, b'⟩ := rep_cl hy
  obtain ⟨c, hc, c'⟩ := rep_cl hz
  obtain ⟨d, hd, d'⟩ := rep_cl hu
  have ab : a ≠ b := by rintro rfl; exact xy (a'.symm.trans b')
  have ac : a ≠ c := by rintro rfl; exact xz (a'.symm.trans c')
  have ad : a ≠ d := by rintro rfl; exact xu (a'.symm.trans d')
  have bc : b ≠ c := by rintro rfl; exact yz (b'.symm.trans c')
  have bd : b ≠ d := by rintro rfl; exact yu (b'.symm.trans d')
  have cd : c ≠ d := by rintro rfl; exact zu (c'.symm.trans d')
  have hs : ({a, b, c, d} : Finset ℤ) ⊆ Icc (1 : ℤ) n := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have := sum_le_sum_of_subset_of_nonneg (f := F) hs fun i _ _ => h0 i
  rw [sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]), sum_pair cd] at this
  rw [← hF _ _ a', ← hF _ _ b', ← hF _ _ c', ← hF _ _ d']; linarith

theorem cf_le3 {F : ℤ → ℤ} (hF : CF n F) (h0 : ∀ i, 0 ≤ F i) {x y z : ℤ}
    (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y)
    (hz : ¬ (2 * n + 2 : ℤ) ∣ 2 * z) (xy : ¬ Cl n x y) (xz : ¬ Cl n x z) (yz : ¬ Cl n y z) :
    F x + F y + F z ≤ ∑ i ∈ Icc (1 : ℤ) n, F i := by
  obtain ⟨a, ha, a'⟩ := rep_cl hx
  obtain ⟨b, hb, b'⟩ := rep_cl hy
  obtain ⟨c, hc, c'⟩ := rep_cl hz
  have ab : a ≠ b := by rintro rfl; exact xy (a'.symm.trans b')
  have ac : a ≠ c := by rintro rfl; exact xz (a'.symm.trans c')
  have bc : b ≠ c := by rintro rfl; exact yz (b'.symm.trans c')
  have hs : ({a, b, c} : Finset ℤ) ⊆ Icc (1 : ℤ) n := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have := sum_le_sum_of_subset_of_nonneg (f := F) hs fun i _ _ => h0 i
  rw [sum_insert (by simp [ab, ac]), sum_pair bc] at this
  rw [← hF _ _ a', ← hF _ _ b', ← hF _ _ c']; linarith

theorem cf_le2 {F : ℤ → ℤ} (hF : CF n F) (h0 : ∀ i, 0 ≤ F i) {x y : ℤ}
    (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) (hy : ¬ (2 * n + 2 : ℤ) ∣ 2 * y) (xy : ¬ Cl n x y) :
    F x + F y ≤ ∑ i ∈ Icc (1 : ℤ) n, F i := by
  obtain ⟨a, ha, a'⟩ := rep_cl hx
  obtain ⟨b, hb, b'⟩ := rep_cl hy
  have ab : a ≠ b := by rintro rfl; exact xy (a'.symm.trans b')
  have hs : ({a, b} : Finset ℤ) ⊆ Icc (1 : ℤ) n := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have := sum_le_sum_of_subset_of_nonneg (f := F) hs fun i _ _ => h0 i
  rw [sum_pair ab] at this
  rw [← hF _ _ a', ← hF _ _ b']; linarith

theorem cf_le1 {F : ℤ → ℤ} (hF : CF n F) (h0 : ∀ i, 0 ≤ F i) {x : ℤ}
    (hx : ¬ (2 * n + 2 : ℤ) ∣ 2 * x) : F x ≤ ∑ i ∈ Icc (1 : ℤ) n, F i := by
  obtain ⟨a, ha, a'⟩ := rep_cl hx
  rw [← hF _ _ a']
  exact single_le_sum (f := F) (fun i _ => h0 i) ha

end Bargain
