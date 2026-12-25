import Proofs.ContactEnd

/-!
# The interior case of Conjecture 6.6 of Elizalde and Rubey

A neck is a column of height one that starts and ends on the diagonal. If a neck is not at an end
of the region, then the coefficient of lowest order of the generating function of (bottom, top) on
the curve `x + y = x * y` cannot vanish if a boundary touches the diagonal in the next column.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

section ring

variable {R : Type*} [CommRing R] {x y u : R} {m k : ℕ}

/-- The sum of the weights of the path segments of length `d` that start at height `s` after `j`
steps. -/
def Z (T B : Finset ℕ) (x y : R) (j s : ℕ) : ℕ → ℕ → R
  | 0, h => if h = s then 1 else 0
  | d + 1, 0 => if Reg T B (j + d + 1) 0 then Z T B x y j s d 0 * eBT T B x y (j + d) 0 else 0
  | d + 1, h + 1 => if Reg T B (j + d + 1) (h + 1) then
      Z T B x y j s d (h + 1) * eBT T B x y (j + d) (h + 1) + Z T B x y j s d h else 0

/-- Every path passes one of two points. -/
lemma V_split {j s : ℕ} (hs : ∀ h, Reg T B j h → h = s ∨ h = s + 1) : ∀ d h,
    V T B x y (j + d) h = V T B x y j s * Z T B x y j s d h +
      V T B x y j (s + 1) * Z T B x y j (s + 1) d h := by
  intro d
  induction d with
  | zero =>
    intro h
    simp only [Z, add_zero]
    by_cases h1 : h = s
    · subst h1; simp
    · by_cases h2 : h = s + 1
      · subst h2; simp
      · rw [V_of_not x y fun h3 => (hs h h3).elim h1 h2]; simp [h1, h2]
  | succ d ih =>
    intro h
    by_cases hr : Reg T B (j + d + 1) h
    · rcases h with _ | h
      · have h1 : V T B x y (j + d + 1) 0 = V T B x y (j + d) 0 * eBT T B x y (j + d) 0 :=
          W_succ_zero _ _ hr
        rw [← add_assoc, h1, ih]
        simp only [Z, ite_eq_left hr]
        ring
      · rw [← add_assoc, V_north x y hr, ih, ih]
        simp only [Z, ite_eq_left hr]
        ring
    · rw [← add_assoc, V_of_not x y hr]
      rcases h with _ | h <;> simp [Z, hr]

/-- The weights modulo `u` count paths without contacts. The path that runs one unit below `T` has
no contacts before the first neck. -/
lemma V_free (hx : u ∣ x) (hy : u ∣ y) (hR : Region m T B)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i) (hk : 2 * k ≤ m)
    (hN : ∀ g < k, ht B (2 * g) = g → ht T (2 * g + 2) = g + 1 → False) :
    ∀ i < m, ∀ h, ∃ c : ℕ, u ∣ V T B x y i h - c ∧ (i + 1 ≤ 2 * k → h + 1 = ht T (i + 1) → 1 ≤ c) := by
  intro i
  induction i with
  | zero =>
    intro hi h
    by_cases h0 : h = 0
    · subst h0; exact ⟨1, by simp [V, W_zero], fun _ _ => le_rfl⟩
    · refine ⟨0, ?_, fun _ h1 => ?_⟩
      · rw [V_of_not x y fun h1 => h0 (by have := h1.2; simpa using this)]; simp
      · have := (ht_step T 0).2
        simp only [ht_zero, zero_add] at this h1
        omega
  | succ i ih =>
    intro hi h
    have ih := ih (by omega)
    have d1 := dT (i + 1) (by omega)
    have d2 := dT (i + 1 + 1) (by omega)
    have d3 := dB i (by omega)
    have sT := ht_step T i
    have sT' := ht_step T (i + 1)
    have sB := ht_step B i
    have mT : i ∈ T ↔ ht T (i + 1) = ht T i + 1 := mem_iff_ht
    have mB : i ∈ B ↔ ht B (i + 1) = ht B i + 1 := mem_iff_ht
    have hlt := hR.lt (i + 1) (by omega) hi
    by_cases hr : Reg T B (i + 1) h
    swap
    · refine ⟨0, by rw [V_of_not x y hr]; simp, fun _ h1 => absurd ⟨?_, ?_⟩ hr⟩ <;> omega
    have E : ∀ g, ∃ c : ℕ, u ∣ V T B x y i g * eBT T B x y i g - c ∧
        (i + 1 ≤ 2 * k → g + 1 = ht T (i + 1) → ¬ (i ∉ B ∧ g = ht B i) → 1 ≤ c) := by
      intro g
      obtain ⟨c, hc, hp⟩ := ih g
      by_cases hw : (i ∉ B ∧ g = ht B i) ∨ (i ∉ T ∧ g = ht T i)
      · refine ⟨0, ?_, fun _ h2 h3 => ?_⟩
        · rw [Nat.cast_zero, sub_zero]; exact (dvd_eBT hx hy hw).mul_left _
        · rcases hw with hw | hw
          · exact absurd hw h3
          · have := hw.1; rw [mT] at this; omega
      · refine ⟨c, ?_, fun h1 h2 _ => hp h1 h2⟩
        rw [eBT_one (fun h0 => hw (Or.inl h0)) (fun h0 => hw (Or.inr h0)), mul_one]; exact hc
    have key : ∀ g, i + 1 + 1 ≤ 2 * k → g + 1 = ht T (i + 1) → g + 1 = ht T (i + 1 + 1) →
        ¬ (i ∉ B ∧ g = ht B i) := by
      rintro g h1 h2 h3 ⟨h4, h5⟩
      rw [mB] at h4
      have h6 := dB (i + 1) (by omega)
      obtain rfl : i = 2 * g := by omega
      exact hN g (by omega) h5.symm (by
        rw [show 2 * g + 2 = 2 * g + 1 + 1 by omega]; omega)
    rcases h with _ | h
    · obtain ⟨c, hc, hp⟩ := E 0
      have h1 : V T B x y (i + 1) 0 = V T B x y i 0 * eBT T B x y i 0 := W_succ_zero _ _ hr
      refine ⟨c, by rw [h1]; exact hc, fun h2 h3 => hp (by omega) (by omega) (key 0 h2 ?_ h3)⟩
      omega
    · obtain ⟨c, hc, hp⟩ := E (h + 1)
      obtain ⟨c', hc', hp'⟩ := ih h
      refine ⟨c + c', ?_, fun h2 h3 => ?_⟩
      · rw [V_north x y hr]
        have := dvd_add hc hc'
        push_cast
        convert this using 1
        ring
      · by_cases h4 : ht T (i + 1) = h + 1
        · have := hp' (by omega) (by omega); omega
        · have := hp (by omega) (by omega) (key (h + 1) h2 (by omega) h3); omega

/-- The path that runs one unit above `B` has no contacts behind the last neck. -/
lemma Z_free (hx : u ∣ x) (hy : u ∣ y) (hR : Region m T B)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i)
    (hB : ht B (2 * k + 2) = k)
    (hN : ∀ g, k < g → 2 * g + 2 ≤ m → ht B (2 * g) = g → ht T (2 * g + 2) = g + 1 → False) :
    ∀ d, 2 * k + 2 + d ≤ m → ∀ h, ∃ c : ℕ, u ∣ Z T B x y (2 * k + 2) k d h - c ∧
      (1 ≤ d → h = ht B (2 * k + 2 + d - 1) + 1 → 1 ≤ c) := by
  intro d
  induction d with
  | zero =>
    intro _ h
    by_cases h0 : h = k
    · exact ⟨1, by simp [Z, h0], fun h1 => by omega⟩
    · exact ⟨0, by simp [Z, h0], fun h1 => by omega⟩
  | succ d ih =>
    intro hd h
    have ih := ih (by omega)
    set i := 2 * k + 2 + d with hi
    have e1 : 2 * k + 2 + (d + 1) - 1 = i := by omega
    rw [e1]
    have d1 := dT (i + 1) (by omega)
    have d2 := dB i (by omega)
    have d3 := dB (i - 1) (by omega)
    have sT := ht_step T i
    have sB := ht_step B i
    have sB' := ht_step B (i - 1)
    rw [show i - 1 + 1 = i by omega] at sB'
    have mT : i ∈ T ↔ ht T (i + 1) = ht T i + 1 := mem_iff_ht
    have hreg : Reg T B (i + 1) (ht B i + 1) := by
      refine ⟨by omega, ?_⟩
      by_cases h1 : i + 1 = m
      · have h2 : ht T (i + 1) = T.card := by rw [h1]; exact ht_eq_card hR.subT
        have h3 : ht B (i + 1) = T.card := by rw [h1, ht_eq_card hR.subB, hR.card]
        omega
      · have := hR.lt (i + 1) (by omega) (by omega); omega
    by_cases hr : Reg T B (i + 1) h
    swap
    · refine ⟨0, ?_, fun _ h1 => absurd (h1 ▸ hreg) hr⟩
      rcases h with _ | h <;> simp [Z, ← hi, hr]
    have E : ∀ g, ∃ c : ℕ, u ∣ Z T B x y (2 * k + 2) k d g * eBT T B x y i g - c ∧
        (1 ≤ d → g = ht B i + 1 → g = ht B (i - 1) + 1 → 1 ≤ c) := by
      intro g
      obtain ⟨c, hc, hp⟩ := ih g
      by_cases hw : (i ∉ B ∧ g = ht B i) ∨ (i ∉ T ∧ g = ht T i)
      · refine ⟨0, ?_, fun h1 h2 h3 => ?_⟩
        · rw [Nat.cast_zero, sub_zero]; exact (dvd_eBT hx hy hw).mul_left _
        · exfalso
          rcases hw with hw | ⟨h4, h5⟩
          · omega
          · rw [mT] at h4
            have h6 : i - 1 = 2 * ht B i := by omega
            refine hN (ht B i) (by omega) (by omega) (by rw [← h6]; omega) ?_
            rw [show 2 * ht B i + 2 = i + 1 by omega]; omega
      · refine ⟨c, ?_, fun h1 _ h3 => hp h1 h3⟩
        rw [eBT_one (fun h0 => hw (Or.inl h0)) (fun h0 => hw (Or.inr h0)), mul_one]; exact hc
    rcases h with _ | h
    · obtain ⟨c, hc, -⟩ := E 0
      refine ⟨c, ?_, fun _ h1 => by omega⟩
      simp only [Z, ← hi, ite_eq_left hr]; exact hc
    · obtain ⟨c, hc, hp⟩ := E (h + 1)
      obtain ⟨c', hc', hp'⟩ := ih h
      by_cases h0 : d = 0
      · subst h0
        have h1 : i = 2 * k + 2 := by omega
        by_cases h2 : h = k
        · subst h2
          refine ⟨c + 1, ?_, fun _ _ => by omega⟩
          simp only [Z, ← hi, ite_eq_left hr] at hc ⊢
          convert hc using 1
          push_cast; simp
        · refine ⟨c + c', ?_, fun _ h3 => ?_⟩
          · simp only [Z, ← hi, ite_eq_left hr] at hc hc' ⊢
            have := dvd_add hc hc'
            push_cast
            convert this using 1
            ring
          · rw [h1, hB] at h3; omega
      · refine ⟨c + c', ?_, fun _ h3 => ?_⟩
        · simp only [Z, ← hi, ite_eq_left hr]
          have := dvd_add hc hc'
          push_cast
          convert this using 1
          ring
        · by_cases h4 : ht B i = ht B (i - 1)
          · have := hp (by omega) h3 (by omega); omega
          · have := hp' (by omega) (by omega); omega

end ring

/-! ### The interior neck -/

/-- An interior neck at the columns `k, k + 1` cannot follow a point where `B` touches the
diagonal. -/
theorem no_left {m k : ℕ} (hR : Region m T B) (hF : OnCurve m T B)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i) (hk : 1 ≤ k)
    (hm : 2 * k + 2 < m) (h1 : ht B (2 * k) = k) (h2 : ht T (2 * k + 2) = k + 1)
    (h3 : ht B (2 * k - 2) = k - 1)
    (hN : ∀ g, g ≠ k → 2 * g + 2 ≤ m → ht B (2 * g) = g → ht T (2 * g + 2) = g + 1 → False) :
    False := by
  obtain ⟨q, hq, hxy⟩ := exists_curve
  set x : PowerSeries ℤ := PowerSeries.X with hx
  set y : PowerSeries ℤ := x * q with hy
  have dx : x ∣ x := dvd_rfl
  have dy : x ∣ y := dvd_mul_right _ _
  -- heights near the neck
  have a1 := dT (2 * k - 1) (by omega)
  have a2 := dT (2 * k) (by omega)
  have a3 := dB (2 * k - 1) (by omega)
  have b1 := ht_step B (2 * k - 2)
  have b2 := ht_step B (2 * k - 1)
  have b3 := ht_step B (2 * k)
  have b4 := ht_step B (2 * k + 1)
  have t1 := ht_step T (2 * k - 1)
  have t2 := ht_step T (2 * k)
  have t3 := ht_step T (2 * k + 1)
  rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega] at b1
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at b2 t1
  have l1 := hR.lt (2 * k) (by omega) (by omega)
  have l2 := hR.lt (2 * k + 2) (by omega) (by omega)
  have mB := fun i => (mem_iff_ht (S := B) (i := i))
  have mT := fun i => (mem_iff_ht (S := T) (i := i))
  have n1 : ht B (2 * k + 1 + 1) = ht B (2 * k + 2) := rfl
  have n2 : ht T (2 * k + 1 + 1) = ht T (2 * k + 2) := rfl
  have c1 : ht T (2 * k) = k + 1 := by omega
  have c2 : ht T (2 * k + 1) = k + 1 := by omega
  have c3 : ht B (2 * k + 1) = k := by omega
  have c4 : ht B (2 * k + 2) = k := by omega
  have c5 : ht B (2 * k - 1) = k - 1 := by omega
  -- the weights of the steps
  have wB : ∀ i, (i = 2 * k ∨ i = 2 * k + 1) → eBT T B x y i k = x := by
    intro i hi
    unfold eBT
    rcases hi with rfl | rfl
    · rw [ite_eq_left ⟨by rw [mB]; omega, h1.symm⟩, ite_eq_right (by omega), mul_one]
    · rw [ite_eq_left ⟨by rw [mB]; omega, c3.symm⟩, ite_eq_right (by omega), mul_one]
  have wT : ∀ i, (i = 2 * k ∨ i = 2 * k + 1) → eBT T B x y i (k + 1) = y := by
    intro i hi
    unfold eBT
    rcases hi with rfl | rfl
    · rw [ite_eq_right (by omega), ite_eq_left ⟨by rw [mT]; omega, c1.symm⟩, one_mul]
    · rw [ite_eq_right (by omega), ite_eq_left ⟨by rw [mT]; omega, c2.symm⟩, one_mul]
  -- the neck
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have low : ∀ i, (i = 2 * (j + 1) ∨ i = 2 * (j + 1) + 1) →
      V T B x y (i + 1) (j + 1) = V T B x y i (j + 1) * x := by
    intro i hi
    rw [V_north x y (by rcases hi with rfl | rfl <;> exact ⟨by omega, by omega⟩), wB i hi,
      V_of_not x y (h := j) fun h0 => by have := h0.1; rcases hi with rfl | rfl <;> omega, add_zero]
  have high : ∀ i, (i = 2 * (j + 1) ∨ i = 2 * (j + 1) + 1) →
      V T B x y (i + 1) (j + 1 + 1) = V T B x y i (j + 1 + 1) * y + V T B x y i (j + 1) := by
    intro i hi
    rw [V_north x y (by rcases hi with rfl | rfl <;> exact ⟨by omega, by omega⟩), wT i hi]
  set a := V T B x y (2 * (j + 1)) (j + 1)
  set b := V T B x y (2 * (j + 1)) (j + 1 + 1)
  have e1 : V T B x y (2 * (j + 1) + 2) (j + 1) = a * x * x := by
    rw [show 2 * (j + 1) + 2 = 2 * (j + 1) + 1 + 1 by omega, low _ (Or.inr rfl), low _ (Or.inl rfl)]
  have e2 : V T B x y (2 * (j + 1) + 2) (j + 1 + 1) = (b * y + a) * y + a * x := by
    rw [show 2 * (j + 1) + 2 = 2 * (j + 1) + 1 + 1 by omega, high _ (Or.inr rfl),
      high _ (Or.inl rfl), low _ (Or.inl rfl)]
  -- the column before the neck
  set w := V T B x y (2 * j + 1) (j + 1)
  have ha : x ∣ a - w := by
    have h4 : a = w * eBT T B x y (2 * j + 1) (j + 1) + V T B x y (2 * j + 1) j :=
      V_north x y (i := 2 * j + 1) (h := j) ⟨by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]; omega, by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]; omega⟩
    have h5 : eBT T B x y (2 * j + 1) (j + 1) = 1 := by
      refine eBT_one (fun h0 => ?_) fun h0 => ?_
      · have := h0.2; rw [show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at this; omega
      · have h6 := h0.1
        rw [mT, show 2 * j + 1 + 1 = 2 * (j + 1) by omega] at h6
        have := h0.2; omega
    have h6 : x ∣ V T B x y (2 * j + 1) j := by
      have h7 : Reg T B (2 * j + 1) j := by
        rw [show 2 * j + 1 = 2 * (j + 1) - 1 by omega]; exact ⟨by omega, by omega⟩
      have h8 : eBT T B x y (2 * j) j = x * (if 2 * j ∉ T ∧ j = ht T (2 * j) then y else 1) := by
        unfold eBT
        rw [ite_eq_left]
        refine ⟨?_, ?_⟩
        · rw [mB, show 2 * j + 1 = 2 * (j + 1) - 1 by omega,
            show 2 * j = 2 * (j + 1) - 2 by omega]; omega
        · rw [show 2 * j = 2 * (j + 1) - 2 by omega]; omega
      rcases j with _ | j
      · have : V T B x y (2 * 0 + 1) 0 = V T B x y (2 * 0) 0 * eBT T B x y (2 * 0) 0 :=
          W_succ_zero _ _ h7
        rw [this, h8]
        exact (dvd_mul_right _ _).mul_left _
      · rw [V_north x y h7, h8, V_of_not x y (h := j) fun h0 => by
          have := h0.1
          rw [show 2 * (j + 1) = 2 * (j + 1 + 1) - 2 by omega] at this; omega, add_zero]
        exact (dvd_mul_right _ _).mul_left _
    rw [h4, h5, mul_one, add_sub_cancel_left]; exact h6
  have hb : x ∣ b - w := by
    have h4 : b = V T B x y (2 * j + 1) (j + 1 + 1) * eBT T B x y (2 * j + 1) (j + 1 + 1) + w :=
      V_north x y (i := 2 * j + 1) (h := j + 1) ⟨by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]; omega, by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]; omega⟩
    rw [h4, add_sub_cancel_right]
    by_cases h5 : Reg T B (2 * j + 1) (j + 1 + 1)
    · refine (dvd_eBT dx dy (Or.inr ?_)).mul_left _
      have h6 := h5.2
      rw [show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at h6 ⊢
      rw [mT, show 2 * (j + 1) - 1 + 1 = 2 * (j + 1) by omega]
      omega
    · rw [V_of_not x y h5, zero_mul]; exact dvd_zero _
  -- both ends
  obtain ⟨s, hs, hs'⟩ := V_free (k := j + 1) dx dy hR dT dB (by omega)
    (fun g hg => hN g (by omega) (by omega)) (2 * j + 1) (by omega) (j + 1)
  have hs1 := hs' (by omega) (by rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]; omega)
  obtain ⟨d, hd⟩ : ∃ d, m = 2 * (j + 1) + 2 + d := ⟨m - (2 * (j + 1) + 2), by omega⟩
  have hBm := dB (m - 1) (by omega)
  have sBm := ht_step B (m - 1)
  rw [show m - 1 + 1 = m by omega] at sBm
  have hBe : ht B m = T.card := by rw [ht_eq_card hR.subB, hR.card]
  have hTe : ht T m = T.card := ht_eq_card hR.subT
  have dTm := dT m le_rfl
  have dBm := dB m le_rfl
  obtain ⟨r, hr, hr'⟩ := Z_free dx dy hR dT dB c4 (fun g hg => hN g (by omega)) d (by omega) T.card
  have hr1 := hr' (by omega) (by rw [← hd]; omega)
  -- the comparison
  have hs2 : ∀ h, Reg T B (2 * (j + 1) + 2) h → h = j + 1 ∨ h = j + 1 + 1 := fun h h0 => by
    have := h0.1; have := h0.2; omega
  have hV := V_split (x := x) (y := y) hs2 d T.card
  rw [← hd, V_end, hF x y hxy, e1, e2] at hV
  set P := Z T B x y (2 * (j + 1) + 2) (j + 1) d T.card
  set Q := Z T B x y (2 * (j + 1) + 2) (j + 1 + 1) d T.card
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨s', hs'⟩ := hs
  obtain ⟨r', hr'⟩ := hr
  obtain ⟨N, hN'⟩ : ∃ N, T.card = N + 2 := ⟨T.card - 2, by omega⟩
  have hx0 : x ^ 2 * (a * P + x * (q ^ 2 * a * Q + q ^ 2 * (b' - a') * Q)) = x ^ 2 * (x * (x *
      (x * (x * q)) ^ N * q ^ 2)) := by
    have h4 : 1 + q = x * q := by
      have h5 : PowerSeries.X * (1 + q) = PowerSeries.X * (x * q) := by
        rw [← hx]; linear_combination hxy
      exact PowerSeries.X_mul_cancel h5
    have h6 : b - a = x * (b' - a') := by linear_combination hb' - ha'
    rw [hN', hy] at hV
    linear_combination -hV - x ^ 2 * q ^ 2 * Q * h6 - x * a * Q * h4 - x ^ 2 * q * a * Q * h4
  have hx1 := PowerSeries.X_pow_mul_cancel hx0
  have hx2 := congrArg PowerSeries.constantCoeff hx1
  have ca : PowerSeries.constantCoeff a = (s : ℤ) := by
    have h4 : a = x * a' + x * s' + (s : PowerSeries ℤ) := by linear_combination ha' + hs'
    rw [h4]; simp [hx]
  have cP : PowerSeries.constantCoeff P = (r : ℤ) := by
    have h4 : P = x * r' + (r : PowerSeries ℤ) := by linear_combination hr'
    rw [h4]; simp [hx]
  simp only [map_add, map_mul, hx, PowerSeries.constantCoeff_X, zero_mul, add_zero, ca, cP] at hx2
  have : s * r = 0 := by exact_mod_cast hx2
  rcases Nat.mul_eq_zero.1 this with h4 | h4 <;> omega

/-! ### Rotation -/

lemma OnCurve.rv {m : ℕ} (h : OnCurve m T B) (hR : Region m T B) :
    OnCurve m (rv m B) (Contacts.rv m T) := by
  intro x y hxy
  rw [sum_Paths_rv hR, card_rv hR.subB, ← hR.card, mul_comm x y, ← h y x (by rw [add_comm, hxy, mul_comm])]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨h3, h4, -⟩ := mem_Paths.1 hP
  rw [ec_rv h3 hR.subT h4, ec_rv h3 hR.subB (h4.trans hR.card), mul_comm]

/-- An interior neck cannot be followed by a point where `T` touches the diagonal. -/
theorem no_right {m k : ℕ} (hR : Region m T B) (hF : OnCurve m T B) (hlen : m = 2 * T.card)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i) (hk : 1 ≤ k)
    (hm : 2 * k + 2 < m) (h1 : ht B (2 * k) = k) (h2 : ht T (2 * k + 2) = k + 1)
    (h3 : ht T (2 * k + 4) = k + 2)
    (hN : ∀ g, g ≠ k → 2 * g + 2 ≤ m → ht B (2 * g) = g → ht T (2 * g + 2) = g + 1 → False) :
    False := by
  have hc := hR.card
  have rB := fun i (hi : i ≤ m) => ht_rv hR.subB i hi
  have rT := fun i (hi : i ≤ m) => ht_rv hR.subT i hi
  refine no_left (k := T.card - 1 - k) hR.rv (hF.rv hR) (fun i hi => ?_) (fun i hi => ?_)
    (by omega) (by omega) ?_ ?_ ?_ fun g hg hg2 h4 h5 => ?_
  · have := rB i hi; have := dB (m - i) (by omega); omega
  · have := rT i hi; have := dT (m - i) (by omega); omega
  · have := rT (2 * (T.card - 1 - k)) (by omega)
    rw [show m - 2 * (T.card - 1 - k) = 2 * k + 2 by omega] at this; omega
  · have := rB (2 * (T.card - 1 - k) + 2) (by omega)
    rw [show m - (2 * (T.card - 1 - k) + 2) = 2 * k by omega] at this; omega
  · have := rT (2 * (T.card - 1 - k) - 2) (by omega)
    rw [show m - (2 * (T.card - 1 - k) - 2) = 2 * k + 4 by omega] at this; omega
  · have h6 := rT (2 * g) (by omega)
    have h7 := rB (2 * g + 2) (by omega)
    refine hN (T.card - 1 - g) (by omega) (by omega) ?_ ?_
    · rw [show 2 * (T.card - 1 - g) = m - (2 * g + 2) by omega]; omega
    · rw [show 2 * (T.card - 1 - g) + 2 = m - 2 * g by omega]; omega

end Contacts
