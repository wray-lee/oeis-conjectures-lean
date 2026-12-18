import Proofs.Conj3UK_Cells
import Mathlib.Tactic.Ring

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: arc lemmas (A side and mirror)

Arc lemmas for the explicit tour `E` of
`Proofs.Conj3UK_Defs` (`kxE`, `kyE`), A side first, then the mirror B side.

* `kinZA`: decidable vertex predicate `inZ_A` in block coordinates (Lemma 1 arms);
* `kZA`, `kZB`: membership in `Z_A(j,l)` and its mirror `Z_B(j,l)`;
* domain (D1), predicate arms (Lemma 1), P (Lemma 2), wrap slots (Lemma 3),
  E criteria (Lemma 5.0), boundary E values (5.1/5.2), G9 and own slots (5.3),
  crosser list (Lemma 7.1), G10 (Lemma 7.2), mirror invariance (Lemma 8.1),
  B side (Lemma 8.2).
-/

namespace Leaper

/-! ## §0 Coordinates and domain -/

/-- Arms form of the vertex predicate `inZ_A` (Lemma 1). -/
def kArms (k d r j l t s c : ℕ) : Prop :=
  if j ≤ k - 2 then
    (c = l ∧ k - 1 - j ≤ t ∧ t ≤ k + 1 + j ∧ s + (k - 1 - j) ≤ t ∧
        (k ≤ t → s + (k - 1 - j) + 1 ≤ t))
      ∨ (c = l + r ∧ k - 2 - j ≤ t ∧ t ≤ k + j ∧ t + (k - 2 - j) ≤ s ∧ s ≤ 2 * k - 2)
  else
    (c = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
        (k ≤ t → t + (j - (k - 1)) ≤ s) ∧ (t < k → t + (j - (k - 1)) + 1 ≤ s) ∧
        s ≤ 2 * k - 1)
      ∨ (c = l + (d - r) ∧ j - (k - 1) + 2 ≤ t ∧ t ≤ 2 * k - (j - (k - 1)) ∧
        s + (j - (k - 1)) + 2 ≤ t)

/-- `inZ_A` on block coordinates `(t,s,c)` with domain `(D1)` folded in (decidable). -/
def kinZA (k d r j l t s c : ℕ) : Prop :=
  c < d ∧ s ≤ 2 * k - 1 ∧ kArms k d r j l t s c

instance (k d r j l t s c : ℕ) : Decidable (kinZA k d r j l t s c) := by
  unfold kinZA kArms; infer_instance

/-- Arms imply the domain constraints when `l < m = d - r`. -/
theorem kArms_dom {k d r j l t s c : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) (hl : l < d - r)
    (h : kArms k d r j l t s c) : c < d ∧ s ≤ 2 * k - 1 := by
  have hlr : l + r < d := by omega
  have hlm : l + (d - r) < d := by omega
  unfold kArms at h
  split_ifs at h with hjc
  · have hT : k - 1 - j + j = k - 1 := by omega
    rcases h with ⟨hc, h1, h2, h3, h4⟩ | ⟨hc, h1, h2, h3, hs⟩
    · refine ⟨by omega, ?_⟩
      have h5 : s + (k - 1 - j) ≤ k + 1 + j := le_trans h3 h2
      have h6 : s ≤ (k + 1 + j) - (k - 1 - j) := Nat.le_sub_of_add_le h5
      have h7 : (k + 1 + j) - (k - 1 - j) = 2 * j + 2 := by omega
      omega
    · refine ⟨by omega, ?_⟩
      omega
  · have hp : j - (k - 1) + (k - 1) = j := by omega
    rcases h with ⟨hc, h1, h2, h3, h4, hs⟩ | ⟨hc, h1, h2, h3⟩
    · refine ⟨by omega, ?_⟩; omega
    · refine ⟨by omega, ?_⟩; omega

theorem kinZA_iff_arms {k d r j l t s c : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) (hl : l < d - r) :
    kinZA k d r j l t s c ↔ kArms k d r j l t s c := by
  constructor
  · intro h; exact h.2.2
  · intro h; exact ⟨(kArms_dom hk hr hmr hl h).1, (kArms_dom hk hr hmr hl h).2, h⟩

/-- Literal (unsimplified) membership predicate `inZ_A` of the arc `Z_A(j,l)`. -/
def kinZAlit (k d r j l t s c : ℕ) : Prop :=
  c < d ∧ s ≤ 2 * k - 1 ∧
  (if j ≤ k - 2 then
    (c = l ∧ k - 1 - j ≤ t ∧ t - (k - 1 - j) ≤ 2 * j + 2 ∧
      s ≤ (if t - (k - 1 - j) ≤ j then t - (k - 1 - j) else t - (k - 1 - j) - 1))
    ∨ (c = l + r ∧ k - 2 - j ≤ t ∧ t ≤ k + j ∧ t + (k - 2 - j) ≤ s ∧ s ≤ 2 * k - 2)
  else
    (c = l ∧ j - (k - 1) + 1 ≤ t ∧ t ≤ 2 * k - 1 - (j - (k - 1)) ∧
      (if t < k then t + (j - (k - 1)) + 1 else t + (j - (k - 1))) ≤ s ∧ s ≤ 2 * k - 1)
    ∨ (c = l + (d - r) ∧ j - (k - 1) + 2 ≤ t ∧ t ≤ 2 * k - (j - (k - 1)) ∧
      s ≤ t - (j - (k - 1)) - 2))

/-- Lemma 1: the arms form equals the literal predicate. -/
theorem kinZA_iff_lit (k d r j l t s c : ℕ) (hk : 1 ≤ k) (hj : j ≤ 2 * k - 2) :
    kinZA k d r j l t s c ↔ kinZAlit k d r j l t s c := by
  unfold kinZA kArms kinZAlit
  by_cases hjc : j ≤ k - 2
  · simp only [hjc, if_true]
    constructor
    · rintro ⟨hc, hs, h | h⟩
      · obtain ⟨hcl, h1, h2, h3, h4⟩ := h
        have h5 : t - (k - 1 - j) ≤ 2 * j + 2 := by omega
        have h6 : s ≤ (if t - (k - 1 - j) ≤ j then t - (k - 1 - j) else t - (k - 1 - j) - 1) := by
          by_cases ht : t - (k - 1 - j) ≤ j
          · rw [if_pos ht]; omega
          · rw [if_neg ht]; have := h4 (by omega); omega
        exact ⟨hc, hs, Or.inl ⟨hcl, h1, h5, h6⟩⟩
      · exact ⟨hc, hs, Or.inr h⟩
    · rintro ⟨hc, hs, h | h⟩
      · obtain ⟨hcl, h1, h2, h3⟩ := h
        refine ⟨hc, hs, Or.inl ⟨hcl, h1, by omega, ?_, ?_⟩⟩
        · by_cases ht : t - (k - 1 - j) ≤ j
          · rw [if_pos ht] at h3; omega
          · rw [if_neg ht] at h3; omega
        · intro hkt
          have hnt : ¬ t - (k - 1 - j) ≤ j := by omega
          rw [if_neg hnt] at h3; omega
      · exact ⟨hc, hs, Or.inr h⟩
  · simp only [hjc, if_false]
    have hp : k - 1 ≤ j := by omega
    constructor
    · rintro ⟨hc, hs, h | h⟩
      · obtain ⟨hcl, h1, h2, h3, h4, h5⟩ := h
        refine ⟨hc, hs, Or.inl ⟨hcl, h1, h2, ?_, h5⟩⟩
        by_cases ht : t < k
        · rw [if_pos ht]; exact h4 ht
        · rw [if_neg ht]; exact h3 (by omega)
      · obtain ⟨hcl, h1, h2, h3⟩ := h
        exact ⟨hc, hs, Or.inr ⟨hcl, h1, h2, by omega⟩⟩
    · rintro ⟨hc, hs, h | h⟩
      · obtain ⟨hcl, h1, h2, h3, h4⟩ := h
        refine ⟨hc, hs, Or.inl ⟨hcl, h1, h2, ?_, ?_, h4⟩⟩
        · intro hkt
          have hnt : ¬ t < k := by omega
          rw [if_neg hnt] at h3; omega
        · intro ht; rw [if_pos ht] at h3; omega
      · obtain ⟨hcl, h1, h2, h3⟩ := h
        exact ⟨hc, hs, Or.inr ⟨hcl, h1, h2, by omega⟩⟩

/-- `(D1)` domain of a vertex `v < n`: with `v = q a + u`, `u = sd + c`, one has
`c < d`, `s ≤ 2k-1`, and `s = 2k-1 → c < r`. -/
theorem karc_D1 {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hv : v < 4 * k * (2 * k * d + r) - d) :
    v % ((2 * k - 1) * d + r) % d < d ∧
      v % ((2 * k - 1) * d + r) / d ≤ 2 * k - 1 ∧
      (v % ((2 * k - 1) * d + r) / d = 2 * k - 1 →
        v % ((2 * k - 1) * d + r) % d < r) := by
  set a := (2 * k - 1) * d + r with ha
  have ha0 : 0 < a := k_cell_a_pos hk hd
  set u := v % a with hu
  have hu_lt : u < a := Nat.mod_lt _ ha0
  set s := u / d with hs
  set c := u % d with hc
  have hc_lt : c < d := Nat.mod_lt _ hd
  have hdecomp : u = s * d + c := by
    have h := Nat.div_add_mod u d
    rw [Nat.mul_comm] at h
    exact h.symm
  have hsd : s * d ≤ u := by omega
  have h2 : a < 2 * k * d := by
    have hb := k_b_def k d r hk
    rw [ha]; omega
  have hsd_lt : s * d < 2 * k * d := by omega
  have hmul : s * d < (2 * k) * d := by
    have : (2 * k) * d = 2 * k * d := rfl
    omega
  have hslt : s < 2 * k := Nat.lt_of_mul_lt_mul_right hmul
  have hs_le : s ≤ 2 * k - 1 := by omega
  refine ⟨hc_lt, hs_le, ?_⟩
  intro hseq
  have hsd_eq : s * d = (2 * k - 1) * d := by rw [hseq]
  have hu_eq : u = (2 * k - 1) * d + c := by
    calc u = s * d + c := hdecomp
      _ = (2 * k - 1) * d + c := by rw [hsd_eq]
  have hlt : (2 * k - 1) * d + c < (2 * k - 1) * d + r := by
    rw [← hu_eq, ← ha]; exact hu_lt
  omega

/-- Coordinate extraction for a vertex given as `v = q a + u`, `u < a`. -/
theorem karc_div_mod {k d r q u : ℕ} (ha : 0 < (2 * k - 1) * d + r) (hu : u < (2 * k - 1) * d + r) :
    (q * ((2 * k - 1) * d + r) + u) / ((2 * k - 1) * d + r) = q ∧
      (q * ((2 * k - 1) * d + r) + u) % ((2 * k - 1) * d + r) = u :=
  ⟨div_mul_add q _ u ha hu, mod_mul_add q _ u hu⟩

/-- Membership in `Z_A(j,l)` for vertices `v < n` (false for `v ≥ n`). -/
def kZA (k d r j l v : ℕ) : ℕ :=
  if v < 4 * k * (2 * k * d + r) - d then
    if kinZA k d r j l (v / ((2 * k - 1) * d + r) / 2) (v % ((2 * k - 1) * d + r) / d)
        (v % ((2 * k - 1) * d + r) % d) then 1 else 0
  else 0

/-- A vertex `v = (2t+e) a + sd + c` with `e ≤ 1`, `sd + c < a` and `v < n` has block
coordinates `(t,s,c)`. -/
theorem kZA_eq_of_repr {k d r j l t e s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (he : e ≤ 1)
    (hc : c < d) (hsd : s * d + c < (2 * k - 1) * d + r)
    (hv : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d) :
    kZA k d r j l ((2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c)) =
      if kinZA k d r j l t s c then 1 else 0 := by
  have ha : 0 < (2 * k - 1) * d + r := k_cell_a_pos hk hd
  have hdm := karc_div_mod (k := k) (d := d) (r := r) (q := 2 * t + e) (u := s * d + c) ha hsd
  have ht : (2 * t + e) / 2 = t := by omega
  have hcon : (s * d + c) / d = s ∧ (s * d + c) % d = c := by
    exact ⟨div_mul_add s d c hd hc, mod_mul_add s d c hc⟩
  unfold kZA
  simp only [if_pos hv, hdm.1, hdm.2, ht, hcon.1, hcon.2]

/-! ## Shared arithmetic helpers for the arc lemmas -/

/-- `u = s d + c < a` when `s < 2k-1` and `c < d`, or `s = 2k-1` and `c < r`. -/
theorem karc_u_lt_a {k d r s c : ℕ} (hs : s ≤ 2 * k - 1) (hc : c < d) (hsr : s = 2 * k - 1 → c < r) :
    s * d + c < (2 * k - 1) * d + r := by
  by_cases h : s = 2 * k - 1
  · have hcr : c < r := hsr h
    have hsd : s * d = (2 * k - 1) * d := by rw [h]
    omega
  · have hle : s + 1 ≤ 2 * k - 1 := by omega
    have h2 := Nat.mul_le_mul_right d hle
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

/-- `v = (2t+e) a + u < n` when `2t+e ≤ 2k` and `u < a`. -/
theorem karc_v_lt_n {k d r t e u : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hq : 2 * t + e ≤ 2 * k) (hu : u < (2 * k - 1) * d + r) :
    (2 * t + e) * ((2 * k - 1) * d + r) + u < 4 * k * (2 * k * d + r) - d := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hk1 : 1 ≤ k := by omega
  have hab : a < b := by have h := k_b_def k d r hk1; rw [ha, hb] at *; omega
  have hb0 : 0 < b := k_cell_b_pos hk1 hd
  have h1 : (2 * t + e) * a + u < (2 * t + e + 1) * a := by
    have : (2 * t + e + 1) * a = (2 * t + e) * a + a := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : 2 * t + e + 1 ≤ 2 * k + 1 := by omega
  have h3 : (2 * t + e + 1) * a ≤ (2 * k + 1) * a := Nat.mul_le_mul_right a h2
  have h4 : (2 * k + 1) * a < (2 * k + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h5 : (2 * k + 1) * b + d ≤ 4 * k * b := by
    have e1 : (2 * k + 1) * b + (2 * k - 1) * b = 4 * k * b := by
      rw [← Nat.add_mul]; congr 1; omega
    have e2 : d ≤ (2 * k - 1) * b := by
      have h := n_mul_pred_add (n := 2 * k - 1) (m := b) (by omega)
      have h' : 2 * k - 1 - 1 = 2 * k - 2 := by omega
      rw [h'] at h
      have hbd : b = a + d := by rw [hb, ha]; exact k_b_def k d r hk1
      have hz : 0 ≤ (2 * k - 2) * b := Nat.zero_le _
      omega
    omega
  omega

/-- `v + a < n` when `2t+e+1 ≤ 2k` and `u < a`. -/
theorem karc_va_lt_n {k d r t e u : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hq : 2 * t + e + 1 ≤ 2 * k) (hu : u < (2 * k - 1) * d + r) :
    (2 * t + e) * ((2 * k - 1) * d + r) + u + ((2 * k - 1) * d + r) <
      4 * k * (2 * k * d + r) - d := by
  have h1 : (2 * t + e + 1) * ((2 * k - 1) * d + r) =
      (2 * t + e) * ((2 * k - 1) * d + r) + 1 * ((2 * k - 1) * d + r) := by
    rw [Nat.add_mul]
  rw [Nat.one_mul] at h1
  have heq : (2 * t + e) * ((2 * k - 1) * d + r) + u + ((2 * k - 1) * d + r) =
      (2 * t + e + 1) * ((2 * k - 1) * d + r) + u := by omega
  rw [heq]
  exact karc_v_lt_n (k := k) (d := d) (r := r) (t := t) (e := e + 1) (u := u) hk hd
    (by omega : 2 * t + (e + 1) ≤ 2 * k) hu

/-- Parity independence: `kZA` depends only on `q / 2` and `(s,c)`. -/
theorem kZA_par {k d r j l q q' s c s' c' : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h2 : q / 2 = q' / 2) (hs : s * d + c < (2 * k - 1) * d + r)
    (hs' : s' * d + c' < (2 * k - 1) * d + r)
    (hv : q * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d)
    (hv' : q' * ((2 * k - 1) * d + r) + (s' * d + c') < 4 * k * (2 * k * d + r) - d)
    (hsc : (s * d + c) / d = (s' * d + c') / d) (hsc2 : (s * d + c) % d = (s' * d + c') % d) :
    kZA k d r j l (q * ((2 * k - 1) * d + r) + (s * d + c)) =
      kZA k d r j l (q' * ((2 * k - 1) * d + r) + (s' * d + c')) := by
  have ha : 0 < (2 * k - 1) * d + r := k_cell_a_pos hk hd
  have hdm := karc_div_mod (k := k) (d := d) (r := r) (q := q) (u := s * d + c) ha hs
  have hdm' := karc_div_mod (k := k) (d := d) (r := r) (q := q') (u := s' * d + c') ha hs'
  unfold kZA
  rw [if_pos hv, if_pos hv', hdm.1, hdm.2, hdm'.1, hdm'.2, h2, hsc, hsc2]

/-! ## Lemma 2 (P): explicit member and non-member of `Z_A` -/

/-- `l < n`. -/
theorem karc_l_lt_n {k d r l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hl : l < d - r) :
    l < 4 * k * (2 * k * d + r) - d := by
  have ha := k_cell_a_pos (k := k) (d := d) (r := r) hk hd
  have hb := k_cell_b_pos (k := k) (d := d) (r := r) hk hd
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hq : 0 ≤ kQb k d r := Nat.zero_le _
  have hm : l < d := by omega
  have hbdef := k_b_def k d r hk
  rw [hn]
  omega

/-- `l ∉ Z_A(j,l)` (state `(0,0,0,l)`). -/
theorem kZA_out {k d r j l : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kZA k d r j l l = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hln : l < 4 * k * (2 * k * d + r) - d := karc_l_lt_n hk1 hd hl
  have hrw := kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l) (t := 0) (e := 0)
    (s := 0) (c := l) hk1 hd (by omega) (by omega) (by omega)
    (by simpa using hln)
  simp only [Nat.mul_zero, zero_mul, zero_add] at hrw
  rw [hrw]
  have hm0 : 0 < d - r := by omega
  have hr0 : 0 < r := by omega
  have hnot : ¬ kinZA k d r j l 0 0 l := by
    rintro ⟨-, -, harms⟩
    unfold kArms at harms
    by_cases hjc : j ≤ k - 2
    · rw [if_pos hjc] at harms
      have hpos : 1 ≤ k - 1 - j := by omega
      rcases harms with ⟨-, h1, -⟩ | ⟨hc, -, -, -, -⟩
      · omega
      · omega
    · rw [if_neg hjc] at harms
      rcases harms with ⟨-, h1, -⟩ | ⟨hc, -, -, -⟩
      · omega
      · omega
  simp only [if_neg hnot]

/-- Lemma 2 (P): `Z_A(j,l)` has a member and a non-member below `n`. -/
theorem karc_P {k d r j l : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    (∃ v, v < 4 * k * (2 * k * d + r) - d ∧ kZA k d r j l v = 1) ∧
      (∃ v, v < 4 * k * (2 * k * d + r) - d ∧ kZA k d r j l v = 0) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, l, karc_l_lt_n hk1 hd hl, kZA_out hk hd hr hmr hj hl⟩
  by_cases hjc : j ≤ k - 2
  · set t := k - 1 - j with ht
    set v := (2 * t + 0) * ((2 * k - 1) * d + r) + (0 * d + l) with hv
    refine ⟨v, ?_, ?_⟩
    · have htn : 2 * t + 0 ≤ 2 * k := by omega
      have hu : 0 * d + l < (2 * k - 1) * d + r := by
        have := Nat.sub_le (d - r) d
        omega
      exact karc_v_lt_n hk hd htn hu
    · have hu : 0 * d + l < (2 * k - 1) * d + r := by
        have := Nat.sub_le (d - r) d
        omega
      rw [kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (e := 0)
        (s := 0) (c := l) hk1 hd (by omega) (by omega) hu (by rw [← hv]; exact karc_v_lt_n hk hd (by omega) hu)]
      have hmem : kinZA k d r j l t 0 l := by
        refine ⟨by omega, by omega, ?_⟩
        unfold kArms; rw [if_pos hjc]
        refine Or.inl ⟨rfl, le_rfl, by omega, by omega, by omega⟩
      rw [if_pos hmem]
  · have hjc2 : k - 1 ≤ j := by omega
    set p := j - (k - 1) with hp
    set t := p + 1 with ht
    set s := t + p + (if t < k then 1 else 0) with hs
    set v := (2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + l) with hv
    have hp_le : p ≤ k - 1 := by omega
    have hs_le : s ≤ 2 * k - 1 := by
      by_cases htk : t < k
      · have hif : (if t < k then (1 : ℕ) else 0) = 1 := by rw [if_pos htk]
        have h1 : t ≤ k - 1 := by omega
        omega
      · have hif : (if t < k then (1 : ℕ) else 0) = 0 := by rw [if_neg htk]
        have h1 : t ≤ k := by omega
        omega
    have hsa : s * d + l < (2 * k - 1) * d + r := by
      have h2 : s * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d hs_le
      omega
    have htn : 2 * t + 0 ≤ 2 * k := by omega
    refine ⟨v, karc_v_lt_n hk hd htn hsa, ?_⟩
    rw [kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (e := 0)
      (s := s) (c := l) hk1 hd (by omega) (by omega) hsa (by rw [← hv]; exact karc_v_lt_n hk hd htn hsa)]
    have hmem : kinZA k d r j l t s l := by
      refine ⟨by omega, hs_le, ?_⟩
      unfold kArms; rw [if_neg (by omega : ¬ j ≤ k - 2)]
      refine Or.inl ⟨rfl, by omega, by omega, ?_, ?_, hs_le⟩
      · intro hkt; rw [hs]; omega
      · intro htk; rw [hs]; split_ifs <;> omega
    rw [if_pos hmem]


/-! ## Own x-slots of the bottom cell (Lemma 5.3(iii), A side) -/

/-- Block-coordinate identity for bottom-A vertices. -/
theorem kZA_bot_repr {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kcellA k d r (2 * k - 1) j l =
      (2 * (k - 1) + 1) * ((2 * k - 1) * d + r) + (j * d + l) ∧
    kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r) =
      (2 * k + 0) * ((2 * k - 1) * d + r) + (j * d + l) ∧
    kcellA k d r (2 * k - 1) j l + (2 * k * d + r) =
      (2 * k + 0) * ((2 * k - 1) * d + r) + ((j + 1) * d + l) ∧
    kcellA k d r (2 * k - 1) j l + (2 * k * d + r) + ((2 * k - 1) * d + r) =
      (2 * k + 1) * ((2 * k - 1) * d + r) + ((j + 1) * d + l) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd := k_b_def k d r hk
  have h1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have h2 : 2 * k + 0 = 2 * k := by omega
  have hA := kcellA_bot_eq k d r j l
  have hJD : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have hk2 : (2 * k) * a = (2 * k - 1) * a + a := by
    rw [n_mul_pred_add (n := 2 * k) (m := a) (by omega)]
  have hk21 : (2 * k + 1) * a = (2 * k) * a + a := by rw [Nat.add_mul, Nat.one_mul]
  rw [hA, h1, h2, hb, hbd]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [hk2]
    ring
  · rw [hk2, hJD]
    ring
  · rw [hk21, hk2, hJD]
    ring

/-- Vertex bound: `(2k+2) a < n`. -/
theorem karc_2k2_a_lt_n {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    (2 * k + 2) * ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hb0 := k_cell_b_pos (k := k) (d := d) (r := r) hk1 hd
  have hab : a < b := by have := k_b_def k d r hk1; omega
  have h3 : (2 * k + 2) * a < (2 * k + 2) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have e : 4 * k * b = (2 * k + 2) * b + (2 * k - 2) * b := by
    rw [← Nat.add_mul]; congr 1; omega
  have hk2 : 2 ≤ 2 * k - 2 := by omega
  have hb1 : 1 ≤ b := by omega
  have hpos : 0 < (2 * k - 2) * b := Nat.mul_pos (by omega) (by omega)
  have hdb : d ≤ (2 * k - 2) * b := by
    have h1 : 1 * b ≤ (2 * k - 2) * b := Nat.mul_le_mul_right b (by omega)
    have h2 : b = a + d := k_b_def k d r hk1
    have h3 := k_cell_a_pos (k := k) (d := d) (r := r) hk1 hd
    omega
  omega

/-- `Z_A` at the four vertices of a bottom A cell. -/
theorem kZA_bot_vals {k d r j l : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kZA k d r j l (kcellA k d r (2 * k - 1) j l) =
      (if kinZA k d r j l (k - 1) j l then 1 else 0) ∧
    kZA k d r j l (kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) =
      (if kinZA k d r j l k j l then 1 else 0) ∧
    kZA k d r j l (kcellA k d r (2 * k - 1) j l + (2 * k * d + r)) =
      (if kinZA k d r j l k (j + 1) l then 1 else 0) ∧
    kZA k d r j l (kcellA k d r (2 * k - 1) j l + (2 * k * d + r) + ((2 * k - 1) * d + r)) =
      (if kinZA k d r j l k (j + 1) l then 1 else 0) := by
  have hk1 : 1 ≤ k := by omega
  have hR := kZA_bot_repr hk1 hd hr hj hl
  set a := (2 * k - 1) * d + r with ha
  set w := kcellA k d r (2 * k - 1) j l with hw
  have hsa : j * d + l < a := by
    have h1 : (j + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have ha' : a = (2 * k - 1) * d + r := ha
    omega
  have hsa1 : (j + 1) * d + l < a := by
    by_cases hje : j = 2 * k - 2
    · have he : (j + 1) * d + l = (2 * k - 1) * d + l := by
        rw [hje, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
      have ha' : a = (2 * k - 1) * d + r := ha
      omega
    · have h1 : (j + 1 + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      have ha' : a = (2 * k - 1) * d + r := ha
      omega
  have hwn : w < 4 * k * (2 * k * d + r) - d := kcellA_lt_n hk1 hd hr (by omega) (by omega) hj hl
  have hwvn : w + (2 * k * d + r) + a < 4 * k * (2 * k * d + r) - d := by
    have hlt : w + (2 * k * d + r) + a < (2 * k + 2) * a := by
      rw [hR.2.2.2]
      have hstep : (2 * k + 2) * a = (2 * k + 1) * a + a := by ring
      rw [hstep]
      omega
    exact hlt.trans (karc_2k2_a_lt_n hk hd)
  have hwbv : w + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d := by
    have hle : w + (2 * k * d + r) ≤ w + (2 * k * d + r) + a := Nat.le_add_right _ _
    exact lt_of_le_of_lt hle hwvn
  have hw1v : w + a < 4 * k * (2 * k * d + r) - d := by
    have hle : w + a ≤ w + (2 * k * d + r) + a := by
      have := Nat.le_add_left (w + a) (2 * k * d + r) -- not exact
      omega
    exact lt_of_le_of_lt hle hwvn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR.1, kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l)
      (t := k - 1) (e := 1) (s := j) (c := l) hk1 hd (by omega) (by omega) hsa
      (by rw [← hR.1]; exact hwn)]
  · rw [hR.2.1, kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l)
      (t := k) (e := 0) (s := j) (c := l) hk1 hd (by omega) (by omega) hsa
      (by rw [← hR.2.1]; exact hw1v)]
  · rw [hR.2.2.1, kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l)
      (t := k) (e := 0) (s := j + 1) (c := l) hk1 hd (by omega) (by omega) hsa1
      (by rw [← hR.2.2.1]; exact hwbv)]
  · rw [hR.2.2.2, kZA_eq_of_repr (k := k) (d := d) (r := r) (j := j) (l := l)
      (t := k) (e := 1) (s := j + 1) (c := l) hk1 hd (by omega) (by omega) hsa1
      (by rw [← hR.2.2.2]; exact hwvn)]

/-- Own x-slots of a bottom A cell do not cross `Z_A` (Lemma 5.3(iii)). -/
theorem karc_own_x_A {k d r j l : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kZA k d r j l (kcellA k d r (2 * k - 1) j l) =
        kZA k d r j l (kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) ∧
      kZA k d r j l (kcellA k d r (2 * k - 1) j l + (2 * k * d + r)) =
        kZA k d r j l (kcellA k d r (2 * k - 1) j l + (2 * k * d + r) + ((2 * k - 1) * d + r)) := by
  obtain ⟨h1, h2, h3, h4⟩ := kZA_bot_vals hk hd hr hmr hj hl
  rw [h1, h2, h3, h4]
  have hm0 : 0 < d - r := by omega
  have hjc : j ≤ k - 2 ∨ k - 1 ≤ j := by omega
  constructor
  · rcases hjc with hjc | hjc
    · have ha : kinZA k d r j l (k - 1) j l := by
        refine ⟨by omega, by omega, ?_⟩
        unfold kArms; rw [if_pos hjc]
        refine Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩
      have hb : kinZA k d r j l k j l := by
        refine ⟨by omega, by omega, ?_⟩
        unfold kArms; rw [if_pos hjc]
        refine Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩
      rw [if_pos ha, if_pos hb]
    · have ha : ¬ kinZA k d r j l (k - 1) j l := by
        rintro ⟨-, -, h⟩; unfold kArms at h; rw [if_neg (by omega : ¬ j ≤ k - 2)] at h
        rcases h with ⟨-, -, -, -, h4, -⟩ | ⟨hc, -, -, -⟩
        · have := h4 (by omega); omega
        · omega
      have hb : ¬ kinZA k d r j l k j l := by
        rintro ⟨-, -, h⟩; unfold kArms at h; rw [if_neg (by omega : ¬ j ≤ k - 2)] at h
        rcases h with ⟨-, -, -, h3, -, -⟩ | ⟨hc, -, -, -⟩
        · have := h3 (by omega); omega
        · omega
      rw [if_neg ha, if_neg hb]
  · rfl


end Leaper
