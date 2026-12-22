import Proofs.LehmerHomomesy_Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.WLOG

/-!
Orbit structure of Lehmer code rotation, coordinate uniformity lemmas
(Elder et al. 2024, Theorem 4.8 and Lemmas 4.9, 4.10, 4.12, 4.13),
classical length-2 homomesy, and the universal `k ≥ 4` obstruction at `n = k`.
-/

namespace LehmerHomomesy

/-- The universal period `lcm(1, ..., n)` is positive. -/
theorem orbitPeriod_pos (n : ℕ) : 0 < orbitPeriod n := by
  unfold orbitPeriod
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  rw [Finset.lcm_eq_zero_iff] at hzero
  obtain ⟨x, hx, hx0⟩ := hzero
  simp only [Finset.mem_Icc, id] at hx hx0
  omega

/-- Every integer `1 ≤ m ≤ n` divides `orbitPeriod n`. -/
theorem dvd_orbitPeriod {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) : m ∣ orbitPeriod n := by
  unfold orbitPeriod
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1, hmn⟩)

/-- `orbitPeriod` is monotone under divisibility. -/
theorem orbitPeriod_dvd_of_le {m n : ℕ} (h : m ≤ n) : orbitPeriod m ∣ orbitPeriod n := by
  unfold orbitPeriod
  rw [Finset.lcm_dvd_iff]
  intro x hx
  simp only [Finset.mem_Icc, id] at hx ⊢
  exact dvd_orbitPeriod hx.1 (le_trans hx.2 h)

/-- One step of the code rotation increments the `i`-th digit modulo `n - i`. -/
private theorem lehmerRotateCode_succ_apply {n : ℕ} (c : LehmerCode n) (i : Fin n) :
    ((lehmerRotateCode c) i).1 = ((c i).1 + 1) % (n - i.1) := by
  have h1 : lehmerRotateCode c i = finRotate (n - i.1) (c i) := rfl
  rw [h1]
  have hne : n - i.1 ≠ 0 := by have := i.2; omega
  haveI : NeZero (n - i.1) := ⟨hne⟩
  rw [finRotate_apply, Fin.val_add]
  by_cases h1lt : 1 < n - i.1
  · simp [Fin.val_one' (n := n - i.1), Nat.mod_eq_of_lt h1lt]
  · have heq : n - i.1 = 1 := by omega
    have hci : (c i).1 = 0 := by have := (c i).2; omega
    simp [heq, hci]

/-- The `k`-fold code rotation increments the `i`-th digit by `k` modulo `n - i`. -/
theorem lehmerRotateCode_pow_apply {n : ℕ} (k : ℕ) (c : LehmerCode n) (i : Fin n) :
    (((lehmerRotateCode ^ k) c) i).1 = ((c i).1 + k) % (n - i.1) := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (c i).2).symm
  | succ k ih =>
    have hstep : (lehmerRotateCode ^ (k + 1)) c = lehmerRotateCode ((lehmerRotateCode ^ k) c) := by
      rw [pow_succ']; rfl
    rw [hstep, lehmerRotateCode_succ_apply, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Conjugation: `lehmerRot ^ k` equals conjugation of `lehmerRotateCode ^ k`
by `lehmerEquiv n`, for every `k`. -/
theorem lehmerRot_pow_conj {n : ℕ} (k : ℕ) :
    (lehmerRot ^ k) =
      (lehmerEquiv n).trans ((lehmerRotateCode ^ k).trans (lehmerEquiv n).symm) := by
  induction k with
  | zero => ext σ; simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    ext σ
    simp [lehmerRot, Equiv.Perm.mul_apply]

/-- Digitwise `+k` description of `lehmerRot ^ k` on permutations. -/
theorem lehmerRot_pow_apply {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (lehmerCodeOf ((lehmerRot ^ k) σ) i).1 =
      ((lehmerCodeOf σ i).1 + k) % (n - i.1) := by
  have h1 : (lehmerRot ^ k) σ =
      (lehmerEquiv n).symm ((lehmerRotateCode ^ k) (lehmerEquiv n σ)) := by
    rw [lehmerRot_pow_conj]; rfl
  have h2 : lehmerCodeOf ((lehmerRot ^ k) σ) = (lehmerRotateCode ^ k) (lehmerCodeOf σ) := by
    rw [h1, ← lehmerEquiv_apply, Equiv.apply_symm_apply, lehmerEquiv_apply]
  rw [h2]
  exact lehmerRotateCode_pow_apply k (lehmerCodeOf σ) i

/-- `lehmerRot` raised to the universal period is the identity (Theorem 4.8). -/
theorem lehmerRot_pow_orbitPeriod {n : ℕ} : (lehmerRot (n := n)) ^ orbitPeriod n = 1 := by
  apply Equiv.ext
  intro σ
  apply (lehmerEquiv n).injective
  simp only [Equiv.Perm.one_apply, lehmerEquiv_apply]
  funext i
  apply Fin.ext
  rw [lehmerRot_pow_apply]
  obtain ⟨q, hq⟩ := dvd_orbitPeriod (n := n) (m := n - i.1) (by have := i.2; omega) (by omega)
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lehmerCodeOf σ i).2]

/-- If `(lehmerRot ^ k) σ = σ` with `0 < k`, then `(n - i) ∣ k` for every `i`. -/
theorem dvd_of_lehmerRot_pow_eq {n k : ℕ} (σ : Equiv.Perm (Fin n)) (_hk : 0 < k)
    (h : (lehmerRot ^ k) σ = σ) (i : Fin n) : (n - i.1) ∣ k := by
  have hdigit : ((lehmerCodeOf σ i).1 + k) % (n - i.1) = (lehmerCodeOf σ i).1 := by
    have h2 := lehmerRot_pow_apply k σ i
    rw [h] at h2
    exact h2.symm
  have hlt : (lehmerCodeOf σ i).1 < n - i.1 := (lehmerCodeOf σ i).2
  have hmod : ((lehmerCodeOf σ i).1 + k) % (n - i.1) = (lehmerCodeOf σ i).1 % (n - i.1) := by
    rw [hdigit, Nat.mod_eq_of_lt hlt]
  have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hmod.symm
  simpa [Nat.add_sub_cancel_left] using hd

/-- Minimality: `k ↦ (lehmerRot ^ k) σ` is injective on `range (orbitPeriod n)`. -/
private theorem orbit_injOn_range {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set.InjOn (fun k => (lehmerRot ^ k) σ) (Finset.range (orbitPeriod n)) := by
  have hlt_absurd : ∀ a b : ℕ, a < orbitPeriod n → b < orbitPeriod n → a < b →
      (lehmerRot ^ a) σ = (lehmerRot ^ b) σ → False := by
    intro a b _ha hb hlt hab
    have hfix : (lehmerRot ^ (b - a)) σ = σ := by
      have h1 : (lehmerRot ^ b) σ = (lehmerRot ^ a) ((lehmerRot ^ (b - a)) σ) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [h1] at hab
      exact (lehmerRot ^ a).injective hab.symm
    have hdvd : orbitPeriod n ∣ (b - a) := by
      unfold orbitPeriod
      rw [Finset.lcm_dvd_iff]
      intro v hv
      simp only [Finset.mem_Icc] at hv
      have hi : n - (⟨n - v, by omega⟩ : Fin n).1 = v := by simp; omega
      rw [← hi]
      exact dvd_of_lehmerRot_pow_eq σ (by omega) hfix ⟨n - v, by omega⟩
    have hle : orbitPeriod n ≤ b - a := Nat.le_of_dvd (by omega) hdvd
    omega
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hlt_absurd a b ha hb hlt hab
  · exact hlt_absurd b a hb ha hlt hab.symm

/-- Every orbit of Lehmer code rotation has cardinality `orbitPeriod n`
(Theorem 4.8 of Elder et al. 2024). -/
theorem orbitFinset_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (orbitFinset σ).card = orbitPeriod n := by
  unfold orbitFinset
  rw [Finset.card_image_of_injOn (orbit_injOn_range σ), Finset.card_range]

/-- Rewrite a sum over `orbitFinset σ` as a range sum over `0 ≤ k < orbitPeriod n`. -/
theorem sum_orbitFinset_eq_sum_range {n : ℕ} (f : Equiv.Perm (Fin n) → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ x ∈ orbitFinset σ, f x) =
      ∑ k ∈ Finset.range (orbitPeriod n), f ((lehmerRot ^ k) σ) := by
  unfold orbitFinset
  exact Finset.sum_image (orbit_injOn_range σ)

/-- Homomesy is equivalent to constant range-sum across all starting permutations. -/
theorem isHomomesicZ_iff_sum_eq {n : ℕ} (f : Equiv.Perm (Fin n) → ℤ) :
    IsHomomesicZ f ↔ ∀ σ τ : Equiv.Perm (Fin n),
      (∑ k ∈ Finset.range (orbitPeriod n), f ((lehmerRot ^ k) σ)) =
        ∑ k ∈ Finset.range (orbitPeriod n), f ((lehmerRot ^ k) τ) := by
  unfold IsHomomesicZ
  have hPpos : (orbitPeriod n : ℤ) ≠ 0 := by exact_mod_cast (orbitPeriod_pos n).ne'
  constructor
  · intro h σ τ
    have h1 := h σ τ
    rw [orbitFinset_card, orbitFinset_card, sum_orbitFinset_eq_sum_range,
      sum_orbitFinset_eq_sum_range] at h1
    exact mul_right_cancel₀ hPpos h1
  · intro h σ τ
    rw [orbitFinset_card, orbitFinset_card, sum_orbitFinset_eq_sum_range,
      sum_orbitFinset_eq_sum_range, h σ τ]

/-- Linearity properties of `IsHomomesicZ`. -/
theorem isHomomesicZ_const {n : ℕ} (c : ℤ) : IsHomomesicZ (fun _ : Equiv.Perm (Fin n) => c) := by
  rw [isHomomesicZ_iff_sum_eq]; intro _ _; rfl

theorem isHomomesicZ_add {n : ℕ} {f g : Equiv.Perm (Fin n) → ℤ}
    (hf : IsHomomesicZ f) (hg : IsHomomesicZ g) : IsHomomesicZ (fun σ => f σ + g σ) := by
  rw [isHomomesicZ_iff_sum_eq] at hf hg ⊢
  intro σ τ
  simp only [Finset.sum_add_distrib, hf σ τ, hg σ τ]

theorem isHomomesicZ_sub {n : ℕ} {f g : Equiv.Perm (Fin n) → ℤ}
    (hf : IsHomomesicZ f) (hg : IsHomomesicZ g) : IsHomomesicZ (fun σ => f σ - g σ) := by
  rw [isHomomesicZ_iff_sum_eq] at hf hg ⊢
  intro σ τ
  simp only [Finset.sum_sub_distrib, hf σ τ, hg σ τ]

theorem isHomomesicZ_smul {n : ℕ} {f : Equiv.Perm (Fin n) → ℤ}
    (hf : IsHomomesicZ f) (c : ℤ) : IsHomomesicZ (fun σ => c * f σ) := by
  rw [isHomomesicZ_iff_sum_eq] at hf ⊢
  intro σ τ
  simp only [← Finset.mul_sum, hf σ τ]

theorem isHomomesicZ_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Equiv.Perm (Fin n) → ℤ) (hF : ∀ i ∈ s, IsHomomesicZ (F i)) :
    IsHomomesicZ (fun σ => ∑ i ∈ s, F i σ) := by
  rw [isHomomesicZ_iff_sum_eq]
  intro σ τ
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (orbitPeriod n))]
  apply Finset.sum_congr rfl
  intro i hi
  exact (isHomomesicZ_iff_sum_eq (F i)).mp (hF i hi) σ τ

theorem isHomomesicZ_congr {n : ℕ} {f g : Equiv.Perm (Fin n) → ℤ}
    (h : ∀ σ, f σ = g σ) (hf : IsHomomesicZ f) : IsHomomesicZ g := by
  have hfg : f = g := funext h
  rwa [← hfg]

/-- Summing a `d`-periodic function over `range P` when `d ∣ P`. -/
theorem sum_range_mod_eq {P d : ℕ} (hd : d ∣ P) (hd0 : 0 < d) (g : ℕ → ℤ) :
    (∑ k ∈ Finset.range P, g (k % d)) =
      ((P / d : ℕ) : ℤ) * ∑ r ∈ Finset.range d, g r := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left q hd0]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have htail : (∑ x ∈ Finset.range d, g ((d * q + x) % d)) = ∑ r ∈ Finset.range d, g r := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    rw [htail]
    push_cast
    ring

/-- Shifting modulo `d` permutes `range d`. -/
theorem sum_range_add_mod {d : ℕ} (hd0 : 0 < d) (a : ℕ) (g : ℕ → ℤ) :
    (∑ r ∈ Finset.range d, g ((a + r) % d)) = ∑ r ∈ Finset.range d, g r := by
  apply Finset.sum_bij (fun r _ => (a + r) % d)
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd0)
  · intro r₁ hr₁ r₂ hr₂ h
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    have hmod : (a + r₁) ≡ (a + r₂) [MOD d] := h
    have hsub := Nat.ModEq.add_left_cancel' a hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsub
  · intro y hy
    have hy' := Finset.mem_range.mp hy
    let r := (y + d - a % d) % d
    refine ⟨r, Finset.mem_range.mpr (Nat.mod_lt _ hd0), ?_⟩
    have hlt : a % d < d := Nat.mod_lt _ hd0
    have h1 : (a + r) % d = (a % d + (y + d - a % d)) % d := by
      dsimp only [r]
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have h2 : a % d + (y + d - a % d) = y + d := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
  · intro r _; rfl

/-- Single-coordinate uniformity (Lemma 4.9 of Elder et al. 2024): over one orbit,
`L_i` takes every value in `{0, ..., n - i - 1}` equally often. -/
theorem sum_digit_fn_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (g : ℕ → ℤ) :
    (∑ k ∈ Finset.range (orbitPeriod n), g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1) =
      ((orbitPeriod n / (n - i.1) : ℕ) : ℤ) * ∑ a ∈ Finset.range (n - i.1), g a := by
  have hMpos : 0 < n - i.1 := by have := i.2; omega
  have hdvd : (n - i.1) ∣ orbitPeriod n := dvd_orbitPeriod (by omega) (by omega)
  have hrew : ∀ k : ℕ,
      g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1 = g (((lehmerCodeOf σ i).1 + k % (n - i.1)) % (n - i.1)) := by
    intro k
    rw [lehmerRot_pow_apply, Nat.add_mod_mod]
  rw [Finset.sum_congr rfl (fun k _ => hrew k),
    sum_range_mod_eq hdvd hMpos (fun r => g (((lehmerCodeOf σ i).1 + r) % (n - i.1))),
    sum_range_add_mod hMpos]

theorem isHomomesicZ_digit_fn {n : ℕ} (i : Fin n) (g : ℕ → ℤ) :
    IsHomomesicZ (fun σ => g (lehmerCodeOf σ i).1) := by
  rw [isHomomesicZ_iff_sum_eq]
  intro σ τ
  rw [sum_digit_fn_eq σ i g, sum_digit_fn_eq τ i g]

theorem digit_homomesic {n : ℕ} (i : Fin n) :
    IsHomomesicZ (fun σ => ((lehmerCodeOf σ i).1 : ℤ)) :=
  isHomomesicZ_digit_fn i (fun a => (a : ℤ))

/-- Adjacent-pair uniformity (Lemma 4.10 of Elder et al. 2024): because `M` and
`M - 1` are coprime, `(L_i, L_{i+1})` visits all `M * (M - 1)` pairs equally often. -/
theorem sum_adj_pair_fn_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i.1 + 1 < n)
    (g : ℕ → ℕ → ℤ) :
    (∑ k ∈ Finset.range (orbitPeriod n),
        g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1
          (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 1, hi⟩).1) =
      ((orbitPeriod n / ((n - i.1) * (n - i.1 - 1)) : ℕ) : ℤ) *
        ∑ a ∈ Finset.range (n - i.1), ∑ b ∈ Finset.range (n - i.1 - 1), g a b := by
  set M := n - i.1
  set N := n - i.1 - 1
  have hMpos : 0 < M := by have := i.2; omega
  have hNpos : 0 < N := by omega
  have hMNpos : 0 < M * N := Nat.mul_pos hMpos hNpos
  have hCop : Nat.Coprime M N := by
    have hM : M = N + 1 := by omega
    rw [hM, Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right N
  have hdvd : M * N ∣ orbitPeriod n :=
    hCop.mul_dvd_of_dvd_of_dvd (dvd_orbitPeriod (by omega) (by omega))
      (dvd_orbitPeriod (by omega) (by omega))
  set a0 := (lehmerCodeOf σ i).1
  set b0 := (lehmerCodeOf σ ⟨i.1 + 1, hi⟩).1
  have hrew : ∀ k : ℕ,
      g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1
        (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 1, hi⟩).1 =
      g ((a0 + k % (M * N)) % M) ((b0 + k % (M * N)) % N) := by
    intro k
    rw [lehmerRot_pow_apply, lehmerRot_pow_apply]
    have hN' : n - (i.1 + 1) = N := by omega
    change g ((a0 + k) % M) ((b0 + k) % (n - (i.1 + 1))) = _
    rw [hN']
    have h1 : (a0 + k) % M = (a0 + k % (M * N)) % M := by
      rw [Nat.add_mod, Nat.add_mod a0 (k % (M * N)), Nat.mod_mod_of_dvd _ (dvd_mul_right M N)]
    have h2 : (b0 + k) % N = (b0 + k % (M * N)) % N := by
      rw [Nat.add_mod, Nat.add_mod b0 (k % (M * N)), Nat.mod_mod_of_dvd _ (dvd_mul_left N M)]
    rw [h1, h2]
  rw [Finset.sum_congr rfl (fun k _ => hrew k),
    sum_range_mod_eq hdvd hMNpos (fun r => g ((a0 + r) % M) ((b0 + r) % N))]
  congr 1
  rw [← Finset.sum_product']
  let φ : ℕ → ℕ × ℕ := fun r => ((a0 + r) % M, (b0 + r) % N)
  have hmaps : ∀ r ∈ Finset.range (M * N), φ r ∈ Finset.range M ×ˢ Finset.range N := by
    intro r _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hMpos),
      Finset.mem_range.mpr (Nat.mod_lt _ hNpos)⟩
  have hinj : Set.InjOn φ (Finset.range (M * N)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    have hfst : (a0 + r₁) % M = (a0 + r₂) % M := congrArg Prod.fst heq
    have hsnd : (b0 + r₁) % N = (b0 + r₂) % N := congrArg Prod.snd heq
    have hrM : r₁ ≡ r₂ [MOD M] := Nat.ModEq.add_left_cancel' a0 hfst
    have hrN : r₁ ≡ r₂ [MOD N] := Nat.ModEq.add_left_cancel' b0 hsnd
    have hrMN : r₁ ≡ r₂ [MOD M * N] := (Nat.modEq_and_modEq_iff_modEq_mul hCop).mp ⟨hrM, hrN⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hrMN
  have himg : (Finset.range (M * N)).image φ = Finset.range M ×ˢ Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      exact hmaps r hr
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_product,
        Finset.card_range, Finset.card_range]
  rw [← himg, Finset.sum_image hinj]

theorem isHomomesicZ_adj_pair_fn {n : ℕ} (i : Fin n) (hi : i.1 + 1 < n) (g : ℕ → ℕ → ℤ) :
    IsHomomesicZ (fun σ => g (lehmerCodeOf σ i).1 (lehmerCodeOf σ ⟨i.1 + 1, hi⟩).1) := by
  rw [isHomomesicZ_iff_sum_eq]
  intro σ τ
  rw [sum_adj_pair_fn_eq σ i hi g, sum_adj_pair_fn_eq τ i hi g]

/-- Three-coordinate uniformity for odd `M = n - i - 2` (Lemmas 4.10 & 4.12):
when `M` is odd, `M + 2`, `M + 1`, `M` are pairwise coprime, so `(L_i, L_{i+1}, L_{i+2})`
visits all `(M + 2)(M + 1)M` triples equally often. -/
theorem sum_consec_triple_odd_fn_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi2 : i.1 + 2 < n) (hodd : Odd (n - i.1 - 2)) (g : ℕ → ℕ → ℕ → ℤ) :
    (∑ k ∈ Finset.range (orbitPeriod n),
        g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1
          (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 1, by omega⟩).1
          (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 2, hi2⟩).1) =
      ((orbitPeriod n / ((n - i.1) * (n - i.1 - 1) * (n - i.1 - 2)) : ℕ) : ℤ) *
        ∑ a ∈ Finset.range (n - i.1),
          ∑ b ∈ Finset.range (n - i.1 - 1),
            ∑ c ∈ Finset.range (n - i.1 - 2), g a b c := by
  set M := n - i.1 - 2
  have hMpos : 0 < M := by omega
  have hM1 : n - i.1 - 1 = M + 1 := by omega
  have hM2 : n - i.1 = M + 2 := by omega
  have hM1' : n - (i.1 + 1) = M + 1 := by omega
  have hM2' : n - (i.1 + 2) = M := by omega
  have hCop12 : Nat.Coprime (M + 2) (M + 1) := by
    have h : M + 2 = (M + 1) + 1 := by omega
    rw [h, Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right (M + 1)
  have hCop20 : Nat.Coprime (M + 2) M := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr hodd
  have hCop10 : Nat.Coprime (M + 1) M := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right M
  have hCopProd : Nat.Coprime ((M + 2) * (M + 1)) M := hCop20.mul_left hCop10
  set D := (M + 2) * (M + 1) * M
  have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hMpos
  have hdvd : D ∣ orbitPeriod n :=
    hCopProd.mul_dvd_of_dvd_of_dvd
      (hCop12.mul_dvd_of_dvd_of_dvd (dvd_orbitPeriod (by omega) (by omega))
        (dvd_orbitPeriod (by omega) (by omega)))
      (dvd_orbitPeriod (by omega) (by omega))
  set a0 := (lehmerCodeOf σ i).1
  set b0 := (lehmerCodeOf σ ⟨i.1 + 1, by omega⟩).1
  set c0 := (lehmerCodeOf σ ⟨i.1 + 2, hi2⟩).1
  have hrew : ∀ k : ℕ,
      g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1
        (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 1, by omega⟩).1
        (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 2, hi2⟩).1 =
      g ((a0 + k % D) % (M + 2)) ((b0 + k % D) % (M + 1)) ((c0 + k % D) % M) := by
    intro k
    rw [lehmerRot_pow_apply, lehmerRot_pow_apply, lehmerRot_pow_apply]
    change g ((a0 + k) % (n - i.1)) ((b0 + k) % (n - (i.1 + 1))) ((c0 + k) % (n - (i.1 + 2))) = _
    rw [hM2, hM1', hM2']
    have hd1 : (M + 2) ∣ D := dvd_trans (dvd_mul_right (M + 2) (M + 1)) (dvd_mul_right _ M)
    have hd2 : (M + 1) ∣ D := dvd_trans (dvd_mul_left (M + 1) (M + 2)) (dvd_mul_right _ M)
    have hd3 : M ∣ D := dvd_mul_left M _
    have h1 : (a0 + k) % (M + 2) = (a0 + k % D) % (M + 2) := by
      rw [Nat.add_mod, Nat.add_mod a0 (k % D), Nat.mod_mod_of_dvd _ hd1]
    have h2 : (b0 + k) % (M + 1) = (b0 + k % D) % (M + 1) := by
      rw [Nat.add_mod, Nat.add_mod b0 (k % D), Nat.mod_mod_of_dvd _ hd2]
    have h3 : (c0 + k) % M = (c0 + k % D) % M := by
      rw [Nat.add_mod, Nat.add_mod c0 (k % D), Nat.mod_mod_of_dvd _ hd3]
    rw [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun k _ => hrew k),
    sum_range_mod_eq hdvd hDpos (fun r => g ((a0 + r) % (M + 2)) ((b0 + r) % (M + 1)) ((c0 + r) % M)),
    hM1, hM2]
  congr 1
  let S := (Finset.range (M + 2) ×ˢ Finset.range (M + 1)) ×ˢ Finset.range M
  let φ : ℕ → (ℕ × ℕ) × ℕ := fun r => (((a0 + r) % (M + 2), (b0 + r) % (M + 1)), (c0 + r) % M)
  have hmaps : ∀ r ∈ Finset.range D, φ r ∈ S := by
    intro r _
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
       Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩,
      Finset.mem_range.mpr (Nat.mod_lt _ hMpos)⟩
  have hinj : Set.InjOn φ (Finset.range D) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    have ha : (a0 + r₁) % (M + 2) = (a0 + r₂) % (M + 2) := congrArg (fun x => x.1.1) heq
    have hb : (b0 + r₁) % (M + 1) = (b0 + r₂) % (M + 1) := congrArg (fun x => x.1.2) heq
    have hc : (c0 + r₁) % M = (c0 + r₂) % M := congrArg Prod.snd heq
    have hr12 : r₁ ≡ r₂ [MOD (M + 2) * (M + 1)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hCop12).mp
        ⟨Nat.ModEq.add_left_cancel' a0 ha, Nat.ModEq.add_left_cancel' b0 hb⟩
    have hrD : r₁ ≡ r₂ [MOD D] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hCopProd).mp ⟨hr12, Nat.ModEq.add_left_cancel' c0 hc⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hrD
  have himg : (Finset.range D).image φ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      exact hmaps r hr
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      simp [S, D]
  have hsumS : (∑ p ∈ S, g p.1.1 p.1.2 p.2) =
      ∑ a ∈ Finset.range (M + 2), ∑ b ∈ Finset.range (M + 1), ∑ c ∈ Finset.range M, g a b c := by
    dsimp only [S]
    rw [Finset.sum_product, Finset.sum_product]
  rw [← hsumS, ← himg, Finset.sum_image hinj]

theorem isHomomesicZ_consec_triple_odd_fn {n : ℕ} (i : Fin n) (hi2 : i.1 + 2 < n)
    (hodd : Odd (n - i.1 - 2)) (g : ℕ → ℕ → ℕ → ℤ) :
    IsHomomesicZ (fun σ => g (lehmerCodeOf σ i).1
      (lehmerCodeOf σ ⟨i.1 + 1, by omega⟩).1 (lehmerCodeOf σ ⟨i.1 + 2, hi2⟩).1) := by
  rw [isHomomesicZ_iff_sum_eq]
  intro σ τ
  rw [sum_consec_triple_odd_fn_eq σ i hi2 hodd g, sum_consec_triple_odd_fn_eq τ i hi2 hodd g]

/-- Parity invariant (Lemma 4.12): when `M = n - i - 2` is even, `(L_i + L_{i+2}) % 2`
is constant along every Lehmer-rotation orbit. -/
theorem parity_add_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi2 : i.1 + 2 < n) (heven : Even (n - i.1 - 2)) (k : ℕ) :
    ((lehmerCodeOf ((lehmerRot ^ k) σ) i).1 +
      (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 2, hi2⟩).1) % 2 =
      ((lehmerCodeOf σ i).1 + (lehmerCodeOf σ ⟨i.1 + 2, hi2⟩).1) % 2 := by
  obtain ⟨q, hq⟩ := heven
  set a0 := (lehmerCodeOf σ i).1
  set c0 := (lehmerCodeOf σ ⟨i.1 + 2, hi2⟩).1
  rw [lehmerRot_pow_apply, lehmerRot_pow_apply]
  have h1 : n - i.1 = 2 * (q + 1) := by omega
  have h2 : n - (i.1 + 2) = 2 * q := by omega
  change ((a0 + k) % (n - i.1) + (c0 + k) % (n - (i.1 + 2))) % 2 = (a0 + c0) % 2
  rw [h1, h2]
  have hm1 : (a0 + k) % (2 * (q + 1)) % 2 =
      (a0 + k) % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (q + 1))
  have hm2 : (c0 + k) % (2 * q) % 2 =
      (c0 + k) % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)
  rw [Nat.add_mod, hm1, hm2, ← Nat.add_mod]
  omega

/-- Helper: for even `M = 2q`, the number of `c < 2q` with `(a + c) % 2 = r` (`r < 2`) is `q`. -/
private lemma card_parity_filter (q a r : ℕ) (hr : r < 2) :
    ((Finset.range (2 * q)).filter fun c => (a + c) % 2 = r).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.range (2 * (q + 1)) =
        insert (2 * q + 1) (insert (2 * q) (Finset.range (2 * q))) := by
      rw [Nat.mul_succ, Finset.range_add_one, Finset.range_add_one]
    rw [hsplit, Finset.filter_insert, Finset.filter_insert]
    have hnot1 : (2 * q) ∉ (Finset.range (2 * q)).filter (fun c => (a + c) % 2 = r) := by
      simp
    have hnot2 : (2 * q + 1) ∉ (Finset.range (2 * q)).filter (fun c => (a + c) % 2 = r) := by
      simp
    have hne : (2 * q + 1) ≠ 2 * q := by omega
    by_cases h0 : (a + 2 * q) % 2 = r
    · have h1 : ¬ ((a + (2 * q + 1)) % 2 = r) := by omega
      rw [if_pos h0, if_neg h1, Finset.card_insert_of_notMem hnot1, ih]
    · have h1 : (a + (2 * q + 1)) % 2 = r := by omega
      rw [if_neg h0, if_pos h1, Finset.card_insert_of_notMem hnot2, ih]

/-- Three-coordinate distribution for even `M = n - i - 2` (Lemma 4.13): over one
orbit, `(L_i, L_{i+1}, L_{i+2})` visits every parity-matching triple
`(a + c) % 2 = (L_i(σ) + L_{i+2}(σ)) % 2` equally often. -/
theorem sum_consec_triple_even_fn_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi2 : i.1 + 2 < n) (heven : Even (n - i.1 - 2)) (g : ℕ → ℕ → ℕ → ℤ) :
    (∑ k ∈ Finset.range (orbitPeriod n),
        g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1
          (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 1, by omega⟩).1
          (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 2, hi2⟩).1) =
      ((orbitPeriod n / ((n - i.1) * (n - i.1 - 1) * ((n - i.1 - 2) / 2)) : ℕ) : ℤ) *
        ∑ a ∈ Finset.range (n - i.1),
          ∑ b ∈ Finset.range (n - i.1 - 1),
            ∑ c ∈ (Finset.range (n - i.1 - 2)).filter (fun c =>
              (a + c) % 2 = ((lehmerCodeOf σ i).1 + (lehmerCodeOf σ ⟨i.1 + 2, hi2⟩).1) % 2),
              g a b c := by
  set M := n - i.1 - 2
  obtain ⟨q, hq⟩ := heven
  have hM2q : M = 2 * q := by omega
  have hqpos : 0 < q := by omega
  have hMdiv : M / 2 = q := by omega
  have hM1 : n - i.1 - 1 = M + 1 := by omega
  have hM2 : n - i.1 = M + 2 := by omega
  have hM1' : n - (i.1 + 1) = M + 1 := by omega
  have hM2' : n - (i.1 + 2) = M := by omega
  have hCop12 : Nat.Coprime (M + 2) (M + 1) := by
    have h : M + 2 = (M + 1) + 1 := by omega
    rw [h, Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right (M + 1)
  have hCop1q : Nat.Coprime (M + 1) q := by
    have h1 : Nat.Coprime (2 * q + 1) q := by
      rw [Nat.coprime_comm, Nat.coprime_mul_right_add_right]
      exact Nat.coprime_one_right q
    rwa [← hM2q] at h1
  have hCop2q : Nat.Coprime (q + 1) q := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right q
  set D := (M + 2) * (M + 1) * q
  have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hqpos
  have hdvd_M2q : (M + 2) * q ∣ orbitPeriod n := by
    have hM2_eq : M + 2 = 2 * (q + 1) := by omega
    have hd1 : (2 * (q + 1)) ∣ orbitPeriod n := by
      rw [← hM2_eq]; exact dvd_orbitPeriod (by omega) (by omega)
    have hd2 : (2 * q) ∣ orbitPeriod n := by
      rw [← hM2q]; exact dvd_orbitPeriod (by omega) (by omega)
    have hq_dvd : q ∣ orbitPeriod n := dvd_trans (dvd_mul_left q 2) hd2
    have hq1_dvd : (q + 1) ∣ orbitPeriod n := dvd_trans (dvd_mul_left (q + 1) 2) hd1
    have h2_dvd : 2 ∣ orbitPeriod n := dvd_trans (dvd_mul_right 2 q) hd2
    -- `2 * (q + 1) * q = lcm(2*(q+1), 2*q)` divides `orbitPeriod n`.
    have hlcm : Nat.lcm (2 * (q + 1)) (2 * q) = (M + 2) * q := by
      have h1 : Nat.lcm (2 * (q + 1)) (2 * q) ∣ (M + 2) * q :=
        Nat.lcm_dvd ⟨q, by rw [hM2_eq]⟩ ⟨q + 1, by rw [hM2_eq]; ring⟩
      have h2 : (M + 2) * q ∣ Nat.lcm (2 * (q + 1)) (2 * q) := by
        have ha : (2 * (q + 1)) ∣ Nat.lcm (2 * (q + 1)) (2 * q) := Nat.dvd_lcm_left _ _
        have hb : (2 * q) ∣ Nat.lcm (2 * (q + 1)) (2 * q) := Nat.dvd_lcm_right _ _
        obtain ⟨k, hk⟩ := ha
        have hq_dvd_k : q ∣ k := by
          have hb' : 2 * q ∣ 2 * ((q + 1) * k) := by
            rw [← mul_assoc]; exact hk ▸ hb
          have hq' : q ∣ (q + 1) * k := (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp hb'
          exact hCop2q.symm.dvd_of_dvd_mul_left hq'
        obtain ⟨t, ht⟩ := hq_dvd_k
        refine ⟨t, ?_⟩
        rw [hk, ht, hM2_eq]
        ring
      exact Nat.dvd_antisymm h1 h2
    rw [← hlcm]
    exact Nat.lcm_dvd hd1 hd2
  have hCopD : Nat.Coprime ((M + 2) * q) (M + 1) :=
    hCop12.mul_left hCop1q.symm
  have hdvd : D ∣ orbitPeriod n := by
    have hD_eq : D = ((M + 2) * q) * (M + 1) := by ring
    rw [hD_eq]
    exact hCopD.mul_dvd_of_dvd_of_dvd hdvd_M2q (dvd_orbitPeriod (by omega) (by omega))
  set a0 := (lehmerCodeOf σ i).1
  set b0 := (lehmerCodeOf σ ⟨i.1 + 1, by omega⟩).1
  set c0 := (lehmerCodeOf σ ⟨i.1 + 2, hi2⟩).1
  set r0 := (a0 + c0) % 2
  have hrew : ∀ k : ℕ,
      g (lehmerCodeOf ((lehmerRot ^ k) σ) i).1
        (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 1, by omega⟩).1
        (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨i.1 + 2, hi2⟩).1 =
      g ((a0 + k % D) % (M + 2)) ((b0 + k % D) % (M + 1)) ((c0 + k % D) % M) := by
    intro k
    rw [lehmerRot_pow_apply, lehmerRot_pow_apply, lehmerRot_pow_apply]
    change g ((a0 + k) % (n - i.1)) ((b0 + k) % (n - (i.1 + 1))) ((c0 + k) % (n - (i.1 + 2))) = _
    rw [hM2, hM1', hM2']
    have hd1 : (M + 2) ∣ D := dvd_trans (dvd_mul_right (M + 2) (M + 1)) (dvd_mul_right _ q)
    have hd2 : (M + 1) ∣ D := dvd_trans (dvd_mul_left (M + 1) (M + 2)) (dvd_mul_right _ q)
    have hd3 : M ∣ D := by
      refine ⟨(q + 1) * (M + 1), ?_⟩
      dsimp only [D]
      have hM2_eq : M + 2 = 2 * (q + 1) := by omega
      rw [hM2_eq, hM2q]
      ring
    have h1 : (a0 + k) % (M + 2) = (a0 + k % D) % (M + 2) := by
      rw [Nat.add_mod, Nat.add_mod a0 (k % D), Nat.mod_mod_of_dvd _ hd1]
    have h2 : (b0 + k) % (M + 1) = (b0 + k % D) % (M + 1) := by
      rw [Nat.add_mod, Nat.add_mod b0 (k % D), Nat.mod_mod_of_dvd _ hd2]
    have h3 : (c0 + k) % M = (c0 + k % D) % M := by
      rw [Nat.add_mod, Nat.add_mod c0 (k % D), Nat.mod_mod_of_dvd _ hd3]
    rw [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun k _ => hrew k),
    sum_range_mod_eq hdvd hDpos (fun r => g ((a0 + r) % (M + 2)) ((b0 + r) % (M + 1)) ((c0 + r) % M)),
    hM1, hM2, hMdiv]
  congr 1
  let S := ((Finset.range (M + 2) ×ˢ Finset.range (M + 1)) ×ˢ Finset.range M).filter
    (fun p => (p.1.1 + p.2) % 2 = r0)
  let φ : ℕ → (ℕ × ℕ) × ℕ := fun r => (((a0 + r) % (M + 2), (b0 + r) % (M + 1)), (c0 + r) % M)
  have hmaps : ∀ r ∈ Finset.range D, φ r ∈ S := by
    intro r _
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, φ]
    refine ⟨⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩, Nat.mod_lt _ (by omega)⟩, ?_⟩
    have hm1 : (a0 + r) % (M + 2) % 2 = (a0 + r) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨q + 1, by omega⟩
    have hm2 : (c0 + r) % M % 2 = (c0 + r) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨q, by omega⟩
    rw [Nat.add_mod, hm1, hm2, ← Nat.add_mod]
    dsimp only [r0]
    omega
  have hinj : Set.InjOn φ (Finset.range D) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
    · exact (this hr₂ hr₁ heq.symm h2 h1 (by omega)).symm
    have ha : (a0 + r₁) % (M + 2) = (a0 + r₂) % (M + 2) := congrArg (fun x => x.1.1) heq
    have hb : (b0 + r₁) % (M + 1) = (b0 + r₂) % (M + 1) := congrArg (fun x => x.1.2) heq
    have hc : (c0 + r₁) % M = (c0 + r₂) % M := congrArg Prod.snd heq
    have hd_M2 : (M + 2) ∣ (r₂ - r₁) :=
      (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.add_left_cancel' a0 ha)
    have hd_M1 : (M + 1) ∣ (r₂ - r₁) :=
      (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.add_left_cancel' b0 hb)
    have hd_M : M ∣ (r₂ - r₁) :=
      (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.add_left_cancel' c0 hc)
    have hlcm : Nat.lcm (M + 2) M = (M + 2) * q := by
      have hM2_eq : M + 2 = 2 * (q + 1) := by omega
      have h1 : Nat.lcm (M + 2) M ∣ (M + 2) * q :=
        Nat.lcm_dvd ⟨q, rfl⟩ ⟨q + 1, by rw [hM2_eq, hM2q]; ring⟩
      have h2 : (M + 2) * q ∣ Nat.lcm (M + 2) M := by
        have ha : (M + 2) ∣ Nat.lcm (M + 2) M := Nat.dvd_lcm_left _ _
        have hb : M ∣ Nat.lcm (M + 2) M := Nat.dvd_lcm_right _ _
        obtain ⟨k, hk⟩ := ha
        have hq_dvd_k : q ∣ k := by
          have hb' : 2 * q ∣ 2 * ((q + 1) * k) := by
            have : (M + 2) * k = 2 * ((q + 1) * k) := by rw [hM2_eq]; ring
            rw [← this, ← hk, ← hM2q]; exact hb
          have hq' : q ∣ (q + 1) * k := (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp hb'
          exact hCop2q.symm.dvd_of_dvd_mul_left hq'
        obtain ⟨t, ht⟩ := hq_dvd_k
        refine ⟨t, ?_⟩
        rw [hk, ht]
        ring
      exact Nat.dvd_antisymm h1 h2
    have hd_M2q : (M + 2) * q ∣ (r₂ - r₁) := by
      rw [← hlcm]; exact Nat.lcm_dvd hd_M2 hd_M
    have hd_D : D ∣ (r₂ - r₁) := by
      have hD_eq : D = ((M + 2) * q) * (M + 1) := by ring
      rw [hD_eq]
      exact hCopD.mul_dvd_of_dvd_of_dvd hd_M2q hd_M1
    by_contra hne
    have hleD := Nat.le_of_dvd (by omega) hd_D
    omega
  have hcardS : S.card = D := by
    have hsum1 : S.card = ∑ a ∈ Finset.range (M + 2), ∑ b ∈ Finset.range (M + 1),
        ((Finset.range M).filter fun c => (a + c) % 2 = r0).card := by
      dsimp only [S]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum1]
    have hinner : ∀ a ∈ Finset.range (M + 2), ∀ b ∈ Finset.range (M + 1),
        ((Finset.range M).filter fun c => (a + c) % 2 = r0).card = q := by
      intro a _ b _
      rw [hM2q]
      exact card_parity_filter q a r0 (Nat.mod_lt _ (by omega))
    calc ∑ a ∈ Finset.range (M + 2), ∑ b ∈ Finset.range (M + 1),
          ((Finset.range M).filter fun c => (a + c) % 2 = r0).card
        = ∑ a ∈ Finset.range (M + 2), ∑ _b ∈ Finset.range (M + 1), q := by
          apply Finset.sum_congr rfl; intro a ha
          exact Finset.sum_congr rfl (fun b hb => hinner a ha b hb)
      _ = D := by simp [D, mul_comm, mul_left_comm]
  have himg : (Finset.range D).image φ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      exact hmaps r hr
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcardS]
  have hsumS : (∑ p ∈ S, g p.1.1 p.1.2 p.2) =
      ∑ a ∈ Finset.range (M + 2), ∑ b ∈ Finset.range (M + 1),
        ∑ c ∈ (Finset.range M).filter (fun c => (a + c) % 2 = r0), g a b c := by
    dsimp only [S]
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_filter]
  rw [← hsumS, ← himg, Finset.sum_image hinj]

/-- Inversions equal the sum of Lehmer code digits (Proposition 4.3 / 4.14). -/
theorem inv_eq_sum_lehmerCode {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ((lehmerCodeOf σ i).1 : ℤ)) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ j < σ i then (1 : ℤ) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  change (((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ σ j < σ i).card : ℤ) = _
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

/-- Classical length-2 patterns are homomesic (Proposition 4.14 of Elder et al. 2024). -/
theorem classical2_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 2)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  have h21 : ∀ σ : Equiv.Perm (Fin n),
      (occClassical (Equiv.swap (0 : Fin 2) 1) σ : ℤ) =
        ∑ i : Fin n, ((lehmerCodeOf σ i).1 : ℤ) := by
    intro σ
    rw [inv_eq_sum_lehmerCode, ← Finset.sum_product']
    unfold occClassical occGen
    have hcard : ((Finset.univ : Finset (Fin 2 → Fin n)).filter
          (isOccGen (Equiv.swap (0 : Fin 2) 1) (fun _ => false) σ)).card =
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
      apply Finset.card_bij (fun idx _ => (idx 0, idx 1))
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen] at hidx ⊢
        refine ⟨hidx.1 (by decide : (0 : Fin 2) < 1), ?_⟩
        have hcmp := hidx.2.2 1 0
        have hsw : Equiv.swap (0 : Fin 2) 1 1 < Equiv.swap (0 : Fin 2) 1 0 := by decide
        exact hcmp.mpr hsw
      · intro a _ b _ hab
        funext x
        fin_cases x
        · exact congrArg Prod.fst hab
        · exact congrArg Prod.snd hab
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨fun x => if x = 0 then p.1 else p.2, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen]
        refine ⟨?_, fun _ hi => Bool.noConfusion hi, ?_⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all
        · intro a b
          fin_cases a <;> fin_cases b <;> simp [hp.2, lt_asymm hp.2]
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> rfl
  have h12_add_21 : ∀ σ : Equiv.Perm (Fin n),
      (occClassical (1 : Equiv.Perm (Fin 2)) σ : ℤ) +
        (occClassical (Equiv.swap (0 : Fin 2) 1) σ : ℤ) =
        (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card : ℤ) := by
    intro σ
    have h12 : (occClassical (1 : Equiv.Perm (Fin 2)) σ : ℤ) =
        (((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p => p.1 < p.2 ∧ σ p.1 < σ p.2).card : ℤ) := by
      congr 1
      unfold occClassical occGen
      apply Finset.card_bij (fun idx _ => (idx 0, idx 1))
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen] at hidx ⊢
        exact ⟨hidx.1 (by decide : (0 : Fin 2) < 1),
          (hidx.2.2 0 1).mpr (by decide : (1 : Equiv.Perm (Fin 2)) 0 < (1 : Equiv.Perm (Fin 2)) 1)⟩
      · intro a _ b _ hab
        funext x
        fin_cases x
        · exact congrArg Prod.fst hab
        · exact congrArg Prod.snd hab
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨fun x => if x = 0 then p.1 else p.2, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen]
        refine ⟨?_, fun _ hi => Bool.noConfusion hi, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        · intro a b; fin_cases a <;> fin_cases b <;> simp [hp.2, lt_asymm hp.2]
    have h21' : (occClassical (Equiv.swap (0 : Fin 2) 1) σ : ℤ) =
        (((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card : ℤ) := by
      rw [h21, inv_eq_sum_lehmerCode, ← Finset.sum_product', Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro p _; split_ifs <;> rfl
    rw [h12, h21', ← Nat.cast_add]
    congr 1
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2)
      (p := fun p => σ p.1 < σ p.2)
    rw [Finset.filter_filter, Finset.filter_filter] at hpart
    have heq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ ¬ σ p.1 < σ p.2) =
        (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hnot⟩
        refine ⟨hlt, lt_of_le_of_ne (le_of_not_gt hnot) ?_⟩
        intro heq; exact ne_of_lt hlt (σ.injective heq.symm)
      · rintro ⟨hlt, hgt⟩
        exact ⟨hlt, not_lt_of_gt hgt⟩
    rwa [heq] at hpart
  have hsum_hom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin n, ((lehmerCodeOf σ i).1 : ℤ)) :=
    isHomomesicZ_sum Finset.univ (fun i σ => ((lehmerCodeOf σ i).1 : ℤ))
      (fun i _ => digit_homomesic i)
  have hpat_cases : pat = 1 ∨ pat = Equiv.swap (0 : Fin 2) 1 := by
    have h0 : pat 0 = 0 ∨ pat 0 = 1 := by
      generalize hx : pat 0 = x
      fin_cases x <;> simp
    rcases h0 with h0 | h0
    · left
      apply Equiv.ext; intro x
      fin_cases x
      · exact h0
      · have hne : pat 1 ≠ pat 0 := pat.injective.ne (by decide)
        rw [h0] at hne
        generalize hy : pat 1 = y at hne ⊢
        fin_cases y <;> simp_all
    · right
      apply Equiv.ext; intro x
      fin_cases x
      · exact h0
      · have hne : pat 1 ≠ pat 0 := pat.injective.ne (by decide)
        rw [h0] at hne
        generalize hy : pat 1 = y at hne ⊢
        fin_cases y <;> simp_all
  rcases hpat_cases with rfl | rfl
  · refine isHomomesicZ_congr (fun σ => ?_)
      (isHomomesicZ_sub (isHomomesicZ_const
        (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card : ℤ)) hsum_hom)
    linarith [h12_add_21 σ, h21 σ]
  · exact isHomomesicZ_congr (fun σ => (h21 σ).symm) hsum_hom

/-- Elementary induction proof that `2 * lcm(1, ..., k) ≤ k!` for all `k ≥ 4`. -/
theorem two_mul_orbitPeriod_le_factorial {k : ℕ} (hk : 4 ≤ k) :
    2 * orbitPeriod k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlcm : orbitPeriod (k + 1) ≤ orbitPeriod k * (k + 1) := by
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      unfold orbitPeriod
      rw [hsplit, Finset.lcm_insert]
      change Nat.lcm (k + 1) ((Finset.Icc 1 k).lcm id) ≤ ((Finset.Icc 1 k).lcm id) * (k + 1)
      rw [Nat.lcm_comm]
      exact Nat.le_of_dvd (Nat.mul_pos (orbitPeriod_pos k) (Nat.succ_pos k))
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    rw [Nat.factorial_succ]
    calc 2 * orbitPeriod (k + 1)
        ≤ 2 * (orbitPeriod k * (k + 1)) := Nat.mul_le_mul_left 2 hlcm
      _ = (k + 1) * (2 * orbitPeriod k) := by ring
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_left (k + 1) ih

/-- Universal `k ≥ 4` obstruction at `n = k`: no single unbarred vincular
pattern of length `k ≥ 4` is homomesic on `S_k`, because `occGen pat adj σ` equals
`1` only at `σ = pat` (and `0` otherwise), so the total over `S_k` is `1`, whereas
homomesy would force `k! ∣ orbitPeriod k`, contradicting `2 * orbitPeriod k ≤ k!`. -/
theorem not_homomesic_single_at_len {k : ℕ} (hk : 4 ≤ k)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin k) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  classical
  have hocc_eq : ∀ σ : Equiv.Perm (Fin k), occGen pat adj σ = if σ = pat then 1 else 0 := by
    intro σ
    unfold occGen
    have honly : ∀ idx : Fin k → Fin k, isOccGen pat adj σ idx ↔ idx = id ∧ σ = pat := by
      intro idx
      constructor
      · rintro ⟨hmono, -, hord⟩
        have hid : idx = id := StrictMono.eq_id hmono
        refine ⟨hid, ?_⟩
        subst hid
        have hmono_comp : StrictMono (σ ∘ pat.symm) := by
          intro a b hab
          exact (hord (pat.symm a) (pat.symm b)).mpr (by simpa using hab)
        have hcomp_id : (σ ∘ pat.symm) = id := StrictMono.eq_id hmono_comp
        apply Equiv.ext; intro x
        have hx := congrFun hcomp_id (pat x)
        simpa using hx
      · rintro ⟨rfl, rfl⟩
        exact ⟨strictMono_id, fun i _ => rfl, fun _ _ => Iff.rfl⟩
    by_cases hσ : σ = pat
    · rw [if_pos hσ]
      have hfilt : ((Finset.univ : Finset (Fin k → Fin k)).filter (isOccGen pat adj σ)) = {id} := by
        ext idx
        rw [Finset.mem_filter, Finset.mem_singleton, honly]
        simp [hσ]
      rw [hfilt, Finset.card_singleton]
    · rw [if_neg hσ]
      have hfilt : ((Finset.univ : Finset (Fin k → Fin k)).filter (isOccGen pat adj σ)) = ∅ := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, honly, hσ, and_false, not_false_eq_true]
      rw [hfilt, Finset.card_empty]
  have htotal : (∑ σ : Equiv.Perm (Fin k), (occGen pat adj σ : ℤ)) = 1 := by
    simp [hocc_eq]
  have hconst := (isHomomesicZ_iff_sum_eq _).mp hhom
  set A : ℤ := ∑ j ∈ Finset.range (orbitPeriod k), (occGen pat adj ((lehmerRot ^ j) 1) : ℤ)
  have hdouble : (orbitPeriod k : ℤ) * (∑ σ : Equiv.Perm (Fin k), (occGen pat adj σ : ℤ)) =
      (k.factorial : ℤ) * A := by
    calc (orbitPeriod k : ℤ) * (∑ σ : Equiv.Perm (Fin k), (occGen pat adj σ : ℤ))
        = ∑ j ∈ Finset.range (orbitPeriod k), ∑ σ : Equiv.Perm (Fin k),
            (occGen pat adj ((lehmerRot ^ j) σ) : ℤ) := by
          have hbij : ∀ j : ℕ, (∑ σ : Equiv.Perm (Fin k), (occGen pat adj ((lehmerRot ^ j) σ) : ℤ)) =
              ∑ σ : Equiv.Perm (Fin k), (occGen pat adj σ : ℤ) :=
            fun j => Equiv.sum_comp (lehmerRot ^ j) (fun σ => (occGen pat adj σ : ℤ))
          simp only [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ j ∈ Finset.range (orbitPeriod k),
            (occGen pat adj ((lehmerRot ^ j) σ) : ℤ) := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin k), A := Finset.sum_congr rfl (fun σ _ => hconst σ 1)
      _ = (k.factorial : ℤ) * A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [htotal, mul_one] at hdouble
  have hPpos : (0 : ℤ) < orbitPeriod k := by exact_mod_cast orbitPeriod_pos k
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hP2 : (2 : ℤ) * orbitPeriod k ≤ k.factorial := by
    exact_mod_cast two_mul_orbitPeriod_le_factorial hk
  have hA1 : 1 ≤ A := by
    by_contra hlt
    have hAz : A = 0 := by omega
    rw [hAz, mul_zero] at hdouble
    omega
  have hge : (k.factorial : ℤ) ≤ (k.factorial : ℤ) * A := by
    nlinarith [Nat.factorial_pos k]
  omega

end LehmerHomomesy
