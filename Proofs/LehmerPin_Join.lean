import Proofs.LehmerPin_Count
import Proofs.LehmerPin_Reson
import Proofs.LehmerPin_Den

/-!
# The limit space for patterns that end in an adjacent pair

For large `n` the dimension of the space of homomesic combinations is at most the dimension of the
common kernel of the limit functionals at balanced data (`eventually_finrank_homSpaceV_le`).
-/

open Finset Filter Topology

namespace LehmerLim

/-- The Fourier coefficient as a sum over the place of the last two letters. -/
theorem FhatV_eq_pinSum {k n r : ℕ} (hk : 2 ≤ k) (c : Equiv.Perm (Fin k) → ℂ) (m : Fin r → ℕ)
    (ξ : Fin r → ℤ) (hpos : ∀ i, 1 ≤ m i) (hle : ∀ i, m i ≤ n) :
    FhatV n c m ξ = pinSum (Wt m ξ) n (ffamOf k c) := by
  refine Eq.trans ?_ (sum_weight_vinc hk (Wt m ξ) c)
  rw [FhatV]
  congr 1
  rw [← (slotsEquiv n).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  have h1 : slotsEquiv n s = patOf n s := rfl
  rw [h1, mul_comm]
  congr 1
  simp only [Wt]
  rw [Finset.prod_comm, charP]
  refine prod_congr rfl fun i _ => ?_
  have hlt : n - m i < n := by have := hpos i; have := hle i; omega
  rw [prod_eq_single (⟨n - m i, hlt⟩ : Fin n)]
  · have h2 : n - (n - m i) = m i := by have := hle i; omega
    rw [if_pos h2, digit, dif_pos hlt, lehmerCodeOf_patOf]
  · intro p _ hp
    rw [if_neg]
    intro h
    exact hp (Fin.ext (by have := p.2; simp only; omega))
  · intro h; exact absurd (mem_univ _) h

lemma pinSum_smul (W : ℕ → ℕ → ℂ) (n : ℕ) (a : ℂ) (F : FFam) :
    pinSum W n (a • F) = a * pinSum W n F := by
  unfold pinSum
  rw [mul_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [pairT_smul]
  ring

/-- The Fourier coefficient as a linear map in the coefficient vector. -/
noncomputable def FhatL (k n : ℕ) {r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) :
    (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ where
  toFun c := FhatV n c m ξ
  map_add' c c' := by
    simp only [FhatV, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' a c := by
    simp only [FhatV, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A position `y` of the adjacent pair with balanced frequencies at positions to its left. -/
structure PinData where
  r : ℕ
  ρ : Fin r → ℚ
  s : Fin r → Bool
  ξ : Fin r → ℤ
  f : ℤ
  g : ℤ
  y : ℝ
  bal : Bal ρ s ξ f g
  hf : f ≠ 0
  hg : g ≠ 0
  hy : 0 < y
  hy1 : y < 1
  lt_one : ∀ i, (ρ i : ℝ) * y < 1

namespace PinData

variable (e : PinData)

/-- The list of pairs (frequency, position). -/
noncomputable def word : List (ℤ × ℝ) := List.ofFn fun i => (e.ξ i, (e.ρ i : ℝ) * e.y)

/-- The limit functional at the data `e`. -/
noncomputable def val (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : ℂ :=
  dRunB k e.y 1 e.word (dfunOf k c) 2 ![ch e.f, ch e.g]

lemma val_eq (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) :
    valE (opI e.g (opI e.f (runP k e.y 1 e.word (famOf k c)))) = e.val k c := by
  refine valE_runP k c e.y e.word (fun q hq => ?_) e.f e.g
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact e.bal.ne i

/-- Normalized Fourier coefficients that tend to the limit functional and vanish on the homomesic
combinations. -/
theorem exists_lam {k : ℕ} (hk : 2 ≤ k) :
    ∃ lam : ℕ → (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ,
      (∀ c, Tendsto (fun n => lam n c) atTop (𝓝 (e.val k c))) ∧
      ∀ᶠ n in atTop, ∀ c ∈ LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n,
        lam n (fun pat => (c pat : ℂ)) = 0 := by
  obtain ⟨q, m, hq, H, hlow, hle, hres⟩ := e.bal.exists_places e.hy e.hy1 e.lt_one
  let m2 : ℕ → Fin (e.r + 1 + 1) → ℕ := fun n =>
    Fin.snoc (Fin.snoc (m n) (q n) : Fin (e.r + 1) → ℕ) (q n - 1)
  let ξ2 : Fin (e.r + 1 + 1) → ℤ := Fin.snoc (Fin.snoc e.ξ e.f : Fin (e.r + 1) → ℤ) e.g
  have htop : Tendsto q atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hq.pos_mul_atTop e.hy tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hbig := htop.eventually_ge_atTop (e.g.natAbs + 4)
  have hpos : ∀ᶠ n in atTop, ∀ i, 1 ≤ m2 n i ∧ m2 n i ≤ n := by
    filter_upwards [hbig, hlow, hle, H.le] with n h1 h2 h3 h4 i
    simp only [m2]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; omega
    | cast i =>
      rw [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; omega
      | cast i => rw [Fin.snoc_castSucc]; have := h2 i; have := h4 i; omega
  refine ⟨fun n => ((n : ℂ) ^ (e.r + 2) * ((n : ℂ)⁻¹) ^ k) • FhatL k n (m2 n) ξ2, fun c => ?_, ?_⟩
  · have h := pin_first c H e.hy e.hf e.hg hq hlow hle
    rw [← e.val_eq k c]
    refine h.congr' ?_
    filter_upwards [hpos] with n hn
    change _ = ((n : ℂ) ^ (e.r + 2) * ((n : ℂ)⁻¹) ^ k) * FhatV n c (m2 n) ξ2
    rw [FhatV_eq_pinSum hk c (m2 n) ξ2 (fun i => (hn i).1) fun i => (hn i).2, iniF_eq, pinSum_smul,
      mul_assoc]
    rfl
  · filter_upwards [hpos, hbig, hlow, H.anti, hres] with n hn h1 h2 h3 h4 c hc
    change ((n : ℂ) ^ (e.r + 2) * ((n : ℂ)⁻¹) ^ k) * FhatV n _ (m2 n) ξ2 = 0
    refine mul_eq_zero_of_right _ (FhatV_eq_zero hc ?_ (fun i => (hn i).1) (fun i => (hn i).2) ?_
      (Fin.last _) ?_ ?_)
    · refine strictAnti_snoc (strictAnti_snoc h3 h2) fun i => ?_
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; omega
      | cast i => rw [Fin.snoc_castSucc]; have := h2 i; omega
    · simp only [m2, ξ2, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact h4
    · simp only [ξ2, Fin.snoc_last]; exact e.hg
    · simp only [ξ2, m2, Fin.snoc_last]; omega

/-- The limit functional as a linear map. -/
noncomputable def lim (k : ℕ) (hk : 2 ≤ k) : (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ :=
  linearMapOfTendsto (e.val k) (e.exists_lam hk).choose
    (tendsto_pi_nhds.mpr (e.exists_lam hk).choose_spec.1)

end PinData

/-- The coefficient vectors at which all limit functionals vanish. -/
noncomputable def limPin (k : ℕ) (hk : 2 ≤ k) : Submodule ℂ (Equiv.Perm (Fin k) → ℂ) :=
  ⨅ e : PinData, LinearMap.ker (e.lim k hk)

lemma mem_limPin {k : ℕ} (hk : 2 ≤ k) {c : Equiv.Perm (Fin k) → ℂ} :
    c ∈ limPin k hk ↔ ∀ e : PinData, e.val k c = 0 := by
  simp only [limPin, Submodule.mem_iInf, LinearMap.mem_ker]
  exact Iff.rfl

/-- For large `n` the homomesic combinations are bounded by the limit space. -/
theorem eventually_finrank_homSpaceV_le {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, Module.finrank ℚ (LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n) ≤
      Module.finrank ℂ (limPin k hk) := by
  classical
  exact eventually_finrank_le (fun n => LehmerAdj.homSpaceV (LehmerAdj.lastAdj k) n)
    (fun n e => (e.exists_lam hk).choose n) (fun e : PinData => e.lim k hk)
    (fun e => (e.exists_lam hk).choose_spec.1) fun e => (e.exists_lam hk).choose_spec.2

end LehmerLim
