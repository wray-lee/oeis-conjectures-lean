import Proofs.LehmerPin_Decomp
import Proofs.LehmerPin_Edge

/-!
# Fourier coefficients of the parts of a limit

The Fourier coefficients of the counts that ignore one of the last two letters, and their orders of
magnitude at characters at growing places, with and without two additional characters at the places
`4` and `2`.
-/

open Finset Filter Topology

namespace LehmerLim

open private slotsEquiv from Proofs.LehmerDen_Pair

/-! ### Exact identities -/

lemma sum_charP {n r : ℕ} (G : Equiv.Perm (Fin n) → ℂ) (p : Fin r → ℕ) (ξ : Fin r → ℤ)
    (hpos : ∀ i, 1 ≤ p i) (hle : ∀ i, p i ≤ n) :
    ∑ σ, G σ * charP p ξ σ = ∑ s : Slots n, weight (Wt p ξ) n s * G (patOf n s) := by
  rw [← (slotsEquiv n).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  have h1 : slotsEquiv n s = patOf n s := rfl
  rw [h1, mul_comm]
  congr 1
  unfold weight
  simp only [Wt]
  rw [Finset.prod_comm, charP]
  refine prod_congr rfl fun i _ => ?_
  have hlt : n - p i < n := by have := hpos i; have := hle i; omega
  rw [prod_eq_single (⟨n - p i, hlt⟩ : Fin n)]
  · have h2 : n - (n - p i) = p i := by have := hle i; omega
    rw [if_pos h2, digit, dif_pos hlt, lehmerCodeOf_patOf]
  · intro j _ hp
    rw [if_neg]
    intro h
    exact hp (Fin.ext (by have := j.2; simp only; omega))
  · intro h; exact absurd (mem_univ _) h

/-- The Fourier coefficient of the counts whose last letter is at the last place. -/
noncomputable def FhatE {m : ℕ} (n : ℕ) {r : ℕ} (β : Equiv.Perm (Fin (m + 1)) → ℂ) (p : Fin r → ℕ)
    (ξ : Fin r → ℤ) : ℂ :=
  ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    (∑ pat, β pat * (occEnd pat σ : ℂ)) * charP p ξ σ

lemma FhatE_eq {m n r : ℕ} (hn : 1 ≤ n) (β : Equiv.Perm (Fin (m + 1)) → ℂ) (p : Fin r → ℕ)
    (ξ : Fin r → ℤ) (hpos : ∀ i, 1 ≤ p i) (hle : ∀ i, p i ≤ n) :
    FhatE n β p ξ = runB (Wt p ξ) (n - 1) n (ffamOf (m + 1) β) 1 s1 ![0, 0] := by
  have h := sum_weight_end hn (Wt p ξ) β
  have h0 : Wt p ξ 1 0 = 1 := prod_eq_one fun i _ => by simp
  rw [h0, one_mul] at h
  have e : (![0, 0] : Fin (1 + 1) → ℕ) = 0 := by funext i; fin_cases i <;> rfl
  rw [FhatE, sum_charP _ p ξ hpos hle, e]
  exact h

section
variable {m : ℕ}

/-- The functions that ignore the next-to-last letter. -/
noncomputable def Rl (m : ℕ) :
    (Equiv.Perm (Fin (m + 1)) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin (m + 2)) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (delP (Fin.last m).castSucc)

/-- The functions that ignore the last letter. -/
noncomputable def Ll (m : ℕ) :
    (Equiv.Perm (Fin (m + 1)) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin (m + 2)) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (delP (Fin.last (m + 1)))

lemma FhatV_Rl (hm : 1 ≤ m) (n : ℕ) {r : ℕ} (β : Equiv.Perm (Fin (m + 1)) → ℂ) (p : Fin r → ℕ)
    (ξ : Fin r → ℤ) : FhatV n (Rl m β) p ξ = Fhat n β p ξ - FhatV n β p ξ := by
  unfold FhatV Fhat
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← sub_mul, ← count_delR hm β σ]
  rfl

lemma FhatV_Ll (n : ℕ) {r : ℕ} (β : Equiv.Perm (Fin (m + 1)) → ℂ) (p : Fin r → ℕ)
    (ξ : Fin r → ℤ) : FhatV n (Ll m β) p ξ = Fhat n β p ξ - FhatE n β p ξ := by
  unfold FhatV Fhat FhatE
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← sub_mul, ← count_delL β σ]
  rfl

end

/-! ### Normalized coefficients -/

/-- The normalized Fourier coefficient as a linear map. -/
noncomputable def nV (k n : ℕ) {r : ℕ} (p : Fin r → ℕ) (ξ : Fin r → ℤ) (e : ℕ) :
    (Equiv.Perm (Fin k) → ℂ) →ₗ[ℂ] ℂ := ((n : ℂ) ^ e * ((n : ℂ)⁻¹) ^ k) • FhatL k n p ξ

lemma nV_apply (k n : ℕ) {r : ℕ} (p : Fin r → ℕ) (ξ : Fin r → ℤ) (e : ℕ)
    (c : Equiv.Perm (Fin k) → ℂ) :
    nV k n p ξ e c = (n : ℂ) ^ e * ((n : ℂ)⁻¹) ^ k * FhatV n c p ξ := rfl

lemma nV_eq {k n r : ℕ} (hk : 2 ≤ k) {p : Fin r → ℕ} {ξ : Fin r → ℤ} (e : ℕ)
    (hpos : ∀ i, 1 ≤ p i) (hle : ∀ i, p i ≤ n) (c : Equiv.Perm (Fin k) → ℂ) :
    nV k n p ξ e c = (n : ℂ) ^ e * pinSum (Wt p ξ) n (iniF k c n) := by
  rw [nV_apply, FhatV_eq_pinSum hk c p ξ hpos hle, iniF_eq, pinSum_smul, mul_assoc]

/-- The normalized coefficient of the counts at the last place. -/
noncomputable def nE {m : ℕ} (n : ℕ) {r : ℕ} (p : Fin r → ℕ) (ξ : Fin r → ℤ) (e : ℕ)
    (β : Equiv.Perm (Fin (m + 1)) → ℂ) : ℂ :=
  (n : ℂ) ^ e * ((n : ℂ)⁻¹) ^ (m + 1) * FhatE n β p ξ

lemma nE_eq {m n r : ℕ} (hn : 1 ≤ n) {p : Fin r → ℕ} {ξ : Fin r → ℤ} (e : ℕ)
    (hpos : ∀ i, 1 ≤ p i) (hle : ∀ i, p i ≤ n) (β : Equiv.Perm (Fin (m + 1)) → ℂ) :
    nE n p ξ e β = (n : ℂ) ^ e * runB (Wt p ξ) (n - 1) n (iniF (m + 1) β n) 1 s1 ![0, 0] := by
  rw [nE, FhatE_eq hn β p ξ hpos hle, iniF_eq, runB_smul, mul_assoc]
  rfl

section
variable {r : ℕ} {z : Fin r → ℝ} {ξ : Fin r → ℤ} {p : ℕ → Fin r → ℕ}

lemma PosH.range (H : PosH z ξ p) : ∀ᶠ n in atTop, 1 ≤ n ∧ (∀ i, 1 ≤ p n i) ∧ ∀ i, p n i ≤ n := by
  filter_upwards [H.gt 0, H.le, eventually_ge_atTop 1] with n h1 h2 h3
  exact ⟨h3, fun i => h1 i, h2⟩

/-- The counts at the last place at characters at growing places. -/
lemma tendsto_nE (H : PosH z ξ p) {m : ℕ} (β : Equiv.Perm (Fin (m + 1)) → ℂ) :
    ∃ v : ℂ, Tendsto (fun n => nE n (p n) ξ (r + 1) β) atTop (𝓝 v) := by
  refine ⟨_, (tendsto_end β H (L := 1) le_rfl (fun _ _ => 1) (W := fun n => Wt (p n) ξ)
    (Eventually.of_forall fun n N _ _ => rfl) ?_ s1 ![0, 0] (by simp)).congr' ?_⟩
  · filter_upwards [H.gt 1] with n hn N hN
    funext l
    exact Wt_one ξ (fun i => by have := hn i; omega) l
  · filter_upwards [H.range] with n hn
    exact (nE_eq hn.1 _ hn.2.1 hn.2.2 β).symm

/-- The places with the two fixed places added. -/
def pW (p : Fin r → ℕ) : Fin (r + 1 + 1) → ℕ :=
  Fin.snoc (Fin.snoc p 4 : Fin (r + 1) → ℕ) 2

/-- The frequencies with the two fixed places added. -/
def xW (ξ : Fin r → ℤ) : Fin (r + 1 + 1) → ℤ :=
  Fin.snoc (Fin.snoc ξ (-2) : Fin (r + 1) → ℤ) 1

lemma Wt_pW (p : Fin r → ℕ) (ξ : Fin r → ℤ) (N l : ℕ) :
    Wt (pW p) (xW ξ) N l = Wt p ξ N l * winW N l := by
  unfold pW xW winW
  rw [Wt_snoc, Wt_snoc]
  ring

lemma PosH.win (H : PosH z ξ p) : (∀ᶠ n in atTop, ∀ N, 4 < N → N ≤ n →
      Wt (pW (p n)) (xW ξ) N = Wt (p n) ξ N) ∧
    ∀ᶠ n in atTop, ∀ N, N ≤ 4 → Wt (pW (p n)) (xW ξ) N = winW N := by
  constructor
  · refine Eventually.of_forall fun n N h _ => ?_
    funext l
    rw [Wt_pW, winW, if_neg (by omega), if_neg (by omega), mul_one, mul_one]
  · filter_upwards [H.gt 4] with n hn N hN
    funext l
    rw [Wt_pW, Wt_one ξ (fun i => by have := hn i; omega) l, one_mul]

lemma PosH.rangeW (H : PosH z ξ p) : ∀ᶠ n in atTop, 1 ≤ n ∧ StrictAnti (pW (p n)) ∧
    (∀ i, 1 ≤ pW (p n) i) ∧ (∀ i, pW (p n) i ≤ n) := by
  filter_upwards [H.gt 4, H.le, H.anti, eventually_ge_atTop 4] with n h1 h2 h3 h4
  refine ⟨by omega, strictAnti_snoc (strictAnti_snoc h3 h1) fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; omega
    · rw [Fin.snoc_castSucc]; have := h1 i; omega
  · unfold pW
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; omega
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; omega
      · rw [Fin.snoc_castSucc]; have := h1 i; omega
  · unfold pW
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; omega
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; omega
      · rw [Fin.snoc_castSucc]; exact h2 i

/-- The pinned counts with two characters at fixed places. -/
lemma tendsto_nV_win (H : PosH z ξ p) {k : ℕ} (hk : 2 ≤ k) (c : Equiv.Perm (Fin k) → ℂ) :
    ∃ v : ℂ, Tendsto (fun n => nV k n (pW (p n)) (xW ξ) (r + 2) c) atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := tendsto_pinSum_win c H (L := 4) (by norm_num) winW
    (by simp [sum_range_succ, winW, zeta_two]) H.win.1 H.win.2
  refine ⟨v, hv.congr' ?_⟩
  filter_upwards [H.rangeW] with n hn
  exact (nV_eq hk _ hn.2.2.1 hn.2.2.2 c).symm

/-- The counts at the last place with two characters at fixed places. -/
lemma tendsto_nE_win (H : PosH z ξ p) {m : ℕ} (β : Equiv.Perm (Fin (m + 1)) → ℂ) :
    Tendsto (fun n => nE n (pW (p n)) (xW ξ) (r + 1) β) atTop
      (𝓝 (dRunB (m + 1) 0 1 (List.ofFn fun i => (ξ i, z i)) (dfunOf (m + 1) β) 1
        fun _ => winH)) := by
  have h := tendsto_end β H (L := 4) (by norm_num) winW H.win.1 H.win.2 s1 ![0, 0] (by simp)
  rw [show 4 - 1 = 3 from rfl] at h
  have h2 := runB_win (m + 1) β (List.ofFn fun i => (ξ i, z i)) fun q hq => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact H.ne i
  rw [← h2]
  refine h.congr' ?_
  filter_upwards [H.rangeW] with n hn
  exact (nE_eq hn.1 _ hn.2.2.1 hn.2.2.2 β).symm

/-- The pinned counts at characters at growing places. -/
lemma bounded_nV {z : Fin (r + 1) → ℝ} {ξ : Fin (r + 1) → ℤ} {p : ℕ → Fin (r + 1) → ℕ}
    (H : PosH z ξ p) (hz : StrictAnti z) (hz1 : ∀ i, z i < 1) {k : ℕ} (hk : 2 ≤ k)
    (c : Equiv.Perm (Fin k) → ℂ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖nV k n (p n) ξ (r + 2) c‖ ≤ C := by
  obtain ⟨C, hC⟩ := pinSum_macro c H hz hz1
  refine ⟨C, ?_⟩
  filter_upwards [hC, H.range] with n hn hr
  rwa [nV_eq hk _ hr.2.1 hr.2.2 c]

end

end LehmerLim
