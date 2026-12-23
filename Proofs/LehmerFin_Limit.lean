import Proofs.LehmerFin_Fhat
import Proofs.LehmerFin_Count
import Proofs.LehmerFin_Conv
import Proofs.LehmerFin_Step
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# First-order asymptotics of Fourier coefficients

The normalized Fourier coefficients `n ^ (r - k) * Fhat n c (m n) ξ` converge to the limit
functional `limM k c (List.ofFn fun i => (ξ i, y i))` whenever the positions satisfy `PosSeq y m`
with strictly decreasing `y` in `(0, 1)` and nonzero frequencies `ξ`.
-/

open Finset Filter Topology

namespace LehmerLim

/-! ## The averaged recursion -/

/-- The averaged one-step operator for `N` possible ranks with weight `w`. -/
noncomputable def avg (N : ℕ) (w : ℕ → ℂ) (Φ : FFam) : FFam := fun j t g =>
  (N : ℂ)⁻¹ * ∑ l ∈ range N, w l * stepOne l Φ j t g

/-- The averaged operators for `N, N - 1, …, 1` possible ranks. -/
noncomputable def runAvg (W : ℕ → ℕ → ℂ) : ℕ → FFam → FFam
  | 0, Φ => Φ
  | N + 1, Φ => runAvg W N (avg (N + 1) (W (N + 1)) Φ)

/-- The first `x` operators, starting with `N` possible ranks. -/
noncomputable def runB (W : ℕ → ℕ → ℂ) : ℕ → ℕ → FFam → FFam
  | 0, _, Φ => Φ
  | x + 1, N, Φ => runB W x (N - 1) (avg N (W N) Φ)

/-- The weight at the place with `N` possible ranks. -/
noncomputable def Wt {r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) (N l : ℕ) : ℂ :=
  ∏ i, if N = m i then zeta (ξ i) (m i) ^ l else 1

private lemma sum_prod_weight_valF (W : ℕ → ℕ → ℂ) : ∀ (n : ℕ) (Φ : FFam),
    ((n.factorial : ℕ) : ℂ)⁻¹ *
        ∑ s : Slots n, (∏ p : Fin n, W (n - p.1) (entry n s p)) * valF n s Φ =
      runAvg W n Φ 0 () 0 := by
  intro n
  induction n with
  | zero =>
    intro Φ
    have : ∑ s : Slots 0, (∏ p : Fin 0, W (0 - p.1) (entry 0 s p)) * valF 0 s Φ = Φ 0 () 0 := by
      refine (Fintype.sum_unique (ι := Unit) (M := ℂ) _).trans ?_
      simp [valF]
    rw [this]; simp [runAvg]
  | succ n ih =>
    intro Φ
    rw [runAvg, ← ih]
    have h := sum_mul_valF_succ n (fun l => ((n + 1 : ℕ) : ℂ)⁻¹ * W (n + 1) l)
      (fun s => ∏ p : Fin n, W (n - p.1) (entry n s p)) Φ
    have h1 : (fun (j : ℕ) (t : Slots j) (g : Fin (j + 1) → ℕ) => ∑ l ∈ range (n + 1),
        (((n + 1 : ℕ) : ℂ)⁻¹ * W (n + 1) l) * stepOne l Φ j t g) = avg (n + 1) (W (n + 1)) Φ := by
      funext j t g
      simp only [avg, mul_sum, mul_assoc]
    rw [h1] at h
    rw [← h, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((n + 1 : ℕ) : ℂ)⁻¹), mul_assoc,
      mul_sum (a := ((n + 1 : ℕ) : ℂ)⁻¹)]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    have h2 : ∏ p : Fin (n + 1), W (n + 1 - p.1) (entry (n + 1) s p) =
        W (n + 1) s.1.1 * ∏ p : Fin n, W (n - p.1) (entry n s.2 p) := by
      rw [Fin.prod_univ_succ]
      congr 1
      refine prod_congr rfl fun p _ => ?_
      have : n + 1 - (p.succ : Fin (n + 1)).1 = n - p.1 := by simp
      rw [this]; congr 1
    rw [h2]; ring

private lemma Fhat_eq_runAvg {k n r : ℕ} (c : Equiv.Perm (Fin k) → ℂ)
    (m : Fin r → ℕ) (ξ : Fin r → ℤ) (hpos : ∀ i, 1 ≤ m i) (hle : ∀ i, m i ≤ n) :
    Fhat n c m ξ = runAvg (Wt m ξ) n (ffamOf k c) 0 () 0 := by
  rw [← sum_prod_weight_valF, Fhat]
  congr 1
  rw [← (slotsEquiv n).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  have h1 : slotsEquiv n s = patOf n s := rfl
  rw [h1, valF_ffamOf, mul_comm]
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

/-! ## Agreement on the states that occur -/

/-- Agreement on the states with `N` letters. -/
def Agree (N : ℕ) (F F' : FFam) : Prop :=
  ∀ j t g, ∑ i, (g i + 1) = N + 1 → F j t g = F' j t g

private lemma avg_congr {N : ℕ} (w : ℕ → ℂ) {F F' : FFam} (h : Agree (N + 1) F F') :
    Agree N (avg (N + 1) w F) (avg (N + 1) w F') := by
  intro j t g hg
  unfold avg
  congr 1
  refine sum_congr rfl fun l _ => ?_
  congr 1
  unfold stepOne
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hc
  · rw [h j t _ (by rw [sum_update_add_one, hg]), h (j + 1) (i, t) _ ?_]
    have h1 : below g i + g i - l = g i - (l - below g i) := by omega
    rw [h1, sum_split_add_one i _ _ g (by omega), hg]
  · rfl

private lemma stepOne_smul (l : ℕ) (c : ℂ) (F : FFam) : stepOne l (c • F) = c • stepOne l F := by
  funext j t g
  refine Eq.trans ?_ (mul_sum _ _ _).symm
  refine sum_congr rfl fun i _ => ?_
  rw [mul_ite, mul_zero, mul_add]
  rfl

private lemma avg_smul (N : ℕ) (w : ℕ → ℂ) (c : ℂ) (F : FFam) :
    avg N w (c • F) = c • avg N w F := by
  funext j t g
  simp only [avg, stepOne_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma runAvg_smul (W : ℕ → ℕ → ℂ) (c : ℂ) : ∀ (N : ℕ) (F : FFam),
    runAvg W N (c • F) = c • runAvg W N F
  | 0, _ => rfl
  | N + 1, F => by rw [runAvg, runAvg, avg_smul, runAvg_smul W c N]

private lemma runAvg_congr {W W' : ℕ → ℕ → ℂ} : ∀ (N : ℕ) (F : FFam),
    (∀ N', 1 ≤ N' → N' ≤ N → W N' = W' N') → runAvg W N F = runAvg W' N F
  | 0, _, _ => rfl
  | N + 1, F, h => by
    rw [runAvg, runAvg, h (N + 1) (by omega) le_rfl]
    exact runAvg_congr N _ fun N' h1 h2 => h N' h1 (by omega)

private lemma runAvg_add (W : ℕ → ℕ → ℂ) (m : ℕ) : ∀ (x : ℕ) (F : FFam),
    runAvg W (m + x) F = runAvg W m (runB W x (m + x) F)
  | 0, _ => rfl
  | x + 1, F => by
    rw [← add_assoc, runAvg, runB, Nat.add_sub_cancel]
    exact runAvg_add W m x _

/-! ## Families with bounded support and geometric bounds -/

/-- The family vanishes on states with more than `k` marked letters. -/
def SuppLe (k : ℕ) (Φ : Fam) : Prop := ∀ j, k < j → ∀ s, Φ j s = 0

/-- Geometric bounds for all components. -/
def GoodF (Φ : Fam) : Prop :=
  ∀ j s, ∃ K : ℝ, ∀ b, ‖Φ j s b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i)

private lemma GoodF.smul {Φ : Fam} (h : GoodF Φ) (c : ℂ) : GoodF (c • Φ) := fun j s => by
  obtain ⟨K, hK⟩ := h j s
  refine ⟨‖c‖ * K, fun b => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK b) (norm_nonneg _)

private lemma GoodF.sum {ι : Type*} (t : Finset ι) {Φ : ι → Fam} (h : ∀ i ∈ t, GoodF (Φ i)) :
    GoodF (∑ i ∈ t, Φ i) := fun j s => by
  choose! K hK using fun i hi => h i hi j s
  refine ⟨∑ i ∈ t, K i, fun b => ?_⟩
  simp only [Finset.sum_apply]
  rw [sum_mul]
  exact norm_sum_le_of_le _ fun i hi => hK i hi b

/-- Scale the component with `j` letters by `c ^ j`. -/
noncomputable def gr (c : ℂ) (Φ : Fam) : Fam := fun j s => c ^ j • Φ j s

private lemma GoodF.gr {Φ : Fam} (h : GoodF Φ) (c : ℂ) : GoodF (gr c Φ) := fun j s =>
  (h.smul (c ^ j)) j s

private lemma gr_sum {ι : Type*} (c : ℂ) (t : Finset ι) (Φ : ι → Fam) :
    gr c (∑ i ∈ t, Φ i) = ∑ i ∈ t, gr c (Φ i) := by
  funext j s
  simp only [gr, Finset.sum_apply, smul_sum]

private lemma gr_smul (c a : ℂ) (Φ : Fam) : gr c (a • Φ) = a • gr c Φ := by
  funext j s
  simp only [gr, Pi.smul_apply]
  exact smul_comm _ _ _

private lemma gr_add (c : ℂ) (Φ Φ' : Fam) : gr c (Φ + Φ') = gr c Φ + gr c Φ' := by
  funext j s
  simp only [gr, Pi.add_apply, smul_add]

private lemma insG_smul {j : ℕ} (i : Fin (j + 1)) (c : ℂ) (a : Arr (j + 1)) :
    insG i (c • a) = c • insG i a := by
  funext e
  simp only [insG, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, mul_sum]
  split_ifs
  · rfl
  · exact sum_congr rfl fun _ _ => by ring

private lemma insG_add {j : ℕ} (i : Fin (j + 1)) (a a' : Arr (j + 1)) :
    insG i (a + a') = insG i a + insG i a' := by
  funext e
  simp only [insG, Pi.add_apply]
  split_ifs
  · simp
  · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

private lemma insG_zero {j : ℕ} (i : Fin (j + 1)) : insG i (0 : Arr (j + 1)) = 0 := by
  have := insG_smul i 0 0; simpa using this

private lemma mulF_smul {j : ℕ} (M : ℕ) (c : ℂ) (a a' : Arr j) :
    mulF M a (c • a') = c • mulF M a a' := by
  funext e
  simp only [mulF, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · ring
  · rfl

private lemma derF_smul {j : ℕ} (m : ℕ) (i : Fin (j + 1)) (c : ℂ) (a : Arr j) :
    derF m i (c • a) = c • derF m i a := by
  funext e
  simp only [derF, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private lemma opI0_smul (c : ℂ) (Φ : Fam) : opI0 (c • Φ) = c • opI0 Φ := by
  funext j s
  change ∑ i, insG i (c • Φ (j + 1) (i, s)) = c • ∑ i, insG i (Φ (j + 1) (i, s))
  rw [smul_sum]
  exact sum_congr rfl fun i _ => insG_smul i c _

private lemma opI0_add (Φ Φ' : Fam) : opI0 (Φ + Φ') = opI0 Φ + opI0 Φ' := by
  funext j s
  refine Eq.trans ?_ sum_add_distrib
  exact sum_congr rfl fun i _ => insG_add i _ _

/-- `opI0` as a linear map. -/
private noncomputable def opI0L : Fam →ₗ[ℂ] Fam where
  toFun := opI0
  map_add' := opI0_add
  map_smul' := opI0_smul

private lemma gr_opI0 (c : ℂ) (Φ : Fam) : opI0 (gr c Φ) = c • gr c (opI0 Φ) := by
  funext j s
  simp only [opI0, gr, Pi.smul_apply, insG_smul, smul_sum, smul_smul]
  exact sum_congr rfl fun _ _ => by rw [pow_succ']

private lemma gr_opIF (c : ℂ) (ξ : ℤ) (m : ℕ) (Φ : Fam) :
    opIF ξ m (gr c Φ) = c • gr c (opIF ξ m Φ) := by
  funext j s
  simp only [opIF, gr, Pi.smul_apply, mulF_smul, insG_smul, smul_sum, smul_smul]
  exact sum_congr rfl fun _ _ => by congr 1; ring

private lemma gr_opDF (c : ℂ) (ξ : ℤ) (m : ℕ) (Φ : Fam) :
    opDF ξ m (gr c Φ) = gr c (opDF ξ m Φ) := by
  funext j s
  simp only [opDF, gr, derF_smul, mulF_smul, smul_sum]

private lemma opI0_iter_supp {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) :
    ∀ (i j : ℕ), k < j + i → ∀ s, opI0^[i] Φ j s = 0
  | 0, j, hj, s => h j hj s
  | i + 1, j, hj, s => by
    rw [Function.iterate_succ_apply', opI0]
    exact sum_eq_zero fun l _ =>
      (congrArg (insG l) (opI0_iter_supp h i (j + 1) (by omega) (l, s))).trans (insG_zero l)

private lemma stepC0_iter {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (x : ℕ) :
    stepC0^[x] Φ = ∑ i ∈ range (k + 1), (x.choose i : ℂ) • opI0^[i] Φ := by
  induction x with
  | zero =>
    rw [sum_range_succ']
    simp
  | succ x ih =>
    have hz : opI0^[k + 1] Φ = 0 := by
      funext j s; exact opI0_iter_supp h (k + 1) j (by omega) s
    have hI : opI0 (∑ i ∈ range (k + 1), (x.choose i : ℂ) • opI0^[i] Φ) =
        ∑ i ∈ range (k + 1), (x.choose i : ℂ) • opI0^[i + 1] Φ := by
      change opI0L _ = _
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, Function.iterate_succ_apply']; rfl
    rw [Function.iterate_succ_apply', ih, stepC0, hI]
    rw [sum_range_succ (fun i => (x.choose i : ℂ) • opI0^[i + 1] Φ), hz, smul_zero, add_zero,
      sum_range_succ', sum_range_succ' (fun i => ((x + 1).choose i : ℂ) • opI0^[i] Φ)]
    simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.cast_add, add_smul, sum_add_distrib]
    abel

/-- The scaled operator of `x` consecutive places without a character. -/
noncomputable def blockF (k : ℕ) (c : ℂ) (x : ℕ) (Φ : Fam) : Fam :=
  ∑ i ∈ range (k + 1), ((x.choose i : ℂ) * c ^ i) • opI0^[i] Φ

/-- The scaled operator of a place with a character. -/
noncomputable def stepUN (ξ : ℤ) (n m : ℕ) (Φ : Fam) : Fam :=
  opIF ξ m Φ + ((n : ℂ) / (m : ℂ)) • opDF ξ m Φ

private lemma opI0_iter_gr (c : ℂ) (Φ : Fam) : ∀ i : ℕ,
    opI0^[i] (gr c Φ) = c ^ i • gr c (opI0^[i] Φ)
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', opI0_iter_gr c Φ i, opI0_smul, gr_opI0,
      Function.iterate_succ_apply', smul_smul, pow_succ]

private lemma SuppLe.gr {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (c : ℂ) : SuppLe k (gr c Φ) :=
  fun j hj s => by rw [LehmerLim.gr, h j hj s, smul_zero]

private lemma stepC0_iter_gr {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (c : ℂ) (x : ℕ) :
    stepC0^[x] (gr c Φ) = gr c (blockF k c x Φ) := by
  rw [stepC0_iter (h.gr c), blockF, gr_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [opI0_iter_gr, smul_smul, gr_smul]

private lemma stepC_gr {n m : ℕ} (hn : n ≠ 0) (ξ : ℤ) (Φ : Fam) :
    stepC ξ m (gr (n : ℂ)⁻¹ Φ) = (n : ℂ)⁻¹ • gr (n : ℂ)⁻¹ (stepUN ξ n m Φ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [stepC, gr_opIF, gr_opDF, stepUN, gr_add, gr_smul, smul_add, smul_smul]
  congr 2
  field_simp

private lemma mulF_zero' {j : ℕ} (M : ℕ) (a : Arr j) : mulF M a 0 = 0 := by
  have := mulF_smul M 0 a 0; simpa using this

private lemma derF_zero' {j : ℕ} (m : ℕ) (i : Fin (j + 1)) : derF m i (0 : Arr j) = 0 := by
  have := derF_smul m i 0 0; simpa using this

private lemma SuppLe.opIF {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (ξ : ℤ) (m : ℕ) :
    SuppLe k (opIF ξ m Φ) := fun j hj s =>
  sum_eq_zero fun i _ => by
    refine (congrArg (fun a => insG i ((zeta ξ m)⁻¹ •
      mulF (m + 1) (chiF (zeta ξ m) (m + 1) (i.1 + 1)) a)) (h (j + 1) (by omega) (i, s))).trans ?_
    simp only [mulF_zero', smul_zero, insG_zero]

private lemma SuppLe.opDF {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (ξ : ℤ) (m : ℕ) :
    SuppLe k (opDF ξ m Φ) := fun j hj s =>
  sum_eq_zero fun i _ => by rw [h j hj, derF_zero', mulF_zero']

private lemma SuppLe.add {k : ℕ} {Φ Φ' : Fam} (h : SuppLe k Φ) (h' : SuppLe k Φ') :
    SuppLe k (Φ + Φ') := fun j hj s => by
  rw [Pi.add_apply, Pi.add_apply, h j hj, h' j hj, add_zero]

private lemma SuppLe.smul {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (c : ℂ) :
    SuppLe k (c • Φ) := fun j hj s => by
  rw [Pi.smul_apply, Pi.smul_apply, h j hj, smul_zero]

private lemma SuppLe.blockF {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (c : ℂ) (x : ℕ) :
    SuppLe k (blockF k c x Φ) := fun j hj s => by
  rw [LehmerLim.blockF, Finset.sum_apply, Finset.sum_apply]
  exact sum_eq_zero fun i _ => by
    rw [Pi.smul_apply, Pi.smul_apply, opI0_iter_supp h i j (by omega), smul_zero]

private lemma SuppLe.stepUN {k : ℕ} {Φ : Fam} (h : SuppLe k Φ) (ξ : ℤ) (n m : ℕ) :
    SuppLe k (stepUN ξ n m Φ) := (h.opIF ξ m).add ((h.opDF ξ m).smul _)

/-! ## One step on the evaluated families -/

private lemma ev_zero' {j : ℕ} (g : Fin (j + 1) → ℕ) : ev (0 : Arr j) g = 0 := by simp [ev]

private lemma evF_smul (c : ℂ) (Φ : Fam) : evF (c • Φ) = c • evF Φ := by
  funext j s g
  simp only [evF, ev, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private lemma agree_stepC0 {N : ℕ} {F : FFam} {A : Fam} (hA : GoodF A)
    (h : Agree (N + 1) F (evF A)) :
    Agree N (avg (N + 1) (fun _ => 1) F) (evF (stepC0 A)) := by
  intro j t g hg
  rw [avg_congr _ h j t g hg]
  have := ev_stepC0 A j t g (hA j t) fun i => hA (j + 1) (i, t)
  rw [hg] at this
  have e : avg (N + 1) (fun _ => 1) (evF A) j t g =
      ((N + 1 : ℕ) : ℂ)⁻¹ * ∑ l ∈ range (N + 1), stepOne l (evF A) j t g := by
    simp only [avg, one_mul]
  exact e.trans this

private lemma agree_stepC {k N : ℕ} {ξ : ℤ} (hξ : ξ ≠ 0) {F : FFam} {A : Fam} (hA : GoodF A)
    (hs : SuppLe k A) (hbig : 64 * (k + 3) * ξ.natAbs ≤ N + 1) (h : Agree (N + 1) F (evF A)) :
    Agree N (avg (N + 1) (fun l => zeta ξ (N + 1) ^ l) F) (evF (stepC ξ (N + 1) A)) := by
  intro j t g hg
  rw [avg_congr _ h j t g hg]
  by_cases hj : j ≤ k
  · have hb : 64 * (j + 3) * ξ.natAbs ≤ N + 1 :=
      (Nat.mul_le_mul_right _ (by omega)).trans hbig
    exact ev_stepC A hξ j t g hg.symm hb (hA j t) fun i => hA (j + 1) (i, t)
  · have h1 : stepC ξ (N + 1) A j t = 0 :=
      ((hs.opIF ξ (N + 1)).add ((hs.opDF ξ (N + 1)).smul _)) j (by omega) t
    have h2 : ∀ l, stepOne l (evF A) j t g = 0 := fun l => by
      refine sum_eq_zero fun i _ => ?_
      have e1 : ∀ g', evF A j t g' = 0 := fun g' =>
        (congrArg (fun a => ev a g') (hs j (by omega) t)).trans (ev_zero' g')
      have e2 : ∀ g', evF A (j + 1) (i, t) g' = 0 := fun g' =>
        (congrArg (fun a => ev a g') (hs (j + 1) (by omega) (i, t))).trans (ev_zero' g')
      rw [e1, e2, add_zero, ite_self]
    simp only [avg, h2, evF, h1, ev_zero', mul_zero, sum_const_zero]

private lemma agree_runB {W : ℕ → ℕ → ℂ} (m : ℕ) : ∀ (x : ℕ) (F : FFam) (A : Fam),
    (∀ i, GoodF (stepC0^[i] A)) → (∀ N, m < N → N ≤ m + x → W N = fun _ => 1) →
    Agree (m + x) F (evF A) → Agree m (runB W x (m + x) F) (evF (stepC0^[x] A))
  | 0, _, _, _, _, h => h
  | x + 1, F, A, hA, hW, h => by
    rw [runB, ← add_assoc, Nat.add_sub_cancel, hW (m + x + 1) (by omega) (by omega)]
    exact agree_runB m x _ (stepC0 A) (fun i => hA (i + 1))
      (fun N h1 h2 => hW N h1 (by omega)) (agree_stepC0 (hA 0) h)

/-! ## Convergence of the scaled operators -/

private lemma convF_zero : ConvF (fun _ => (0 : Fam)) 0 :=
  convF_const fun _ _ _ _ => ⟨0, fun _ => by simp⟩

private lemma convF_sum {ι : Type*} (t : Finset ι) {Φ : ι → ℕ → Fam} {Ψ : ι → Fam}
    (h : ∀ i ∈ t, ConvF (Φ i) (Ψ i)) :
    ConvF (fun n => ∑ i ∈ t, Φ i n) (∑ i ∈ t, Ψ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convF_zero
  | insert a t ha ih =>
    simp only [sum_insert ha]
    exact convF_add (h a (mem_insert_self a t)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma convF_iter {Φ : ℕ → Fam} {Ψ : Fam} (h : ConvF Φ Ψ) : ∀ i : ℕ,
    ConvF (fun n => opI0^[i] (Φ n)) (opI0^[i] Ψ)
  | 0 => h
  | i + 1 => by
    simp only [Function.iterate_succ_apply']
    exact convF_opI0 (convF_iter h i)

private lemma tendsto_choose_mul {h : ℕ → ℕ} {Δ : ℝ}
    (hh : Tendsto (fun n => (h n : ℝ) / n) atTop (𝓝 Δ)) (i : ℕ) :
    Tendsto (fun n : ℕ => ((h n).choose i : ℂ) * ((n : ℂ)⁻¹) ^ i) atTop
      (𝓝 ((Δ : ℂ) ^ i / (i.factorial : ℂ))) := by
  have hfac : ∀ t ∈ range i, Tendsto (fun n : ℕ => ((h n - t : ℕ) : ℝ) / n) atTop (𝓝 Δ) := by
    intro t _
    have ht : Tendsto (fun n : ℕ => (t : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := hh.sub ht
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh (fun n => ?_) fun n => ?_
    · change (h n : ℝ) / n - (t : ℝ) / n ≤ _
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : h n ≤ h n - t + t)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
  have hp := tendsto_finsetProd _ hfac
  rw [prod_const, card_range] at hp
  have hc := ((Complex.continuous_ofReal.tendsto _).comp hp).div_const (i.factorial : ℂ)
  rw [Complex.ofReal_pow] at hc
  refine hc.congr fun n => ?_
  have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hd : (((h n).descFactorial i : ℕ) : ℂ) = (i.factorial : ℂ) * ((h n).choose i : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (h n) i
  rw [Function.comp_apply, prod_div_distrib, prod_const, card_range]
  have he : (∏ t ∈ range i, ((h n - t : ℕ) : ℝ)) = (((h n).descFactorial i : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
  rw [he]
  push_cast
  rw [hd, inv_pow]
  field_simp

private lemma convF_blockF {k : ℕ} {h : ℕ → ℕ} {Δ : ℝ}
    (hh : Tendsto (fun n => (h n : ℝ) / n) atTop (𝓝 Δ))
    {Φ : ℕ → Fam} {Ψ : Fam} (hΦ : ConvF Φ Ψ) :
    ConvF (fun n => blockF k (n : ℂ)⁻¹ (h n) (Φ n)) (expI0 k Δ Ψ) :=
  convF_sum _ fun i _ => convF_smul (tendsto_choose_mul hh i) (convF_iter hΦ i)

private lemma tendsto_atTop_of_ratio {y : ℝ} (hy : 0 < y) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 y)) : Tendsto m atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine (hm.pos_mul_atTop hy tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

private lemma convF_stepUN {ξ : ℤ} (hξ : ξ ≠ 0) {y : ℝ} (hy : 0 < y)
    {m : ℕ → ℕ} (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 y))
    {Φ : ℕ → Fam} {Ψ : Fam} (hΦ : ConvF Φ Ψ) :
    ConvF (fun n => stepUN ξ n (m n) (Φ n)) (opU ξ y Ψ) := by
  have htop := tendsto_atTop_of_ratio hy hm
  refine convF_add (convF_opIF htop hΦ) (convF_smul ?_ (convF_opDF hξ htop hΦ))
  have h := (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ hy.ne')
  rw [Complex.ofReal_inv] at h
  refine h.congr fun n => ?_
  simp

private lemma eventually_good {k : ℕ} {Φ : ℕ → Fam} {Ψ : Fam} (hs : ∀ n, SuppLe k (Φ n))
    (h : ConvF Φ Ψ) : ∀ᶠ n in atTop, GoodF (Φ n) := by
  have h1 : ∀ᶠ n in atTop, ∀ j ∈ range (k + 1), ∀ s : Slots j,
      ∃ K : ℝ, ∀ b, ‖Φ n j s b‖ ≤ K * ((256 : ℝ)⁻¹) ^ (∑ i, b i) := by
    rw [eventually_all_finset]
    intro j _
    rw [eventually_all]
    intro s
    obtain ⟨K, hK⟩ := (h j s).2 256 (by norm_num)
    exact hK.mono fun n hn => ⟨K, hn⟩
  filter_upwards [h1] with n hn j s
  by_cases hj : j ≤ k
  · exact hn j (mem_range.mpr (by omega)) s
  · exact ⟨0, fun b => by simp [hs n j (by omega) s]⟩

private lemma eventually_good_iter {k : ℕ} {Φ : ℕ → Fam} {Ψ : Fam} (hs : ∀ n, SuppLe k (Φ n))
    (h : ConvF Φ Ψ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, GoodF (stepC0^[x] (gr (n : ℂ)⁻¹ (Φ n))) := by
  have h1 : ∀ᶠ n in atTop, ∀ i ∈ range (k + 1), GoodF (opI0^[i] (Φ n)) := by
    rw [eventually_all_finset]
    intro i _
    refine eventually_good (k := k) (fun n j hj s => ?_) (convF_iter h i)
    exact opI0_iter_supp (hs n) i j (by omega) s
  filter_upwards [h1] with n hn x
  rw [stepC0_iter_gr (hs n)]
  exact (GoodF.sum _ fun i hi => (hn i hi).smul _).gr _

private lemma valE_gr (c : ℂ) (Φ : Fam) : valE (gr c Φ) = valE Φ := by
  simp [valE, gr]

private lemma evF_zero (Φ : Fam) : evF Φ 0 () 0 = valE Φ := by
  unfold evF ev valE
  refine tsum_congr fun b => ?_
  have h : EB b (0 : Fin (0 + 1) → ℕ) = 1 := by
    unfold EB
    have h1 : ∏ i : Fin (0 + 1), ((0 : Fin (0 + 1) → ℕ) i + 1).ascFactorial (b i) =
        (∑ i : Fin (0 + 1), ((0 : Fin (0 + 1) → ℕ) i + 1)).ascFactorial (∑ i, b i) := by
      simp
    rw [h1]
    refine div_self ?_
    exact_mod_cast (ascFactorial_pos_of_pos (by simp)).ne'
  rw [h, mul_one]

/-! ## The limit -/

private lemma run_lim (k : ℕ) : ∀ (r : ℕ) (y : Fin r → ℝ) (ξ : Fin r → ℤ) (m : ℕ → Fin r → ℕ),
    (∀ i, 0 < y i) → (∀ i, ξ i ≠ 0) → (∀ᶠ n in atTop, StrictAnti (m n)) →
    (∀ i, Tendsto (fun n => (m n i : ℝ) / n) atTop (𝓝 (y i))) →
    ∀ (y₀ : ℝ) (M : ℕ → ℕ), Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 y₀) →
    (∀ᶠ n in atTop, ∀ i, m n i ≤ M n) →
    ∀ (Φ : ℕ → Fam) (Ψ : Fam), (∀ n, SuppLe k (Φ n)) → ConvF Φ Ψ →
    ∀ F : ℕ → FFam, (∀ᶠ n in atTop, Agree (M n) (F n) (evF (gr (n : ℂ)⁻¹ (Φ n)))) →
    Tendsto (fun n : ℕ => (n : ℂ) ^ r * runAvg (Wt (m n) ξ) (M n) (F n) 0 () 0) atTop
      (𝓝 (valE (runL k y₀ (List.ofFn fun i => (ξ i, y i)) Ψ))) := by
  intro r
  induction r with
  | zero =>
    intro y ξ m _ _ _ _ y₀ M hM _ Φ Ψ hs hΦ F hF
    rw [List.ofFn_zero, runL]
    refine (tendsto_valE (convF_blockF (k := k) hM hΦ)).congr' ?_
    filter_upwards [hF, eventually_good_iter hs hΦ] with n hFn hg
    have hW : ∀ N, Wt (m n) ξ N = fun _ => 1 := fun N => by funext l; simp [Wt]
    have h1 := runAvg_add (Wt (m n) ξ) 0 (M n) (F n)
    rw [zero_add] at h1
    have h2 := agree_runB (W := Wt (m n) ξ) 0 (M n) (F n) _ hg (fun N _ _ => hW N)
      (by rw [zero_add]; exact hFn)
    rw [zero_add] at h2
    rw [pow_zero, one_mul, h1, runAvg, h2 0 () 0 (by simp), evF_zero, stepC0_iter_gr (hs n), valE_gr]
  | succ r ih =>
    intro y ξ m hy hξ hanti hm y₀ M hM hle Φ Ψ hs hΦ F hF
    rw [List.ofFn_succ, runL]
    have htop : Tendsto (fun n => m n 0) atTop atTop := tendsto_atTop_of_ratio (hy 0) (hm 0)
    let X : ℕ → Fam := fun n => blockF k (n : ℂ)⁻¹ (M n - m n 0) (Φ n)
    have hdiff : Tendsto (fun n => ((M n - m n 0 : ℕ) : ℝ) / n) atTop (𝓝 (y₀ - y 0)) := by
      refine (hM.sub (hm 0)).congr' ?_
      filter_upwards [hle] with n hn
      rw [Nat.cast_sub (hn 0), sub_div]
    have hX : ConvF X (expI0 k (y₀ - y 0) Ψ) := convF_blockF hdiff hΦ
    have hXs : ∀ n, SuppLe k (X n) := fun n => (hs n).blockF _ _
    let G : ℕ → FFam := fun n => runB (Wt (m n) ξ) (M n - m n 0) (M n) (F n)
    let F' : ℕ → FFam := fun n => (n : ℂ) • avg (m n 0) (Wt (m n) ξ (m n 0)) (G n)
    have hM' : Tendsto (fun n => ((m n 0 - 1 : ℕ) : ℝ) / n) atTop (𝓝 (y 0)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 := (hm 0).sub h1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [htop.eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, sub_div, Nat.cast_one]
    have hW0 : ∀ n, StrictAnti (m n) → Wt (m n) ξ (m n 0) = fun l => zeta (ξ 0) (m n 0) ^ l := by
      intro n ha
      funext l
      rw [Wt, Fin.prod_univ_succ, if_pos rfl, prod_eq_one, mul_one]
      intro i _
      exact if_neg (ha (Fin.succ_pos i)).ne'
    have hF' : ∀ᶠ n in atTop, Agree (m n 0 - 1) (F' n)
        (evF (gr (n : ℂ)⁻¹ (stepUN (ξ 0) n (m n 0) (X n)))) := by
      filter_upwards [hF, eventually_good_iter hs hΦ, hanti, hle, eventually_ge_atTop 1,
        htop.eventually_ge_atTop (64 * (k + 3) * (ξ 0).natAbs), htop.eventually_ge_atTop 1]
        with n hFn hg ha hl hn hbig hm1
      have hMx : m n 0 + (M n - m n 0) = M n := by have := hl 0; omega
      have hG : Agree (m n 0) (G n) (evF (gr (n : ℂ)⁻¹ (X n))) := by
        have h := agree_runB (W := Wt (m n) ξ) (m n 0) (M n - m n 0) (F n) _ hg
          (fun N h1 _ => ?_) (by rw [hMx]; exact hFn)
        · rw [hMx, stepC0_iter_gr (hs n)] at h; exact h
        · funext l
          refine prod_eq_one fun i _ => if_neg ?_
          have := ha.antitone (Fin.zero_le i); omega
      have hgX : GoodF (gr (n : ℂ)⁻¹ (X n)) := by
        have := hg (M n - m n 0); rwa [stepC0_iter_gr (hs n)] at this
      obtain ⟨N, hN⟩ : ∃ N, m n 0 = N + 1 := ⟨m n 0 - 1, by omega⟩
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h := agree_stepC (hξ 0) hgX ((hXs n).gr _) (N := N) (by rw [← hN]; exact hbig)
        (by rw [← hN]; exact hG)
      rw [← hN, stepC_gr (by omega), evF_smul] at h
      have hN' : m n 0 - 1 = N := by omega
      rw [hN']
      intro j t g hgg
      have h3 := h j t g hgg
      change (n : ℂ) * avg (m n 0) (Wt (m n) ξ (m n 0)) (G n) j t g = _
      rw [hW0 n ha, h3]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hn0]
    have hlim := ih (fun i => y i.succ) (fun i => ξ i.succ) (fun n i => m n i.succ)
      (fun i => hy _) (fun i => hξ _)
      (hanti.mono fun n ha i j hij => ha (Fin.succ_lt_succ_iff.mpr hij)) (fun i => hm _)
      (y 0) (fun n => m n 0 - 1) hM'
      (hanti.mono fun n ha i => by have := ha (Fin.succ_pos i); omega)
      (fun n => stepUN (ξ 0) n (m n 0) (X n)) (opU (ξ 0) (y 0) (expI0 k (y₀ - y 0) Ψ))
      (fun n => (hXs n).stepUN _ _ _) (convF_stepUN (hξ 0) (hy 0) (hm 0) hX) F' hF'
    refine hlim.congr' ?_
    filter_upwards [hanti, hle, htop.eventually_ge_atTop 1] with n ha hl hm1
    obtain ⟨N, hN⟩ : ∃ N, m n 0 = N + 1 := ⟨m n 0 - 1, by omega⟩
    have hMx : m n 0 + (M n - m n 0) = M n := by have := hl 0; omega
    have h1 := runAvg_add (Wt (m n) ξ) (m n 0) (M n - m n 0) (F n)
    rw [hMx] at h1
    have h2 : runAvg (Wt (m n) ξ) (m n 0) (G n) =
        runAvg (Wt (m n) ξ) (m n 0 - 1) (avg (m n 0) (Wt (m n) ξ (m n 0)) (G n)) := by
      rw [hN]; rfl
    have h3 : runAvg (Wt (m n) ξ) (m n 0 - 1) (F' n) =
        runAvg (Wt (fun i : Fin r => m n i.succ) fun i => ξ i.succ) (m n 0 - 1) (F' n) := by
      refine runAvg_congr _ _ fun N' h4 h5 => ?_
      funext l
      rw [Wt, Fin.prod_univ_succ, if_neg (by omega), one_mul, Wt]
    rw [← h3, h1]
    change _ = _ * runAvg (Wt (m n) ξ) (m n 0) (G n) 0 () 0
    rw [h2]
    simp only [F', runAvg_smul]
    change (n : ℂ) ^ r * ((n : ℂ) * runAvg _ _ _ 0 () 0) = _
    rw [pow_succ]; ring

private lemma ffamOf_eq_evF {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) :
    ffamOf k c = evF (famOf k c) := by
  funext j s g
  unfold ffamOf evF ev
  by_cases h : j = k
  · rw [dif_pos h, tsum_eq_single 0]
    · simp [famOf, h, EB]
    · intro b hb; simp [famOf, h, hb]
  · rw [dif_neg h]; simp [famOf, h]

private lemma dec_famOf {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (j : ℕ) (s : Slots j) :
    Dec (famOf k c j s) := by
  intro R _
  by_cases h : j = k
  · refine ⟨‖c (h ▸ patOf j s)‖, fun b => ?_⟩
    by_cases hb : b = 0
    · subst hb; simp [famOf, h]
    · simp only [famOf, dif_pos h, if_neg hb, norm_zero]
      have : 0 ≤ R⁻¹ := by positivity
      positivity
  · exact ⟨0, fun b => by simp [famOf, h]⟩

theorem hasLim_limM {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (y : Fin r → ℝ)
    (h0 : ∀ i, 0 < y i) (ξ : Fin r → ℤ) (hξ : ∀ i, ξ i ≠ 0) (m : ℕ → Fin r → ℕ)
    (hm : PosSeq y m) :
    HasLim c m ξ (limM k c (List.ofFn fun i => (ξ i, y i))) := by
  have hs : SuppLe k (famOf k c) := fun j hj s => by
    funext b; exact dif_neg (by omega)
  have h := run_lim k r y ξ m h0 hξ hm.anti hm.lim 1 (fun n => n)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_self (by exact_mod_cast (by omega : n ≠ 0))).symm))
    (hm.lt.mono fun n hn i => (hn i).le) (fun _ => famOf k c) (famOf k c) (fun _ => hs)
    (convF_const (dec_famOf c)) (fun n => evF (gr (n : ℂ)⁻¹ (famOf k c)))
    (Eventually.of_forall fun n j t g _ => rfl)
  refine h.congr' ?_
  filter_upwards [hm.pos, hm.lt, eventually_ge_atTop 1] with n h1 h2 hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hgr : gr (n : ℂ)⁻¹ (famOf k c) = ((n : ℂ)⁻¹) ^ k • famOf k c := by
    funext j s
    by_cases hj : j = k
    · subst hj; rfl
    · have : famOf k c j s = 0 := by funext b; simp [famOf, hj]
      simp only [gr, Pi.smul_apply, this, smul_zero]
  rw [Fhat_eq_runAvg c (m n) ξ h1 fun i => (h2 i).le, ffamOf_eq_evF, hgr, evF_smul, runAvg_smul]
  change (n : ℂ) ^ r * (((n : ℂ)⁻¹) ^ k * runAvg _ _ _ 0 () 0) = _
  rw [← mul_assoc, zpow_sub₀ hn0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-! ## Linearity in the coefficient vector -/

private lemma Fhat_eq_sum {k n r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (m : Fin r → ℕ)
    (ξ : Fin r → ℤ) :
    Fhat n c m ξ = ∑ α, c α * Fhat n (Pi.single α 1) m ξ := by
  have h : ∀ α : Equiv.Perm (Fin k), ∀ σ : Equiv.Perm (Fin n),
      ∑ pat, (Pi.single α (1 : ℂ) : Equiv.Perm (Fin k) → ℂ) pat *
        (LehmerHomomesy.occClassical pat σ : ℂ) = (LehmerHomomesy.occClassical α σ : ℂ) := by
    intro α σ
    rw [sum_eq_single α (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, one_mul]
  simp only [Fhat, h, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Positions with limits in `(0, 1)`, given by rounding down. -/
theorem posSeq_floor {r : ℕ} (y : Fin r → ℝ) (hy : StrictAnti y) (h0 : ∀ i, 0 < y i)
    (h1 : ∀ i, y i < 1) : PosSeq y fun n i => ⌊y i * n⌋₊ := by
  have hlim : ∀ i, Tendsto (fun n : ℕ => (⌊y i * n⌋₊ : ℝ) / n) atTop (𝓝 (y i)) := fun i =>
    (tendsto_nat_floor_mul_div_atTop (h0 i).le).comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_, hlim⟩
  · have h : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin r, i < j → ⌊y j * n⌋₊ < ⌊y i * n⌋₊ := by
      rw [eventually_all]; intro i
      rw [eventually_all]; intro j
      rw [eventually_imp_distrib_left]; intro hij
      filter_upwards [(hlim j).eventually_lt (hlim i) (hy hij), eventually_ge_atTop 1] with n hn hn1
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
      exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hn
    exact h.mono fun n hn i j hij => hn i j hij
  · rw [eventually_all]; intro i
    exact (tendsto_atTop_of_ratio (h0 i) (hlim i)).eventually_ge_atTop 1
  · rw [eventually_all]; intro i
    filter_upwards [(hlim i).eventually_lt_const (h1 i), eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    exact_mod_cast (div_lt_one hpos).mp hn

theorem limM_eq_sum {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (y : Fin r → ℝ)
    (hy : StrictAnti y) (h0 : ∀ i, 0 < y i) (h1 : ∀ i, y i < 1)
    (ξ : Fin r → ℤ) (hξ : ∀ i, ξ i ≠ 0) :
    limM k c (List.ofFn fun i => (ξ i, y i)) =
      ∑ α, c α * limM k (Pi.single α 1) (List.ofFn fun i => (ξ i, y i)) := by
  have hm := posSeq_floor y hy h0 h1
  have h2 := hasLim_limM c y h0 ξ hξ _ hm
  have h3 := tendsto_finsetSum (univ : Finset (Equiv.Perm (Fin k))) fun α _ =>
    (hasLim_limM (Pi.single α 1) y h0 ξ hξ _ hm).const_mul (c α)
  refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
  rw [Fhat_eq_sum c, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end LehmerLim
