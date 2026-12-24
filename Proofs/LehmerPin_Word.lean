import Proofs.LehmerPin_Alg
import Proofs.LehmerPin_Den
import Proofs.LehmerDen_Kap
import Proofs.LehmerDen_Right

/-!
# The limit functional on characters

A functional of densities is evaluated at characters. The operators of `dRunB` become the insertions
`insW` and the motions `motW`, which satisfy the relations `Ops`.
-/

open Finset Module

namespace LehmerLim

/-- Functions of finite sequences of frequencies. -/
abbrev Wv : Type := (j : ℕ) → (Fin j → ℤ) → ℂ

/-- Insertion of a letter with frequency `η`, for sequences of length less than `k`. -/
noncomputable def insW (k : ℕ) (η : ℤ) : End ℂ Wv where
  toFun v j a := if j < k then v (j + 1) (Fin.cons η a) else 0
  map_add' v w := by
    funext j a; by_cases h : j < k <;> simp [h]
  map_smul' c v := by
    funext j a; by_cases h : j < k <;> simp [h]

/-- Motion of all letters with frequency `ξ`. -/
noncomputable def motW (ξ : ℤ) : End ℂ Wv where
  toFun v j a := ∑ u : Fin j, (ξ : ℂ)⁻¹ *
    ((a u : ℂ) * v j a - ((a u + ξ : ℤ) : ℂ) * v j (Function.update a u (a u + ξ)))
  map_add' v w := by
    funext j a
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  map_smul' c v := by
    funext j a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun u _ => by ring

lemma insW_apply (k : ℕ) (η : ℤ) (v : Wv) (j : ℕ) (a : Fin j → ℤ) :
    insW k η v j a = if j < k then v (j + 1) (Fin.cons η a) else 0 := rfl

lemma motW_apply (ξ : ℤ) (v : Wv) (j : ℕ) (a : Fin j → ℤ) :
    motW ξ v j a = ∑ u : Fin j, (ξ : ℂ)⁻¹ *
      ((a u : ℂ) * v j a - ((a u + ξ : ℤ) : ℂ) * v j (Function.update a u (a u + ξ))) := rfl

/-- The relations between insertions and motions. -/
theorem ops_W (k : ℕ) : Ops (insW k 0) (insW k) motW where
  zero := rfl
  comm ξ hξ η := by
    refine LinearMap.ext fun v => funext fun j => funext fun a => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, motW_apply, insW_apply]
    by_cases h : j < k
    · simp only [h, if_true]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
      ring
    · simp [h]

lemma insW_nilpotent (k : ℕ) : insW k 0 ^ (k + 1) = 0 := by
  have key : ∀ (h : ℕ) (v : Wv) (j : ℕ) (a : Fin j → ℤ), k ≤ j + h →
      (insW k 0 ^ (h + 1)) v j a = 0 := by
    intro h
    induction h with
    | zero => intro v j a hj; rw [zero_add, pow_one, insW_apply, if_neg (by omega)]
    | succ h ih =>
      intro v j a hj
      rw [pow_succ', Module.End.mul_apply, insW_apply]
      split_ifs with h1
      · exact ih v (j + 1) _ (by omega)
      · rfl
  refine LinearMap.ext fun v => funext fun j => funext fun a => ?_
  exact key k v j a (by omega)

/-- The word of operators for the list of pairs (frequency, position), from `y₀` down to `b`. -/
noncomputable def wRun (k : ℕ) (b : ℝ) : ℝ → List (ℤ × ℝ) → Wv → Wv
  | y₀, [], v => ex (insW k 0) ((y₀ - b : ℝ) : ℂ) v
  | y₀, (ξ, y) :: l, v => wRun k b y l
      ((insW k ξ + (y : ℂ)⁻¹ • motW ξ) (ex (insW k 0) ((y₀ - y : ℝ) : ℂ) v))

/-! ### Functionals of densities at characters -/

/-- The values of a functional at characters. -/
noncomputable def toW (F : DFun) : Wv := fun j a => F j fun i => ch (a i)

/-- Linearity in each slot, for smooth densities. -/
def SlotLin (F : DFun) : Prop := ∀ (j : ℕ) (q : Fin j) (χ : Fin j → ℝ → ℂ), (∀ i, Smooth (χ i)) →
  ∀ (a b : ℂ) (f g : ℝ → ℂ), Smooth f → Smooth g →
    F j (Function.update χ q fun x => a * f x + b * g x) =
      a * F j (Function.update χ q f) + b * F j (Function.update χ q g)

lemma smooth_upd {j : ℕ} {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Smooth (χ i)) (q : Fin j) {f : ℝ → ℂ}
    (hf : Smooth f) : ∀ i, Smooth (Function.update χ q f i) := by
  intro i
  rcases eq_or_ne i q with rfl | h
  · simpa using hf
  · simpa [h] using hχ i

lemma opA_lin (ξ : ℤ) (a b : ℂ) {f g : ℝ → ℂ} (hf : Smooth f) (hg : Smooth g) :
    opA ξ (fun x => a * f x + b * g x) = fun x => a * opA ξ f x + b * opA ξ g x := by
  funext x
  have d1 := ((hf.mul (kap_smooth ξ)).differentiable (by simp)) x
  have d2 := ((hg.mul (kap_smooth ξ)).differentiable (by simp)) x
  have h := ((d1.hasDerivAt.const_mul a).add (d2.hasDerivAt.const_mul b)).deriv
  have e : (fun t => (a * f t + b * g t) * kap ξ t) =
      fun t => a * (f t * kap ξ t) + b * (g t * kap ξ t) := by funext t; ring
  unfold opA
  rw [e]
  refine (congrArg Neg.neg h).trans ?_
  change -(a * deriv (fun t => f t * kap ξ t) x + b * deriv (fun t => g t * kap ξ t) x) = _
  ring

/-- A motion of a character. -/
lemma opA_ch_eq {ξ : ℤ} (hξ : ξ ≠ 0) (η : ℤ) : opA ξ (ch η) =
    fun x => ((ξ : ℂ)⁻¹ * η) * ch η x + (-((ξ : ℂ)⁻¹ * ((η + ξ : ℤ) : ℂ))) * ch (η + ξ) x := by
  funext x
  have hx : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have e : (fun t => ch η t * kap ξ t) = fun t => (ch η t - ch (η + ξ) t) /
      (2 * Real.pi * Complex.I * ξ) := by
    funext t; rw [kap, ← ch_mul]; ring
  have hd := (((hasDerivAt_ch η x).sub (hasDerivAt_ch (η + ξ) x)).div_const
    (2 * Real.pi * Complex.I * ξ : ℂ)).deriv
  have hd' : deriv (fun t => (ch η t - ch (η + ξ) t) / (2 * Real.pi * Complex.I * ξ : ℂ)) x =
    (-(2 * Real.pi * Complex.I * η) * ch η x -
      -(2 * Real.pi * Complex.I * (η + ξ : ℤ)) * ch (η + ξ) x) /
        (2 * Real.pi * Complex.I * ξ) := hd
  unfold opA
  rw [e, hd']
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma SlotLin.dcons {F : DFun} (h : SlotLin F) {φ : ℝ → ℂ} (hφ : Smooth φ) :
    SlotLin (LehmerLim.dcons φ F) := by
  intro j q χ hχ a b f g hf hg
  unfold LehmerLim.dcons
  simp only [Fin.cons_update]
  refine h (j + 1) q.succ (Fin.cons φ χ) (fun i => ?_) a b f g hf hg
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using hφ
  · simpa using hχ i

lemma SlotLin.iter {F : DFun} (h : SlotLin F) : ∀ n : ℕ, SlotLin (dI0^[n] F)
  | 0 => h
  | n + 1 => by rw [Function.iterate_succ_apply']; exact (h.iter n).dcons contDiff_const

lemma SlotLin.dExp {F : DFun} (h : SlotLin F) (K : ℕ) (s : ℝ) : SlotLin (LehmerLim.dExp K s F) := by
  intro j q χ hχ a b f g hf hg
  unfold LehmerLim.dExp
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [h.iter n j q χ hχ a b f g hf hg]; ring

lemma SlotLin.dU {F : DFun} (h : SlotLin F) (ξ : ℤ) (y : ℝ) : SlotLin (LehmerLim.dU ξ y F) := by
  intro j q χ hχ a b f g hf hg
  have h1 := h.dcons (ch_smooth ξ) j q χ hχ a b f g hf hg
  unfold LehmerLim.dcons at h1
  have h2 : ∀ u : Fin j, F j (Function.update (Function.update χ q fun x => a * f x + b * g x) u
      (opA ξ (Function.update χ q (fun x => a * f x + b * g x) u))) =
      a * F j (Function.update (Function.update χ q f) u (opA ξ (Function.update χ q f u))) +
        b * F j (Function.update (Function.update χ q g) u (opA ξ (Function.update χ q g u))) := by
    intro u
    rcases eq_or_ne u q with rfl | huq
    · simp only [Function.update_self, Function.update_idem]
      rw [opA_lin ξ a b hf hg]
      exact h j u χ hχ a b _ _ (opA_smooth ξ hf) (opA_smooth ξ hg)
    · simp only [Function.update_of_ne huq]
      rw [Function.update_comm huq.symm, Function.update_comm huq.symm,
        Function.update_comm huq.symm]
      exact h j q _ (smooth_upd hχ u (opA_smooth ξ (hχ u))) a b f g hf hg
  unfold LehmerLim.dU
  rw [h1, sum_congr rfl fun u _ => h2 u, sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

lemma slotLin_dfunOf (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : SlotLin (dfunOf k c) := by
  intro j q χ hχ a b f g hf hg
  by_cases hj : j = k
  · subst hj
    simp only [dfunOf_self]
    exact Tc_lin c q χ (fun i => (hχ i).continuous) a b hf.continuous hg.continuous
  · simp only [dfunOf, dite_eq_right hj]
    ring

lemma toW_dcons {k : ℕ} {F : DFun} (hF : Good k F) (η : ℤ) :
    toW (dcons (ch η) F) = insW k η (toW F) := by
  funext j a
  rw [insW_apply]
  unfold toW dcons
  split_ifs with h
  · congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp
  · exact hF.supp _ _ (by omega)

lemma dcons_ch_zero (F : DFun) : dcons (ch 0) F = dI0 F := by
  have : ch 0 = fun _ => 1 := by funext x; simp [ch]
  rw [this]; rfl

lemma toW_iter {k : ℕ} {F : DFun} (hF : Good k F) (n : ℕ) :
    toW (dI0^[n] F) = (insW k 0 ^ n) (toW F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← dcons_ch_zero, toW_dcons (hF.iter n), ih, pow_succ',
      Module.End.mul_apply]

lemma toW_dExp {k : ℕ} {F : DFun} (hF : Good k F) (s : ℝ) :
    toW (dExp k s F) = ex (insW k 0) (s : ℂ) (toW F) := by
  rw [ex_eq_sum (insW_nilpotent k), LinearMap.sum_apply]
  funext j a
  rw [show ∀ G : ℕ → Wv, (∑ n ∈ range (k + 1), G n) j a = ∑ n ∈ range (k + 1), G n j a from fun G => by
    rw [Finset.sum_apply, Finset.sum_apply]]
  change ∑ n ∈ range (k + 1), (s : ℂ) ^ n / (n.factorial : ℂ) * toW (dI0^[n] F) j a = _
  refine sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, ← toW_iter hF n]
  rfl

lemma toW_dU {k : ℕ} {F : DFun} (hF : Good k F) (hL : SlotLin F) {ξ : ℤ} (hξ : ξ ≠ 0) (y : ℝ) :
    toW (dU ξ y F) = (insW k ξ + (y : ℂ)⁻¹ • motW ξ) (toW F) := by
  funext j a
  have h1 := congrFun (congrFun (toW_dcons hF ξ) j) a
  rw [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, ← h1, motW_apply]
  have h2 : ∀ u : Fin j, F j (Function.update (fun i => ch (a i)) u (opA ξ (ch (a u)))) =
      (ξ : ℂ)⁻¹ * ((a u : ℂ) * toW F j a -
        ((a u + ξ : ℤ) : ℂ) * toW F j (Function.update a u (a u + ξ))) := by
    intro u
    have e1 : Function.update (fun i => ch (a i)) u (ch (a u)) = fun i => ch (a i) :=
      Function.update_eq_self u _
    have e2 : Function.update (fun i => ch (a i)) u (ch (a u + ξ)) =
        fun i => ch (Function.update a u (a u + ξ) i) := by
      funext i
      rcases eq_or_ne i u with rfl | hi
      · simp
      · simp [hi]
    rw [opA_ch_eq hξ, hL j u _ (fun i => ch_smooth _) _ _ _ _ (ch_smooth _) (ch_smooth _), e1, e2]
    unfold toW
    ring
  rw [← sum_congr rfl fun u _ => h2 u]
  rfl

/-- The word of operators at characters. -/
theorem toW_dRunB (k : ℕ) (b : ℝ) : ∀ (l : List (ℤ × ℝ)) (y₀ : ℝ), (∀ q ∈ l, q.1 ≠ 0) →
    ∀ F : DFun, Good k F → SlotLin F → toW (dRunB k b y₀ l F) = wRun k b y₀ l (toW F)
  | [], y₀, _, F, hF, _ => toW_dExp hF _
  | (ξ, y) :: l, y₀, hl, F, hF, hL => by
    have hξ : ξ ≠ 0 := hl (ξ, y) List.mem_cons_self
    rw [dRunB, wRun, toW_dRunB k b l y (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
      ((hF.dExp k _).dU _ _) ((hL.dExp k _).dU _ _), toW_dU (hF.dExp k _) (hL.dExp k _) hξ,
      toW_dExp hF]

/-- The Fourier coefficients of the coefficient vector `c`. -/
noncomputable def fourW (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : Wv := toW (dfunOf k c)

/-- The total motion of all letters vanishes. -/
theorem motW_fourW (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    motW ξ (fourW k c) = 0 := by
  have h1 := toW_dU (good_dfunOf k c) (slotLin_dfunOf k c) hξ 1
  have h2 := toW_dcons (good_dfunOf k c) ξ
  have h3 : toW (dU ξ 1 (dfunOf k c)) = toW (dcons (ch ξ) (dfunOf k c)) := by
    funext j a
    unfold toW dU dcons
    refine add_eq_left.mpr (mul_eq_zero_of_right _ ?_)
    by_cases hj : j = k
    · subst hj
      simp only [dfunOf_self]
      exact sum_Tc_opA c hξ _ fun i => (ch_smooth _).of_le (by simp)
    · exact sum_eq_zero fun u _ => by simp only [dfunOf, dite_eq_right hj]
  rw [h3, h2, LinearMap.add_apply, left_eq_add, Complex.ofReal_one, inv_one, one_smul] at h1
  exact h1

/-- The limit functional of `PinData` as a value of a word of operators. -/
theorem dRunB_ch (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (b : ℝ) (l : List (ℤ × ℝ))
    (hl : ∀ q ∈ l, q.1 ≠ 0) (f g : ℤ) :
    dRunB k b 1 l (dfunOf k c) 2 ![ch f, ch g] = wRun k b 1 l (fourW k c) 2 ![f, g] := by
  rw [fourW, ← toW_dRunB k b l 1 hl _ (good_dfunOf k c) (slotLin_dfunOf k c)]
  unfold toW
  congr 1
  funext i
  fin_cases i <;> rfl

end LehmerLim
