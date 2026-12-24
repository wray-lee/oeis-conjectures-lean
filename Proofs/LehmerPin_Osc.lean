import Proofs.LehmerPin_Tail

/-!
# High frequencies

Two motions of the last `d` letters with frequencies `a - M` and `M`, multiplied by `M`, tend to a sum
of merged letters (`tendsto_dmt`). When the frequency of one of the last letters also tends to
infinity, only the terms that merge this letter remain (`tendsto_lamD`).
-/

open Finset Module Filter Topology MeasureTheory

namespace LehmerLim

/-- The last `d` slots. -/
def lastS (k d : ℕ) : Finset (Fin k) := univ.filter fun u => k ≤ u + d

lemma mem_lastS {k d : ℕ} {u : Fin k} : u ∈ lastS k d ↔ k ≤ u + d := by simp [lastS]

/-- The limit functional of two high frequencies. -/
noncomputable def lamD {k : ℕ} (d : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (χ : Fin k → ℝ → ℂ) (a : ℤ) : ℂ :=
  ∑ q ∈ lastS k d, ∑ v ∈ univ \ lastS k d, Mg c v q (fun x => χ q x * χ v x * ch a x) χ

/-- The merges of the letter `q` with the letters that are not among the last `d` ones. -/
noncomputable def mrgD {k : ℕ} (d : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (χ : Fin k → ℝ → ℂ) (q : Fin k)
    (a : ℤ) : ℂ :=
  ∑ v ∈ univ \ lastS k d, Mg c v q (fun x => χ v x * ch a x) χ

lemma Mg_neg {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (f : ℝ → ℂ) (χ : Fin k → ℝ → ℂ) :
    Mg c p q (fun x => -f x) χ = -Mg c p q f χ := by
  unfold Mg
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

lemma dmt_two {k : ℕ} (d : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (l h : ℤ) (χ : Fin k → ℝ → ℂ) :
    dmt d l (dmt d h (dfunOf k c)) k χ = ∑ u ∈ lastS k d, ∑ u' ∈ lastS k d,
      Tc c (Function.update (Function.update χ u (opA l (χ u))) u'
        (opA h (Function.update χ u (opA l (χ u)) u'))) := by
  unfold dmt lastS
  rw [sum_filter]
  refine sum_congr rfl fun u _ => if_congr Iff.rfl ?_ rfl
  rw [sum_filter]
  exact sum_congr rfl fun u' _ => if_congr Iff.rfl (dite_eq_left rfl) rfl

/-- Two motions of high frequency. -/
theorem tendsto_dmt {k : ℕ} (d : ℕ) (c : Equiv.Perm (Fin k) → ℂ) {χ : Fin k → ℝ → ℂ}
    (hχ : ∀ i, Smooth (χ i)) (a : ℤ) {M : ℕ → ℤ} (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      dmt d (a - M n) (dmt d (M n) (dfunOf k c)) k χ) atTop (𝓝 (-lamD d c χ a)) := by
  have h1 : ∀ i, ContDiff ℝ 1 (χ i) := fun i => (hχ i).of_le (by simp)
  have h2 : ∀ i, ContDiff ℝ 1 (deriv (χ i)) := fun i => (deriv_smooth (hχ i)).of_le (by simp)
  have hne := eventually_ne hM
  have hne' := eventually_ne (tendsto_abs_sub a hM)
  -- both motions act on the slot `u`
  have own : ∀ u, Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      Tc c (Function.update χ u (opA (M n) (opA (a - M n) (χ u))))) atTop
      (𝓝 (-∑ v ∈ univ \ {u}, Mg c v u (fun x => χ u x * χ v x * ch a x) χ)) := by
    intro u
    have h := tendsto_own_gen c a u (g := fun x => -χ u x) (g0 := fun x => -deriv (χ u) x)
      (g1 := deriv (χ u)) (h1 u).neg (h2 u).neg (h2 u) χ h1 hM
    have e : ∑ v ∈ univ \ {u}, Mg c v u (fun x => -χ u x * χ v x * ch a x) χ =
        -∑ v ∈ univ \ {u}, Mg c v u (fun x => χ u x * χ v x * ch a x) χ := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← Mg_neg]
      congr 1; funext x; ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [hne'] with n hn
    congr 5
    funext x
    rw [opA_eq hn (hχ u)]
    ring
  -- the motions act on different slots
  have pair : ∀ u u', u' ≠ u → Tendsto (fun n => (2 * Real.pi * Complex.I * M n : ℂ) *
      Tc c (Function.update (Function.update χ u (opA (a - M n) (χ u))) u' (opA (M n) (χ u')))) atTop
      (𝓝 (Mg c u' u (fun x => χ u x * χ u' x * ch a x) χ)) := by
    intro u u' huu
    have h := tendsto_pair_gen c a huu (f := fun x => -χ u' x) (f0 := fun x => -deriv (χ u') x)
      (f1 := deriv (χ u')) (g := fun x => -χ u x) (g0 := fun x => -deriv (χ u) x)
      (g1 := deriv (χ u)) (h1 u').neg (h2 u').neg (h2 u') (h1 u).neg (h2 u).neg (h2 u) χ h1 hM
    have e : (fun x => -χ u' x * -χ u x * ch a x) = fun x => χ u x * χ u' x * ch a x := by
      funext x; ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [hne, hne'] with n hn hn'
    rw [Bc, Function.update_comm huu]
    congr 3
    · congr 1
      funext x
      rw [opA_eq hn' (hχ u)]
      ring
    · funext x
      rw [opA_eq hn (hχ u')]
      ring
  have hsum : -lamD d c χ a = ∑ u ∈ lastS k d, ∑ u' ∈ lastS k d,
      if u' = u then -∑ v ∈ univ \ {u}, Mg c v u (fun x => χ u x * χ v x * ch a x) χ
        else Mg c u' u (fun x => χ u x * χ u' x * ch a x) χ := by
    unfold lamD
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [← add_sum_erase _ _ hu, if_pos rfl, sum_congr rfl fun u' hu' => if_neg (ne_of_mem_erase hu')]
    have hs : (univ \ {u} : Finset (Fin k)) = (univ \ lastS k d) ∪ (lastS k d).erase u := by
      ext v
      by_cases hv : v = u
      · subst hv; simp [hu]
      · by_cases hv' : v ∈ lastS k d <;> simp [hv, hv']
    rw [hs, sum_union]
    · ring
    · rw [Finset.disjoint_left]
      intro v hv hv'
      exact (mem_sdiff.mp hv).2 (mem_of_mem_erase hv')
  rw [hsum]
  simp only [dmt_two, mul_sum]
  refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun u' _ => ?_
  by_cases huu : u' = u
  · subst huu
    rw [if_pos rfl]
    simpa only [Function.update_self, Function.update_idem] using own u'
  · rw [if_neg huu]
    simpa only [Function.update_of_ne huu] using pair u u' huu

/-- A high frequency at a letter that is not merged. -/
lemma tendsto_spect {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {v q p : Fin k} (hpv : p ≠ v) (hpq : p ≠ q)
    {f : ℝ → ℂ} (hf : Continuous f) {χ : Fin k → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) (a : ℤ)
    {M : ℕ → ℤ} (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => Mg c v q (fun x => f x * ch (a - M n) x) (Function.update χ p (ch (M n))))
      atTop (𝓝 0) := by
  have hK : BM fun w : Fin k → ℝ => (c (ordAdj v q (-1) w) - c (ordAdj v q 1 w)) *
      (f (w v) * ∏ i ∈ (univ \ {v, q}).erase p, χ i (w i)) :=
    ((BM_ordAdj c v q (-1)).sub (BM_ordAdj c v q 1)).mul
      (BM.of_continuous ((hf.comp (continuous_apply v)).mul
        (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i))))
  refine (osc_gen p hK (R := fun n w => ch (a - M n) (w v)) (B' := 1)
    (fun n => ((continuous_ch _).comp (continuous_apply v)).measurable)
    (fun n w _ => (norm_ch _ _).le) (fun n w t => by simp only [Function.update_of_ne hpv.symm])
    hM).congr fun n => ?_
  rw [Mg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hp : p ∈ (univ \ {v, q} : Finset (Fin k)) := by simp [hpv, hpq]
  simp only
  have hpr : ∏ i ∈ (univ \ {v, q}).erase p, Function.update χ p (ch (M n)) i (w i) =
      ∏ i ∈ (univ \ {v, q}).erase p, χ i (w i) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [← mul_prod_erase _ (fun i => Function.update χ p (ch (M n)) i (w i)) hp, Function.update_self,
    hpr]
  ring

/-- The letter `q` does not enter the integral when it is merged. -/
lemma Mg_update {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (v q : Fin k) (f φ : ℝ → ℂ)
    (χ : Fin k → ℝ → ℂ) : Mg c v q f (Function.update χ q φ) = Mg c v q f χ := by
  unfold Mg
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne]
  rintro rfl
  simp at hi

/-- The frequency of the letter `q` tends to infinity and the total frequency `a` is fixed. -/
theorem tendsto_lamD {k : ℕ} (d : ℕ) (c : Equiv.Perm (Fin k) → ℂ) {χ : Fin k → ℝ → ℂ}
    (hχ : ∀ i, Continuous (χ i)) {q : Fin k} (hq : q ∈ lastS k d) (a : ℤ) {M : ℕ → ℤ}
    (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => lamD d c (Function.update χ q (ch (M n))) (a - M n)) atTop
      (𝓝 (mrgD d c χ q a)) := by
  have hne : ∀ {u v : Fin k}, u ∈ lastS k d → v ∈ univ \ lastS k d → v ≠ u :=
    fun {u v} hu hv h => (mem_sdiff.mp hv).2 (h ▸ hu)
  -- the terms that merge `q` do not depend on `n`
  have h1 : ∀ n, ∑ v ∈ univ \ lastS k d, Mg c v q (fun x => Function.update χ q (ch (M n)) q x *
      Function.update χ q (ch (M n)) v x * ch (a - M n) x) (Function.update χ q (ch (M n))) =
      mrgD d c χ q a := by
    intro n
    unfold mrgD
    refine sum_congr rfl fun v hv => ?_
    have e : (fun x => Function.update χ q (ch (M n)) q x *
        Function.update χ q (ch (M n)) v x * ch (a - M n) x) = fun x => χ v x * ch a x := by
      funext x
      rw [Function.update_self, Function.update_of_ne (hne hq hv), mul_right_comm, ch_mul,
        add_sub_cancel, mul_comm]
    rw [Mg_update, e]
  -- the other terms tend to zero
  have h2 : ∀ u ∈ (lastS k d).erase q, Tendsto (fun n => ∑ v ∈ univ \ lastS k d,
      Mg c v u (fun x => Function.update χ q (ch (M n)) u x * Function.update χ q (ch (M n)) v x *
        ch (a - M n) x) (Function.update χ q (ch (M n)))) atTop (𝓝 0) := by
    intro u hu
    have huq := ne_of_mem_erase hu
    have h3 : ∀ v ∈ univ \ lastS k d, Tendsto (fun n => Mg c v u (fun x =>
        Function.update χ q (ch (M n)) u x * Function.update χ q (ch (M n)) v x * ch (a - M n) x)
          (Function.update χ q (ch (M n)))) atTop (𝓝 0) := by
      intro v hv
      have h4 := tendsto_spect c (hne hq hv).symm huq.symm (f := fun x => χ u x * χ v x)
        ((hχ u).mul (hχ v)) hχ a hM
      simp only [Function.update_of_ne huq, Function.update_of_ne (hne hq hv)]
      exact h4
    simpa using tendsto_finsetSum _ h3
  have h5 := (tendsto_const_nhds (x := mrgD d c χ q a) (f := atTop (α := ℕ))).add
    (tendsto_finsetSum _ h2)
  rw [sum_const_zero, add_zero] at h5
  refine h5.congr fun n => ?_
  rw [lamD, ← add_sum_erase _ _ hq, h1 n]

end LehmerLim
