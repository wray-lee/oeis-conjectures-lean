import Proofs.LehmerPin_Rel
import Proofs.LehmerDen_Jump

/-!
# The part of a coefficient vector that compares the last two letters

If the jumps of `c` along the last two slots depend only on the order of the other letters, then
`c` is a function `kapP c` of the other letters times the comparison of the last two letters, plus
functions that ignore one of the last two slots (`ord_split`). The states of `c` and of `kapP c` are
related by `pairRel`.
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The change of `c` when the letter `q` crosses the letter `v` upwards. -/
noncomputable def jmp {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (v q : Fin k) (w : Fin k → ℝ) : ℂ :=
  c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)

section
variable {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ} {q q' : Fin k}

lemma ordAdj_off {v : Fin k} (hv : v ≠ q) {w w' : Fin k → ℝ} (h : ∀ i, i ≠ q → w i = w' i)
    (t : ℤ) : ordAdj v q t w = ordAdj v q t w' := by
  unfold ordAdj
  congr 1
  funext i
  by_cases hi : i = q
  · rw [if_pos hi, if_pos hi, h v hv]
  · rw [if_neg hi, if_neg hi, h i hi]

lemma jmp_congr {v : Fin k} (hv : v ≠ q) {w w' : Fin k → ℝ} (h : ∀ i, i ≠ q → w i = w' i) :
    jmp c v q w = jmp c v q w' := by
  unfold jmp; rw [ordAdj_off hv h, ordAdj_off hv h]

lemma botC_congr {w w' : Fin k → ℝ} (h : ∀ i, i ≠ q → w i = w' i) :
    botC c q w = botC c q w' := by
  unfold botC
  congr 2
  funext i
  by_cases hi : i = q
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi, h i hi]

lemma inj_update {w : Fin k → ℝ} (hw : Function.Injective w) {s : ℝ} (hs : ∀ i, i ≠ q → w i ≠ s) :
    Function.Injective (Function.update w q s) := by
  intro i j hij
  by_cases hi : i = q <;> by_cases hj : j = q
  · rw [hi, hj]
  · subst hi; rw [Function.update_self, Function.update_of_ne hj] at hij
    exact absurd hij.symm (hs j hj)
  · subst hj; rw [Function.update_self, Function.update_of_ne hi] at hij
    exact absurd hij (hs i hi)
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
    exact hw hij

/-- The jumps of the letter `q` at the letters other than `q'` ignore both letters. -/
def Jin (c : Equiv.Perm (Fin k) → ℂ) (q q' : Fin k) : Prop :=
  ∀ v, v ≠ q → v ≠ q' → ∀ w w' : Fin k → ℝ, Function.Injective w → Function.Injective w' →
    (∀ i, i ≠ q → i ≠ q' → w i = w' i) → jmp c v q w = jmp c v q w'

/-- The value of `c` as a step function of the letter `q`, with the letter `q'` separated. -/
lemma step_two (hqq : q ≠ q') {w : Fin k → ℝ} (hw : Function.Injective w) :
    c (ordOf w) = (if w q' < w q then jmp c q' q w else 0) + botC c q w +
      ∑ v ∈ univ \ {q', q}, jmp c v q w * (if w v < w q then 1 else 0) := by
  have h1 : (univ : Finset (Fin k)) \ {q} = insert q' (univ \ {q', q}) := by
    ext i; simp only [mem_sdiff, mem_univ, true_and, mem_singleton, mem_insert]
    by_cases h : i = q'
    · simp [h, hqq.symm]
    · simp [h]
  rw [step_repr c q hw, h1, sum_insert (by simp)]
  unfold jmp
  split_ifs <;> ring

lemma exists_far (w w' : Fin k → ℝ) : ∃ t : ℝ, ∀ i, |w i| < t ∧ |w' i| < t := by
  refine ⟨1 + ∑ i, (|w i| + |w' i|), fun i => ?_⟩
  have h : |w i| + |w' i| ≤ ∑ i, (|w i| + |w' i|) :=
    single_le_sum (f := fun i => |w i| + |w' i|) (fun i _ => by positivity) (mem_univ i)
  constructor <;> linarith [abs_nonneg (w i), abs_nonneg (w' i)]

/-- Both letters `q` and `q'` can be ignored when they cross each other. -/
lemma jmp_pair (hqq : q ≠ q') (h1 : Jin c q q') (h2 : Jin c q' q) {w w' : Fin k → ℝ}
    (hw : Function.Injective w) (hw' : Function.Injective w')
    (hww : ∀ i, i ≠ q → i ≠ q' → w i = w' i) : jmp c q' q w = jmp c q' q w' := by
  obtain ⟨t, ht⟩ := exists_far w w'
  have ha : ∀ i, -t < w i ∧ w i < t := fun i => abs_lt.mp (ht i).1
  have ha' : ∀ i, -t < w' i ∧ w' i < t := fun i => abs_lt.mp (ht i).2
  -- the total change of `c` when `q` moves from the bottom to the top
  have key : ∀ u : Fin k → ℝ, Function.Injective u → (∀ i, -t < u i ∧ u i < t) →
      c (ordOf (Function.update u q t)) - c (ordOf (Function.update u q (-t))) =
        jmp c q' q u + ∑ v ∈ univ \ {q', q}, jmp c v q u := by
    intro u hu hut
    have i1 : Function.Injective (Function.update u q t) := inj_update hu fun i _ => (hut i).2.ne
    have i2 : Function.Injective (Function.update u q (-t)) :=
      inj_update hu fun i _ => (hut i).1.ne'
    have e : ∀ s, ∀ i, i ≠ q → Function.update u q s i = u i := fun s i hi =>
      Function.update_of_ne hi _ _
    rw [step_two (c := c) hqq i1, step_two (c := c) hqq i2, botC_congr (e t), botC_congr (e (-t)),
      jmp_congr hqq.symm (e t), Function.update_self, Function.update_self, e t q' hqq.symm,
      e (-t) q' hqq.symm, if_pos (hut q').2, if_neg (hut q').1.le.not_gt]
    have s1 : ∑ v ∈ univ \ {q', q}, jmp c v q (Function.update u q t) *
        (if Function.update u q t v < t then 1 else 0) = ∑ v ∈ univ \ {q', q}, jmp c v q u := by
      refine sum_congr rfl fun v hv => ?_
      have hvq : v ≠ q := by simp at hv; exact hv.2
      rw [jmp_congr hvq (e t), e t v hvq, if_pos (hut v).2, mul_one]
    have s2 : ∑ v ∈ univ \ {q', q}, jmp c v q (Function.update u q (-t)) *
        (if Function.update u q (-t) v < -t then 1 else 0) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      have hvq : v ≠ q := by simp at hv; exact hv.2
      rw [e (-t) v hvq, if_neg (hut v).1.le.not_gt, mul_zero]
    rw [s1, s2]; ring
  -- the same change by the steps of `q'`
  have key2 : ∀ u : Fin k → ℝ, Function.Injective u → (∀ i, -t < u i ∧ u i < t) →
      c (ordOf (Function.update u q t)) - c (ordOf (Function.update u q (-t))) =
        botC c q' (Function.update u q t) - botC c q' (Function.update u q (-t)) -
          jmp c q q' (Function.update u q (-t)) := by
    intro u hu hut
    have i1 : Function.Injective (Function.update u q t) := inj_update hu fun i _ => (hut i).2.ne
    have i2 : Function.Injective (Function.update u q (-t)) :=
      inj_update hu fun i _ => (hut i).1.ne'
    have e : ∀ s, ∀ i, i ≠ q → Function.update u q s i = u i := fun s i hi =>
      Function.update_of_ne hi _ _
    rw [step_two (c := c) hqq.symm i1, step_two (c := c) hqq.symm i2, Function.update_self, Function.update_self,
      e t q' hqq.symm, e (-t) q' hqq.symm, if_neg (hut q').2.le.not_gt, if_pos (hut q').1]
    have s1 : ∑ v ∈ univ \ {q, q'}, jmp c v q' (Function.update u q t) *
        (if Function.update u q t v < u q' then 1 else 0) =
        ∑ v ∈ univ \ {q, q'}, jmp c v q' (Function.update u q (-t)) *
          (if Function.update u q (-t) v < u q' then 1 else 0) := by
      refine sum_congr rfl fun v hv => ?_
      have hv' : v ≠ q ∧ v ≠ q' := by simpa using hv
      rw [e t v hv'.1, e (-t) v hv'.1, h2 v hv'.2 hv'.1 _ _ i1 i2 fun i _ hi => by
        rw [e t i hi, e (-t) i hi]]
    rw [s1]; ring
  have hu : ∀ s, ∀ i, i ≠ q' → Function.update w q s i = Function.update w' q s i := by
    intro s i hi
    by_cases hiq : i = q
    · subst hiq; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hiq, Function.update_of_ne hiq, hww i hiq hi]
  have e1 := key w hw ha
  have e2 := key w' hw' ha'
  rw [key2 w hw ha, botC_congr (hu t), botC_congr (hu (-t)), jmp_congr hqq (hu (-t)),
    ← key2 w' hw' ha', e2] at e1
  have s : ∑ v ∈ univ \ {q', q}, jmp c v q w = ∑ v ∈ univ \ {q', q}, jmp c v q w' :=
    sum_congr rfl fun v hv => by
      have hv' : v ≠ q' ∧ v ≠ q := by simpa using hv
      exact h1 v hv'.2 hv'.1 _ _ hw hw' hww
  rw [s] at e1
  exact (add_right_cancel e1).symm

end

/-! ### Orders of real words -/

lemma ordOf_lt_real {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w) (a b : Fin n) :
    ordOf w a < ordOf w b ↔ w a < w b := by
  have hs : StrictMono (w ∘ Tuple.sort w) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  have := hs.lt_iff_lt (a := (Tuple.sort w)⁻¹ a) (b := (Tuple.sort w)⁻¹ b)
  simpa [ordOf] using this.symm

/-- A permutation as a word of real numbers. -/
noncomputable def rw' {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Fin n → ℝ := fun i => ((ρ i : ℕ) : ℝ)

lemma rw'_lt {n : ℕ} (ρ : Equiv.Perm (Fin n)) (a b : Fin n) : rw' ρ a < rw' ρ b ↔ ρ a < ρ b := by
  unfold rw'; rw [Nat.cast_lt, Fin.lt_def]

lemma rw'_inj {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Function.Injective (rw' ρ) := fun a b h => by
  apply ρ.injective; apply Fin.ext; exact Nat.cast_injective h

lemma ordOf_rw' {n : ℕ} (ρ : Equiv.Perm (Fin n)) : ordOf (rw' ρ) = ρ := by
  have h : ∀ a b, ordOf (rw' ρ) a < ordOf (rw' ρ) b ↔ ρ a < ρ b := fun a b => by
    rw [ordOf_lt_real (rw'_inj ρ), rw'_lt]
  have hs : StrictMono (fun x => ordOf (rw' ρ) (ρ.symm x)) := fun x y hxy =>
    (h _ _).2 (by simpa using hxy)
  have h1 : (fun x => ordOf (rw' ρ) (ρ.symm x)) = id := (hs.range_inj strictMono_id).1 (by
    rw [Set.range_id]
    exact (ρ.symm.trans (ordOf (rw' ρ))).surjective.range_eq)
  ext a
  have := congrFun h1 (ρ a)
  simp only [Equiv.symm_apply_apply, id] at this
  rw [this]

lemma snoc_inj {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w) {t : ℝ} (ht : ∀ i, w i ≠ t) :
    Function.Injective (Fin.snoc (α := fun _ => ℝ) w t : Fin (n + 1) → ℝ) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · intro _; rfl
  · rw [Fin.snoc_last, Fin.snoc_castSucc]; intro h; exact absurd h.symm (ht j)
  · rw [Fin.snoc_last, Fin.snoc_castSucc]; intro h; exact absurd h (ht i)
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; intro h; rw [hw h]

/-- The coefficient of the comparison of the last two letters. -/
noncomputable def kapP {m : ℕ} (c : Equiv.Perm (Fin (m + 2)) → ℂ) (ρ : Equiv.Perm (Fin m)) : ℂ :=
  jmp c (Fin.last (m + 1)) (Fin.last m).castSucc
    (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (rw' ρ) (m : ℝ)) ((m : ℝ) + 1))

section
variable {m : ℕ} {c : Equiv.Perm (Fin (m + 2)) → ℂ}

lemma ne_slots : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne

lemma jmp_kapP (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    (h2 : Jin c (Fin.last (m + 1)) (Fin.last m).castSucc) {w : Fin (m + 2) → ℝ}
    (hw : Function.Injective w) : jmp c (Fin.last (m + 1)) (Fin.last m).castSucc w =
      kapP c (ordOf fun i : Fin m => w i.castSucc.castSucc) := by
  set A : Fin m → ℝ := fun i => w i.castSucc.castSucc with hA
  have hAi : Function.Injective A := fun i j h => by simpa using hw h
  obtain ⟨t, ht⟩ := exists_far A A
  have ht' : ∀ i, A i < t := fun i => (abs_lt.mp (ht i).1).2
  have hρ : ∀ i, rw' (ordOf A) i < m := fun i => by unfold rw'; exact_mod_cast (ordOf A i).2
  have hi1 := snoc_inj hAi fun i => (ht' i).ne
  have hi2 : Function.Injective (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) A t)
      (t + 1) : Fin (m + 2) → ℝ) := by
    refine snoc_inj hi1 fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; linarith
    · rw [Fin.snoc_castSucc]; have := ht' i; linarith
  rw [jmp_pair ne_slots h1 h2 hw hi2 fun i hi hi' => ?_]
  · have key : ∀ s, ordAdj (Fin.last (m + 1)) (Fin.last m).castSucc s
        (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) A t) (t + 1)) =
        ordAdj (Fin.last (m + 1)) (Fin.last m).castSucc s
          (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (rw' (ordOf A)) (m : ℝ))
            ((m : ℝ) + 1)) := by
      intro s
      refine ordOf_eq_of_lt_iff fun i j => ?_
      have a1 : ∀ i, A i < t + 1 := fun i => by linarith [ht' i]
      have a2 : ∀ i, rw' (ordOf A) i < (m : ℝ) + 1 := fun i => by linarith [hρ i]
      have a3 : ∀ i j, rw' (ordOf A) i < rw' (ordOf A) j ↔ A i < A j := fun i j => by
        rw [rw'_lt, ordOf_lt_real hAi]
      have n1 := ne_slots (m := m)
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [n1.symm, Prod.Lex.toLex_lt_toLex]
        · simp [n1.symm, Prod.Lex.toLex_lt_toLex, (a1 j).not_gt, (a2 j).not_gt, (a1 j).ne',
            (a2 j).ne', (Fin.castSucc_lt_last j).ne]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [n1.symm, Prod.Lex.toLex_lt_toLex]
        · simp [n1.symm, Prod.Lex.toLex_lt_toLex, a1 i, a2 i, (Fin.castSucc_lt_last i).ne]
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · simp [Prod.Lex.toLex_lt_toLex, (a1 j).not_gt, (a2 j).not_gt, (a1 j).ne',
            (a2 j).ne', (Fin.castSucc_lt_last j).ne]
        · simp [Prod.Lex.toLex_lt_toLex, a1 i, a2 i, (Fin.castSucc_lt_last i).ne]
        · simp [Prod.Lex.toLex_lt_toLex, a3, (rw'_inj (ordOf A)).eq_iff, hAi.eq_iff,
            (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last j).ne]
    unfold kapP jmp
    rw [key, key]
  · induction i using Fin.lastCases with
    | last => exact absurd rfl hi'
    | cast i =>
      induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- The function `c` is the comparison of the last two letters times a function of the other
letters, plus functions that ignore one of the last two letters. -/
lemma ord_split (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    (h2 : Jin c (Fin.last (m + 1)) (Fin.last m).castSucc) {w : Fin (m + 2) → ℝ}
    (hw : Function.Injective w) :
    c (ordOf w) = (if w (Fin.last (m + 1)) < w (Fin.last m).castSucc then
        kapP c (ordOf fun i : Fin m => w i.castSucc.castSucc) else 0) +
      botC c (Fin.last m).castSucc w + ∑ v ∈ univ \ {Fin.last (m + 1), (Fin.last m).castSucc},
        jmp c v (Fin.last m).castSucc w * (if w v < w (Fin.last m).castSucc then 1 else 0) := by
  rw [step_two (c := c) ne_slots hw, jmp_kapP h1 h2 hw]

end

/-! ### Integrals -/

/-- The integral of a character above the point `a`. -/
lemma integral_ch_gt {ξ : ℤ} (hξ : ξ ≠ 0) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, (if a < t then 1 else 0) * ch ξ t = -kap ξ a := by
  have h := integral_step (kap_contDiff ξ) ha
  have h2 : ∀ t, deriv (kap ξ) t = ch ξ t := fun t => (hasDerivAt_kap hξ t).deriv
  simp only [h2, mul_neg, integral_neg] at h
  rw [neg_eq_iff_eq_neg.mp h]
  simp [kap, ch_one]

lemma integral_ch (ξ : ℤ) : ∫ t in Set.Icc (0 : ℝ) 1, ch ξ t = if ξ = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : ∀ t, ch 0 t = 1 := fun t => by simp [ch]
    simp [this]
  · have h1 := integral_ch_gt h (a := 0) (by simp)
    rw [show kap ξ 0 = 0 by simp [kap, ch_zero], neg_zero, integral_Icc_eq_integral_Ioc] at h1
    rw [integral_Icc_eq_integral_Ioc, ← h1]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [ht.1]

/-- The last coordinate of the cube is independent of the others. -/
lemma integral_last {n : ℕ} (K : (Fin n → ℝ) → ℂ) (φ : ℝ → ℂ) :
    ∫ w in cube (n + 1), K (fun i => w i.castSucc) * φ (w (Fin.last n)) =
      (∫ w in cube n, K w) * ∫ t in Set.Icc (0 : ℝ) 1, φ t := by
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 1) with hμ
  have hcube : ∀ n, (volume : Measure (Fin n → ℝ)).restrict (cube n) =
      Measure.pi fun _ => μ := fun n => by rw [volume_pi, cube, Measure.restrict_pi_pi]
  have hinv := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
  rw [hcube, hcube, ← hinv.integral_comp' fun w => K (fun i => w i.castSucc) * φ (w (Fin.last n)),
    mul_comm, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm z =
      (Fin.last n).insertNth (α := fun _ => ℝ) z.1 z.2 := rfl
  simp only [h1, Fin.insertNth_last', Fin.snoc_last, Fin.snoc_castSucc]
  ring

lemma BM.init {n : ℕ} {K : (Fin n → ℝ) → ℂ} (hK : BM K) :
    BM fun w : Fin (n + 1) → ℝ => K fun i => w i.castSucc := by
  obtain ⟨h, B, hB⟩ := hK
  exact ⟨h.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _), B, fun w hw =>
    hB _ (mem_cube.mpr fun i => mem_cube.mp hw _)⟩

lemma BM_lt {k : ℕ} (p q : Fin k) : BM fun w => if w p < w q then 1 else 0 :=
  ⟨Measurable.ite (measurableSet_lt (measurable_pi_apply p) (measurable_pi_apply q))
    measurable_const measurable_const, 1, fun w _ => by simp only; split_ifs <;> simp⟩

lemma BM_jmp_upd {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (v q q' : Fin k) (s : ℝ) :
    BM fun w => jmp c v q (Function.update w q' s) := by
  have hu : Measurable fun w : Fin k → ℝ => Function.update w q' s := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i = q'
    · subst hi; simp
    · simpa [Function.update_of_ne hi] using measurable_pi_apply i
  have hb : ∀ σ, ‖c σ‖ ≤ ∑ σ, ‖c σ‖ := fun σ =>
    single_le_sum (f := fun σ => ‖c σ‖) (fun _ _ => norm_nonneg _) (mem_univ σ)
  have h : ∀ t, BM fun w => c (ordAdj v q t (Function.update w q' s)) := fun t =>
    ⟨(BM_ordAdj c v q t).1.comp hu, _, fun w _ => hb _⟩
  exact (h 1).sub (h (-1))

lemma BM_ch {k : ℕ} (ξ : ℤ) (q : Fin k) : BM fun w : Fin k → ℝ => ch ξ (w q) :=
  BM.of_continuous ((continuous_ch _).comp (continuous_apply q))

variable {m : ℕ} {c : Equiv.Perm (Fin (m + 2)) → ℂ}

/-- The value of `c` at characters of the last two letters with nonzero frequencies. -/
lemma Tc_pair (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    (h2 : Jin c (Fin.last (m + 1)) (Fin.last m).castSucc) (a : Fin m → ℤ) {b e : ℤ} (hb : b ≠ 0)
    (he : e ≠ 0) :
    (b : ℂ) * Tc c (fun i => ch ((Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) a b) e :
      Fin (m + 2) → ℤ) i)) =
      if b + e = 0 then (2 * Real.pi * Complex.I)⁻¹ * Tc (kapP c) (fun i => ch (a i)) else 0 := by
  set q : Fin (m + 2) := (Fin.last m).castSucc with hq
  set q' : Fin (m + 2) := Fin.last (m + 1) with hq'
  have hqq : q ≠ q' := ne_slots
  let P : (Fin m → ℝ) → ℂ := fun u => ∏ i, ch (a i) (u i)
  let P2 : (Fin (m + 2) → ℝ) → ℂ := fun w => P fun i => w i.castSucc.castSucc
  let K : (Fin m → ℝ) → ℂ := fun u => kapP c (ordOf u) * P u
  let K2 : (Fin (m + 2) → ℝ) → ℂ := fun w => K fun i => w i.castSucc.castSucc
  have hP : BM P := BM.of_continuous
    (continuous_finsetProd _ fun i _ => (continuous_ch _).comp (continuous_apply i))
  have hP2 : BM P2 := hP.init.init
  have hK2 : BM K2 := ((BM_ord (kapP c)).mul hP).init.init
  have n1 : ∀ i : Fin m, i.castSucc.castSucc ≠ q := fun i h =>
    (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h)
  have n2 : ∀ i : Fin m, i.castSucc.castSucc ≠ q' := fun i => (Fin.castSucc_lt_last _).ne
  have uP : ∀ w t, P2 (Function.update w q t) = P2 w := fun w t => by
    simp only [P2, Function.update_of_ne (n1 _)]
  have uP' : ∀ w t, P2 (Function.update w q' t) = P2 w := fun w t => by
    simp only [P2, Function.update_of_ne (n2 _)]
  have uK : ∀ w t, K2 (Function.update w q t) = K2 w := fun w t => by
    simp only [K2, Function.update_of_ne (n1 _)]
  let T1 : (Fin (m + 2) → ℝ) → ℂ := fun w =>
    K2 w * (if w q' < w q then 1 else 0) * ch b (w q) * ch e (w q')
  let T2 : (Fin (m + 2) → ℝ) → ℂ := fun w => botC c q w * P2 w * ch b (w q) * ch e (w q')
  let T3 : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℂ := fun v w =>
    jmp c v q (Function.update w q' 2) * (if w v < w q then 1 else 0) * P2 w * ch b (w q) *
      ch e (w q')
  have B1 : BM T1 := ((hK2.mul (BM_lt q' q)).mul (BM_ch b q)).mul (BM_ch e q')
  have B2 : BM T2 := (((BM_botC c q).mul hP2).mul (BM_ch b q)).mul (BM_ch e q')
  have B3 : ∀ v, BM (T3 v) := fun v =>
    ((((BM_jmp_upd c v q q' 2).mul (BM_lt v q)).mul hP2).mul (BM_ch b q)).mul (BM_ch e q')
  have I2 : ∫ w in cube (m + 2), T2 w = 0 := by
    rw [integral_cube_update q B2.integrableOn]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
    have e1 : ∀ t, T2 (Function.update w q t) = botC c q w * P2 w * ch e (w q') * ch b t := by
      intro t
      simp only [T2, uP, Function.update_self, Function.update_of_ne hqq.symm]
      rw [botC_congr fun i hi => Function.update_of_ne hi t w]; ring
    simp only [e1]
    rw [integral_const_mul, integral_ch, if_neg hb, mul_zero]
  have I3 : ∀ v ∈ univ \ {q', q}, ∫ w in cube (m + 2), T3 v w = 0 := by
    intro v hv
    have hv' : v ≠ q' ∧ v ≠ q := by simpa using hv
    rw [integral_cube_update q' (B3 v).integrableOn]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
    have e1 : ∀ t, T3 v (Function.update w q' t) = jmp c v q (Function.update w q' 2) *
        (if w v < w q then 1 else 0) * P2 w * ch b (w q) * ch e t := by
      intro t
      simp only [T3, uP', Function.update_self, Function.update_of_ne hqq,
        Function.update_of_ne hv'.1, Function.update_idem]
    simp only [e1]
    rw [integral_const_mul, integral_ch, if_neg he, mul_zero]
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have I1 : ∫ w in cube (m + 2), T1 w = (∫ u in cube m, K u) *
      if b + e = 0 then (2 * Real.pi * Complex.I * b)⁻¹ else 0 := by
    rw [integral_cube_update q B1.integrableOn]
    have e1 : ∀ w ∈ cube (m + 2), ∫ t in Set.Icc (0 : ℝ) 1, T1 (Function.update w q t) =
        (fun u : Fin (m + 1) → ℝ => K fun i => u i.castSucc) (fun i => w i.castSucc) *
          (fun x => -kap b x * ch e x) (w (Fin.last (m + 1))) := by
      intro w hw
      have e2 : ∀ t, T1 (Function.update w q t) =
          K2 w * ch e (w q') * ((if w q' < t then 1 else 0) * ch b t) := by
        intro t
        simp only [T1, uK, Function.update_self, Function.update_of_ne hqq.symm]; ring
      simp only [e2]
      rw [integral_const_mul, integral_ch_gt hb (mem_cube.mp hw q')]
      simp only [K2, hq']; ring
    refine (setIntegral_congr_fun (measurableSet_cube _) e1).trans
      ((integral_last (fun u : Fin (m + 1) → ℝ => K fun i => u i.castSucc)
        fun x => -kap b x * ch e x).trans ?_)
    have e3 := integral_last K fun _ => 1
    simp only [mul_one] at e3
    rw [e3]
    have e4 : ∫ t in Set.Icc (0 : ℝ) 1, (1 : ℂ) = 1 := by simp
    rw [e4, mul_one]
    congr 1
    have e5 : ∀ x, -kap b x * ch e x =
        (2 * Real.pi * Complex.I * b)⁻¹ * (ch (b + e) x - ch e x) := by
      intro x; unfold kap; rw [← ch_mul]; field_simp; ring
    simp only [e5]
    have ii : ∀ ξ, IntegrableOn (ch ξ) (Set.Icc 0 1) := fun ξ =>
      (continuous_ch ξ).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_const_mul, integral_sub (ii _) (ii _), integral_ch, integral_ch, if_neg he]
    split_ifs <;> simp
  have hT : Tc c (fun i => ch ((Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) a b) e :
      Fin (m + 2) → ℤ) i)) = ∫ w in cube (m + 2), (T1 w + T2 w + ∑ v ∈ univ \ {q', q}, T3 v w) := by
    unfold Tc
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_cube (m + 2), ae_restrict_mem (measurableSet_cube (m + 2))]
      with w hw hwc
    have hup : Function.Injective (Function.update w q' 2) := inj_update hw fun i _ => by
      have := (mem_cube.mp hwc i).2; intro h; linarith
    have e1 : ∏ i, ch ((Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) a b) e :
        Fin (m + 2) → ℤ) i) (w i) = P2 w * ch b (w q) * ch e (w q') := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    have e2 : ∑ v ∈ univ \ {q', q}, T3 v w = (∑ v ∈ univ \ {q', q}, jmp c v q w *
        (if w v < w q then 1 else 0)) * (P2 w * ch b (w q) * ch e (w q')) := by
      rw [sum_mul]
      refine sum_congr rfl fun v hv => ?_
      have hv' : v ≠ q' ∧ v ≠ q := by simpa using hv
      simp only [T3]
      rw [h1 v hv'.2 hv'.1 _ _ hw hup fun i _ hi => (Function.update_of_ne hi _ _).symm]
      ring
    have e3 : T1 w = (if w q' < w q then kapP c (ordOf fun i : Fin m => w i.castSucc.castSucc)
        else 0) * (P2 w * ch b (w q) * ch e (w q')) := by
      simp only [T1, K2, K, P2]
      split_ifs <;> ring
    rw [e1, ord_split h1 h2 hw, e2, e3]
    simp only [T2]
    ring
  have hS : Tc (kapP c) (fun i => ch (a i)) = ∫ u in cube m, K u := rfl
  rw [hT, integral_add (f := fun w => T1 w + T2 w) (g := fun w => ∑ v ∈ univ \ {q', q}, T3 v w)
    ((B1.integrableOn).add B2.integrableOn)
    (integrable_finsetSum _ fun v _ => (B3 v).integrableOn),
    integral_add B1.integrableOn B2.integrableOn,
    integral_finsetSum _ fun v _ => (B3 v).integrableOn, I2, sum_eq_zero I3, I1, hS]
  split_ifs
  · rw [mul_inv]
    linear_combination (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∫ u in cube m, K u) *
      mul_inv_cancel₀ hbC
  · simp

/-- The states of `c` and of `kapP c` are related. -/
theorem kapP_rel (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    (h2 : Jin c (Fin.last (m + 1)) (Fin.last m).castSucc) :
    (fourW (m + 2) c, (2 * Real.pi * Complex.I : ℂ)⁻¹ • fourW m (kapP c)) ∈ pairRel := by
  intro j a b e hb he
  by_cases hj : j = m
  · subst hj
    have e1 : ∀ x, fourW (j + 2) c (j + 2) x = Tc c fun i => ch (x i) := fun x => dite_eq_left rfl
    have e2 : fourW j (kapP c) j a = Tc (kapP c) fun i => ch (a i) := dite_eq_left rfl
    change (b : ℂ) * fourW (j + 2) c (j + 2) _ =
      if b + e = 0 then (2 * Real.pi * Complex.I : ℂ)⁻¹ * fourW j (kapP c) j a else 0
    rw [e1, e2, Tc_pair h1 h2 a hb he]
  · have e1 : ∀ x, fourW (m + 2) c (j + 2) x = 0 := fun x => dite_eq_right (by omega)
    have e2 : fourW m (kapP c) j a = 0 := dite_eq_right hj
    change (b : ℂ) * fourW (m + 2) c (j + 2) _ =
      if b + e = 0 then (2 * Real.pi * Complex.I : ℂ)⁻¹ * fourW m (kapP c) j a else 0
    rw [e1, e2]; simp

end LehmerLim
