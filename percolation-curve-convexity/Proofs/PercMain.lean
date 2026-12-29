import Papers.arxiv_2510_03922.CurveConvexity

namespace Perc

open Papers.arxiv_2510_03922 Matrix Finset

/-- Drop the first coordinate of a binary window. -/
def dropFirst {k : ℕ} (x : State k) : Fin (k - 1) → Bool :=
  fun i ↦ x ⟨i.1 + 1, by have := i.2; omega⟩

/-- Drop the last coordinate of a binary window. -/
def dropLast {k : ℕ} (x : State k) : Fin (k - 1) → Bool :=
  fun i ↦ x ⟨i.1, by have := i.2; omega⟩

/-- Append a bit to a length-(k-1) window. -/
def snocBool {k : ℕ} (w : Fin (k - 1) → Bool) (b : Bool) : State k :=
  fun i ↦ if h : i.1 + 1 < k then w ⟨i.1, by have := i.2; omega⟩ else b

theorem dropLast_snocBool {k : ℕ} (w : Fin (k - 1) → Bool) (b : Bool) :
    dropLast (snocBool w b) = w := by
  funext i
  simp only [dropLast, snocBool]
  exact dif_pos (by have := i.2; omega)

theorem shift_eq_snoc {k : ℕ} (x : State k) (b : Bool) :
    shiftBoolVec x b = snocBool (dropFirst x) b := by
  funext i
  by_cases h : i.1 + 1 < k
  · have e1 : shiftBoolVec x b i = x ⟨i.1 + 1, h⟩ := dif_pos h
    have e2 : snocBool (dropFirst x) b i = x ⟨i.1 + 1, h⟩ := dif_pos h
    rw [e1, e2]
  · have e1 : shiftBoolVec x b i = b := dif_neg h
    have e2 : snocBool (dropFirst x) b i = b := dif_neg h
    rw [e1, e2]

-- The transition entry Q x y is the survive/failure probability of x when
-- y is one of the two shifts of x, and zero otherwise.
theorem transMatrix_eq {k : ℕ} {p q : unitInterval} (x y : NonzeroState k) :
    transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y =
      if y.1 = shiftBoolVec x.1 false then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1
      else if y.1 = shiftBoolVec x.1 true then
        1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1
      else 0 := rfl

theorem surv_two {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval} (x : State k) :
    surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x =
      (if x ⟨k - 1, by omega⟩ then 1 - (p : ℝ) else 1) *
        (if x ⟨0, by omega⟩ then 1 - (q : ℝ) else 1) := by
  have hlen : twoEdgeLengths 1 k = ![1, k] := rfl
  have hprob : twoEdgeProb p q = ![p, q] := rfl
  rw [surviveProb_def, hlen, hprob, Fin.prod_univ_two]
  have e0 : k - ![1, k] 0 < k := by simp; omega
  have e1 : k - ![1, k] 1 < k := by simp; omega
  rw [dif_pos e0, dif_pos e1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  by_cases h1 : x ⟨k - 1, by omega⟩ = true <;> by_cases h0 : x ⟨0, by omega⟩ = true <;>
    simp [h1, h0]

theorem one_sub_surv_two {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval} (x : State k) :
    1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x =
      (if x ⟨k - 1, by omega⟩ then (p : ℝ) else 0) +
        (if x ⟨0, by omega⟩ then (q : ℝ) else 0) -
        (if x ⟨k - 1, by omega⟩ = true ∧ x ⟨0, by omega⟩ = true then (p : ℝ) * (q : ℝ) else 0) := by
  rw [surv_two hk]
  by_cases h1 : x ⟨k - 1, by omega⟩ = true <;> by_cases h0 : x ⟨0, by omega⟩ = true <;>
    simp [h1, h0] <;> ring

theorem one_sub_surv_le {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval} (x : State k) :
    1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x ≤
      (if x ⟨k - 1, by omega⟩ then (p : ℝ) else 0) +
        (if x ⟨0, by omega⟩ then (q : ℝ) else 0) := by
  rw [one_sub_surv_two hk]
  have hnn : 0 ≤ (if x ⟨k - 1, by omega⟩ = true ∧ x ⟨0, by omega⟩ = true
      then (p : ℝ) * (q : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg p.2.1 q.2.1
    · exact le_rfl
  linarith

/-- Shift conservation lemma. -/
theorem shift_conservation {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (P : (Fin (k - 1) → Bool) → Prop) [DecidablePred P]
    (hP0 : ¬ P (fun _ ↦ false)) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)),
          yaglomLimit k p q y) =
      ∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦ P (dropFirst x.1)),
        yaglomLimit k p q x := by
  classical
  obtain ⟨hpos, _hsum, huQ⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  set lam := yaglomLimit k p q with hlam
  have hk0 : 0 < k := by omega
  have hcoord := congrFun huQ
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hcoord
  have hL : (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)), lam y) =
      ∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)),
        ∑ x : NonzeroState k, lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ (hcoord y).symm
  rw [hL, Finset.sum_comm]
  have hinner : ∀ x : NonzeroState k,
      (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)),
        lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y) =
        if P (dropFirst x.1) then lam x else 0 := by
    intro x
    by_cases hxP : P (dropFirst x.1)
    · have hdrop : ∀ b : Bool, dropLast (shiftBoolVec x.1 b) = dropFirst x.1 := by
        intro b
        rw [shift_eq_snoc]
        exact dropLast_snocBool _ _
      have hsh0 : shiftBoolVec x.1 false ≠ zeroState k := by
        intro hz
        apply hP0
        have e : dropFirst x.1 = fun _ ↦ false := by
          funext i
          have e1 := congrFun hz ⟨i.1, by have := i.2; omega⟩
          simp only [shiftBoolVec, zeroState_apply] at e1
          rw [dif_pos (by have := i.2; omega : i.1 + 1 < k)] at e1
          exact e1
        rw [← e]
        exact hxP
      have hsh1 : shiftBoolVec x.1 true ≠ zeroState k :=
        shiftBoolVec_true_ne_zeroState hk0 x.1
      let yF : NonzeroState k := ⟨shiftBoolVec x.1 false, hsh0⟩
      let yT : NonzeroState k := ⟨shiftBoolVec x.1 true, hsh1⟩
      have hyF : yF ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, yF]
        exact (hdrop false).symm ▸ hxP
      have hyT : yT ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, yT]
        exact (hdrop true).symm ▸ hxP
      have hne : shiftBoolVec x.1 false ≠ shiftBoolVec x.1 true := by
        intro h
        have h2 := congrArg (fun v : State k ↦ v ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩) h
        simp only [shiftBoolVec_last hk0] at h2
        exact Bool.false_ne_true h2
      have hyFyT : yF ≠ yT := fun h ↦ hne (Subtype.ext_iff.mp h)
      have hoff : ∀ z ∈ Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)),
          z ∉ ({yF, yT} : Finset (NonzeroState k)) →
          lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x z = 0 := by
        intro z _ hzout
        rw [transMatrix_eq]
        have hzF : z.1 ≠ shiftBoolVec x.1 false := by
          intro h
          apply hzout
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Subtype.ext h)
        have hzT : z.1 ≠ shiftBoolVec x.1 true := by
          intro h
          apply hzout
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Subtype.ext h)
        rw [if_neg hzF, if_neg hzT, mul_zero]
      have hsub : ({yF, yT} : Finset (NonzeroState k)) ⊆
          Finset.univ.filter (fun y : NonzeroState k ↦ P (dropLast y.1)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hyF
        · exact hyT
      rw [← Finset.sum_subset hsub hoff]
      rw [Finset.sum_pair hyFyT]
      have eF : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x yF =
          surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
        rw [transMatrix_eq, if_pos rfl]
      have eT : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x yT =
          1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
        rw [transMatrix_eq, if_neg (fun h ↦ hne h.symm), if_pos rfl]
      rw [eF, eT, if_pos hxP]
      ring
    · rw [if_neg hxP]
      apply Finset.sum_eq_zero
      intro y hy
      rw [transMatrix_eq]
      have hydrop : P (dropLast y.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hy
      have hcontra : ∀ b : Bool, y.1 ≠ shiftBoolVec x.1 b := by
        intro b hb
        apply hxP
        have hdf : dropFirst x.1 = dropLast y.1 := by
          funext i
          have e1 := congrFun hb ⟨i.1, by have := i.2; omega⟩
          simp only [shiftBoolVec] at e1
          rw [dif_pos (by have := i.2; omega : i.1 + 1 < k)] at e1
          exact e1.symm
        exact hdf ▸ hydrop
      rw [if_neg (hcontra false), if_neg (hcontra true), mul_zero]
  have hrw : (∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦ P (dropFirst x.1)), lam x) =
      ∑ x : NonzeroState k, if P (dropFirst x.1) then lam x else 0 :=
    Finset.sum_filter _ _
  rw [hrw]
  exact Finset.sum_congr rfl fun x _ ↦ hinner x



/-- Bit mass: total Yaglom mass of states with bit j set. -/
noncomputable def abit {k : ℕ} (p q : unitInterval) (j : ℕ) (hj : j < k) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦ x.1 ⟨j, hj⟩ = true), yaglomLimit k p q x

theorem abit_pos {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (j : ℕ) (hj : j < k) : 0 < abit p q j hj := by
  classical
  obtain ⟨hpos, _, _⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  rw [abit]
  apply Finset.sum_pos
  · intro x _; exact hpos x
  · -- the one-hot state at j is in the filter
    refine ⟨⟨fun i ↦ decide (i.1 = j), ?_⟩, ?_⟩
    · intro hzero
      have := congrFun hzero ⟨j, hj⟩
      simp at this
    · simp

theorem rho_pos {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    0 < rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) := by
  obtain ⟨hpos, hsum, huQ⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  have hk0 : 0 < k := by omega
  have hnn := rhoQ_nonneg (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)
  -- rho = 0 would force (lam vecMul Q) y = 0 for all y, contradicting positivity
  -- at y := shift of the all-ones state by false shift... use yT = shift oneState true,
  -- which is oneState itself; Q oneState oneState = 1 - surv oneState > 0 since p,q in (0,1).
  let x₁ : NonzeroState k := ⟨oneState k, oneState_ne_zeroState hk0⟩
  have hsurv1 : surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x₁.1 =
      (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
    rw [surv_two hk]
    have h1 : x₁.1 ⟨k - 1, by omega⟩ = true := rfl
    have h0 : x₁.1 ⟨0, by omega⟩ = true := rfl
    rw [if_pos h1, if_pos h0]
  have hQ11 : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x₁ x₁ =
      1 - (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
    rw [transMatrix_eq]
    have eF : x₁.1 ≠ shiftBoolVec x₁.1 false := by
      intro h
      have e2 := congrArg (fun v : State k ↦ v ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩) h
      rw [shiftBoolVec_last hk0] at e2
      have e3 : x₁.1 ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ = true := rfl
      rw [e3] at e2
      simp at e2
    have eT : x₁.1 = shiftBoolVec x₁.1 true := by
      funext i
      by_cases h : i.1 + 1 < k
      · have e3 : shiftBoolVec x₁.1 true i = true := dif_pos h
        rw [e3]; rfl
      · have e3 : shiftBoolVec x₁.1 true i = true := dif_neg h
        rw [e3]; rfl
    rw [if_neg eF, if_pos eT, hsurv1]
  have hQpos : 0 < transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x₁ x₁ := by
    rw [hQ11]
    have h1 : (1 - (p : ℝ)) * (1 - (q : ℝ)) < 1 := by
      have ha : 0 < 1 - (p : ℝ) := by linarith
      have hb : 0 < 1 - (q : ℝ) := by linarith
      have hc : 1 - (p : ℝ) ≤ 1 := by linarith [hp0]
      have hd : 1 - (q : ℝ) ≤ 1 := by linarith [hq0]
      nlinarith [mul_le_mul_of_nonneg_left hd ha.le]
    linarith
  have hcoord := congrFun huQ x₁
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hcoord
  have hterm : yaglomLimit k p q x₁ *
      transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x₁ x₁ ≤
      ∑ x : NonzeroState k, yaglomLimit k p q x *
        transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x x₁ :=
    Finset.single_le_sum (fun x _ ↦ mul_nonneg (hpos x).le
      (transMatrix_nonneg _ _ x x₁)) (Finset.mem_univ x₁)
  rw [hcoord] at hterm
  have hpos1 : 0 < yaglomLimit k p q x₁ * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x₁ x₁ :=
    mul_pos (hpos x₁) hQpos
  have := lt_of_lt_of_le hpos1 hterm
  -- this : 0 < rho * lam x₁
  rcases mul_pos_iff.mp this with h | h
  · exact h.1
  · linarith [h.2, hpos x₁]

/-- Adjacent-pair mass. -/
noncomputable def bpair {k : ℕ} (p q : unitInterval) (j : ℕ) (hj : j + 1 < k) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦
    x.1 ⟨j, Nat.lt_of_succ_lt hj⟩ = true ∧ x.1 ⟨j + 1, hj⟩ = true), yaglomLimit k p q x

theorem bpair_pos {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (j : ℕ) (hj : j + 1 < k) : 0 < bpair p q j hj := by
  classical
  obtain ⟨hpos, _, _⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  rw [bpair]
  apply Finset.sum_pos
  · intro x _; exact hpos x
  · refine ⟨⟨oneState k, oneState_ne_zeroState (by omega)⟩, ?_⟩
    simp


/-- Single-bit shift: rho * a j = a (j+1). -/
theorem abit_shift {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (j : ℕ) (hj : j + 1 < k) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        abit p q j (Nat.lt_of_succ_lt hj) = abit p q (j + 1) hj := by
  classical
  have h := shift_conservation hk hp0 hp1 hq0 hq1
    (fun w ↦ w ⟨j, by omega⟩ = true) (by simp)
  have eL : (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦
        dropLast y.1 ⟨j, by omega⟩ = true), yaglomLimit k p q y) =
      abit p q j (Nat.lt_of_succ_lt hj) := rfl
  have eR : (∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦
        dropFirst x.1 ⟨j, by omega⟩ = true), yaglomLimit k p q x) =
      abit p q (j + 1) hj := by
    rw [abit]
    rfl
  convert h using 2
  · exact eL
  · exact eR

theorem abit_last {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) =
      (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
        abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) := by
  have step : ∀ m, ∀ hm : m < k,
      abit p q m hm =
        (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ m *
          abit p q 0 (Nat.pos_of_ne_zero (by omega : k ≠ 0)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have e2 := abit_shift hk hp0 hp1 hq0 hq1 m hm
      rw [← e2, ih (Nat.lt_of_succ_lt hm), pow_succ']
      ring
  exact step (k - 1) (Nat.sub_lt (by omega) zero_lt_one)

theorem abit_pos_of {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (j : ℕ) (hj : j < k) : 0 < abit p q j hj :=
  abit_pos hk hp0 hp1 hq0 hq1 j hj

/-- Adjacent-pair shift: rho * b j = b (j+1). -/
theorem bpair_shift {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (j : ℕ) (hj : j + 2 < k) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        bpair p q j (Nat.lt_of_succ_lt hj) = bpair p q (j + 1) hj := by
  classical
  have hj1 : j + 1 < k := Nat.lt_of_succ_lt hj
  have h := shift_conservation hk hp0 hp1 hq0 hq1
    (fun w ↦ w ⟨j, by omega⟩ = true ∧ w ⟨j + 1, by have := hj; omega⟩ = true) (by simp)
  have eL : (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦
        dropLast y.1 ⟨j, by omega⟩ = true ∧ dropLast y.1 ⟨j + 1, by have := hj; omega⟩ = true),
      yaglomLimit k p q y) = bpair p q j (Nat.lt_of_succ_lt hj) := rfl
  have eR : (∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦
        dropFirst x.1 ⟨j, by omega⟩ = true ∧ dropFirst x.1 ⟨j + 1, by have := hj; omega⟩ = true),
      yaglomLimit k p q x) = bpair p q (j + 1) hj := by
    unfold bpair
    apply Finset.sum_congr rfl
    intro x _
    rfl
  convert h using 2
  · exact eL
  · exact eR.symm

theorem bpair_last {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    bpair (k := k) p q (k - 2) (by omega) =
      (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 2) *
        bpair (k := k) p q 0 (by omega) := by
  have hk1 : 1 < k := by omega
  have hk2 : 2 ≤ k := hk
  have hkm2 : k - 2 + 1 < k := by omega
  have hk0 : 0 + 1 < k := hk1
  have step : ∀ m, ∀ hm : m + 1 < k,
      bpair p q m hm =
        (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ m *
          bpair p q 0 hk1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have e2 := bpair_shift hk hp0 hp1 hq0 hq1 m hm
      rw [← e2, ih (Nat.lt_of_succ_lt hm), pow_succ']
      ring
  have hkm : k - 2 + 1 < k := by omega
  exact step (k - 2) hkm

/-- Corner pair mass: total Yaglom mass of states with both end bits set. -/
noncomputable def a0k {k : ℕ} (p q : unitInterval) (hk : 2 ≤ k) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : NonzeroState k ↦
    x.1 ⟨0, by omega⟩ = true ∧ x.1 ⟨k - 1, by omega⟩ = true), yaglomLimit k p q x

theorem a0k_pos {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    0 < a0k p q hk := by
  classical
  obtain ⟨hpos, _, _⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  rw [a0k]
  apply Finset.sum_pos
  · intro x _; exact hpos x
  · refine ⟨⟨oneState k, oneState_ne_zeroState (by omega)⟩, ?_⟩
    simp

theorem a0k_le_althm {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    a0k p q hk ≤ abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
  classical
  obtain ⟨hpos, _, _⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  rw [a0k, abit]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  · intro x _ _
    exact (hpos x).le

theorem shift_zero_bit {k : ℕ} (hk : 2 ≤ k) (x : State k) (b : Bool) :
    shiftBoolVec x b ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
  simp only [shiftBoolVec]
  exact dif_pos (by omega)

theorem shift_last_bit {k : ℕ} (hk : 2 ≤ k) (x : State k) (b : Bool) :
    shiftBoolVec x b ⟨k - 1, by omega⟩ = b := by
  have h := shiftBoolVec_last (by omega : 0 < k) x b
  exact h

theorem shift_penult_bit {k : ℕ} (hk : 2 ≤ k) (x : State k) (b : Bool) :
    shiftBoolVec x b ⟨k - 2, by omega⟩ = x ⟨k - 1, by omega⟩ := by
  have hcond : (k - 2) + 1 < k := by omega
  have hval : shiftBoolVec x b ⟨k - 2, by omega⟩ = x ⟨(k - 2) + 1, hcond⟩ :=
    dif_pos hcond
  have hsub : (⟨(k - 2) + 1, hcond⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by omega : (k - 2) + 1 = k - 1)
  rw [hval, hsub]

theorem weighted_eq {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (S : NonzeroState k → Prop) [DecidablePred S]
    (W : (Fin (k - 1) → Bool) → ℝ) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        (∑ y ∈ Finset.univ.filter S, W (dropLast y.1) * yaglomLimit k p q y) =
      ∑ x : NonzeroState k,
        yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              S ⟨shiftBoolVec x.1 false, h⟩
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              S ⟨shiftBoolVec x.1 true, h⟩
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          W (dropFirst x.1) := by
  classical
  obtain ⟨hpos, _hsum, huQ⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  set lam := yaglomLimit k p q with hlam
  have hk0 : 0 < k := by omega
  have hcoord := congrFun huQ
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hcoord
  have hL : (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        (∑ y ∈ Finset.univ.filter S, W (dropLast y.1) * lam y) =
      ∑ y ∈ Finset.univ.filter S, ∑ x : NonzeroState k,
        (lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y) *
          W (dropLast y.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    calc (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) * (W (dropLast y.1) * lam y)
        = ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) * lam y) * W (dropLast y.1) := by ring
      _ = (∑ x : NonzeroState k, lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y) *
            W (dropLast y.1) := by rw [hcoord y]
      _ = ∑ x : NonzeroState k, (lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y) *
            W (dropLast y.1) := Finset.sum_mul _ _ _
  rw [hL, Finset.sum_comm]
  have hinner : ∀ x : NonzeroState k,
      (∑ y ∈ Finset.univ.filter S,
        (lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x y) *
          W (dropLast y.1)) =
        lam x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              S ⟨shiftBoolVec x.1 false, h⟩
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              S ⟨shiftBoolVec x.1 true, h⟩
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          W (dropFirst x.1) := by
    intro x
    have hdrop : ∀ b : Bool, dropLast (shiftBoolVec x.1 b) = dropFirst x.1 := by
      intro b
      rw [shift_eq_snoc]
      exact dropLast_snocBool _ _
    have hne : shiftBoolVec x.1 false ≠ shiftBoolVec x.1 true := by
      intro h
      have h2 := congrArg (fun v : State k ↦ v ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩) h
      simp only [shiftBoolVec_last hk0] at h2
      exact Bool.false_ne_true h2
    by_cases hPF : ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
        S ⟨shiftBoolVec x.1 false, h⟩
    · obtain ⟨hF, hSF⟩ := hPF
      let yF : NonzeroState k := ⟨shiftBoolVec x.1 false, hF⟩
      have hyF : yF ∈ Finset.univ.filter S := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, yF]
        exact hSF
      by_cases hPT : ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          S ⟨shiftBoolVec x.1 true, h⟩
      · obtain ⟨hT, hST⟩ := hPT
        let yT : NonzeroState k := ⟨shiftBoolVec x.1 true, hT⟩
        have hyT : yT ∈ Finset.univ.filter S := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yT]
          exact hST
        have hyFyT : yF ≠ yT := fun h ↦ hne (Subtype.ext_iff.mp h)
        have hoff : ∀ z ∈ Finset.univ.filter S,
            z ∉ ({yF, yT} : Finset (NonzeroState k)) →
            (lam x * transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x z) *
              W (dropLast z.1) = 0 := by
          intro z _ hzout
          rw [transMatrix_eq]
          have hzF : z.1 ≠ shiftBoolVec x.1 false := by
            intro h
            apply hzout
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inl (Subtype.ext h : z = yF)
          have hzT : z.1 ≠ shiftBoolVec x.1 true := by
            intro h
            apply hzout
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Subtype.ext h)
          rw [if_neg hzF, if_neg hzT]
          ring
        have hsub : ({yF, yT} : Finset (NonzeroState k)) ⊆
            Finset.univ.filter S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hyF
          · exact hyT
        rw [← Finset.sum_subset hsub hoff]
        rw [Finset.sum_pair hyFyT]
        have eF : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x yF =
            surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
          rw [transMatrix_eq, if_pos rfl]
        have eT : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x yT =
            1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
          rw [transMatrix_eq, if_neg (fun h ↦ hne h.symm), if_pos rfl]
        rw [eF, eT, if_pos ⟨hF, hSF⟩, if_pos ⟨hT, hST⟩]
        have hwF : W (dropLast yF.1) = W (dropFirst x.1) := by
          have hrfl : yF.1 = shiftBoolVec x.1 false := rfl
          rw [hrfl, hdrop false]
        have hwT : W (dropLast yT.1) = W (dropFirst x.1) := by
          have hrfl : yT.1 = shiftBoolVec x.1 true := rfl
          rw [hrfl, hdrop true]
        rw [hwF, hwT]
        ring
      · rw [Finset.sum_eq_single yF]
        · have eF : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x yF =
              surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
            rw [transMatrix_eq, if_pos rfl]
          have hwF : W (dropLast yF.1) = W (dropFirst x.1) := by
            have hrfl : yF.1 = shiftBoolVec x.1 false := rfl
            rw [hrfl, hdrop false]
          rw [eF, hwF, if_pos ⟨hF, hSF⟩, if_neg hPT]
          ring
        · intro z hzmem hzout
          rw [transMatrix_eq]
          have hzF : z.1 ≠ shiftBoolVec x.1 false := by
            intro h
            apply hzout
            exact (Subtype.ext h : z = yF)
          by_cases hzTval : z.1 = shiftBoolVec x.1 true
          · exfalso
            have hzS : S z := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
              exact hzmem
            have hz0 : shiftBoolVec x.1 true ≠ zeroState k := hzTval.symm ▸ z.2
            have hzeq : z = ⟨shiftBoolVec x.1 true, hz0⟩ := Subtype.ext hzTval
            apply hPT
            refine ⟨hz0, ?_⟩
            rw [← hzeq]
            exact hzS
          · rw [if_neg hzF, if_neg hzTval]
            ring
        · intro hcontra
          exact absurd hyF hcontra
    · by_cases hPT : ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          S ⟨shiftBoolVec x.1 true, h⟩
      · obtain ⟨hT, hST⟩ := hPT
        let yT : NonzeroState k := ⟨shiftBoolVec x.1 true, hT⟩
        have hyT : yT ∈ Finset.univ.filter S := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yT]
          exact hST
        rw [Finset.sum_eq_single yT]
        · have eT : transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) x yT =
              1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
            rw [transMatrix_eq, if_neg (fun h ↦ hne h.symm), if_pos rfl]
          have hwT : W (dropLast yT.1) = W (dropFirst x.1) := by
            have hrfl : yT.1 = shiftBoolVec x.1 true := rfl
            rw [hrfl, hdrop true]
          rw [eT, hwT, if_neg hPF, if_pos ⟨hT, hST⟩]
          ring
        · intro z hzmem hzout
          rw [transMatrix_eq]
          have hzT : z.1 ≠ shiftBoolVec x.1 true := by
            intro h
            apply hzout
            exact (Subtype.ext h : z = yT)
          have hzF' : z.1 ≠ shiftBoolVec x.1 false := by
            intro h
            -- z is the false-shift state; S z would witness present-false
            exfalso
            have hzS : S z := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
              exact hzmem
            have hzval : z.1 = shiftBoolVec x.1 false := h
            have hz0 : shiftBoolVec x.1 false ≠ zeroState k := hzval.symm ▸ z.2
            have hzeq : z = ⟨shiftBoolVec x.1 false, hz0⟩ := Subtype.ext hzval
            apply hPF
            refine ⟨hz0, ?_⟩
            rw [← hzeq]
            exact hzS
          rw [if_neg hzF', if_neg hzT]
          ring
        · intro hcontra
          exact absurd hyT hcontra
      · rw [if_neg hPF, if_neg hPT]
        rw [Finset.sum_eq_zero]
        · ring
        · intro z hzmem
          rw [transMatrix_eq]
          have hzF' : z.1 ≠ shiftBoolVec x.1 false := by
            intro h
            exfalso
            have hzS : S z := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
              exact hzmem
            have hzval : z.1 = shiftBoolVec x.1 false := h
            have hz0 : shiftBoolVec x.1 false ≠ zeroState k := hzval.symm ▸ z.2
            have hzeq : z = ⟨shiftBoolVec x.1 false, hz0⟩ := Subtype.ext hzval
            apply hPF
            refine ⟨hz0, ?_⟩
            rw [← hzeq]
            exact hzS
          have hzT' : z.1 ≠ shiftBoolVec x.1 true := by
            intro h
            exfalso
            have hzS : S z := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
              exact hzmem
            have hzval : z.1 = shiftBoolVec x.1 true := h
            have hz0 : shiftBoolVec x.1 true ≠ zeroState k := hzval.symm ▸ z.2
            have hzeq : z = ⟨shiftBoolVec x.1 true, hz0⟩ := Subtype.ext hzval
            apply hPT
            refine ⟨hz0, ?_⟩
            rw [← hzeq]
            exact hzS
          rw [if_neg hzF', if_neg hzT']
          ring
  have hrw : (∑ x : NonzeroState k,
        yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              S ⟨shiftBoolVec x.1 false, h⟩
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              S ⟨shiftBoolVec x.1 true, h⟩
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          W (dropFirst x.1)) =
      ∑ x : NonzeroState k,
        lam x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              S ⟨shiftBoolVec x.1 false, h⟩
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              S ⟨shiftBoolVec x.1 true, h⟩
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          W (dropFirst x.1) := rfl
  rw [hrw]
  exact Finset.sum_congr rfl fun x _ ↦ hinner x

/-- Last-bit identity: rho * a(k-1) = p * a(k-1) + q * a0 - p*q * a0k. -/
theorem last_bit_identity {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) =
      (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
        (q : ℝ) * abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) -
        (p : ℝ) * (q : ℝ) * a0k p q hk := by
  classical
  have hk1lt : 0 < k - 1 := by omega
  have h := weighted_eq hk hp0 hp1 hq0 hq1
    (fun y : NonzeroState k ↦ y.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true)
    (fun _ ↦ 1)
  -- present-true always holds: shift true is nonzero and its last bit is true
  -- present-false never holds: shift false has last bit false
  have hcoeff : ∀ x : NonzeroState k,
      ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
          (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
        then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
       (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
        then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) =
        1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 := by
    intro x
    have hT : (∃ h : shiftBoolVec x.1 true ≠ zeroState k,
        (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true) := by
      refine ⟨shiftBoolVec_true_ne_zeroState (by omega) x.1, ?_⟩
      have hl := shift_last_bit hk x.1 true
      exact hl
    have hF : ¬ (∃ h : shiftBoolVec x.1 false ≠ zeroState k,
        (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true) := by
      rintro ⟨h1, h2⟩
      have hl := shift_last_bit hk x.1 false
      have h2' : shiftBoolVec x.1 false ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true := h2
      rw [hl] at h2'
      exact Bool.false_ne_true h2'
    rw [if_neg hF, if_pos hT]
    ring
  -- RHS decomposition of (1 - surv) * lam into the three bit masses
  have hRHS : ∀ x : NonzeroState k,
      yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          (fun _ ↦ 1) (dropFirst x.1) =
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) else 0) *
            yaglomLimit k p q x +
          (if x.1 ⟨0, by omega⟩ = true then (q : ℝ) else 0) * yaglomLimit k p q x -
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true ∧
              x.1 ⟨0, by omega⟩ = true then (p : ℝ) * (q : ℝ) else 0) *
            yaglomLimit k p q x := by
    intro x
    rw [hcoeff x]
    rw [one_sub_surv_two hk x.1]
    by_cases h1 : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
      by_cases h0 : x.1 ⟨0, by omega⟩ = true <;>
      simp [h1, h0] <;> ring_nf
  have hL2 : (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦
        y.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true),
      (fun _ ↦ 1) (dropLast y.1) * yaglomLimit k p q y) =
      abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
    rw [abit]
    apply Finset.sum_congr rfl
    intro y _
    simp
  have hmid : (∑ x : NonzeroState k,
        yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          (fun _ ↦ 1) (dropFirst x.1)) =
      (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
        (q : ℝ) * abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) -
        (p : ℝ) * (q : ℝ) * a0k p q hk := by
    rw [Finset.sum_congr rfl (fun x _ ↦ hRHS x)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · have e1 : ∀ x : NonzeroState k,
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) else 0) *
              yaglomLimit k p q x =
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
              then (p : ℝ) * yaglomLimit k p q x else 0) := by
          intro x
          by_cases hx : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
            simp [hx]
        rw [Finset.sum_congr rfl (fun x _ ↦ e1 x), ← Finset.sum_filter]
        rw [abit, Finset.mul_sum]
      · have e2 : ∀ x : NonzeroState k,
            (if x.1 ⟨0, by omega⟩ = true then (q : ℝ) else 0) * yaglomLimit k p q x =
            (if x.1 ⟨0, by omega⟩ = true then (q : ℝ) * yaglomLimit k p q x else 0) := by
          intro x
          by_cases hx : x.1 ⟨0, by omega⟩ = true <;> simp [hx]
        rw [Finset.sum_congr rfl (fun x _ ↦ e2 x), ← Finset.sum_filter]
        rw [abit, Finset.mul_sum]
    · have e3 : ∀ x : NonzeroState k,
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true ∧
              x.1 ⟨0, by omega⟩ = true then (p : ℝ) * (q : ℝ) else 0) *
            yaglomLimit k p q x =
          (if x.1 ⟨0, by omega⟩ = true ∧
              x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then (p : ℝ) * (q : ℝ) * yaglomLimit k p q x else 0) := by
        intro x
        by_cases h1 : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
          by_cases h0 : x.1 ⟨0, by omega⟩ = true <;>
          simp [h1, h0]
      rw [Finset.sum_congr rfl (fun x _ ↦ e3 x), ← Finset.sum_filter]
      rw [a0k, Finset.mul_sum]
  rw [hL2] at h
  rw [hmid] at h
  exact h

/-- Unconditional bound q < rho^k. -/
theorem q_lt_rho_pow {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (q : ℝ) < (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ k := by
  have hrho := rho_pos hk hp0 hp1 hq0 hq1
  have hA0 := abit_pos hk hp0 hp1 hq0 hq1 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k))
  have hAlast : abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) =
      (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
        abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) :=
    abit_last hk hp0 hp1 hq0 hq1
  have hid := last_bit_identity hk hp0 hp1 hq0 hq1
  have hle := a0k_le_althm hk hp0 hp1 hq0 hq1
  have hpq : 0 < (p : ℝ) * ((q : ℝ)) := mul_pos hp0 hq0
  have hApr : 0 < abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) :=
    abit_pos hk hp0 hp1 hq0 hq1 (k - 1) _
  -- q * a0 ≤ (rho - p*(1-q)) * A
  have hstep : (q : ℝ) * abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) ≤
      ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) -
        (p : ℝ) * (1 - (q : ℝ))) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
    have h2 : (p : ℝ) * (q : ℝ) * a0k p q hk ≤
        (p : ℝ) * (q : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) :=
      mul_le_mul_of_nonneg_left hle hpq.le
    linarith [hid]
  rw [hAlast] at hstep
  have hrhok : (q : ℝ) ≤ (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
      ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) - (p : ℝ) * (1 - (q : ℝ))) := by
    have hstep' : (q : ℝ) * abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) ≤
        ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
          ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) - (p : ℝ) * (1 - (q : ℝ)))) *
          abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) := by
      calc (q : ℝ) * abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k))
          ≤ ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) - (p : ℝ) * (1 - (q : ℝ))) *
              ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
                abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k))) := hstep
        _ = ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
              ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) - (p : ℝ) * (1 - (q : ℝ)))) *
              abit p q 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : 0 < k)) := by ring
    exact le_of_mul_le_mul_right hstep' hA0
  have hlt : (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
        ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) - (p : ℝ) * (1 - (q : ℝ))) <
      (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ k := by
    have hpos1 : 0 < (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) :=
      pow_pos hrho _
    have hsub : (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) -
        (p : ℝ) * (1 - (q : ℝ)) <
        (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) := by
      have : 0 < (p : ℝ) * (1 - (q : ℝ)) := mul_pos hp0 (by linarith)
      linarith
    have hcast : ((k : ℕ) : ℝ) = (k : ℝ) := rfl
    by_cases hk1 : k = 1
    · omega
    · have hpow : (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ k =
          (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) *
            (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow]
      exact mul_lt_mul_of_pos_left hsub hpos1
  linarith [hrhok, hlt]

/-- One-step bound A: rho * a0k ≤ p * a(k-1) + q * b 0. -/
theorem boundA {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) * a0k p q hk ≤
      (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
        (q : ℝ) * bpair (k := k) p q 0 (by omega) := by
  classical
  obtain ⟨hpos, _, _⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  have hk0 : 0 < k := by omega
  have h := weighted_eq hk hp0 hp1 hq0 hq1
    (fun y : NonzeroState k ↦ y.1 ⟨0, by omega⟩ = true ∧
      y.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true)
    (fun _ ↦ 1)
  -- LHS identication with rho * a0k
  have hL2 : (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦
        y.1 ⟨0, by omega⟩ = true ∧
          y.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true),
      (fun _ ↦ 1) (dropLast y.1) * yaglomLimit k p q y) = a0k p q hk := by
    rw [a0k]
    apply Finset.sum_congr rfl
    intro y _
    simp
  rw [hL2] at h
  -- coeff simplification
  have hcoeff : ∀ x : NonzeroState k,
      ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
          (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
        then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
       (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
        then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) =
        (if x.1 ⟨1, by omega⟩ = true
          then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) := by
    intro x
    have hF : ¬ (∃ h : shiftBoolVec x.1 false ≠ zeroState k,
        (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
          (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true) := by
      rintro ⟨h1, -, h2⟩
      have hl := shift_last_bit hk x.1 false
      have h2' : shiftBoolVec x.1 false ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true := h2
      rw [hl] at h2'
      exact Bool.false_ne_true h2'
    have hTval : ∀ h : shiftBoolVec x.1 true ≠ zeroState k,
        ((⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true) ↔
        x.1 ⟨1, by omega⟩ = true := by
      intro h
      have hz := shift_zero_bit hk x.1 true
      have hl := shift_last_bit hk x.1 true
      constructor
      · rintro ⟨h1, -⟩
        have h1' : shiftBoolVec x.1 true ⟨0, by omega⟩ = true := h1
        rw [hz] at h1'
        exact h1'
      · intro hx1
        constructor
        · have h1' : shiftBoolVec x.1 true ⟨0, by omega⟩ = true := by
            rw [hz]; exact hx1
          exact h1'
        · have h2' : shiftBoolVec x.1 true ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true := by
            rw [hl]
          exact h2'
    rw [if_neg hF]
    by_cases hx1 : x.1 ⟨1, by omega⟩ = true
    · rw [if_pos hx1]
      have hT : (∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true) :=
        ⟨shiftBoolVec_true_ne_zeroState (by omega) x.1,
          (hTval _).mpr hx1⟩
      rw [if_pos hT]
      ring
    · rw [if_neg hx1]
      have hT : ¬ (∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true) := by
        rintro ⟨h1, h2⟩
        exact hx1 ((hTval h1).mp h2)
      rw [if_neg hT]
      ring
  -- pointwise bound on each summand
  have hpt : ∀ x : NonzeroState k,
      yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          (fun _ ↦ 1) (dropFirst x.1) ≤
        ((if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
          (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
          yaglomLimit k p q x := by
    intro x
    rw [hcoeff x]
    by_cases hx1 : x.1 ⟨1, by omega⟩ = true
    · rw [if_pos hx1, if_pos hx1, if_pos hx1]
      have hle := one_sub_surv_le (p := p) (q := q) hk x.1
      have hnn : 0 ≤ yaglomLimit k p q x := (hpos x).le
      have h1 : yaglomLimit k p q x *
            (1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1) * 1 ≤
          ((p : ℝ) * (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) +
            (q : ℝ) * (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0)) *
            yaglomLimit k p q x := by
        have hterm : ∀ (a b c : ℝ), a ≤ b → 0 ≤ c → a * c ≤ b * c :=
          fun a b c hab hc ↦ mul_le_mul_of_nonneg_right hab hc
        by_cases hL : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
          by_cases h0 : x.1 ⟨0, by omega⟩ = true <;>
          simp [hL, h0] at hle ⊢ <;>
          nlinarith [hle, hnn, hp0, hq0, hpos x]
      exact h1
    · rw [if_neg hx1, if_neg hx1, if_neg hx1]
      simp
  -- now sum the pointwise bound and identify the two pieces
  have hsumle : (∑ x : NonzeroState k,
        yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          (fun _ ↦ 1) (dropFirst x.1)) ≤
      ∑ x : NonzeroState k,
        ((if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
          (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
          yaglomLimit k p q x :=
    Finset.sum_le_sum fun x _ ↦ hpt x
  have hsplit : (∑ x : NonzeroState k,
        ((if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
          (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
          yaglomLimit k p q x) =
      (∑ x : NonzeroState k,
        (if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) +
      (∑ x : NonzeroState k,
        (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
  have hpiece1 : (∑ x : NonzeroState k,
        (if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) ≤
      (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
    have e1 : ∀ x : NonzeroState k,
        (if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x =
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true ∧
              x.1 ⟨1, by omega⟩ = true
            then (p : ℝ) * yaglomLimit k p q x else 0) := by
      intro x
      by_cases h1 : x.1 ⟨1, by omega⟩ = true <;>
        by_cases hL : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
        simp [h1, hL]
    rw [Finset.sum_congr rfl (fun x _ ↦ e1 x), ← Finset.sum_filter]
    rw [abit, Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    · intro x _ _
      exact mul_nonneg hp0.le (hpos x).le
  have hpiece2 : (∑ x : NonzeroState k,
        (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) =
      (q : ℝ) * bpair (k := k) p q 0 (by omega) := by
    have e2 : ∀ x : NonzeroState k,
        (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x =
          (if x.1 ⟨0, by omega⟩ = true ∧ x.1 ⟨0 + 1, by omega⟩ = true
            then (q : ℝ) * yaglomLimit k p q x else 0) := by
      intro x
      by_cases h1 : x.1 ⟨1, by omega⟩ = true <;>
        by_cases h0 : x.1 ⟨0, by omega⟩ = true <;>
        simp [h1, h0]
    rw [Finset.sum_congr rfl (fun x _ ↦ e2 x), ← Finset.sum_filter, bpair, Finset.mul_sum]
  calc (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) * a0k p q hk
      = ∑ x : NonzeroState k,
          yaglomLimit k p q x *
            ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
                (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
                  (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
              then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
             (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
                (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨0, by omega⟩ = true ∧
                  (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
              then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
            (fun _ ↦ 1) (dropFirst x.1) := h
    _ ≤ ∑ x : NonzeroState k,
          ((if x.1 ⟨1, by omega⟩ = true then (p : ℝ) *
              (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
            (if x.1 ⟨1, by omega⟩ = true then (q : ℝ) *
              (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
            yaglomLimit k p q x := hsumle
    _ ≤ (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
          (q : ℝ) * bpair (k := k) p q 0 (by omega) := by
        rw [hsplit, hpiece2]
        exact add_le_add hpiece1 le_rfl
/-- One-step bound B: rho * b(k-2) ≤ p * a(k-1) + q * a0k. -/
theorem boundB {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        bpair (k := k) p q (k - 2) (by omega) ≤
      (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
        (q : ℝ) * a0k p q hk := by
  classical
  obtain ⟨hpos, _, _⟩ := yaglomLimit_spec hk hp0 hp1 hq0 hq1
  have hk0 : 0 < k := by omega
  have h := weighted_eq hk hp0 hp1 hq0 hq1
    (fun y : NonzeroState k ↦ y.1 ⟨k - 2, by omega⟩ = true ∧
      y.1 ⟨k - 2 + 1, by omega⟩ = true)
    (fun _ ↦ 1)
  have hL2 : (∑ y ∈ Finset.univ.filter (fun y : NonzeroState k ↦
        y.1 ⟨k - 2, by omega⟩ = true ∧
          y.1 ⟨k - 2 + 1, by omega⟩ = true),
      (fun _ ↦ 1) (dropLast y.1) * yaglomLimit k p q y) =
      bpair (k := k) p q (k - 2) (by omega) := by
    rw [bpair]
    apply Finset.sum_congr rfl
    intro y _
    simp
  rw [hL2] at h
  have hbridge : (⟨k - 2 + 1, by omega⟩ : Fin k) =
      ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by omega : (k - 2) + 1 = k - 1)
  have hcoeff : ∀ x : NonzeroState k,
      ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
          (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
        then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
       (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
        then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) =
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
          then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) := by
    intro x
    have hF : ¬ (∃ h : shiftBoolVec x.1 false ≠ zeroState k,
        (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
          (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true) := by
      rintro ⟨h1, -, h2⟩
      have hl := shift_last_bit hk x.1 false
      rw [hbridge] at h2
      have h2' : shiftBoolVec x.1 false ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true := h2
      rw [hl] at h2'
      exact Bool.false_ne_true h2'
    have hTval : ∀ h : shiftBoolVec x.1 true ≠ zeroState k,
        ((⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true) ↔
        x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true := by
      intro h
      have hp := shift_penult_bit hk x.1 true
      have hl := shift_last_bit hk x.1 true
      constructor
      · rintro ⟨h1, -⟩
        have h1' : shiftBoolVec x.1 true ⟨k - 2, by omega⟩ = true := h1
        rw [hp] at h1'
        exact h1'
      · intro hx1
        constructor
        · have h1' : shiftBoolVec x.1 true ⟨k - 2, by omega⟩ = true := by
            rw [hp]; exact hx1
          exact h1'
        · have h2' : shiftBoolVec x.1 true ⟨k - 2 + 1, by omega⟩ = true := by
            rw [hbridge]; exact hl
          exact h2'
    rw [if_neg hF]
    by_cases hx1 : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
    · rw [if_pos hx1]
      have hT : (∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true) :=
        ⟨shiftBoolVec_true_ne_zeroState (by omega) x.1,
          (hTval _).mpr hx1⟩
      rw [if_pos hT]
      ring
    · rw [if_neg hx1]
      have hT : ¬ (∃ h : shiftBoolVec x.1 true ≠ zeroState k,
          (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
            (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true) := by
        rintro ⟨h1, h2⟩
        exact hx1 ((hTval h1).mp h2)
      rw [if_neg hT]
      ring
  have hpt : ∀ x : NonzeroState k,
      yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          (fun _ ↦ 1) (dropFirst x.1) ≤
        ((if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
          yaglomLimit k p q x := by
    intro x
    rw [hcoeff x]
    by_cases hx1 : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
    · rw [if_pos hx1, if_pos hx1, if_pos hx1]
      have hle := one_sub_surv_le (p := p) (q := q) hk x.1
      have hnn : 0 ≤ yaglomLimit k p q x := (hpos x).le
      have h1 : yaglomLimit k p q x *
            (1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1) * 1 ≤
          ((p : ℝ) * (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) +
            (q : ℝ) * (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0)) *
            yaglomLimit k p q x := by
        by_cases hL : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
          by_cases h0 : x.1 ⟨0, by omega⟩ = true <;>
          simp [hL, h0] at hle ⊢ <;>
          nlinarith [hle, hnn, hp0, hq0, hpos x]
      have hw1 : (fun _ ↦ (1 : ℝ)) (dropFirst x.1) = 1 := rfl
      rw [hw1, if_pos hx1]
      have h2 : (p : ℝ) * (1 : ℝ) = (p : ℝ) * (1 : ℝ) := rfl
      simpa [hx1] using h1
    · rw [if_neg hx1, if_neg hx1, if_neg hx1]
      simp
  have hsumle : (∑ x : NonzeroState k,
        yaglomLimit k p q x *
          ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
              (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
            then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
           (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
              (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
                (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
            then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
          (fun _ ↦ 1) (dropFirst x.1)) ≤
      ∑ x : NonzeroState k,
        ((if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
          yaglomLimit k p q x :=
    Finset.sum_le_sum fun x _ ↦ hpt x
  have hsplit : (∑ x : NonzeroState k,
        ((if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
          yaglomLimit k p q x) =
      (∑ x : NonzeroState k,
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) +
      (∑ x : NonzeroState k,
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
  have hpiece1 : (∑ x : NonzeroState k,
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) =
      (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
    have e1 : ∀ x : NonzeroState k,
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x =
          (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then (p : ℝ) * yaglomLimit k p q x else 0) := by
      intro x
      by_cases hL : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;> simp [hL]
    rw [Finset.sum_congr rfl (fun x _ ↦ e1 x), ← Finset.sum_filter, abit, Finset.mul_sum]
  have hpiece2 : (∑ x : NonzeroState k,
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x) =
      (q : ℝ) * a0k p q hk := by
    have e2 : ∀ x : NonzeroState k,
        (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
            (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0) *
          yaglomLimit k p q x =
          (if x.1 ⟨0, by omega⟩ = true ∧
              x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true
            then (q : ℝ) * yaglomLimit k p q x else 0) := by
      intro x
      by_cases h1 : x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true <;>
        by_cases h0 : x.1 ⟨0, by omega⟩ = true <;>
        simp [h1, h0]
    rw [Finset.sum_congr rfl (fun x _ ↦ e2 x), ← Finset.sum_filter, a0k, Finset.mul_sum]
  calc (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) *
        bpair (k := k) p q (k - 2) (by omega)
      = ∑ x : NonzeroState k,
          yaglomLimit k p q x *
            ((if ∃ h : shiftBoolVec x.1 false ≠ zeroState k,
                (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
                  (⟨shiftBoolVec x.1 false, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
              then surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0) +
             (if ∃ h : shiftBoolVec x.1 true ≠ zeroState k,
                (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2, by omega⟩ = true ∧
                  (⟨shiftBoolVec x.1 true, h⟩ : NonzeroState k).1 ⟨k - 2 + 1, by omega⟩ = true
              then 1 - surviveProb (twoEdgeLengths 1 k) (twoEdgeProb p q) x.1 else 0)) *
            (fun _ ↦ 1) (dropFirst x.1) := h
    _ ≤ ∑ x : NonzeroState k,
          ((if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (p : ℝ) *
              (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (1 : ℝ) else 0) else 0) +
            (if x.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = true then (q : ℝ) *
              (if x.1 ⟨0, by omega⟩ = true then (1 : ℝ) else 0) else 0)) *
            yaglomLimit k p q x := hsumle
    _ ≤ (p : ℝ) * abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
          (q : ℝ) * a0k p q hk := by
        rw [hsplit, hpiece1, hpiece2]

/-- Elimination: (rho^k - q^2) * a0k ≤ p * (rho^(k-1) + q) * abit (k-1). -/
theorem elimination {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ k - (q : ℝ) ^ 2) * a0k p q hk ≤
      (p : ℝ) * ((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) ^ (k - 1) + (q : ℝ)) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
  set r := rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) with hr_def
  have hrpos : 0 < r := rho_pos hk hp0 hp1 hq0 hq1
  have hA := boundA hk hp0 hp1 hq0 hq1
  have hB := boundB hk hp0 hp1 hq0 hq1
  have hblast := bpair_last hk hp0 hp1 hq0 hq1
  have hpow1 : r ^ (k - 1) * bpair (k := k) p q 0 (by omega) =
      r * bpair (k := k) p q (k - 2) (by omega) := by
    rw [hblast]
    have hkk : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [hkk]
    rw [pow_succ]
    ring
  have hA' : r ^ k * a0k p q hk ≤
      (p : ℝ) * (r ^ (k - 1) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) +
        (q : ℝ) * (r * bpair (k := k) p q (k - 2) (by omega)) := by
    calc r ^ k * a0k p q hk
        = (r ^ (k - 1) * r) * a0k p q hk := by
          rw [← pow_succ, show (k - 1) + 1 = k by omega]
      _ = r ^ (k - 1) * (r * a0k p q hk) := by rw [mul_assoc]
      _ ≤ r ^ (k - 1) * ((p : ℝ) *
            abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) +
            (q : ℝ) * bpair (k := k) p q 0 (by omega)) :=
          mul_le_mul_of_nonneg_left hA (pow_pos hrpos (k - 1)).le
      _ = (p : ℝ) * (r ^ (k - 1) *
            abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) +
            (q : ℝ) * (r ^ (k - 1) * bpair (k := k) p q 0 (by omega)) := by ring
      _ = (p : ℝ) * (r ^ (k - 1) *
            abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) +
            (q : ℝ) * (r * bpair (k := k) p q (k - 2) (by omega)) := by rw [hpow1]
  have hqB := mul_le_mul_of_nonneg_left hB hq0.le
  have hexp : (p : ℝ) * (r ^ (k - 1) + (q : ℝ)) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) =
      (p : ℝ) * (r ^ (k - 1) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) +
      (q : ℝ) * ((p : ℝ) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) := by ring
  have hsq : (q : ℝ) ^ 2 * a0k p q hk = (q : ℝ) * ((q : ℝ) * a0k p q hk) := by ring
  rw [sub_mul, hexp, hsq]
  linarith [hA', hqB]
/-- The Yaglom back-ratio as a quotient of the corner and last-bit masses. -/
theorem yaglomBackRatio_eq {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval} :
    yaglomBackRatio k p q =
      a0k p q hk / abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
  classical
  have hk0 : 0 < k := by omega
  rw [yaglomBackRatio, dite_eq_left_of_eq_true (eq_true hk0), a0k, abit]

/-- Universal bound on the Yaglom back-ratio. -/
theorem yaglomBackRatio_le_universal {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    yaglomBackRatio k p q ≤
      (((rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k))⁻¹ + 1) / (1 - (q : ℝ))) *
        (p : ℝ) := by
  classical
  set r := rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) with hr_def
  have hrpos : 0 < r := rho_pos hk hp0 hp1 hq0 hq1
  have hApos : 0 < abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) :=
    abit_pos hk hp0 hp1 hq0 hq1 _ _
  have hqrk : (q : ℝ) < r ^ k := q_lt_rho_pow hk hp0 hp1 hq0 hq1
  have helim := elimination hk hp0 hp1 hq0 hq1
  have hq2 : (q : ℝ) ^ 2 < r ^ k * (q : ℝ) := by
    have h := mul_lt_mul_of_pos_right hqrk hq0
    calc (q : ℝ) ^ 2 = (q : ℝ) * (q : ℝ) := by rw [pow_two]
      _ < r ^ k * (q : ℝ) := h
  have hCnn : 0 ≤ a0k p q hk := (a0k_pos hk hp0 hp1 hq0 hq1).le
  have hstep1 : r ^ k * (1 - (q : ℝ)) * a0k p q hk ≤
      (p : ℝ) * (r ^ (k - 1) + (q : ℝ)) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
    have hle2 : (r ^ k - (q : ℝ) ^ 2) * a0k p q hk ≥ r ^ k * (1 - (q : ℝ)) * a0k p q hk := by
      have hsub : r ^ k * (1 - (q : ℝ)) ≤ r ^ k - (q : ℝ) ^ 2 := by
        have : (q : ℝ) ^ 2 ≤ r ^ k * (q : ℝ) := hq2.le
        nlinarith [this]
      exact mul_le_mul_of_nonneg_right hsub hCnn
    linarith [hle2, helim]
  have hgoal : a0k p q hk ≤
      ((r⁻¹ + 1) / (1 - (q : ℝ))) * (p : ℝ) *
        abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := by
    have h1q : (0 : ℝ) < 1 - (q : ℝ) := by linarith
    have hrk : (0 : ℝ) < r ^ k := pow_pos hrpos _
    have hinv : r⁻¹ * r ^ k = r ^ (k - 1) := by
      have e : r ^ k = r * r ^ (k - 1) := by
        rw [← pow_succ', show (k - 1) + 1 = k by omega]
      rw [e]
      field_simp
    have hqq : r ^ (k - 1) + (q : ℝ) ≤ (r⁻¹ + 1) * r ^ k := by
      rw [add_mul, hinv, one_mul]
      linarith [hqrk.le]
    have key : (r ^ k * (1 - (q : ℝ))) * a0k p q hk ≤
        (r ^ k * (1 - (q : ℝ))) *
          (((r⁻¹ + 1) / (1 - (q : ℝ))) * (p : ℝ) *
            abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) := by
      have eR : (r ^ k * (1 - (q : ℝ))) *
            (((r⁻¹ + 1) / (1 - (q : ℝ))) * (p : ℝ) *
              abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) =
          (r⁻¹ + 1) * r ^ k * ((p : ℝ) *
            abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) := by
        field_simp
      rw [eR]
      calc (r ^ k * (1 - (q : ℝ))) * a0k p q hk
          = r ^ k * (1 - (q : ℝ)) * a0k p q hk := by ring
        _ ≤ (p : ℝ) * (r ^ (k - 1) + (q : ℝ)) *
              abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one) := hstep1
        _ = (r ^ (k - 1) + (q : ℝ)) * ((p : ℝ) *
              abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) := by ring
        _ ≤ ((r⁻¹ + 1) * r ^ k) * ((p : ℝ) *
              abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) :=
            mul_le_mul_of_nonneg_right hqq (mul_nonneg hp0.le hApos.le)
        _ = (r⁻¹ + 1) * r ^ k * ((p : ℝ) *
              abit p q (k - 1) (Nat.sub_lt (by omega) zero_lt_one)) := rfl
    exact le_of_mul_le_mul_left key (mul_pos hrk h1q)
  rw [yaglomBackRatio_eq hk, div_le_iff₀ hApos]
  exact hgoal

/-- Uniform bound on the Yaglom back-ratio under the AssumptionConjecture
hypotheses. -/
theorem yaglomBackRatio_le_all (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k) (p q : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / (2 * (d : ℝ)))
    (hq0 : 1 / (2 * (d : ℝ) ^ k) < (q : ℝ)) (hq1 : (q : ℝ) < 2 / (d : ℝ) ^ k) :
    yaglomBackRatio k p q ≤ (4 * (d : ℝ) + 2) * (p : ℝ) := by
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hdpos _
  have hdk4 : (4 : ℝ) ≤ (d : ℝ) ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd2 2
      _ ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hp1' : (p : ℝ) < 1 := by
    have h : (1 : ℝ) / (2 * (d : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
      linarith [hd2]
    linarith [hp1, h]
  have hqpos : 0 < (q : ℝ) := by
    have h : (0 : ℝ) < 1 / (2 * (d : ℝ) ^ k) := by positivity
    linarith [hq0, h]
  have hqhalf : (q : ℝ) < 1 / 2 := by
    have h : 2 / (d : ℝ) ^ k ≤ 1 / 2 := by
      rw [div_le_iff₀ hdk_pos]
      linarith [hdk4]
    linarith [hq1, h]
  have hq1' : (q : ℝ) < 1 := by linarith [hqhalf]
  have huniv := yaglomBackRatio_le_universal hk hp0 hp1' hqpos hq1'
  set r := rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) with hr_def
  have hrpos : 0 < r := rho_pos hk hp0 hp1' hqpos hq1'
  have hqrk : (q : ℝ) < r ^ k := q_lt_rho_pow hk hp0 hp1' hqpos hq1'
  have hrho_gt : 1 / (2 * (d : ℝ)) < r := by
    have hle : (1 / (2 * (d : ℝ))) ^ k ≤ 1 / (2 * (d : ℝ) ^ k) := by
      rw [div_pow, one_pow]
      have h2k : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k)
      rw [mul_pow]
      have hge : (2 : ℝ) * (d : ℝ) ^ k ≤ 2 ^ k * (d : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right h2k hdk_pos.le
      have hpos1 : (0 : ℝ) < 2 * (d : ℝ) ^ k := by positivity
      have hpos2 : (0 : ℝ) < 2 ^ k * (d : ℝ) ^ k := by positivity
      exact one_div_le_one_div_of_le hpos1 hge
    have hlt : (1 / (2 * (d : ℝ))) ^ k < r ^ k := lt_of_le_of_lt hle (lt_trans hq0 hqrk)
    exact lt_of_pow_lt_pow_left₀ k (by positivity) hlt
  have hinv : r⁻¹ < 2 * (d : ℝ) := by
    have h := (inv_lt_inv₀ hrpos (by positivity : (0:ℝ) < 1 / (2 * (d : ℝ)))).mpr hrho_gt
    have e : (1 / (2 * (d : ℝ)))⁻¹ = 2 * (d : ℝ) := by field_simp
    rwa [e] at h
  have h1q : (1 : ℝ) / 2 < 1 - (q : ℝ) := by linarith [hqhalf]
  have hfactor : (r⁻¹ + 1) / (1 - (q : ℝ)) ≤ 4 * (d : ℝ) + 2 := by
    have h1 : (0 : ℝ) < 1 - (q : ℝ) := by linarith [hq1']
    have h2 : (1 - (q : ℝ))⁻¹ < 2 := by
      have h := (inv_lt_inv₀ h1 (by norm_num : (0:ℝ) < 1 / 2)).mpr h1q
      have e : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
      rwa [e] at h
    have h3 : (0 : ℝ) ≤ 1 - (q : ℝ) := h1.le
    rw [div_le_iff₀ h1]
    nlinarith [hinv, h2, h3, hdpos, hrpos]
  calc yaglomBackRatio k p q
      ≤ ((r⁻¹ + 1) / (1 - (q : ℝ))) * (p : ℝ) := huniv
    _ ≤ (4 * (d : ℝ) + 2) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor hp0.le

/-- The Section 3 assumption (uniform in k) for all d ≥ 2. -/
theorem assumptionConjecture_all (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 2 ≤ k) :
    AssumptionConjecture d hd k := by
  classical
  refine ⟨(4 * (d : ℝ) + 2) + (d : ℝ), by positivity, fun p q hp0 hp1 hq0 hq1 ↦ ?_⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hdpos _
  have hdk4 : (4 : ℝ) ≤ (d : ℝ) ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd2 2
      _ ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hp_lt1 : (p : ℝ) < 1 := by
    have h : (1 : ℝ) / (2 * (d : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
      linarith [hd2]
    linarith [hp1, h]
  have hq_pos : 0 < (q : ℝ) := by
    have h : (0 : ℝ) < 1 / (2 * (d : ℝ) ^ k) := by positivity
    linarith [hq0, h]
  have hq_lt1 : (q : ℝ) < 1 := by
    have h : 2 / (d : ℝ) ^ k ≤ 1 / 2 := by
      rw [div_le_iff₀ hdk_pos]
      linarith [hdk4]
    linarith [hq1, h]
  have hyle := yaglomBackRatio_le_all d hd hk p q hp0 hp1 hq0 hq1
  have hε : 0 < (d : ℝ) * (p : ℝ) := mul_pos hdpos hp0
  obtain ⟨N, hkN, hN⟩ := tendsto_condBackReachProb d hd hk hp0 hp_lt1 hq_pos hq_lt1
    ((d : ℝ) * (p : ℝ)) hε
  refine ⟨N, hkN, fun M n hnN hnM ↦ ?_⟩
  have hdist := abs_lt.mp (hN M n hnN hnM)
  linarith [hyle, hdist.2]

/-- Derivative of the critical curve at 0, within Ici 0. -/
theorem hasDerivWithinAt_qc_zero_all (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 2 ≤ k) :
    HasDerivWithinAt (fun x : ℝ ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x))
      (-(d : ℝ) ^ (1 - (k : ℤ))) (Set.Ici 0) 0 := by
  have hA := assumptionConjecture_all d hd k hk
  have hδ : (0 : ℝ) < (d : ℝ)⁻¹ := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact inv_pos.mpr hdpos
  have hmem : Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) ∈ nhdsWithin 0 (Set.Ici (0 : ℝ)) := by
    have hiff : (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) ∈ nhdsWithin 0 (Set.Icc 0 ((d : ℝ)⁻¹))) ↔
        (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) ∈ nhdsWithin 0 (Set.Ici 0)) :=
      (tfae_mem_nhdsGE hδ (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹))).out 2 1 (by simp) (by simp)
    exact hiff.mp self_mem_nhdsWithin
  exact (hasDerivWithinAt_qc_zero_of_assumption d hd hk hA).mono_of_mem_nhdsWithin hmem

/-- Non-concavity of the critical curve near 0, for all d ≥ 2 and k ≥ 2. -/
theorem conjectureConvexity_all (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 2 ≤ k) :
    ConjectureConvexity d k := by
  exact conjectureConvexity_of_assumption d hd hk (assumptionConjecture_all d hd k hk)

end Perc
