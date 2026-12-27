import Papers.arxiv_2012_07764.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Iterative graph normalization: activation functions and trapping regions
-/

namespace Ign

open Finset Filter Topology Papers.arxiv_2012_07764

/-- The properties of a continuous activation function that are used. -/
structure Act (h : ℝ → ℝ) : Prop where
  maps : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ h u ∧ h u ≤ 1
  zero : h 0 = 0
  one : h 1 = 1
  pos : ∀ u, 0 < u → u ≤ 1 → 0 < h u
  le_self : ∀ u, 0 ≤ u → u ≤ 1 / 2 → h u ≤ u
  ratio : ∀ u v, 0 ≤ u → u ≤ 1 / 3 → 1 / 2 ≤ v → v ≤ 1 → h u * v ≤ u * h v
  quarter : ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ u, 0 ≤ u → u ≤ 1 / 4 → h u ≤ ρ * u
  cont : ContinuousOn h (Set.Icc 0 1)

theorem chord {h : ℝ → ℝ} {s : Set ℝ} (hc : ConvexOn ℝ s h) (h0 : (0 : ℝ) ∈ s) (hz : h 0 = 0)
    {u v : ℝ} (hv : v ∈ s) (hv0 : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v) : h u * v ≤ u * h v := by
  have h1 : u / v ≤ 1 := (div_le_one hv0).2 huv
  have h2 := hc.2 h0 hv (sub_nonneg.2 h1) (div_nonneg hu hv0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hz] at h2
  rw [div_mul_cancel₀ _ hv0.ne'] at h2
  calc h u * v ≤ u / v * h v * v := mul_le_mul_of_nonneg_right h2 hv0.le
    _ = u * h v := by field_simp

theorem half_lt {h : ℝ → ℝ} {s : Set ℝ} (hc : StrictConvexOn ℝ s h) (h0 : (0 : ℝ) ∈ s)
    (hz : h 0 = 0) {v : ℝ} (hv : v ∈ s) (hv0 : 0 < v) : 2 * h (v / 2) < h v := by
  have h2 := hc.2 h0 hv hv0.ne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, hz] at h2
  rw [show 1 / 2 * v = v / 2 by ring] at h2
  linarith

theorem Act.of {h : ℝ → ℝ} (hh : IsActivationFun h) (hc : ContinuousOn h (Set.Icc 0 1)) :
    Act h := by
  have maps : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ h u ∧ h u ≤ 1 := fun u h1 h2 => hh.mapsTo ⟨h1, h2⟩
  have hz := hh.map_zero
  have ho := hh.map_one
  -- strict convexity on the first half and the bound at the midpoint
  have half : StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) h ∧ h (1 / 2) ≤ 1 / 2 := by
    rcases hh.convex_or_sigmoid with h1 | ⟨h1, h2, -⟩
    · refine ⟨h1.subset (Set.Icc_subset_Icc_right (by norm_num)) (convex_Icc _ _), ?_⟩
      have := half_lt h1 (by norm_num) hz (v := 1) (by norm_num) one_pos
      linarith
    · exact ⟨h2, h1.le⟩
  have z2 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by norm_num
  have le_self : ∀ u, 0 ≤ u → u ≤ 1 / 2 → h u ≤ u := by
    intro u h1 h2
    have := chord half.1.convexOn z2 hz (v := 1 / 2) (by norm_num) (by norm_num) h1 h2
    nlinarith [half.2]
  have upper : StrictConvexOn ℝ (Set.Icc 0 1) h ∨ ∀ v, 1 / 2 ≤ v → v ≤ 1 → v ≤ h v := by
    rcases hh.convex_or_sigmoid with h1 | ⟨h1, -, h2⟩
    · exact Or.inl h1
    · right
      intro v h3 h4
      have := h2.concaveOn.2 (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 by norm_num)
        (show (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 by norm_num)
        (show (0 : ℝ) ≤ 2 - 2 * v by linarith) (show (0 : ℝ) ≤ 2 * v - 1 by linarith) (by ring)
      simp only [smul_eq_mul, h1, ho] at this
      rw [show (2 - 2 * v) * (1 / 2) + (2 * v - 1) * 1 = v by ring] at this
      exact this
  refine ⟨maps, hz, ho, ?_, le_self, ?_, ?_, hc⟩
  · intro u h1 h2
    rcases upper with h3 | h3
    · have := half_lt h3 (by norm_num) hz ⟨h1.le, h2⟩ h1
      linarith [(maps (u / 2) (by linarith) (by linarith)).1]
    · rcases le_total u (1 / 2) with h4 | h4
      · have := half_lt half.1 z2 hz ⟨h1.le, h4⟩ h1
        linarith [(maps (u / 2) (by linarith) (by linarith)).1]
      · linarith [h3 u h4 h2]
  · intro u v h1 h2 h3 h4
    rcases upper with h5 | h5
    · exact chord h5.convexOn (by norm_num) hz ⟨by linarith, h4⟩ (by linarith) h1 (by linarith)
    · have h6 := le_self u h1 (by linarith)
      have h7 := h5 v h3 h4
      nlinarith [(maps u h1 (by linarith)).1]
  · refine ⟨4 * h (1 / 4), by linarith [(maps (1 / 4) (by norm_num) (by norm_num)).1], ?_, ?_⟩
    · have := half_lt half.1 z2 hz (v := 1 / 2) (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at this
      linarith [half.2]
    · intro u h1 h2
      have := chord half.1.convexOn z2 hz (v := 1 / 4) (by norm_num) (by norm_num) h1 h2
      linarith

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℝ → ℝ}

theorem step_apply (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    actGraphNorm G h x i = h (x i / (x i + ∑ j ∈ G.neighborFinset i, x j)) := by
  rw [actGraphNorm_apply, graphNorm_apply]

/-- The normalized weights lie in `[0, 1]`. -/
theorem quot_mem {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) :
    0 ≤ x i / (x i + ∑ j ∈ G.neighborFinset i, x j) ∧
      x i / (x i + ∑ j ∈ G.neighborFinset i, x j) ≤ 1 := by
  have hs : 0 ≤ ∑ j ∈ G.neighborFinset i, x j := sum_nonneg fun j _ => hx j
  exact ⟨div_nonneg (hx i) (by linarith [hx i]), div_le_one_of_le₀ (by linarith) (by linarith [hx i])⟩

theorem step_norm (H : Act h) {x : V → ℝ} (hx : IsNormalizable G x) :
    IsNormalizable G (actGraphNorm G h x) := by
  have key : ∀ i, 0 < x i → 0 < actGraphNorm G h x i := by
    intro i hi
    rw [step_apply]
    have hs : 0 ≤ ∑ j ∈ G.neighborFinset i, x j := sum_nonneg fun j _ => hx.1 j
    exact H.pos _ (div_pos hi (by linarith)) (quot_mem hx.1 i).2
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [step_apply]
    exact (H.maps _ (quot_mem hx.1 i).1 (quot_mem hx.1 i).2).1
  · rcases hx.2 i with h1 | ⟨j, h1, h2⟩
    · exact Or.inl (key i h1)
    · exact Or.inr ⟨j, h1, key j h2⟩

theorem iter_norm (H : Act h) {x : V → ℝ} (hx : IsNormalizable G x) (k : ℕ) :
    IsNormalizable G (actGraphNormIter G h k x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [actGraphNormIter_succ]; exact step_norm H ih

theorem step_cont (H : Act h) : ContinuousOn (actGraphNorm G h) {x | IsNormalizable G x} := by
  rw [continuousOn_pi]
  intro i
  have e : (fun x => actGraphNorm G h x i) =
      h ∘ fun x : V → ℝ => x i / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
    funext x; exact step_apply G h x i
  rw [e]
  refine H.cont.comp ?_ fun x hx => quot_mem hx.1 i
  refine ContinuousOn.div (continuous_apply i).continuousOn ((continuous_apply i).add
    (continuous_finsetSum _ fun j _ => continuous_apply j)).continuousOn fun x hx => ?_
  exact ((isNormalizable_iff G x).1 hx).2 i |>.ne'

theorem iter_cont (H : Act h) (k : ℕ) :
    ContinuousOn (actGraphNormIter G h k) {x | IsNormalizable G x} := by
  induction k with
  | zero =>
    have : actGraphNormIter G h 0 = id := by funext x; simp
    rw [this]; exact continuousOn_id
  | succ k ih =>
    have : actGraphNormIter G h (k + 1) = actGraphNorm G h ∘ actGraphNormIter G h k := by
      funext x; simp
    rw [this]
    exact (step_cont H).comp ih fun x hx => iter_norm H hx k

theorem iter_add (G : SimpleGraph V) (h : ℝ → ℝ) (k m : ℕ) (x : V → ℝ) :
    actGraphNormIter G h (k + m) x = actGraphNormIter G h k (actGraphNormIter G h m x) := by
  rw [actGraphNormIter_def, actGraphNormIter_def, actGraphNormIter_def, Function.iterate_add_apply]

/-- The trapping region: `b` is almost `1` and its neighbours are almost `0`. -/
def Trap (G : SimpleGraph V) (δ ε : ℝ) (b : V) : Set (V → ℝ) :=
  {x | 1 - δ < x b ∧ ∀ j, G.Adj b j → x j < ε}

theorem isOpen_trap (δ ε : ℝ) (b : V) : IsOpen (Trap G δ ε b) := by
  have e : Trap G δ ε b = {x | 1 - δ < x b} ∩ ⋂ j, {x | G.Adj b j → x j < ε} := by
    ext x; simp [Trap]
  rw [e]
  refine (isOpen_lt continuous_const (continuous_apply b)).inter (isOpen_iInter_of_finite fun j => ?_)
  by_cases hj : G.Adj b j
  · simpa [hj] using isOpen_lt (continuous_apply j) continuous_const
  · simp [hj]

/-- **Trapping.** In a small enough trapping region the vertex `b` wins. -/
theorem trap (H : Act h) (V : Type*) [Fintype V] : ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (b : V) (x : V → ℝ), IsNormalizable G x →
      x ∈ Trap G δ ε b →
        Tendsto (fun k => actGraphNormIter G h k x b) atTop (𝓝 1) ∧
        ∀ j, G.Adj b j → Tendsto (fun k => actGraphNormIter G h k x j) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := H.quarter
  have hc1 : ContinuousWithinAt h (Set.Icc 0 1) 1 := H.cont 1 (by norm_num)
  have hδ : 0 < (1 - ρ) / 2 := by linarith
  obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hc1 _ hδ
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hε : 0 < min (1 / 8) (η / (2 * n + 1)) := lt_min (by norm_num) (by positivity)
  set ε := min (1 / 8) (η / (2 * n + 1)) with hεd
  have hε1 : ε ≤ 1 / 8 := min_le_left _ _
  have hε2 : 2 * n * ε < η := by
    have h1 : ε * (2 * n + 1) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨(1 - ρ) / 2, ε, hδ, hε, fun G _ b x hx hT => ?_⟩
  set r := 2 * ρ / (1 + ρ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have sumle : ∀ (y : V → ℝ) (c : ℝ), 0 ≤ c → (∀ j, G.Adj b j → y j ≤ c) →
      ∑ j ∈ G.neighborFinset b, y j ≤ n * c := by
    intro y c hc hy
    calc ∑ j ∈ G.neighborFinset b, y j ≤ ∑ j ∈ G.neighborFinset b, c :=
          sum_le_sum fun j hj => hy j ((G.mem_neighborFinset b j).1 hj)
      _ = (G.neighborFinset b).card * c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * c := mul_le_mul_of_nonneg_right (by rw [hn]; exact_mod_cast card_le_univ _) hc
  have key : ∀ k, 1 - (1 - ρ) / 2 < actGraphNormIter G h k x b ∧
      ∀ j, G.Adj b j → actGraphNormIter G h k x j < ε * r ^ k ∨
        actGraphNormIter G h k x j ≤ ε * r ^ k ∧ actGraphNormIter G h k x j < ε := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hT.1, fun j hj => Or.inl (by simpa using hT.2 j hj)⟩
    | succ k ih =>
      have hN := iter_norm (G := G) H hx k
      rw [actGraphNormIter_succ]
      generalize actGraphNormIter G h k x = y at ih hN
      have hrk : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
      have ih2 : ∀ j, G.Adj b j → y j ≤ ε * r ^ k ∧ y j < ε := by
        intro j hj
        rcases ih.2 j hj with h1 | h1
        · exact ⟨h1.le, h1.trans_le (mul_le_of_le_one_right hε.le hrk)⟩
        · exact h1
      have yb : 1 / 2 ≤ y b := by linarith [ih.1]
      constructor
      · rw [step_apply]
        have hs := sumle y ε hε.le fun j hj => (ih2 j hj).2.le
        have hs0 : 0 ≤ ∑ j ∈ G.neighborFinset b, y j := sum_nonneg fun j _ => hN.1 j
        have q := quot_mem (G := G) hN.1 b
        have q1 : 1 - 2 * n * ε ≤ y b / (y b + ∑ j ∈ G.neighborFinset b, y j) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [mul_nonneg hn0 hε.le]
        have := hη' ⟨q.1, q.2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, H.one, abs_lt] at this
        linarith [this.1]
      · intro j hj
        right
        rw [step_apply]
        have hs : y b ≤ ∑ i ∈ G.neighborFinset j, y i :=
          single_le_sum (fun i _ => hN.1 i) ((G.mem_neighborFinset j b).2 hj.symm)
        have q := quot_mem (G := G) hN.1 j
        have q1 : y j / (y j + ∑ i ∈ G.neighborFinset j, y i) ≤ y j / y b :=
          div_le_div_of_nonneg_left (hN.1 j) (by linarith) (by linarith [hN.1 j])
        have q2 : y j / y b ≤ 1 / 4 := by
          rw [div_le_iff₀ (by linarith)]; linarith [(ih2 j hj).2]
        have q3 := hρ _ q.1 (q1.trans q2)
        have q4 : ρ * (y j / y b) ≤ r * y j := by
          rw [hr, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_nonneg hρ0 (hN.1 j), ih.1]
        have q5 := (q3.trans (mul_le_mul_of_nonneg_left q1 hρ0)).trans q4
        constructor
        · calc _ ≤ r * y j := q5
            _ ≤ r * (ε * r ^ k) := mul_le_mul_of_nonneg_left (ih2 j hj).1 hr0
            _ = ε * r ^ (k + 1) := by ring
        · exact (q5.trans (mul_le_of_le_one_left (hN.1 j) hr1.le)).trans_lt (ih2 j hj).2
  have hN := fun k => iter_norm (G := G) H hx k
  have small : ∀ k j, G.Adj b j → actGraphNormIter G h k x j ≤ ε * r ^ k := fun k j hj => by
    rcases (key k).2 j hj with h1 | h1
    · exact h1.le
    · exact h1.1
  have lim0 : Tendsto (fun k => ε * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ε
  refine ⟨?_, fun j hj => squeeze_zero (fun k => (hN k).1 j) (fun k => small k j hj) lim0⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have e : (fun k => actGraphNormIter G h (k + 1) x b) = h ∘ fun k =>
      actGraphNormIter G h k x b / (actGraphNormIter G h k x b +
        ∑ j ∈ G.neighborFinset b, actGraphNormIter G h k x j) := by
    funext k; rw [actGraphNormIter_succ, step_apply]; rfl
  rw [e]
  have h1 : Tendsto h (𝓝[Set.Icc 0 1] 1) (𝓝 1) := by
    have := hc1.tendsto; rwa [H.one] at this
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => quot_mem (hN k).1 b⟩)
  have lim1 : Tendsto (fun k => 1 - 2 * (n * (ε * r ^ k))) atTop (𝓝 1) := by
    simpa using ((lim0.const_mul n).const_mul 2).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim1 tendsto_const_nhds (fun k => ?_)
    fun k => (quot_mem (hN k).1 b).2
  have hk := (key k).1
  have hs := sumle _ (ε * r ^ k) (by positivity) (small k)
  have hs0 : 0 ≤ ∑ j ∈ G.neighborFinset b, actGraphNormIter G h k x j :=
    sum_nonneg fun j _ => (hN k).1 j
  dsimp only
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ n * (ε * r ^ k) := by positivity
  nlinarith

end Ign
