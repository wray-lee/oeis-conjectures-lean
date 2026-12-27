import Proofs.IgnTrap
import Papers.arxiv_2012_07764.CompleteAndGeometry
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Preorder.Finite

/-!
# Distinct weights do not force convergence to a maximal independent set

For every continuous activation function the iteration started from pairwise distinct positive
weights always converges to the indicator of a maximal independent set if and only if the graph is
a disjoint union of complete graphs. This refutes Conjecture 1.2 of Guigues, arXiv:2012.07764.
-/

namespace Ign

open Finset Filter Topology Papers.arxiv_2012_07764

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}

/-- The orbit of `x` converges to the indicator of a maximal independent set. -/
def ToMIS (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) : Prop :=
  ∃ S : Set V, Maximal G.IsIndepSet S ∧
    Tendsto (fun k => actGraphNormIter G h k x) atTop (𝓝 (indVec S))

/-- The orbit started from `1` on `S ∪ {b}` and `0` elsewhere: the centre `b` loses. -/
theorem star_orbit [DecidableRel G.Adj] (H : Act h) {S : Set V} (hS : G.IsIndepSet S)
    {a b c : V} (hab : G.Adj b a) (hbc : G.Adj b c) (hac : a ≠ c) (ha : a ∈ S) (hc : c ∈ S)
    {x : V → ℝ} (hx : IsNormalizable G x) (x1 : ∀ j ∈ S, x j = 1) (xb : x b = 1)
    (x0 : ∀ j, j ∉ S → j ≠ b → x j = 0) (k : ℕ) :
    ∃ p q : ℝ, 0 < p ∧ 0 ≤ q ∧ q ≤ (2 / 3) ^ k * p ∧
      (∀ j, G.Adj b j → j ∈ S → actGraphNormIter G h k x j = p) ∧
      actGraphNormIter G h k x b = q ∧
      (∀ j, j ∉ S → j ≠ b → actGraphNormIter G h k x j = 0) ∧
      actGraphNormIter G h (k + 1) x a = h (p / (p + q)) := by
  have hbS : b ∉ S := fun hb => hS hb ha hab.ne hab
  have leaf : ∀ (y : V → ℝ) (p q : ℝ), (∀ j, G.Adj b j → j ∈ S → y j = p) → y b = q →
      (∀ j, j ∉ S → j ≠ b → y j = 0) → ∀ j, G.Adj b j → j ∈ S →
      actGraphNorm G h y j = h (p / (p + q)) := by
    intro y p q h1 h2 h3 j hj hjS
    rw [step_apply, sum_eq_single b, h1 j hj hjS, h2]
    · intro i hi hib
      refine h3 i (fun hiS => ?_) hib
      exact hS hjS hiS ((G.mem_neighborFinset j i).1 hi).ne ((G.mem_neighborFinset j i).1 hi)
    · intro hb
      exact absurd ((G.mem_neighborFinset j b).2 hj.symm) hb
  suffices main : ∃ p q : ℝ, 0 < p ∧ 0 ≤ q ∧ q ≤ (2 / 3) ^ k * p ∧
      (∀ j, G.Adj b j → j ∈ S → actGraphNormIter G h k x j = p) ∧
      actGraphNormIter G h k x b = q ∧
      (∀ j, j ∉ S → j ≠ b → actGraphNormIter G h k x j = 0) by
    obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := main
    exact ⟨p, q, h1, h2, h3, h4, h5, h6, by
      rw [actGraphNormIter_succ]; exact leaf _ p q h4 h5 h6 a hab ha⟩
  induction k with
  | zero =>
    exact ⟨1, 1, one_pos, zero_le_one, by simp, fun j _ hj => by simpa using x1 j hj,
      by simpa using xb, fun j h1 h2 => by simpa using x0 j h1 h2⟩
  | succ k ih =>
    obtain ⟨p, q, hp, hq, hqp, h1, h2, h3⟩ := ih
    have hN := iter_norm (G := G) H hx k
    simp only [actGraphNormIter_succ]
    generalize actGraphNormIter G h k x = y at h1 h2 h3 hN
    have hk1 : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk0 : (0 : ℝ) < (2 / 3) ^ k := by positivity
    have hqp1 : q ≤ p := hqp.trans (mul_le_of_le_one_left hp.le hk1)
    have hv1 : 1 / 2 ≤ p / (p + q) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hv2 : p / (p + q) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hsum : 2 * p ≤ ∑ j ∈ G.neighborFinset b, y j := by
      classical
      calc 2 * p = ∑ j ∈ ({a, c} : Finset V), y j := by
            rw [sum_pair hac, h1 a hab ha, h1 c hbc hc]; ring
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hN.1 j
            rw [G.mem_neighborFinset]
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact hab
            · rw [Finset.mem_singleton.1 hj]; exact hbc
    refine ⟨h (p / (p + q)), actGraphNorm G h y b, H.pos _ (by positivity) hv2,
      (step_norm H hN).1 b, ?_, leaf y p q h1 h2 h3, rfl, ?_⟩
    · rw [step_apply, h2]
      set s := ∑ j ∈ G.neighborFinset b, y j
      have hu0 : 0 ≤ q / (q + s) := div_nonneg hq (by linarith)
      have hu1 : q / (q + s) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hr := H.ratio _ _ hu0 hu1 hv1 hv2
      have hu2 : q / (q + s) ≤ (2 / 3) ^ (k + 1) * (p / (p + q)) := by
        calc q / (q + s) ≤ q / (q + 2 * p) :=
              div_le_div_of_nonneg_left hq (by linarith) (by linarith)
          _ ≤ 2 / 3 * (q / (p + q)) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
          _ ≤ 2 / 3 * ((2 / 3) ^ k * p / (p + q)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact div_le_div_of_nonneg_right hqp (by linarith)
          _ = _ := by ring
      have hhv := H.pos _ (show 0 < p / (p + q) by positivity) hv2
      have hv0 : 0 < p / (p + q) := by positivity
      refine le_of_mul_le_mul_right (hr.trans ?_) hv0
      calc q / (q + s) * h (p / (p + q))
          ≤ (2 / 3) ^ (k + 1) * (p / (p + q)) * h (p / (p + q)) :=
            mul_le_mul_of_nonneg_right hu2 hhv.le
        _ = _ := by ring
    · intro j hj hjb
      rw [step_apply, h3 j hj hjb, zero_div, H.zero]

/-- The iterates of a path that raises the weight of one vertex. -/
theorem path_norm {w : V → ℝ} (hw : ∀ i, 0 < w i) [DecidableEq V] (b : V) {t : ℝ} (ht : 0 < t) :
    IsNormalizable G (Function.update w b t) := by
  have : ∀ i, 0 < Function.update w b t i := by
    intro i
    by_cases hi : i = b
    · subst hi; simpa using ht
    · simpa [hi] using hw i
  exact ⟨fun i => (this i).le, fun i => Or.inl (this i)⟩

/-- **Separation.** If the heaviest vertex `b` loses to a neighbour, then raising its weight
passes through distinct positive weights whose orbit reaches no maximal independent set. -/
theorem separation [DecidableRel G.Adj] [DecidableEq V] (H : Act h) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε)
    (T : ∀ (b : V) (x : V → ℝ), IsNormalizable G x → x ∈ Trap G δ ε b →
      Tendsto (fun k => actGraphNormIter G h k x b) atTop (𝓝 1) ∧
      ∀ j, G.Adj b j → Tendsto (fun k => actGraphNormIter G h k x j) atTop (𝓝 0))
    {a b : V} (hab : G.Adj b a) {w : V → ℝ} (hw : ∀ i, 0 < w i) {K : ℕ}
    (hK : actGraphNormIter G h K w ∈ Trap G δ ε a) :
    ∃ t, w b ≤ t ∧ ¬ ToMIS G h (Function.update w b t) := by
  by_contra! hall
  have hpos : ∀ t : Set.Ici (w b), 0 < (t : ℝ) := fun t => (hw b).trans_le t.2
  let γ : Set.Ici (w b) → V → ℝ := fun t => Function.update w b t
  have γN : ∀ t, IsNormalizable G (γ t) := fun t => path_norm hw b (hpos t)
  have γc : Continuous γ := continuous_const.update b continuous_subtype_val
  have ic : ∀ k, Continuous fun t => actGraphNormIter G h k (γ t) := fun k =>
    (iter_cont H k).comp_continuous γc γN
  let A : V → Set (Set.Ici (w b)) := fun v => {t | ∃ k, actGraphNormIter G h k (γ t) ∈ Trap G δ ε v}
  have Ao : ∀ v, IsOpen (A v) := by
    intro v
    have e : A v = ⋃ k, (fun t => actGraphNormIter G h k (γ t)) ⁻¹' Trap G δ ε v := by
      ext t; simp [A]
    rw [e]
    exact isOpen_iUnion fun k => (isOpen_trap δ ε v).preimage (ic k)
  -- the limit at a vertex after entering a trapping region
  have lim : ∀ v t, t ∈ A v →
      Tendsto (fun k => actGraphNormIter G h k (γ t) v) atTop (𝓝 1) ∧
      ∀ j, G.Adj v j → Tendsto (fun k => actGraphNormIter G h k (γ t) j) atTop (𝓝 0) := by
    rintro v t ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := T v _ (iter_norm H (γN t) k) hk
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← tendsto_add_atTop_iff_nat k]
      simpa only [iter_add] using h1
    · rw [← tendsto_add_atTop_iff_nat k]
      simpa only [iter_add] using h2 j hj
  have enter : ∀ (S : Set V) (v : V) t, G.IsIndepSet S → v ∈ S →
      Tendsto (fun k => actGraphNormIter G h k (γ t)) atTop (𝓝 (indVec S)) → t ∈ A v := by
    intro S v t hS hv ht
    have : indVec S ∈ Trap G δ ε v := by
      refine ⟨by rw [indVec_apply_mem hv]; linarith, fun j hj => ?_⟩
      rw [indVec_apply_notMem fun hjS => hS hv hjS hj.ne hj]
      exact hε
    exact (ht.eventually ((isOpen_trap δ ε v).mem_nhds this)).exists
  let B : Set (Set.Ici (w b)) := ⋃ v ∈ {v | G.Adj b v}, A v
  have Bo : IsOpen B := isOpen_biUnion fun v _ => Ao v
  have cover : ∀ t, t ∈ A b ∨ t ∈ B := by
    intro t
    obtain ⟨S, hS, ht⟩ := hall t t.2
    by_cases hb : b ∈ S
    · exact Or.inl (enter S b t hS.prop hb ht)
    · right
      obtain ⟨v, hv, hbv⟩ : ∃ v ∈ S, G.Adj b v := by
        by_contra! hno
        refine hb (hS.le_of_ge (y := insert b S) ?_ (Set.subset_insert b S) (Set.mem_insert b S))
        intro u hu v hv huv
        rcases hu with rfl | hu
        · rcases hv with rfl | hv
          · exact absurd rfl huv
          · exact hno v hv
        · rcases hv with rfl | hv
          · exact fun h1 => hno u hu h1.symm
          · exact hS.prop hu hv huv
      exact Set.mem_biUnion (show v ∈ {v | G.Adj b v} from hbv) (enter S v t hS.prop hv ht)
  have disj : ∀ t, t ∈ A b → t ∉ B := by
    intro t h1 h2
    obtain ⟨v, hv, h3⟩ := Set.mem_iUnion₂.1 h2
    exact one_ne_zero (tendsto_nhds_unique (lim b t h1).1
      ((lim v t h3).2 b (SimpleGraph.Adj.symm hv)))
  have hcl : IsClopen (A b) := by
    refine ⟨⟨?_⟩, Ao b⟩
    have e : (A b)ᶜ = B := by
      ext t
      exact ⟨fun h1 => (cover t).resolve_left h1, fun h1 h2 => disj t h2 h1⟩
    rw [e]; exact Bo
  have : PreconnectedSpace (Set.Ici (w b)) := Subtype.preconnectedSpace isPreconnected_Ici
  -- `b` loses at the start
  have start : (⟨w b, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (w b)) ∉ A b := by
    intro h1
    refine disj _ h1 (Set.mem_biUnion (show a ∈ {v | G.Adj b v} from hab) ⟨K, ?_⟩)
    simpa [γ] using hK
  -- `b` wins if its weight is large
  have finish : ∃ t, t ∈ A b := by
    set s := ∑ j ∈ G.neighborFinset b, w j with hs
    have hs0 : 0 ≤ s := sum_nonneg fun j _ => (hw j).le
    have hc1 : ContinuousWithinAt h (Set.Icc 0 1) 1 := H.cont 1 (by norm_num)
    obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hc1 _ hδ
    set m := ∑ j, w j with hm
    have hm0 : ∀ j, w j ≤ m := fun j => single_le_sum (fun i _ => (hw i).le) (mem_univ j)
    have hmpos : 0 < m := (hw b).trans_le (hm0 b)
    set t := w b + 2 * m + m / ε + s / η with ht
    have e1 : 0 ≤ m / ε := by positivity
    have e2 : 0 ≤ s / η := by positivity
    have tb : w b ≤ t := by linarith
    have tpos : 0 < t := (hw b).trans_le tb
    refine ⟨⟨t, tb⟩, 1, ?_⟩
    have hN := γN ⟨t, tb⟩
    have gb : γ ⟨t, tb⟩ b = t := by simp [γ]
    have go : ∀ j, j ≠ b → γ ⟨t, tb⟩ j = w j := fun j hj => by simp [γ, hj]
    rw [show (1 : ℕ) = 0 + 1 from rfl, actGraphNormIter_succ, actGraphNormIter_zero]
    generalize γ ⟨t, tb⟩ = y at hN gb go
    constructor
    · have hsum : ∑ j ∈ G.neighborFinset b, y j = s := by
        refine sum_congr rfl fun j hj => go j ?_
        exact ((G.mem_neighborFinset b j).1 hj).ne'
      have q := quot_mem (G := G) hN.1 b
      rw [step_apply]
      rw [hsum, gb] at q ⊢
      have q1 : 1 - η < t / (t + s) := by
        rw [lt_div_iff₀ (by linarith)]
        have h1 : s < η * t := by
          have h2 : η * (s / η) = s := by field_simp
          have h3 : 0 < η * (w b + 2 * m + m / ε) := mul_pos hη (by linarith [hw b])
          rw [ht, mul_add, h2]; linarith
        nlinarith [mul_nonneg hη.le hs0]
      have := hη' ⟨q.1, q.2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [q.2])
      rw [Real.dist_eq, H.one, abs_lt] at this
      linarith [this.1]
    · intro j hj
      have hsum : t ≤ ∑ i ∈ G.neighborFinset j, y i := by
        rw [← gb]
        exact single_le_sum (fun i _ => hN.1 i) ((G.mem_neighborFinset j b).2 hj.symm)
      have q := quot_mem (G := G) hN.1 j
      rw [step_apply]
      have q1 : y j / (y j + ∑ i ∈ G.neighborFinset j, y i) ≤ m / t := by
        rw [go j hj.ne'] at q ⊢
        exact div_le_div₀ hmpos.le (hm0 j) tpos (by linarith [hw j])
      have q2 : m / t ≤ 1 / 2 := by
        rw [div_le_div_iff₀ tpos (by norm_num)]; linarith [hw b]
      have q3 : m / t < ε := by
        rw [div_lt_iff₀ tpos]
        have : ε * (m / ε) = m := by field_simp
        nlinarith [hw b]
      exact ((H.le_self _ q.1 (q1.trans q2)).trans q1).trans_lt q3
  rcases isClopen_iff.1 hcl with h1 | h1
  · obtain ⟨t, ht⟩ := finish
    rw [h1] at ht; exact ht
  · exact start (h1 ▸ Set.mem_univ _)

/-- **Main theorem, negative part.** If some vertex has two non-adjacent neighbours, then for every
continuous activation function there are pairwise distinct positive weights whose orbit converges to
no maximal independent set. -/
theorem exists_bad (hh : IsActivationFun h) (hcont : ContinuousOn h (Set.Icc 0 1))
    {a b c : V} (hab : G.Adj b a) (hbc : G.Adj b c) (hac : a ≠ c) (nac : ¬ G.Adj a c) :
    ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ Function.Injective w ∧ ¬ ToMIS G h w := by
  classical
  have H := Act.of hh hcont
  obtain ⟨δ, ε, hδ, hε, T⟩ := trap H V
  -- a maximal independent set through `a` and `c`
  have h0 : G.IsIndepSet ({a, c} : Set V) := by
    intro u hu v hv huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact nac
    · exact fun h1 => nac h1.symm
    · exact absurd rfl huv
  obtain ⟨S, hle, hS⟩ := Finite.exists_le_maximal h0
  have haS : a ∈ S := hle (by simp)
  have hcS : c ∈ S := hle (by simp)
  have hbS : b ∉ S := fun hb => hS.prop hb haS hab.ne hab
  set p : V → ℝ := fun i => if i ∈ S ∨ i = b then 1 else 0 with hp
  have p1 : ∀ j ∈ S, p j = 1 := fun j hj => by simp [hp, hj]
  have pb : p b = 1 := by simp [hp]
  have p0 : ∀ j, j ∉ S → j ≠ b → p j = 0 := fun j h1 h2 => by simp [hp, h1, h2]
  have pnn : ∀ j, 0 ≤ p j := fun j => by simp only [hp]; split_ifs <;> norm_num
  have hpN : IsNormalizable G p := by
    refine ⟨pnn, fun i => ?_⟩
    by_cases hi : i ∈ S
    · left; rw [p1 i hi]; exact one_pos
    · right
      by_contra! hno
      refine hi (hS.le_of_ge (y := insert i S) ?_ (Set.subset_insert i S) (Set.mem_insert i S))
      have hno' : ∀ v ∈ S, ¬ G.Adj i v := fun v hv h1 => by
        have := hno v h1; rw [p1 v hv] at this; linarith
      intro u hu v hv huv
      rcases hu with rfl | hu
      · rcases hv with rfl | hv
        · exact absurd rfl huv
        · exact hno' v hv
      · rcases hv with rfl | hv
        · exact fun h1 => hno' u hu h1.symm
        · exact hS.prop hu hv huv
  -- the orbit of `p` enters the trapping region of `a`
  obtain ⟨K, hK⟩ : ∃ K, actGraphNormIter G h K p ∈ Trap G δ ε a := by
    have hc1 : ContinuousWithinAt h (Set.Icc 0 1) 1 := H.cont 1 (by norm_num)
    obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hc1 _ hδ
    have l0 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (by norm_num)
    obtain ⟨k, hk1, hk2⟩ := ((l0.eventually (gt_mem_nhds hη)).and
      (l0.eventually (gt_mem_nhds hε))).exists
    refine ⟨k + 1, ?_, ?_⟩
    · obtain ⟨u, q, hu, hq, hqu, -, -, -, h1⟩ :=
        star_orbit H hS.prop hab hbc hac haS hcS hpN p1 pb p0 k
      rw [h1]
      have v1 : u / (u + q) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      have v2 : 1 - η < u / (u + q) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg hη.le hq]
      have := hη' ⟨by positivity, v1⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, H.one, abs_lt] at this
      linarith [this.1]
    · intro j hj
      obtain ⟨u, q, hu, hq, hqu, h3, h4, h5, -⟩ :=
        star_orbit H hS.prop hab hbc hac haS hcS hpN p1 pb p0 (k + 1)
      have hjS : j ∉ S := fun h1 => hS.prop haS h1 hj.ne hj
      by_cases hjb : j = b
      · rw [hjb, h4]
        have hu1 : u ≤ 1 := by
          rw [← h3 a hab haS, actGraphNormIter_succ, step_apply]
          have hN := iter_norm (G := G) H hpN k
          exact (H.maps _ (quot_mem hN.1 a).1 (quot_mem hN.1 a).2).2
        have : (2 / 3 : ℝ) ^ (k + 1) ≤ (2 / 3) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
        have h6 : (0 : ℝ) < (2 / 3) ^ (k + 1) := by positivity
        nlinarith
      · rw [h5 j hjS hjb]; exact hε
  -- distinct positive weights close to `p`, with `b` the heaviest vertex
  let e : V → ℝ := fun i => ((Fintype.equivFin V i : ℕ) + 1 : ℝ) / (Fintype.card V + 1)
  have hcard : (0 : ℝ) < Fintype.card V + 1 := by positivity
  have e0 : ∀ i, 0 < e i := fun i => by positivity
  have e1 : ∀ i, e i < 1 := fun i => by
    have : ((Fintype.equivFin V i : ℕ) : ℝ) < Fintype.card V := by
      exact_mod_cast (Fintype.equivFin V i).2
    simp only [e]; rw [div_lt_one hcard]; linarith
  have einj : Function.Injective e := by
    intro i j hij
    simp only [e] at hij
    rw [div_left_inj' hcard.ne', add_left_inj, Nat.cast_inj] at hij
    exact (Fintype.equivFin V).injective (Fin.ext hij)
  let W : ℝ → V → ℝ := fun s i => p i + s * (if i = b then 2 else e i)
  have Wc : Continuous W := by
    refine continuous_pi fun i => ?_
    exact continuous_const.add (continuous_id.mul continuous_const)
  have W0 : W 0 = p := by funext i; simp [W]
  have Wpos : ∀ s, 0 < s → ∀ i, 0 < W s i := by
    intro s hs i
    have : 0 < (if i = b then (2 : ℝ) else e i) := by split_ifs; exacts [two_pos, e0 i]
    have := mul_pos hs this
    simp only [W]; linarith [pnn i]
  have WN : ∀ s, 0 ≤ s → IsNormalizable G (W s) := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · rw [W0]; exact hpN
    · exact ⟨fun i => (Wpos s hs i).le, fun i => Or.inl (Wpos s hs i)⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hsK⟩ : ∃ s : ℝ, (0 < s ∧ s < 1) ∧
      actGraphNormIter G h K (W s) ∈ Trap G δ ε a := by
    have c1 : ContinuousWithinAt (fun s => actGraphNormIter G h K (W s)) (Set.Ici 0) 0 :=
      ((iter_cont H K).comp Wc.continuousOn fun s hs => WN s hs) 0 (Set.mem_Ici.2 le_rfl)
    have c2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), actGraphNormIter G h K (W s) ∈ Trap G δ ε a := by
      refine (c1.mono Set.Ioi_subset_Ici_self).eventually
        ((isOpen_trap δ ε a).mem_nhds ?_)
      change actGraphNormIter G h K (W 0) ∈ Trap G δ ε a
      rw [W0]; exact hK
    have c3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < 1 :=
      Ioo_mem_nhdsGT one_pos
    exact (c3.and c2).exists
  obtain ⟨t, ht, hbad⟩ := separation (G := G) H hδ hε (fun b x h1 h2 => T G b x h1 h2) hab
    (Wpos s hs0) hsK
  refine ⟨Function.update (W s) b t, ?_, ?_, hbad⟩
  · intro i
    by_cases hi : i = b
    · subst hi; simpa using (Wpos s hs0 i).trans_le ht
    · simpa [hi] using Wpos s hs0 i
  · have hbt : ∀ i, i ≠ b → W s i < t := by
      intro i hi
      refine lt_of_lt_of_le ?_ ht
      have : p i ≤ 1 := by simp only [hp]; split_ifs <;> norm_num
      simp only [W, hi, if_true, if_false, pb]
      nlinarith [e1 i]
    have hWinj : ∀ i j, i ≠ b → j ≠ b → W s i = W s j → i = j := by
      intro i j hi hj hij
      simp only [W, hi, hj, if_false] at hij
      by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S
      · rw [p1 i h1, p1 j h2] at hij
        exact einj (mul_left_cancel₀ hs0.ne' (add_left_cancel hij))
      · rw [p1 i h1, p0 j h2 hj] at hij
        nlinarith [e0 i, e1 j, mul_pos hs0 (e0 i)]
      · rw [p0 i h1 hi, p1 j h2] at hij
        nlinarith [e0 j, e1 i, mul_pos hs0 (e0 j)]
      · rw [p0 i h1 hi, p0 j h2 hj] at hij
        exact einj (mul_left_cancel₀ hs0.ne' (add_left_cancel hij))
    intro i j hij
    by_cases hi : i = b <;> by_cases hj : j = b
    · rw [hi, hj]
    · subst hi
      rw [Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij (hbt j hj).ne'
    · subst hj
      rw [Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij (hbt i hi).ne
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hWinj i j hi hj hij

/-- On a disjoint union of complete graphs the dynamics is that of the components. -/
theorem iter_clique (hG : ∀ a b c, G.Adj b a → G.Adj b c → a ≠ c → G.Adj a c) (h : ℝ → ℝ)
    (v : V) [Fintype {j // j = v ∨ G.Adj v j}] (x : V → ℝ) (k : ℕ) (j : {j // j = v ∨ G.Adj v j}) :
    actGraphNormIter G h k x j =
      actGraphNormIter (⊤ : SimpleGraph {j // j = v ∨ G.Adj v j}) h k (fun i => x i) j := by
  classical
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [actGraphNormIter_succ, actGraphNormIter_succ, step_apply, step_apply, ← ih j]
    congr 3
    simp only [← ih]
    symm
    refine sum_bij (fun i _ => (i : V)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hi
      rw [SimpleGraph.mem_neighborFinset]
      have hne : (j : V) ≠ i := fun h1 => hi (Subtype.ext h1)
      rcases j.2 with h1 | h1 <;> rcases i.2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1]; exact h2
      · rw [h2]; exact h1.symm
      · exact hG _ v _ h1 h2 hne
    · intro i _ i' _ h1
      exact Subtype.ext h1
    · intro i hi
      rw [SimpleGraph.mem_neighborFinset] at hi
      have hiv : i = v ∨ G.Adj v i := by
        by_cases h1 : i = v
        · exact Or.inl h1
        · right
          rcases j.2 with h2 | h2
          · rw [← h2]; exact hi
          · exact hG v j i h2.symm hi (Ne.symm h1)
      refine ⟨⟨i, hiv⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj]
      exact fun h1 => hi.ne (congrArg Subtype.val h1)
    · exact fun _ _ => rfl

/-- **Main theorem, positive part.** On a disjoint union of complete graphs the heaviest vertices of
the components win. -/
theorem clique_union (hG : ∀ a b c, G.Adj b a → G.Adj b c → a ≠ c → G.Adj a c)
    (hh : IsActivationFun h) (hcont : ContinuousOn h (Set.Icc 0 1)) {w : V → ℝ}
    (hw : ∀ i, 0 < w i) (hinj : Function.Injective w) : ToMIS G h w := by
  classical
  let S : Set V := {i | ∀ j, G.Adj i j → w j < w i}
  have top : ∀ v, ∃ m, (m = v ∨ G.Adj v m) ∧ ∀ j, (j = v ∨ G.Adj v j) → j ≠ m → w j < w m := by
    intro v
    obtain ⟨m, hm, hmax⟩ := (univ.filter fun j => j = v ∨ G.Adj v j).exists_max_image w
      ⟨v, by simp⟩
    refine ⟨m, (mem_filter.1 hm).2, fun j hj hjm => ?_⟩
    exact lt_of_le_of_ne (hmax j (mem_filter.2 ⟨mem_univ j, hj⟩)) fun h1 => hjm (hinj h1)
  have mS : ∀ v m, (m = v ∨ G.Adj v m) → (∀ j, (j = v ∨ G.Adj v j) → j ≠ m → w j < w m) →
      ∀ i, (i = v ∨ G.Adj v i) → (i ∈ S ↔ i = m) := by
    intro v m hm hmax i hi
    constructor
    · intro hiS
      by_contra hne
      have hadj : G.Adj i m := by
        rcases hi with rfl | hi <;> rcases hm with rfl | hm
        · exact absurd rfl hne
        · exact hm
        · exact hi.symm
        · exact hG _ v _ hi hm hne
      exact absurd (hmax i hi hne) (hiS m hadj).le.not_gt
    · rintro rfl j hj
      refine hmax j ?_ hj.ne'
      by_cases h1 : j = v
      · exact Or.inl h1
      · right
        rcases hi with rfl | hi
        · exact hj
        · exact hG v i j hi.symm hj (Ne.symm h1)
  refine ⟨S, ⟨fun i hi j hj _ hadj => ?_, fun S' hS' hSS' v hv => ?_⟩, ?_⟩
  · exact absurd (hi j hadj) (hj i hadj.symm).le.not_gt
  · obtain ⟨m, hm, hmax⟩ := top v
    have hmS : m ∈ S := (mS v m hm hmax m hm).2 rfl
    rcases hm with rfl | hm
    · exact hmS
    · exact absurd hm (hS' hv (hSS' hmS) hm.ne)
  · rw [tendsto_pi_nhds]
    intro v
    obtain ⟨m, hm, hmax⟩ := top v
    have hv : v = v ∨ G.Adj v v := Or.inl rfl
    have h1 := complete_graph_convergence (V := {j // j = v ∨ G.Adj v j}) (h := h)
      (x := fun i => w i) (m₀ := ⟨m, hm⟩) hh
      ((hcont 1 (by norm_num)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE one_pos))
      (fun i => (hw i).le) (hw m)
      fun i hi => hmax i i.2 fun h2 => hi (Subtype.ext h2)
    have h2 := (tendsto_pi_nhds.1 h1) ⟨v, hv⟩
    have e : indVec S v = indVec ({⟨m, hm⟩} : Set {j // j = v ∨ G.Adj v j}) ⟨v, hv⟩ := by
      by_cases hvm : v = m
      · rw [indVec_apply_mem ((mS v m hm hmax v hv).2 hvm), indVec_apply_mem]
        exact Subtype.ext hvm
      · rw [indVec_apply_notMem fun h3 => hvm ((mS v m hm hmax v hv).1 h3), indVec_apply_notMem]
        exact fun h3 => hvm (congrArg Subtype.val h3)
    rw [e]
    refine h2.congr fun k => ?_
    exact (iter_clique hG h v w k ⟨v, hv⟩).symm

/-- **Main theorem.** For a continuous activation function, all orbits with pairwise distinct
positive initial weights converge to maximal independent sets if and only if the graph is a disjoint
union of complete graphs. -/
theorem main (G : SimpleGraph V) (hh : IsActivationFun h) (hcont : ContinuousOn h (Set.Icc 0 1)) :
    (∀ w : V → ℝ, (∀ i, 0 < w i) → Function.Injective w → ∃ S : Set V,
      Maximal G.IsIndepSet S ∧
        Tendsto (fun k => actGraphNormIter G h k w) atTop (𝓝 (indVec S))) ↔
    ∀ a b c, G.Adj b a → G.Adj b c → a ≠ c → G.Adj a c := by
  constructor
  · intro hall a b c hab hbc hac
    by_contra nac
    obtain ⟨w, h1, h2, h3⟩ := exists_bad hh hcont hab hbc hac nac
    exact h3 (hall w h1 h2)
  · exact fun hG w h1 h2 => clique_union hG hh hcont h1 h2

/-- Conjecture 1.2 fails for the path on three vertices and every continuous activation function. -/
theorem path3 : ¬ ∃ h : ℝ → ℝ, IsActivationFun h ∧ ContinuousOn h (Set.Icc 0 1) ∧
    ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → Function.Injective w → ∃ S : Set (Fin 3),
      Maximal (SimpleGraph.pathGraph 3).IsIndepSet S ∧
        Tendsto (fun k => actGraphNormIter (SimpleGraph.pathGraph 3) h k w) atTop
          (𝓝 (indVec S)) := by
  rintro ⟨h, h1, h2, h3⟩
  have := (main (SimpleGraph.pathGraph 3) h1 h2).1 h3 0 1 2
    (by simp [SimpleGraph.pathGraph_adj]) (by simp [SimpleGraph.pathGraph_adj]) (by decide)
  simp [SimpleGraph.pathGraph_adj] at this

end Ign
