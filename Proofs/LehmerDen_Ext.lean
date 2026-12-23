import Proofs.LehmerDen_Kap
import Proofs.LehmerDen_Slot
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Vanishing for general letters

The vanishing statement for elementary letters is extended slot by slot: first to position functions
of total mass zero below the level, then to all bounded densities of mean zero.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

lemma exists_sorted (w : ℕ → ℝ) (S : Finset ℕ) : (∀ i ∈ S, ∀ j ∈ S, w i = w j → i = j) →
    ∃ l : List ℕ, l.Pairwise (fun i j => w i < w j) ∧ ∀ i, i ∈ l ↔ i ∈ S := by
  induction S using Finset.induction_on_max_value w with
  | empty => exact fun _ => ⟨[], List.Pairwise.nil, by simp⟩
  | insert a s ha hmax IH =>
    intro h
    obtain ⟨l, hl, hm⟩ := IH fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    refine ⟨l ++ [a], List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, ?_⟩, fun i => ?_⟩
    · intro i hi j hj
      rw [List.mem_singleton.mp hj]
      have hi' := (hm i).mp hi
      refine lt_of_le_of_ne (hmax i hi') fun he => ha ?_
      rw [← h i (mem_insert_of_mem hi') a (mem_insert_self _ _) he]; exact hi'
    · rw [List.mem_append, List.mem_singleton, hm, mem_insert, or_comm]

lemma Lvl.ne_y {z : ℕ → ℝ} {N : ℕ} {yq : ℚ} {a b : ℕ} (hv : Lvl z N yq a b) {i : ℕ} (hi : i < N)
    (ha : i ≠ a) (hb : i ≠ b) : z i ≠ yq := fun h => by
  rcases hv.inj i hi a hv.haN (h.trans hv.hza.symm) with h1 | ⟨_, h1, _⟩
  · exact ha h1
  · exact h1.elim ha hb

/-- The sum over the placements of elementary letters vanishes. -/
theorem SE_elem {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {z : ℕ → ℝ} {N : ℕ} {yq : ℚ} {a b : ℕ}
    (hv : Lvl z N yq a b) (a0 : ℤ) : ∀ (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    0 < m → Fintype.card ι = m → ∀ lbl : ι → ℕ, Function.Injective lbl → (∀ i, lbl i < N) →
      (∀ i, lbl i ≠ a) → (∀ i, lbl i ≠ b) → ∀ g : ι → Lett, (∀ i, Elem z yq (lbl i) (g i)) →
        SE c z N yq a b (ch a0) g = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro ι _ _ hm hcard lbl hlbl hN ha hb
  have hS : ∀ i ∈ univ.image lbl, i < N ∧ i ≠ a ∧ i ≠ b := fun i hi => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi; exact ⟨hN j, ha j, hb j⟩
  have hzinj : ∀ i ∈ univ.image lbl, ∀ j ∈ univ.image lbl, z i = z j → i = j := by
    intro i hi j hj h
    rcases hv.inj i (hS i hi).1 j (hS j hj).1 h with h1 | ⟨_, h1, _⟩
    · exact h1
    · exact absurd h1 (not_or.mpr (hS i hi).2)
  obtain ⟨L, hL, hLm⟩ := exists_sorted z ((univ.image lbl).filter fun i => (yq : ℝ) < z i)
    fun i hi j hj => hzinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  obtain ⟨R, hR, hRm⟩ := exists_sorted (fun i => -z i) ((univ.image lbl).filter fun i => z i < yq)
    fun i hi j hj h => hzinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (neg_inj.mp h)
  have hR' : R.Pairwise fun i j => z j < z i := hR.imp fun h => neg_lt_neg_iff.mp h
  have hLy : ∀ i ∈ L, (yq : ℝ) < z i := fun i hi => (mem_filter.mp ((hLm i).mp hi)).2
  have hRy : ∀ i ∈ R, z i < yq := fun i hi => (mem_filter.mp ((hRm i).mp hi)).2
  have hLS : ∀ i ∈ L, i ∈ univ.image lbl := fun i hi => (mem_filter.mp ((hLm i).mp hi)).1
  have hRS : ∀ i ∈ R, i ∈ univ.image lbl := fun i hi => (mem_filter.mp ((hRm i).mp hi)).1
  have hcov : ∀ i, lbl i ∈ L ∨ lbl i ∈ R := fun i => by
    have h1 := mem_image_of_mem lbl (mem_univ i)
    rcases lt_or_gt_of_ne (hv.ne_y (hN i) (ha i) (hb i)) with h | h
    · exact Or.inr ((hRm _).mpr (mem_filter.mpr ⟨h1, h⟩))
    · exact Or.inl ((hLm _).mpr (mem_filter.mpr ⟨h1, h⟩))
  have ndL : L.Nodup := hL.imp fun h he => by rw [he] at h; exact lt_irrefl _ h
  have ndR : R.Nodup := hR'.imp fun h he => by rw [he] at h; exact lt_irrefl _ h
  -- the letters indexed by the two lists
  let el : Fin L.length ⊕ Fin R.length → ℕ := Sum.elim L.get R.get
  have helS : ∀ x, ∃ i, lbl i = el x := by
    rintro (x | x)
    · obtain ⟨j, _, hj⟩ := mem_image.mp (hLS _ (List.get_mem L x)); exact ⟨j, hj⟩
    · obtain ⟨j, _, hj⟩ := mem_image.mp (hRS _ (List.get_mem R x)); exact ⟨j, hj⟩
  have helI : Function.Injective el := by
    rintro (i | i) (j | j) hij
    · exact congrArg _ (List.nodup_iff_injective_get.mp ndL hij)
    · have h1 := hLy _ (List.get_mem L i)
      have h2 := hRy _ (List.get_mem R j)
      simp only [el, Sum.elim_inl, Sum.elim_inr] at hij
      rw [hij] at h1; exact absurd h1 (lt_asymm h2)
    · have h1 := hLy _ (List.get_mem L j)
      have h2 := hRy _ (List.get_mem R i)
      simp only [el, Sum.elim_inl, Sum.elim_inr] at hij
      rw [← hij] at h1; exact absurd h1 (lt_asymm h2)
    · exact congrArg _ (List.nodup_iff_injective_get.mp ndR hij)
  choose ε0 hε0 using helS
  have hbij : Function.Bijective ε0 := by
    refine ⟨fun x x' h => helI (by rw [← hε0, ← hε0, h]), fun i => ?_⟩
    rcases hcov i with h | h
    · obtain ⟨x, hx⟩ := List.mem_iff_get.mp h
      exact ⟨Sum.inl x, hlbl ((hε0 _).trans hx)⟩
    · obtain ⟨x, hx⟩ := List.mem_iff_get.mp h
      exact ⟨Sum.inr x, hlbl ((hε0 _).trans hx)⟩
  let ε := Equiv.ofBijective ε0 hbij
  have hlen : L.length + R.length = m := by
    rw [← hcard, ← Fintype.card_congr ε]; simp
  have hLR : L ≠ [] ∨ R ≠ [] := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hlen
    simp at hlen; omega
  have hchar : ∀ ξ : ℕ → ℤ, (∀ i, ξ i ≠ 0) → SE c z N yq a b (ch a0) (fun i : ι =>
      ((kapA z yq (lbl i), fun x => -ch (ξ (lbl i)) x) : Lett)) = 0 := by
    intro ξ hξ
    have h := SE_char hc hv a0 hLR hL hR' (fun i hi => (hS i (hLS i hi)).1)
      (fun i hi => (hS i (hRS i hi)).1) hLy hRy (fun κ _ _ hκ hκ' lbl' hi hm' g hg =>
        IHm _ (by omega) κ hκ rfl lbl' hi
          (fun i => (hS _ ((hm' i).elim (hLS _) (hRS _))).1)
          (fun i => (hS _ ((hm' i).elim (hLS _) (hRS _))).2.1)
          (fun i => (hS _ ((hm' i).elim (hLS _) (hRS _))).2.2) g hg) ξ hξ
    rw [← SE_equiv ε, ← h]
    congr 1
    funext x
    have : lbl (ε x) = el x := hε0 x
    simp only [Function.comp_apply, this]
    rfl
  -- extension in the density and in the scalar
  refine extend_slots (F := fun g => SE c z N yq a b (ch a0) g)
    (A := fun i l => ∃ η : ℤ, η ≠ 0 ∧ l = (kapA z yq (lbl i), fun x => -ch η x))
    (A' := fun i l => Elem z yq (lbl i) l)
    (G := fun i l => (BP l.1 ∧ BD l.2) ∧ ∀ j ≠ lbl i, l.1 (lam j) = 0) ?_ ?_ ?_ ?_
  · rintro i l ⟨η, _, rfl⟩
    exact ⟨⟨BP_kapA _ _ _, BD.of_continuous (continuous_ch η).neg⟩, fun j hj => kapA_lam hj⟩
  · intro i l hl
    refine ⟨hl.good, fun j hj => ?_⟩
    obtain ⟨s, h1, _⟩ := hl
    rw [h1, kapA_lam hj, mul_zero]
  · rintro i g hg h ⟨f, χ⟩ ⟨s, h1, h2⟩
    simp only at h h1 h2 ⊢
    obtain ⟨H, hH, hH'⟩ := SE_density c z N yq a b (BD.of_continuous (continuous_ch a0)) g
      (fun j => (hg j).1.2) i (kapA z yq (lbl i))
    have h3 : ∀ χ ∈ Trig0, ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t = 0 := by
      intro χ hχ
      induction hχ using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨η, hη, rfl⟩ := hf
        have := h _ ⟨η, hη, rfl⟩
        have h5 := (hH' (fun x => -ch η x) (BD.of_continuous (continuous_ch η).neg)).symm.trans this
        simp only [neg_mul, integral_neg, neg_eq_zero] at h5
        exact h5
      | zero => simp
      | add f g hf hg IH1 IH2 =>
        have b1 := ((BD.of_continuous (Trig0_smooth hf).continuous).mul hH).integrableOn
        have b2 := ((BD.of_continuous (Trig0_smooth hg).continuous).mul hH).integrableOn
        simp only [Pi.add_apply, add_mul]
        rw [integral_add b1 b2, IH1, IH2, add_zero]
      | smul s f _ IH1 =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul, IH1, mul_zero]
    obtain ⟨K, hK, hK'⟩ := SE_position c z N yq (ha i) (hb i) (ch a0) g (fun j => (hg j).1.1) i
      (fun j hj => (hg j).2 _ fun h => hj (hlbl h).symm) χ
    have hup : Function.update z (lbl i) (z (lbl i)) = z := Function.update_eq_self _ _
    have e1 := hK' (z (lbl i)) (kapA z yq (lbl i)) (BP_kapA _ _ _) (kapA_lam (hb i).symm)
    have e2 := hK' (z (lbl i)) f (by rw [funext h1]; exact (BP_const s).mul (BP_kapA _ _ _))
      (by rw [h1, kapA_lam (hb i).symm, mul_zero])
    rw [hup] at e1 e2
    rw [e2]
    simp only [h1, mul_assoc]
    rw [integral_const_mul, ← e1, hH' χ (BD.of_continuous (Trig0_smooth h2).continuous), h3 χ h2,
      mul_zero]
  · intro g hg
    choose η hη hg' using hg
    let ξ : ℕ → ℤ := fun n => if h : ∃ i, lbl i = n then η (Classical.choose h) else 1
    have hξ : ∀ i, ξ (lbl i) = η i := fun i => by
      have h : ∃ j, lbl j = lbl i := ⟨i, rfl⟩
      simp only [ξ, dif_pos h]
      rw [hlbl (Classical.choose_spec h)]
    have := hchar ξ fun n => by
      simp only [ξ]; split_ifs
      · exact hη _
      · exact one_ne_zero
    simp only [hξ] at this
    rw [← this]
    congr 1
    exact funext hg'

lemma kapA_update {z : ℕ → ℝ} {y t : ℝ} {i l : ℕ} (h : i ≠ l) :
    kapA (Function.update z l t) y i = kapA z y i := by
  have key : ∀ x : ℝ, (if 0 < x ∧ x < 1 then (1 : ℂ) else 0) ≠ 0 →
      posz (Function.update z l t) x = posz z x := fun x hx => by
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      by_contra h'; exact hx (if_neg h')
    rw [posz_of_mem _ hx', posz_of_mem _ hx']
  unfold kapA
  rw [Function.update_of_ne h]
  split_ifs
  · funext x
    simp only [aR, Function.update_of_ne h]
    by_cases hx : (if 0 < x ∧ x < 1 then (1 : ℂ) else 0) = 0
    · simp only [hx, ite_self]
    · rw [key x hx]
  · funext x
    simp only [aL, Function.update_of_ne h]
    by_cases hx : (if 0 < x ∧ x < 1 then (1 : ℂ) else 0) = 0
    · simp only [hx, ite_self]
    · rw [key x hx]

/-- Position functions on `(0, 1)` without mass below the level. -/
def GenP (y : ℝ) (f : ℝ → ℂ) : Prop :=
  BP f ∧ (∀ l, f (lam l) = 0) ∧ ∫ x in Set.Ioo 0 y, f x = 0

/-- The elementary letters can be replaced by letters with general position functions. -/
theorem SE_gen {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {N : ℕ} {yq : ℚ} {a b : ℕ} (a0 : ℤ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι) {lbl : ι → ℕ}
    (hlbl : Function.Injective lbl) (hN : ∀ i, lbl i < N) (ha : ∀ i, lbl i ≠ a)
    (hb : ∀ i, lbl i ≠ b) : ∀ (T : Finset ι) (z : ℕ → ℝ), Lvl z N yq a b → ∀ g : ι → Lett,
      (∀ i ∈ T, GenP yq (g i).1 ∧ (g i).2 ∈ Trig0) → (∀ i ∉ T, Elem z yq (lbl i) (g i)) →
        SE c z N yq a b (ch a0) g = 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact fun z hv g _ h => SE_elem hc hv a0 _ ι hι rfl lbl hlbl hN ha hb g fun i => h i (notMem_empty i)
  | insert i T hi IH =>
    intro z hv g h1 h2
    have hy : (0 : ℝ) < yq := by exact_mod_cast hv.hy
    have hy1 : (yq : ℝ) < 1 := by exact_mod_cast hv.hy1
    have hBP : ∀ j, BP (g j).1 := fun j => by
      by_cases hj : j ∈ insert i T
      · exact (h1 j hj).1.1
      · exact (h2 j hj).good.1
    have hvan : ∀ j ≠ i, (g j).1 (lam (lbl i)) = 0 := fun j hj => by
      by_cases hj' : j ∈ insert i T
      · exact (h1 j hj').1.2.1 _
      · obtain ⟨s, hs, _⟩ := h2 j hj'
        rw [hs, kapA_lam fun h => hj (hlbl h).symm, mul_zero]
    obtain ⟨hG, hχ⟩ := h1 i (mem_insert_self _ _)
    obtain ⟨H, hH, hH'⟩ := SE_position c z N yq (ha i) (hb i) (ch a0) g hBP i hvan (g i).2
    let E : Finset ℝ := (range N).image z
    have hE : ∀ {t : ℝ}, t ∉ E → ∀ j < N, z j ≠ t := fun ht j hj h =>
      ht (mem_image.mpr ⟨j, mem_range.mpr hj, h⟩)
    have hlN := hN i
    have hvt : ∀ t : ℝ, 0 < t → t < 1 → t ∉ E → Lvl (Function.update z (lbl i) t) N yq a b := by
      intro t h0 h1 ht
      refine ⟨hv.hy, hv.hy1, hv.hab, hv.haN, hv.hbN, ?_, ?_, fun j hj => ?_, fun j hj => ?_,
        fun j hj j' hj' h => ?_⟩
      · rw [Function.update_of_ne (ha i).symm]; exact hv.hza
      · rw [Function.update_of_ne (hb i).symm]; exact hv.hzb
      · rcases eq_or_ne j (lbl i) with rfl | h
        · rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact hv.pos j hj
      · rcases eq_or_ne j (lbl i) with rfl | h
        · rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact hv.lt_one j hj
      · rcases eq_or_ne j (lbl i) with rfl | hj1 <;> rcases eq_or_ne j' (lbl i) with rfl | hj2
        · exact Or.inl rfl
        · rw [Function.update_self, Function.update_of_ne hj2] at h
          exact absurd h.symm (hE ht j' hj')
        · rw [Function.update_self, Function.update_of_ne hj1] at h
          exact absurd h (hE ht j hj)
        · rw [Function.update_of_ne hj1, Function.update_of_ne hj2] at h
          rw [Function.update_of_ne hj1]; exact hv.inj j hj j' hj' h
    -- the equation at the position `t`
    have heq : ∀ t : ℝ, 0 < t → t < 1 → t ∉ E →
        ∫ x, kapA (Function.update z (lbl i) t) yq (lbl i) x *
          H (posz (Function.update z (lbl i) t) x) ∂(nu N) = 0 := by
      intro t h0 h1' ht
      rw [← hH' t _ (BP_kapA _ _ _) (kapA_lam (hb i).symm)]
      refine IH _ (hvt t h0 h1' ht) _ (fun j hj => ?_) fun j hj => ?_
      · rw [Function.update_of_ne fun h => hi (by rw [← h]; exact hj)]
        exact h1 j (mem_insert_of_mem hj)
      · rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self]
          exact ⟨1, fun x => (one_mul _).symm, hχ⟩
        · rw [Function.update_of_ne hji]
          obtain ⟨s, hs, hs'⟩ := h2 j fun h => (mem_insert.mp h).elim hji hj
          exact ⟨s, fun x => by rw [hs, kapA_update fun h => hji (hlbl h)], hs'⟩
    have hval : ∀ (t : ℝ) (A : ℝ → ℂ), 0 < t → t < 1 → BP A → A (lam (lbl i)) = -1 →
        (∀ j ≠ lbl i, A (lam j) = 0) →
        ∫ x, A x * H (posz (Function.update z (lbl i) t) x) ∂(nu N) =
          (∫ x in Set.Ioo (0 : ℝ) 1, A x * H x) - H t := by
      intro t A _ _ hA hA1 hA2
      have hHp : BP fun x => H (posz (Function.update z (lbl i) t) x) :=
        ⟨hH.1.comp (measurable_posz _), hH.2.imp fun _ h x => h _⟩
      rw [integral_nu N (hA.mul hHp),
        sum_eq_single_of_mem (lbl i) (mem_range.mpr hlN) fun j _ hj => by rw [hA2 j hj, zero_mul],
        hA1, posz_lam, Function.update_self, neg_one_mul, ← sub_eq_add_neg]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp only [posz_of_mem _ hx]
    have hR : ∀ t ∈ Set.Ioo (0 : ℝ) yq, t ∉ E → H t = (t : ℂ)⁻¹ * ∫ x in (0 : ℝ)..t, H x := by
      intro t ht htE
      have ht1 := ht.2.trans hy1
      have h := heq t ht.1 ht1 htE
      have hk : kapA (Function.update z (lbl i) t) yq (lbl i) =
          aR (Function.update z (lbl i) t) [lbl i] := by
        unfold kapA; rw [Function.update_self, if_pos ht.2]
      rw [hk, hval t _ ht.1 ht1 (BP_aR _ _) (by
        simp only [aR, posz_lam, Function.update_self, lt_irrefl, if_false]; simp)
        (fun j hj => aR_lam _ _ (by simpa using hj)), sub_eq_zero] at h
      rw [← h, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      have e : ∫ x in Set.Ioo (0 : ℝ) t, (t : ℂ)⁻¹ * H x = ∫ x in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo (0 : ℝ) t).indicator (fun x => (t : ℂ)⁻¹ * H x) x := by
        rw [setIntegral_indicator measurableSet_Ioo]
        congr 2
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun h => ⟨⟨h.1, h.2.trans ht1⟩, h⟩, fun h => h.2⟩
      rw [e]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx2 : x ≠ lam (lbl i) := fun h => lam_notMem _ (h ▸ hx)
      simp only [aR, posz_of_mem _ hx, Function.update_self, hx2, and_false, if_false, sub_zero]
      rw [if_pos (show 0 < x ∧ x < 1 from hx)]
      by_cases hxt : x < t
      · rw [if_pos hxt, Set.indicator_of_mem (show x ∈ Set.Ioo 0 t from ⟨hx.1, hxt⟩), mul_one]
      · rw [if_neg hxt, Set.indicator_of_notMem fun h' : x ∈ Set.Ioo 0 t => hxt h'.2]; ring
    have hL : ∀ t ∈ Set.Ioo (yq : ℝ) 1, t ∉ E → H t = -((t : ℂ)⁻¹ * ∫ x in t..(1 : ℝ), H x) := by
      intro t ht htE
      have ht0 := hy.trans ht.1
      have h := heq t ht0 ht.2 htE
      have hk : kapA (Function.update z (lbl i) t) yq (lbl i) =
          aL (Function.update z (lbl i) t) [lbl i] := by
        unfold kapA; rw [Function.update_self, if_neg (lt_asymm ht.1)]
      rw [hk, hval t _ ht0 ht.2 (BP_aL _ _) (by
        have hn : ¬ (0 < lam (lbl i) ∧ lam (lbl i) < 1) := lam_notMem _
        simp only [aL, posz_lam, Function.update_self, lt_irrefl, if_false, hn]; simp)
        (fun j hj => aL_lam _ _ (by simpa using hj)), sub_eq_zero] at h
      rw [← h, intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo,
        ← neg_mul, ← integral_const_mul]
      have e : ∫ x in Set.Ioo t (1 : ℝ), -(t : ℂ)⁻¹ * H x = ∫ x in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo t (1 : ℝ)).indicator (fun x => -(t : ℂ)⁻¹ * H x) x := by
        rw [setIntegral_indicator measurableSet_Ioo]
        congr 2
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun h => ⟨⟨ht0.trans h.1, h.2⟩, h⟩, fun h => h.2⟩
      rw [e]
      have hne : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
      refine setIntegral_congr_ae measurableSet_Ioo (hne.mono fun x hxt' hx => ?_)
      have hx2 : x ≠ lam (lbl i) := fun h => lam_notMem _ (h ▸ hx)
      simp only [aL, posz_of_mem _ hx, Function.update_self, hx2, and_false, if_false, sub_zero]
      rw [if_pos (show 0 < x ∧ x < 1 from hx)]
      by_cases hxt : x < t
      · rw [if_pos hxt, Set.indicator_of_notMem fun h' : x ∈ Set.Ioo t 1 => lt_asymm hxt h'.1]; ring
      · rw [if_neg hxt, Set.indicator_of_mem (show x ∈ Set.Ioo t 1 from
          ⟨lt_of_le_of_ne (not_lt.mp hxt) (Ne.symm hxt'), hx.2⟩), mul_one]
    obtain ⟨⟨C, hC⟩, h0⟩ := slot_const hy hy1 hH.1 hH.2 E hR hL
    have hup : Function.update z (lbl i) (z (lbl i)) = z := Function.update_eq_self _ _
    have e1 := hH' (z (lbl i)) (g i).1 hG.1 (hG.2.1 b)
    rw [hup, Prod.mk.eta, Function.update_eq_self] at e1
    have hHp : BP fun x => H (posz z x) :=
      ⟨hH.1.comp (measurable_posz _), hH.2.imp fun _ h x => h _⟩
    rw [e1, integral_nu N (hG.1.mul hHp),
      sum_eq_zero fun j _ => by rw [hG.2.1 j, zero_mul], add_zero]
    have hEae : ∀ᵐ x : ℝ, x ∉ E := by
      have : volume (E : Set ℝ) = 0 := E.finite_toSet.measure_zero _
      exact compl_mem_ae_iff.mpr this
    have hyae : ∀ᵐ x : ℝ, x ≠ yq := by simp [ae_iff, measure_singleton]
    have e2 : ∫ x in Set.Ioo (0 : ℝ) 1, (g i).1 x * H (posz z x) = ∫ x in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo (0 : ℝ) yq).indicator (fun x => (g i).1 x * C) x := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hEae, hyae] with x hx1 hx2 hx
      rw [posz_of_mem _ hx]
      rcases lt_or_gt_of_ne hx2 with h | h
      · rw [Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) yq from ⟨hx.1, h⟩), hC x ⟨hx.1, h⟩ hx1]
      · rw [Set.indicator_of_notMem fun h' : x ∈ Set.Ioo (0 : ℝ) yq => lt_asymm h h'.2,
          h0 x ⟨h, hx.2⟩ hx1, mul_zero]
    have e3 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) yq = Set.Ioo (0 : ℝ) yq := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.trans hy1⟩, h⟩⟩
    rw [e2, setIntegral_indicator measurableSet_Ioo, e3, integral_mul_const, hG.2.2, zero_mul]

lemma BD.sub_const {f : ℝ → ℂ} (hf : BD f) (m : ℂ) : BD fun t => f t - m := by
  obtain ⟨h1, B, hB⟩ := hf
  refine ⟨h1.sub_const m, B + ‖m‖, fun x hx => (norm_sub_le _ _).trans ?_⟩
  linarith [hB x hx]

/-- A bounded function without nonzero Fourier coefficients integrates to zero against every bounded
function of mean zero. -/
theorem integral_eq_zero_of_fourier {H : ℝ → ℂ} (hH : BD H)
    (h : ∀ η : ℤ, η ≠ 0 → ∫ t in Set.Icc (0 : ℝ) 1, ch η t * H t = 0) {χ : ℝ → ℂ} (hχ : BD χ)
    (h0 : ∫ t in Set.Icc (0 : ℝ) 1, χ t = 0) : ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t = 0 := by
  set m : ℂ := ∫ t in Set.Icc (0 : ℝ) 1, H t
  let K : ℝ → ℂ := fun t => H t - m
  have hK : BD K := hH.sub_const m
  have hch : ∀ η : ℤ, ∫ t in Set.Icc (0 : ℝ) 1, ch η t * K t = 0 := by
    intro η
    have b1 := ((BD.of_continuous (continuous_ch η)).mul hH).integrableOn
    have b2 := ((BD.of_continuous (continuous_ch η)).mul
      (BD.of_continuous (continuous_const (y := m)))).integrableOn
    have e : ∀ t, ch η t * K t = ch η t * H t - ch η t * m := fun t => mul_sub _ _ _
    simp only [e]
    rw [integral_sub b1 b2, integral_mul_const]
    rcases eq_or_ne η 0 with rfl | hη
    · have : ch 0 = fun _ => 1 := by funext x; simp [ch]
      simp [this, m]
    · have : ∫ t in Set.Icc (0 : ℝ) 1, ch η t = 0 := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
          (fun x _ => hasDerivAt_ch η x)
          ((continuous_const.mul (continuous_ch η)).intervalIntegrable _ _)
        rw [ch_one, ch_zero, sub_self, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le zero_le_one] at h1
        rw [integral_Icc_eq_integral_Ioc]
        refine (mul_eq_zero.mp h1).resolve_left ?_
        simp [Real.pi_ne_zero, hη]
      rw [h η hη, this]; simp
  have hK0 : K =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 := by
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have hmem : MemLp K 2 (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) := by
      obtain ⟨h1, B, hB⟩ := hK
      refine MemLp.of_bound h1.aestronglyMeasurable B ?_
      rw [zero_add]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun x hx => hB x ⟨hx.1.le, hx.2⟩)
    have hL : MemLp (AddCircle.liftIoc 1 0 K) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      hmem.memLp_liftIoc.haarAddCircle
    have hz : hL.toLp = 0 := by
      apply fourierBasis.repr.injective
      ext n
      rw [fourierBasis_repr, map_zero, fourierCoeff_congr_ae hL.coeFn_toLp,
        fourierCoeff_eq_intervalIntegral _ n 0, zero_add, intervalIntegral.integral_of_le zero_le_one]
      have e : ∫ x in Set.Ioc (0 : ℝ) 1, (fourier (-n)) (x : AddCircle (1 : ℝ)) •
          AddCircle.liftIoc 1 0 K x = ∫ x in Set.Icc (0 : ℝ) 1, ch n x * K x := by
        rw [integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        rw [AddCircle.liftIoc_coe_apply (by simpa using hx), fourier_coe_apply, smul_eq_mul, ch]
        congr 2
        push_cast; ring
      rw [e, hch n]; simp
    have h1 : AddCircle.liftIoc 1 0 K =ᵐ[AddCircle.haarAddCircle (T := (1 : ℝ))] 0 :=
      hL.coeFn_toLp.symm.trans (by rw [hz]; exact Lp.coeFn_zero ℂ 2 _)
    have h2 : AddCircle.liftIoc 1 0 K =ᵐ[(volume : Measure (AddCircle (1 : ℝ)))] 0 := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.ae_smul_measure h1 _
    have h3 := (AddCircle.measurePreserving_mk (1 : ℝ) 0).quasiMeasurePreserving.ae_eq_comp h2
    rw [zero_add] at h3
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with x hx hx'
    simp only [Function.comp_apply] at hx
    rwa [AddCircle.liftIoc_coe_apply (by simpa using hx')] at hx
  have e : ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t = ∫ t in Set.Icc (0 : ℝ) 1, χ t * m := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (hK0.mono fun x hx => ?_)
    have : H x = m := sub_eq_zero.mp hx
    simp only [this]
  rw [e, integral_mul_const, h0, zero_mul]

/-- The sum over the placements of general letters vanishes. -/
theorem SE_ext {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {N : ℕ} {yq : ℚ} {a b : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι) {lbl : ι → ℕ}
    (hlbl : Function.Injective lbl) (hN : ∀ i, lbl i < N) (ha : ∀ i, lbl i ≠ a)
    (hb : ∀ i, lbl i ≠ b) {z : ℕ → ℝ} (hv : Lvl z N yq a b) {θ : ℝ → ℂ} (hθ : BD θ) {g : ι → Lett}
    (hg : ∀ i, GenP yq (g i).1 ∧ BD (g i).2 ∧ ∫ t in Set.Icc (0 : ℝ) 1, (g i).2 t = 0) :
    SE c z N yq a b θ g = 0 := by
  have step1 : ∀ a0 : ℤ, SE c z N yq a b (ch a0) g = 0 := by
    intro a0
    refine extend_slots (F := fun g => SE c z N yq a b (ch a0) g)
      (A := fun _ l => GenP yq l.1 ∧ l.2 ∈ Trig0)
      (A' := fun _ l => GenP yq l.1 ∧ BD l.2 ∧ ∫ t in Set.Icc (0 : ℝ) 1, l.2 t = 0)
      (G := fun _ l => BD l.2) (fun _ l hl => BD.of_continuous (Trig0_smooth hl.2).continuous)
      (fun _ l hl => hl.2.1) ?_ (fun g hg => SE_gen hc a0 hι hlbl hN ha hb univ z hv g
        (fun i _ => hg i) fun i hi => absurd (mem_univ i) hi) g hg
    rintro i g hg h ⟨f, χ⟩ ⟨h1, h2, h3⟩
    simp only at h h1 h2 h3 ⊢
    obtain ⟨H, hH, hH'⟩ := SE_density c z N yq a b (BD.of_continuous (continuous_ch a0)) g hg i f
    rw [hH' χ h2]
    refine integral_eq_zero_of_fourier hH (fun η hη => ?_) h2 h3
    rw [← hH' _ (BD.of_continuous (continuous_ch η))]
    exact h (f, ch η) ⟨h1, ch_mem_Trig0 hη⟩
  obtain ⟨H, hH, hH'⟩ := SE_theta c z N yq a b g fun i => (hg i).2.1
  have hz : ∀ η : ℤ, ∫ t in Set.Icc (0 : ℝ) 1, ch η t * H t = 0 := fun η => by
    rw [← hH' _ (BD.of_continuous (continuous_ch η))]; exact step1 η
  rw [hH' θ hθ]
  set m : ℂ := ∫ t in Set.Icc (0 : ℝ) 1, θ t
  have b1 := (hθ.sub_const m).mul hH
  have h1 : ∫ t in Set.Icc (0 : ℝ) 1, (θ t - m) * H t = 0 := by
    refine integral_eq_zero_of_fourier hH (fun η _ => hz η) (hθ.sub_const m) ?_
    rw [integral_sub hθ.integrableOn (BD.of_continuous continuous_const).integrableOn]
    simp [m]
  have h2 : ∫ t in Set.Icc (0 : ℝ) 1, H t = 0 := by
    have := hz 0
    simpa [ch] using this
  have h3 : ∀ t, θ t * H t = (θ t - m) * H t + m * H t := fun t => by ring
  simp only [h3]
  rw [integral_add b1.integrableOn (hH.integrableOn.const_mul m), h1, integral_const_mul, h2]
  simp

end LehmerLim
