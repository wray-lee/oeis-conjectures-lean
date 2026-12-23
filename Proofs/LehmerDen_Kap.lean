import Proofs.LehmerDen_Emb
import Proofs.LehmerDen_Part

/-!
# Vanishing for elementary letters

An elementary letter is an atom together with its compensating density (`kapA`), with a density that
is a trigonometric polynomial without constant term. By induction on the number of letters the sum
over all placements of elementary letters vanishes.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- The trigonometric polynomials without constant term. -/
noncomputable def Trig0 : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ {f | ∃ η : ℤ, η ≠ 0 ∧ f = ch η}

lemma ch_mem_Trig0 {η : ℤ} (h : η ≠ 0) : ch η ∈ Trig0 := Submodule.subset_span ⟨η, h, rfl⟩

lemma smul_ch_mem_Trig0 (s : ℂ) (η : ℤ) (h : η = 0 → s = 0) : (fun x => s * ch η x) ∈ Trig0 := by
  rcases eq_or_ne η 0 with h0 | h0
  · have : (fun x => s * ch η x) = 0 := by funext x; simp [h h0]
    rw [this]; exact zero_mem _
  · exact Trig0.smul_mem s (ch_mem_Trig0 h0)

lemma Trig0_smooth {f : ℝ → ℂ} (h : f ∈ Trig0) : ContDiff ℝ (⊤ : ℕ∞) f := by
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨η, _, rfl⟩ := h; exact ch_smooth η
  | zero => exact contDiff_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul s f _ hf => exact contDiff_const.mul hf

lemma opA_ch {ξ : ℤ} (hξ : ξ ≠ 0) (η : ℤ) : opA ξ (ch η) ∈ Trig0 := by
  have hz := two_pi_ne' hξ
  have hx : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have h1 : opA ξ (ch η) = (fun x => ((η : ℂ) / ξ) * ch η x) +
      fun x => (-((η + ξ : ℤ) : ℂ) / ξ) * ch (η + ξ) x := by
    funext x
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
    simp only [Pi.add_apply]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [h1]
  refine Trig0.add_mem (smul_ch_mem_Trig0 _ _ fun h => ?_) (smul_ch_mem_Trig0 _ _ fun h => ?_)
  · rw [h]; simp
  · rw [h]; simp
where
  two_pi_ne' {ξ : ℤ} (hξ : ξ ≠ 0) : (2 * Real.pi * Complex.I * ξ : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hξ]

lemma opA_mem {ξ : ℤ} (hξ : ξ ≠ 0) {f : ℝ → ℂ} (h : f ∈ Trig0) : opA ξ f ∈ Trig0 := by
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨η, _, rfl⟩ := h; exact opA_ch hξ η
  | zero =>
    have : opA ξ 0 = 0 := by funext x; simp [opA]
    rw [this]; exact zero_mem _
  | add f g hf hg IH1 IH2 =>
    have : opA ξ (f + g) = opA ξ f + opA ξ g := by
      funext x
      have d1 := (((Trig0_smooth hf).mul (kap_smooth ξ)).differentiable (by simp)) x
      have d2 := (((Trig0_smooth hg).mul (kap_smooth ξ)).differentiable (by simp)) x
      have e : (fun t => (f t + g t) * kap ξ t) = fun t => f t * kap ξ t + g t * kap ξ t := by
        funext t; ring
      simp only [opA, Pi.add_apply]
      rw [e, show deriv (fun t => f t * kap ξ t + g t * kap ξ t) x = _ from deriv_add d1 d2]
      simp only [neg_add]
    rw [this]; exact Trig0.add_mem IH1 IH2
  | smul s f hf IH =>
    have : opA ξ (s • f) = s • opA ξ f := by
      funext x
      have d1 := (((Trig0_smooth hf).mul (kap_smooth ξ)).differentiable (by simp)) x
      have e : (fun t => s * f t * kap ξ t) = fun t => s * (f t * kap ξ t) := by
        funext t; ring
      simp only [opA, Pi.smul_apply, smul_eq_mul]
      rw [e, show deriv (fun t => s * (f t * kap ξ t)) x = _ from deriv_const_mul s d1]
      ring_nf
    rw [this]; exact Trig0.smul_mem s IH

lemma chiR_mem {ξ : ℕ → ℤ} : ∀ {J : List ℕ}, J ≠ [] → (∀ i ∈ J, ξ i ≠ 0) → chiR ξ J ∈ Trig0
  | [], h, _ => absurd rfl h
  | [i], _, h => by
    rw [chiR, show chiR ξ [] = ch 0 by funext x; simp [chiR, ch]]
    exact opA_ch (h i List.mem_cons_self) 0
  | i :: j :: J, _, h => by
    rw [chiR]
    exact opA_mem (h i List.mem_cons_self)
      (chiR_mem (List.cons_ne_nil j J) fun l hl => h l (List.mem_cons_of_mem _ hl))

/-- An atom with its compensating density. -/
noncomputable def kapA (z : ℕ → ℝ) (y : ℝ) (i : ℕ) : ℝ → ℂ :=
  if z i < y then aR z [i] else aL z [i]

lemma BP_kapA (z : ℕ → ℝ) (y : ℝ) (i : ℕ) : BP (kapA z y i) := by
  unfold kapA; split_ifs
  · exact BP_aR z _
  · exact BP_aL z _

lemma kapA_lam {z : ℕ → ℝ} {y : ℝ} {i j : ℕ} (h : j ≠ i) : kapA z y i (lam j) = 0 := by
  unfold kapA; split_ifs
  · exact aR_lam z _ (by simpa using h)
  · exact aL_lam z _ (by simpa using h)

lemma aR_cons {z : ℕ → ℝ} {i : ℕ} {J : List ℕ} (h : J ≠ []) (x : ℝ) :
    aR z (i :: J) x = (z i : ℂ)⁻¹ * (if posz z x < z i then aR z J x else 0) := by
  simp only [aR, h, false_and, if_false, sub_zero]

lemma aL_cons {z : ℕ → ℝ} {i : ℕ} {J : List ℕ} (h : J ≠ []) (x : ℝ) :
    aL z (i :: J) x = -(z i : ℂ)⁻¹ * (if posz z x < z i then 0 else aL z J x) := by
  simp only [aL, h, false_and, if_false, sub_zero]

lemma aR_last {z : ℕ → ℝ} : ∀ {J : List ℕ}, J ≠ [] → J.Pairwise (fun i j => z j < z i) →
    ∃ i ∈ J, ∃ s : ℂ, ∀ x, aR z J x = s * aR z [i] x
  | [], h, _ => absurd rfl h
  | [i], _, _ => ⟨i, List.mem_cons_self, 1, fun x => (one_mul _).symm⟩
  | i :: j :: J, _, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨m, hm, s, hs⟩ := aR_last (List.cons_ne_nil j J) h2
    refine ⟨m, List.mem_cons_of_mem _ hm, (z i : ℂ)⁻¹ * s, fun x => ?_⟩
    rw [aR_cons (List.cons_ne_nil j J), mul_assoc, ← hs]
    split_ifs with hx
    · rfl
    · rw [aR_supp (List.cons_ne_nil j J) h1 hx]

lemma aL_last {z : ℕ → ℝ} : ∀ {J : List ℕ}, J ≠ [] → J.Pairwise (fun i j => z i < z j) →
    ∃ i ∈ J, ∃ s : ℂ, ∀ x, aL z J x = s * aL z [i] x
  | [], h, _ => absurd rfl h
  | [i], _, _ => ⟨i, List.mem_cons_self, 1, fun x => (one_mul _).symm⟩
  | i :: j :: J, _, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨m, hm, s, hs⟩ := aL_last (List.cons_ne_nil j J) h2
    refine ⟨m, List.mem_cons_of_mem _ hm, -(z i : ℂ)⁻¹ * s, fun x => ?_⟩
    rw [aL_cons (List.cons_ne_nil j J), mul_assoc, ← hs]
    split_ifs with hx
    · rw [aL_supp (List.cons_ne_nil j J) h1 hx]
    · rfl

/-- The hypotheses on the level and the positions. -/
structure Lvl (z : ℕ → ℝ) (N : ℕ) (yq : ℚ) (a b : ℕ) : Prop where
  hy : 0 < yq
  hy1 : yq < 1
  hab : a ≠ b
  haN : a < N
  hbN : b < N
  hza : z a = yq
  hzb : z b = yq
  pos : ∀ i < N, 0 < z i
  lt_one : ∀ i < N, z i < 1
  inj : ∀ i < N, ∀ j < N, z i = z j → i = j ∨ (z i = yq ∧ (i = a ∨ i = b) ∧ (j = a ∨ j = b))

/-- Elementary letters. -/
def Elem (z : ℕ → ℝ) (y : ℝ) (i : ℕ) (g : Lett) : Prop :=
  ∃ s : ℂ, (∀ x, g.1 x = s * kapA z y i x) ∧ g.2 ∈ Trig0

lemma Elem.good {z : ℕ → ℝ} {y : ℝ} {i : ℕ} {g : Lett} (h : Elem z y i g) :
    BP g.1 ∧ BD g.2 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨?_, BD.of_continuous (Trig0_smooth h2).continuous⟩
  rw [show g.1 = fun x => s * kapA z y i x from funext h1]
  exact (BP_const s).mul (BP_kapA z y i)

/-- A nonempty block is an elementary letter at the position of one of its elements. -/
lemma blk_elem {z : ℕ → ℝ} {ξ : ℕ → ℤ} {y : ℝ} {J J' : List ℕ} (h : ¬ (J = [] ∧ J' = []))
    (hJ : J.Pairwise fun i j => z i < z j) (hJ' : J'.Pairwise fun i j => z j < z i)
    (hyJ : ∀ i ∈ J, y < z i) (hyJ' : ∀ i ∈ J', z i < y) (hξ : ∀ i ∈ J, ξ i ≠ 0)
    (hξ' : ∀ i ∈ J', ξ i ≠ 0) : ∃ i, (i ∈ J ∨ i ∈ J') ∧ Elem z y i (blk z ξ J J') := by
  by_cases h1 : J = []
  · have h2 : J' ≠ [] := fun h2 => h ⟨h1, h2⟩
    obtain ⟨i, hi, s, hs⟩ := aR_last h2 hJ'
    refine ⟨i, Or.inr hi, s, fun x => ?_, ?_⟩
    · simp only [blk, aM, h1, if_true, kapA, if_pos (hyJ' i hi)]; exact hs x
    · simp only [blk, chiM, h1, if_true]; exact chiR_mem h2 hξ'
  · obtain ⟨i, hi, s, hs⟩ := aL_last h1 hJ
    have hχ : chiM ξ J J' ∈ Trig0 := by simp only [chiM, h1, if_false]; exact chiR_mem h1 hξ
    by_cases h2 : J' = []
    · refine ⟨i, Or.inl hi, s, fun x => ?_, hχ⟩
      simp only [blk, aM, h1, h2, if_false, if_true, kapA, if_neg (lt_asymm (hyJ i hi))]; exact hs x
    · exact ⟨i, Or.inl hi, 0, fun x => by simp [blk, aM, h1, h2], hχ⟩

variable {k : ℕ}

/-- The sum over assignments of two lists as a sum over maps. -/
lemma sumA_two (L R : List ℕ) (hL : L.Nodup) (hR : R.Nodup)
    (Φ : (Fin k → List ℕ) → (Fin k → List ℕ) → ℂ) :
    (sumA k L fun J => sumA k R fun J' => Φ J J') =
      ∑ f : Fin L.length ⊕ Fin R.length → Fin k,
        Φ (fun u => ((List.finRange L.length).filter fun i => f (Sum.inl i) = u).map L.get)
          (fun u => ((List.finRange R.length).filter fun i => f (Sum.inr i) = u).map R.get) := by
  rw [sumA_eq_sum_fun L hL]
  simp only [sumA_eq_sum_fun R hR]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm _ _ fun q => rfl

lemma pairwise_get_filter {r : ℕ → ℕ → Prop} {L : List ℕ} (h : L.Pairwise r)
    (p : Fin L.length → Bool) : (((List.finRange L.length).filter p).map L.get).Pairwise r := by
  have h1 : (List.finRange L.length).map L.get = L := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have : (((List.finRange L.length).filter p).map L.get).Sublist
      ((List.finRange L.length).map L.get) := List.filter_sublist.map _
  rw [h1] at this
  exact h.sublist this

lemma filter_single {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter fun j => decide (j = i)) = [i] := by
  refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
    (List.nodup_singleton i)).mpr fun j => ?_)
  simp

lemma SE_form {κ : Type} [Fintype κ] [DecidableEq κ] (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ)
    (N : ℕ) (y : ℝ) (a b : ℕ) (θ : ℝ → ℂ) (g : κ → Lett)
    [∀ (e : κ ↪ Fin k) (p : Fin k), Decidable (∃ i, e i = p)] :
    ∑ e : κ ↪ Fin k, NO c z N y a b θ (fun p => if h : ∃ i, e i = p then
      some (g (Classical.choose h)) else none) = SE c z N y a b θ g := by
  unfold SE
  refine sum_congr rfl fun e _ => NO_congr c θ fun u => ?_
  unfold plc
  split_ifs <;> rfl

/-- The basic vanishing statement for characters, given it for fewer letters. -/
lemma SE_char {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {z : ℕ → ℝ} {N : ℕ} {yq : ℚ} {a b : ℕ}
    (hv : Lvl z N yq a b) (a0 : ℤ) {L R : List ℕ} (hLR : L ≠ [] ∨ R ≠ [])
    (hL : L.Pairwise fun i j => z i < z j) (hR : R.Pairwise fun i j => z j < z i)
    (hLN : ∀ i ∈ L, i < N) (hRN : ∀ i ∈ R, i < N)
    (hLy : ∀ i ∈ L, (yq : ℝ) < z i) (hRy : ∀ i ∈ R, z i < yq)
    (IH : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], 0 < Fintype.card κ →
      Fintype.card κ < L.length + R.length → ∀ lbl : κ → ℕ, Function.Injective lbl →
      (∀ i, lbl i ∈ L ∨ lbl i ∈ R) → ∀ g : κ → Lett, (∀ i, Elem z yq (lbl i) (g i)) →
      SE c z N yq a b (ch a0) g = 0) (ξ : ℕ → ℤ) (hξ : ∀ i, ξ i ≠ 0) :
    SE c z N yq a b (ch a0) (fun i : Fin L.length ⊕ Fin R.length =>
      ((kapA z yq (Sum.elim L.get R.get i), fun x => -ch (ξ (Sum.elim L.get R.get i)) x) : Lett)) =
        0 := by
  classical
  have ndL : L.Nodup := hL.imp fun h he => by rw [he] at h; exact lt_irrefl _ h
  have ndR : R.Nodup := hR.imp fun h he => by rw [he] at h; exact lt_irrefl _ h
  have hya : ∀ i, (yq : ℝ) < z i ∨ z i < yq → i ≠ a ∧ i ≠ b := by
    intro i hi
    constructor <;> rintro rfl
    · rw [hv.hza] at hi; exact hi.elim (lt_irrefl _) (lt_irrefl _)
    · rw [hv.hzb] at hi; exact hi.elim (lt_irrefl _) (lt_irrefl _)
  have hAdm : Adm z ξ N (L.reverse ++ R) := by
    refine ⟨List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr hL, hR, fun i hi j hj =>
      (hRy j hj).trans (hLy i (List.mem_reverse.mp hi))⟩, ?_, ?_, ?_, fun i _ => hξ i⟩ <;>
    · intro i hi
      have hi' : i < N := (List.mem_append.mp hi).elim (fun h => hLN i (List.mem_reverse.mp h))
        (hRN i)
      first | exact hi' | exact hv.pos i hi' | exact hv.lt_one i hi'
  have h0 := NN_sum_zero_all hc (a0 := a0) hAdm hv.hy hv.hy1 hv.hab hv.haN hv.hbN hv.hza hv.hzb
    (fun h => (hya a (Or.inl (hLy a h))).1 rfl) (fun h => (hya b (Or.inl (hLy b h))).2 rfl)
    (fun h => (hya a (Or.inr (hRy a h))).1 rfl) (fun h => (hya b (Or.inr (hRy b h))).2 rfl)
    hLy hRy hv.pos hv.lt_one hv.inj (Or.inl (by simpa [or_iff_not_imp_left] using hLR))
  let lL : Finset (Fin L.length ⊕ Fin R.length) → List ℕ := fun B =>
    ((List.finRange L.length).filter fun i => Sum.inl i ∈ B).map L.get
  let lR : Finset (Fin L.length ⊕ Fin R.length) → List ℕ := fun B =>
    ((List.finRange R.length).filter fun i => Sum.inr i ∈ B).map R.get
  have mL : ∀ B i, i ∈ lL B → i ∈ L := fun B i hi => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact List.get_mem L j
  have mR : ∀ B i, i ∈ lR B → i ∈ R := fun B i hi => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact List.get_mem R j
  have hne : ∀ B : Finset (Fin L.length ⊕ Fin R.length), B.Nonempty → ¬ (lL B = [] ∧ lR B = []) := by
    rintro B ⟨i | i, hi⟩ ⟨h1, h2⟩
    · have : L.get i ∈ lL B := List.mem_map.mpr ⟨i, by simp [hi], rfl⟩
      rw [h1] at this; simp at this
    · have : R.get i ∈ lR B := List.mem_map.mpr ⟨i, by simp [hi], rfl⟩
      rw [h2] at this; simp at this
  let Φ : (Fin k → Option Lett) → ℂ := fun o => NO c z N yq a b (ch a0) o
  let g : Finset (Fin L.length ⊕ Fin R.length) → Lett := fun B => blk z ξ (lL B) (lR B)
  have h1 : ∑ f : Fin L.length ⊕ Fin R.length → Fin k, Φ (fun p =>
      if (univ.filter fun i => f i = p).Nonempty then some (g (univ.filter fun i => f i = p))
        else none) = 0 := by
    rw [← h0, sumA_two L R ndL ndR]
    refine sum_congr rfl fun f _ => ?_
    have e : ∀ u, ((List.finRange L.length).filter fun i => f (Sum.inl i) = u).map L.get =
        lL (univ.filter fun i => f i = u) := fun u => by simp [lL]
    have e' : ∀ u, ((List.finRange R.length).filter fun i => f (Sum.inr i) = u).map R.get =
        lR (univ.filter fun i => f i = u) := fun u => by simp [lR]
    simp only [e, e']
    rw [NN_eq_NO c hv.hza hv.hzb a0 (fun u j hj => hLy j (mL _ j hj))
      (fun u j hj => hRy j (mR _ j hj))]
    refine NO_congr c _ fun u => ?_
    by_cases hu : (univ.filter fun i => f i = u).Nonempty
    · rw [if_pos hu, blkO, if_neg (hne _ hu)]
    · rw [if_neg hu, blkO, if_pos]
      rw [Finset.not_nonempty_iff_eq_empty] at hu
      rw [hu]
      simp [lL, lR]
  have hel : ∀ B : Finset (Fin L.length ⊕ Fin R.length), B.Nonempty →
      ∃ i ∈ B, Elem z yq (Sum.elim L.get R.get i) (g B) := by
    intro B hB
    obtain ⟨i, hi, he⟩ := blk_elem (y := (yq : ℝ)) (ξ := ξ) (hne B hB)
      (pairwise_get_filter hL _) (pairwise_get_filter hR _) (fun i hi => hLy i (mL _ i hi))
      (fun i hi => hRy i (mR _ i hi)) (fun i _ => hξ i) (fun i _ => hξ i)
    rcases hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact ⟨Sum.inl j, by simpa using hj, he⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact ⟨Sum.inr j, by simpa using hj, he⟩
  have hlbl : Function.Injective (Sum.elim L.get R.get) := by
    rintro (i | i) (j | j) hij
    · exact congrArg _ (List.nodup_iff_injective_get.mp ndL hij)
    · exact absurd ((hRy _ (List.get_mem R j)).trans (hLy _ (List.get_mem L i)))
        (by simp only [Sum.elim_inl, Sum.elim_inr] at hij; rw [hij]; exact lt_irrefl _)
    · exact absurd ((hRy _ (List.get_mem R i)).trans (hLy _ (List.get_mem L j)))
        (by simp only [Sum.elim_inl, Sum.elim_inr] at hij; rw [hij]; exact lt_irrefl _)
    · exact congrArg _ (List.nodup_iff_injective_get.mp ndR hij)
  have hcard : Fintype.card (Fin L.length ⊕ Fin R.length) = L.length + R.length := by simp
  have h2 := sum_embedding_eq_zero Φ g h1 fun π hπ => ?_
  · unfold SE
    rw [← h2]
    refine sum_congr rfl fun e _ => NO_congr c _ fun u => ?_
    unfold plc
    split_ifs with h
    · congr 1
      set i := Classical.choose h
      rcases i with i | i
      · have e1 : lL {Sum.inl i} = [L.get i] := by
          simp only [lL, mem_singleton, Sum.inl.injEq]
          rw [filter_single i]
          rfl
        have e2 : lR {Sum.inl i} = [] := by simp [lR]
        have hn : ¬ z (L.get i) < yq := lt_asymm (hLy _ (List.get_mem L i))
        simp only [g, e1, e2, blk]
        symm
        refine Prod.ext ?_ ?_
        · change aM z [L.get i] [] = kapA z yq (L.get i)
          rw [aM, kapA, if_neg (List.cons_ne_nil _ _), if_pos rfl, if_neg hn]
        · change chiM ξ [L.get i] [] = fun x => -ch (ξ (L.get i)) x
          rw [chiM, if_neg (List.cons_ne_nil _ _)]
          exact chiR_single (hξ _)
      · have e1 : lR {Sum.inr i} = [R.get i] := by
          simp only [lR, mem_singleton, Sum.inr.injEq]
          rw [filter_single i]
          rfl
        have e2 : lL {Sum.inr i} = [] := by simp [lL]
        simp only [g, e1, e2, blk]
        symm
        refine Prod.ext ?_ ?_
        · change aM z [] [R.get i] = kapA z yq (R.get i)
          rw [aM, kapA, if_pos rfl, if_pos (hRy _ (List.get_mem R i))]
        · change chiM ξ [] [R.get i] = fun x => -ch (ξ (R.get i)) x
          rw [chiM, if_pos rfl]
          exact chiR_single (hξ _)
    · rfl
  · choose i0 hi0 hE using hel
    have hBn : ∀ B : {B // B ∈ π.parts}, B.1.Nonempty := fun B => π.nonempty_of_mem_parts B.2
    have hn0 : 0 < Fintype.card {B // B ∈ π.parts} := by
      rw [Fintype.card_coe, Finset.card_pos]
      have hne' : (univ : Finset (Fin L.length ⊕ Fin R.length)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ, hcard]
        rcases hLR with h | h
        · have := List.length_pos_iff.mpr h; omega
        · have := List.length_pos_iff.mpr h; omega
      exact π.parts_nonempty_iff.mpr hne'.ne_empty
    let lbl : {B // B ∈ π.parts} → ℕ := fun B => Sum.elim L.get R.get (i0 B.1 (hBn B))
    have hinj : Function.Injective lbl := fun B B' h => by
      have h3 : i0 B.1 (hBn B) = i0 B'.1 (hBn B') := hlbl h
      refine Subtype.ext (π.eq_of_mem_parts B.2 B'.2 (hi0 _ (hBn B)) ?_)
      rw [h3]; exact hi0 _ (hBn B')
    have hmem : ∀ B, lbl B ∈ L ∨ lbl B ∈ R := fun B => by
      simp only [lbl]
      rcases i0 B.1 (hBn B) with j | j
      · exact Or.inl (List.get_mem L j)
      · exact Or.inr (List.get_mem R j)
    have hlt : Fintype.card {B // B ∈ π.parts} < L.length + R.length := by
      rw [Fintype.card_coe, ← hcard]; exact hπ
    have hg : ∀ B : {B // B ∈ π.parts}, Elem z yq (lbl B) (g B.1) := fun B => hE B.1 (hBn B)
    exact (SE_form c z N yq a b (ch a0) fun B : {B // B ∈ π.parts} => g B.1).trans
      (IH {B // B ∈ π.parts} hn0 hlt lbl hinj hmem (fun B => g B.1) hg)

end LehmerLim
