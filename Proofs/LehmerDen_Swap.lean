import Proofs.LehmerDen_Coef
import Proofs.LehmerSwap

/-!
# The swap condition

The coefficient vectors in the limit space satisfy the swap condition: the coefficient of one
monomial of the background polynomial is evaluated for two orders of the cells.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

lemma ordOf_eq_perm {α : Type*} [LinearOrder α] {w : Fin k → α} {ρ : Equiv.Perm (Fin k)}
    (h : ∀ i j, ρ i < ρ j → w i < w j) : ordOf w = ρ := by
  have h1 : StrictMono (w ∘ ρ.symm) := fun i j hij => h _ _ (by simpa using hij)
  have h2 : ρ.symm = Tuple.sort w := by
    rw [Tuple.eq_sort_iff]
    exact ⟨h1.monotone, fun i j hij he => (congrArg ρ.symm (h1.injective he)).le⟩
  unfold ordOf
  rw [← h2]
  ext i; rfl

lemma integral_cube_one : ∫ _t in cube k, (1 : ℂ) = 1 := by
  rw [cube_measure]; simp

/-- The mass for distinct ranks. -/
lemma vO_inj {r : Fin k → ℕ} (hr : Function.Injective r) :
    vO r = open Classical in if StrictAnti r then 1 else 0 := by
  classical
  unfold vO
  have key : ∀ᵐ t ∂((volume : Measure (Fin k → ℝ)).restrict (cube k)),
      (if ∀ i j, i < j → (r j : ℝ) + t j < r i + t i then (1 : ℂ) else 0) =
        if StrictAnti r then 1 else 0 := by
    refine cube_ae.mono fun t ht => if_congr ?_ rfl rfl
    have h1 : ∀ i j, r j < r i → (r j : ℝ) + t j < r i + t i := fun i j h => by
      have : (r j : ℝ) + 1 ≤ r i := by exact_mod_cast h
      linarith [(ht j).2, (ht i).1]
    refine ⟨fun h i j hij => ?_, fun h i j hij => h1 i j (h hij)⟩
    rcases lt_trichotomy (r j) (r i) with h2 | h2 | h2
    · exact h2
    · exact absurd (hr h2) hij.ne'
    · exact absurd (h i j hij) (lt_asymm (h1 j i h2))
  rw [integral_congr_ae key]
  split_ifs
  · exact integral_cube_one
  · simp

lemma mon_apply (f : Fin k → Pl k) (x : Fin k ⊕ Fin k) :
    mon f x = (univ.filter fun u => f u = Sum.inl x).card := by
  classical
  unfold mon
  rw [Finsupp.finsetSum_apply, card_filter]
  refine sum_congr rfl fun u _ => ?_
  rcases f u with x' | i
  · simp [Finsupp.single_apply]
  · simp

lemma strictMono_fin_eq {g : Fin k → Fin k} (hg : StrictMono g) (u : Fin k) : g u = u := by
  have h : ∀ n : ℕ, ∀ hn : n < k, n ≤ g ⟨n, hn⟩ ∧ (g ⟨n, hn⟩ : ℕ) = n := by
    let e : Fin k ≃o Fin k := hg.orderIsoOfSurjective g (Finite.surjective_of_injective hg.injective)
    have : e = OrderIso.refl _ := Subsingleton.elim _ _
    intro n hn
    have h2 : g ⟨n, hn⟩ = ⟨n, hn⟩ := congrArg (fun e : Fin k ≃o Fin k => e ⟨n, hn⟩) this
    rw [h2]; simp
  exact Fin.ext (h u u.2).2

section Fix

variable (π : Equiv.Perm (Fin k)) {i s : Fin k} (his : i < s)

/-- The layout for the order `μ` of the letters. -/
def layP (μ : Equiv.Perm (Fin k)) : Lay k where
  rp := Sum.elim (fun j => k + 2 + (k - 1 - (μ.symm j : ℕ))) fun j => k - 1 - (μ.symm j : ℕ)
  rw := fun j => π j
  win := fun j => if j = s then i else j
  s := s
  M := k
  hrp := by
    rintro (j | j) (j' | j') h
    · simp only [Sum.elim_inl] at h
      have : μ.symm j = μ.symm j' := Fin.ext (by omega)
      rw [μ.symm.injective this]
    · simp only [Sum.elim_inl, Sum.elim_inr] at h; omega
    · simp only [Sum.elim_inl, Sum.elim_inr] at h; omega
    · simp only [Sum.elim_inr] at h
      have : μ.symm j = μ.symm j' := Fin.ext (by omega)
      rw [μ.symm.injective this]
  hrw := fun j j' h => π.injective (Fin.ext h)
  hwin := fun j => by split_ifs with h; exacts [his.ne, h]
  hR := fun j => by simp only [Sum.elim_inr]; have := j.2; omega
  hL := fun j => by simp only [Sum.elim_inl]; omega

/-- The cell of a letter. -/
def side (i v : Fin k) : Fin k ⊕ Fin k := if v < i then Sum.inl v else Sum.inr v

/-- The place of a letter. -/
def plF (i s v : Fin k) : Pl k :=
  if v = i then Sum.inr 0 else if v = s then Sum.inr 2 else Sum.inl (side i v)

lemma side_inj (i : Fin k) : Function.Injective (side i) := fun v v' h => by
  unfold side at h
  split_ifs at h <;> simpa using h

include his in
lemma plF_inj : Function.Injective (plF i s) := fun v v' h => by
  unfold plF at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  · rw [h1, h2]
  · simp at h
  · simp at h
  · rw [h4, h6]
  · exact side_inj i (Sum.inl_injective h)

/-- Orders of the letters that move only `s`, to a slot after `i`. -/
structure Ordr (i s : Fin k) (μ : Equiv.Perm (Fin k)) : Prop where
  fix : ∀ w ≤ i, μ w = w
  mono : ∀ u v, u ≠ s → v ≠ s → u < v → μ.symm u < μ.symm v

variable {μ : Equiv.Perm (Fin k)}

lemma Ordr.symm_fix (h : Ordr i s μ) {w : Fin k} (hw : w ≤ i) : μ.symm w = w := by
  rw [Equiv.symm_apply_eq, h.fix w hw]

lemma Ordr.lt_iff (h : Ordr i s μ) (w : Fin k) : μ w < i ↔ w < i := by
  constructor
  · intro h1
    have := h.symm_fix h1.le
    rw [Equiv.symm_apply_apply] at this
    rw [this]; exact h1
  · intro h1; rw [h.fix w h1.le]; exact h1

lemma Ordr.eq_iff (h : Ordr i s μ) (w : Fin k) : μ w = i ↔ w = i := by
  rw [← h.fix i le_rfl, μ.injective.eq_iff, h.fix i le_rfl]

/-- The ranks of the places of the letters. -/
lemma rr_plF (h : Ordr i s μ) (w : Fin k) : (layP π his μ).rr (plF i s (μ w)) =
    if w < i then k + 2 + (k - 1 - (w : ℕ)) else if w = i then k + 1 else k - 1 - (w : ℕ) := by
  unfold plF
  by_cases h1 : w = i
  · subst h1; simp [Lay.rr, layP, h.fix w le_rfl]
  rw [if_neg fun h' => h1 ((h.eq_iff w).mp h')]
  by_cases h2 : μ w = s
  · have h3 : ¬ w < i := fun h3 => by
      have := (h.lt_iff w).mpr h3; rw [h2] at this; exact absurd this (lt_asymm his)
    have h4 : μ.symm s = w := by rw [← h2, Equiv.symm_apply_apply]
    simp [Lay.rr, layP, h2, h3, h1, h4]
  · rw [if_neg h2]
    unfold side
    by_cases h3 : w < i
    · rw [if_pos ((h.lt_iff w).mpr h3)]; simp [Lay.rr, layP, h3]
    · rw [if_neg fun h' => h3 ((h.lt_iff w).mp h')]; simp [Lay.rr, layP, h3, h1]

lemma rr_anti (h : Ordr i s μ) : StrictAnti fun w => (layP π his μ).rr (plF i s (μ w)) := by
  intro u v huv
  simp only [rr_plF π his h]
  have h1 := u.2; have h2 := v.2
  simp only [Fin.lt_def, Fin.ext_iff] at huv ⊢
  split_ifs <;> omega

/-- The cells of a placement with the exponent vector of the letters. -/
lemma mon_mem {f : Fin k → Pl k} (hf : mon f = mon (plF i s)) {u : Fin k} {x : Fin k ⊕ Fin k}
    (hu : f u = Sum.inl x) : ∃ v, v ≠ i ∧ v ≠ s ∧ plF i s v = Sum.inl x ∧ x = side i v := by
  have h1 : 0 < mon f x := by
    rw [mon_apply]; exact card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  rw [hf, mon_apply] at h1
  obtain ⟨v, hv⟩ := card_pos.mp h1
  have hv' := (mem_filter.mp hv).2
  refine ⟨v, ?_, ?_, hv', ?_⟩ <;> unfold plF at hv' <;> split_ifs at hv' with h2 h3
  · exact h2
  · exact h3
  · exact (Sum.inl_injective hv').symm

include his in
lemma mon_inj {f : Fin k → Pl k} (hf : mon f = mon (plF i s)) {u u' : Fin k} {x : Fin k ⊕ Fin k}
    (hu : f u = Sum.inl x) (hu' : f u' = Sum.inl x) : u = u' := by
  have h1 : (univ.filter fun u => f u = Sum.inl x).card ≤ 1 := by
    rw [← mon_apply, hf, mon_apply]
    refine card_le_one.mpr fun v hv v' hv' => plF_inj his ?_
    rw [(mem_filter.mp hv).2, (mem_filter.mp hv').2]
  exact card_le_one.mp h1 u (mem_filter.mpr ⟨mem_univ _, hu⟩) u' (mem_filter.mpr ⟨mem_univ _, hu'⟩)

lemma mon_comp (μ : Equiv.Perm (Fin k)) : mon (plF i s ∘ μ) = mon (plF i s) := by
  unfold mon
  exact Equiv.sum_comp μ fun v => Sum.elim (fun x => Finsupp.single x 1) (fun _ => 0) (plF i s v)

/-- The placements with the distinguished cell in the slot `q`. -/
lemma cell_place (h : Ordr i s μ) (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q)
    {f : Fin k → Pl k} (hf : mon f = mon (plF i s)) (hq : f q = Sum.inr 2)
    (h0 : (layP π his μ).cf c p q f ≠ 0) : p = i ∧ q = μ.symm s ∧ f = plF i s ∘ μ := by
  classical
  have hs : ∏ u, (sgn p q u (f u) : ℂ) ≠ 0 := fun h1 => h0 (by unfold Lay.cf; rw [h1]; ring)
  have hv : vO (fun u => (layP π his μ).rr (f u)) ≠ 0 := fun h1 => h0 (by
    unfold Lay.cf; rw [h1]; ring)
  obtain ⟨hp, _, ho⟩ := sgn_ne hpq hs
  have hi : plF i s i = Sum.inr 0 := if_pos rfl
  have hs' : plF i s s = Sum.inr 2 := by unfold plF; rw [if_neg his.ne', if_pos rfl]
  have hg : ∀ u, ∃ v, f u = plF i s v := fun u => by
    by_cases h1 : u = p
    · exact ⟨i, by rw [h1, hp, hi]⟩
    by_cases h2 : u = q
    · exact ⟨s, by rw [h2, hq, hs']⟩
    obtain ⟨x, hx⟩ := ho u h1 h2
    obtain ⟨v, _, _, hv, _⟩ := mon_mem hf hx
    exact ⟨v, by rw [hx, hv]⟩
  choose g hg using hg
  have hfinj : Function.Injective f := fun u u' huu => by
    have hsp : ∀ u, f u = Sum.inr 0 → u = p := fun u h1 => by
      by_contra h2
      by_cases h3 : u = q
      · rw [h3, hq] at h1; simp at h1
      · obtain ⟨x, hx⟩ := ho u h2 h3; rw [hx] at h1; simp at h1
    have hsq : ∀ u, f u = Sum.inr 2 → u = q := fun u h1 => by
      by_contra h2
      by_cases h3 : u = p
      · rw [h3, hp] at h1; simp at h1
      · obtain ⟨x, hx⟩ := ho u h3 h2; rw [hx] at h1; simp at h1
    by_cases h1 : u = p
    · rw [h1, hp] at huu; rw [h1, hsp u' huu.symm]
    by_cases h2 : u = q
    · rw [h2, hq] at huu; rw [h2, hsq u' huu.symm]
    obtain ⟨x, hx⟩ := ho u h1 h2
    exact mon_inj his hf hx (by rw [← huu, hx])
  have hanti := rr_anti π his h
  have hrr : ∀ u, (layP π his μ).rr (f u) = (layP π his μ).rr (plF i s (μ (μ.symm (g u)))) :=
    fun u => by rw [Equiv.apply_symm_apply, ← hg]
  have hginj : Function.Injective g := fun u u' huu => hfinj (by rw [hg, hg u', huu])
  have hrinj : Function.Injective fun u => (layP π his μ).rr (f u) := fun u u' huu => by
    simp only [hrr] at huu
    exact hginj (μ.symm.injective (hanti.injective huu))
  rw [vO_inj hrinj] at hv
  have hA : StrictAnti fun u => (layP π his μ).rr (f u) := by
    by_contra h1; exact hv (if_neg h1)
  have hmono : StrictMono fun u => μ.symm (g u) := fun u u' huu => by
    have h1 := hA huu
    simp only [hrr] at h1
    exact hanti.lt_iff_gt.mp h1
  have hgμ : ∀ u, g u = μ u := fun u => by
    have := strictMono_fin_eq hmono u
    exact (Equiv.symm_apply_eq _).mp this
  have hfμ : f = plF i s ∘ μ := funext fun u => by rw [hg, hgμ]; rfl
  refine ⟨?_, ?_, hfμ⟩
  · have h1 := plF_inj his (((congrFun hfμ p).symm.trans hp).trans hi.symm)
    exact (h.eq_iff p).mp h1
  · have h1 := plF_inj his (((congrFun hfμ q).symm.trans hq).trans hs'.symm)
    exact (Equiv.eq_symm_apply _).mpr h1

/-- The value of the merged letters. -/
lemma mO_val (h : Ordr i s μ) (c : Equiv.Perm (Fin k) → ℂ) (hπ : (π i : ℕ) = π s + 1) :
    mO c i (μ.symm s) (fun u => (layP π his μ).rw ((layP π his μ).wlab (plF i s (μ u)))) =
      c (π * μ) - c (Equiv.swap (π i) (π s) * (π * μ)) := by
  have hlab : ∀ u, u ≠ i → (layP π his μ).rw ((layP π his μ).wlab (plF i s (μ u))) = π (μ u) := by
    intro u hu
    have h1 : μ u ≠ i := fun h1 => hu ((h.eq_iff u).mp h1)
    unfold plF
    rw [if_neg h1]
    split_ifs with h2
    · simp [Lay.wlab, layP, h2]
    · unfold side
      split_ifs <;> simp [Lay.wlab, layP, Lay.wn, h2]
  have hlabi : (layP π his μ).rw ((layP π his μ).wlab (plF i s (μ i))) = π s := by
    rw [h.fix i le_rfl]; simp [plF, Lay.wlab, layP]
  set r : Fin k → ℕ := fun u => (layP π his μ).rw ((layP π his μ).wlab (plF i s (μ u))) with hr
  have hqi : μ.symm s ≠ i := fun h1 => his.ne' (by
    rw [Equiv.symm_apply_eq, h.fix i le_rfl] at h1; exact h1)
  have ne1 : ∀ u, u ≠ μ.symm s → (π (μ u) : ℕ) ≠ π s := fun u hu h1 =>
    hu ((Equiv.eq_symm_apply _).mpr (π.injective (Fin.ext h1)))
  have ne2 : ∀ u, u ≠ i → (π (μ u) : ℕ) ≠ π i := fun u hu h1 =>
    hu ((h.eq_iff u).mp (π.injective (Fin.ext h1)))
  have key : ∀ t : Fin k → ℝ, (∀ u, t u ∈ Set.Ioo (0 : ℝ) 1) →
      Dc c i (μ.symm s) (fun u => (r u : ℝ) + t u) =
        c (π * μ) - c (Equiv.swap (π i) (π s) * (π * μ)) := by
    intro t ht
    have ti := ht i
    have cast : ∀ {a b : ℕ}, a < b → (a : ℝ) + 1 ≤ b := fun h => by exact_mod_cast h
    unfold Dc ordAdj
    congr 2
    · refine ordOf_eq_perm fun u v huv => ?_
      have huv' : (π (μ u) : ℕ) < π (μ v) := huv
      by_cases hu : u = μ.symm s <;> by_cases hv : v = μ.symm s
      · rw [hu, hv] at huv; exact absurd huv (lt_irrefl _)
      · rw [if_pos hu, if_neg hv, Prod.Lex.toLex_lt_toLex]
        rw [hu, Equiv.apply_symm_apply] at huv'
        by_cases hvi : v = i
        · rw [hvi]; exact Or.inr ⟨rfl, by norm_num⟩
        · left
          simp only [hr, hlabi, hlab v hvi]
          linarith [cast huv', (ht v).1, ti.2]
      · rw [if_neg hu, if_pos hv, Prod.Lex.toLex_lt_toLex]
        rw [hv, Equiv.apply_symm_apply] at huv'
        have hui : u ≠ i := fun h1 => by rw [h1, h.fix i le_rfl] at huv'; omega
        left
        simp only [hr, hlabi, hlab u hui]
        linarith [cast huv', (ht u).2, ti.1]
      · rw [if_neg hu, if_neg hv, Prod.Lex.toLex_lt_toLex]
        left
        by_cases hui : u = i
        · have hvi : v ≠ i := fun h1 => by rw [hui, h1] at huv'; omega
          rw [hui, h.fix i le_rfl] at huv'
          rw [hui]
          simp only [hr, hlabi, hlab v hvi]
          have : (π s : ℕ) < π (μ v) := by omega
          linarith [cast this, (ht v).1, ti.2]
        · by_cases hvi : v = i
          · rw [hvi, h.fix i le_rfl] at huv'
            rw [hvi]
            simp only [hr, hlabi, hlab u hui]
            have : (π (μ u) : ℕ) < π s := by have := ne1 u hu; omega
            linarith [cast this, (ht u).2, ti.1]
          · simp only [hr, hlab u hui, hlab v hvi]
            linarith [cast huv', (ht u).2, (ht v).1]
    · refine ordOf_eq_perm fun u v huv => ?_
      have sw : ∀ u, ((Equiv.swap (π i) (π s) * (π * μ)) u : ℕ) =
          if u = μ.symm s then (π i : ℕ) else if u = i then (π s : ℕ) else π (μ u) := by
        intro u
        simp only [Equiv.Perm.mul_apply]
        split_ifs with h1 h2
        · rw [h1, Equiv.apply_symm_apply, Equiv.swap_apply_right]
        · rw [h2, h.fix i le_rfl, Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h3 => ne2 u h2 (congrArg _ h3))
            (fun h3 => ne1 u h1 (congrArg _ h3))]
      have huv' := Fin.lt_def.mp huv
      rw [sw, sw] at huv'
      by_cases hu : u = μ.symm s <;> by_cases hv : v = μ.symm s
      · rw [hu, hv] at huv; exact absurd huv (lt_irrefl _)
      · rw [if_pos hu, if_neg hv, Prod.Lex.toLex_lt_toLex]
        rw [if_pos hu, if_neg hv] at huv'
        by_cases hvi : v = i
        · rw [if_pos hvi] at huv'; omega
        · left
          rw [if_neg hvi] at huv'
          simp only [hr, hlabi, hlab v hvi]
          have : (π s : ℕ) < π (μ v) := by omega
          linarith [cast this, (ht v).1, ti.2]
      · rw [if_neg hu, if_pos hv, Prod.Lex.toLex_lt_toLex]
        rw [if_neg hu, if_pos hv] at huv'
        by_cases hui : u = i
        · rw [hui]; exact Or.inr ⟨rfl, by norm_num⟩
        · left
          rw [if_neg hui] at huv'
          simp only [hr, hlabi, hlab u hui]
          have : (π (μ u) : ℕ) < π s := by have := ne1 u hu; omega
          linarith [cast this, (ht u).2, ti.1]
      · rw [if_neg hu, if_neg hv, Prod.Lex.toLex_lt_toLex]
        rw [if_neg hu, if_neg hv] at huv'
        left
        by_cases hui : u = i
        · by_cases hvi : v = i
          · rw [if_pos hui, if_pos hvi] at huv'; omega
          · rw [if_pos hui, if_neg hvi] at huv'
            rw [hui]
            simp only [hr, hlabi, hlab v hvi]
            linarith [cast huv', (ht v).1, ti.2]
        · by_cases hvi : v = i
          · rw [if_neg hui, if_pos hvi] at huv'
            rw [hvi]
            simp only [hr, hlabi, hlab u hui]
            linarith [cast huv', (ht u).2, ti.1]
          · rw [if_neg hui, if_neg hvi] at huv'
            simp only [hr, hlab u hui, hlab v hvi]
            linarith [cast huv', (ht u).2, (ht v).1]
  unfold mO
  rw [integral_congr_ae (cube_ae.mono fun t ht => key t ht)]
  rw [cube_measure]; simp

end Fix

end LehmerLim
