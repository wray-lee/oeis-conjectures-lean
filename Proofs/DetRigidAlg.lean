import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An infinite atomless rigid Boolean ring

A self-contained ZFC construction: the interval ring of a suitably chosen set of reals
`L ⊆ (0,1)`, built by transfinite diagonalisation against all candidate automorphisms.
-/

open Set Cardinal

namespace ZeroDivDet

namespace Rigid

/-- Rationals in the open unit interval. -/
abbrev Q01 : Type := {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < 1}

/-- The half-open unit interval. -/
abbrev I01 : Type := {t : ℝ // 0 ≤ t ∧ t < 1}

lemma exists_q {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ q : Q01, u < (q.1 : ℝ) ∧ (q.1 : ℝ) < v := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn huv
  exact ⟨⟨q, lt_of_le_of_lt hu h1, lt_of_lt_of_le h2 hv⟩, h1, h2⟩

/-! ## The diagonal construction -/

/-- `y` is the limit of `f` at `t`. -/
def Lim (f : Q01 → ℝ) (t y : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ q : Q01, |(q.1 : ℝ) - t| < δ → |f q - y| < ε

open Classical in
noncomputable def lim (f : Q01 → ℝ) (t : ℝ) : ℝ :=
  if h : ∃ y, Lim f t y then h.choose else 0

lemma Lim.unique {f : Q01 → ℝ} {t y z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hy : Lim f t y)
    (hz : Lim f t z) : y = z := by
  by_contra hne
  have hpos : 0 < |y - z| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne); linarith
  obtain ⟨δ, hδ, h1⟩ := hy _ hpos
  obtain ⟨δ', hδ', h2⟩ := hz _ hpos
  obtain ⟨q, hq1, hq2⟩ := exists_q (u := t) (v := min 1 (t + min δ δ')) ht.1.le
    (lt_min ht.2 (by have := lt_min hδ hδ'; linarith)) (min_le_left _ _)
  have h3 : (q.1 : ℝ) < t + min δ δ' := lt_of_lt_of_le hq2 (min_le_right _ _)
  have h4 : |(q.1 : ℝ) - t| < min δ δ' := by
    rw [abs_of_pos (by linarith)]; linarith
  have a := h1 q (lt_of_lt_of_le h4 (min_le_left _ _))
  have b := h2 q (lt_of_lt_of_le h4 (min_le_right _ _))
  have : |y - z| ≤ |f q - y| + |f q - z| := by
    have := abs_sub_le y (f q) z
    rwa [abs_sub_comm y (f q)] at this
  linarith

lemma Lim.lim_eq {f : Q01 → ℝ} {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hy : Lim f t y) :
    lim f t = y := by
  have h : ∃ y, Lim f t y := ⟨y, hy⟩
  rw [lim, dif_pos h]
  exact h.choose_spec.unique ht hy

/-- Points where `f` has a limit different from the point itself. -/
def E (f : Q01 → ℝ) : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ ∃ y, Lim f t y ∧ y ≠ t}

/-- Candidates against which we diagonalise. -/
def Good (f : Q01 → ℝ) : Prop :=
  #(E f) = 𝔠 ∧ ∀ t1 ∈ E f, ∀ t2 ∈ E f, ∀ t3 ∈ E f,
    lim f t1 = lim f t2 → lim f t2 = lim f t3 → t1 = t2 ∨ t1 = t3 ∨ t2 = t3

lemma fibre_le_two {f : Q01 → ℝ} (hf : Good f) (y : ℝ) :
    #{t : ℝ | t ∈ E f ∧ lim f t = y} ≤ 2 := by
  have key : ∃ a b : ℝ, {t : ℝ | t ∈ E f ∧ lim f t = y} ⊆ {a, b} := by
    by_cases h1 : ∃ a, a ∈ E f ∧ lim f a = y
    · obtain ⟨a, ha⟩ := h1
      by_cases h2 : ∃ b, (b ∈ E f ∧ lim f b = y) ∧ b ≠ a
      · obtain ⟨b, hb, hba⟩ := h2
        refine ⟨a, b, fun c hc => ?_⟩
        rcases hf.2 a ha.1 b hb.1 c hc.1 (ha.2.trans hb.2.symm) (hb.2.trans hc.2.symm) with
          h | h | h
        · exact absurd h.symm hba
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · refine ⟨a, a, fun c hc => Or.inl ?_⟩
        by_contra hca
        exact h2 ⟨c, hc, hca⟩
    · exact ⟨0, 0, fun c hc => absurd ⟨c, hc⟩ h1⟩
  obtain ⟨a, b, hab⟩ := key
  refine (mk_le_mk_of_subset hab).trans ?_
  refine mk_insert_le.trans ?_
  rw [mk_singleton, one_add_one_eq_two]

lemma exists_L : ∃ L : Set ℝ, L ⊆ Ioo (0 : ℝ) 1 ∧ (∀ q : Q01, (q.1 : ℝ) ∈ L) ∧
    ∀ f : Q01 → ℝ, Good f → ∃ x ∈ L, x ∈ E f ∧ lim f x ∉ L := by
  classical
  have hGood : #{f : Q01 → ℝ // Good f} ≤ 𝔠 := by
    refine (mk_subtype_le _).trans ?_
    rw [← power_def, mk_real]
    refine (power_le_power_left continuum_ne_zero (mk_le_aleph0 (α := Q01))).trans ?_
    rw [continuum_power_aleph0]
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq {f : Q01 → ℝ // Good f}
  have hseg : ∀ i, #{j | r j i} < 𝔠 := by
    intro i
    refine lt_of_lt_of_le ?_ hGood
    exact Cardinal.card_typein_lt (r := r) i hr
  set D : Set ℝ := Set.range (fun q : Q01 => (q.1 : ℝ)) with hD
  have hDc : #D < 𝔠 :=
    lt_of_le_of_lt (mk_range_le.trans (mk_le_aleph0 (α := Q01))) aleph0_lt_continuum
  -- the point chosen at stage `i`, given all earlier ones
  let P (i : {f : Q01 → ℝ // Good f}) (prev : ∀ j, r j i → ℝ) (z : ℝ) : Prop :=
    z ∈ E i.1 ∧
    z ∉ D ∪ Set.range (fun j : {j | r j i} => prev j.1 j.2) ∪
      Set.range (fun j : {j | r j i} => lim j.1.1 (prev j.1 j.2)) ∧
    lim i.1 z ∉ D ∪ Set.range (fun j : {j | r j i} => prev j.1 j.2)
  have hP : ∀ i prev, ∃ z, P i prev z := by
    intro i prev
    set X : Set ℝ := Set.range (fun j : {j | r j i} => prev j.1 j.2) with hX
    set Y : Set ℝ := Set.range (fun j : {j | r j i} => lim j.1.1 (prev j.1 j.2)) with hY
    have hXc : #X < 𝔠 := lt_of_le_of_lt mk_range_le (hseg i)
    have hYc : #Y < 𝔠 := lt_of_le_of_lt mk_range_le (hseg i)
    have hc : ℵ₀ ≤ 𝔠 := aleph0_le_continuum
    have hB2 : #(D ∪ X : Set ℝ) < 𝔠 :=
      lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hc hDc hXc)
    have hB1 : #(D ∪ X ∪ Y : Set ℝ) < 𝔠 :=
      lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hc hB2 hYc)
    set W : Set ℝ := ⋃ y ∈ (D ∪ X : Set ℝ), {t : ℝ | t ∈ E i.1 ∧ lim i.1 t = y} with hW
    have hWc : #W < 𝔠 := by
      refine lt_of_le_of_lt (mk_biUnion_le _ _) ?_
      refine mul_lt_of_lt hc hB2 (lt_of_le_of_lt ?_ (nat_lt_continuum 2))
      exact ciSup_le' fun y => by simpa using fibre_le_two i.2 y.1
    by_contra hno
    have hsub : E i.1 ⊆ (D ∪ X ∪ Y) ∪ W := by
      intro z hz
      by_contra hz'
      rw [mem_union, not_or] at hz'
      refine hno ⟨z, hz, hz'.1, fun h => hz'.2 ?_⟩
      exact mem_biUnion h ⟨hz, rfl⟩
    have h1 := (mk_le_mk_of_subset hsub).trans (mk_union_le _ _)
    rw [i.2.1] at h1
    exact absurd (lt_of_le_of_lt h1 (add_lt_of_lt hc hB1 hWc)) (lt_irrefl _)
  let x : {f : Q01 → ℝ // Good f} → ℝ :=
    wo.wf.fix (fun i prev => Classical.choose (hP i prev))
  have hx : ∀ i, P i (fun j _ => x j) (x i) := by
    intro i
    have : x i = Classical.choose (hP i (fun j _ => x j)) := wo.wf.fix_eq _ _
    rw [this]
    exact Classical.choose_spec (hP i (fun j _ => x j))
  refine ⟨D ∪ Set.range x, ?_, fun q => Or.inl ⟨q, rfl⟩, fun f hf => ?_⟩
  · rintro z (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · exact q.2
    · exact (hx i).1.1
  set i : {f : Q01 → ℝ // Good f} := ⟨f, hf⟩ with hi
  have hxi := hx i
  refine ⟨x i, Or.inr ⟨i, rfl⟩, hxi.1, ?_⟩
  have hne : lim f (x i) ≠ x i := by
    obtain ⟨ht, y, hy, hyt⟩ := hxi.1
    rw [show lim f (x i) = y from hy.lim_eq ht]
    exact hyt
  rintro (hmem | ⟨j, hj⟩)
  · exact hxi.2.2 (Or.inl hmem)
  · rcases trichotomous_of r j i with h | h | h
    · exact hxi.2.2 (Or.inr ⟨⟨j, h⟩, hj⟩)
    · subst h
      exact hne hj.symm
    · exact (hx j).2.1 (Or.inr ⟨⟨i, h⟩, hj.symm⟩)

/-! ## The interval ring -/

/-- Indicator of `[0,a)`. -/
noncomputable def ind (a : ℝ) : I01 → ZMod 2 := fun t => if t.1 < a then 1 else 0

variable (L : Set ℝ)

/-- The ring generated by the indicators of `[0,a)`, `a ∈ L ∪ {1}`. -/
noncomputable def B : Subring (I01 → ZMod 2) := Subring.closure (ind '' insert 1 L)

lemma zmod2_mul_self : ∀ a : ZMod 2, a * a = a := by decide
lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

noncomputable instance : BooleanRing (B L) where
  __ := (inferInstance : Ring (B L))
  isIdempotentElem f := Subtype.ext (funext fun t => zmod2_mul_self (f.1 t))

noncomputable def e (a : ℝ) (ha : a ∈ insert 1 L) : B L :=
  ⟨ind a, Subring.subset_closure ⟨a, ha, rfl⟩⟩

lemma right_const (f : B L) (t : I01) :
    ∃ ε > 0, ∀ s : I01, t.1 ≤ s.1 → s.1 < t.1 + ε → f.1 s = f.1 t := by
  obtain ⟨f, hf⟩ := f
  show ∃ ε > 0, ∀ s : I01, t.1 ≤ s.1 → s.1 < t.1 + ε → f s = f t
  induction hf using Subring.closure_induction with
  | mem g hg =>
    obtain ⟨a, -, rfl⟩ := hg
    by_cases h : t.1 < a
    · refine ⟨a - t.1, sub_pos.2 h, fun s _ h2 => ?_⟩
      have : s.1 < a := by linarith
      simp [ind, this, h]
    · refine ⟨1, one_pos, fun s h1 _ => ?_⟩
      have : ¬ s.1 < a := by linarith [not_lt.1 h]
      simp [ind, this, h]
  | zero => exact ⟨1, one_pos, fun _ _ _ => rfl⟩
  | one => exact ⟨1, one_pos, fun _ _ _ => rfl⟩
  | add g1 g2 _ _ h1 h2 =>
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨b, hb, h2⟩ := h2
    refine ⟨min a b, lt_min ha hb, fun s hs hs' => ?_⟩
    have := min_le_left a b
    have := min_le_right a b
    simp only [Pi.add_apply]
    rw [h1 s hs (by linarith), h2 s hs (by linarith)]
  | neg g _ h =>
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, fun s hs hs' => by simp only [Pi.neg_apply]; rw [h s hs hs']⟩
  | mul g1 g2 _ _ h1 h2 =>
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨b, hb, h2⟩ := h2
    refine ⟨min a b, lt_min ha hb, fun s hs hs' => ?_⟩
    have := min_le_left a b
    have := min_le_right a b
    simp only [Pi.mul_apply]
    rw [h1 s hs (by linarith), h2 s hs (by linarith)]

lemma left_const (f : B L) (x : ℝ) :
    ∃ c : ZMod 2, ∃ ε > 0, ∀ s : I01, x - ε < s.1 → s.1 < x → f.1 s = c := by
  obtain ⟨f, hf⟩ := f
  show ∃ c : ZMod 2, ∃ ε > 0, ∀ s : I01, x - ε < s.1 → s.1 < x → f s = c
  induction hf using Subring.closure_induction with
  | mem g hg =>
    obtain ⟨a, -, rfl⟩ := hg
    by_cases h : a < x
    · refine ⟨0, x - a, sub_pos.2 h, fun s h1 _ => ?_⟩
      have : ¬ s.1 < a := by linarith
      simp [ind, this]
    · refine ⟨1, 1, one_pos, fun s _ h2 => ?_⟩
      have : s.1 < a := by linarith [not_lt.1 h]
      simp [ind, this]
  | zero => exact ⟨0, 1, one_pos, fun _ _ _ => rfl⟩
  | one => exact ⟨1, 1, one_pos, fun _ _ _ => rfl⟩
  | add g1 g2 _ _ h1 h2 =>
    obtain ⟨c, a, ha, h1⟩ := h1
    obtain ⟨d, b, hb, h2⟩ := h2
    refine ⟨c + d, min a b, lt_min ha hb, fun s hs hs' => ?_⟩
    have := min_le_left a b
    have := min_le_right a b
    simp only [Pi.add_apply]
    rw [h1 s (by linarith) hs', h2 s (by linarith) hs']
  | neg g _ h =>
    obtain ⟨c, a, ha, h⟩ := h
    exact ⟨-c, a, ha, fun s hs hs' => by simp only [Pi.neg_apply]; rw [h s hs hs']⟩
  | mul g1 g2 _ _ h1 h2 =>
    obtain ⟨c, a, ha, h1⟩ := h1
    obtain ⟨d, b, hb, h2⟩ := h2
    refine ⟨c * d, min a b, lt_min ha hb, fun s hs hs' => ?_⟩
    have := min_le_left a b
    have := min_le_right a b
    simp only [Pi.mul_apply]
    rw [h1 s (by linarith) hs', h2 s (by linarith) hs']

/-- Evaluation at a point. -/
noncomputable def ev (t : I01) : B L →+* ZMod 2 :=
  (Pi.evalRingHom (fun _ : I01 => ZMod 2) t).comp (B L).subtype

@[simp] lemma ev_apply (t : I01) (f : B L) : ev L t f = f.1 t := rfl

lemma exists_left_pt {x ε : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    ∃ s : I01, x - ε < s.1 ∧ s.1 < x := by
  have h1 : max (x - ε / 2) (x / 2) < x := max_lt (by linarith) (by linarith)
  have h2 : 0 ≤ max (x - ε / 2) (x / 2) := le_trans (by linarith) (le_max_right _ _)
  refine ⟨⟨_, h2, lt_of_lt_of_le h1 hx1⟩, ?_, h1⟩
  exact lt_of_lt_of_le (by linarith) (le_max_left (x - ε / 2) (x / 2))

noncomputable def lvFun (x : ℝ) (f : B L) : ZMod 2 := (left_const L f x).choose

lemma lvFun_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {f : B L} {c : ZMod 2}
    (h : ∃ ε > 0, ∀ s : I01, x - ε < s.1 → s.1 < x → f.1 s = c) : lvFun L x f = c := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hδ, h'⟩ := (left_const L f x).choose_spec
  obtain ⟨s, hs, hs'⟩ := exists_left_pt (ε := min ε δ) hx hx1 (lt_min hε hδ)
  have := min_le_left ε δ
  have := min_le_right ε δ
  have a := h s (by linarith) hs'
  have b := h' s (by linarith) hs'
  exact b.symm.trans a

/-- Left limit at `x ∈ (0,1]`. -/
noncomputable def lv (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : B L →+* ZMod 2 where
  toFun := lvFun L x
  map_one' := lvFun_eq L hx hx1 ⟨1, one_pos, fun _ _ _ => rfl⟩
  map_zero' := lvFun_eq L hx hx1 ⟨1, one_pos, fun _ _ _ => rfl⟩
  map_add' f g := by
    obtain ⟨c, a, ha, h1⟩ := left_const L f x
    obtain ⟨d, b, hb, h2⟩ := left_const L g x
    rw [lvFun_eq L hx hx1 ⟨a, ha, h1⟩, lvFun_eq L hx hx1 ⟨b, hb, h2⟩]
    refine lvFun_eq L hx hx1 ⟨min a b, lt_min ha hb, fun s hs hs' => ?_⟩
    have := min_le_left a b
    have := min_le_right a b
    show f.1 s + g.1 s = c + d
    rw [h1 s (by linarith) hs', h2 s (by linarith) hs']
  map_mul' f g := by
    obtain ⟨c, a, ha, h1⟩ := left_const L f x
    obtain ⟨d, b, hb, h2⟩ := left_const L g x
    rw [lvFun_eq L hx hx1 ⟨a, ha, h1⟩, lvFun_eq L hx hx1 ⟨b, hb, h2⟩]
    refine lvFun_eq L hx hx1 ⟨min a b, lt_min ha hb, fun s hs hs' => ?_⟩
    have := min_le_left a b
    have := min_le_right a b
    show f.1 s * g.1 s = c * d
    rw [h1 s (by linarith) hs', h2 s (by linarith) hs']

/-! ## The position of a character -/

def U (χ : B L →+* ZMod 2) : Set ℝ := {a | ∃ ha : a ∈ insert 1 L, χ (e L a ha) = 1}

noncomputable def pos (χ : B L →+* ZMod 2) : ℝ := sInf (U L χ)

variable {L}

lemma mem_bounds (hL : L ⊆ Ioo (0 : ℝ) 1) {a : ℝ} (ha : a ∈ insert 1 L) : 0 < a ∧ a ≤ 1 := by
  rcases ha with rfl | ha
  · exact ⟨one_pos, le_rfl⟩
  · exact ⟨(hL ha).1, (hL ha).2.le⟩

lemma e_one : e L 1 (mem_insert _ _) = 1 := by
  refine Subtype.ext (funext fun t => ?_)
  show ind 1 t = 1
  simp [ind, t.2.2]

lemma one_mem_U (χ : B L →+* ZMod 2) : (1 : ℝ) ∈ U L χ :=
  ⟨mem_insert _ _, by rw [e_one, map_one]⟩

lemma U_bdd (hL : L ⊆ Ioo (0 : ℝ) 1) (χ : B L →+* ZMod 2) : BddBelow (U L χ) :=
  ⟨0, fun _ ⟨ha, _⟩ => (mem_bounds hL ha).1.le⟩

lemma U_up {χ : B L →+* ZMod 2} {a b : ℝ} (ha : a ∈ U L χ) (hb : b ∈ insert 1 L) (hab : a ≤ b) :
    b ∈ U L χ := by
  obtain ⟨ha', h⟩ := ha
  refine ⟨hb, ?_⟩
  have hmul : e L a ha' * e L b hb = e L a ha' := by
    refine Subtype.ext (funext fun t => ?_)
    show ind a t * ind b t = ind a t
    by_cases h' : t.1 < a
    · have : t.1 < b := lt_of_lt_of_le h' hab
      simp [ind, h', this]
    · simp [ind, h']
  have := congrArg χ hmul
  rwa [map_mul, h, one_mul] at this

lemma pos_le (hL : L ⊆ Ioo (0 : ℝ) 1) {χ : B L →+* ZMod 2} {a : ℝ} (ha : a ∈ U L χ) :
    pos L χ ≤ a := csInf_le (U_bdd hL χ) ha

lemma pos_nonneg (hL : L ⊆ Ioo (0 : ℝ) 1) (χ : B L →+* ZMod 2) : 0 ≤ pos L χ :=
  le_csInf ⟨1, one_mem_U χ⟩ fun _ ⟨ha, _⟩ => (mem_bounds hL ha).1.le

lemma le_pos {χ : B L →+* ZMod 2} {a : ℝ} (ha : a ∈ insert 1 L)
    (h : χ (e L a ha) = 0) : a ≤ pos L χ := by
  refine le_csInf ⟨1, one_mem_U χ⟩ fun b hb => ?_
  by_contra hlt
  obtain ⟨_, h1⟩ := U_up hb ha (not_le.1 hlt).le
  rw [h] at h1
  exact zero_ne_one h1

lemma mem_U_of_pos_lt {χ : B L →+* ZMod 2} {a : ℝ} (ha : a ∈ insert 1 L) (h : pos L χ < a) :
    a ∈ U L χ := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_U χ⟩ h
  exact U_up hb ha hba.le

lemma eq_of_gens {χ ψ : B L →+* ZMod 2}
    (h : ∀ a (ha : a ∈ insert 1 L), χ (e L a ha) = ψ (e L a ha)) : χ = ψ := by
  refine RingHom.ext fun ⟨f, hf⟩ => ?_
  induction hf using Subring.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, rfl⟩ := hg
    exact h a ha
  | zero => exact (map_zero χ).trans (map_zero ψ).symm
  | one => exact (map_one χ).trans (map_one ψ).symm
  | add g1 g2 h1 h2 i1 i2 =>
    have : (⟨g1 + g2, add_mem h1 h2⟩ : B L) = ⟨g1, h1⟩ + ⟨g2, h2⟩ := rfl
    rw [this, map_add, map_add, i1, i2]
  | neg g h1 i1 =>
    have : (⟨-g, neg_mem h1⟩ : B L) = -⟨g, h1⟩ := rfl
    rw [this, map_neg, map_neg, i1]
  | mul g1 g2 h1 h2 i1 i2 =>
    have : (⟨g1 * g2, mul_mem h1 h2⟩ : B L) = ⟨g1, h1⟩ * ⟨g2, h2⟩ := rfl
    rw [this, map_mul, map_mul, i1, i2]

lemma char_eq (hL : L ⊆ Ioo (0 : ℝ) 1) {χ ψ : B L →+* ZMod 2} (h : pos L χ = pos L ψ)
    (hp : ∀ ha : pos L χ ∈ insert 1 L, χ (e L _ ha) = ψ (e L _ ha)) : χ = ψ := by
  refine eq_of_gens fun a ha => ?_
  rcases lt_trichotomy a (pos L χ) with hlt | heq | hgt
  · have z : ∀ θ : B L →+* ZMod 2, a < pos L θ → θ (e L a ha) = 0 := by
      intro θ hθ
      rcases zmod2_cases (θ (e L a ha)) with h0 | h1
      · exact h0
      · exact absurd (pos_le hL (χ := θ) ⟨ha, h1⟩) (not_le.2 hθ)
    rw [z χ hlt, z ψ (h ▸ hlt)]
  · subst heq
    exact hp ha
  · rw [(mem_U_of_pos_lt ha hgt).2, (mem_U_of_pos_lt ha (h ▸ hgt)).2]

lemma char_eq_of_notMem (hL : L ⊆ Ioo (0 : ℝ) 1) {χ ψ : B L →+* ZMod 2} (h : pos L χ = pos L ψ) (hn : pos L χ ∉ L) :
    χ = ψ := by
  refine char_eq hL h fun ha => ?_
  have h1 : pos L χ = 1 := ha.resolve_right hn
  have : e L _ ha = 1 := by
    rw [← e_one]
    exact Subtype.ext (show ind (pos L χ) = ind 1 by rw [h1])
  rw [this, map_one, map_one]

lemma char_two (hL : L ⊆ Ioo (0 : ℝ) 1) {χ1 χ2 χ3 : B L →+* ZMod 2} (h12 : pos L χ1 = pos L χ2)
    (h23 : pos L χ2 = pos L χ3) : χ1 = χ2 ∨ χ1 = χ3 ∨ χ2 = χ3 := by
  by_cases ha : pos L χ1 ∈ insert 1 L
  · have key : ∀ θ θ' : B L →+* ZMod 2, pos L θ = pos L χ1 → pos L θ' = pos L χ1 →
        θ (e L _ ha) = θ' (e L _ ha) → θ = θ' := by
      intro θ θ' h1 h2 h3
      refine char_eq hL (h1.trans h2.symm) fun hb => ?_
      have : e L (pos L θ) hb = e L (pos L χ1) ha :=
        Subtype.ext (show ind (pos L θ) = ind (pos L χ1) by rw [h1])
      rw [this]
      exact h3
    have h13 := h12.trans h23
    rcases zmod2_cases (χ1 (e L _ ha)) with a1 | a1 <;>
    rcases zmod2_cases (χ2 (e L _ ha)) with a2 | a2 <;>
    rcases zmod2_cases (χ3 (e L _ ha)) with a3 | a3 <;>
    first
    | exact Or.inl (key _ _ rfl h12.symm (a1.trans a2.symm))
    | exact Or.inr (Or.inl (key _ _ rfl h13.symm (a1.trans a3.symm)))
    | exact Or.inr (Or.inr (key _ _ h12.symm h13.symm (a2.trans a3.symm)))
  · exact Or.inl (char_eq hL h12 fun h => absurd h ha)

/-- Positions depend continuously on the character. -/
lemma pos_near (hL : L ⊆ Ioo (0 : ℝ) 1) (hQ : ∀ q : Q01, (q.1 : ℝ) ∈ L)
    (χ : B L →+* ZMod 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : B L, ∀ χ' : B L →+* ZMod 2, χ' f = χ f → χ' g = χ g →
      |pos L χ' - pos L χ| < ε := by
  obtain ⟨a, ha, haε⟩ := exists_lt_of_csInf_lt (s := U L χ) (b := pos L χ + ε)
    ⟨1, one_mem_U χ⟩ (show pos L χ < pos L χ + ε by linarith)
  obtain ⟨haL, ha1⟩ := ha
  have up : ∀ χ' : B L →+* ZMod 2, χ' (e L a haL) = χ (e L a haL) →
      pos L χ' - pos L χ < ε := by
    intro χ' h
    have := pos_le hL (χ := χ') ⟨haL, h.trans ha1⟩
    linarith
  by_cases hlow : pos L χ - ε < 0
  · refine ⟨e L a haL, e L a haL, fun χ' h _ => abs_sub_lt_iff.2 ⟨up χ' h, ?_⟩⟩
    have := pos_nonneg hL χ'
    linarith
  · have hp1 : pos L χ ≤ 1 := pos_le hL (one_mem_U χ)
    obtain ⟨q, hq1, hq2⟩ := exists_q (u := pos L χ - ε) (v := pos L χ) (not_lt.1 hlow)
      (by linarith) hp1
    have hqL : (q.1 : ℝ) ∈ insert 1 L := Or.inr (hQ q)
    have hq0 : χ (e L _ hqL) = 0 := by
      rcases zmod2_cases (χ (e L _ hqL)) with h0 | h1
      · exact h0
      · exact absurd (pos_le hL (χ := χ) ⟨hqL, h1⟩) (not_le.2 hq2)
    refine ⟨e L a haL, e L _ hqL, fun χ' h h' => abs_sub_lt_iff.2 ⟨up χ' h, ?_⟩⟩
    have := le_pos (χ := χ') hqL (h'.trans hq0)
    linarith

/-! ## Rigidity -/

lemma countable_jumps {h k : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → t < 1 → ∀ ε > 0, ∃ δ > 0, ∀ s, t ≤ s → s < t + δ → s < 1 →
      |h s - h t| < ε)
    (hl : ∀ x, 0 < x → x ≤ 1 → ∀ ε > 0, ∃ δ > 0, ∀ s, x - δ < s → s < x → 0 ≤ s →
      |h s - k x| < ε) :
    {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ k t ≠ h t}.Countable := by
  set J : ℕ → Set ℝ := fun n => {t | t ∈ Ioo (0 : ℝ) 1 ∧ 1 / ((n : ℝ) + 1) < |h t - k t|} with hJ
  have hfin : ∀ n, (J n).Finite := by
    intro n
    by_contra hinf
    have hsub : J n ⊆ Icc (0 : ℝ) 1 := fun t ht => Ioo_subset_Icc_self ht.1
    obtain ⟨s, hs, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hsub
    set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with hε
    have hε0 : 0 < ε := by positivity
    have h3 : 1 / ((n : ℝ) + 1) = ε + ε + ε := by rw [hε]; ring
    have tri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := by
      intro a b c d
      have h1 := abs_sub_le a b d
      have h2 := abs_sub_le b c d
      linarith
    have near : ∀ t ∈ J n, ∀ z : ℝ, |h t - z| < ε →
        ∀ a b : ℝ, a < t → 0 ≤ a → a < b → (∀ u, a < u → u < t → |h u - z| < ε) → False := by
      intro t ht z hz a _ hat ha0 _ hu
      obtain ⟨δ, hδ, hk⟩ := hl t ht.1.1 ht.1.2.le ε hε0
      have hm : max a (t - δ) < t := max_lt hat (by linarith)
      set u : ℝ := (max a (t - δ) + t) / 2 with hudef
      have hu1 : max a (t - δ) < u := by rw [hudef]; linarith
      have hu2 : u < t := by rw [hudef]; linarith
      have hua : a < u := lt_of_le_of_lt (le_max_left _ _) hu1
      have huδ : t - δ < u := lt_of_le_of_lt (le_max_right _ _) hu1
      have e1 := hk u huδ hu2 (by linarith)
      have e2 := hu u hua hu2
      have := tri (h t) z (h u) (k t)
      rw [abs_sub_comm z (h u)] at this
      have := ht.2
      linarith
    have hleft : ∃ δ > 0, ∀ t ∈ J n, s - δ < t → t < s → False := by
      by_cases h0 : 0 < s
      · obtain ⟨δ, hδ, hd⟩ := hl s h0 hs.2 ε hε0
        refine ⟨δ, hδ, fun t ht h1 h2 => ?_⟩
        have hm : max 0 (s - δ) < t := max_lt ht.1.1 h1
        refine near t ht (k s) (hd t h1 h2 ht.1.1.le) (max 0 (s - δ)) t hm (le_max_left _ _) hm
          (fun u hu1 hu2 => ?_)
        exact hd u (lt_of_le_of_lt (le_max_right _ _) hu1) (hu2.trans h2)
          (le_trans (le_max_left _ _) hu1.le)
      · refine ⟨1, one_pos, fun t ht _ h2 => ?_⟩
        exact h0 (ht.1.1.trans h2)
    have hright : ∃ δ > 0, ∀ t ∈ J n, s < t → t < s + δ → False := by
      by_cases h1 : s < 1
      · obtain ⟨δ, hδ, hd⟩ := hr s hs.1 h1 ε hε0
        refine ⟨δ, hδ, fun t ht h2 h3' => ?_⟩
        refine near t ht (h s) (hd t h2.le h3' ht.1.2) s t h2 hs.1 h2 (fun u hu1 hu2 => ?_)
        exact hd u hu1.le (hu2.trans h3') (hu2.trans ht.1.2)
      · refine ⟨1, one_pos, fun t ht h2 _ => ?_⟩
        exact h1 (h2.trans ht.1.2)
    obtain ⟨a, ha, hL'⟩ := hleft
    obtain ⟨b, hb, hR'⟩ := hright
    rw [accPt_iff_nhds] at hacc
    obtain ⟨y, ⟨hy1, hy2⟩, hys⟩ := hacc (Ioo (s - a) (s + b))
      (Ioo_mem_nhds (by linarith) (by linarith))
    rcases lt_or_gt_of_ne hys with hlt | hgt
    · exact hL' y hy2 hy1.1 hlt
    · exact hR' y hy2 hgt hy1.2
  refine Set.Countable.mono ?_ (countable_iUnion fun n => (hfin n).countable)
  rintro t ⟨ht, hne⟩
  have : 0 < |h t - k t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt this
  exact mem_iUnion.2 ⟨n, ht, hn⟩

theorem rigid (hL : L ⊆ Ioo (0 : ℝ) 1) (hQ : ∀ q : Q01, (q.1 : ℝ) ∈ L)
    (hdiag : ∀ f : Q01 → ℝ, Good f → ∃ x ∈ L, x ∈ E f ∧ lim f x ∉ L)
    (φ : B L ≃+* B L) : ∀ f, φ f = f := by
  by_contra hφ
  obtain ⟨f0, hf0⟩ := not_forall.1 hφ
  -- a nonzero element disjoint from its image
  obtain ⟨c, hc0, hcφ⟩ : ∃ c : B L, c ≠ 0 ∧ c * φ c = 0 := by
    have idem : ∀ z : B L, z * (1 + z) = 0 := fun z => BooleanRing.mul_one_add_self z
    by_cases hu : f0 * (1 + φ f0) = 0
    · have hv : φ f0 * (1 + f0) ≠ 0 := by
        intro hv
        apply hf0
        have h1 : f0 + f0 * φ f0 = 0 := by rw [← hu]; ring
        have h2 : φ f0 + f0 * φ f0 = 0 := by rw [← hv]; ring
        exact add_right_cancel (h2.trans h1.symm)
      refine ⟨f0 * (1 + φ.symm f0), ?_, ?_⟩
      · intro h
        apply hv
        have := congrArg φ h
        rwa [map_mul, map_add, map_one, map_zero, φ.apply_symm_apply] at this
      · rw [map_mul, map_add, map_one, φ.apply_symm_apply]
        have : f0 * (1 + φ.symm f0) * (φ f0 * (1 + f0))
            = (f0 * (1 + f0)) * ((1 + φ.symm f0) * φ f0) := by ring
        rw [this, idem, zero_mul]
    · refine ⟨f0 * (1 + φ f0), hu, ?_⟩
      rw [map_mul, map_add, map_one]
      have : f0 * (1 + φ f0) * (φ f0 * (1 + φ (φ f0)))
          = (φ f0 * (1 + φ f0)) * (f0 * (1 + φ (φ f0))) := by ring
      rw [this, idem, zero_mul]
  obtain ⟨t0, ht0⟩ : ∃ t : I01, c.1 t = 1 := by
    by_contra h
    exact hc0 (Subtype.ext (funext fun t => (zmod2_cases (c.1 t)).resolve_right
      fun h1 => h ⟨t, h1⟩))
  obtain ⟨ε0, hε0, hrc⟩ := right_const L c t0
  obtain ⟨qa, hqa1, hqa2⟩ := exists_q (u := t0.1) (v := min 1 (t0.1 + ε0)) t0.2.1
    (lt_min t0.2.2 (by linarith)) (min_le_left _ _)
  obtain ⟨qb, hqb1, hqb2⟩ := exists_q (u := (qa.1 : ℝ)) (v := min 1 (t0.1 + ε0)) qa.2.1.le
    hqa2 (min_le_left _ _)
  set a : ℝ := (qa.1 : ℝ) with ha
  set b : ℝ := (qb.1 : ℝ) with hb
  have ha0 : 0 < a := qa.2.1
  have hb1 : b < 1 := qb.2.2
  have hbε : b < t0.1 + ε0 := lt_of_lt_of_le hqb2 (min_le_right _ _)
  have hcab : ∀ s : I01, a ≤ s.1 → s.1 < b → c.1 s = 1 := fun s h1 h2 =>
    (hrc s (le_trans hqa1.le h1) (h2.trans hbε)).trans ht0
  have hφc : ∀ s : I01, a ≤ s.1 → s.1 < b → (φ c).1 s = 0 := by
    intro s h1 h2
    have : c.1 s * (φ c).1 s = 0 := congrFun (congrArg Subtype.val hcφ) s
    rwa [hcab s h1 h2, one_mul] at this
  -- positions of the pulled-back point characters
  set G : (B L →+* ZMod 2) → ℝ := fun χ => pos L (χ.comp φ.symm.toRingHom) with hG
  have G_near : ∀ χ : B L →+* ZMod 2, ∀ ε > 0, ∃ f g : B L, ∀ χ' : B L →+* ZMod 2,
      χ' f = χ f → χ' g = χ g → |G χ' - G χ| < ε := by
    intro χ ε hε
    obtain ⟨f, g, h⟩ := pos_near hL hQ (χ.comp φ.symm.toRingHom) hε
    refine ⟨φ.symm f, φ.symm g, fun χ' h1 h2 => h _ h1 h2⟩
  set hh : ℝ → ℝ := fun t => if ht : 0 ≤ t ∧ t < 1 then G (ev L ⟨t, ht⟩) else 0 with hhh
  set kk : ℝ → ℝ := fun x => if hx : 0 < x ∧ x ≤ 1 then G (lv L x hx.1 hx.2) else 0 with hkk
  have hh_eq : ∀ t (ht : 0 ≤ t ∧ t < 1), hh t = G (ev L ⟨t, ht⟩) := fun t ht => dif_pos ht
  have kk_eq : ∀ x (hx : 0 < x ∧ x ≤ 1), kk x = G (lv L x hx.1 hx.2) := fun x hx => dif_pos hx
  have hr : ∀ t, 0 ≤ t → t < 1 → ∀ ε > 0, ∃ δ > 0, ∀ s, t ≤ s → s < t + δ → s < 1 →
      |hh s - hh t| < ε := by
    intro t ht0' ht1 ε hε
    obtain ⟨f, g, h⟩ := G_near (ev L ⟨t, ht0', ht1⟩) ε hε
    obtain ⟨d1, hd1, k1⟩ := right_const L f ⟨t, ht0', ht1⟩
    obtain ⟨d2, hd2, k2⟩ := right_const L g ⟨t, ht0', ht1⟩
    refine ⟨min d1 d2, lt_min hd1 hd2, fun s h1 h2 h3 => ?_⟩
    have hs : 0 ≤ s ∧ s < 1 := ⟨le_trans ht0' h1, h3⟩
    have := min_le_left d1 d2
    have := min_le_right d1 d2
    rw [hh_eq s hs, hh_eq t ⟨ht0', ht1⟩]
    exact h _ (k1 ⟨s, hs⟩ h1 (show s < t + d1 by linarith))
      (k2 ⟨s, hs⟩ h1 (show s < t + d2 by linarith))
  have hl : ∀ x, 0 < x → x ≤ 1 → ∀ ε > 0, ∃ δ > 0, ∀ s, x - δ < s → s < x → 0 ≤ s →
      |hh s - kk x| < ε := by
    intro x hx0 hx1 ε hε
    obtain ⟨f, g, h⟩ := G_near (lv L x hx0 hx1) ε hε
    obtain ⟨c1, d1, hd1, k1⟩ := left_const L f x
    obtain ⟨c2, d2, hd2, k2⟩ := left_const L g x
    refine ⟨min d1 d2, lt_min hd1 hd2, fun s h1 h2 h3 => ?_⟩
    have hs : 0 ≤ s ∧ s < 1 := ⟨h3, lt_of_lt_of_le h2 hx1⟩
    have := min_le_left d1 d2
    have := min_le_right d1 d2
    rw [hh_eq s hs, kk_eq x ⟨hx0, hx1⟩]
    refine h _ ?_ ?_
    · show f.1 ⟨s, hs⟩ = lvFun L x f
      rw [lvFun_eq L hx0 hx1 ⟨d1, hd1, k1⟩]
      exact k1 ⟨s, hs⟩ (show x - d1 < s by linarith) h2
    · show g.1 ⟨s, hs⟩ = lvFun L x g
      rw [lvFun_eq L hx0 hx1 ⟨d2, hd2, k2⟩]
      exact k2 ⟨s, hs⟩ (show x - d2 < s by linarith) h2
  set F : Q01 → ℝ := fun q => hh q.1 with hF
  have both : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y, Lim F t y → y = hh t ∧ y = kk t := by
    intro t ht y hy
    have close : ∀ z : ℝ, (∀ ε > 0, ∀ δ > 0, ∃ q : Q01, |(q.1 : ℝ) - t| < δ ∧
        |F q - z| < ε) → y = z := by
      intro z hz
      by_contra hne
      have hpos : 0 < |y - z| / 2 := by
        have := abs_pos.2 (sub_ne_zero.2 hne); linarith
      obtain ⟨δ, hδ, h1⟩ := hy _ hpos
      obtain ⟨q, hq, h2⟩ := hz _ hpos δ hδ
      have h3 := h1 q hq
      have := abs_sub_le y (F q) z
      rw [abs_sub_comm y (F q)] at this
      linarith
    constructor
    · refine close _ fun ε hε δ hδ => ?_
      obtain ⟨d, hd, k⟩ := hr t ht.1.le ht.2 ε hε
      have hm : 0 < min d δ := lt_min hd hδ
      obtain ⟨q, q1, q2⟩ := exists_q (u := t) (v := min 1 (t + min d δ)) ht.1.le
        (lt_min ht.2 (by linarith)) (min_le_left _ _)
      have q3 : (q.1 : ℝ) < t + min d δ := lt_of_lt_of_le q2 (min_le_right _ _)
      have := min_le_left d δ
      have := min_le_right d δ
      refine ⟨q, ?_, k _ q1.le (by linarith) q.2.2⟩
      rw [abs_of_pos (by linarith)]; linarith
    · refine close _ fun ε hε δ hδ => ?_
      obtain ⟨d, hd, k⟩ := hl t ht.1 ht.2.le ε hε
      have hm : 0 < min d δ := lt_min hd hδ
      obtain ⟨q, q1, q2⟩ := exists_q (u := max 0 (t - min d δ)) (v := t) (le_max_left _ _)
        (max_lt ht.1 (by linarith)) ht.2.le
      have q3 : t - min d δ < (q.1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) q1
      have := min_le_left d δ
      have := min_le_right d δ
      refine ⟨q, ?_, k _ (by linarith) q2 q.2.1.le⟩
      rw [abs_of_neg (by linarith)]; linarith
  have E_val : ∀ t ∈ E F, lim F t = hh t := by
    rintro t ⟨ht, y, hy, -⟩
    rw [hy.lim_eq ht]
    exact (both t ht y hy).1
  have ev_ne : ∀ s t : I01, s.1 < t.1 → ev L s ≠ ev L t := by
    intro s t hst h
    obtain ⟨q, q1, q2⟩ := exists_q s.2.1 hst t.2.2.le
    have hq : (q.1 : ℝ) ∈ insert 1 L := Or.inr (hQ q)
    have := congrArg (fun χ : B L →+* ZMod 2 => χ (e L _ hq)) h
    simp [ev_apply, e, ind, q1, not_lt.2 q2.le] at this
  have comp_inj : ∀ χ ψ : B L →+* ZMod 2,
      χ.comp φ.symm.toRingHom = ψ.comp φ.symm.toRingHom → χ = ψ := by
    intro χ ψ h
    refine RingHom.ext fun z => ?_
    have := congrArg (fun θ : B L →+* ZMod 2 => θ (φ z)) h
    simpa using this
  have hgood : Good F := by
    constructor
    · set J : Set ℝ := {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ kk t ≠ hh t} with hJ
      have hJc : J.Countable := countable_jumps hr hl
      have hsub : Ioo a b \ J ⊆ E F := by
        rintro t ⟨⟨h1, h2⟩, htJ⟩
        have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans h1, h2.trans hb1⟩
        have hkh : kk t = hh t := by
          by_contra hne
          exact htJ ⟨ht, hne⟩
        have hlim : Lim F t (hh t) := by
          intro ε hε
          obtain ⟨d1, hd1, k1⟩ := hr t ht.1.le ht.2 ε hε
          obtain ⟨d2, hd2, k2⟩ := hl t ht.1 ht.2.le ε hε
          refine ⟨min d1 d2, lt_min hd1 hd2, fun q hq => ?_⟩
          obtain ⟨q1, q2⟩ := abs_sub_lt_iff.1 hq
          have := min_le_left d1 d2
          have := min_le_right d1 d2
          rcases le_or_gt t (q.1 : ℝ) with h | h
          · exact k1 _ h (by linarith) q.2.2
          · have := k2 (q.1 : ℝ) (by linarith) h q.2.1.le
            rwa [hkh] at this
        refine ⟨ht, hh t, hlim, fun heq => ?_⟩
        have htI : 0 ≤ t ∧ t < 1 := ⟨ht.1.le, ht.2⟩
        set χ : B L →+* ZMod 2 := (ev L ⟨t, htI⟩).comp φ.symm.toRingHom with hχ
        have hp : pos L χ = t := by
          rw [← heq, hh_eq t htI]
        have hχc : χ (φ c) = 1 := by
          have : χ (φ c) = c.1 ⟨t, htI⟩ := by
            show (φ.symm (φ c)).1 ⟨t, htI⟩ = _
            rw [φ.symm_apply_apply]
          rw [this]
          exact hcab _ h1.le h2
        obtain ⟨u, u1, u2⟩ := exists_q (u := a) (v := t) ha0.le h1 ht.2.le
        obtain ⟨v, v1, v2⟩ := exists_q (u := t) (v := b) ht.1.le h2 hb1.le
        have huL : (u.1 : ℝ) ∈ insert 1 L := Or.inr (hQ u)
        have hvL : (v.1 : ℝ) ∈ insert 1 L := Or.inr (hQ v)
        have hu0 : χ (e L _ huL) = 0 := by
          rcases zmod2_cases (χ (e L _ huL)) with h0 | h1'
          · exact h0
          · exact absurd (pos_le hL (χ := χ) ⟨huL, h1'⟩) (not_le.2 (hp.symm ▸ u2))
        have hv1 : χ (e L _ hvL) = 1 := (mem_U_of_pos_lt hvL (hp.symm ▸ v1)).2
        have hw : (e L _ huL + e L _ hvL) * φ c = 0 := by
          refine Subtype.ext (funext fun s => ?_)
          show (ind (u.1 : ℝ) s + ind (v.1 : ℝ) s) * (φ c).1 s = 0
          have huv : (u.1 : ℝ) < v.1 := u2.trans v1
          by_cases h3 : s.1 < (u.1 : ℝ)
          · have h4 : s.1 < (v.1 : ℝ) := h3.trans huv
            simp [ind, h3, h4, zmod2_add_self]
          · by_cases h4 : s.1 < (v.1 : ℝ)
            · rw [hφc s (le_trans u1.le (not_lt.1 h3)) (h4.trans v2), mul_zero]
            · simp [ind, h3, h4]
        have := congrArg χ hw
        rw [map_mul, map_add, map_zero, hu0, hv1, hχc, zero_add, one_mul] at this
        exact one_ne_zero this
      have hle : #(E F) ≤ 𝔠 := mk_real ▸ mk_set_le _
      refine le_antisymm hle ?_
      by_contra hlt
      rw [not_le] at hlt
      have h1 : #(Ioo a b) ≤ #(E F) + #J := by
        refine (mk_le_mk_of_subset (t := E F ∪ J) fun t ht => ?_).trans (mk_union_le _ _)
        by_cases htJ : t ∈ J
        · exact Or.inr htJ
        · exact Or.inl (hsub ⟨ht, htJ⟩)
      rw [mk_Ioo_real hqb1] at h1
      have h2 : #J < 𝔠 := lt_of_le_of_lt hJc.le_aleph0 aleph0_lt_continuum
      exact absurd (lt_of_le_of_lt h1 (add_lt_of_lt aleph0_le_continuum hlt h2)) (lt_irrefl _)
    · intro t1 h1 t2 h2 t3 h3 e12 e23
      have m : ∀ t ∈ E F, 0 ≤ t ∧ t < 1 := fun t ht => ⟨ht.1.1.le, ht.1.2⟩
      rw [E_val t1 h1, E_val t2 h2, hh_eq t1 (m t1 h1), hh_eq t2 (m t2 h2)] at e12
      rw [E_val t2 h2, E_val t3 h3, hh_eq t2 (m t2 h2), hh_eq t3 (m t3 h3)] at e23
      have inj : ∀ s t (hs : 0 ≤ s ∧ s < 1) (ht : 0 ≤ t ∧ t < 1),
          (ev L ⟨s, hs⟩).comp φ.symm.toRingHom = (ev L ⟨t, ht⟩).comp φ.symm.toRingHom →
          s = t := by
        intro s t hs ht h
        rcases lt_trichotomy s t with hlt | heq | hgt
        · exact absurd (comp_inj _ _ h) (ev_ne ⟨s, hs⟩ ⟨t, ht⟩ hlt)
        · exact heq
        · exact absurd (comp_inj _ _ h).symm (ev_ne ⟨t, ht⟩ ⟨s, hs⟩ hgt)
      rcases char_two hL e12 e23 with h | h | h
      · exact Or.inl (inj _ _ _ _ h)
      · exact Or.inr (Or.inl (inj _ _ _ _ h))
      · exact Or.inr (Or.inr (inj _ _ _ _ h))
  obtain ⟨x, hxL, hxE, hxn⟩ := hdiag F hgood
  have hx : x ∈ Ioo (0 : ℝ) 1 := hL hxL
  obtain ⟨-, y, hy, -⟩ := hxE
  obtain ⟨y1, y2⟩ := both x hx y hy
  rw [hy.lim_eq hx] at hxn
  have hxI : 0 ≤ x ∧ x < 1 := ⟨hx.1.le, hx.2⟩
  have hx01 : 0 < x ∧ x ≤ 1 := ⟨hx.1, hx.2.le⟩
  set χ1 : B L →+* ZMod 2 := (ev L ⟨x, hxI⟩).comp φ.symm.toRingHom with hχ1
  set χ2 : B L →+* ZMod 2 := (lv L x hx01.1 hx01.2).comp φ.symm.toRingHom with hχ2
  have p1 : pos L χ1 = y := by rw [y1, hh_eq x hxI]
  have p2 : pos L χ2 = y := by rw [y2, kk_eq x hx01]
  have heq : χ1 = χ2 := char_eq_of_notMem hL (p1.trans p2.symm) (p1.symm ▸ hxn)
  have h' := comp_inj _ _ heq
  have hxm : x ∈ insert 1 L := Or.inr hxL
  have := congrArg (fun θ : B L →+* ZMod 2 => θ (e L x hxm)) h'
  have l1 : lv L x hx01.1 hx01.2 (e L x hxm) = 1 := by
    refine lvFun_eq L hx01.1 hx01.2 ⟨1, one_pos, fun s _ h2 => ?_⟩
    show ind x s = 1
    simp [ind, h2]
  rw [l1] at this
  simp [ev_apply, e, ind] at this

end Rigid

open Rigid in
/-- There is an infinite atomless Boolean ring with no nontrivial automorphism. -/
theorem exists_rigid_atomless_booleanRing :
    ∃ (B : Type) (_ : BooleanRing B), Infinite B ∧
      (∀ x : B, x ≠ 0 → ∃ y : B, y ≠ 0 ∧ y ≠ x ∧ y * x = y) ∧
      (∀ e : B ≃+* B, ∀ x, e x = x) := by
  obtain ⟨L, hL, hQ, hdiag⟩ := exists_L
  refine ⟨Rigid.B L, inferInstance, ?_, ?_, fun φ => rigid hL hQ hdiag φ⟩
  · have hq : ∀ n : ℕ, ∃ q : Q01, (q.1 : ℝ) = 1 / ((n : ℝ) + 2) := by
      intro n
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      refine ⟨⟨1 / ((n : ℚ) + 2), ?_, ?_⟩, by push_cast; ring⟩
      · push_cast; exact h0
      · push_cast; exact h1
    choose q hq using hq
    refine Infinite.of_injective (fun n => e L (q n).1 (Or.inr (hQ (q n)))) fun n m h => ?_
    by_contra hne
    have key : ∀ i j : ℕ, ((q i).1 : ℝ) < (q j).1 →
        ind ((q i).1 : ℝ) ≠ ind ((q j).1 : ℝ) := by
      intro i j hij h'
      have := congrFun h' ⟨(q i).1, (q i).2.1.le, (q i).2.2⟩
      simp [ind, hij] at this
    have h' : ind ((q n).1 : ℝ) = ind ((q m).1 : ℝ) := congrArg Subtype.val h
    rcases lt_trichotomy ((q n).1 : ℝ) (q m).1 with hlt | heq | hgt
    · exact key _ _ hlt h'
    · rw [hq, hq] at heq
      apply hne
      have : (n : ℝ) + 2 = (m : ℝ) + 2 := by
        have := congrArg (fun z : ℝ => z⁻¹) heq
        simpa [one_div] using this
      exact_mod_cast add_right_cancel this
    · exact key _ _ hgt h'.symm
  · intro x hx
    obtain ⟨t, ht⟩ : ∃ t : I01, x.1 t = 1 := by
      by_contra h
      exact hx (Subtype.ext (funext fun t => (zmod2_cases (x.1 t)).resolve_right
        fun h1 => h ⟨t, h1⟩))
    obtain ⟨ε, hε, hrc⟩ := right_const L x t
    obtain ⟨u, u1, u2⟩ := exists_q (u := t.1) (v := min 1 (t.1 + ε)) t.2.1
      (lt_min t.2.2 (by linarith)) (min_le_left _ _)
    obtain ⟨v, v1, v2⟩ := exists_q (u := (u.1 : ℝ)) (v := min 1 (t.1 + ε)) u.2.1.le u2
      (min_le_left _ _)
    have huL : (u.1 : ℝ) ∈ insert 1 L := Or.inr (hQ u)
    have hvL : (v.1 : ℝ) ∈ insert 1 L := Or.inr (hQ v)
    have v3 : (v.1 : ℝ) < t.1 + ε := lt_of_lt_of_le v2 (min_le_right _ _)
    set y : Rigid.B L := e L _ huL + e L _ hvL with hy
    have yv : ∀ s : I01, y.1 s = ind (u.1 : ℝ) s + ind (v.1 : ℝ) s := fun _ => rfl
    refine ⟨y, ?_, ?_, ?_⟩
    · intro h0
      have h1 : y.1 ⟨u.1, u.2.1.le, u.2.2⟩ = 0 := by rw [h0]; rfl
      rw [yv] at h1
      simp [ind, v1] at h1
    · intro hxy
      have h1 : y.1 t = 1 := by rw [hxy]; exact ht
      have h2 : t.1 < (v.1 : ℝ) := u1.trans v1
      rw [yv] at h1
      simp [ind, u1, h2, zmod2_add_self] at h1
    · refine Subtype.ext (funext fun s => ?_)
      show y.1 s * x.1 s = y.1 s
      have huv : (u.1 : ℝ) < v.1 := v1
      by_cases h3 : s.1 < (u.1 : ℝ)
      · have h4 : s.1 < (v.1 : ℝ) := h3.trans huv
        have : y.1 s = 0 := by rw [yv]; simp [ind, h3, h4, zmod2_add_self]
        rw [this, zero_mul]
      · by_cases h4 : s.1 < (v.1 : ℝ)
        · have : x.1 s = 1 := (hrc s (le_trans u1.le (not_lt.1 h3)) (h4.trans v3)).trans ht
          rw [this, mul_one]
        · have : y.1 s = 0 := by rw [yv]; simp [ind, h3, h4]
          rw [this, zero_mul]

end ZeroDivDet
