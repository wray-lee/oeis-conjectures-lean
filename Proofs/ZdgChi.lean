import Proofs.ZdgPIR
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The chromatic number of the zero-divisor graph of `M₂(F)`

For a finite field `F` with `q` elements the chromatic number of the undirected zero-divisor graph
of `M₂(F)` is `q - 1 + k`, where `k` is the least integer with `q + 1 ≤ k.choose (k / 2)`. The
clique number is `q + 1`, so the graph is never weakly perfect.
-/

namespace ZdgChi

open Matrix Finset ZdgPIR
open scoped Classical

/-! ### Bollobás' two families theorem -/

theorem bollobas {α ι : Type*} [DecidableEq α] (s : Finset ι) (A B : ι → Finset α) :
    ∀ X : Finset α, (∀ i ∈ s, A i ⊆ X) → (∀ i ∈ s, B i ⊆ X) → (∀ i ∈ s, Disjoint (A i) (B i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) →
      ∑ i ∈ s, (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card ≤ 1 := by
  intro X
  induction hX : X.card using Nat.strong_induction_on generalizing X s B with
  | _ N IH =>
    intro hA hB d c
    by_cases triv : ∃ i ∈ s, A i = ∅ ∨ B i = ∅
    · obtain ⟨i, hi, e⟩ := triv
      have : s = {i} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
        by_contra ne
        rcases e with e | e
        · have := c i hi j hj (Ne.symm ne)
          simp [e] at this
        · have := c j hj i hi ne
          simp [e] at this
      rw [this, sum_singleton]
      rcases e with e | e <;> simp [e]
    rcases s.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
    · simp
    have pos : ∀ i ∈ s, 1 ≤ (A i).card ∧ 1 ≤ (B i).card := fun i hi =>
      ⟨card_pos.2 (nonempty_iff_ne_empty.2 fun e => triv ⟨i, hi, .inl e⟩),
        card_pos.2 (nonempty_iff_ne_empty.2 fun e => triv ⟨i, hi, .inr e⟩)⟩
    have N0 : 0 < N := by
      have := card_le_card (hA i0 hi0)
      have := (pos i0 hi0).1
      omega
    have each : ∀ x ∈ X, ∑ i ∈ s, (if x ∈ A i then 0
        else (1 : ℚ) / ((A i).card + ((B i).erase x).card).choose (A i).card) ≤ 1 := by
      intro x hx
      rw [sum_ite, sum_const_zero, zero_add]
      refine IH (N - 1) (by omega) (s.filter fun i => x ∉ A i) (fun i => (B i).erase x)
        (X.erase x) (by rw [card_erase_of_mem hx, hX]) ?_ ?_ ?_ ?_
      · intro i hi y hy
        obtain ⟨hi, n⟩ := mem_filter.1 hi
        exact mem_erase.2 ⟨fun e => n (e ▸ hy), hA i hi hy⟩
      · intro i hi
        exact erase_subset_erase _ (hB i (mem_filter.1 hi).1)
      · intro i hi
        exact (d i (mem_filter.1 hi).1).mono_right (erase_subset _ _)
      · intro i hi j hj ne
        obtain ⟨hi, n⟩ := mem_filter.1 hi
        obtain ⟨y, hy⟩ := c i hi j (mem_filter.1 hj).1 ne
        obtain ⟨ya, yb⟩ := mem_inter.1 hy
        exact ⟨y, mem_inter.2 ⟨ya, mem_erase.2 ⟨fun e => n (e ▸ ya), yb⟩⟩⟩
    have inner : ∀ i ∈ s, ∑ x ∈ X, (if x ∈ A i then 0
        else (1 : ℚ) / ((A i).card + ((B i).erase x).card).choose (A i).card)
        = N * (1 / ((A i).card + (B i).card).choose (A i).card) := by
      intro i hi
      obtain ⟨a1, b1⟩ := pos i hi
      set a := (A i).card with ha
      set b := (B i).card with hb
      have split : X = A i ∪ (B i ∪ (X \ (A i ∪ B i))) := by
        rw [← union_assoc, union_sdiff_of_subset (union_subset (hA i hi) (hB i hi))]
      have d1 : Disjoint (A i) (B i ∪ (X \ (A i ∪ B i))) :=
        disjoint_union_right.2 ⟨d i hi, disjoint_sdiff.mono_left subset_union_left⟩
      have d2 : Disjoint (B i) (X \ (A i ∪ B i)) := disjoint_sdiff.mono_left subset_union_right
      have rest : (X \ (A i ∪ B i)).card + a + b = N := by
        have := card_sdiff_add_card_eq_card (union_subset (hA i hi) (hB i hi))
        rw [card_union_of_disjoint (d i hi), hX, ← ha, ← hb] at this
        omega
      have sA : ∑ x ∈ A i, (if x ∈ A i then 0
          else (1 : ℚ) / (a + ((B i).erase x).card).choose a) = 0 :=
        sum_eq_zero fun x hx => if_pos hx
      have sB : ∑ x ∈ B i, (if x ∈ A i then 0
          else (1 : ℚ) / (a + ((B i).erase x).card).choose a)
          = b * (1 / (a + (b - 1)).choose a) := by
        rw [sum_congr rfl (g := fun _ => (1 : ℚ) / (a + (b - 1)).choose a), sum_const,
          nsmul_eq_mul, ← hb]
        intro x hx
        rw [if_neg (disjoint_right.1 (d i hi) hx), card_erase_of_mem hx, ← hb]
      have sC : ∑ x ∈ X \ (A i ∪ B i), (if x ∈ A i then 0
          else (1 : ℚ) / (a + ((B i).erase x).card).choose a)
          = (X \ (A i ∪ B i)).card * (1 / (a + b).choose a) := by
        rw [sum_congr rfl (g := fun _ => (1 : ℚ) / (a + b).choose a), sum_const, nsmul_eq_mul]
        intro x hx
        have := (mem_sdiff.1 hx).2
        rw [mem_union, not_or] at this
        rw [if_neg this.1, erase_eq_of_notMem this.2, ← hb]
      have key : (b : ℚ) * (1 / (a + (b - 1)).choose a) = (a + b) * (1 / (a + b).choose a) := by
        have e := Nat.choose_mul_succ_eq (a + (b - 1)) a
        rw [show a + (b - 1) + 1 = a + b by omega, show a + b - a = b by omega] at e
        have p1 : ((a + (b - 1)).choose a : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have p2 : ((a + b).choose a : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have e' : ((a + (b - 1)).choose a : ℚ) * (a + b) = (a + b).choose a * b := by
          exact_mod_cast e
        field_simp
        linear_combination -e'
      conv_lhs => rw [split]
      rw [sum_union d1, sum_union d2, sA, sB, sC, key, zero_add, ← rest]
      push_cast
      ring
    have total := sum_le_sum each
    rw [sum_comm, sum_congr rfl inner, ← mul_sum, sum_const, hX, nsmul_eq_mul, mul_one] at total
    have : (0 : ℚ) < N := by exact_mod_cast N0
    nlinarith

/-! ### The blow-up of the line digraph of the complete digraph with loops -/

/-- The least `k` with `n ≤ k.choose (k / 2)`. -/
def IsSperner (n k : ℕ) : Prop := n ≤ k.choose (k / 2)

theorem exists_sperner (n : ℕ) : ∃ k, IsSperner n k := by
  refine ⟨n + 1, ?_⟩
  have h := Nat.choose_le_middle 1 (n + 1)
  rw [Nat.choose_one_right] at h
  exact le_trans (Nat.le_succ n) h

noncomputable def sp (n : ℕ) : ℕ := Nat.find (exists_sperner n)

section Arcs

variable (P C : Type*)

/-- Vertices are arcs `(tail, head)` with a label; two are adjacent if they can be composed. -/
def arcs : SimpleGraph (P × P × C) where
  Adj x y := x ≠ y ∧ (y.2.1 = x.1 ∨ x.2.1 = y.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {P C} [Fintype P] [Fintype C]

theorem colorable_arcs : (arcs P C).Colorable (Fintype.card C + sp (Fintype.card P)) := by
  set k := sp (Fintype.card P) with hk
  have hs : Fintype.card P ≤ k.choose (k / 2) := Nat.find_spec (exists_sperner _)
  have : Nonempty (P ↪ (univ : Finset (Fin k)).powersetCard (k / 2)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact hs
  obtain ⟨S⟩ := this
  have pick : ∀ a b : P, a ≠ b → ∃ d, d ∈ (S a).1 ∧ d ∉ (S b).1 := by
    intro a b ne
    by_contra h
    push Not at h
    refine ne (S.injective (Subtype.ext (eq_of_subset_of_card_le h ?_)))
    rw [(mem_powersetCard.1 (S a).2).2, (mem_powersetCard.1 (S b).2).2]
  choose d d1 d2 using pick
  let col : P × P × C → C ⊕ Fin k := fun x =>
    if h : x.1 = x.2.1 then .inl x.2.2 else .inr (d x.1 x.2.1 h)
  have key : ∀ x y : P × P × C, x ≠ y → y.2.1 = x.1 → col x ≠ col y := by
    intro x y ne e
    by_cases hx : x.1 = x.2.1 <;> by_cases hy : y.1 = y.2.1
    · simp only [col, dif_pos hx, dif_pos hy, ne_eq, Sum.inl.injEq]
      intro c
      refine ne (Prod.ext (by rw [hy, e]) (Prod.ext ?_ c))
      rw [e, hx]
    · simp [col, hx, hy]
    · simp [col, hx, hy]
    · simp only [col, dif_neg hx, dif_neg hy, ne_eq, Sum.inr.injEq]
      intro c
      refine d2 y.1 y.2.1 hy ?_
      rw [← c, e]
      exact d1 x.1 x.2.1 hx
  have C0 : (arcs P C).Coloring (C ⊕ Fin k) := SimpleGraph.Coloring.mk col fun {x y} h => by
    rcases h.2 with e | e
    · exact key x y h.1 e
    · exact (key y x h.1.symm e).symm
  have := C0.colorable
  rwa [Fintype.card_sum, Fintype.card_fin] at this

theorem le_of_colorable_arcs [Nonempty C] (hP : 2 ≤ Fintype.card P) {K : ℕ}
    (h : (arcs P C).Colorable K) : Fintype.card C + sp (Fintype.card P) ≤ K := by
  obtain ⟨col⟩ := h
  set m := Fintype.card C with hm
  set Q : P → Finset (Fin K) := fun v => univ.image fun c : C => col (v, v, c) with hQ
  set A : P → Finset (Fin K) := fun v =>
    (univ.filter fun x : P × P × C => x.1 ≠ x.2.1 ∧ x.1 = v).image col with hA
  set B : P → Finset (Fin K) := fun v =>
    (univ.filter fun x : P × P × C => x.1 ≠ x.2.1 ∧ x.2.1 = v).image col with hB
  have Qc : ∀ v, (Q v).card = m := fun v => by
    rw [hQ, hm]
    refine card_image_of_injective _ fun a b e => ?_
    by_contra ne
    exact col.valid (⟨fun c => ne (by simpa using c), .inl rfl⟩ :
      (arcs P C).Adj (v, v, a) (v, v, b)) e
  have AB : ∀ v, Disjoint (A v) (B v) := fun v => by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨y, hy, e⟩ := mem_image.1 hz'
    obtain ⟨-, xl, xv⟩ := mem_filter.1 hx
    obtain ⟨-, -, yv⟩ := mem_filter.1 hy
    have ne : x ≠ y := fun c => xl (by rw [xv, c, yv])
    exact col.valid (⟨ne, .inl (yv.trans xv.symm)⟩ : (arcs P C).Adj x y) e.symm
  have free : ∀ v, A v ∪ B v ⊆ univ \ Q v := fun v z hz => by
    refine mem_sdiff.2 ⟨mem_univ _, fun c => ?_⟩
    obtain ⟨a, -, e⟩ := mem_image.1 c
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨-, xl, xv⟩ := mem_filter.1 hx
      have ne : x ≠ (v, v, a) := fun c => xl (by rw [c])
      exact col.valid (⟨ne, .inl xv.symm⟩ : (arcs P C).Adj x (v, v, a)) e.symm
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨-, xl, xv⟩ := mem_filter.1 hx
      have ne : x ≠ (v, v, a) := fun c => xl (by rw [c])
      exact col.valid (⟨ne, .inr xv⟩ : (arcs P C).Adj x (v, v, a)) e.symm
  have cross : ∀ u v : P, u ≠ v → (A u ∩ B v).Nonempty := fun u v ne => by
    obtain ⟨c⟩ := ‹Nonempty C›
    refine ⟨col (u, v, c), mem_inter.2 ⟨mem_image.2 ⟨(u, v, c), ?_, rfl⟩,
      mem_image.2 ⟨(u, v, c), ?_, rfl⟩⟩⟩ <;> exact mem_filter.2 ⟨mem_univ _, ne, rfl⟩
  have size : ∀ v, (A v).card + (B v).card ≤ K - m := fun v => by
    have := card_le_card (free v)
    rwa [card_union_of_disjoint (AB v), card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, Qc] at this
  have bol := bollobas (univ : Finset P) A B univ (fun _ _ => subset_univ _)
    (fun _ _ => subset_univ _) (fun v _ => AB v) fun u _ v _ ne => cross u v ne
  set M := (K - m).choose ((K - m) / 2) with hM
  have term : ∀ v, (1 : ℚ) / M ≤ 1 / ((A v).card + (B v).card).choose (A v).card := fun v => by
    have p : 0 < ((A v).card + (B v).card).choose (A v).card := Nat.choose_pos (by omega)
    have le : ((A v).card + (B v).card).choose (A v).card ≤ M :=
      (Nat.choose_le_choose _ (size v)).trans (Nat.choose_le_middle _ _)
    exact one_div_le_one_div_of_le (by exact_mod_cast p) (by exact_mod_cast le)
  have Mp : 0 < M := Nat.choose_pos (Nat.div_le_self _ _)
  have count : (Fintype.card P : ℚ) * (1 / M) ≤ 1 := by
    have := (sum_le_sum fun v (_ : v ∈ univ) => term v).trans bol
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have sper : IsSperner (Fintype.card P) (K - m) := by
    have Mq : (0 : ℚ) < M := by exact_mod_cast Mp
    rw [mul_one_div, div_le_one Mq] at count
    exact_mod_cast count
  have le : sp (Fintype.card P) ≤ K - m := Nat.find_min' _ sper
  have pos : 1 ≤ sp (Fintype.card P) := by
    refine Nat.one_le_iff_ne_zero.2 fun c => ?_
    have := Nat.find_spec (exists_sperner (Fintype.card P))
    rw [show Nat.find (exists_sperner (Fintype.card P)) = 0 from c] at this
    unfold IsSperner at this
    rw [Nat.zero_div, Nat.choose_zero_right] at this
    omega
  omega

end Arcs

/-! ### The matrices -/

section Field

variable {F : Type*} [Field F]

/-- A row vector orthogonal to `v`. -/
def perp (v : Fin 2 → F) : Fin 2 → F := ![-v 1, v 0]

theorem perp_ne {v : Fin 2 → F} (h : v ≠ 0) : perp v ≠ 0 := fun c => h (by
  have a := congrFun c 0
  have b := congrFun c 1
  simp [perp] at a b
  funext i
  fin_cases i <;> simp [a, b])

abbrev Pt (F : Type*) [Field F] := Projectivization F (Fin 2 → F)

theorem perp_dot (p r : Pt F) : perp p.rep ⬝ᵥ r.rep = 0 ↔ r = p := by
  have hp := p.rep_ne_zero
  have hr := r.rep_ne_zero
  have e : perp p.rep ⬝ᵥ r.rep = p.rep 0 * r.rep 1 - p.rep 1 * r.rep 0 := by
    simp [perp, dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · intro h
    rw [e, sub_eq_zero] at h
    have : ∃ a : F, a • p.rep = r.rep := by
      by_cases h0 : p.rep 0 = 0
      · have h1 : p.rep 1 ≠ 0 := fun c => hp (by
          funext i
          fin_cases i <;> simp [h0, c])
        have r0 : r.rep 0 = 0 := by
          rw [h0, zero_mul] at h
          exact (mul_eq_zero.1 h.symm).resolve_left h1
        refine ⟨r.rep 1 / p.rep 1, funext fun i => ?_⟩
        fin_cases i
        · simp [h0, r0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨r.rep 0 / p.rep 0, funext fun i => ?_⟩
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          rw [div_mul_eq_mul_div, div_eq_iff h0]
          linear_combination -h
    have := (Projectivization.mk_eq_mk_iff' F r.rep p.rep hr hp).2 this
    rwa [r.mk_rep, p.mk_rep] at this
  · rintro rfl
    rw [e]
    ring

/-- The matrix attached to an arc with a label. -/
noncomputable def mat (x : Pt F × Pt F × Fˣ) : Matrix (Fin 2) (Fin 2) F :=
  (x.2.2 : F) • vecMulVec x.2.1.rep (perp x.1.rep)

theorem mat_ne (x : Pt F × Pt F × Fˣ) : mat x ≠ 0 := by
  intro c
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.2.1.rep_ne_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (perp_ne x.1.rep_ne_zero)
  have := congrFun (congrFun c i) j
  simp only [mat, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.zero_apply,
    mul_eq_zero, Units.ne_zero, false_or] at this
  exact this.elim hi hj

theorem mat_mul (x y : Pt F × Pt F × Fˣ) : mat x * mat y = 0 ↔ y.2.1 = x.1 := by
  have e : mat x * mat y = ((x.2.2 : F) * y.2.2 * (perp x.1.rep ⬝ᵥ y.2.1.rep))
      • vecMulVec x.2.1.rep (perp y.1.rep) := by
    ext i j
    simp only [mat, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_two]
    ring
  have v : vecMulVec x.2.1.rep (perp y.1.rep) ≠ 0 := by
    have := mat_ne (y.1, x.2.1, (1 : Fˣ))
    simpa [mat] using this
  rw [e, smul_eq_zero, or_iff_left v, mul_eq_zero, or_iff_right (mul_ne_zero x.2.2.ne_zero
    y.2.2.ne_zero), perp_dot]

theorem mat_injective : Function.Injective (mat (F := F)) := by
  rintro ⟨t, h, c⟩ ⟨t', h', c'⟩ e
  have z : ∀ y, mat (t, h, c) * mat y = 0 ↔ mat (t', h', c') * mat y = 0 := fun y => by rw [e]
  have z' : ∀ y, mat y * mat (t, h, c) = 0 ↔ mat y * mat (t', h', c') = 0 := fun y => by rw [e]
  have et : t = t' := by
    have := (z (t, t, 1)).1 ((mat_mul _ _).2 rfl)
    exact (mat_mul _ _).1 this
  have eh : h = h' := by
    have := (z' (h, h, 1)).1 ((mat_mul _ _).2 rfl)
    exact ((mat_mul _ _).1 this).symm
  subst et eh
  have v : vecMulVec h.rep (perp t.rep) ≠ 0 := by
    have := mat_ne (t, h, (1 : Fˣ))
    simpa [mat] using this
  have : (c : F) = c' := smul_left_injective F v e
  rw [Units.ext this]

theorem mat_surjective (x : Matrix (Fin 2) (Fin 2) F) (hx : x ≠ 0) (d : x.det = 0) :
    ∃ y, mat y = x := by
  rw [det_fin_two, sub_eq_zero] at d
  obtain ⟨u, w, hu, hw, e⟩ : ∃ u w : Fin 2 → F, u ≠ 0 ∧ w ≠ 0 ∧ x = vecMulVec u w := by
    obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
      by_contra c
      push Not at c
      exact hx (Matrix.ext c)
    have rank : ∀ k l, x k l * x i j = x k j * x i l := by
      intro k l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one] <;>
        first
          | ring
          | linear_combination d
          | linear_combination -d
    refine ⟨fun k => x k j / x i j, x i, fun c => ?_, fun c => hij (congrFun c j), ?_⟩
    · have := congrFun c i
      simp [hij] at this
    · ext k l
      rw [vecMulVec_apply, div_mul_eq_mul_div, eq_div_iff hij]
      exact rank k l
  have hw' : perp w ≠ 0 := perp_ne hw
  set h := Projectivization.mk F u hu with hh
  set t := Projectivization.mk F (perp w) hw' with ht
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F u h.rep hu h.rep_ne_zero).1
    (by rw [h.mk_rep])
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' F (perp w) t.rep hw' t.rep_ne_zero).1
    (by rw [t.mk_rep])
  have a0 : a ≠ 0 := fun c => hu (by rw [← ha, c, zero_smul])
  have b0 : b ≠ 0 := fun c => hw' (by rw [← hb, c, zero_smul])
  have ew : w = (-b) • perp t.rep := by
    have c0 := congrFun hb 0
    have c1 := congrFun hb 1
    simp [perp] at c0 c1
    funext i
    fin_cases i
    · simp [perp]
      linear_combination -c1
    · simp [perp]
      linear_combination c0
  refine ⟨(t, h, Units.mk0 (a * -b) (mul_ne_zero a0 (neg_ne_zero.2 b0))), ?_⟩
  rw [e, mat]
  ext i j
  have i1 := congrFun ha i
  have j1 := congrFun ew j
  simp only [Pi.smul_apply, smul_eq_mul] at i1 j1
  simp only [Units.val_mk0, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [← i1, j1]
  ring

theorem isVertex_mat (x : Pt F × Pt F × Fˣ) : IsVertex (mat x) :=
  ⟨mat_ne x, mat (x.1, x.1, 1), mat_ne _, .inl ((mat_mul _ _).2 rfl)⟩

/-- The zero-divisor graph of `M₂(F)` is the graph of composable labelled arcs. -/
noncomputable def arcsIso [Fintype F] :
    arcs (Pt F) Fˣ ≃g zdg (Matrix (Fin 2) (Fin 2) F) where
  toEquiv := Equiv.ofBijective (fun x => ⟨mat x, isVertex_mat x⟩) (by
    refine ⟨fun x y e => mat_injective (congrArg Subtype.val e), fun ⟨x, hx, y, hy, z⟩ => ?_⟩
    have d : x.det = 0 := by
      by_contra c
      have u : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).2 (isUnit_iff_ne_zero.2 c)
      rcases z with z | z
      · exact hy (u.mul_right_eq_zero.1 z)
      · exact hy (u.mul_left_eq_zero.1 z)
    obtain ⟨a, ha⟩ := mat_surjective x hx d
    exact ⟨a, Subtype.ext ha⟩)
  map_rel_iff' := by
    intro x y
    change (_ ≠ _ ∧ (mat x * mat y = 0 ∨ mat y * mat x = 0)) ↔ _
    rw [mat_mul, mat_mul]
    refine and_congr (not_congr ?_) Iff.rfl
    exact ⟨fun e => mat_injective (congrArg Subtype.val e), fun e => by rw [e]⟩

variable [Fintype F]

noncomputable instance : Fintype (Pt F) := Fintype.ofFinite _

theorem card_pt : Fintype.card (Pt F) = Fintype.card F + 1 := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F)]

/-- The chromatic number of the zero-divisor graph of `M₂(F)`. -/
theorem chromaticNumber_zdg :
    (zdg (Matrix (Fin 2) (Fin 2) F)).chromaticNumber
      = (Fintype.card F - 1 + sp (Fintype.card F + 1) : ℕ) := by
  have q2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have cu : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have up := colorable_arcs (P := Pt F) (C := Fˣ)
  rw [cu, card_pt] at up
  refine le_antisymm (up.of_hom (arcsIso (F := F)).symm.toHom).chromaticNumber_le ?_
  refine le_iInf₂ fun K hK => ?_
  have := le_of_colorable_arcs (P := Pt F) (C := Fˣ) (by rw [card_pt]; omega)
    (hK.of_hom (arcsIso (F := F)).toHom)
  rw [cu, card_pt] at this
  exact_mod_cast this

/-- The zero-divisor graph of `M₂(F)` is never weakly perfect. -/
theorem cliqueNum_lt_chromaticNumber :
    ((zdg (Matrix (Fin 2) (Fin 2) F)).cliqueNum : ℕ∞)
      < (zdg (Matrix (Fin 2) (Fin 2) F)).chromaticNumber := by
  have q2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h : ZdgChain.Chain (0 : F) 1 (Fintype.card F) :=
    { one_le := le_rfl
      nonunit := fun x => by rw [isUnit_iff_ne_zero, not_not, zero_dvd_iff]
      pow := pow_one _
      ne := by simp
      card := by rw [pow_one, Nat.card_eq_fintype_card] }
  have w : (zdg (Matrix (Fin 2) (Fin 2) F)).cliqueNum = Fintype.card F + 1 := by
    have := ZdgChain.cliqueNum_matrix h
    rw [if_neg (by decide), show 2 * 1 - 1 = 1 by rfl, pow_one] at this
    exact this
  rw [w, chromaticNumber_zdg, Nat.cast_lt]
  have : 3 ≤ sp (Fintype.card F + 1) := by
    by_contra c
    have s := Nat.find_spec (exists_sperner (Fintype.card F + 1))
    have : sp (Fintype.card F + 1) ≤ 2 := by omega
    have mono : (sp (Fintype.card F + 1)).choose (sp (Fintype.card F + 1) / 2) ≤ 2 :=
      (Nat.choose_le_choose _ this).trans ((Nat.choose_le_middle _ 2).trans (by decide))
    have := le_trans s mono
    omega
  omega

end Field

end ZdgChi
