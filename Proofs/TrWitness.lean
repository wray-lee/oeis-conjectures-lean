import Proofs.TrPIR
import Mathlib.Data.ZMod.Basic

/-!
# Minimal Non-PIR Witness `R8 = F_2[x, y] / (x, y)^2`

Constructs the commutative local ring `R8` of order 8, proves that it is not a
principal ideal ring, and proves `Nat.card (ProjLine R8) = 12` while
`(commGraph (Tri2 R8)).indepNum = cliqueCoverNum (commGraph (Tri2 R8)) = 13`.
-/

namespace TriCommGraph

/-- The 8-element commutative ring `F_2[x, y] / (x, y)^2`, represented as `c + a*x + b*y`. -/
@[ext]
structure R8 where
  c : ZMod 2
  x : ZMod 2
  y : ZMod 2
  deriving DecidableEq

namespace R8

instance : Fintype R8 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun r => (r.c, r.x, r.y)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

theorem card_eq_eight : Nat.card R8 = 8 := by
  rw [Nat.card_eq_fintype_card]
  have h : Fintype.card R8 = Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) := rfl
  simp [h]

instance : Zero R8 := ⟨⟨0, 0, 0⟩⟩
instance : One R8 := ⟨⟨1, 0, 0⟩⟩
instance : Add R8 := ⟨fun a b => ⟨a.c + b.c, a.x + b.x, a.y + b.y⟩⟩
instance : Neg R8 := ⟨fun a => ⟨-a.c, -a.x, -a.y⟩⟩
instance : Sub R8 := ⟨fun a b => ⟨a.c - b.c, a.x - b.x, a.y - b.y⟩⟩
instance : Mul R8 := ⟨fun a b => ⟨a.c * b.c, a.c * b.x + a.x * b.c, a.c * b.y + a.y * b.c⟩⟩

@[simp] lemma zero_c : (0 : R8).c = 0 := rfl
@[simp] lemma zero_x : (0 : R8).x = 0 := rfl
@[simp] lemma zero_y : (0 : R8).y = 0 := rfl
@[simp] lemma one_c : (1 : R8).c = 1 := rfl
@[simp] lemma one_x : (1 : R8).x = 0 := rfl
@[simp] lemma one_y : (1 : R8).y = 0 := rfl
@[simp] lemma add_c (a b : R8) : (a + b).c = a.c + b.c := rfl
@[simp] lemma add_x (a b : R8) : (a + b).x = a.x + b.x := rfl
@[simp] lemma add_y (a b : R8) : (a + b).y = a.y + b.y := rfl
@[simp] lemma neg_c (a : R8) : (-a).c = -a.c := rfl
@[simp] lemma neg_x (a : R8) : (-a).x = -a.x := rfl
@[simp] lemma neg_y (a : R8) : (-a).y = -a.y := rfl
@[simp] lemma sub_c (a b : R8) : (a - b).c = a.c - b.c := rfl
@[simp] lemma sub_x (a b : R8) : (a - b).x = a.x - b.x := rfl
@[simp] lemma sub_y (a b : R8) : (a - b).y = a.y - b.y := rfl
@[simp] lemma mul_c (a b : R8) : (a * b).c = a.c * b.c := rfl
@[simp] lemma mul_x (a b : R8) : (a * b).x = a.c * b.x + a.x * b.c := rfl
@[simp] lemma mul_y (a b : R8) : (a * b).y = a.c * b.y + a.y * b.c := rfl

instance : CommRing R8 where
  add_assoc a b d := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b d := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b d := by ext <;> simp <;> ring
  right_distrib a b d := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance : Nontrivial R8 :=
  ⟨⟨0, 1, fun h => by have := congrArg R8.c h; simp at this⟩⟩

lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isUnit_iff (a : R8) : IsUnit a ↔ a.c = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : u.1.c * u.2.c = 1 := congrArg R8.c u.val_inv
    rcases zmod2_eq_zero_or_one u.1.c with h0 | h1
    · rw [h0, zero_mul] at h; exact (zero_ne_one h).elim
    · exact h1
  · intro hc
    have hmul : a * a = 1 := by
      ext
      · simp [hc]
      · simp only [mul_x, one_x, hc, one_mul, mul_one]; exact CharTwo.add_self_eq_zero a.x
      · simp only [mul_y, one_y, hc, one_mul, mul_one]; exact CharTwo.add_self_eq_zero a.y
    exact ⟨⟨a, a, hmul, hmul⟩, rfl⟩

theorem mul_eq_zero_of_c_zero {a b : R8} (ha : a.c = 0) (hb : b.c = 0) : a * b = 0 := by
  ext <;> simp [ha, hb]

theorem unimodular_iff (a b : R8) :
    Ideal.span ({a, b} : Set R8) = ⊤ ↔ IsUnit a ∨ IsUnit b := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨hna, hnb⟩ := hnot
    have hac : a.c = 0 := (zmod2_eq_zero_or_one a.c).resolve_right (mt (isUnit_iff a).mpr hna)
    have hbc : b.c = 0 := (zmod2_eq_zero_or_one b.c).resolve_right (mt (isUnit_iff b).mpr hnb)
    have h1 : (1 : R8) ∈ Ideal.span ({a, b} : Set R8) := by rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨r, s, hrs⟩ := h1
    have hc := congrArg R8.c hrs
    simp [hac, hbc] at hc
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      exact ⟨(u⁻¹ : R8ˣ), 0, by simp⟩
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
      exact ⟨0, (u⁻¹ : R8ˣ), by simp⟩

/-- `R8` is not a principal ideal ring. -/
theorem not_isPrincipalIdealRing : ¬ IsPrincipalIdealRing R8 := by
  intro hpir
  let ex : R8 := ⟨0, 1, 0⟩
  let ey : R8 := ⟨0, 0, 1⟩
  let I : Ideal R8 := Ideal.span ({ex, ey} : Set R8)
  obtain ⟨d, hd⟩ := (hpir.principal I).principal
  have hd' : I = Ideal.span ({d} : Set R8) := hd
  have hx_mem : ex ∈ Ideal.span ({d} : Set R8) := by
    rw [← hd']; exact Ideal.subset_span (by simp)
  have hy_mem : ey ∈ Ideal.span ({d} : Set R8) := by
    rw [← hd']; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton] at hx_mem hy_mem
  obtain ⟨r₁, hr₁⟩ := hx_mem
  obtain ⟨r₂, hr₂⟩ := hy_mem
  have hd_mem : d ∈ I := by rw [hd']; exact Ideal.subset_span (Set.mem_singleton d)
  rw [Ideal.mem_span_pair] at hd_mem
  obtain ⟨p, q, hpq⟩ := hd_mem
  have hdc : d.c = 0 := by
    have := congrArg R8.c hpq
    simpa [ex, ey] using this.symm
  have h1x : d.x * r₁.c = 1 := by
    have := congrArg R8.x hr₁
    simpa [ex, hdc] using this.symm
  have h1y : d.y * r₁.c = 0 := by
    have := congrArg R8.y hr₁
    simpa [ex, hdc] using this.symm
  have h2y : d.y * r₂.c = 1 := by
    have := congrArg R8.y hr₂
    simpa [ey, hdc] using this.symm
  have hr1c : r₁.c = 1 := (zmod2_eq_zero_or_one r₁.c).resolve_left (fun h => by
    rw [h, mul_zero] at h1x; exact zero_ne_one h1x)
  have hdy : d.y = 0 := by simpa [hr1c] using h1y
  rw [hdy, zero_mul] at h2y
  exact zero_ne_one h2y

/-- `|ProjLine R8| = 12`. -/
theorem card_projLine : Nat.card (ProjLine R8) = 12 := by
  classical
  let NonUnit := { z : R8 // ¬ IsUnit z }
  let toF : ProjLine R8 → R8 ⊕ NonUnit := Quotient.lift
    (fun q =>
      if hx : IsUnit q.1.1 then Sum.inl (↑hx.unit⁻¹ * q.1.2)
      else
        have hy : IsUnit q.1.2 := ((unimodular_iff q.1.1 q.1.2).mp q.2).resolve_left hx
        Sum.inr ⟨↑hy.unit⁻¹ * q.1.1, fun h => hx (by
          have hmul : q.1.1 = hy.unit * (↑hy.unit⁻¹ * q.1.1) := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
          rw [hmul]; exact hy.unit.isUnit.mul h)⟩)
    (by
      rintro q₁ q₂ ⟨u, hux, huy⟩
      by_cases hx₁ : IsUnit q₁.1.1
      · have hx₂ : IsUnit q₂.1.1 := by rw [hux]; exact u.isUnit.mul hx₁
        simp only [hx₁, hx₂, ↓reduceDIte, Sum.inl.injEq]
        apply hx₁.unit.isUnit.mul_left_cancel
        apply u.isUnit.mul_left_cancel
        have h1 : (u : R8) * (hx₁.unit : R8) = hx₂.unit := by
          rw [IsUnit.unit_spec, IsUnit.unit_spec, hux]
        calc (u : R8) * ((hx₁.unit : R8) * (↑hx₁.unit⁻¹ * q₁.1.2))
            = (u : R8) * (((hx₁.unit : R8) * ↑hx₁.unit⁻¹) * q₁.1.2) := by ring
          _ = (u : R8) * q₁.1.2 := by rw [Units.mul_inv, one_mul]
          _ = q₂.1.2 := huy.symm
          _ = (hx₂.unit : R8) * (↑hx₂.unit⁻¹ * q₂.1.2) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = (u : R8) * ((hx₁.unit : R8) * (↑hx₂.unit⁻¹ * q₂.1.2)) := by
              rw [← h1, mul_assoc]
      · have hx₂ : ¬ IsUnit q₂.1.1 := by
          intro h; apply hx₁
          have : q₁.1.1 = ↑u⁻¹ * q₂.1.1 := by rw [hux, ← mul_assoc, Units.inv_mul, one_mul]
          rw [this]; exact u⁻¹.isUnit.mul h
        simp only [hx₁, hx₂, ↓reduceDIte, Sum.inr.injEq]
        apply Subtype.ext
        have hy₁ : IsUnit q₁.1.2 := ((unimodular_iff _ _).mp q₁.2).resolve_left hx₁
        have hy₂ : IsUnit q₂.1.2 := ((unimodular_iff _ _).mp q₂.2).resolve_left hx₂
        apply hy₁.unit.isUnit.mul_left_cancel
        apply u.isUnit.mul_left_cancel
        have h1 : (u : R8) * (hy₁.unit : R8) = hy₂.unit := by
          rw [IsUnit.unit_spec, IsUnit.unit_spec, huy]
        calc (u : R8) * ((hy₁.unit : R8) * (↑hy₁.unit⁻¹ * q₁.1.1))
            = (u : R8) * (((hy₁.unit : R8) * ↑hy₁.unit⁻¹) * q₁.1.1) := by ring
          _ = (u : R8) * q₁.1.1 := by rw [Units.mul_inv, one_mul]
          _ = q₂.1.1 := hux.symm
          _ = (hy₂.unit : R8) * (↑hy₂.unit⁻¹ * q₂.1.1) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = (u : R8) * ((hy₁.unit : R8) * (↑hy₂.unit⁻¹ * q₂.1.1)) := by
              rw [← h1, mul_assoc])
  let invF : R8 ⊕ NonUnit → ProjLine R8 := Sum.elim
    (fun t => Quotient.mk (projSetoid R8) ⟨(1, t), (unimodular_iff 1 t).mpr (Or.inl isUnit_one)⟩)
    (fun s => Quotient.mk (projSetoid R8) ⟨(s.1, 1),
      (unimodular_iff s.1 1).mpr (Or.inr isUnit_one)⟩)
  let e1 : ProjLine R8 ≃ R8 ⊕ NonUnit := {
    toFun := toF
    invFun := invF
    left_inv := fun q => Quotient.inductionOn q fun q => by
      by_cases hx : IsUnit q.1.1
      · have hto : toF (Quotient.mk (projSetoid R8) q) = Sum.inl (↑hx.unit⁻¹ * q.1.2) := by
          simp only [toF, Quotient.lift_mk, hx, ↓reduceDIte]
        rw [hto]; apply Quotient.sound
        refine ⟨hx.unit, ?_, ?_⟩
        · change q.1.1 = ↑hx.unit * 1; simp
        · change q.1.2 = ↑hx.unit * (↑hx.unit⁻¹ * q.1.2)
          rw [← mul_assoc, Units.mul_inv, one_mul]
      · have hy : IsUnit q.1.2 := ((unimodular_iff _ _).mp q.2).resolve_left hx
        have hto : toF (Quotient.mk (projSetoid R8) q) = Sum.inr ⟨↑hy.unit⁻¹ * q.1.1, by
            intro h; apply hx
            have hmul : q.1.1 = hy.unit * (↑hy.unit⁻¹ * q.1.1) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
            rw [hmul]; exact hy.unit.isUnit.mul h⟩ := by
          simp only [toF, Quotient.lift_mk, hx, ↓reduceDIte]
        rw [hto]; apply Quotient.sound
        refine ⟨hy.unit, ?_, ?_⟩
        · change q.1.1 = ↑hy.unit * (↑hy.unit⁻¹ * q.1.1)
          rw [← mul_assoc, Units.mul_inv, one_mul]
        · change q.1.2 = ↑hy.unit * 1; simp
    right_inv := fun x => by
      rcases x with t | ⟨s, hs⟩
      · simp [toF, invF, isUnit_one]
      · simp [toF, invF, hs]
  }
  let e2 : NonUnit ≃ ZMod 2 × ZMod 2 := {
    toFun := fun s => (s.1.x, s.1.y)
    invFun := fun t => ⟨⟨0, t.1, t.2⟩, by simp [isUnit_iff]⟩
    left_inv := fun s => by
      apply Subtype.ext
      have hc : s.1.c = 0 :=
        (zmod2_eq_zero_or_one s.1.c).resolve_right (mt (isUnit_iff s.1).mpr s.2)
      ext <;> simp [hc]
    right_inv := fun ⟨_, _⟩ => rfl
  }
  rw [Nat.card_congr e1, Nat.card_sum, card_eq_eight, Nat.card_congr e2,
    Nat.card_eq_fintype_card]
  simp

/-- Exact independence and clique cover numbers for `R8`: both equal 13, exceeding 12. -/
theorem indepNum_and_cliqueCoverNum :
    (commGraph (Tri2 R8)).indepNum = 13 ∧ cliqueCoverNum (commGraph (Tri2 R8)) = 13 := by
  classical
  have hlo : 13 ≤ (commGraph (Tri2 R8)).indepNum := by
    have h := card_projLine_add_one_le_indepNum_of_not_pir R8 not_isPrincipalIdealRing
    rw [card_projLine] at h
    exact h
  have hcov : HasCliqueCover (commGraph (Tri2 R8)) 13 := by
    have : Fintype (ProjLine R8) := Fintype.ofFinite (ProjLine R8)
    have hcard12 : Fintype.card (ProjLine R8) = 12 := by
      rw [← Nat.card_eq_fintype_card, card_projLine]
    let e : ProjLine R8 ≃ Fin 12 := (Fintype.equivFin (ProjLine R8)).trans (finCongr hcard12)
    let color : { m : Tri2 R8 // m ∉ Subring.center (Tri2 R8) } → Fin 13 := fun v =>
      if hu : Ideal.span ({v.1.a - v.1.c, v.1.b} : Set R8) = ⊤ then
        (e (Quotient.mk (projSetoid R8) ⟨(v.1.a - v.1.c, v.1.b), hu⟩)).castSucc
      else
        Fin.last 12
    refine ⟨color, fun i v hv w hw hvw => ⟨hvw, ?_⟩⟩
    rw [Tri2.comm_iff]
    by_cases huv : Ideal.span ({v.1.a - v.1.c, v.1.b} : Set R8) = ⊤
    · by_cases huw : Ideal.span ({w.1.a - w.1.c, w.1.b} : Set R8) = ⊤
      · have heq : color v = color w := hv.trans hw.symm
        simp only [color, huv, huw, ↓reduceDIte] at heq
        have heq' := Fin.castSucc_injective 12 heq
        have hq := e.injective heq'
        obtain ⟨u, hux, huy⟩ := Quotient.exact hq
        change w.1.a - w.1.c = u * (v.1.a - v.1.c) at hux
        change w.1.b = u * v.1.b at huy
        rw [hux, huy]; ring
      · exfalso
        have heq : color v = color w := hv.trans hw.symm
        simp only [color, huv, huw, ↓reduceDIte] at heq
        exact Fin.castSucc_ne_last _ heq
    · by_cases huw : Ideal.span ({w.1.a - w.1.c, w.1.b} : Set R8) = ⊤
      · exfalso
        have heq : color v = color w := hv.trans hw.symm
        simp only [color, huv, huw, ↓reduceDIte] at heq
        exact Fin.castSucc_ne_last _ heq.symm
      · rw [unimodular_iff, not_or] at huv huw
        have hv1 : (v.1.a - v.1.c).c = 0 :=
          (zmod2_eq_zero_or_one _).resolve_right (mt (isUnit_iff _).mpr huv.1)
        have hv2 : v.1.b.c = 0 :=
          (zmod2_eq_zero_or_one _).resolve_right (mt (isUnit_iff _).mpr huv.2)
        have hw1 : (w.1.a - w.1.c).c = 0 :=
          (zmod2_eq_zero_or_one _).resolve_right (mt (isUnit_iff _).mpr huw.1)
        have hw2 : w.1.b.c = 0 :=
          (zmod2_eq_zero_or_one _).resolve_right (mt (isUnit_iff _).mpr huw.2)
        rw [mul_eq_zero_of_c_zero hv1 hw2, mul_eq_zero_of_c_zero hw1 hv2]
  have hhi : cliqueCoverNum (commGraph (Tri2 R8)) ≤ 13 := cliqueCoverNum_le hcov
  have hmid := indepNum_le_cliqueCoverNum (commGraph (Tri2 R8))
  exact ⟨by omega, by omega⟩

end R8
end TriCommGraph
