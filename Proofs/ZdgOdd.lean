import Proofs.ZdgEven
import Proofs.ZdgChi

/-!
# The chromatic number of `Γ(M₂(R))` for a chain ring of odd nilpotency index

Let `R` be a finite commutative chain ring with residue field of order `q` and nilpotency index
`2 * s + 1`, `s ≥ 1`. Then the undirected zero-divisor graph of `M₂(R)` has chromatic number
`q ^ (4 * s + 1) - 1 + sp (q + 1)`, where `sp n` is the least `k` with `n ≤ k.choose (k / 2)`, while
its clique number is `q ^ (4 * s + 1) + 1`.
-/

namespace ZdgOdd

open Matrix Finset ZdgChain ZdgPIR ZdgEven
open scoped Classical

universe u

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q s : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2)

/-! ### The residue field -/

abbrev Res (π : R) := R ⧸ Ideal.span {π}

noncomputable instance : Fintype (Res π) := Fintype.ofFinite _

noncomputable instance [(Ideal.span {π}).IsMaximal] : Field (Res π) := Ideal.Quotient.field _

noncomputable def red (π : R) : M₂ R →+* M₂ (Res π) := (Ideal.Quotient.mk (Ideal.span {π})).mapMatrix

noncomputable def sec (a : Res π) : R := Function.surjInv Ideal.Quotient.mk_surjective a

noncomputable def lift (M : M₂ (Res π)) : M₂ R := M.map sec

theorem mk_eq_zero (x : R) : Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mk_sec (a : Res π) : Ideal.Quotient.mk (Ideal.span {π}) (sec a) = a :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective a

theorem red_apply (x : M₂ R) (i j : Fin 2) :
    red π x i j = Ideal.Quotient.mk (Ideal.span {π}) (x i j) := rfl

theorem red_lift (M : M₂ (Res π)) : red π (lift M) = M := by
  ext i j
  exact mk_sec _

theorem red_eq_zero (x : M₂ R) : red π x = 0 ↔ ∀ i j, π ∣ x i j := by
  constructor
  · intro h i j
    exact (mk_eq_zero _).1 (congrFun (congrFun h i) j)
  · intro h
    ext i j
    exact (mk_eq_zero _).2 (h i j)

theorem red_smul (x : M₂ R) : red π (π • x) = 0 :=
  (red_eq_zero _).2 fun _ _ => dvd_mul_right _ _

theorem isField (h : Chain π t q) : IsField (Res π) := by
  have nt : Nontrivial (Res π) := by
    refine ⟨1, 0, fun c => ?_⟩
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {π})), mk_eq_zero] at c
    exact (h.nonunit π).2 dvd_rfl (isUnit_of_dvd_one c)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ux : IsUnit x := by
    by_contra c
    exact ha ((mk_eq_zero x).2 ((h.nonunit x).1 c))
  obtain ⟨y, hy⟩ := ux.exists_right_inv
  exact ⟨Ideal.Quotient.mk _ y, by rw [← map_mul, hy, map_one]⟩

theorem isMax (h : Chain π t q) : (Ideal.span {π}).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ (isField h)

theorem card_res (h : Chain π t q) : Fintype.card (Res π) = q := by
  have hq := h.two_le
  have ht := h.one_le
  have e := Submodule.card_eq_card_quotient_mul_card (Ideal.span {π})
  have cI : Nat.card (Ideal.span {π}) = q ^ (t - 1) := by
    rw [← h.card_dv_self, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    simp [dv, Ideal.mem_span_singleton]
  rw [h.card, cI, Nat.card_eq_fintype_card] at e
  have e' : q ^ (t - 1) * q = q ^ (t - 1) * Fintype.card (Res π) := by
    rw [← pow_succ, show t - 1 + 1 = t by omega]
    exact e
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) e').symm

/-! ### Levels -/

theorem dv_iff (a : ℕ) (x : R) : x ∈ dv (π ^ a) ↔ π ^ a ∣ x := by simp [dv]

noncomputable def box (π : R) (a : ℕ) : Finset (M₂ R) := boxM fun _ _ : Fin 2 => dv (π ^ a)

theorem mem_box {a : ℕ} {x : M₂ R} : x ∈ box π a ↔ Dv π a x := by
  simp only [box, ZdgChain.mem_boxM, dv_iff, Dv]

theorem card_box (h : Chain π t q) {a : ℕ} (ha : a ≤ t) : (box π a).card = q ^ (4 * (t - a)) := by
  rw [box, ZdgChain.card_boxM, h.card_dv ha, ← pow_add, ← pow_add]
  congr 1
  omega

theorem Dv.smul_rep {a : ℕ} {x : M₂ R} (hx : Dv π a x) : ∃ y : M₂ R, x = π ^ a • y := by
  choose y hy using hx
  exact ⟨Matrix.of y, Matrix.ext hy⟩

theorem dv_smul (a : ℕ) (y : M₂ R) : Dv π a (π ^ a • y) := fun _ _ => dvd_mul_right _ _

theorem smul_zero_iff (h : Chain π t q) {a : ℕ} (ha : a ≤ t) (x : M₂ R) :
    π ^ a • x = 0 ↔ Dv π (t - a) x := by
  constructor
  · intro z i j
    exact (h.pow_mul_eq_zero ha _).1 (congrFun (congrFun z i) j)
  · intro z
    ext i j
    exact (h.pow_mul_eq_zero ha _).2 (z i j)

theorem mul_smul_smul (a b : ℕ) (x y : M₂ R) :
    (π ^ a • x) * (π ^ b • y) = π ^ (a + b) • (x * y) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

/-- Two elements of level `s` are orthogonal iff their reductions are. -/
theorem mul_level (h : Chain π (2 * s + 1) q) (x y : M₂ R) :
    (π ^ s • x) * (π ^ s • y) = 0 ↔ red π x * red π y = 0 := by
  rw [mul_smul_smul, smul_zero_iff h (by omega), show 2 * s + 1 - (s + s) = 1 by omega, ← map_mul,
    red_eq_zero]
  simp only [Dv, pow_one]

theorem mul_high (h : Chain π t q) {a b : ℕ} {x y : M₂ R} (hx : Dv π a x) (hy : Dv π b y)
    (hab : t ≤ a + b) : x * y = 0 := by
  obtain ⟨x', rfl⟩ := Dv.smul_rep hx
  obtain ⟨y', rfl⟩ := Dv.smul_rep hy
  rw [mul_smul_smul, show π ^ (a + b) = 0 by
    rw [show a + b = t + (a + b - t) by omega, pow_add, h.pow, zero_mul], zero_smul]

theorem red_level (h : Chain π t q) {a : ℕ} (ha : a < t) {x y : M₂ R} (e : π ^ a • x = π ^ a • y) :
    red π x = red π y := by
  have z : π ^ a • (x - y) = 0 := by rw [smul_sub, e, sub_self]
  rw [smul_zero_iff h ha.le] at z
  rw [← sub_eq_zero, ← map_sub, red_eq_zero]
  exact fun i j => (dvd_pow_self π (by omega : t - a ≠ 0)).trans (z i j)

/-- The leading term and the tail of an element are determined. -/
theorem lift_inj (h : Chain π t q) {a : ℕ} (ha : a < t) {M M' : M₂ (Res π)} {v v' : M₂ R}
    (hv : Dv π (a + 1) v) (hv' : Dv π (a + 1) v') (e : π ^ a • lift M + v = π ^ a • lift M' + v') :
    M = M' ∧ v = v' := by
  obtain ⟨w, rfl⟩ := Dv.smul_rep hv
  obtain ⟨w', rfl⟩ := Dv.smul_rep hv'
  have e1 : π ^ a • (lift M + π • w) = π ^ a • (lift M' + π • w') := by
    simpa only [smul_add, smul_smul, ← pow_succ] using e
  have := red_level h ha e1
  simp only [map_add, red_smul, add_zero, red_lift] at this
  subst this
  exact ⟨rfl, add_left_cancel e⟩

theorem not_dv_succ (h : Chain π t q) {a : ℕ} (ha : a < t) {y : M₂ R} (hy : red π y ≠ 0) :
    ¬Dv π (a + 1) (π ^ a • y) := by
  intro d
  obtain ⟨w, e⟩ := Dv.smul_rep d
  rw [pow_succ, mul_smul] at e
  exact hy ((red_level h ha e).trans (red_smul _))

theorem isVertex_of (h : Chain π t q) (ht : 2 ≤ t) {x : M₂ R} (x0 : x ≠ 0) (hx : Dv π 1 x) :
    ZdgPIR.IsVertex x := by
  have := h.nontrivial
  refine ⟨x0, π ^ (t - 1) • (1 : M₂ R), fun c => h.ne ?_,
    .inl (mul_high h hx (dv_smul _ _) (by omega))⟩
  simpa using congrFun (congrFun c 0) 0

/-! ### Nonadjacency of the lower levels -/

theorem prim_absurd {X : M₂ R} (hX : ∃ i j, IsUnit (X i j)) (h : Chain π t q)
    (d : ∀ i j, π ∣ X i j) : False := by
  obtain ⟨i, j, u⟩ := hX
  exact (h.nonunit _).2 (d i j) u

/-- `v(det Y) = 1`: no primitive `X` satisfies `X * Y ≡ 0` or `Y * X ≡ 0` modulo `π²`. -/
theorem det_one (h : Chain π t q) (ht : 2 ≤ t) {X Y : M₂ R} (hX : ∃ i j, IsUnit (X i j))
    (d1 : π ∣ Y.det) (d2 : ¬π ^ 2 ∣ Y.det) (z : Dv π 2 (X * Y) ∨ Dv π 2 (Y * X)) : False := by
  obtain ⟨c, hc⟩ := d1
  have uc : IsUnit c := by
    by_contra nu
    obtain ⟨e, he⟩ := (h.nonunit c).1 nu
    exact d2 ⟨e, by rw [hc, he, sq, mul_assoc]⟩
  obtain ⟨ci, hci⟩ := uc.exists_right_inv
  have key : Dv π 2 (Y.det • X) := by
    intro i j
    rcases z with z | z
    · have e : X * Y * Y.adjugate = Y.det • X := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      rw [← e, Matrix.mul_apply]
      exact dvd_sum fun k _ => (z i k).mul_right _
    · have e : Y.adjugate * (Y * X) = Y.det • X := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [← e, Matrix.mul_apply]
      exact dvd_sum fun k _ => (z k j).mul_left _
  refine prim_absurd hX h fun i j => ?_
  obtain ⟨e, he⟩ := key i j
  rw [Matrix.smul_apply, smul_eq_mul, hc] at he
  have z0 : π ^ 1 * (c * X i j - π * e) = 0 := by
    rw [pow_one]
    linear_combination he
  have := (h.pow_mul_eq_zero (by omega) _).1 z0
  have d3 := dvd_add ((dvd_pow_self π (by omega : t - 1 ≠ 0)).trans this) (dvd_mul_right π e)
  rw [sub_add_cancel] at d3
  have := d3.mul_left ci
  rwa [← mul_assoc, mul_comm ci, hci, one_mul] at this

def Good (π : R) (s : ℕ) (y : M₂ R) : Prop := ∃ Y, y = π ^ s • Y ∧ π ∣ Y.det ∧ ¬π ^ 2 ∣ Y.det

theorem safe_good (h : Chain π (2 * s + 1) q) {v : ℕ} (hv : v < s) {X y : M₂ R}
    (hX : ∃ i j, IsUnit (X i j)) (hy : Good π s y) : (π ^ v • X) * y ≠ 0 ∧ y * (π ^ v • X) ≠ 0 := by
  obtain ⟨Y, rfl, d1, d2⟩ := hy
  have low : ∀ Z : M₂ R, π ^ (v + s) • Z = 0 → Dv π 2 Z := by
    intro Z z i j
    rw [smul_zero_iff h (by omega)] at z
    exact (pow_dvd_pow π (by omega)).trans (z i j)
  constructor <;> intro z
  · rw [mul_smul_smul] at z
    exact det_one h (by omega) hX d1 d2 (.inl (low _ z))
  · rw [mul_smul_smul, add_comm] at z
    exact det_one h (by omega) hX d1 d2 (.inr (low _ z))

theorem safe_unit (h : Chain π (2 * s + 1) q) {v : ℕ} (hv : v < s) {X M : M₂ R}
    (hX : ∃ i j, IsUnit (X i j)) (hM : IsUnit M) :
    (π ^ v • X) * (π ^ (s + 1) • M) ≠ 0 ∧ (π ^ (s + 1) • M) * (π ^ v • X) ≠ 0 := by
  have low : ∀ Z : M₂ R, π ^ (v + (s + 1)) • Z = 0 → red π Z = 0 := by
    intro Z z
    rw [smul_zero_iff h (by omega)] at z
    exact (red_eq_zero _).2 fun i j =>
      (dvd_pow_self π (by omega : 2 * s + 1 - (v + (s + 1)) ≠ 0)).trans (z i j)
  have uM : IsUnit (red π M) := hM.map _
  have nX : red π X ≠ 0 := fun c => prim_absurd hX h ((red_eq_zero _).1 c)
  constructor <;> intro z
  · rw [mul_smul_smul] at z
    have := low _ z
    rw [map_mul] at this
    exact nX (uM.mul_left_eq_zero.1 this)
  · rw [mul_smul_smul, add_comm] at z
    have := low _ z
    rw [map_mul] at this
    exact nX (uM.mul_right_eq_zero.1 this)

/-! ### The count -/

theorem count_low {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (P : ℕ → ℕ)
    (hP : ∀ v < s, P v ≤ q ^ (2 * s + 1 - 2 * v) + q ^ (2 * s - 2 * v)) :
    ∑ v ∈ range s, ((q ^ (2 * s + 1 - 2 * v) - q ^ (2 * s - 2 * v)) * q ^ (4 * v) + ZdgEven.sp (P v))
      ≤ (q - 1) * (q - 1) * q ^ (4 * s - 1) + (q ^ 2 - 1) * (q ^ 2 - q) * q ^ (4 * (s - 1)) := by
  have q2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have q4 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  rcases eq_or_lt_of_le hs with rfl | s2
  · have hP0 := hP 0 (by omega)
    simp only [sum_range_one, mul_one, mul_zero, Nat.sub_zero, pow_zero, Nat.sub_self] at hP0 ⊢
    norm_num only at hP0 ⊢
    rcases eq_or_lt_of_le hq with rfl | q3
    · have : ZdgEven.sp (P 0) ≤ 6 := ZdgEven.sp_le_of (le_trans hP0 (by decide))
      norm_num
      omega
    · have a := (ZdgEven.sp_le_self (P 0)).trans hP0
      have b : q ^ 3 - q ^ 2 + (q ^ 3 + q ^ 2) = 2 * q ^ 3 := by
        have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have c : 2 * 2 ≤ (q - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      have d := Nat.mul_le_mul_right (q ^ 3) c
      omega
  set Q := ∑ v ∈ range s, q ^ (2 * v) with hQ
  have geo : ∀ k, 3 * ∑ v ∈ range k, q ^ (2 * v) ≤ q ^ (2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k IH =>
      rw [sum_range_succ, mul_add, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      have := Nat.mul_le_mul_left (q ^ (2 * k)) q4
      omega
  have flip : ∑ v ∈ range s, q ^ (2 * s - 2 * v) = q ^ 2 * Q := by
    rw [hQ, mul_sum, ← sum_range_reflect (fun v => q ^ 2 * q ^ (2 * v)) s]
    refine sum_congr rfl fun v hv => ?_
    have := mem_range.1 hv
    rw [← pow_add]
    congr 1
    omega
  have term : ∀ v ∈ range s,
      (q ^ (2 * s + 1 - 2 * v) - q ^ (2 * s - 2 * v)) * q ^ (4 * v) + ZdgEven.sp (P v)
        ≤ (q - 1) * q ^ (2 * s) * q ^ (2 * v) + (q + 1) * q ^ (2 * s - 2 * v) := by
    intro v hv
    have hv := mem_range.1 hv
    have e : q ^ (2 * s + 1 - 2 * v) = q * q ^ (2 * s - 2 * v) := by
      rw [← pow_succ']
      congr 1
      omega
    refine Nat.add_le_add (le_of_eq ?_) ((ZdgEven.sp_le_self _).trans ((hP v hv).trans_eq ?_))
    · rw [e, show q * q ^ (2 * s - 2 * v) - q ^ (2 * s - 2 * v) = (q - 1) * q ^ (2 * s - 2 * v) by
        rw [Nat.sub_mul, one_mul], mul_assoc, mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    · rw [e, add_mul, one_mul]
  have sum := (sum_le_sum term).trans_eq
    (show _ = (q - 1) * q ^ (2 * s) * Q + (q + 1) * (q ^ 2 * Q) by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, flip, ← hQ])
  refine sum.trans ?_
  set Z := q ^ (4 * s - 2) with hZ
  have X : q ^ (4 * s - 1) = q * Z := by
    rw [hZ, ← pow_succ']
    congr 1
    omega
  have A : 3 * (q ^ (2 * s) * Q) ≤ q ^ 2 * Z := by
    have e : q ^ 2 * Z = q ^ (2 * s) * q ^ (2 * s) := by
      rw [hZ, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e, mul_left_comm]
    exact Nat.mul_le_mul_left _ (geo s)
  have B : 3 * (q ^ 2 * Q) ≤ Z := by
    have a : q ^ 2 * q ^ (2 * s) ≤ Z := by
      rw [hZ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ (geo s)).trans a
  have gl : q ^ 4 ≤ 3 * ((q ^ 2 - 1) * (q ^ 2 - q)) := by
    have a : 3 * q ^ 2 ≤ 4 * (q ^ 2 - 1) := by omega
    have b : q ^ 2 ≤ 2 * (q ^ 2 - q) := by
      have := Nat.mul_le_mul_right q hq
      rw [← sq] at this
      omega
    have c := Nat.mul_le_mul a b
    have e : 3 * q ^ 2 * q ^ 2 = 3 * q ^ 4 := by ring
    have f : 4 * (q ^ 2 - 1) * (2 * (q ^ 2 - q)) = 8 * ((q ^ 2 - 1) * (q ^ 2 - q)) := by ring
    omega
  have C : q ^ 2 * Z ≤ 3 * ((q ^ 2 - 1) * (q ^ 2 - q) * q ^ (4 * (s - 1))) := by
    rw [show q ^ 2 * Z = q ^ 4 * q ^ (4 * (s - 1)) by
      rw [hZ, ← pow_add, ← pow_add]; congr 1; omega, ← mul_assoc]
    exact Nat.mul_le_mul_right _ gl
  rw [X]
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have A' := Nat.mul_le_mul_left (p + 1) A
  have B' := Nat.mul_le_mul_left (p + 3) B
  rw [show p + 2 - 1 = p + 1 by omega]
  rw [show p + 2 + 1 = p + 3 by omega]
  have key : (p + 1) * ((p + 2) ^ 2 * Z) + (p + 3) * Z
      ≤ 3 * ((p + 1) * (p + 1) * ((p + 2) * Z)) + (p + 2) ^ 2 * Z := by
    have : (p + 1) * (p + 2) ^ 2 + (p + 3)
        ≤ 3 * ((p + 1) * (p + 1) * (p + 2)) + (p + 2) ^ 2 := by
      ring_nf
      omega
    have := Nat.mul_le_mul_right Z this
    ring_nf at this ⊢
    exact this
  have e1 : 3 * ((p + 1) * (p + 2) ^ (2 * s) * Q) = (p + 1) * (3 * ((p + 2) ^ (2 * s) * Q)) := by
    ring
  have e2 : 3 * ((p + 3) * ((p + 2) ^ 2 * Q)) = (p + 3) * (3 * ((p + 2) ^ 2 * Q)) := by ring
  omega

/-! ### Choosing the colours -/

theorem exists_prefix {α : Type*} [Fintype α] (G : α → Prop) {m L : ℕ}
    (hm : m ≤ (univ.filter G).card) (hL : Fintype.card α ≤ L) :
    ∃ f : α → Fin L, Function.Injective f ∧ ∀ x, (f x).1 < m → G x := by
  have cg : Fintype.card {x // G x} = (univ.filter G).card := Fintype.card_subtype G
  have cn := Fintype.card_subtype_compl G
  have le := Fintype.card_subtype_le G
  set e1 := Fintype.equivFin {x // G x}
  set e2 := Fintype.equivFin {x // ¬G x}
  set g : α → Fin (Fintype.card {x // G x} + Fintype.card {x // ¬G x}) := fun x =>
    finSumFinEquiv (Sum.map e1 e2 ((Equiv.sumCompl G).symm x)) with hg
  have gi : Function.Injective g := finSumFinEquiv.injective.comp
    ((Sum.map_injective.2 ⟨e1.injective, e2.injective⟩).comp (Equiv.sumCompl G).symm.injective)
  have size : Fintype.card {x // G x} + Fintype.card {x // ¬G x} ≤ L := by omega
  refine ⟨fun x => Fin.castLE size (g x), (Fin.castLE_injective size).comp gi, fun x hx => ?_⟩
  by_contra nG
  change (g x).1 < m at hx
  simp only [hg, Equiv.sumCompl_symm_apply_of_neg nG, Sum.map_inr, finSumFinEquiv_apply_right,
    Fin.val_natAdd] at hx
  omega

section
variable (π s)
variable [(Ideal.span {π}).IsMaximal]

/-- The elements of level `s` which are loops at the point `p`. -/
noncomputable def loopsAt (p : ZdgChi.Pt (Res π)) : Finset (M₂ R) :=
  univ.filter fun x => ∃ Y μ, x = π ^ s • Y ∧ red π Y = ZdgChi.mat (p, p, μ)

end

section
variable [(Ideal.span {π}).IsMaximal]

theorem mem_loopsAt {p : ZdgChi.Pt (Res π)} {x : M₂ R} :
    x ∈ loopsAt π s p ↔ ∃ Y μ, x = π ^ s • Y ∧ red π Y = ZdgChi.mat (p, p, μ) := by
  simp [loopsAt]

theorem card_unitsRes (h : Chain π t q) : Fintype.card (Res π)ˣ = q - 1 := by
  rw [Fintype.card_units, card_res h]

theorem card_loopsAt_le (h : Chain π (2 * s + 1) q) (p : ZdgChi.Pt (Res π)) :
    (loopsAt π s p).card ≤ (q - 1) * q ^ (4 * s) := by
  have sub : loopsAt π s p ⊆ (univ ×ˢ box π (s + 1)).image fun z : (Res π)ˣ × M₂ R =>
      π ^ s • lift (ZdgChi.mat (p, p, z.1)) + z.2 := by
    intro x hx
    obtain ⟨Y, μ, rfl, e⟩ := mem_loopsAt.1 hx
    have d : Dv π 1 (Y - lift (ZdgChi.mat (p, p, μ))) := by
      intro i j
      rw [pow_one]
      refine (red_eq_zero _).1 ?_ i j
      rw [map_sub, red_lift, e, sub_self]
    obtain ⟨W, hW⟩ := Dv.smul_rep d
    rw [pow_one] at hW
    refine mem_image.2 ⟨(μ, π ^ (s + 1) • W), mem_product.2 ⟨mem_univ _, mem_box.2 (dv_smul _ _)⟩, ?_⟩
    rw [pow_succ, mul_smul, ← smul_add, ← hW, add_sub_cancel]
  refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
  rw [card_product, card_univ, card_unitsRes h, card_box h (by omega),
    show 2 * s + 1 - (s + 1) = s by omega]

theorem card_good (h : Chain π (2 * s + 1) q) (hs : 1 ≤ s) (p : ZdgChi.Pt (Res π)) :
    (q - 1) * (q - 1) * q ^ (4 * s - 1)
      ≤ (univ.filter fun x : loopsAt π s p => Good π s x.1).card := by
  set M : (Res π)ˣ → M₂ (Res π) := fun μ => ZdgChi.mat (p, p, μ) with hM
  have det0 : ∀ μ, (M μ).det = 0 := by
    intro μ
    by_contra c
    have u : IsUnit (M μ) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 c)
    have sq0 : M μ * M μ = 0 := (ZdgChi.mat_mul _ _).2 rfl
    exact ZdgChi.mat_ne (p, p, μ) (u.mul_right_eq_zero.1 sq0)
  set cof : (Res π)ˣ → Fin 2 × Fin 2 → Res π := fun μ k =>
    !![M μ 1 1, -M μ 1 0; -M μ 0 1, M μ 0 0] k.1 k.2 with hcof
  have nz : ∀ μ, ∃ k, cof μ k ≠ 0 := by
    intro μ
    by_contra c
    push Not at c
    refine ZdgChi.mat_ne (p, p, μ) (Matrix.ext fun i j => ?_)
    have a := c (1, 1)
    have b := c (1, 0)
    have c' := c (0, 1)
    have d := c (0, 0)
    simp [hcof] at a b c' d
    change M μ i j = 0
    fin_cases i <;> fin_cases j <;> assumption
  choose k0 hk0 using nz
  have other : ∀ μ, Fintype.card {k : Fin 2 × Fin 2 // k ≠ k0 μ} = 3 := by
    intro μ
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rfl
  set ε : ∀ μ, Fin 3 ≃ {k : Fin 2 × Fin 2 // k ≠ k0 μ} := fun μ =>
    (Fintype.equivFinOfCardEq (other μ)).symm
  have dπ : ∀ μ, π ∣ (lift (M μ)).det := by
    intro μ
    rw [← mk_eq_zero, RingHom.map_det]
    change (red π (lift (M μ))).det = 0
    rw [red_lift, det0]
  choose d0 hd0 using dπ
  have solve : ∀ (μ : (Res π)ˣ) (v : Res π) (r : Fin 3 → Res π), ∃ C : Fin 2 × Fin 2 → Res π,
      (∀ i, C (ε μ i).1 = r i) ∧
        Ideal.Quotient.mk (Ideal.span {π}) (d0 μ) + ∑ k, cof μ k * C k = v := by
    intro μ v r
    set C0 : Fin 2 × Fin 2 → Res π := fun k =>
      if hk : k = k0 μ then 0 else r ((ε μ).symm ⟨k, hk⟩) with hC0
    set c := (cof μ (k0 μ))⁻¹ *
      (v - Ideal.Quotient.mk (Ideal.span {π}) (d0 μ) - ∑ k, cof μ k * C0 k) with hc
    refine ⟨C0 + Pi.single (k0 μ) c, fun i => ?_, ?_⟩
    · have ne := (ε μ i).2
      rw [Pi.add_apply, Pi.single_eq_of_ne ne, add_zero, hC0]
      simp only [dif_neg ne, Subtype.coe_eta, Equiv.symm_apply_apply]
    · have e : ∑ k, cof μ k * (C0 + Pi.single (k0 μ) c : Fin 2 × Fin 2 → Res π) k
          = ∑ k, cof μ k * C0 k + cof μ (k0 μ) * c := by
        simp only [Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, if_true]
      rw [e, hc, mul_inv_cancel_left₀ (hk0 μ)]
      ring
  choose C hC1 hC2 using solve
  set Cm : (Res π)ˣ → Res π → (Fin 3 → Res π) → M₂ (Res π) := fun μ v r =>
    Matrix.of fun i j => C μ v r (i, j) with hCm
  set f : (Res π)ˣ × (Res π)ˣ × (Fin 3 → Res π) × box π (s + 2) → M₂ R := fun z =>
    π ^ s • lift (M z.1) + (π ^ (s + 1) • lift (Cm z.1 z.2.1 z.2.2.1) + z.2.2.2.1) with hf
  have fmem : ∀ z, f z ∈ loopsAt π s p ∧ Good π s (f z) := by
    rintro ⟨μ, v, r, w, hw⟩
    obtain ⟨W, rfl⟩ := Dv.smul_rep (mem_box.1 hw)
    set N := lift (Cm μ v r) with hN
    set Y := lift (M μ) + π • (N + π • W) with hY
    have e : f (μ, v, r, ⟨π ^ (s + 2) • W, hw⟩) = π ^ s • Y := by
      simp only [hf, ← hN]
      rw [hY, smul_add, smul_smul, ← pow_succ, smul_add (π ^ (s + 1)), smul_smul, ← pow_succ]
    rw [e]
    have rY : red π Y = M μ := by rw [hY, map_add, red_smul, add_zero, red_lift]
    refine ⟨mem_loopsAt.2 ⟨Y, μ, rfl, rY⟩, Y, rfl, ?_⟩
    set A := lift (M μ) with hA
    set B := N + π • W with hB
    set c1 := d0 μ + (A 1 1 * B 0 0 - A 1 0 * B 0 1 - A 0 1 * B 1 0 + A 0 0 * B 1 1) with hc1
    have hdet : Y.det = π * (c1 + π * B.det) := by
      have dA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = π * d0 μ := by rw [← Matrix.det_fin_two, hd0]
      rw [show Y = A + π • B from hY, hc1, Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination dA
    have rA : ∀ i j, Ideal.Quotient.mk (Ideal.span {π}) (A i j) = M μ i j := fun i j => by
      rw [← red_apply, hA, red_lift]
    have rB : ∀ i j, Ideal.Quotient.mk (Ideal.span {π}) (B i j) = C μ v r (i, j) := fun i j => by
      have e1 : red π B = Cm μ v r := by rw [hB, map_add, red_smul, add_zero, hN, red_lift]
      rw [← red_apply, e1]
      rfl
    have r1 : Ideal.Quotient.mk (Ideal.span {π}) (c1 + π * B.det) = v := by
      have p0 : Ideal.Quotient.mk (Ideal.span {π}) π = 0 := (mk_eq_zero π).2 dvd_rfl
      have := hC2 μ v r
      rw [Fintype.sum_prod_type] at this
      simp only [Fin.sum_univ_two, hcof, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this
      rw [map_add, map_mul, p0, zero_mul, add_zero, hc1]
      simp only [map_add, map_sub, map_mul, rA, rB]
      linear_combination this
    refine ⟨hdet ▸ dvd_mul_right _ _, fun d2 => ?_⟩
    have uc : IsUnit (c1 + π * B.det) := by
      by_contra nu
      have := (mk_eq_zero _).2 ((h.nonunit _).1 nu)
      rw [r1] at this
      exact v.ne_zero this
    rw [hdet, sq] at d2
    obtain ⟨g, hg⟩ := d2
    have z0 : π ^ 1 * (c1 + π * B.det - π * g) = 0 := by
      rw [pow_one]
      linear_combination hg
    have := (h.pow_mul_eq_zero (by omega) _).1 z0
    have d3 := dvd_add ((dvd_pow_self π (by omega : 2 * s + 1 - 1 ≠ 0)).trans this)
      (dvd_mul_right π g)
    rw [sub_add_cancel] at d3
    exact (h.nonunit _).2 d3 uc
  have finj : Function.Injective f := by
    rintro ⟨μ, v, r, w, hw⟩ ⟨μ', v', r', w', hw'⟩ e
    have hi : ∀ (N : M₂ (Res π)) (w : M₂ R), w ∈ box π (s + 2) →
        Dv π (s + 1) (π ^ (s + 1) • lift N + w) := fun N w hw i j =>
      dvd_add (dvd_mul_right _ _) ((pow_dvd_pow π (by omega)).trans (mem_box.1 hw i j))
    obtain ⟨e1, e2⟩ := lift_inj h (by omega) (hi _ _ hw) (hi _ _ hw') e
    have eμ : μ = μ' := by
      have := ZdgChi.mat_injective e1
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2
    subst eμ
    obtain ⟨e3, e4⟩ := lift_inj h (a := s + 1) (by omega) (mem_box.1 hw) (mem_box.1 hw') e2
    have eC : C μ v r = C μ v' r' := by
      funext k
      exact congrFun (congrFun e3 k.1) k.2
    have ev : v = v' := Units.ext (by rw [← hC2 μ v r, ← hC2 μ v' r', eC])
    have er : r = r' := by
      funext i
      rw [← hC1 μ v r i, ← hC1 μ v' r' i, eC]
    subst ev er e4
    rfl
  have := card_le_card_of_injOn (fun z => (⟨f z, (fmem z).1⟩ : loopsAt π s p))
    (s := univ) (t := univ.filter fun x : loopsAt π s p => Good π s x.1)
    (fun z _ => mem_filter.2 ⟨mem_univ _, (fmem z).2⟩)
    (fun a _ b _ e => finj (congrArg Subtype.val e))
  refine le_trans (le_of_eq ?_) this
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    card_box h (by omega), card_unitsRes h, Fintype.card_fun, Fintype.card_fin, card_res h,
    show 4 * s - 1 = 3 + 4 * (2 * s + 1 - (s + 2)) by omega, pow_add]
  ring

end

/-- The matrices `π ^ (s + 1) • g` with `g` invertible. -/
noncomputable def unitsAt (π : R) (s : ℕ) : Finset (M₂ R) :=
  (box π (s + 1)).filter fun y => ∃ M : M₂ R, IsUnit M ∧ y = π ^ (s + 1) • M

theorem card_unitsAt (h : Chain π (2 * s + 1) q) (hs : 1 ≤ s) :
    (q ^ 2 - 1) * (q ^ 2 - q) * q ^ (4 * (s - 1)) ≤ (unitsAt π s).card := by
  have := isMax h
  set f : GL (Fin 2) (Res π) × box π (s + 2) → M₂ R := fun z =>
    π ^ (s + 1) • lift (z.1 : M₂ (Res π)) + z.2.1 with hf
  have fmem : ∀ z, f z ∈ unitsAt π s := by
    rintro ⟨g, w, hw⟩
    obtain ⟨W, rfl⟩ := Dv.smul_rep (mem_box.1 hw)
    set M := lift (g : M₂ (Res π)) + π • W with hM
    have eM : f (g, ⟨π ^ (s + 2) • W, hw⟩) = π ^ (s + 1) • M := by
      simp only [hf]
      rw [hM, smul_add, smul_smul, ← pow_succ]
    have uM : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det]
      by_contra nu
      have d0 := (mk_eq_zero (π := π) _).2 ((h.nonunit _).1 nu)
      rw [RingHom.map_det] at d0
      change (red π M).det = 0 at d0
      rw [hM, map_add, red_smul, add_zero, red_lift] at d0
      exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero d0
    rw [eM]
    exact mem_filter.2 ⟨mem_box.2 (dv_smul _ _), M, uM, rfl⟩
  have finj : Function.Injective f := by
    rintro ⟨g, w, hw⟩ ⟨g', w', hw'⟩ e
    obtain ⟨e1, e2⟩ := lift_inj h (a := s + 1) (by omega) (mem_box.1 hw) (mem_box.1 hw') e
    have := Units.ext e1
    subst this e2
    rfl
  have := card_le_card_of_injOn f (s := univ) (fun z _ => fmem z) finj.injOn
  rw [card_univ, Fintype.card_prod, Fintype.card_coe, card_box h (by omega),
    ← Nat.card_eq_fintype_card, Matrix.card_GL_field, Fin.prod_univ_two] at this
  rw [show s - 1 = 2 * s + 1 - (s + 2) by omega]
  simpa [card_res h] using this

/-! ### The upper bound -/

theorem exists_colouring (h : Chain π (2 * s + 1) q) :
    ∃ col : M₂ R → (box π (s + 1) ⊕ Fin ((q - 1) * q ^ (4 * s))) ⊕ Fin (ZdgEven.sp (q + 1)),
      (∀ x y, x ≠ y → x * y = 0 → col x ≠ col y) ∧ ∀ x w, col x = .inr w → x * x ≠ 0 := by
  have := isMax h
  have hq := h.two_le
  have cP : Fintype.card (ZdgChi.Pt (Res π)) = q + 1 := by rw [ZdgChi.card_pt, card_res h]
  set S := ZdgEven.sp (q + 1) with hS
  have S0 : 0 < S := by
    refine Nat.pos_of_ne_zero fun c => ?_
    have := Nat.find_spec (ZdgEven.exists_sperner (q + 1))
    change q + 1 ≤ S.choose (S / 2) at this
    rw [c] at this
    simp at this
    omega
  obtain ⟨d, hd⟩ : ∃ d : ∀ a b : ZdgChi.Pt (Res π), a ≠ b → Fin S,
      ∀ a b c (h₁ : a ≠ b) (h₂ : b ≠ c), d a b h₁ ≠ d b c h₂ := by
    have := ZdgEven.exists_arc_colour (ZdgChi.Pt (Res π))
    rwa [cP] at this
  set L := (q - 1) * q ^ (4 * s) with hL
  set m0 := if s = 0 then 0 else (q - 1) * (q - 1) * q ^ (4 * s - 1) with hm0
  have m0L : m0 ≤ L := by
    rw [hm0, hL]
    split_ifs with c
    · exact Nat.zero_le _
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [show q ^ (4 * s) = q * q ^ (4 * s - 1) by rw [← pow_succ']; congr 1; omega]
    exact Nat.mul_le_mul_right _ (by omega)
  have em : ∀ p : ZdgChi.Pt (Res π), ∃ f : loopsAt π s p → Fin L, Function.Injective f ∧
      ∀ x, (f x).1 < m0 → Good π s x.1 := fun p =>
    exists_prefix _ (show m0 ≤ _ by
      rw [hm0]
      split_ifs with c
      · exact Nat.zero_le _
      · exact card_good h (by omega) p) (by rw [Fintype.card_coe]; exact card_loopsAt_le h p)
  choose em em_inj em_good using em
  set N : ℕ → ℕ := fun v => (q ^ (2 * s + 1 - 2 * v) - q ^ (2 * s + 1 - 2 * v - 1)) * q ^ (4 * v)
    + ZdgEven.sp (pts π (2 * s + 1 - 2 * v)).card with hN
  have total : ∑ v ∈ range s, N v ≤ m0 + (unitsAt π s).card := by
    rcases Nat.eq_zero_or_pos s with s0 | hs
    · rw [show range s = ∅ by rw [s0, range_zero], sum_empty]
      exact Nat.zero_le _
    rw [hm0, if_neg (by omega : s ≠ 0)]
    refine le_trans ?_ (Nat.add_le_add_left (card_unitsAt h hs) _)
    have := count_low hq hs (fun v => (pts π (2 * s + 1 - 2 * v)).card) fun v hv => by
      have := card_pts h (n := 2 * s + 1 - 2 * v) (by omega) (by omega)
      rwa [show 2 * s + 1 - 2 * v - 1 = 2 * s - 2 * v by omega] at this
    refine le_trans (le_of_eq (sum_congr rfl fun v hv => ?_)) this
    have := mem_range.1 hv
    simp only [hN]
    rw [show 2 * s + 1 - 2 * v - 1 = 2 * s - 2 * v by omega]
  have Npos : ∀ v < s, 0 < N v := by
    intro v hv
    have a : q ^ (2 * s + 1 - 2 * v - 1) < q ^ (2 * s + 1 - 2 * v) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have b : 0 < q ^ (4 * v) := Nat.pow_pos (by omega)
    have := Nat.mul_pos (Nat.sub_pos_of_lt a) b
    simp only [hN]
    omega
  have lv : ∀ v : Fin s, ∃ col : M₂ R → Fin (N v), ∀ x y, Dv π v x →
      ¬Dv π (v + 1) x → Dv π v y → ¬Dv π (v + 1) y → x ≠ y → x * y = 0 → col x ≠ col y :=
    fun v => level_colour h (by omega) le_rfl (Npos v v.2)
  choose col hcol using lv
  have card : Fintype.card (Σ v : Fin s, Fin (N v)) ≤ Fintype.card (Fin m0 ⊕ unitsAt π s) := by
    rw [Fintype.card_sigma, Fintype.card_sum, Fintype.card_coe]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range N]
    exact total
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  let Ξ := box π (s + 1) ⊕ Fin L ⊕ Fin S
  let pool : Fin m0 ⊕ unitsAt π s → Ξ := Sum.elim (fun i => .inr (.inl (Fin.castLE m0L i)))
    (fun y => .inl ⟨y.1, (mem_filter.1 y.2).1⟩)
  have pool_inj : Function.Injective pool := by
    rintro (a | a) (b | b) e
    · have := Fin.castLE_injective m0L (Sum.inl.inj (Sum.inr.inj e))
      rw [this]
    · exact absurd e (by simp [pool, Ξ])
    · exact absurd e (by simp [pool, Ξ])
    · have := congrArg Subtype.val (Sum.inl.inj e)
      exact congrArg _ (Subtype.ext this)
  -- level `s`
  have rep : ∀ x : M₂ R, Dv π s x → ¬Dv π (s + 1) x → ∃ Y, x = π ^ s • Y ∧ red π Y ≠ 0 := by
    intro x hx nx
    obtain ⟨Y, rfl⟩ := Dv.smul_rep hx
    refine ⟨Y, rfl, fun c => nx fun i j => ?_⟩
    rw [pow_succ]
    exact mul_dvd_mul_left _ ((red_eq_zero _).1 c i j)
  choose Y hY hY0 using rep
  have rank : ∀ (x : M₂ R) (a : Dv π s x) (b : ¬Dv π (s + 1) x), (red π (Y x a b)).det = 0 →
      ∃ z, ZdgChi.mat z = red π (Y x a b) := fun x a b e =>
    ZdgChi.mat_surjective _ (hY0 x a b) e
  choose z hz using rank
  have inL : ∀ x a b e, (z x a b e).1 = (z x a b e).2.1 → x ∈ loopsAt π s (z x a b e).1 := by
    intro x a b e c
    refine mem_loopsAt.2 ⟨Y x a b, (z x a b e).2.2, hY x a b, ?_⟩
    rw [← hz x a b e]
    congr 1
    exact Prod.ext rfl (Prod.ext c.symm rfl)
  let mid : ∀ x : M₂ R, Dv π s x → ¬Dv π (s + 1) x → Ξ := fun x a b =>
    if e : (red π (Y x a b)).det = 0 then
      if c : (z x a b e).1 = (z x a b e).2.1 then .inr (.inl (em _ ⟨x, inL x a b e c⟩))
      else .inr (.inr (d _ _ c))
    else .inr (.inr ⟨0, S0⟩)
  have mid_inr : ∀ x a b, ∃ w, mid x a b = .inr w := by
    intro x a b
    simp only [mid]
    split_ifs <;> exact ⟨_, rfl⟩
  -- levels below `s`
  set lvl : M₂ R → ℕ := fun x => Nat.findGreatest (fun v => Dv π v x) s with hlvl
  have spec : ∀ x, ¬Dv π s x → lvl x < s ∧ Dv π (lvl x) x ∧ ¬Dv π (lvl x + 1) x := by
    intro x hx
    have d0 : Dv π 0 x := fun i j => by simp
    have dl : Dv π (lvl x) x := Nat.findGreatest_spec (P := fun v => Dv π v x) (Nat.zero_le s) d0
    have lt : lvl x < s := by
      refine lt_of_le_of_ne (Nat.findGreatest_le _) fun e => hx ?_
      rw [← e]
      exact dl
    exact ⟨lt, dl, Nat.findGreatest_is_greatest (P := fun v => Dv π v x) (Nat.lt_succ_self _) lt⟩
  let low : ∀ x : M₂ R, ¬Dv π s x → Fin m0 ⊕ unitsAt π s := fun x hx =>
    f ⟨⟨lvl x, (spec x hx).1⟩, col _ x⟩
  let c : M₂ R → Ξ := fun x =>
    if a : Dv π (s + 1) x then .inl ⟨x, mem_box.2 a⟩
    else if b : Dv π s x then mid x b a else pool (low x b)
  have ch : ∀ x (a : Dv π (s + 1) x), c x = .inl ⟨x, mem_box.2 a⟩ := fun x a => dif_pos a
  have cm : ∀ x (a : ¬Dv π (s + 1) x) (b : Dv π s x), c x = mid x b a := fun x a b => by
    simp only [c, dif_neg a, dif_pos b]
  have cl : ∀ x (b : ¬Dv π s x), c x = pool (low x b) := fun x b => by
    have a : ¬Dv π (s + 1) x := fun a => b fun i j => (pow_dvd_pow π (Nat.le_succ s)).trans (a i j)
    simp only [c, dif_neg a, dif_neg b]
  have prim : ∀ x, ¬Dv π s x → ∃ X : M₂ R, x = π ^ lvl x • X ∧ ∃ i j, IsUnit (X i j) := by
    intro x hx
    obtain ⟨-, dl, nl⟩ := spec x hx
    obtain ⟨X, eX, u⟩ := exists_prim h dl nl
    exact ⟨X, Matrix.ext eX, u⟩
  -- high against low
  have hl : ∀ x y, Dv π (s + 1) x → ¬Dv π s y → x * y = 0 ∨ y * x = 0 → c x ≠ c y := by
    intro x y a b adj e
    rw [ch x a, cl y b] at e
    obtain ⟨X, eX, u⟩ := prim y b
    rcases el : low y b with i | w
    · rw [el] at e
      simp [pool, Ξ] at e
    · rw [el] at e
      have e : x = w.1 := congrArg Subtype.val (Sum.inl.inj e)
      obtain ⟨-, M, uM, eM⟩ := mem_filter.1 w.2
      have := safe_unit h (spec y b).1 u uM
      rw [← eX, ← eM, ← e] at this
      rcases adj with k | k
      · exact this.2 k
      · exact this.1 k
  have ml : ∀ x y, Dv π s x → ¬Dv π (s + 1) x → ¬Dv π s y → x * y = 0 ∨ y * x = 0 →
      c x ≠ c y := by
    intro x y xs xn b adj e
    rw [cm x xn xs, cl y b] at e
    obtain ⟨X, eX, u⟩ := prim y b
    rcases el : low y b with i | w
    · rw [el] at e
      have ii : (Fin.castLE m0L i).1 < m0 := i.2
      simp only [pool, Sum.elim_inl, mid] at e
      split_ifs at e with e0 c0
      · have e' := Sum.inl.inj (Sum.inr.inj e)
        have g := em_good _ ⟨x, inL x xs xn e0 c0⟩ (e' ▸ ii)
        have := safe_good h (spec y b).1 u g
        rw [← eX] at this
        rcases adj with k | k
        · exact this.2 k
        · exact this.1 k
      · exact absurd e (by simp [Ξ])
      · exact absurd e (by simp [Ξ])
    · rw [el] at e
      obtain ⟨t, ht⟩ := mid_inr x xs xn
      rw [ht] at e
      exact absurd e (by simp [pool, Ξ])
  have mm : ∀ x y, Dv π s x → ¬Dv π (s + 1) x → Dv π s y → ¬Dv π (s + 1) y → x ≠ y →
      x * y = 0 → c x ≠ c y := by
    intro x y xs xn ys yn ne k e
    rw [cm x xn xs, cm y yn ys] at e
    have k' : red π (Y x xs xn) * red π (Y y ys yn) = 0 := by
      rw [← mul_level h, ← hY x xs xn, ← hY y ys yn]
      exact k
    have dx : (red π (Y x xs xn)).det = 0 := by
      by_contra nz
      have u : IsUnit (red π (Y x xs xn)) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 nz)
      exact hY0 y ys yn (u.mul_right_eq_zero.1 k')
    have dy : (red π (Y y ys yn)).det = 0 := by
      by_contra nz
      have u : IsUnit (red π (Y y ys yn)) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 nz)
      exact hY0 x xs xn (u.mul_left_eq_zero.1 k')
    have link : (z y ys yn dy).2.1 = (z x xs xn dx).1 := by
      rw [← ZdgChi.mat_mul, hz, hz]
      exact k'
    simp only [mid, dif_pos dx, dif_pos dy] at e
    by_cases cx : (z x xs xn dx).1 = (z x xs xn dx).2.1 <;>
      by_cases cy : (z y ys yn dy).1 = (z y ys yn dy).2.1
    · rw [dif_pos cx, dif_pos cy] at e
      have e := Sum.inl.inj (Sum.inr.inj e)
      have pp : (z x xs xn dx).1 = (z y ys yn dy).1 := by rw [cy, link]
      have gen : ∀ (p p' : ZdgChi.Pt (Res π)) (hx : x ∈ loopsAt π s p) (hy : y ∈ loopsAt π s p'),
          p = p' → em p ⟨x, hx⟩ = em p' ⟨y, hy⟩ → False := by
        intro p p' hx hy ep ee
        subst ep
        exact ne (congrArg Subtype.val (em_inj p ee))
      exact gen _ _ _ _ pp e
    · rw [dif_pos cx, dif_neg cy] at e
      exact absurd e (by simp [Ξ])
    · rw [dif_neg cx, dif_pos cy] at e
      exact absurd e (by simp [Ξ])
    · rw [dif_neg cx, dif_neg cy] at e
      have e := Sum.inr.inj (Sum.inr.inj e)
      have ne1 : (z y ys yn dy).2.1 ≠ (z x xs xn dx).2.1 := link ▸ cx
      refine hd (z y ys yn dy).1 (z y ys yn dy).2.1 (z x xs xn dx).2.1 cy ne1 ?_
      rw [← e]
      congr 1
      exact link.symm
  have ll : ∀ x y, ¬Dv π s x → ¬Dv π s y → x ≠ y → x * y = 0 → c x ≠ c y := by
    intro x y a b ne k e
    rw [cl x a, cl y b] at e
    have e := f.injective (pool_inj e)
    obtain ⟨-, dx, nx⟩ := spec x a
    obtain ⟨-, dy, ny⟩ := spec y b
    have key : ∀ (i j : Fin s) (hi : lvl x = i) (hj : lvl y = j),
        (⟨i, col i x⟩ : Σ v : Fin s, Fin (N v)) = ⟨j, col j y⟩ → False := by
      intro i j hi hj k'
      obtain ⟨k1, k2⟩ := Sigma.mk.inj_iff.1 k'
      subst k1
      exact hcol i x y (hi ▸ dx) (hi ▸ nx) (hj ▸ dy) (hj ▸ ny) ne k (eq_of_heq k2)
    exact key _ _ rfl rfl e
  have proper : ∀ x y : M₂ R, x ≠ y → x * y = 0 → c x ≠ c y := by
    intro x y ne k
    have hh : ∀ x y : M₂ R, Dv π (s + 1) x → Dv π s y → ¬Dv π (s + 1) y → c x ≠ c y := by
      intro x y a b n e
      obtain ⟨w, hw⟩ := mid_inr y b n
      rw [ch x a, cm y n b, hw] at e
      exact absurd e (by simp [Ξ])
    by_cases ax : Dv π (s + 1) x <;> by_cases ay : Dv π (s + 1) y
    · intro e
      rw [ch x ax, ch y ay] at e
      exact ne (congrArg Subtype.val (Sum.inl.inj e))
    · by_cases b : Dv π s y
      · exact hh x y ax b ay
      · exact hl x y ax b (.inl k)
    · by_cases b : Dv π s x
      · exact (hh y x ay b ax).symm
      · exact (hl y x ay b (.inr k)).symm
    · by_cases bx : Dv π s x <;> by_cases by' : Dv π s y
      · exact mm x y bx ax by' ay ne k
      · exact ml x y bx ax by' (.inl k)
      · exact (ml y x by' ay bx (.inr k)).symm
      · exact ll x y bx by' ne k
  refine ⟨fun x => (Equiv.sumAssoc _ _ _).symm (c x),
    fun x y ne k e => proper x y ne k ((Equiv.sumAssoc _ _ _).symm.injective e), fun x w e k => ?_⟩
  have e : c x = .inr (.inr w) := by simpa using congrArg (Equiv.sumAssoc _ _ _) e
  by_cases a : Dv π (s + 1) x
  · rw [ch x a] at e
    exact absurd e (by simp [Ξ])
  by_cases b : Dv π s x
  · rw [cm x a b] at e
    have k' : red π (Y x b a) * red π (Y x b a) = 0 := by
      rw [← mul_level h, ← hY x b a]
      exact k
    have dx : (red π (Y x b a)).det = 0 := by
      by_contra nz
      have u : IsUnit (red π (Y x b a)) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 nz)
      exact hY0 x b a (u.mul_right_eq_zero.1 k')
    simp only [mid, dif_pos dx] at e
    have loop : (z x b a dx).1 = (z x b a dx).2.1 := by
      have : ZdgChi.mat (z x b a dx) * ZdgChi.mat (z x b a dx) = 0 := by
        rw [hz]
        exact k'
      exact ((ZdgChi.mat_mul _ _).1 this).symm
    rw [dif_pos loop] at e
    exact absurd e (by simp [Ξ])
  · rw [cl x b] at e
    rcases el : low x b with i | u <;> rw [el] at e <;> simp [pool, Ξ] at e

theorem colorable_chain (h : Chain π (2 * s + 1) q) :
    (zdg (M₂ R)).Colorable (q ^ (4 * s + 1) - 1 + ZdgEven.sp (q + 1)) := by
  obtain ⟨c, proper, -⟩ := exists_colouring h
  have hq := h.two_le
  have nz : ∀ x : {x : M₂ R // ZdgPIR.IsVertex x}, c x.1 ≠ c 0 :=
    fun x => proper x.1 0 x.2.1 (mul_zero _)
  let C : (zdg (M₂ R)).Coloring {w // w ≠ c 0} :=
    SimpleGraph.Coloring.mk (fun x => ⟨_, nz x⟩) fun {x y} adj k => by
      have ne : x.1 ≠ y.1 := fun k' => adj.1 (Subtype.ext k')
      have k := congrArg Subtype.val k
      rcases adj.2 with e | e
      · exact proper _ _ ne e k
      · exact proper _ _ ne.symm e k.symm
  have := C.colorable
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at this
  rw [card_box h (by omega), show 2 * s + 1 - (s + 1) = s by omega,
    show q ^ (4 * s) + (q - 1) * q ^ (4 * s) = q ^ (4 * s + 1) by
      rw [pow_succ, show q ^ (4 * s) * q = (1 + (q - 1)) * q ^ (4 * s) by
        rw [show 1 + (q - 1) = q by omega, mul_comm], add_mul, one_mul]] at this
  have pos : 1 ≤ q ^ (4 * s + 1) := Nat.one_le_pow _ _ (by omega)
  rwa [show q ^ (4 * s + 1) + ZdgEven.sp (q + 1) - 1 = q ^ (4 * s + 1) - 1 + ZdgEven.sp (q + 1) by
    omega] at this

/-! ### The lower bound -/

theorem le_of_colorable (h : Chain π (2 * s + 1) q) (hs : 1 ≤ s) {K : ℕ}
    (hK : (zdg (M₂ R)).Colorable K) : q ^ (4 * s + 1) - 1 + ZdgEven.sp (q + 1) ≤ K := by
  have := isMax h
  have hq := h.two_le
  obtain ⟨C⟩ := hK
  have cP : Fintype.card (ZdgChi.Pt (Res π)) = q + 1 := by rw [ZdgChi.card_pt, card_res h]
  set e : ZdgChi.Pt (Res π) → ZdgChi.Pt (Res π) → M₂ R := fun a b =>
    π ^ s • lift (ZdgChi.mat (a, b, 1)) with he
  have nm : ∀ x, red π (lift (ZdgChi.mat x) : M₂ R) ≠ 0 := fun x => by
    rw [red_lift]
    exact ZdgChi.mat_ne x
  have lev : ∀ Y : M₂ R, red π Y ≠ 0 → ZdgPIR.IsVertex (π ^ s • Y) := fun Y hY => by
    refine isVertex_of h (by omega) (fun c => not_dv_succ h (a := s) (by omega) hY ?_)
      fun i j => (pow_dvd_pow π hs).trans (dv_smul s Y i j)
    rw [c]
    exact fun i j => by simp
  have ve : ∀ a b, ZdgPIR.IsVertex (e a b) := fun a b => lev _ (nm _)
  have ec : ∀ a b a' b', e a b * e a' b' = 0 ↔ b' = a := fun a b a' b' => by
    simp only [he]
    rw [mul_level h, red_lift, red_lift, ZdgChi.mat_mul]
  have ei : ∀ a b a' b', e a b = e a' b' → a = a' ∧ b = b' := by
    intro a b a' b' k
    have := red_level h (a := s) (by omega) k
    rw [red_lift, red_lift] at this
    have := ZdgChi.mat_injective this
    exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).1⟩
  set c0 : Fin K := C ⟨e (Classical.choice (Fintype.card_pos_iff.1 (by omega)))
    (Classical.choice (Fintype.card_pos_iff.1 (by omega))), ve _ _⟩
  set c : M₂ R → Fin K := fun x => if hx : ZdgPIR.IsVertex x then C ⟨x, hx⟩ else c0 with hc
  have proper : ∀ x y : M₂ R, ZdgPIR.IsVertex x → ZdgPIR.IsVertex y → x ≠ y →
      x * y = 0 ∨ y * x = 0 → c x ≠ c y := by
    intro x y hx hy ne adj
    simp only [hc, dif_pos hx, dif_pos hy]
    exact C.valid (show (zdg (M₂ R)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
      ⟨fun k => ne (congrArg Subtype.val k), adj⟩)
  set U := (box π (s + 1)).erase 0 with hU
  have Ud : ∀ x ∈ U, Dv π (s + 1) x := fun x hx => mem_box.1 (mem_of_mem_erase hx)
  have Uv : ∀ x ∈ U, ZdgPIR.IsVertex x := fun x hx =>
    isVertex_of h (by omega) (ne_of_mem_erase hx) fun i j =>
      (pow_dvd_pow π (by omega)).trans (Ud x hx i j)
  have cU : U.card = q ^ (4 * s) - 1 := by
    rw [hU, card_erase_of_mem (mem_box.2 fun i j => by simp), card_box h (by omega),
      show 2 * s + 1 - (s + 1) = s by omega]
  have Lr : ∀ p, ∀ x ∈ loopsAt π s p, ∃ Y μ, x = π ^ s • Y ∧ red π Y = ZdgChi.mat (p, p, μ) :=
    fun p x hx => mem_loopsAt.1 hx
  have Lv : ∀ p, ∀ x ∈ loopsAt π s p, ZdgPIR.IsVertex x := by
    intro p x hx
    obtain ⟨Y, μ, rfl, k⟩ := Lr p x hx
    exact lev _ (k ▸ ZdgChi.mat_ne _)
  have cL : ∀ p, (q - 1) * q ^ (4 * s) ≤ (loopsAt π s p).card := by
    intro p
    have mem : ∀ z ∈ (univ : Finset (Res π)ˣ) ×ˢ box π (s + 1),
        π ^ s • lift (ZdgChi.mat (p, p, z.1)) + z.2 ∈ loopsAt π s p := by
      rintro ⟨μ, w⟩ hz
      obtain ⟨W, rfl⟩ := Dv.smul_rep (mem_box.1 (mem_product.1 hz).2)
      refine mem_loopsAt.2 ⟨lift (ZdgChi.mat (p, p, μ)) + π • W, μ, ?_, ?_⟩
      · rw [smul_add, smul_smul, ← pow_succ]
      · rw [map_add, red_smul, add_zero, red_lift]
    have := card_le_card_of_injOn _ mem fun a ha b hb k => by
      obtain ⟨k1, k2⟩ := lift_inj h (a := s) (by omega) (mem_box.1 (mem_product.1 ha).2)
        (mem_box.1 (mem_product.1 hb).2) k
      have := ZdgChi.mat_injective k1
      exact Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2 k2
    rwa [card_product, card_univ, card_unitsRes h, card_box h (by omega),
      show 2 * s + 1 - (s + 1) = s by omega] at this
  have disj : ∀ p, Disjoint U (loopsAt π s p) := by
    intro p
    refine disjoint_left.2 fun x hx hl => ?_
    obtain ⟨Y, μ, rfl, k⟩ := Lr p x hl
    exact not_dv_succ h (a := s) (by omega) (k ▸ ZdgChi.mat_ne _) (Ud _ hx)
  set Cl := fun p => U ∪ loopsAt π s p
  have Clv : ∀ p, ∀ x ∈ Cl p, ZdgPIR.IsVertex x := fun p x hx =>
    (mem_union.1 hx).elim (Uv x) (Lv p x)
  have Lh : ∀ p, ∀ x ∈ Cl p, Dv π s x := by
    intro p x hx
    rcases mem_union.1 hx with hx | hx
    · exact fun i j => (pow_dvd_pow π (Nat.le_succ s)).trans (Ud x hx i j)
    · obtain ⟨Y, μ, rfl, -⟩ := Lr p x hx
      exact dv_smul _ _
  have clique : ∀ p, ∀ x ∈ Cl p, ∀ y ∈ Cl p, x * y = 0 := by
    intro p x hx y hy
    rcases mem_union.1 hx with ux | lx
    · exact mul_high h (Ud x ux) (Lh p y hy) (by omega)
    rcases mem_union.1 hy with uy | ly
    · exact mul_high h (Lh p x hx) (Ud y uy) (by omega)
    obtain ⟨X, μ, rfl, k⟩ := Lr p x lx
    obtain ⟨Y, ν, rfl, l⟩ := Lr p y ly
    rw [mul_level h, k, l, ZdgChi.mat_mul]
  have cD : ∀ p, ((Cl p).image c).card = (Cl p).card := fun p =>
    card_image_of_injOn fun x hx y hy k => by
      by_contra ne
      exact proper x y (Clv p x hx) (Clv p y hy) ne (.inl (clique p x hx y hy)) k
  have cC : ∀ p, q ^ (4 * s + 1) - 1 ≤ (Cl p).card := by
    intro p
    rw [card_union_of_disjoint (disj p), cU]
    have a : q ^ (4 * s + 1) = q ^ (4 * s) + (q - 1) * q ^ (4 * s) := by
      rw [pow_succ, mul_comm, show q ^ (4 * s) + (q - 1) * q ^ (4 * s) = (1 + (q - 1)) * q ^ (4 * s)
        by rw [add_mul, one_mul], show 1 + (q - 1) = q by omega]
    have b : 1 ≤ q ^ (4 * s) := Nat.one_le_pow _ _ (by omega)
    have := cL p
    omega
  -- the arcs which are not loops
  have adjC : ∀ p a b, a ≠ b → a = p ∨ b = p → ∀ x ∈ Cl p, c (e a b) ≠ c x := by
    intro p a b ab hp x hx
    have ne : e a b ≠ x := by
      intro k
      rcases mem_union.1 hx with ux | lx
      · have d : Dv π (s + 1) (e a b) := by rw [k]; exact Ud x ux
        exact not_dv_succ h (a := s) (by omega) (nm (a, b, 1)) d
      · obtain ⟨X, μ, rfl, l⟩ := Lr p x lx
        have := red_level h (a := s) (by omega) k
        rw [red_lift, l] at this
        have := ZdgChi.mat_injective this
        exact ab ((Prod.ext_iff.1 this).1.trans (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).1.symm)
    refine proper _ _ (ve a b) (Clv p x hx) ne ?_
    rcases mem_union.1 hx with ux | lx
    · exact .inr (mul_high h (Ud x ux) (dv_smul s _) (by omega))
    · obtain ⟨X, μ, rfl, l⟩ := Lr p x lx
      simp only [he]
      rcases hp with rfl | rfl
      · left
        rw [mul_level h, red_lift, l, ZdgChi.mat_mul]
      · right
        rw [mul_level h, red_lift, l, ZdgChi.mat_mul]
  set A := fun p => (univ.erase p).image fun b => c (e p b)
  set B := fun p => (univ.erase p).image fun a => c (e a p)
  set X := q ^ (4 * s + 1) - 1 with hX
  have sizeK : ∀ p : ZdgChi.Pt (Res π), X ≤ ((Cl p).image c).card := fun p => (cD p).symm ▸ cC p
  have XK : X ≤ K := by
    have p : ZdgChi.Pt (Res π) := Classical.choice (Fintype.card_pos_iff.1 (by omega))
    exact (sizeK p).trans ((card_le_univ _).trans_eq (Fintype.card_fin K))
  have sub : ∀ p, A p ⊆ univ \ (Cl p).image c ∧ B p ⊆ univ \ (Cl p).image c := by
    intro p
    constructor <;> intro k hk
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hk
      refine mem_sdiff.2 ⟨mem_univ _, fun m => ?_⟩
      obtain ⟨x, hx, m⟩ := mem_image.1 m
      exact adjC p p b (ne_of_mem_erase hb).symm (.inl rfl) x hx m.symm
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
      refine mem_sdiff.2 ⟨mem_univ _, fun m => ?_⟩
      obtain ⟨x, hx, m⟩ := mem_image.1 m
      exact adjC p a p (ne_of_mem_erase ha) (.inr rfl) x hx m.symm
  have AB : ∀ p, Disjoint (A p) (B p) := by
    intro p
    refine disjoint_left.2 fun k ka kb => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ka
    obtain ⟨a, ha, m⟩ := mem_image.1 kb
    have ne : e a p ≠ e p b := fun k => (ne_of_mem_erase ha) (ei _ _ _ _ k).1
    exact proper _ _ (ve a p) (ve p b) ne (.inr ((ec _ _ _ _).2 rfl)) m
  have cross : ∀ p p', p ≠ p' → (A p ∩ B p').Nonempty := by
    intro p p' ne
    exact ⟨c (e p p'), mem_inter.2 ⟨mem_image_of_mem _ (mem_erase.2 ⟨ne.symm, mem_univ _⟩),
      mem_image_of_mem (fun a => c (e a p')) (mem_erase.2 ⟨ne, mem_univ _⟩)⟩⟩
  have size : ∀ p, (A p).card + (B p).card ≤ K - X := by
    intro p
    rw [← card_union_of_disjoint (AB p)]
    refine (card_le_card (union_subset (sub p).1 (sub p).2)).trans ?_
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_left (sizeK p) K
  have bol := ZdgChi.bollobas univ A B univ (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
    (fun p _ => AB p) (fun p _ p' _ ne => cross p p' ne)
  set x := K - X with hx
  have term : ∀ p ∈ (univ : Finset (ZdgChi.Pt (Res π))), (1 : ℚ) / x.choose (x / 2)
      ≤ 1 / (((A p).card + (B p).card).choose (A p).card : ℚ) := by
    intro p _
    have pos : 0 < ((A p).card + (B p).card).choose (A p).card :=
      Nat.choose_pos (Nat.le_add_right _ _)
    have le : ((A p).card + (B p).card).choose (A p).card ≤ x.choose (x / 2) :=
      (Nat.choose_le_choose _ (size p)).trans (Nat.choose_le_middle _ _)
    exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)
  have tot := (sum_le_sum term).trans bol
  rw [sum_const, card_univ, cP, nsmul_eq_mul, mul_one_div] at tot
  have cpos : 0 < x.choose (x / 2) := Nat.choose_pos (Nat.div_le_self _ _)
  rw [div_le_one (by exact_mod_cast cpos)] at tot
  have : ZdgEven.sp (q + 1) ≤ x := ZdgEven.sp_le_of (by exact_mod_cast tot)
  omega

/-! ### The theorem -/

theorem three_le_sp {n : ℕ} (hn : 3 ≤ n) : 3 ≤ ZdgEven.sp n := by
  have h := Nat.find_spec (ZdgEven.exists_sperner n)
  change n ≤ (ZdgEven.sp n).choose (ZdgEven.sp n / 2) at h
  by_contra c
  have c : ZdgEven.sp n < 3 := by omega
  have : ∀ k < 3, k.choose (k / 2) < 3 := by decide
  have := this _ c
  omega

/-- The chromatic and clique numbers of `Γ(M₂(R))` for a chain ring of odd nilpotency index
`2 * s + 1 ≥ 3`. In particular the graph is not weakly perfect. -/
theorem chromaticNumber_chain (h : Chain π (2 * s + 1) q) (hs : 1 ≤ s) :
    (zdg (M₂ R)).chromaticNumber = (q ^ (4 * s + 1) - 1 + ZdgEven.sp (q + 1) : ℕ) ∧
      (zdg (M₂ R)).cliqueNum = q ^ (4 * s + 1) + 1 ∧
      ((zdg (M₂ R)).cliqueNum : ℕ∞) < (zdg (M₂ R)).chromaticNumber := by
  have hq := h.two_le
  have col := colorable_chain h
  have chi : (zdg (M₂ R)).chromaticNumber = (q ^ (4 * s + 1) - 1 + ZdgEven.sp (q + 1) : ℕ) := by
    refine le_antisymm col.chromaticNumber_le (le_iInf₂ fun n hn => ?_)
    exact_mod_cast le_of_colorable h hs hn
  have om : (zdg (M₂ R)).cliqueNum = q ^ (4 * s + 1) + 1 := by
    rw [cliqueNum_matrix_pir (ι := Unit) (fun _ => R) (RingEquiv.piUnique (fun _ : Unit => R)).symm
      (fun _ => π) (fun _ => 2 * s + 1) (fun _ => q) (fun _ => h) le_rfl (by omega) (.inl rfl)]
    have odd : ¬Even (2 * s + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one s)
    have e1 : mm 2 q (2 * s + 1) = q ^ (4 * s + 1) := by
      rw [mm, if_neg odd, show 2 ^ 2 * ((2 * s + 1) / 2) = 4 * s by omega, pow_succ']
      rfl
    have e2 : ee 2 (2 * s + 1) = 2 := by rw [ee, if_neg odd]
    simp only [prod_const, sum_const, card_univ, Fintype.card_unit, pow_one, one_smul, e1, e2]
    omega
  refine ⟨chi, om, ?_⟩
  rw [om, chi]
  have := three_le_sp (n := q + 1) (by omega)
  have p : 1 ≤ q ^ (4 * s + 1) := Nat.one_le_pow _ _ (by omega)
  exact_mod_cast (show q ^ (4 * s + 1) + 1 < q ^ (4 * s + 1) - 1 + ZdgEven.sp (q + 1) by omega)

/-- `Γ(M₂(ℤ/p^(2s+1)ℤ))`. -/
theorem chromaticNumber_zmod (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    (zdg (M₂ (ZMod (p ^ (2 * s + 1))))).chromaticNumber
        = (p ^ (4 * s + 1) - 1 + ZdgEven.sp (p + 1) : ℕ) ∧
      (zdg (M₂ (ZMod (p ^ (2 * s + 1))))).cliqueNum = p ^ (4 * s + 1) + 1 := by
  have : NeZero (p ^ (2 * s + 1)) := ⟨pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero⟩
  have := chromaticNumber_chain (chain_zmod p (2 * s + 1) (by omega)) hs
  exact ⟨this.1, this.2.1⟩

end ZdgOdd
