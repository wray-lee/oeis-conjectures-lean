import Proofs.KgMain
import Papers.arxiv_2605_14234.LimitGroup
import PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The limit group `J_∞`

`J_∞` is the inverse limit of the groups `J_n = K_n` and a weakly regular branch group. The
definition of `J_∞` is that of the formalization of arXiv:2605.14234 in
google-deepmind/formal-papers-2026.
-/

namespace KolGroup

open Papers.arxiv_2605_14234
open scoped commutatorElement

variable {p q : ℕ}

theorem JGroup_eq (h : Odd (p + q)) (n : ℕ) : JGroup p q h (n + 1) = KGroup p q (n + 1) :=
  le_antisymm (JGroup_le h n) (KGroup_le_JGroup p q h (n + 1))

/-! ### Reductions of `2`-adic integers -/

/-- Reduction modulo `2 ^ k`. -/
noncomputable abbrev red (k : ℕ) : ℤ_[2] →+* ZMod (2 ^ k) := PadicInt.toZModPow k

lemma zmodPowEq_red {a b : ℕ} (e : a = b) (x : ℤ_[2]) : zmodPowEq e (red a x) = red b x := by
  subst e; rfl

lemma red_congr {a b : ℕ} (e : a = b) {x y : ℤ_[2]} (hx : red a x = red a y) :
    red b x = red b y := by subst e; exact hx

lemma twice_red (k : ℕ) (x : ℤ_[2]) : twiceCast (red k x) = red (k + 1) (2 * x) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hx : red k x = (((red k x).val : ℕ) : ZMod (2 ^ k)) := (ZMod.natCast_zmod_val _).symm
  set m := (red k x).val with hm
  rw [hx, twiceCast_natCast]
  have h1 : x - m ∈ RingHom.ker (red k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]; exact hx
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  have h2 : 2 * x - ((2 * m : ℕ) : ℤ_[2]) ∈ RingHom.ker (red (k + 1)) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    obtain ⟨t, ht⟩ := h1
    refine ⟨t, ?_⟩
    push_cast at ht ⊢
    linear_combination 2 * ht
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h2
  exact h2.symm

lemma s_mul_inv (h : Odd (p + q)) (k : ℕ) :
    ((p + q : ℕ) : ZMod (2 ^ k)) * ((p + q : ℕ) : ZMod (2 ^ k))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _
    (((Nat.prime_two.coprime_iff_not_dvd).2 h.not_two_dvd_nat).symm.pow_right k)

lemma s2_mul_inv (h : Odd (p + q)) (k : ℕ) :
    ((p + q : ℕ) : ZMod (2 ^ k)) ^ 2 * (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2)⁻¹ = 1 := by
  rw [← Nat.cast_pow]
  exact ZMod.coe_mul_inv_eq_one _
    ((((Nat.prime_two.coprime_iff_not_dvd).2 h.not_two_dvd_nat).symm.pow_right k).pow_left 2)

/-! ### From `J_∞` to `J_n` -/

lemma leftSub_trunc (g : TreeAutOp) (x : List (Fin 2)) (n : ℕ) :
    leftSub (truncOpHom (n + 1) (restrictInf g x)) = truncOpHom n (restrictInf g (x ++ [0])) := by
  rw [leftSub_truncOpHom, leftSubInf_eq_restrictInf, ← restrictInf_append]

lemma rightSub_trunc (g : TreeAutOp) (x : List (Fin 2)) (n : ℕ) :
    rightSub (truncOpHom (n + 1) (restrictInf g x)) = truncOpHom n (restrictInf g (x ++ [1])) := by
  rw [rightSub_truncOpHom, rightSubInf_eq_restrictInf, ← restrictInf_append]

/-- The equations in the definition of `J_∞`. -/
def Wit (p q : ℕ) (g : TreeAutOp) (ψ : List (Fin 2) → ℤ_[2]) (Δ : List (Fin 2) → DihTwoAdic) :
    Prop := ∀ x : List (Fin 2),
      ((p + q : ℕ) : ℤ_[2]) * ψ x = ψ (x ++ [0]) + ψ (x ++ [1]) ∧
        Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
        Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1]))

variable {g : TreeAutOp} {ψ : List (Fin 2) → ℤ_[2]} {Δ : List (Fin 2) → DihTwoAdic}

lemma Wit.flip (hw : Wit p q g ψ Δ) (x : List (Fin 2)) :
    dihTwoAdicF (Δ x) = rootFlipInf (restrictInf g x) := by rw [(hw x).2.1]; rfl

lemma Wit.flip_eq (hw : Wit p q g ψ Δ) (x : List (Fin 2)) :
    rootFlipInf (restrictInf g (x ++ [0])) = rootFlipInf (restrictInf g (x ++ [1])) := by
  rw [← hw.flip, ← hw.flip, (hw x).2.2]; rfl

/-- The recursion over two levels. -/
lemma Wit.two (hw : Wit p q g ψ Δ) (x : List (Fin 2)) :
    ((p + q : ℕ) : ℤ_[2]) ^ 2 * ψ x = 2 * (ψ (x ++ [0] ++ [0]) + ψ (x ++ [1] ++ [0])) -
      if rootFlipInf (restrictInf g (x ++ [0])) = 1 then
        ((p + q : ℕ) : ℤ_[2]) * ((p : ℤ_[2]) - (q : ℤ_[2])) else 0 := by
  have h1 := (hw x).1
  have h2 := (hw (x ++ [0])).1
  have h3 := (hw (x ++ [1])).1
  have h4 := congrArg dihTwoAdicX (hw x).2.2
  rw [dihTwoAdicX_phiDihTwoAdic, hw.flip, (hw (x ++ [0])).2.1, (hw (x ++ [1])).2.1,
    dihTwoAdicX_mkDihTwoAdic, dihTwoAdicX_mkDihTwoAdic, ← hw.flip_eq] at h4
  linear_combination ((p + q : ℕ) : ℤ_[2]) * h1 + h2 + h3 - h4

lemma Wit.spec (h : Odd (p + q)) (hw : Wit p q g ψ Δ) (n : ℕ) : ∀ x : List (Fin 2),
    IsInJ p q (n + 1) (truncOpHom (n + 1) (restrictInf g x)) ∧
    psiVal p q (n + 1) (truncOpHom (n + 1) (restrictInf g x)) = red ((n + 1) / 2) (ψ x) ∧
    deltaVal p q (n + 1) (truncOpHom (n + 1) (restrictInf g x))
      = toZModPowDih ((n + 1) / 2) (Δ x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x
  rcases n with _ | _ | m
  · refine ⟨trivial, Subsingleton.elim (α := ZMod 1) _ _, ?_⟩
    refine ext_dih ?_ (Subsingleton.elim (α := ZMod 1) _ _)
    rw [deltaVal_one, dihF_mkDih, dihF_toZModPowDih, hw.flip]
    exact rootFlip_truncOpHom 0 _
  · have hs : red 1 ((p + q : ℕ) : ℤ_[2]) = 1 := by
      rw [map_natCast]; exact ZMod.natCast_eq_one_iff_odd.2 h
    have hd : red 1 ((p : ℤ_[2]) - (q : ℤ_[2])) = 1 := by
      rw [← hs, map_sub, map_natCast, map_natCast, map_natCast, Nat.cast_add]
      generalize (p : ZMod (2 ^ 1)) = a; generalize (q : ZMod (2 ^ 1)) = b
      revert a b; decide
    have h2 : red 1 2 = 0 := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_cast, map_natCast]; rfl
    have hψ : psiVal p q (1 + 1) (truncOpHom (1 + 1) (restrictInf g x)) = red 1 (ψ x) := by
      have := congrArg (red 1) (hw.two x)
      rw [map_mul, map_pow, hs, one_pow, one_mul, map_sub, map_mul, h2, zero_mul, zero_sub] at this
      rw [this]
      change (if rootFlip (leftSub _) = 1 then (1 : ZMod (2 ^ 1)) else 0) = _
      rw [leftSub_trunc, rootFlip_truncOpHom]
      split_ifs
      · rw [map_mul, hs, hd]; decide
      · simp
    refine ⟨?_, hψ, ?_⟩
    · change leftSub _ = rightSub _
      rw [leftSub_trunc, rightSub_trunc]
      refine ext_op ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [rootFlip_truncOpHom, rootFlip_truncOpHom, hw.flip_eq]
    · refine ext_dih ?_ ?_
      · rw [dihF_toZModPowDih, hw.flip]; exact rootFlip_truncOpHom 1 _
      · change psiVal p q (1 + 1) _ = red 1 (dihTwoAdicX (Δ x))
        rw [hψ, (hw x).2.1, dihTwoAdicX_mkDihTwoAdic]
        have := congrArg (red 1) (hw x).1
        rw [map_mul, hs, one_mul, map_add] at this
        rw [this, map_sub]
        generalize red 1 (ψ (x ++ [0])) = a; generalize red 1 (ψ (x ++ [1])) = b
        revert a b; decide
  · obtain ⟨j0, p0, d0⟩ := ih (m + 1) (by omega) (x ++ [0])
    obtain ⟨j1, p1, d1⟩ := ih (m + 1) (by omega) (x ++ [1])
    have hJ : IsInJ p q (m + 1 + 1 + 1) (truncOpHom (m + 1 + 1 + 1) (restrictInf g x)) := by
      refine (isInJ_succ_three _).2 ?_
      rw [leftSub_trunc, rightSub_trunc]
      refine ⟨j0, j1, ?_⟩
      rw [d0, d1, (hw x).2.2, toZModPowDih_phiDihTwoAdic]
    have hF : rootFlip (truncOpHom (m + 1 + 1 + 1) (restrictInf g x))
        = dihTwoAdicF (Δ x) := by rw [hw.flip, rootFlip_truncOpHom]
    by_cases hodd : Odd (m + 3)
    · refine ⟨hJ, ?_, ?_⟩
      · rw [psiVal_odd hodd, leftSub_trunc, rightSub_trunc, p0, p1, ← map_add, zmodPowEq_red,
          ← (hw x).1, map_mul, map_natCast, mul_right_comm, s_mul_inv h, one_mul]
      · rw [deltaVal_odd hodd, leftSub_trunc, rightSub_trunc, p0, p1, ← map_sub, zmodPowEq_red, hF]
        refine ext_dih rfl ?_
        rw [dihX_mkDih, dihX_toZModPowDih, (hw x).2.1, dihTwoAdicX_mkDihTwoAdic]
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := by
        refine ⟨m - 1, ?_⟩
        rcases m with _ | m
        · exact absurd (by decide) hodd
        · rfl
      have heven : Even (m + 4) := Nat.not_odd_iff_even.1 hodd
      obtain ⟨-, p00, -⟩ := ih (m + 1) (by omega) (x ++ [0] ++ [0])
      obtain ⟨-, p10, -⟩ := ih (m + 1) (by omega) (x ++ [1] ++ [0])
      have hψ : psiVal p q (m + 4) (truncOpHom (m + 4) (restrictInf g x))
          = red ((m + 4) / 2) (ψ x) := by
        rw [psiVal_even heven, leftSub_trunc, rightSub_trunc, leftSub_trunc, leftSub_trunc, p00,
          p10, ← map_add, twice_red, zmodPowEq_red, rootFlip_truncOpHom]
        have := congrArg (red ((m + 4) / 2)) (hw.two x)
        rw [map_mul, map_pow, map_natCast, map_sub] at this
        have e : red ((m + 4) / 2) (if rootFlipInf (restrictInf g (x ++ [0])) = 1 then
            ((p + q : ℕ) : ℤ_[2]) * ((p : ℤ_[2]) - (q : ℤ_[2])) else 0)
            = if rootFlipInf (restrictInf g (x ++ [0])) = 1 then
              ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
                ((p : ZMod (2 ^ ((m + 4) / 2))) - (q : ZMod (2 ^ ((m + 4) / 2)))) else 0 := by
          split_ifs
          · rw [map_mul, map_sub, map_natCast, map_natCast, map_natCast]
          · exact map_zero _
        rw [e] at this
        rw [← this, mul_right_comm, s2_mul_inv h, one_mul]
      refine ⟨hJ, hψ, ?_⟩
      have hd := deltaVal_even (p := p) (q := q) heven (truncOpHom (m + 4) (restrictInf g x))
      refine hd.trans ?_
      rw [hψ, rightSub_trunc, p1, twice_red, zmodPowEq_red, hF]
      refine ext_dih rfl ?_
      rw [dihX_mkDih, dihX_toZModPowDih, (hw x).2.1, dihTwoAdicX_mkDihTwoAdic,
        ← map_natCast (red ((m + 4) / 2)), ← map_mul, ← map_sub, (hw x).1]
      congr 1; ring

/-! ### From `J_n` to `J_∞` -/

lemma cast_gen (p q n : ℕ) : castOpSucc n (genP p q (n + 1)) = genP p q n ∧
    castOpSucc n (genQ p q (n + 1)) = genQ p q n := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    constructor
    · refine ext_op ?_ ?_ ?_
      · rw [rootFlip_castOpSucc, rootFlip_genP, rootFlip_genP]
      · rw [leftSub_castOpSucc, leftSub_genP, map_pow, ih.1, leftSub_genP]
      · rw [rightSub_castOpSucc, rightSub_genP, map_pow, ih.2, rightSub_genP]
    · refine ext_op ?_ ?_ ?_
      · rw [rootFlip_castOpSucc, rootFlip_genQ, rootFlip_genQ]
      · rw [leftSub_castOpSucc, leftSub_genQ, map_pow, ih.1, leftSub_genQ]
      · rw [rightSub_castOpSucc, rightSub_genQ, map_pow, ih.2, rightSub_genQ]

/-- The map `ψ` is compatible with the restriction to a smaller depth. -/
lemma psi_cast (h : Odd (p + q)) (n : ℕ) (x : AutOp (n + 2)) (hx : x ∈ KGroup p q (n + 2)) :
    castOpSucc (n + 1) x ∈ KGroup p q (n + 1) ∧
    ZMod.castHom (pow_dvd_pow 2 (by omega : (n + 1) / 2 ≤ (n + 2) / 2)) (ZMod (2 ^ ((n + 1) / 2)))
      (psiVal p q (n + 2) x) = psiVal p q (n + 1) (castOpSucc (n + 1) x) := by
  have hK := KGroup_le_JGroup p q h
  have inv : ∀ (k : ℕ) (x : AutOp k), x ∈ JGroup p q h k → psiVal p q k x⁻¹ = -psiVal p q k x := by
    intro k x hx
    have := psiVal_mul (Subgroup.inv_mem _ hx) hx
    rw [inv_mul_cancel, psiVal_one_elem] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [(cast_gen p q (n + 1)).1, psiVal_genP h (by omega), psiVal_genP h (by omega), map_natCast]
      exact ⟨genP_mem_KGroup _ _ _, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, (cast_gen p q (n + 1)).2, psiVal_genQ h (by omega), psiVal_genQ h (by omega),
        map_natCast]
      exact ⟨genQ_mem_KGroup _ _ _, rfl⟩
  | one =>
    rw [map_one, psiVal_one_elem, psiVal_one_elem, map_zero]
    exact ⟨Subgroup.one_mem _, rfl⟩
  | mul a b ha hb iha ihb =>
    rw [map_mul, psiVal_mul (hK _ ha) (hK _ hb), psiVal_mul (hK _ iha.1) (hK _ ihb.1), map_add,
      iha.2, ihb.2]
    exact ⟨Subgroup.mul_mem _ iha.1 ihb.1, rfl⟩
  | inv a ha iha =>
    rw [map_inv, inv _ _ (hK _ ha), inv _ _ (hK _ iha.1), map_neg, iha.2]
    exact ⟨Subgroup.inv_mem _ iha.1, rfl⟩

lemma exists_psi (h : Odd (p + q)) (g : TreeAutOp) (hg : ∀ n, truncOpHom n g ∈ JGroup p q h n) :
    ∃ r : ℤ_[2], ∀ n, red ((n + 1) / 2) r = psiVal p q (n + 1) (truncOpHom (n + 1) g) := by
  have nz : ∀ k, NeZero (2 ^ k) := fun k => ⟨pow_ne_zero k (by decide)⟩
  let a : ℕ → ℕ := fun n => (psiVal p q (n + 1) (truncOpHom (n + 1) g)).val
  have ha : ∀ n, ((a n : ℕ) : ZMod (2 ^ ((n + 1) / 2)))
      = psiVal p q (n + 1) (truncOpHom (n + 1) g) := fun n => ZMod.natCast_zmod_val _
  have step : ∀ n, ((a (n + 1) : ℕ) : ZMod (2 ^ ((n + 1) / 2))) = (a n : ℕ) := by
    intro n
    have h1 := (psi_cast h n _ (JGroup_le h (n + 1) (hg (n + 2)))).2
    rw [castOpSucc_truncOpHom, ← ha n, ← ha (n + 1), map_natCast] at h1
    exact h1
  have chain : ∀ n k, ((a (n + k) : ℕ) : ZMod (2 ^ ((n + 1) / 2))) = (a n : ℕ) := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow 2 (by omega : (n + 1) / 2 ≤ (n + k + 1) / 2))
        (ZMod (2 ^ ((n + 1) / 2)))) (step (n + k))
      rwa [map_natCast, map_natCast] at h1
  have mem : ∀ (k : ℕ) (x : ℤ_[2]), x ∈ (IsLocalRing.maximalIdeal ℤ_[2] ^ k • ⊤ : Ideal ℤ_[2]) ↔
      red k x = 0 := by
    intro k x
    rw [smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  obtain ⟨r, hr⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[2]) (M := ℤ_[2])
    inferInstance (f := fun k => ((a (2 * k) : ℕ) : ℤ_[2])) (by
      intro m n hmn
      rw [SModEq.sub_mem, mem, map_sub, map_natCast, map_natCast, sub_eq_zero]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have := chain (2 * m) (2 * k)
      rw [← mul_add, show (2 * m + 1) / 2 = m by omega] at this
      exact this.symm)
  refine ⟨r, fun n => ?_⟩
  have h1 := hr ((n + 1) / 2)
  rw [SModEq.sub_mem, mem, map_sub, map_natCast, sub_eq_zero] at h1
  rw [← h1, ← ha n]
  rcases Nat.even_or_odd n with hn | hn
  · rw [show 2 * ((n + 1) / 2) = n by obtain ⟨t, ht⟩ := hn; omega]
  · rw [show 2 * ((n + 1) / 2) = n + 1 by obtain ⟨t, ht⟩ := hn; omega]
    exact step n

lemma restrict_mem (h : Odd (p + q)) (x : List (Fin 2)) : ∀ g : TreeAutOp,
    (∀ n, truncOpHom n g ∈ JGroup p q h n) →
      ∀ n, truncOpHom n (restrictInf g x) ∈ JGroup p q h n := by
  induction x with
  | nil => intro g hg n; rw [restrictInf_nil]; exact hg n
  | cons a x ih =>
    intro g hg n
    fin_cases a
    · change truncOpHom n (restrictInf g (0 :: x)) ∈ _
      rw [restrictInf_cons_zero]
      exact ih _ (fun k => by rw [← leftSub_truncOpHom]; exact leftSub_mem_JGroup (hg (k + 1))) n
    · change truncOpHom n (restrictInf g (1 :: x)) ∈ _
      rw [restrictInf_cons_one]
      exact ih _ (fun k => by rw [← rightSub_truncOpHom]; exact rightSub_mem_JGroup (hg (k + 1))) n

/-- **`J_∞` is the inverse limit of the groups `J_n`.** -/
theorem mem_JInfty_iff (h : Odd (p + q)) (g : TreeAutOp) :
    g ∈ JInftySubgroup p q ↔ ∀ n, truncOpHom n g ∈ JGroup p q h n := by
  constructor
  · rintro ⟨ψ, Δ, hw⟩ (_ | n)
    · exact trivial
    · have := (Wit.spec h (g := g) hw n []).1
      rwa [restrictInf_nil] at this
  · intro hg
    choose ψ hψ using fun x => exists_psi h (restrictInf g x) (restrict_mem h x g hg)
    refine ⟨ψ, fun x => mkDihTwoAdic (rootFlipInf (restrictInf g x))
      (ψ (x ++ [0]) - ψ (x ++ [1])), fun x => ⟨?_, rfl, ?_⟩⟩
    · refine PadicInt.ext_of_toZModPow.1 fun k => ?_
      rcases k with _ | j
      · exact Subsingleton.elim (α := ZMod 1) _ _
      refine red_congr (by omega : (2 * j + 3) / 2 = j + 1) ?_
      have h1 := psiVal_odd (p := p) (q := q) (m := 2 * j) ⟨j + 1, by ring⟩
        (truncOpHom (2 * j + 3) (restrictInf g x))
      have h2 := hψ x (2 * j + 2)
      rw [leftSub_trunc, rightSub_trunc, ← hψ (x ++ [0]) (2 * j + 1), ← hψ (x ++ [1]) (2 * j + 1),
        ← map_add, zmodPowEq_red] at h1
      have h3 := h2.trans h1
      change red ((2 * j + 3) / 2) (ψ x) = _ at h3
      rw [map_mul, h3, map_natCast, mul_left_comm, s_mul_inv h, mul_one]
    · have hD : ∀ (y : List (Fin 2)) (j : ℕ),
          deltaVal p q (2 * j + 3) (truncOpHom (2 * j + 3) (restrictInf g y))
          = toZModPowDih ((2 * j + 3) / 2) (mkDihTwoAdic (rootFlipInf (restrictInf g y))
              (ψ (y ++ [0]) - ψ (y ++ [1]))) := by
        intro y j
        rw [deltaVal_odd (m := 2 * j) ⟨j + 1, by ring⟩, leftSub_trunc, rightSub_trunc,
          ← hψ (y ++ [0]) (2 * j + 1), ← hψ (y ++ [1]) (2 * j + 1), ← map_sub, zmodPowEq_red,
          rootFlip_truncOpHom]
        rfl
      have key : ∀ j : ℕ, toZModPowDih ((2 * j + 3) / 2)
            (mkDihTwoAdic (rootFlipInf (restrictInf g (x ++ [0])))
              (ψ (x ++ [0] ++ [0]) - ψ (x ++ [0] ++ [1])))
          = toZModPowDih ((2 * j + 3) / 2) (phiDihTwoAdic p q
            (mkDihTwoAdic (rootFlipInf (restrictInf g (x ++ [1])))
              (ψ (x ++ [1] ++ [0]) - ψ (x ++ [1] ++ [1])))) := by
        intro j
        have h1 := (isInJ_succ_three (m := 2 * j + 1) _).1 (restrict_mem h x g hg (2 * j + 4))
        have h2 := h1.2.2
        rw [leftSub_trunc, rightSub_trunc] at h2
        rw [toZModPowDih_phiDihTwoAdic, ← hD, ← hD]
        exact h2
      refine ext_dihTwoAdic (congrArg dihF (key 0)) (PadicInt.ext_of_toZModPow.1 fun k => ?_)
      rcases k with _ | j
      · exact Subsingleton.elim (α := ZMod 1) _ _
      exact red_congr (by omega : (2 * j + 3) / 2 = j + 1) (congrArg dihX (key j))

/-! ### Generators, density, and transitivity -/

lemma lift (f : ∀ n, AutOp n) (hf : ∀ n, castOpSucc n (f (n + 1)) = f n) :
    ∃ g : TreeAutOp, ∀ n, truncOpHom n g = f n := by
  have : (fun n => MulOpposite.unop (f n)) ∈ Set.range (TreeAut.truncPiHom (X := Fin 2)) := by
    rw [TreeAut.range_truncPiHom]
    exact fun n => congrArg MulOpposite.unop (hf n)
  obtain ⟨g, hg⟩ := this
  exact ⟨MulOpposite.op g, fun n => congrArg MulOpposite.op (congrFun hg n)⟩

/-- **`J_∞` is the closure of a group with two generators**: it is closed, and the group generated
by the infinite versions `a` and `b` of `[p]` and `[q]` is dense in it. -/
theorem JInfty_generators (h : Odd (p + q)) : ∃ a ∈ JInftySubgroup p q, ∃ b ∈ JInftySubgroup p q,
    (∀ n, truncOpHom n a = genP p q n) ∧ (∀ n, truncOpHom n b = genQ p q n) ∧
    IsClosed (JInftySubgroup p q : Set TreeAutOp) ∧
    ∀ n, ∀ k ∈ JGroup p q h n, ∃ w ∈ Subgroup.closure {a, b}, truncOpHom n w = k := by
  obtain ⟨a, ha⟩ := lift (genP p q) (fun n => (cast_gen p q n).1)
  obtain ⟨b, hb⟩ := lift (genQ p q) (fun n => (cast_gen p q n).2)
  refine ⟨a, (mem_JInfty_iff h a).2 fun n => by rw [ha]; exact genP_mem_JGroup h n,
    b, (mem_JInfty_iff h b).2 fun n => by rw [hb]; exact genQ_mem_JGroup h n, ha, hb, ?_, ?_⟩
  · have : (JInftySubgroup p q : Set TreeAutOp)
        = ⋂ n, truncOpHom n ⁻¹' (JGroup p q h n : Set (AutOp n)) := by
      ext g; rw [Set.mem_iInter]; exact mem_JInfty_iff h g
    rw [this]
    exact isClosed_iInter fun n => (isClosed_discrete _).preimage (continuous_truncOpHom n)
  · rintro (_ | n) k hk
    · exact ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
    have hle : KGroup p q (n + 1) ≤ (Subgroup.closure {a, b}).map (truncOpHom (n + 1)) := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x (rfl | hx)
      · exact ⟨a, Subgroup.subset_closure (by simp), ha _⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨b, Subgroup.subset_closure (by simp), (hb _).trans hx.symm⟩
    exact hle (JGroup_le h n hk)

lemma trans_fin (h : Odd (p + q)) (n : ℕ) : ∀ v w : List.Vector (Fin 2) n,
    ∃ k ∈ JGroup p q h n, MulOpposite.unop k • v = w := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  induction n with
  | zero => exact fun v w => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
  | succ n ih =>
    -- elements that fix the first letter
    have key : ∀ (c : Fin 2) (v w : List.Vector (Fin 2) n), ∃ k ∈ JGroup p q h (n + 1),
        MulOpposite.unop k • (c ::ᵥ v) = c ::ᵥ w := by
      intro c v w
      obtain ⟨u, hu, hv⟩ := ih v w
      rcases n with _ | n
      · exact ⟨1, Subgroup.one_mem _, by
          rw [Subsingleton.elim w v, MulOpposite.unop_one, one_smul]⟩
      rw [JGroup_eq h n] at hu
      obtain ⟨u', hx⟩ := (next h n).proj (hab h n) ⟨u, hu⟩
      have hx' : wreathMkOp 0 u (u' : AutOp (n + 1)) ∈ KGroup p q (n + 2) := hx
      have hs : wreathMkOp 0 (u' : AutOp (n + 1)) u ∈ KGroup p q (n + 2) := by
        have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (f_mem h (n + 1)) hx') (f_mem h (n + 1))
        have h2 := flip_conj (n + 1) u (u' : AutOp (n + 1))
        change _ * wreathMkOp 0 _ _ * _ = wreathMkOp 0 _ _ at h2
        rwa [h2] at h1
      rw [JGroup_eq h (n + 1)]
      obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
      · refine ⟨_, hx', ?_⟩
        rw [smul_unop_wreathMkOp, ite_eq_left rfl, ite_eq_left rfl, hv]
      · refine ⟨_, hs, ?_⟩
        rw [smul_unop_wreathMkOp, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hv]
    intro v w
    obtain ⟨c, v, rfl⟩ := List.Vector.exists_eq_cons v
    obtain ⟨d, w, rfl⟩ := List.Vector.exists_eq_cons w
    by_cases hcd : c = d
    · subst hcd; exact key c v w
    · obtain ⟨k, hk, e⟩ := key c v w
      refine ⟨k * flipRoot n, Subgroup.mul_mem _ hk (flipRoot_mem_JGroup h n), ?_⟩
      rw [MulOpposite.unop_mul, mul_smul, e, flipRoot, smul_unop_wreathMkOp, ite_eq_right h10]
      have : c + 1 = d := by clear e; revert c d; decide
      rw [this, ite_self, MulOpposite.unop_one, one_smul]

/-- `J_∞` is transitive on every level of the tree. -/
theorem JInfty_transitive (h : Odd (p + q)) (n : ℕ) (v w : List.Vector (Fin 2) n) :
    ∃ g ∈ JInftySubgroup p q, MulOpposite.unop g • v = w := by
  obtain ⟨k, hk, e⟩ := trans_fin h n v w
  obtain ⟨a, ha, b, hb, -, -, -, hd⟩ := JInfty_generators h
  obtain ⟨g, hg, rfl⟩ := hd n k hk
  refine ⟨g, (Subgroup.closure_le _).2 (by rintro x (rfl | rfl) <;> assumption) hg, ?_⟩
  exact (TruncatedTreeAut.smul_eq_levelPerm le_rfl
    (TreeAut.truncHom n (MulOpposite.unop g)) v).symm.trans e

/-! ### Weakly regular branch -/

/-- The inverse limit of the groups `L_n`. -/
def LInf (h : Odd (p + q)) : Subgroup TreeAutOp :=
  ⨅ n, ((LL (yK h n) (fK h n)).map (Subgroup.subtype _)).comap (truncOpHom (n + 1))

lemma mem_LInf {h : Odd (p + q)} {g : TreeAutOp} : g ∈ LInf h ↔
    ∀ n, ∃ w ∈ LL (yK h n) (fK h n), (w : AutOp (n + 1)) = truncOpHom (n + 1) g := by
  rw [LInf, Subgroup.mem_iInf]; rfl

lemma LInf_le (h : Odd (p + q)) : LInf h ≤ JInftySubgroup p q := by
  intro g hg
  rw [mem_JInfty_iff h]
  rintro (_ | n)
  · exact trivial
  · obtain ⟨w, -, e⟩ := mem_LInf.1 hg n
    rw [← e]; exact KGroup_le_JGroup p q h _ w.2

/-- `L_4 ≠ 1`. -/
lemma LL_ne_bot (h : Odd (p + q)) : LL (yK h 3) (fK h 3) ≠ ⊥ := by
  intro hbot
  have hc : ∀ u w : KGroup p q 3, u * w = w * u := by
    intro u w
    obtain ⟨u', hu⟩ := (next h 2).proj (hab h 2) u
    obtain ⟨w', hw⟩ := (next h 2).proj (hab h 2) w
    have h1 := (mem_HL ⁅(⟨_, hu⟩ : KGroup p q 4), ⟨_, hw⟩⁆ (by rw [map_commutatorElement]; rfl)).1
      ((next h 2).comm _ hu _ hw)
    rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    have h2 := congrArg (fun x : KGroup p q 4 => leftSub (x : AutOp 4)) h1
    change leftSub (wreathMkOp 0 _ _ * wreathMkOp 0 _ _)
      = leftSub (wreathMkOp 0 _ _ * wreathMkOp 0 _ _) at h2
    rw [wreathMkOp_zero_mul, wreathMkOp_zero_mul, leftSub_wreathMkOp, leftSub_wreathMkOp] at h2
    exact Subtype.ext h2
  have h1 : flipRoot 2 * yElem p q 3 = yElem p q 3 * flipRoot 2 :=
    congrArg Subtype.val (hc (fK h 2) (yK h 2))
  have h2 : genP p q 2 = genQ p q 2 := by
    have h3 := flip_conj 2 (genP p q 2) (genQ p q 2)
    change flipRoot 2 * yElem p q 3 * flipRoot 2 = _ at h3
    rw [h1, mul_assoc, flip_mul_flip, mul_one] at h3
    have := congrArg leftSub h3
    rw [leftSub_yElem] at this
    exact this.trans (leftSub_wreathMkOp _ _ _)
  obtain ⟨c, e, hc'⟩ := exists_inv (odd_sub h) 2
  have h4 := y_pow_eq (p := (p : ℤ)) (q := (q : ℤ)) (y := yElem p q 2) (flip_mul_flip 1) c
    ((2 ^ 2 : ℕ) : ℤ) (by rw [zpow_natCast]; exact pow_two_pow _ _) ⟨e, hc'⟩
  rw [zpow_natCast, zpow_natCast, ← genP_eq_yElem_pow_mul_flipRoot,
    ← genQ_eq_yElem_pow_mul_flipRoot, h2, mul_inv_cancel, one_zpow] at h4
  have h5 := congrArg (fun x => rootFlip (leftSub x)) h4
  change rootFlip (leftSub 1) = rootFlip (leftSub (yElem p q 2)) at h5
  rw [leftSub_yElem, leftSub_one, rootFlip_one, rootFlip_genP] at h5
  exact absurd h5 (by decide)

lemma LInf_ne_bot (h : Odd (p + q)) : LInf h ≠ ⊥ := by
  intro hbot
  obtain ⟨Y, hY⟩ := lift (yElem p q) (by
    rintro (_ | n)
    · exact Subsingleton.elim _ _
    · refine ext_op ?_ ?_ ?_
      · rw [rootFlip_castOpSucc, rootFlip_yElem, rootFlip_yElem]
      · rw [leftSub_castOpSucc, leftSub_yElem, leftSub_yElem, (cast_gen p q n).1]
      · rw [rightSub_castOpSucc, rightSub_yElem, rightSub_yElem, (cast_gen p q n).2])
  obtain ⟨F, hF⟩ := lift (fun n => match n with
      | 0 => 1
      | n + 1 => flipRoot n) (by
    rintro (_ | n)
    · exact Subsingleton.elim _ _
    · refine ext_op ?_ ?_ ?_
      · rw [rootFlip_castOpSucc, rootFlip_flipRoot, rootFlip_flipRoot]
      · rw [leftSub_castOpSucc, leftSub_flipRoot, leftSub_flipRoot, map_one]
      · rw [rightSub_castOpSucc, rightSub_flipRoot, rightSub_flipRoot, map_one])
  have hF' : ∀ n, truncOpHom (n + 1) F = flipRoot n := fun n => hF (n + 1)
  have hz : ∀ n, truncOpHom (n + 1) ((Y * F) ^ 2) = (((yK h n * fK h n) ^ 2 : KGroup p q (n + 1)) :
      AutOp (n + 1)) := by intro n; rw [map_pow, map_mul, hY, hF']; rfl
  have mem : ∀ (X : TreeAutOp) (x : ∀ n, KGroup p q (n + 1)),
      (∀ n, truncOpHom (n + 1) X = x n) → ∀ n, Commute ((yK h n * fK h n) ^ 2) (x n) := by
    intro X x hx n
    have h1 : ⁅(Y * F) ^ 2, X⁆ ∈ LInf h := mem_LInf.2 fun n =>
      ⟨⁅(yK h n * fK h n) ^ 2, x n⁆, Subgroup.commutator_mem_commutator (sq_mem_NN _ _)
        (Subgroup.mem_top _), by rw [map_commutatorElement, hz, hx]; rfl⟩
    rw [hbot, Subgroup.mem_bot] at h1
    have h2 := congrArg (truncOpHom (n + 1)) h1
    rw [map_commutatorElement, hz, hx, map_one] at h2
    exact commutatorElement_eq_one_iff_commute.1 (Subtype.ext h2)
  have h1 := mem Y (yK h) (fun n => hY _) 3
  have h2 := mem F (fK h) hF' 3
  apply LL_ne_bot h
  have hcen : (yK h 3 * fK h 3) ^ 2 ∈ Subgroup.center (KGroup p q 4) := by
    rw [Subgroup.mem_center_iff]
    intro u
    have hu : u ∈ Subgroup.closure {yK h 3, fK h 3} := closure_yf h 3 ▸ Subgroup.mem_top u
    have : Subgroup.closure {yK h 3, fK h 3} ≤
        Subgroup.centralizer {(yK h 3 * fK h 3) ^ 2} := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x (rfl | hx)
      · exact Subgroup.mem_centralizer_singleton_iff.2 h1.symm.eq
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact Subgroup.mem_centralizer_singleton_iff.2 h2.symm.eq
    exact Subgroup.mem_centralizer_singleton_iff.1 (this hu)
  have hN : NN (yK h 3) (fK h 3) ≤ Subgroup.center (KGroup p q 4) :=
    Subgroup.normalClosure_le_normal (by simpa using hcen)
  rw [LL, Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top,
    Subgroup.centralizer_univ]
  exact hN

/-- **`J_∞` is a weakly regular branch group.** `TreeAutOp` is the opposite group of the group of
tree automorphisms, and `Subgroup.unop` is the same set in the latter group. -/
theorem JInfty_weakly_regular_branch (h : Odd (p + q)) :
    TreeAut.IsWeaklyRegularBranch (JInftySubgroup p q).unop := by
  refine ⟨(LInf h).unop, fun n => ⟨fun v w => ?_⟩, fun x hx => LInf_le h hx, fun hb => ?_,
    fun x hx => ?_⟩
  · obtain ⟨g, hg, e⟩ := JInfty_transitive h n v w
    exact ⟨⟨MulOpposite.unop g, hg⟩, e⟩
  · refine LInf_ne_bot h (eq_bot_iff.2 fun x hx => ?_)
    have h1 : MulOpposite.unop x ∈ (LInf h).unop := hx
    rw [hb, Subgroup.mem_bot] at h1
    exact Subgroup.mem_bot.2 (MulOpposite.unop_injective h1)
  · rw [TreeAut.mem_branchingProduct_iff_firstLevelPerm] at hx
    have h0 : rootFlipInf (MulOpposite.op x) = 0 := by
      rw [rootFlipInf_def, MulOpposite.unop_op, hx.1]; rfl
    have hu : leftSubInf (MulOpposite.op x) ∈ LInf h := hx.2 0
    have hv : rightSubInf (MulOpposite.op x) ∈ LInf h := hx.2 1
    have hw : ∀ n, truncOpHom (n + 1) (MulOpposite.op x) =
        wreathMkOp 0 (truncOpHom n (leftSubInf (MulOpposite.op x)))
          (truncOpHom n (rightSubInf (MulOpposite.op x))) := by
      intro n
      rw [← leftSub_truncOpHom, ← rightSub_truncOpHom, ← h0, ← rootFlip_truncOpHom n,
        wreathMkOp_eta]
    change MulOpposite.op x ∈ LInf h
    refine mem_LInf.2 ?_
    rintro (_ | n)
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [hw, Subsingleton.elim (truncOpHom 0 (leftSubInf _)) 1,
        Subsingleton.elim (truncOpHom 0 (rightSubInf _)) 1, wreathMkOp_one]
      rfl
    · obtain ⟨u', hu', eu⟩ := mem_LInf.1 hu n
      obtain ⟨v', hv', ev⟩ := mem_LInf.1 hv n
      rw [hw, ← eu, ← ev]
      exact LL_pair h n hu' hv'

end KolGroup
