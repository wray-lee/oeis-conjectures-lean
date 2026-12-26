import Proofs.KgAlg
import Papers.arxiv_2605_14234.SubgroupAndOrder
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination

/-!
# Conjecture 1 of MacAulay: `J_n = K_n` if `p + q` is odd

The definitions of the groups are those of the formalization of arXiv:2605.14234 in
google-deepmind/formal-papers-2026.
-/

namespace KolGroup

open Papers.arxiv_2605_14234
open scoped commutatorElement

/-- The pair `(u, v)` as an automorphism that fixes the first level. -/
def pair (n : ℕ) : AutOp n × AutOp n →* AutOp (n + 1) where
  toFun x := wreathMkOp 0 x.1 x.2
  map_one' := wreathMkOp_one n
  map_mul' x w := (wreathMkOp_zero_mul 0 x.1 x.2 w.1 w.2).symm

lemma pow_two_pow (n : ℕ) (g : AutOp n) : g ^ 2 ^ n = 1 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have h0 : rootFlip (g ^ 2) = 0 := by
      rw [pow_two, rootFlip_mul]; generalize rootFlip g = x; revert x; decide
    have h1 : g ^ 2 = pair n (leftSub (g ^ 2), rightSub (g ^ 2)) := by
      conv_lhs => rw [← wreathMkOp_eta (g ^ 2), h0]
      rfl
    rw [pow_succ', pow_mul, h1, ← map_pow]
    have : (leftSub (g ^ 2), rightSub (g ^ 2)) ^ 2 ^ n = 1 := Prod.ext (ih _) (ih _)
    rw [this, map_one]

lemma flip_conj (n : ℕ) (u v : AutOp n) :
    flipRoot n * pair n (u, v) * flipRoot n = pair n (v, u) := by
  change wreathMkOp 1 1 1 * wreathMkOp 0 u v * wreathMkOp 1 1 1 = wreathMkOp 0 v u
  rw [wreathMkOp_one_mul, show (1 + 0 : ZMod 2) = 1 by decide, wreathMkOp_one_mul,
    show (1 + 1 : ZMod 2) = 0 by decide]
  simp

lemma flip_mul_flip (n : ℕ) : flipRoot n * flipRoot n = 1 := by rw [← pow_two, flipRoot_sq]

variable {p q : ℕ}

/-- An odd number is invertible modulo a power of two. -/
lemma exists_inv {a : ℤ} (ha : Odd a) (n : ℕ) : ∃ c e : ℤ, c * a = 1 + ((2 ^ n : ℕ) : ℤ) * e := by
  have h : IsCoprime a ((2 ^ n : ℕ) : ℤ) := by
    obtain ⟨t, rfl⟩ := ha
    have h2 : IsCoprime (2 * t + 1) 2 := ⟨1, -t, by ring⟩
    push_cast
    exact h2.pow_right
  obtain ⟨c, e, h⟩ := h
  exact ⟨c, -e, by linarith⟩

lemma odd_sub (h : Odd (p + q)) : Odd ((p : ℤ) - q) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨(t : ℤ) - q, by have : (p : ℤ) + q = 2 * t + 1 := by exact_mod_cast ht
                         linarith⟩

lemma y_mem (h : Odd (p + q)) (n : ℕ) : yElem p q (n + 1) ∈ KGroup p q (n + 1) := by
  obtain ⟨c, e, hc⟩ := exists_inv (odd_sub h) (n + 1)
  have := y_pow_eq (p := (p : ℤ)) (q := (q : ℤ)) (y := yElem p q (n + 1)) (flip_mul_flip n) c
    ((2 ^ (n + 1) : ℕ) : ℤ) (by rw [zpow_natCast]; exact pow_two_pow _ _) ⟨e, hc⟩
  rw [zpow_natCast, zpow_natCast, ← genP_eq_yElem_pow_mul_flipRoot,
    ← genQ_eq_yElem_pow_mul_flipRoot] at this
  rw [← this]
  exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ (genP_mem_KGroup _ _ _)
    (Subgroup.inv_mem _ (genQ_mem_KGroup _ _ _))) _

lemma f_mem (h : Odd (p + q)) (n : ℕ) : flipRoot n ∈ KGroup p q (n + 1) := by
  have := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (y_mem h n) p))
    (genP_mem_KGroup p q (n + 1))
  rwa [genP_eq_yElem_pow_mul_flipRoot, inv_mul_cancel_left] at this

/-- `y` as an element of `K_{n+1}`. -/
def yK (h : Odd (p + q)) (n : ℕ) : KGroup p q (n + 1) := ⟨yElem p q (n + 1), y_mem h n⟩

/-- The root flip as an element of `K_{n+1}`. -/
def fK (h : Odd (p + q)) (n : ℕ) : KGroup p q (n + 1) := ⟨flipRoot n, f_mem h n⟩

lemma fK_sq (h : Odd (p + q)) (n : ℕ) : fK h n * fK h n = 1 := Subtype.ext (flip_mul_flip n)

lemma yK_pow (h : Odd (p + q)) (n : ℕ) : yK h n ^ ((2 ^ (n + 1) : ℕ) : ℤ) = 1 := by
  rw [zpow_natCast]; exact Subtype.ext (pow_two_pow _ _)

lemma genP_eq (h : Odd (p + q)) (n : ℕ) :
    ((yK h n ^ (p : ℤ) * fK h n : KGroup p q (n + 1)) : AutOp (n + 1)) = genP p q (n + 1) := by
  rw [zpow_natCast, genP_eq_yElem_pow_mul_flipRoot]; rfl

lemma genQ_eq (h : Odd (p + q)) (n : ℕ) :
    ((yK h n ^ (q : ℤ) * fK h n : KGroup p q (n + 1)) : AutOp (n + 1)) = genQ p q (n + 1) := by
  rw [zpow_natCast, genQ_eq_yElem_pow_mul_flipRoot]; rfl

lemma closure_yf (h : Odd (p + q)) (n : ℕ) : Subgroup.closure {yK h n, fK h n} = ⊤ := by
  have hy : yK h n ∈ Subgroup.closure {yK h n, fK h n} := Subgroup.subset_closure (by simp)
  have hf : fK h n ∈ Subgroup.closure {yK h n, fK h n} := Subgroup.subset_closure (by simp)
  have : KGroup p q (n + 1) ≤ (Subgroup.closure {yK h n, fK h n}).map (Subgroup.subtype _) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (rfl | hx)
    · exact ⟨_, Subgroup.mul_mem _ (Subgroup.zpow_mem _ hy p) hf, genP_eq h n⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨_, Subgroup.mul_mem _ (Subgroup.zpow_mem _ hy q) hf, genQ_eq h n⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  obtain ⟨w, hw, rfl⟩ := this hx
  exact hw

/-- Pairs of elements of `K_{n+1}` as automorphisms. -/
def pairK (p q n : ℕ) : KGroup p q (n + 1) × KGroup p q (n + 1) →* AutOp (n + 2) :=
  (pair (n + 1)).comp ((Subgroup.subtype _).prodMap (Subgroup.subtype _))

/-- The stabilizer of the first level in `K_{n+2}`. -/
def HK (p q n : ℕ) : Subgroup (KGroup p q (n + 1) × KGroup p q (n + 1)) :=
  (KGroup p q (n + 2)).comap (pairK p q n)

/-- The subgroup `L` of `K_{n+2}`, as a group of pairs. -/
def HL (h : Odd (p + q)) (n : ℕ) : Subgroup (KGroup p q (n + 1) × KGroup p q (n + 1)) :=
  ((LL (yK h (n + 1)) (fK h (n + 1))).map (Subgroup.subtype _)).comap (pairK p q n)

lemma mem_HL {h : Odd (p + q)} {n : ℕ} {x : KGroup p q (n + 1) × KGroup p q (n + 1)}
    (w : KGroup p q (n + 2)) (hw : (w : AutOp (n + 2)) = pairK p q n x) :
    x ∈ HL h n ↔ w ∈ LL (yK h (n + 1)) (fK h (n + 1)) := by
  constructor
  · rintro ⟨w', hw', e⟩
    have : w' = w := Subtype.ext (e.trans hw.symm)
    exact this ▸ hw'
  · intro hx
    exact ⟨w, hx, hw⟩

lemma HL_le (h : Odd (p + q)) (n : ℕ) : HL h n ≤ HK p q n := by
  rintro x ⟨w, -, e⟩
  change pairK p q n x ∈ KGroup p q (n + 2)
  rw [← e]
  exact w.2

lemma pairK_swap (n : ℕ) (u v : KGroup p q (n + 1)) :
    pairK p q n (v, u) = flipRoot (n + 1) * pairK p q n (u, v) * flipRoot (n + 1) :=
  (flip_conj (n + 1) (u : AutOp (n + 1)) (v : AutOp (n + 1))).symm

/-- The root flip as a character. -/
def chi (p q n : ℕ) : KGroup p q (n + 1) →* Multiplicative (ZMod 2) :=
  (rootFlipHom n).comp (Subgroup.subtype _)

lemma chi_y (h : Odd (p + q)) (n : ℕ) : chi p q n (yK h n) = 1 :=
  congrArg Multiplicative.ofAdd (rootFlip_yElem p q n)

lemma chi_f (h : Odd (p + q)) (n : ℕ) : chi p q n (fK h n) ≠ 1 := by
  have : chi p q n (fK h n) = Multiplicative.ofAdd (1 : ZMod 2) :=
    congrArg Multiplicative.ofAdd (rootFlip_flipRoot n)
  rw [this]; decide

lemma chi_pairK {n : ℕ} {x : KGroup p q (n + 1) × KGroup p q (n + 1)} (hx : x ∈ HK p q n) :
    chi p q (n + 1) ⟨pairK p q n x, hx⟩ = 1 :=
  congrArg Multiplicative.ofAdd (rootFlip_wreathMkOp (n := n + 1) 0 x.1 x.2)

lemma base_eq (h : Odd (p + q)) (n : ℕ) :
    pairK p q n (yK h n ^ (p : ℤ) * fK h n, yK h n ^ (q : ℤ) * fK h n) = yElem p q (n + 2) := by
  change wreathMkOp 0 _ _ = _
  rw [yElem_succ]
  exact congrArg₂ _ (genP_eq h n) (genQ_eq h n)

lemma next (h : Odd (p + q)) (n : ℕ) :
    Next (yK h n) (fK h n) (p : ℤ) (q : ℤ) (HK p q n) (HL h n) where
  base := by
    change pairK p q n _ ∈ KGroup p q (n + 2)
    rw [base_eq]; exact y_mem h (n + 1)
  swap u v hx := by
    change pairK p q n _ ∈ KGroup p q (n + 2)
    rw [pairK_swap]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (f_mem h _) hx) (f_mem h _)
  swapL u v hx := by
    have hK : pairK p q n (u, v) ∈ KGroup p q (n + 2) := HL_le h n hx
    rw [mem_HL ⟨_, hK⟩ rfl] at hx
    have hi : (fK h (n + 1))⁻¹ = fK h (n + 1) := inv_eq_of_mul_eq_one_left (fK_sq h _)
    have := (inferInstance : (LL (yK h (n + 1)) (fK h (n + 1))).Normal).conj_mem _ hx
      (fK h (n + 1))
    rw [hi] at this
    exact (mem_HL _ (pairK_swap n u v).symm).2 this
  comm x hx w hw := by
    refine (mem_HL ⁅(⟨pairK p q n x, hx⟩ : KGroup p q (n + 2)), ⟨pairK p q n w, hw⟩⁆ ?_).2
      (comm_mem_LL (fK_sq h _) (closure_yf h _) (chi p q (n + 1)) (chi_y h _) (chi_f h _)
        (chi_pairK hx) (chi_pairK hw))
    rw [map_commutatorElement]; rfl
  conj x hx w hw := by
    have hK : pairK p q n x ∈ KGroup p q (n + 2) := HL_le h n hx
    rw [mem_HL ⟨_, hK⟩ rfl] at hx
    refine (mem_HL ((⟨pairK p q n w, hw⟩ : KGroup p q (n + 2)) * ⟨_, hK⟩ *
      (⟨pairK p q n w, hw⟩ : KGroup p q (n + 2))⁻¹) ?_).2
      ((inferInstance : (LL (yK h (n + 1)) (fK h (n + 1))).Normal).conj_mem _ hx _)
    rw [map_mul, map_mul, map_inv]; rfl

lemma hab (h : Odd (p + q)) (n : ℕ) :
    Subgroup.closure {yK h n ^ (p : ℤ) * fK h n, yK h n ^ (q : ℤ) * fK h n} = ⊤ := by
  obtain ⟨c, e, hc⟩ := exists_inv (odd_sub h) (n + 1)
  exact gen (fK_sq h n) (closure_yf h n) c _ (yK_pow h n) ⟨e, hc⟩

lemma right_mem (h : Odd (p + q)) (n : ℕ) : ∀ z ∈ NN (yK h n) (fK h n), (1, z) ∈ HK p q n := by
  intro z hz
  obtain ⟨c, e, hc⟩ := exists_inv (odd_sub h) (n + 1)
  have hs : Odd ((p : ℤ) + q) := by exact_mod_cast h
  obtain ⟨d, e', hd⟩ := exists_inv hs (n + 1)
  exact (next h n).right_mem (fK_sq h n) (closure_yf h n) c d _ (yK_pow h n) ⟨e, hc⟩
    ⟨e', by rw [mul_comm]; exact hd⟩ hz

/-- The new `(y f) ^ 2` as a pair. -/
lemma zeta_eq (h : Odd (p + q)) (n : ℕ) :
    (((yK h (n + 1) * fK h (n + 1)) ^ 2 : KGroup p q (n + 2)) : AutOp (n + 2)) =
      pairK p q n ((yK h n ^ (p : ℤ) * fK h n, yK h n ^ (q : ℤ) * fK h n) *
        (yK h n ^ (q : ℤ) * fK h n, yK h n ^ (p : ℤ) * fK h n)) := by
  rw [map_mul, pairK_swap n (yK h n ^ (p : ℤ) * fK h n), base_eq]
  change (yElem p q (n + 2) * flipRoot (n + 1)) ^ 2 = _
  rw [pow_two]; simp only [mul_assoc]

/-- The orders of `(y f) ^ 2` and `y` modulo `L`. -/
lemma orders (h : Odd (p + q)) (n : ℕ) :
    ((yK h n * fK h n) ^ 2) ^ 2 ^ (n / 2) ∈ LL (yK h n) (fK h n) ∧
    yK h n ^ 2 ^ ((n + 1) / 2) ∈ LL (yK h n) (fK h n) := by
  induction n with
  | zero =>
    have h1 : yK h 0 = 1 := Subtype.ext (yElem_one p q)
    rw [h1, one_mul, pow_two, fK_sq, one_pow]
    exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : yK h 0 = 1 := Subtype.ext (yElem_one p q)
        have : (yK h (0 + 1) * fK h (0 + 1)) ^ 2 = 1 := by
          apply Subtype.ext
          rw [zeta_eq, h1]
          simp only [one_zpow, one_mul, Prod.mk_mul_mk, fK_sq]
          exact map_one _
        rw [this, one_pow]
        exact Subgroup.one_mem _
      · obtain ⟨m, hm⟩ : ∃ m, 2 ^ ((n + 1) / 2) = 2 * 2 ^ m :=
          ⟨(n + 1) / 2 - 1, by rw [← pow_succ']; congr 1; omega⟩
        rw [hm] at ih2 ⊢
        refine (mem_HL _ ?_).1 ((next h n).second (HL_le h n) (fK_sq h n) (by exact_mod_cast h)
          (hab h n) (right_mem h n) (2 ^ m) ?_ ih2)
        · rw [map_pow, ← zeta_eq]; rfl
        · rw [← hm]
          have : 2 ^ ((n + 1) / 2) = 2 ^ (n / 2) * 2 ^ ((n + 1) / 2 - n / 2) := by
            rw [← pow_add]; congr 1; omega
          rw [this, pow_mul]
          exact Subgroup.pow_mem _ ih1 _
    · have e : 2 ^ ((n + 1 + 1) / 2) = 2 * 2 ^ (n / 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      refine (mem_HL _ ?_).1 ((next h n).first (HL_le h n) (fK_sq h n) (hab h n) (right_mem h n)
        (2 ^ (n / 2)) ih1).1
      rw [map_pow, base_eq]; rfl

/-- `L × L ≤ L`: the property that makes the limit group weakly regular branch. -/
lemma LL_pair (h : Odd (p + q)) (n : ℕ) {u v : KGroup p q (n + 1)}
    (hu : u ∈ LL (yK h n) (fK h n)) (hv : v ∈ LL (yK h n) (fK h n)) :
    ∃ w ∈ LL (yK h (n + 1)) (fK h (n + 1)),
      (w : AutOp (n + 2)) = wreathMkOp 0 (u : AutOp (n + 1)) (v : AutOp (n + 1)) := by
  obtain ⟨w, hw, e⟩ := (next h n).pair_mem (hab h n) (right_mem h n) hu hv
  exact ⟨w, hw, e⟩

/-- `Δ` on `K_n`. -/
def del (h : Odd (p + q)) (n : ℕ) : KGroup p q (n + 1) →* Dih (2 ^ ((n + 1) / 2)) :=
  (deltaHom p q h (n + 1)).comp (Subgroup.inclusion (KGroup_le_JGroup p q h (n + 1)))

lemma del_y (h : Odd (p + q)) (n : ℕ) : del h n (yK h n) =
    mkDih 0 ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))) :=
  deltaVal_yElem h (Nat.succ_pos n)

lemma del_f (h : Odd (p + q)) (n : ℕ) : del h n (fK h n) = mkDih 1 0 := deltaVal_flipRoot p q n

lemma del_NN (h : Odd (p + q)) (n : ℕ) : NN (yK h n) (fK h n) ≤ (del h n).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rw [Set.singleton_subset_iff]
  change del h n _ = 1
  rw [map_pow, map_mul, del_y, del_f, pow_two, mkDih_mul, mkDih_mul]
  refine ext_dih ?_ ?_
  · simp; decide
  · simp

/-- The kernel of `Δ` on `K_n` is `N`. -/
lemma del_ker (h : Odd (p + q)) (n : ℕ) {z : KGroup p q (n + 1)} (hz : del h n z = 1) :
    z ∈ NN (yK h n) (fK h n) := by
  have hχ : chi p q n z = 1 := by
    have h1 := congrArg dihF hz
    have h2 : dihF (del h n z) = rootFlip (z : AutOp (n + 1)) := rootFlip_eq_dihF_deltaVal p q n _
    rw [h2] at h1
    exact congrArg Multiplicative.ofAdd h1
  rcases normal_form (fK_sq h n) (closure_yf h n) (chi p q n) (chi_y h n) z with
    ⟨_, i, j, e⟩ | ⟨e, _⟩
  swap
  · exact absurd (e.symm.trans hχ) (chi_f h n)
  have hj : ((yK h n * fK h n) ^ 2) ^ j ∈ NN (yK h n) (fK h n) :=
    Subgroup.zpow_mem _ (sq_mem_NN _ _) j
  have hl : (yK h n ^ i * ((yK h n * fK h n) ^ 2) ^ j)⁻¹ * z ∈ NN (yK h n) (fK h n) :=
    LL_le_NN _ _ (QuotientGroup.eq.1 e.symm)
  have hi : del h n (yK h n ^ i) = 1 := by
    have h1 : del h n _ = 1 := del_NN h n hl
    have h2 : del h n _ = 1 := del_NN h n hj
    rw [map_mul, hz, mul_one, map_inv, inv_eq_one, map_mul, h2, mul_one] at h1
    exact h1
  have hy : yK h n ^ i ∈ NN (yK h n) (fK h n) := by
    rw [map_zpow, del_y] at hi
    have h3 : mkDih 0 ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))) ^ i
        = mkDih 0 ((i : ZMod (2 ^ ((n + 1) / 2))) *
          ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2))))) := by
      have : ∀ x : ZMod (2 ^ ((n + 1) / 2)), (mkDih 0 x : Dih _)
          = SemidirectProduct.inl (Multiplicative.ofAdd x) := fun x => rfl
      rw [this, this, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]
    rw [h3] at hi
    have h4 := congrArg dihX hi
    rw [dihX_mkDih] at h4
    have h5 : ((i * ((p : ℤ) - q) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) = 0 := by
      push_cast; exact h4
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
    obtain ⟨c, e', hc⟩ := exists_inv (odd_sub h) ((n + 1) / 2)
    have h6 : ((2 ^ ((n + 1) / 2) : ℕ) : ℤ) ∣ i := by
      have h7 : i = c * (i * ((p : ℤ) - q)) - ((2 ^ ((n + 1) / 2) : ℕ) : ℤ) * (e' * i) := by
        linear_combination (-i) * hc
      rw [h7]
      exact dvd_sub (Dvd.dvd.mul_left h5 _) (dvd_mul_right _ _)
    obtain ⟨t, rfl⟩ := h6
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem _ (LL_le_NN _ _ (orders h n).2) _
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hy hj) hl
  rwa [mul_inv_cancel_left] at this

/-- **MacAulay's Conjecture 1**, inductive form. -/
theorem JGroup_le (h : Odd (p + q)) (n : ℕ) : JGroup p q h (n + 1) ≤ KGroup p q (n + 1) := by
  induction n with
  | zero => exact (KGroup_eq_JGroup_one h).ge
  | succ n ih =>
    rcases n with _ | n
    · exact (KGroup_eq_JGroup_two h).ge
    -- elements that fix the first level
    have key : ∀ g ∈ JGroup p q h (n + 3), rootFlip g = 0 → g ∈ KGroup p q (n + 3) := by
      intro g hg h0
      obtain ⟨hu, hv, hD⟩ := (isInJ_succ_three g).1 hg
      have hu' := ih hu
      have hv' := ih hv
      obtain ⟨v', hx⟩ := (next h (n + 1)).proj (hab h (n + 1)) ⟨leftSub g, hu'⟩
      have hx' : wreathMkOp 0 (leftSub g) (v' : AutOp (n + 2)) ∈ KGroup p q (n + 3) := hx
      have hJ := (isInJ_succ_three _).1 (KGroup_le_JGroup p q h (n + 3) hx')
      rw [leftSub_wreathMkOp, rightSub_wreathMkOp] at hJ
      have e : deltaVal p q (n + 2) (rightSub g) = deltaVal p q (n + 2) (v' : AutOp (n + 2)) :=
        (phiDih_involutive p q _).injective (hD.symm.trans hJ.2.2)
      have hz : del h (n + 1) (v'⁻¹ * ⟨rightSub g, hv'⟩) = 1 := by
        rw [map_mul, map_inv, inv_mul_eq_one]
        exact e.symm
      have hm := (HK p q (n + 1)).mul_mem hx (right_mem h (n + 1) _ (del_ker h (n + 1) hz))
      have hm' : pairK p q (n + 1) _ ∈ KGroup p q (n + 3) := hm
      have e2 : pairK p q (n + 1) ((⟨leftSub g, hu'⟩, v') * (1, v'⁻¹ * ⟨rightSub g, hv'⟩)) = g := by
        have : (((⟨leftSub g, hu'⟩, v') : KGroup p q (n + 2) × KGroup p q (n + 2)) *
            (1, v'⁻¹ * ⟨rightSub g, hv'⟩)) = (⟨leftSub g, hu'⟩, ⟨rightSub g, hv'⟩) :=
          Prod.ext (mul_one _) (mul_inv_cancel_left _ _)
        rw [this]
        change wreathMkOp 0 (leftSub g) (rightSub g) = g
        conv_rhs => rw [← wreathMkOp_eta g, h0]
      rwa [e2] at hm'
    intro g hg
    rcases (by generalize rootFlip g = x; revert x; decide : rootFlip g = 0 ∨ rootFlip g = 1) with
      h0 | h0
    · exact key g hg h0
    · have := key (g * flipRoot (n + 2)) (Subgroup.mul_mem _ hg
        (KGroup_le_JGroup p q h (n + 3) (f_mem h (n + 2)))) (by
          rw [rootFlip_mul, h0, rootFlip_flipRoot]; decide)
      have := Subgroup.mul_mem _ this (f_mem h (n + 2))
      rwa [mul_assoc, flip_mul_flip, mul_one] at this

/-- **MacAulay's Conjecture 1** (arXiv:2605.14234), as stated in the formalization of the paper in
google-deepmind/formal-papers-2026. -/
theorem macaulay_conjecture : EqualSubgroupsConjecture := by
  intro p q _ _ h n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact le_antisymm (KGroup_le_JGroup p q h (n + 1)) (JGroup_le h n)

/-- The order of `K_n`. -/
theorem card_KGroup (h : Odd (p + q)) (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (KGroup p q n) = 2 ^ jGroupExp n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [le_antisymm (KGroup_le_JGroup p q h (n + 1)) (JGroup_le h n)]
  exact natCard_JGroup_eq_two_pow_jGroupExp h (n + 1)

end KolGroup
