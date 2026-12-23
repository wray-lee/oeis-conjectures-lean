import Proofs.LehmerCob_Defs
import Proofs.LehmerCob_Tuple
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The coboundaries are pattern combinations

For a tuple `p` of positions of `σ` and a position `p i` there are three basic counts: the positions
before `p i`, the later positions with a smaller letter, and the later positions with a larger
letter. `mono n r d` is spanned by the products of at most `d` such counts. The summand of a
coboundary lies in `mono n r d` with `d + 1 = ∑ a + ∑ b`, because the terms of highest degree
cancel, and a product of `m` counts, summed over `p`, counts tuples of `r + m` positions.
-/

open Finset

namespace LehmerHomomesy

/-- A permutation together with `r` positions. -/
abbrev Pt (n r : ℕ) := Equiv.Perm (Fin n) × (Fin r → Fin n)

/-- The three relations between a position `p` and a position `q`: before, later and smaller, later
and larger. -/
def rel {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin 3) (p q : Fin n) : Prop :=
  (t = 0 ∧ q < p) ∨ (t = 1 ∧ p < q ∧ σ q < σ p) ∨ (t = 2 ∧ p < q ∧ σ p < σ q)

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin 3) (p q : Fin n) : Decidable (rel σ t p q) := by
  unfold rel; infer_instance

/-- The basic counts. -/
def cnt3 {n r : ℕ} (e : Fin r × Fin 3) (x : Pt n r) : ℤ :=
  ∑ q : Fin n, if rel x.1 e.2 (x.2 e.1) q then 1 else 0

theorem cnt3_zero {n r : ℕ} (i : Fin r) (x : Pt n r) : cnt3 (i, 0) x = ((x.2 i).1 : ℤ) := by
  rw [cnt3, sum_boole]
  simp only [rel, true_and, Fin.isValue, zero_ne_one, false_and, or_false, Fin.reduceEq]
  have h : (univ.filter fun q => q < x.2 i) = Iio (x.2 i) := by ext; simp
  rw [h, Fin.card_Iio]

theorem cnt3_one {n r : ℕ} (i : Fin r) (x : Pt n r) : cnt3 (i, 1) x = dig x.1 (x.2 i) := by
  rw [cnt3, sum_boole]
  simp only [rel, true_and, Fin.isValue, one_ne_zero, false_and, false_or, or_false, Fin.reduceEq]
  exact congrArg _ (card_lowSet x.1 (x.2 i))

theorem cnt3_two {n r : ℕ} (i : Fin r) (x : Pt n r) :
    cnt3 (i, 2) x = ((n - (x.2 i).1 : ℕ) : ℤ) - 1 - dig x.1 (x.2 i) := by
  rw [cnt3, sum_boole]
  simp only [rel, true_and, Fin.isValue, false_and, false_or, Fin.reduceEq]
  have h := card_highSet x.1 (x.2 i)
  have h1 := (lehmerCodeOf x.1 (x.2 i)).2
  have h2 := (x.2 i).2
  unfold highSet at h
  unfold dig
  rw [h]
  omega

/-- The products of at most `d` basic counts. -/
def monoSet (n r d : ℕ) : Set (Pt n r → ℤ) :=
  {f | ∃ m ≤ d, ∃ χ : Fin m → Fin r × Fin 3, f = fun x => ∏ e, cnt3 (χ e) x}

/-- The integer combinations of products of at most `d` basic counts. -/
def mono (n r d : ℕ) : Submodule ℤ (Pt n r → ℤ) := Submodule.span ℤ (monoSet n r d)

theorem mono_le {n r d d' : ℕ} (h : d ≤ d') : mono n r d ≤ mono n r d' :=
  Submodule.span_mono fun _ ⟨m, hm, χ, hf⟩ => ⟨m, hm.trans h, χ, hf⟩

theorem mul_mem_mono {n r d e : ℕ} {f g : Pt n r → ℤ} (hf : f ∈ mono n r d)
    (hg : g ∈ mono n r e) : f * g ∈ mono n r (d + e) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold mono at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, hm, χ, rfl⟩, _, ⟨m', hm', χ', rfl⟩, rfl⟩
  refine ⟨m + m', by omega, Fin.append χ χ', funext fun x => ?_⟩
  simp [Fin.prod_univ_add]

theorem const_mem_mono {n r : ℕ} (d : ℕ) (c : ℤ) : (fun _ => c : Pt n r → ℤ) ∈ mono n r d := by
  have h : (fun _ => 1 : Pt n r → ℤ) ∈ mono n r d :=
    Submodule.subset_span ⟨0, Nat.zero_le _, Fin.elim0, by simp⟩
  have h2 := Submodule.smul_mem (mono n r d) c h
  convert h2 using 1
  funext x; simp

theorem cnt3_mem_mono {n r : ℕ} (e : Fin r × Fin 3) : (cnt3 e : Pt n r → ℤ) ∈ mono n r 1 :=
  Submodule.subset_span ⟨1, le_rfl, fun _ => e, by simp⟩

theorem prod_mem_mono {n r : ℕ} (s : Finset (Fin r)) (d : Fin r → ℕ) (f : Fin r → Pt n r → ℤ)
    (hf : ∀ i, f i ∈ mono n r (d i)) : ∏ i ∈ s, f i ∈ mono n r (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const_mem_mono 0 1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_mono (hf i) ih

/-- The terms of highest degree cancel in a difference of products. -/
theorem prod_sub_prod_mem_mono {n r : ℕ} (d : Fin r → ℕ) (f g : Fin r → Pt n r → ℤ)
    (hf : ∀ i, f i ∈ mono n r (d i + 1)) (hg : ∀ i, g i ∈ mono n r (d i + 1))
    (hfg : ∀ i, f i - g i ∈ mono n r (d i)) (s : Finset (Fin r)) :
    ∀ e, ∑ i ∈ s, (d i + 1) ≤ e + 1 → ∏ i ∈ s, f i - ∏ i ∈ s, g i ∈ mono n r e := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e _; simp
  | insert i s hi ih =>
    intro e he
    rw [sum_insert hi] at he
    rw [prod_insert hi, prod_insert hi,
      show f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) by ring]
    refine Submodule.add_mem _
      (mono_le (by omega) (mul_mem_mono (hfg i) (prod_mem_mono s _ f hf))) ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    · have hj' := single_le_sum (f := fun i => d i + 1) (fun _ _ => Nat.zero_le _) hj
      exact mono_le (by omega) (mul_mem_mono (hg i) (ih (∑ i ∈ s, (d i + 1) - 1) (by omega)))

/-- `fall s` of the digit. -/
theorem fall_mem_mono {n r : ℕ} (i : Fin r) (s : ℕ) :
    (fun x => fall s (dig x.1 (x.2 i)) : Pt n r → ℤ) ∈ mono n r s := by
  induction s with
  | zero => simpa [fall] using const_mem_mono (n := n) (r := r) 0 1
  | succ s ih =>
    have h := mul_mem_mono ih (Submodule.sub_mem _ (cnt3_mem_mono (n := n) (i, 1))
      (const_mem_mono 1 (s : ℤ)))
    convert h using 1
    funext x
    simp only [Pi.mul_apply, Pi.sub_apply, cnt3_one, fall_succ]

/-- The value of `gB` at the digit has degree `b`. -/
theorem gB_mem_mono {n r : ℕ} (i : Fin r) (b : ℕ) :
    (fun x => gB (b + 2) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i)) : Pt n r → ℤ) ∈
      mono n r (b + 1 + 1) := by
  have h := mul_mem_mono (fall_mem_mono (n := n) i (b + 1))
    (Submodule.add_mem _ (cnt3_mem_mono (n := n) (i, 2)) (const_mem_mono 1 1))
  convert h using 1
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, cnt3_two, gB, show b + 2 - 1 = b + 1 from rfl]
  ring

/-- The change of `gB` under rotation has degree `b - 1`. -/
theorem gB_sub_mem_mono {n r : ℕ} (i : Fin r) (b : ℕ) :
    (fun x => gB (b + 2) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i) + 1) -
      gB (b + 2) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i)) : Pt n r → ℤ) ∈
      mono n r (b + 1) := by
  have h := mul_mem_mono (fall_mem_mono (n := n) i b)
    (Submodule.sub_mem _ (Submodule.smul_mem _ (b + 1 : ℤ) (cnt3_mem_mono (n := n) (i, 2)))
      (Submodule.sub_mem _ (cnt3_mem_mono (n := n) (i, 1)) (const_mem_mono 1 (b : ℤ))))
  convert h using 1
  funext x
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cnt3_two, cnt3_one, gB_add_one]

/-- The summand of the coboundary. -/
theorem summand_mem_mono {n r e : ℕ} (a b : Fin r → ℕ) (hb : ∀ i, 2 ≤ b i)
    (h : ∑ i, b i ≤ e + 1) :
    (fun x => ∏ i, ((x.2 i).1 : ℤ) ^ a i *
        gB (b i) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i) + 1) -
      ∏ i, ((x.2 i).1 : ℤ) ^ a i * gB (b i) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i)) :
      Pt n r → ℤ) ∈ mono n r (∑ i, a i + e) := by
  obtain ⟨d, rfl⟩ : ∃ d : Fin r → ℕ, b = fun i => d i + 2 :=
    ⟨fun i => b i - 2, funext fun i => (Nat.sub_add_cancel (hb i)).symm⟩
  have hp : ∀ (i : Fin r) (s : ℕ), (fun x => ((x.2 i).1 : ℤ) ^ s : Pt n r → ℤ) ∈ mono n r s := by
    intro i s
    induction s with
    | zero => simpa using const_mem_mono (n := n) (r := r) 0 1
    | succ s ih =>
      have h := mul_mem_mono ih (cnt3_mem_mono (n := n) (i, 0))
      convert h using 1
      funext x
      simp only [Pi.mul_apply, cnt3_zero, pow_succ]
  have hg := prod_sub_prod_mem_mono (n := n) (fun i => d i + 1)
    (fun i x => gB (d i + 2) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i) + 1))
    (fun i x => gB (d i + 2) ((n - (x.2 i).1 : ℕ) : ℤ) (dig x.1 (x.2 i)))
    (fun i => by
      have h := Submodule.add_mem _ (mono_le (Nat.le_succ _) (gB_sub_mem_mono (n := n) i (d i)))
        (gB_mem_mono (n := n) i (d i))
      convert h using 1
      funext x
      simp only [Pi.add_apply]
      ring)
    (fun i => gB_mem_mono i (d i)) (fun i => gB_sub_mem_mono i (d i)) univ e h
  have hall := mul_mem_mono (prod_mem_mono univ a _ fun i => hp i (a i)) hg
  convert hall using 1
  funext x
  simp only [Pi.mul_apply, Pi.sub_apply, Finset.prod_apply, prod_mul_distrib]
  ring

/-- A product of `m` basic counts, summed over increasing `r`-tuples, counts tuples of `r + m`
positions with a condition on their relative order. -/
theorem sum_prod_cnt3 {n r m : ℕ} (χ : Fin m → Fin r × Fin 3) (σ : Equiv.Perm (Fin n)) :
    ∃ G : GoodPred (r + m), (∀ (n' : ℕ) (σ' : Equiv.Perm (Fin n')) z, G.P n' σ' z ↔
        StrictMono (fun i => z (Fin.castAdd m i)) ∧
          ∀ e, rel σ' (χ e).2 (z (Fin.castAdd m (χ e).1)) (z (Fin.natAdd r e))) ∧
      ∑ p ∈ (univ : Finset (Fin r → Fin n)).filter (fun p => StrictMono p),
        ∏ e, cnt3 (χ e) (σ, p) = tupCount G σ := by
  classical
  refine ⟨⟨fun n' σ' z => StrictMono (fun i => z (Fin.castAdd m i)) ∧
      ∀ e, rel σ' (χ e).2 (z (Fin.castAdd m (χ e).1)) (z (Fin.natAdd r e)),
    fun σ' idx h z => ?_⟩, fun _ _ _ => Iff.rfl, ?_⟩
  · refine and_congr ⟨fun H i j hij => h.lt_iff_lt.mp (H hij), fun H i j hij => h (H hij)⟩
      (forall_congr' fun e => ?_)
    simp only [rel, Function.comp_apply, stdPerm_lt_iff, Function.Embedding.coeFn_mk, h.lt_iff_lt]
  · unfold tupCount
    dsimp only
    rw [← (Fin.appendEquiv r m).sum_comp, Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]
    by_cases hp : StrictMono p
    · simp only [hp, if_true, true_and]
      have h := prod_univ_sum (fun _ : Fin m => (univ : Finset (Fin n)))
        fun e q => if rel σ (χ e).2 (p (χ e).1) q then (1 : ℤ) else 0
      rw [Fintype.piFinset_univ] at h
      simp only [cnt3]
      rw [h]
      refine sum_congr rfl fun w _ => ?_
      rw [prod_boole]
      simp only [mem_univ, true_implies]
    · simp only [hp, if_false, false_and, sum_const_zero]

/-- **The coboundary is a pattern combination.** -/
theorem cob_mem_pattern_span {n r k : ℕ} (a b : Fin r → ℕ) (hb : ∀ i, 2 ≤ b i)
    (h : r + ∑ i, a i + ∑ i, b i ≤ k + 1) (hkn : k ≤ n) :
    ∃ (D : ℤ) (c : Equiv.Perm (Fin k) → ℤ), D ≠ 0 ∧
      ∀ σ : Equiv.Perm (Fin n), ∑ pat, c pat * (occClassical pat σ : ℤ) = D * cob a b σ := by
  classical
  -- the property is closed under integer combinations
  have key : ∀ d, r + d ≤ k → ∀ f ∈ mono n r d,
      ∃ (D : ℤ) (c : Equiv.Perm (Fin k) → ℤ), D ≠ 0 ∧ ∀ σ : Equiv.Perm (Fin n),
        ∑ pat, c pat * (occClassical pat σ : ℤ) =
          D * ∑ p ∈ (univ : Finset (Fin r → Fin n)).filter (fun p => StrictMono p), f (σ, p) := by
    intro d hd f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m, hm, χ, rfl⟩
      obtain ⟨G, hG, -⟩ := sum_prod_cnt3 (n := n) χ 1
      obtain ⟨c, hc⟩ := exists_coef_eq_tupCount (show r + m ≤ k by omega) hkn G
      refine ⟨DG n k (r + m), c, by exact_mod_cast (DG_pos hkn (by omega)).ne', fun σ => ?_⟩
      obtain ⟨G', hG', hs⟩ := sum_prod_cnt3 χ σ
      rw [hc, hs]
      congr 1
      exact sum_congr rfl fun z _ => if_congr ((hG n σ z).trans (hG' n σ z).symm) rfl rfl
    · exact ⟨1, 0, one_ne_zero, fun σ => by simp⟩
    · rintro f g _ _ ⟨D, c, hD, hc⟩ ⟨D', c', hD', hc'⟩
      refine ⟨D * D', fun τ => D' * c τ + D * c' τ, mul_ne_zero hD hD', fun σ => ?_⟩
      simp only [Pi.add_apply, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hc, hc']
      ring
    · rintro q f _ ⟨D, c, hD, hc⟩
      refine ⟨D, fun τ => q * c τ, hD, fun σ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hc]
      ring
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, 0, one_ne_zero, fun σ => by simp [cob, pot, potC]⟩
  have hbs : r * 2 ≤ ∑ i, b i := by simpa using sum_le_sum fun i (_ : i ∈ univ) => hb i
  obtain ⟨D, c, hD, hc⟩ := key (∑ i, a i + (∑ i, b i - 1)) (by omega) _
    (summand_mem_mono (n := n) a b hb (by omega))
  refine ⟨D, c, hD, fun σ => ?_⟩
  rw [hc, cob_eq a hb, potC, potC, ← sum_sub_distrib]

end LehmerHomomesy
