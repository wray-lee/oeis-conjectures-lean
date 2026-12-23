import Proofs.LehmerCob_Defs
import Proofs.LehmerCob_Fd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Ring

/-!
# Linear independence of the coboundaries

`CobIndex k` consists of the triples `(r, a, b)` with `1 ≤ r`, `b i ≥ 2`, and
`r + ∑ a + ∑ b ≤ k + 1`. For `n ≥ (k + 2) ^ 2` a rational combination of the coboundaries
`cob a b` that is constant on `S_n` has all coefficients `0` (`cob_indep`).

Take the largest `r` with a nonzero coefficient and a tuple `P` of `r` positions. The mixed
difference of the relation in the digits at `P` only sees the terms at `P` itself (`potC_mix`).
It says that a combination of products of `dB (b i)` is invariant under the diagonal shift, so its
coefficients vanish (`mu_eq_zero`). They are polynomials in the positions, and varying `P` shows
that every coefficient of the relation is `0` (`lam_eq_zero`).
-/

open Finset

namespace LehmerHomomesy

/-- `∑_S (-1)^{r-|S|} ∏_i (if i ∈ S then u_i else v_i) = ∏_i (u_i - v_i)`. -/
theorem alt_prod {r : ℕ} (u v : Fin r → ℤ) :
    ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : ℤ) ^ (r - S.card) *
        ∏ i, (if i ∈ S then u i else v i) =
      ∏ i, (u i - v i) := by
  classical
  -- `Finset.prod_sub` with `t = univ \ S` (the complement), sign `(-1)^{r-|S|}`.
  have h := Finset.prod_sub (s := (Finset.univ : Finset (Fin r))) u v
  rw [h]
  apply Finset.sum_bij (fun S _ => Finset.univ \ S)
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact Finset.sdiff_subset
  · intro S₁ _ S₂ _ hij
    have : Finset.univ \ S₁ = Finset.univ \ S₂ := hij
    have := congrArg (fun T => Finset.univ \ T) this
    simpa using this
  · intro T hT
    refine ⟨Finset.univ \ T, by
      rw [Finset.mem_powerset]; exact Finset.sdiff_subset, ?_⟩
    rw [Finset.mem_powerset] at hT
    have hTT : Finset.univ \ (Finset.univ \ T) = T := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rw [hTT]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hSeq : Finset.univ \ (Finset.univ \ S) = S := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    have hcard : r - S.card = (Finset.univ \ S).card := by
      rw [Finset.card_sdiff]
      simp only [Finset.card_univ, Fintype.card_fin]
      have hinter : S ∩ Finset.univ = S := by simp
      rw [hinter]
    rw [Finset.prod_ite]
    have h1 : (Finset.univ.filter (fun i : Fin r => i ∈ S)) = S := by simp
    have h2 : (Finset.univ.filter (fun i : Fin r => i ∉ S)) = Finset.univ \ S :=
      Finset.filter_notMem_eq_sdiff
    rw [h1, h2, hcard, ← hSeq, hSeq]
    have e1 : (-1 : ℤ) ^ (Finset.univ \ S).card *
        ((∏ x ∈ S, u x) * ∏ x ∈ Finset.univ \ S, v x) =
        ((-1) ^ (Finset.univ \ S).card * ∏ i ∈ S, u i) * ∏ i ∈ Finset.univ \ S, v i := by
      ring
    rw [e1, hSeq]

/-- Mixed difference of `potC` over the coordinates of `P`.  For `r < R` the
alternating sum vanishes; for `r = R` it is the product of the differences
of `gB` at `v (P i)` and `u (P i)`, weighted by `(P i) ^ a i`. -/
theorem potC_mix {n r R : ℕ} {a b : Fin r → ℕ} (hr : r ≤ R)
    {P : Fin R → Fin n} (hP : StrictMono P) (u v : Fin n → ℤ) :
    ∑ S ∈ (Finset.univ : Finset (Fin R)).powerset, (-1 : ℤ) ^ (R - S.card) *
        potC a b (fun q => if ∃ i, P i = q ∧ i ∈ S then v q else u q) =
      if h : r = R then ∏ i, ((P (Fin.cast h i)).1 : ℤ) ^ a i *
        (gB (b i) ((n - (P (Fin.cast h i)).1 : ℕ) : ℤ) (v (P (Fin.cast h i))) -
          gB (b i) ((n - (P (Fin.cast h i)).1 : ℕ) : ℤ) (u (P (Fin.cast h i)))) else 0 := by
  classical
  -- Abbreviation for the mixed digit vector.
  set mix : Finset (Fin R) → Fin n → ℤ :=
    fun S q => if ∃ i, P i = q ∧ i ∈ S then v q else u q with hmix
  -- The alternating sum over `S` of one `p`-term vanishes if some `P i₀` is missed by `p`.
  have hzero : ∀ (p : Fin r → Fin n) (i₀ : Fin R), (∀ j, p j ≠ P i₀) →
      ∑ S ∈ (Finset.univ : Finset (Fin R)).powerset, (-1 : ℤ) ^ (R - S.card) *
        ∏ j, ((p j).1 : ℤ) ^ a j * gB (b j) ((n - (p j).1 : ℕ) : ℤ) (mix S (p j)) = 0 := by
    intro p i₀ hi₀
    have hmixinv : ∀ (S : Finset (Fin R)) (j : Fin r), mix (if i₀ ∈ S then S.erase i₀ else insert i₀ S) (p j) =
        mix S (p j) := by
      intro S j
      have hiff : (∃ i, P i = p j ∧ i ∈ (if i₀ ∈ S then S.erase i₀ else insert i₀ S)) ↔
          (∃ i, P i = p j ∧ i ∈ S) := by
        constructor
        · rintro ⟨i, hPi, hiS⟩
          have hine : i ≠ i₀ := by
            rintro rfl; exact hi₀ j hPi.symm
          refine ⟨i, hPi, ?_⟩
          by_cases hmem : i₀ ∈ S <;> simp [hmem, Finset.mem_erase, Finset.mem_insert, hine] at hiS ⊢ <;> tauto
        · rintro ⟨i, hPi, hiS⟩
          have hine : i ≠ i₀ := by
            rintro rfl; exact hi₀ j hPi.symm
          refine ⟨i, hPi, ?_⟩
          by_cases hmem : i₀ ∈ S <;> simp [hmem, Finset.mem_erase, Finset.mem_insert, hine, hiS]
      unfold mix
      by_cases hc : ∃ i, P i = p j ∧ i ∈ S
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
    have htoggle_mem : ∀ S : Finset (Fin R), (if i₀ ∈ S then S.erase i₀ else insert i₀ S) ∈
        (Finset.univ : Finset (Fin R)).powerset := by
      intro S
      rw [Finset.mem_powerset]
      exact Finset.subset_univ _
    have htoggle_inv : ∀ S : Finset (Fin R),
        (if i₀ ∈ (if i₀ ∈ S then S.erase i₀ else insert i₀ S)
          then (if i₀ ∈ S then S.erase i₀ else insert i₀ S).erase i₀
          else insert i₀ (if i₀ ∈ S then S.erase i₀ else insert i₀ S)) = S := by
      intro S
      by_cases hmem : i₀ ∈ S
      · have h1 : i₀ ∉ S.erase i₀ := Finset.notMem_erase i₀ S
        simp only [hmem, if_true, h1, if_false]
        exact Finset.insert_erase hmem
      · have h2 : i₀ ∈ insert i₀ S := Finset.mem_insert_self i₀ S
        simp only [hmem, if_false, h2, if_true]
        exact Finset.erase_insert hmem
    have htoggle_ne : ∀ S : Finset (Fin R),
        (if i₀ ∈ S then S.erase i₀ else insert i₀ S) ≠ S := by
      intro S heq
      by_cases hmem : i₀ ∈ S
      · rw [if_pos hmem] at heq
        have hmem2 : i₀ ∈ S.erase i₀ := heq.symm ▸ hmem
        exact Finset.notMem_erase i₀ S hmem2
      · rw [if_neg hmem] at heq
        have hmem2 : i₀ ∈ S := heq.symm ▸ Finset.mem_insert_self i₀ S
        exact hmem hmem2
    apply Finset.sum_involution (fun S _ => if i₀ ∈ S then S.erase i₀ else insert i₀ S)
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hcardR : S.card ≤ R := by
        have := Finset.card_le_card hS
        simpa using this
      have hprodeq : ∏ j, ((p j).1 : ℤ) ^ a j *
            gB (b j) ((n - (p j).1 : ℕ) : ℤ)
              (mix (if i₀ ∈ S then S.erase i₀ else insert i₀ S) (p j)) =
          ∏ j, ((p j).1 : ℤ) ^ a j * gB (b j) ((n - (p j).1 : ℕ) : ℤ) (mix S (p j)) :=
        Finset.prod_congr rfl fun j _ => by rw [hmixinv S j]
      by_cases hmem : i₀ ∈ S
      · have hcard1 : (S.erase i₀).card + 1 = S.card := Finset.card_erase_add_one hmem
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
        have hsign : (-1 : ℤ) ^ (R - (S.erase i₀).card) = -((-1 : ℤ) ^ (R - S.card)) := by
          have h1 : R - (S.erase i₀).card = (R - S.card) + 1 := by omega
          conv_lhs => rw [h1]
          rw [pow_succ]; ring
        have hprodeq2 : ∏ j, ((p j).1 : ℤ) ^ a j *
              gB (b j) ((n - (p j).1 : ℕ) : ℤ) (mix (S.erase i₀) (p j)) =
            ∏ j, ((p j).1 : ℤ) ^ a j * gB (b j) ((n - (p j).1 : ℕ) : ℤ) (mix S (p j)) := by
          have htmp := hprodeq
          rw [if_pos hmem] at htmp
          exact htmp
        rw [if_pos hmem, hprodeq2, hsign]; ring
      · have hcard : (insert i₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hmem
        have hlt : S.card < R := by
          have hsub : S ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hS, ?_⟩
            intro heq
            have : i₀ ∈ S := heq.symm ▸ Finset.mem_univ i₀
            exact hmem this
          have := Finset.card_lt_card hsub
          simpa using this
        have hsign : (-1 : ℤ) ^ (R - (insert i₀ S).card) = -((-1 : ℤ) ^ (R - S.card)) := by
          rw [hcard]
          have h1 : R - S.card = (R - (S.card + 1)) + 1 := by omega
          conv_rhs => rw [h1]
          rw [pow_succ]; ring
        have hprodeq2 : ∏ j, ((p j).1 : ℤ) ^ a j *
              gB (b j) ((n - (p j).1 : ℕ) : ℤ) (mix (insert i₀ S) (p j)) =
            ∏ j, ((p j).1 : ℤ) ^ a j * gB (b j) ((n - (p j).1 : ℕ) : ℤ) (mix S (p j)) := by
          have htmp := hprodeq
          rw [if_neg hmem] at htmp
          exact htmp
        rw [if_neg hmem, hprodeq2, hsign]; ring
    · intro S _ _
      exact htoggle_ne S
    · intro S hS
      exact htoggle_inv S
    · intro S _
      exact htoggle_mem S
  -- Expand `potC` and swap the sums.
  unfold potC
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R)).powerset)
    (t := (Finset.univ.filter fun p : Fin r → Fin n => StrictMono p))]
  by_cases hrR : r = R
  · subst hrR
    rw [dif_pos rfl]
    have hPmem : P ∈ (Finset.univ.filter fun p : Fin r → Fin n => StrictMono p) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hP⟩
    rw [Finset.sum_eq_single P]
    · -- the `P` term: use `alt_prod`
      have hmixP : ∀ (S : Finset (Fin r)) (i : Fin r),
          mix S (P i) = if i ∈ S then v (P i) else u (P i) := by
        intro S i
        have hiff : (∃ j, P j = P i ∧ j ∈ S) ↔ i ∈ S := by
          constructor
          · rintro ⟨j, hj, hjS⟩
            have : j = i := hP.injective hj
            rwa [this] at hjS
          · intro hi; exact ⟨i, rfl, hi⟩
        unfold mix
        by_cases hi : i ∈ S <;> simp [hi, hiff]
      have hterm : ∀ S : Finset (Fin r),
          ∏ j, ((P j).1 : ℤ) ^ a j * gB (b j) ((n - (P j).1 : ℕ) : ℤ) (mix S (P j)) =
            (∏ j, ((P j).1 : ℤ) ^ a j) *
              ∏ j, (if j ∈ S then gB (b j) ((n - (P j).1 : ℕ) : ℤ) (v (P j))
                else gB (b j) ((n - (P j).1 : ℕ) : ℤ) (u (P j))) := by
        intro S
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [hmixP S j]
        by_cases hj : j ∈ S
        · rw [if_pos hj, if_pos hj]
        · rw [if_neg hj, if_neg hj]
      have hfactor : ∀ S : Finset (Fin r), mix S = fun q => if ∃ i, P i = q ∧ i ∈ S then v q else u q := fun S => rfl
      simp only [hfactor] at hterm ⊢
      simp_rw [hterm]
      have hrearr : ∀ S : Finset (Fin r), (-1 : ℤ) ^ (r - S.card) *
            ((∏ j, ((P j).1 : ℤ) ^ a j) *
              ∏ j, (if j ∈ S then gB (b j) ((n - (P j).1 : ℕ) : ℤ) (v (P j))
                else gB (b j) ((n - (P j).1 : ℕ) : ℤ) (u (P j)))) =
          (∏ j, ((P j).1 : ℤ) ^ a j) * ((-1 : ℤ) ^ (r - S.card) *
            ∏ j, (if j ∈ S then gB (b j) ((n - (P j).1 : ℕ) : ℤ) (v (P j))
              else gB (b j) ((n - (P j).1 : ℕ) : ℤ) (u (P j)))) := fun S => by ring
      simp_rw [hrearr]
      rw [← Finset.mul_sum]
      rw [alt_prod (fun j => gB (b j) ((n - (P j).1 : ℕ) : ℤ) (v (P j)))
        (fun j => gB (b j) ((n - (P j).1 : ℕ) : ℤ) (u (P j)))]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      congr 2
    · intro p hpmem hpne
      rw [Finset.mem_filter] at hpmem
      obtain ⟨_, hpsm⟩ := hpmem
      -- some `P i₀` is missed by `p`, else `p = P`
      by_cases hex : ∃ i₀, ∀ j, p j ≠ P i₀
      · obtain ⟨i₀, hi₀⟩ := hex
        exact hzero p i₀ hi₀
      · push_neg at hex
        have hcardp : (Finset.univ.image p).card = r := by
          rw [Finset.card_image_of_injective _ hpsm.injective, Finset.card_univ, Fintype.card_fin]
        have hcardP : (Finset.univ.image P).card = r := by
          rw [Finset.card_image_of_injective _ hP.injective, Finset.card_univ, Fintype.card_fin]
        have himg : Finset.univ.image P ⊆ Finset.univ.image p := by
          intro w hw
          rw [Finset.mem_image] at hw ⊢
          obtain ⟨i, _, rfl⟩ := hw
          obtain ⟨j, hj⟩ := hex i
          exact ⟨j, Finset.mem_univ j, hj⟩
        have himgeq : Finset.univ.image p = Finset.univ.image P :=
          (Finset.eq_of_subset_of_card_le (s := Finset.univ.image P) (t := Finset.univ.image p)
            himg (by rw [hcardp, hcardP])).symm
        have hrange : Set.range p = Set.range P := by
          have h1 : (↑(Finset.univ.image p) : Set (Fin n)) = Set.range p := by
            rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
          have h2 : (↑(Finset.univ.image P) : Set (Fin n)) = Set.range P := by
            rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
          rw [← h1, ← h2, himgeq]
        exact absurd (hpsm.eq_of_range_eq hP hrange) hpne
    · intro hcon
      exact absurd hPmem hcon
  · rw [dif_neg hrR]
    have hrlt : r < R := lt_of_le_of_ne hr hrR
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hpsm⟩ := hp
    by_cases hex : ∃ i₀, ∀ j, p j ≠ P i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      exact hzero p i₀ hi₀
    · push_neg at hex
      have hcardp : (Finset.univ.image p).card = r := by
        rw [Finset.card_image_of_injective _ hpsm.injective, Finset.card_univ, Fintype.card_fin]
      have hcardP : (Finset.univ.image P).card = R := by
        rw [Finset.card_image_of_injective _ hP.injective, Finset.card_univ, Fintype.card_fin]
      have himg : Finset.univ.image P ⊆ Finset.univ.image p := by
        intro w hw
        rw [Finset.mem_image] at hw ⊢
        obtain ⟨i, _, rfl⟩ := hw
        obtain ⟨j, hj⟩ := hex i
        exact ⟨j, Finset.mem_univ j, hj⟩
      have := Finset.card_le_card himg
      rw [hcardp, hcardP] at this
      omega

/-- The index type of coboundary terms of total weight at most `k + 1`. -/
structure CobIndex (k : ℕ) where
  r : ℕ
  a : Fin r → ℕ
  b : Fin r → ℕ
  hr : 1 ≤ r
  hb : ∀ i, 2 ≤ b i
  hsum : r + (∑ i, a i) + ∑ i, b i ≤ k + 1

namespace CobIndex

instance (k : ℕ) : Finite (CobIndex k) := by
  classical
  -- Embed into `Σ r ∈ Icc 1 k, (Fin r → Fin (k+2)) × (Fin r → Fin (k+2))`.
  have hfin : Finite (Σ r : Fin (k + 1), (Fin r.1 → Fin (k + 2)) × (Fin r.1 → Fin (k + 2))) :=
    inferInstance
  have key : ∀ j : CobIndex k, j.r < k + 1 ∧ (∀ i, j.a i < k + 2) ∧ (∀ i, j.b i - 2 < k + 2) := by
    intro j
    have hsum := j.hsum
    have hble : ∀ i, j.b i ≤ ∑ t, j.b t :=
      fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hale : ∀ i, j.a i ≤ ∑ t, j.a t :=
      fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hr1 : 1 ≤ j.r := j.hr
    have hge : ∀ i, 2 ≤ j.b i := j.hb
    have hsum2 : j.r + (∑ i, j.a i) + (∑ i, j.b i) ≤ k + 1 := hsum
    have hrlt : j.r < k + 1 := by
      have h2 : (∑ i, j.b i) ≥ 2 * j.r := by
        have h3 : ∑ _t : Fin j.r, (2 : ℕ) ≤ ∑ i, j.b i :=
          Finset.sum_le_sum fun t _ => j.hb t
        have h4 : j.r * 2 ≤ ∑ i, j.b i := by simpa using h3
        omega
      omega
    have halt : ∀ i, j.a i < k + 2 := fun i => by have := hale i; omega
    have hbalt : ∀ i, j.b i - 2 < k + 2 := fun i => by have := hble i; have := hge i; omega
    exact ⟨hrlt, halt, hbalt⟩
  refine Finite.of_injective (β := Σ r : Fin (k + 1), (Fin r.1 → Fin (k + 2)) × (Fin r.1 → Fin (k + 2)))
    (fun j => ⟨⟨j.r, (key j).1⟩,
      (fun i => ⟨j.a i, (key j).2.1 i⟩,
       fun i => ⟨j.b i - 2, (key j).2.2 i⟩)⟩) ?_
  intro j₁ j₂ h
  have hr : j₁.r = j₂.r := congrArg Fin.val (congrArg Sigma.fst h)
  cases j₁ with | mk r₁ a₁ b₁ hr₁ hb₁ hs₁ => cases j₂ with | mk r₂ a₂ b₂ hr₂ hb₂ hs₂ =>
    have hrr : r₁ = r₂ := hr
    subst hrr
    have h2' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    obtain ⟨ha, hb⟩ := Prod.mk.inj h2'
    have ha' : a₁ = a₂ := by
      funext i
      have h4 := congrFun ha i
      have h5 := congrArg Fin.val h4
      exact h5
    have hb' : b₁ = b₂ := by
      funext i
      have := congrFun hb i
      have h3 := congrArg Fin.val this
      simp only at h3
      have e1 := hb₁ i
      have e2 := hb₂ i
      omega
    subst ha'; subst hb'; rfl

noncomputable instance (k : ℕ) : Fintype (CobIndex k) :=
  Fintype.ofFinite _

noncomputable instance (k : ℕ) : DecidableEq (CobIndex k) := Classical.decEq _

end CobIndex

/-! ### Extraction of the coefficients -/

/-- The exponents of an index as functions on `Fin R`; only used when `j.r = R`. -/
def CobIndex.aa {k : ℕ} (R : ℕ) (j : CobIndex k) (i : Fin R) : ℕ :=
  if h : j.r = R then j.a (Fin.cast h.symm i) else 0

/-- The degrees of an index as functions on `Fin R`; only used when `j.r = R`. -/
def CobIndex.bb {k : ℕ} (R : ℕ) (j : CobIndex k) (i : Fin R) : ℕ :=
  if h : j.r = R then j.b (Fin.cast h.symm i) else 0

theorem CobIndex.ext_aa_bb {k R : ℕ} {j j' : CobIndex k} (h : j.r = R) (h' : j'.r = R)
    (ha : j.aa R = j'.aa R) (hb : j.bb R = j'.bb R) : j = j' := by
  obtain ⟨r, a, b, _, _, _⟩ := j
  obtain ⟨r', a', b', _, _, _⟩ := j'
  dsimp only at h h'
  subst h
  subst h'
  have ha' : a = a' := funext fun i => by simpa [aa] using congrFun ha i
  have hb' : b = b' := funext fun i => by simpa [bb] using congrFun hb i
  subst ha' hb'
  rfl

/-- A permutation with prescribed digits. -/
theorem exists_perm_dig {n : ℕ} (y : Fin n → ℕ) (hy : ∀ q, y q < n - q.1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ q, dig σ q = y q :=
  ⟨(lehmerEquiv n).symm fun q => ⟨y q, hy q⟩, fun q => by
    unfold dig
    rw [← lehmerEquiv_apply, Equiv.apply_symm_apply]⟩

/-- The alternating sum of a coboundary over the permutations whose digits are `x i` or `x i + 1` at
the positions `P i` and `0` elsewhere. -/
theorem exists_alt_cob {n R : ℕ} (hR : 0 < R) {P : Fin R → Fin n} (hP : StrictMono P)
    (x : Fin R → ℕ) (hx : ∀ i, x i + 1 < n - (P i).1) :
    ∃ τ : Finset (Fin R) → Equiv.Perm (Fin n), ∀ {k : ℕ} (j : CobIndex k), j.r ≤ R →
      ∑ S ∈ (univ : Finset (Fin R)).powerset, (-1 : ℤ) ^ (R - S.card) * cob j.a j.b (τ S) =
        if j.r = R then (∏ i, ((P i).1 : ℤ) ^ j.aa R i) *
          ((∏ i, dB (j.bb R i) ((n - (P i).1 : ℕ) : ℤ) (x i + 1)) -
            ∏ i, dB (j.bb R i) ((n - (P i).1 : ℕ) : ℤ) (x i)) else 0 := by
  classical
  let y : Fin n → ℕ := fun q => if h : ∃ i, P i = q then x h.choose else 0
  have hyP : ∀ i, y (P i) = x i := fun i => by
    have h : ∃ i', P i' = P i := ⟨i, rfl⟩
    simp only [y, dif_pos h]
    exact congrArg x (hP.injective h.choose_spec)
  let c : Finset (Fin R) → Fin n → ℕ := fun S q => if ∃ i, P i = q ∧ i ∈ S then y q + 1 else y q
  have hc : ∀ S q, c S q < n - q.1 := fun S q => by
    by_cases h : ∃ i, P i = q
    · obtain ⟨i, rfl⟩ := h
      have := hx i
      simp only [c, hyP]
      split_ifs <;> omega
    · have h' : ¬ ∃ i, P i = q ∧ i ∈ S := fun ⟨i, hi, _⟩ => h ⟨i, hi⟩
      have := q.2
      simp only [c, if_neg h', y, dif_neg h]
      omega
  choose τ hτ using fun S => exists_perm_dig (c S) (hc S)
  refine ⟨τ, fun j hj => ?_⟩
  have h0 : ∀ S, dig (τ S) = fun q => if ∃ i, P i = q ∧ i ∈ S then (y q : ℤ) + 1 else y q :=
    fun S => funext fun q => by
      rw [hτ]; simp only [c]; split_ifs <;> push_cast <;> rfl
  have h1 : ∀ S, (fun q => dig (τ S) q + 1) =
      fun q => if ∃ i, P i = q ∧ i ∈ S then (y q : ℤ) + 1 + 1 else y q + 1 :=
    fun S => funext fun q => by rw [h0]; dsimp only; split_ifs <;> rfl
  have e : ∀ S, (-1 : ℤ) ^ (R - S.card) * cob j.a j.b (τ S) =
      (-1) ^ (R - S.card) * potC j.a j.b
          (fun q => if ∃ i, P i = q ∧ i ∈ S then (y q : ℤ) + 1 + 1 else y q + 1) -
        (-1) ^ (R - S.card) * potC j.a j.b
          (fun q => if ∃ i, P i = q ∧ i ∈ S then (y q : ℤ) + 1 else y q) := fun S => by
    rw [cob_eq _ j.hb, h1, h0, mul_sub]
  rw [sum_congr rfl fun S _ => e S, sum_sub_distrib,
    potC_mix hj hP (fun q => (y q : ℤ) + 1) (fun q => (y q : ℤ) + 1 + 1),
    potC_mix hj hP (fun q => (y q : ℤ)) (fun q => (y q : ℤ) + 1)]
  by_cases h : j.r = R
  · obtain ⟨r, a, b, _, _, _⟩ := j
    dsimp only at h
    subst h
    simp only [dif_pos, if_true, Fin.cast_eq_self, prod_mul_distrib, hyP, CobIndex.aa,
      CobIndex.bb, dB]
    ring
  · rw [dif_neg h, dif_neg h, if_neg h, sub_zero]

/-- **Independence.** For `n ≥ (k + 2) ^ 2` a combination of coboundaries that is constant on `S_n`
has all coefficients `0`. -/
theorem cob_indep {k n : ℕ} (hn : (k + 2) ^ 2 ≤ n)
    (lam : CobIndex k → ℚ) (lam0 : ℚ)
    (hrel : ∀ σ : Equiv.Perm (Fin n),
      ∑ j : CobIndex k, lam j * (cob j.a j.b σ : ℚ) = lam0) :
    lam = 0 ∧ lam0 = 0 := by
  classical
  suffices h : lam = 0 by
    refine ⟨h, ?_⟩
    rw [← hrel 1, h]
    simp
  by_contra hne
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hne
  obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image (univ.filter fun j => lam j ≠ 0) (fun j => j.r)
    ⟨j₁, mem_filter.mpr ⟨mem_univ _, hj₁⟩⟩
  have hl₀ := (mem_filter.mp hj₀).2
  have hbig : ∀ j : CobIndex k, lam j ≠ 0 → j.r ≤ j₀.r := fun j hj =>
    hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  obtain ⟨R, hRdef⟩ : ∃ R, R = j₀.r := ⟨_, rfl⟩
  rw [← hRdef] at hbig
  have hR : 0 < R := hRdef ▸ j₀.hr
  -- bounds on the exponents
  have hbd : ∀ j : CobIndex k, j.r = R → ∀ i, j.aa R i < k + 1 ∧ 2 ≤ j.bb R i ∧ j.bb R i ≤ k + 1 := by
    rintro ⟨r, a, b, hr, hb, hs⟩ h i
    dsimp only at h
    subst h
    have h1 := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h3 := hb i
    simp only [CobIndex.aa, CobIndex.bb, dif_pos, Fin.cast_eq_self]
    omega
  have hRk : R ≤ k := by
    have h1 := j₀.hsum
    have h2 : j₀.r * 2 ≤ ∑ i, j₀.b i := by
      simpa using sum_le_sum fun i (_ : i ∈ univ) => j₀.hb i
    omega
  let J : Finset (CobIndex k) := univ.filter fun j => j.r = R
  have hJ : ∀ j, j ∈ J ↔ j.r = R := fun j => by simp [J]
  -- the relation at a fixed tuple of positions
  have hmu : ∀ P : Fin R → Fin n, StrictMono P → (∀ i, (P i).1 + k + 2 ≤ n) →
      ∑ j ∈ J.filter (fun j => j.bb R = j₀.bb R), lam j * ∏ i, ((P i).1 : ℚ) ^ j.aa R i = 0 := by
    intro P hP hPn
    have hrelx : ∀ x : Fin R → ℕ, (∀ i, x i < k + 1) →
        ∑ b ∈ J.image (CobIndex.bb R),
          (∑ j ∈ J.filter (fun j => j.bb R = b), lam j * ∏ i, ((P i).1 : ℚ) ^ j.aa R i) *
          ((∏ i, (dB (b i) ((n - (P i).1 : ℕ) : ℤ) (x i + 1) : ℚ)) -
            ∏ i, (dB (b i) ((n - (P i).1 : ℕ) : ℤ) (x i) : ℚ)) = 0 := by
      intro x hx
      obtain ⟨τ, hτ⟩ := exists_alt_cob hR hP x fun i => by have := hx i; have := hPn i; omega
      have hsgn : ∑ S ∈ (univ : Finset (Fin R)).powerset, (-1 : ℤ) ^ (R - S.card) = 0 := by
        have h := alt_prod (r := R) (fun _ => 1) (fun _ => 1)
        simpa [hR.ne'] using h
      have hall : ∑ j, lam j *
          ((∑ S ∈ (univ : Finset (Fin R)).powerset,
            (-1 : ℤ) ^ (R - S.card) * cob j.a j.b (τ S) : ℤ) : ℚ) = 0 := by
        calc _ = ∑ S ∈ (univ : Finset (Fin R)).powerset, ((-1 : ℤ) ^ (R - S.card) : ℚ) *
              ∑ j, lam j * (cob j.a j.b (τ S) : ℚ) := by
              push_cast
              simp only [mul_sum]
              rw [sum_comm]
              exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          _ = 0 := by
              simp only [hrel]
              rw [← sum_mul]
              have h := congrArg (Int.cast : ℤ → ℚ) hsgn
              push_cast at h ⊢
              rw [h, zero_mul]
      have hJsum : ∑ j ∈ J, lam j * (∏ i, ((P i).1 : ℚ) ^ j.aa R i) *
          ((∏ i, (dB (j.bb R i) ((n - (P i).1 : ℕ) : ℤ) (x i + 1) : ℚ)) -
            ∏ i, (dB (j.bb R i) ((n - (P i).1 : ℕ) : ℤ) (x i) : ℚ)) = 0 := by
        rw [← hall]
        refine (sum_congr rfl fun j hj => ?_).trans (sum_subset (subset_univ J) fun j _ hj => ?_)
        · have h := (hJ j).mp hj
          rw [hτ j h.le, if_pos h]
          push_cast
          ring
        · by_cases hl : lam j = 0
          · rw [hl, zero_mul]
          · rw [hτ j (hbig j hl), if_neg fun h => hj ((hJ j).mpr h), Int.cast_zero, mul_zero]
      rw [← hJsum, ← sum_fiberwise_of_maps_to (s := J) (t := J.image (CobIndex.bb R))
        (g := CobIndex.bb R) fun j hj => mem_image_of_mem _ hj]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    exact mu_eq_zero hR (J.image (CobIndex.bb R)) (fun b hb i => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
        exact (hbd j ((hJ j).mp hj) i).2) _
      (fun b => ∑ j ∈ J.filter (fun j => j.bb R = b), lam j * ∏ i, ((P i).1 : ℚ) ^ j.aa R i)
      hrelx _ (mem_image_of_mem _ ((hJ j₀).mpr hRdef.symm))
  -- vary the positions in disjoint intervals
  have hlam := lam_eq_zero (K := k + 1)
    ((J.filter fun j => j.bb R = j₀.bb R).image (CobIndex.aa R))
    (fun a ha i => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact (hbd j ((hJ j).mp (mem_filter.mp hj).1) i).1)
    (fun i => i.1 * (k + 1))
    (fun a => ∑ j ∈ (J.filter fun j => j.bb R = j₀.bb R).filter (fun j => j.aa R = a), lam j)
    (fun t ht => by
      have hle : ∀ i : Fin R, i.1 * (k + 1) + t i + k + 2 ≤ n := fun i => by
        have h1 := ht i
        have h2 : (i.1 + 1) * (k + 1) ≤ k * (k + 1) :=
          Nat.mul_le_mul_right _ (by have := i.2; omega)
        nlinarith
      let P : Fin R → Fin n := fun i => ⟨i.1 * (k + 1) + t i, by have := hle i; omega⟩
      have hP : StrictMono P := fun i i' hii => by
        have h1 := ht i
        have h2 : (i.1 + 1) * (k + 1) ≤ i'.1 * (k + 1) := Nat.mul_le_mul_right _ hii
        change i.1 * (k + 1) + t i < i'.1 * (k + 1) + t i'
        nlinarith
      rw [← hmu P hP hle, ← sum_fiberwise_of_maps_to
        (t := (J.filter fun j => j.bb R = j₀.bb R).image (CobIndex.aa R))
        (g := CobIndex.aa R) fun j hj => mem_image_of_mem _ hj]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2])
    (j₀.aa R) (mem_image_of_mem _ (mem_filter.mpr ⟨(hJ j₀).mpr hRdef.symm, rfl⟩))
  apply hl₀
  rw [← hlam]
  symm
  refine sum_eq_single_of_mem j₀ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨(hJ j₀).mpr hRdef.symm, rfl⟩, rfl⟩) fun j hj hjne => ?_
  obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
  obtain ⟨hj3, hj4⟩ := mem_filter.mp hj1
  exact absurd (CobIndex.ext_aa_bb ((hJ j).mp hj3) hRdef.symm hj2 hj4) hjne

end LehmerHomomesy
