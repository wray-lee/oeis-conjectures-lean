module

public import Proofs.Wordle.CubicBest

/-!
# The cubic coefficient of Permutation Wordle

For every `n ≥ 4` and every deranged strategy `S` other than the cyclic shift and its mirror image,
`[x³] f_S < [x³] f_CS`. This is `BestCubicConjectureUpToReversal`, the symmetry-corrected form of
Conjecture 4.2 of A. Hiveley, arXiv:2506.23452. Definitions are those of `formal-papers-2025`.
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

open Finset

variable {n : ℕ} (S : Strategy n)

/-- The permutation by which one round moves the entries at the positions `J`. -/
noncomputable def move (J : Finset (Fin n)) : Equiv.Perm (Fin n) := S.stepBy J 1

lemma stepBy_eq_mul (J : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    S.stepBy J g = g * move S J := by
  unfold move Strategy.stepBy
  split_ifs <;> simp

lemma move_notMem (J : Finset (Fin n)) {x} (hx : x ∉ J) : move S J x = x := by
  rw [move, S.stepBy_apply_of_notMem J 1 hx, Equiv.Perm.one_apply]

lemma move_mem (J : Finset (Fin n)) {x} (hx : x ∈ J) : move S J x ∈ J := by
  by_contra h
  have e : move S J x = x := (move S J).injective (move_notMem S J h)
  exact h (by rw [e]; exact hx)

lemma move_ne (hS : S.IsDeranged) {J : Finset (Fin n)} (hJ : 2 ≤ J.card) {x} (hx : x ∈ J) :
    move S J x ≠ x := by
  have h := S.incorrectPositions_stepBy hS (I := J) (by omega) 1
  rw [← h, mem_incorrectPositions_iff, Equiv.Perm.one_apply] at hx
  exact Ne.symm hx

lemma move_image {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : Fin k → Fin n) (hf : StrictMono f)
    (j : Fin k) : move S (univ.image f) (f j) = f ((S.component k hk1 hkn)⁻¹ j) := by
  have hc : (univ.image f).card = k := by
    rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have hfe : f = (univ.image f).orderEmbOfFin hc :=
    orderEmbOfFin_unique hc (fun x ↦ mem_image_of_mem _ (mem_univ x)) hf
  suffices H : ∀ J : Finset (Fin n), ∀ hc : J.card = k, f = J.orderEmbOfFin hc →
      move S J (f j) = f ((S.component k hk1 hkn)⁻¹ j) from H _ hc hfe
  intro J hc hJ
  subst hc
  subst hJ
  simpa [move, coe_orderIsoOfFin_apply] using S.stepBy_apply_orderIsoOfFin J 1 hk1 j

lemma move_cyclicShift (J : Finset (Fin n)) {x} (hx : x ∈ J) :
    move (cyclicShift n) J x = cyclePred J x := by
  have h1 : 1 ≤ J.card := card_pos.mpr ⟨x, hx⟩
  obtain ⟨j, hj⟩ := (J.orderIsoOfFin rfl).surjective ⟨x, hx⟩
  have hx' : ((J.orderIsoOfFin rfl j : J) : Fin n) = x := congrArg Subtype.val hj
  rw [cyclePred, dite_eq_left hx, ← hj, OrderIso.symm_apply_apply, ← hx', move,
    (cyclicShift n).stepBy_apply_orderIsoOfFin J 1 h1 j, Equiv.Perm.one_apply,
    cyclicShift_component]

/-- Subsets that give a win in exactly three guesses when the first wrong set is `I`. -/
noncomputable def good (I : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  I.powerset.filter fun J ↦ 2 ≤ J.card ∧ ∀ x ∈ I, move S I (move S J x) ≠ x

noncomputable def bad (I : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  I.powerset.filter fun J ↦ 2 ≤ J.card ∧ ∃ x ∈ J, move S I (move S J x) = x

lemma good_add_bad (hS : S.IsDeranged) (I : Finset (Fin n)) :
    (good S I).card + (bad S I).card = (I.powerset.filter fun J ↦ 2 ≤ J.card).card := by
  rw [← card_filter_add_card_filter_not (s := I.powerset.filter fun J ↦ 2 ≤ J.card)
    (p := fun J ↦ ∀ x ∈ I, move S I (move S J x) ≠ x), filter_filter, filter_filter, good, bad]
  congr 2
  refine filter_congr fun J hJ ↦ and_congr_right fun h2 ↦ ?_
  rw [mem_powerset] at hJ
  constructor
  · rintro ⟨x, hx, h⟩ H
    exact H x (hJ hx) h
  · intro H
    push Not at H
    obtain ⟨x, hxI, h⟩ := H
    refine ⟨x, ?_, h⟩
    by_contra hxJ
    rw [move_notMem S J hxJ] at h
    exact move_ne S hS (h2.trans (card_le_card hJ)) hxI h

lemma coeff_three (hS : S.IsDeranged) :
    S.genPoly.coeff 3 = ∑ I : Finset (Fin n), (good S I).card := by
  classical
  rw [S.coeff_genPoly_eq_winningCount, S.winningCount_eq_card_filter, ← card_sigma]
  have hg2 (π : Equiv.Perm (Fin n)) : S.guess π 2 = move S (incorrectPositions 1 π) := by
    rw [S.guess_two]; rfl
  have hg3 (π : Equiv.Perm (Fin n)) : S.guess π 3 =
      S.guess π 2 * move S (incorrectPositions (S.guess π 2) π) := by
    rw [S.guess_three, Strategy.step_eq_stepBy, stepBy_eq_mul]
  have hinv : ∀ I J : Finset (Fin n), J ∈ good S I →
      incorrectPositions 1 (move S I * move S J) = I ∧
      incorrectPositions (move S I) (move S I * move S J) = J := by
    intro I J h
    obtain ⟨hJ, h2, hx⟩ := mem_filter.mp h
    rw [mem_powerset] at hJ
    constructor
    · ext x
      rw [mem_incorrectPositions_iff, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
      refine ⟨fun h ↦ ?_, fun h ↦ Ne.symm (hx x h)⟩
      by_contra hxI
      rw [move_notMem S J (fun h' ↦ hxI (hJ h')), move_notMem S I hxI] at h
      exact h rfl
    · rw [← stepBy_eq_mul]
      exact S.incorrectPositions_stepBy hS (by omega) _
  refine card_bij'
    (fun π _ ↦ ⟨incorrectPositions 1 π, incorrectPositions (move S (incorrectPositions 1 π)) π⟩)
    (fun p _ ↦ move S p.1 * move S p.2) ?_ ?_ ?_ ?_
  · intro π hπ
    obtain ⟨-, h2, h3⟩ := (S.winsIn_three_iff π).mp (mem_filter.mp hπ).2
    rw [hg3, hg2] at h3
    rw [hg2] at h2
    set I := incorrectPositions 1 π with hI
    set J := incorrectPositions (move S I) π with hJ
    have hsub : J ⊆ I := by
      intro x hx
      by_contra hxI
      have h1 : x = π x := by
        by_contra h
        exact hxI (by rw [hI, mem_incorrectPositions_iff, Equiv.Perm.one_apply]; exact h)
      rw [hJ, mem_incorrectPositions_iff, move_notMem S I hxI] at hx
      exact hx h1
    have hJ1 : J.card ≠ 1 := card_incorrectPositions_ne_one _ _
    have hJ0 : J.card ≠ 0 := by
      rw [Ne, card_eq_zero, hJ, incorrectPositions_eq_empty_iff]
      exact h2
    refine mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_powerset.mpr hsub, show 2 ≤ J.card by omega, fun x hx ↦ ?_⟩⟩
    rw [← Equiv.Perm.mul_apply, h3]
    rw [hI, mem_incorrectPositions_iff, Equiv.Perm.one_apply] at hx
    exact Ne.symm hx
  · rintro ⟨I, J⟩ hp
    have h := (mem_sigma.mp hp).2
    obtain ⟨hI, hJ⟩ := hinv I J h
    obtain ⟨hsub, h2, -⟩ := mem_filter.mp h
    rw [mem_powerset] at hsub
    refine mem_filter.mpr ⟨mem_univ _, (S.winsIn_three_iff _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro h1
      rw [h1] at hI
      have : I = ∅ := by rw [← hI]; exact (incorrectPositions_eq_empty_iff _ _).mpr rfl
      have := card_le_card hsub
      simp_all
    · rw [hg2, hI]
      intro heq
      rw [← heq, (incorrectPositions_eq_empty_iff _ _).mpr rfl] at hJ
      rw [← hJ, card_empty] at h2
      omega
    · rw [hg3, hg2, hI, hJ]
  · intro π hπ
    obtain ⟨-, -, h3⟩ := (S.winsIn_three_iff π).mp (mem_filter.mp hπ).2
    rwa [hg3, hg2] at h3
  · rintro ⟨I, J⟩ hp
    obtain ⟨hI, hJ⟩ := hinv I J (mem_sigma.mp hp).2
    simp only [hI, hJ]

/-- The cyclic shift has at most `|I|` bad sets: only the pairs `{x, y}` with `y` after `x`. -/
lemma bad_cyclicShift_le (I : Finset (Fin n)) : (bad (cyclicShift n) I).card ≤ I.card := by
  have hsub : bad (cyclicShift n) I ⊆
      I.image fun x ↦ ({x, (move (cyclicShift n) I)⁻¹ x} : Finset (Fin n)) := by
    intro J hJ
    obtain ⟨hJI, h2, x, hx, h⟩ := mem_filter.mp hJ
    rw [mem_powerset] at hJI
    set y := move (cyclicShift n) J x with hy
    have hyJ : y ∈ J := move_mem _ J hx
    have hJc : cyclePred J x = y := (move_cyclicShift J hx).symm
    have hIc : cyclePred I y = x := (move_cyclicShift I (hJI hyJ)).symm.trans h
    have hxy : y ≠ x := move_ne _ (cyclicShift_isCyclic n).isDeranged h2 hx
    have hI2 : 2 ≤ I.card := h2.trans (card_le_card hJI)
    have key : ∀ z ∈ J, z = x ∨ z = y := by
      intro z hz
      by_contra hne
      push Not at hne
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · -- `y < x`: then `y` is the least and `x` the greatest element of `I`.
        have hymin : ∀ w ∈ I, y ≤ w := by
          intro w hw
          by_contra hwy
          have := cyclePred_lt_of_exists_lt hI2 (hJI hyJ) ⟨w, hw, not_le.mp hwy⟩
          rw [hIc] at this
          exact lt_asymm this hlt
        have hxmax : z ≤ x := hIc ▸ le_cyclePred_of_min hI2 (hJI hyJ) hymin (hJI hz)
        have := le_cyclePred_of_lt h2 hx hz (lt_of_le_of_ne hxmax hne.1)
        rw [hJc] at this
        exact hne.2 (le_antisymm this (hymin z (hJI hz)))
      · -- `x < y`: then `x` is the least element of `J` and no element of `I` lies between.
        have hxmin : ∀ w ∈ J, x ≤ w := by
          intro w hw
          by_contra hwx
          have := cyclePred_lt_of_exists_lt h2 hx ⟨w, hw, not_le.mp hwx⟩
          rw [hJc] at this
          exact lt_asymm this hlt
        have hzy : z ≤ y := hJc ▸ le_cyclePred_of_min h2 hx hxmin hz
        have := le_cyclePred_of_lt hI2 (hJI hyJ) (hJI hz) (lt_of_le_of_ne hzy hne.2)
        rw [hIc] at this
        exact hne.1 (le_antisymm this (hxmin z hz))
    have hJxy : J = {x, y} := by
      apply Subset.antisymm
      · intro z hz
        simpa using key z hz
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [mem_singleton.mp hz]; exact hyJ
    refine mem_image.mpr ⟨x, hJI hx, ?_⟩
    rw [hJxy]
    congr 2
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact h.symm
  exact (card_le_card hsub).trans card_image_le

/-- Every deranged strategy has at least `|I|` bad sets when `|I| ≥ 3`; equality for `|I| ≥ 4`
rules out `2`-cycles and bad triples. -/
lemma bad_ge (hS : S.IsDeranged) {I : Finset (Fin n)} (hI : 3 ≤ I.card) :
    I.card ≤ (bad S I).card ∧ (4 ≤ I.card → (bad S I).card ≤ I.card →
      ∀ x ∈ I, ∀ z ∈ I, z ≠ x → z ≠ (move S I)⁻¹ x →
        move S {x, (move S I)⁻¹ x, z} x ≠ (move S I)⁻¹ x) := by
  set σ := (move S I)⁻¹ with hσ
  have hρσ : ∀ x, move S I (σ x) = x := fun x ↦ Equiv.apply_symm_apply (move S I) x
  have hσI : ∀ x ∈ I, σ x ∈ I := by
    intro x hx
    by_contra h
    have := move_notMem S I h
    rw [hρσ] at this
    exact h (this ▸ hx)
  have hσne : ∀ x ∈ I, σ x ≠ x := by
    intro x hx h
    have := hρσ x
    rw [h] at this
    exact move_ne S hS (by omega) hx this
  have mkbad : ∀ J : Finset (Fin n), J ⊆ I → 2 ≤ J.card → ∀ x ∈ J, move S J x = σ x →
      J ∈ bad S I := fun J hJ h2 x hx h ↦
    mem_filter.mpr ⟨mem_powerset.mpr hJ, h2, x, hx, by rw [h, hρσ]⟩
  have pairc : ∀ x ∈ I, ({x, σ x} : Finset (Fin n)).card = 2 := fun x hx ↦
    card_pair (hσne x hx).symm
  have tric : ∀ x ∈ I, ∀ z, z ≠ x → z ≠ σ x → ({x, σ x, z} : Finset (Fin n)).card = 3 := by
    intro x hx z h1 h2
    rw [card_insert_of_notMem, card_pair h2.symm]
    simp [(hσne x hx).symm, h1.symm]
  have trisub : ∀ x ∈ I, ∀ z ∈ I, ({x, σ x, z} : Finset (Fin n)) ⊆ I := by
    intro x hx z hz
    simp [insert_subset_iff, hx, hz, hσI x hx]
  have pairbad : ∀ x ∈ I, ({x, σ x} : Finset (Fin n)) ∈ bad S I := by
    intro x hx
    refine mkbad _ (by simp [insert_subset_iff, hx, hσI x hx]) (pairc x hx).ge x
      (mem_insert_self _ _) ?_
    have h1 := move_mem S ({x, σ x}) (mem_insert_self x _)
    have h2 := move_ne S hS (pairc x hx).ge (mem_insert_self x _)
    simpa [h2] using h1
  have tribad : ∀ x ∈ I, σ (σ x) = x → ∀ z ∈ I, z ≠ x → z ≠ σ x →
      ({x, σ x, z} : Finset (Fin n)) ∈ bad S I := by
    intro x hx h2c z hz h1 h2
    have hc := tric x hx z h1 h2
    have hxT : x ∈ ({x, σ x, z} : Finset (Fin n)) := by simp
    have hyT : σ x ∈ ({x, σ x, z} : Finset (Fin n)) := by simp
    by_cases h : move S {x, σ x, z} x = σ x
    · exact mkbad _ (trisub x hx z hz) (by omega) x hxT h
    · refine mkbad _ (trisub x hx z hz) (by omega) (σ x) hyT ?_
      rw [h2c]
      have a := move_mem S _ hxT
      have an := move_ne S hS (by omega) hxT
      have b := move_mem S _ hyT
      have bn := move_ne S hS (by omega) hyT
      simp only [mem_insert, mem_singleton] at a b
      have az : move S {x, σ x, z} x = z := (a.resolve_left an).resolve_left h
      rcases b with b | b | b
      · exact b
      · exact absurd b bn
      · exact absurd ((move S _).injective (b.trans az.symm)) (hσne x hx)
  have hex : ∀ x ∈ I, ∃ z ∈ I, z ≠ x ∧ z ≠ σ x := by
    intro x hx
    have : (I \ {x, σ x}).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff ({x, σ x} : Finset (Fin n)) I
      rw [pairc x hx] at this
      omega
    obtain ⟨z, hz⟩ := this
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2⟩
  choose! w hwI hwx hwy using hex
  let φ : Fin n → Finset (Fin n) := fun x ↦
    if σ (σ x) = x ∧ σ x < x then {x, σ x, w x} else {x, σ x}
  have hφbad : I.image φ ⊆ bad S I := by
    intro J hJ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hJ
    dsimp only [φ]
    split_ifs with h
    · exact tribad x hx h.1 _ (hwI x hx) (hwx x hx) (hwy x hx)
    · exact pairbad x hx
  have hcard3 : ∀ x ∈ I, ∀ J, J.card = 3 → φ x = J →
      (σ (σ x) = x ∧ σ x < x) ∧ J = {x, σ x, w x} := by
    intro x hx J h3 h
    dsimp only [φ] at h
    split_ifs at h with hc
    · exact ⟨hc, h.symm⟩
    · rw [← h, pairc x hx] at h3
      omega
  have same : ∀ x ∈ I, ∀ y ∈ I, σ (σ x) = x → σ x < x → σ (σ y) = y → σ y < y →
      ∀ z, y ∈ ({x, σ x, z} : Finset (Fin n)) → σ y ∈ ({x, σ x, z} : Finset (Fin n)) →
      z ≠ x → z ≠ σ x → y = x := by
    intro x _ y hy h1 h2 h3 h4 z hm hm' hzx hzy
    simp only [mem_insert, mem_singleton] at hm hm'
    rcases hm with rfl | rfl | rfl
    · rfl
    · rw [h1] at h4
      exact absurd h2 (lt_asymm h4)
    · rcases hm' with h | h | h
      · rw [h] at h3
        exact absurd h3.symm hzy
      · exact absurd (σ.injective h) hzx
      · exact absurd h (hσne _ hy)
  have hinj : Set.InjOn φ I := by
    intro x hx y hy h
    have hx' : x ∈ I := hx
    have hy' : y ∈ I := hy
    by_cases cx : σ (σ x) = x ∧ σ x < x
    · have ex : φ x = {x, σ x, w x} := ite_eq_left cx
      have h3 : (φ x).card = 3 := by rw [ex]; exact tric x hx' _ (hwx x hx') (hwy x hx')
      obtain ⟨cy, e⟩ := hcard3 y hy' _ h3 h.symm
      rw [ex] at e
      refine (same x hx' y hy' cx.1 cx.2 cy.1 cy.2 (w x) ?_ ?_ (hwx x hx') (hwy x hx')).symm
      · rw [e]; simp
      · rw [e]; simp
    · have ex : φ x = {x, σ x} := ite_eq_right cx
      by_cases cy : σ (σ y) = y ∧ σ y < y
      · have h3 : (φ y).card = 3 := by
          rw [show φ y = {y, σ y, w y} from ite_eq_left cy]
          exact tric y hy' _ (hwx y hy') (hwy y hy')
        rw [← h, ex, pairc x hx'] at h3
        omega
      · have ey : φ y = {y, σ y} := ite_eq_right cy
        rw [ex, ey] at h
        by_contra hne
        have a : y ∈ ({x, σ x} : Finset (Fin n)) := by rw [h]; simp
        have b : x ∈ ({y, σ y} : Finset (Fin n)) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at a b
        have a' : y = σ x := a.resolve_left (Ne.symm hne)
        have b' : x = σ y := b.resolve_left hne
        rcases lt_or_gt_of_ne (hσne x hx') with hlt | hlt
        · exact cx ⟨by rw [← a', ← b'], hlt⟩
        · exact cy ⟨by rw [← b', ← a'], by rw [← b', a']; exact hlt⟩
  have hPc : (I.image φ).card = I.card := card_image_of_injOn hinj
  refine ⟨hPc ▸ card_le_card hφbad, fun h4 hle x hx z hz hzx hzy hbad ↦ ?_⟩
  have hPeq : I.image φ = bad S I := eq_of_subset_of_card_le hφbad (hPc.symm ▸ hle)
  have no2 : ∀ x ∈ I, σ x < x → σ (σ x) ≠ x := by
    intro x hx hlt h2c
    have : (I \ {x, σ x, w x}).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff ({x, σ x, w x} : Finset (Fin n)) I
      rw [tric x hx _ (hwx x hx) (hwy x hx)] at this
      omega
    obtain ⟨z', hz'⟩ := this
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz'
    obtain ⟨hzI, h1, h2, h3⟩ := hz'
    have hT := tribad x hx h2c z' hzI h1 h2
    rw [← hPeq] at hT
    obtain ⟨y, hy, e⟩ := mem_image.mp hT
    obtain ⟨cy, e'⟩ := hcard3 y hy _ (tric x hx z' h1 h2) e
    have hyx : y = x := same x hx y hy h2c hlt cy.1 cy.2 z' (by rw [e']; simp)
      (by rw [e']; simp) h1 h2
    rw [hyx] at e'
    have : z' ∈ ({x, σ x, w x} : Finset (Fin n)) := by rw [← e']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [h1 h, h2 h, h3 h]
  have no2' : ∀ x ∈ I, σ (σ x) ≠ x := by
    intro x hx h
    rcases lt_or_gt_of_ne (hσne x hx) with hlt | hlt
    · exact no2 x hx hlt h
    · exact no2 (σ x) (hσI x hx) (by rw [h]; exact hlt) (by rw [h])
  have hT : ({x, σ x, z} : Finset (Fin n)) ∈ bad S I :=
    mkbad _ (trisub x hx z hz) (by rw [tric x hx z hzx hzy]; omega) x (by simp) hbad
  rw [← hPeq] at hT
  obtain ⟨y, hy, e⟩ := mem_image.mp hT
  exact no2' y hy (hcard3 y hy _ (tric x hx z hzx hzy) e).1.1

lemma good_small (hS : S.IsDeranged) {I : Finset (Fin n)} (hI : I.card ≤ 2) : good S I = ∅ := by
  refine filter_eq_empty_iff.mpr fun J hJ ⟨h2, h⟩ ↦ ?_
  rw [mem_powerset] at hJ
  obtain rfl : J = I := eq_of_subset_of_card_le hJ (by omega)
  obtain ⟨x, hx⟩ : J.Nonempty := card_pos.mp (by omega)
  have a := move_mem S J hx
  have an := move_ne S hS h2 hx
  have b := move_mem S J a
  have bn := move_ne S hS h2 a
  refine h x hx ?_
  by_contra hne
  have : ({x, move S J x, move S J (move S J x)} : Finset (Fin n)) ⊆ J := by
    simp [insert_subset_iff, hx, a, b]
  have := card_le_card this
  rw [card_insert_of_notMem, card_pair bn.symm] at this
  · omega
  · simp [an.symm, Ne.symm hne]

lemma good_le (hS : S.IsDeranged) (I : Finset (Fin n)) :
    (good S I).card ≤ (good (cyclicShift n) I).card := by
  have hC := (cyclicShift_isCyclic n).isDeranged
  rcases le_or_gt I.card 2 with h | h
  · rw [good_small S hS h]; simp
  · have h1 := good_add_bad S hS I
    have h2 := good_add_bad (cyclicShift n) hC I
    have h3 := (bad_ge S hS h).1
    have h4 := bad_cyclicShift_le I
    omega

lemma perm_fin_two (s : Equiv.Perm (Fin 2)) (h : ∀ x, s x ≠ x) : s = finRotate 2 := by
  revert s; decide

lemma perm_fin_three (s : Equiv.Perm (Fin 3)) (h : ∀ x, s x ≠ x) :
    s = finRotate 3 ∨ s = (finRotate 3)⁻¹ := by
  revert s; decide

set_option maxHeartbeats 1000000 in
-- One long case analysis over positions in a three-element set.
/-- A deranged strategy attaining the cubic coefficient of the cyclic shift is the cyclic shift or
its mirror image. -/
theorem eq_of_coeff_three_ge (hn : 4 ≤ n) (hS : S.IsDeranged)
    (h : (cyclicShift n).genPoly.coeff 3 ≤ S.genPoly.coeff 3) :
    S = cyclicShift n ∨ S = allCyclicShiftLeft n := by
  have hC := (cyclicShift_isCyclic n).isDeranged
  rw [coeff_three S hS, coeff_three _ hC] at h
  have heq : ∀ I : Finset (Fin n), (good S I).card = (good (cyclicShift n) I).card := by
    have := (sum_eq_sum_iff_of_le fun I (_ : I ∈ univ) ↦ good_le S hS I).mp
      (le_antisymm (sum_le_sum fun I _ ↦ good_le S hS I) h)
    exact fun I ↦ this I (mem_univ I)
  have hder : ∀ k (hk1 : 2 ≤ k) (hkn : k ≤ n) x, S.component k (by omega) hkn x ≠ x :=
    fun k hk1 hkn x ↦ hS k hk1 hkn x
  have h3n : 3 ≤ n := by omega
  -- Components of size at least four follow the direction of the component of size three.
  have main : ∀ m (hm4 : 4 ≤ m) (hmn : m ≤ n),
      (S.component 3 (by omega) h3n = finRotate 3 →
        S.component m (by omega) hmn = finRotate m) ∧
      (S.component 3 (by omega) h3n = (finRotate 3)⁻¹ →
        S.component m (by omega) hmn = (finRotate m)⁻¹) := by
    intro m hm4 hmn
    have hf : StrictMono (Fin.castLE hmn) := fun a b hab ↦ hab
    set I : Finset (Fin n) := univ.image (Fin.castLE hmn) with hIdef
    have hIc : I.card = m := by
      rw [hIdef, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
    have hbad : (bad S I).card ≤ I.card := by
      have h1 := good_add_bad S hS I
      have h2 := good_add_bad (cyclicShift n) hC I
      have h4 := bad_cyclicShift_le I
      have := heq I
      omega
    have noT := (bad_ge S hS (I := I) (by omega)).2 (by omega) hbad
    set σ := (move S I)⁻¹ with hσ
    have hρσ : ∀ x, move S I (σ x) = x := fun x ↦ Equiv.apply_symm_apply (move S I) x
    have hσI : ∀ x ∈ I, σ x ∈ I := by
      intro x hx
      by_contra hh
      have := move_notMem S I hh
      rw [hρσ] at this
      exact hh (this ▸ hx)
    have hσne : ∀ x ∈ I, σ x ≠ x := by
      intro x hx hh
      have := hρσ x
      rw [hh] at this
      exact move_ne S hS (by omega) hx this
    -- The triple `{x, σ x, z}` as the image of an increasing enumeration.
    have tri : ∀ x ∈ I, ∀ z ∈ I, z ≠ x → z ≠ σ x →
        ({x, σ x, z} : Finset (Fin n)).card = 3 := by
      intro x hx z _ h1 h2
      rw [card_insert_of_notMem, card_pair h2.symm]
      simp [(hσne x hx).symm, h1.symm]
    have enum : ∀ (T : Finset (Fin n)) (hT : T.card = 3), ∀ t ∈ T, ∃ j : Fin 3,
        t = T.orderEmbOfFin hT j ∧
        move S T t = T.orderEmbOfFin hT ((S.component 3 (by omega) h3n)⁻¹ j) ∧
        cyclePred T t = T.orderEmbOfFin hT ((finRotate 3)⁻¹ j) := by
      intro T hT t ht
      have himg : univ.image (T.orderEmbOfFin hT) = T := image_orderEmbOfFin_univ T hT
      obtain ⟨j, hj⟩ : ∃ j, T.orderEmbOfFin hT j = t := by
        rw [← himg] at ht
        obtain ⟨j, -, hj⟩ := mem_image.mp ht
        exact ⟨j, hj⟩
      have hm := (T.orderEmbOfFin hT).strictMono
      have e1 := move_image S (by omega) h3n _ hm j
      have e2 := move_image (cyclicShift n) (by omega) h3n _ hm j
      rw [himg, hj] at e1 e2
      rw [move_cyclicShift T ht, cyclicShift_component] at e2
      exact ⟨j, hj.symm, e1, e2⟩
    have comp : ∀ π : Equiv.Perm (Fin m),
        (∀ j, move S I (Fin.castLE hmn j) = Fin.castLE hmn (π j)) →
        S.component m (by omega) hmn = π⁻¹ := by
      intro π hπ
      have : (S.component m (by omega) hmn)⁻¹ = π := by
        refine Equiv.ext fun j ↦ hf.injective ?_
        rw [← hπ j, hIdef, move_image S (by omega) hmn _ hf j]
      rw [← this, inv_inv]
    have cmove : ∀ j, move (cyclicShift n) I (Fin.castLE hmn j) =
        Fin.castLE hmn ((finRotate m)⁻¹ j) := by
      intro j
      rw [hIdef, move_image (cyclicShift n) (by omega) hmn _ hf j, cyclicShift_component]
    have hmemI : ∀ j, Fin.castLE hmn j ∈ I := fun j ↦ mem_image_of_mem _ (mem_univ j)
    have hI2 : 2 ≤ I.card := by omega
    constructor
    · intro h3
      have step : ∀ x ∈ I, cyclePred I (σ x) = x := by
        intro x hx
        have hy := hσI x hx
        have hxy := hσne x hx
        set y := σ x with hydef
        by_contra hw
        set z := cyclePred I y with hz
        have hzI : z ∈ I := cyclePred_mem hy
        have hzy : z ≠ y := cyclePred_ne_self hI2 hy
        have hT : ({x, y, z} : Finset (Fin n)).card = 3 := tri x hx z hzI hw hzy
        have hxT : x ∈ ({x, y, z} : Finset (Fin n)) := by simp
        have hyT : y ∈ ({x, y, z} : Finset (Fin n)) := by simp
        have hzT : z ∈ ({x, y, z} : Finset (Fin n)) := by simp
        have hmv : move S {x, y, z} x = cyclePred {x, y, z} x := by
          obtain ⟨j, -, e1, e2⟩ := enum _ hT x hxT
          rw [e1, e2, h3]
        have hcp : cyclePred {x, y, z} x = z := by
          have a := cyclePred_mem hxT
          have an := cyclePred_ne_self (by omega : 2 ≤ ({x, y, z} : Finset (Fin n)).card) hxT
          have := noT x hx z hzI hw hzy
          rw [← hydef, hmv] at this
          simp only [mem_insert, mem_singleton] at a
          exact (a.resolve_left an).resolve_left this
        have hT2 : 2 ≤ ({x, y, z} : Finset (Fin n)).card := by omega
        rcases lt_or_gt_of_ne hzy with hlt | hlt
        · rcases lt_or_gt_of_ne hxy with hyx | hyx
          · -- `y < x`
            have := le_cyclePred_of_lt hT2 hxT hyT hyx
            rw [hcp] at this
            exact absurd this (not_le.mpr hlt)
          · -- `x < y`, so `x < z < y`
            have hxz : x < z := lt_of_le_of_ne (le_cyclePred_of_lt hI2 hy hx hyx) (Ne.symm hw)
            have hmin : ∀ t ∈ ({x, y, z} : Finset (Fin n)), x ≤ t := by
              intro t ht
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              exacts [le_rfl, hyx.le, hxz.le]
            have := le_cyclePred_of_min hT2 hxT hmin hyT
            rw [hcp] at this
            exact absurd this (not_le.mpr hlt)
        · -- `y < z`: `y` is the least and `z` the greatest element of `I`
          have hymin : ∀ t ∈ I, y ≤ t := by
            intro t ht
            by_contra hty
            have := cyclePred_lt_of_exists_lt hI2 hy ⟨t, ht, not_le.mp hty⟩
            exact lt_asymm this hlt
          have hxz : x < z := lt_of_le_of_ne (le_cyclePred_of_min hI2 hy hymin hx) (Ne.symm hw)
          have hyx : y < x := lt_of_le_of_ne (hymin x hx) hxy
          have := cyclePred_lt_of_exists_lt hT2 hxT ⟨y, hyT, hyx⟩
          rw [hcp] at this
          exact lt_asymm this hxz
      refine (comp ((finRotate m)⁻¹) fun j ↦ ?_).trans (inv_inv _)
      rw [← cmove j]
      have key : ∀ x ∈ I, move (cyclicShift n) I (σ x) = x := fun x hx ↦ by
        rw [move_cyclicShift I (hσI x hx)]; exact step x hx
      have := key (move S I (Fin.castLE hmn j)) (move_mem S I (hmemI j))
      rwa [show σ (move S I (Fin.castLE hmn j)) = Fin.castLE hmn j from
        Equiv.symm_apply_apply _ _, eq_comm] at this
    · intro h3
      have step : ∀ x ∈ I, cyclePred I x = σ x := by
        intro x hx
        have hy := hσI x hx
        have hxy := hσne x hx
        set y := σ x with hydef
        by_contra hw
        set z := cyclePred I x with hz
        have hzI : z ∈ I := cyclePred_mem hx
        have hzx : z ≠ x := cyclePred_ne_self hI2 hx
        have hT : ({x, y, z} : Finset (Fin n)).card = 3 := tri x hx z hzI hzx hw
        have hxT : x ∈ ({x, y, z} : Finset (Fin n)) := by simp
        have hyT : y ∈ ({x, y, z} : Finset (Fin n)) := by simp
        have hzT : z ∈ ({x, y, z} : Finset (Fin n)) := by simp
        have hT2 : 2 ≤ ({x, y, z} : Finset (Fin n)).card := by omega
        have hcp : cyclePred {x, y, z} x = y := by
          obtain ⟨j, ej, e1, e2⟩ := enum _ hT x hxT
          have hne := noT x hx z hzI hzx hw
          rw [← hydef] at hne
          have a := move_mem S _ hxT
          have an := move_ne S hS hT2 hxT
          have hmz : move S {x, y, z} x = z := by
            simp only [mem_insert, mem_singleton] at a
            exact (a.resolve_left an).resolve_left hne
          have c := cyclePred_mem hxT
          have cn := cyclePred_ne_self hT2 hxT
          have cz : cyclePred {x, y, z} x ≠ z := by
            intro hcz
            have e : (S.component 3 (by omega) h3n)⁻¹ j = (finRotate 3)⁻¹ j :=
              (({x, y, z} : Finset (Fin n)).orderEmbOfFin hT).injective
                (e1.symm.trans (hmz.trans (hcz.symm.trans e2)))
            rw [h3, inv_inv] at e
            have : ∀ i : Fin 3, finRotate 3 i ≠ (finRotate 3)⁻¹ i := by decide
            exact this j e
          simp only [mem_insert, mem_singleton] at c
          exact (c.resolve_left cn).resolve_right cz
        rcases lt_or_gt_of_ne hzx with hlt | hlt
        · rcases lt_or_gt_of_ne hxy with hyx | hyx
          · -- `y < x`, so `y < z < x`
            have hyz : y < z := lt_of_le_of_ne (le_cyclePred_of_lt hI2 hx hy hyx) (Ne.symm hw)
            have := le_cyclePred_of_lt hT2 hxT hzT hlt
            rw [hcp] at this
            exact absurd this (not_le.mpr hyz)
          · -- `x < y`
            have := cyclePred_lt_of_exists_lt hT2 hxT ⟨z, hzT, hlt⟩
            rw [hcp] at this
            exact lt_asymm this hyx
        · -- `x < z`: `x` is the least and `z` the greatest element of `I`
          have hxmin : ∀ t ∈ I, x ≤ t := by
            intro t ht
            by_contra htx
            have := cyclePred_lt_of_exists_lt hI2 hx ⟨t, ht, not_le.mp htx⟩
            exact lt_asymm this hlt
          have hyz : y < z := lt_of_le_of_ne (le_cyclePred_of_min hI2 hx hxmin hy) (Ne.symm hw)
          have hmin : ∀ t ∈ ({x, y, z} : Finset (Fin n)), x ≤ t := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            exacts [le_rfl, hxmin _ hy, hlt.le]
          have := le_cyclePred_of_min hT2 hxT hmin hzT
          rw [hcp] at this
          exact absurd this (not_le.mpr hyz)
      refine comp (finRotate m) fun j ↦ ?_
      have key : ∀ x ∈ I, move (cyclicShift n) I x = σ x := fun x hx ↦ by
        rw [move_cyclicShift I hx]; exact step x hx
      have hj : move (cyclicShift n) I (Fin.castLE hmn (finRotate m j)) = Fin.castLE hmn j := by
        rw [cmove]; exact congrArg _ (Equiv.symm_apply_apply _ _)
      rw [key _ (hmemI _)] at hj
      rw [← hj, hρσ]
  have all : ∀ π : ∀ k : ℕ, Equiv.Perm (Fin k), π 2 = finRotate 2 →
      (∀ k (hk : 3 ≤ k) (hkn : k ≤ n), S.component k (by omega) hkn = π k) →
      ∀ k (hk1 : 1 ≤ k) (hkn : k ≤ n), S.component k hk1 hkn = π k := by
    intro π h2 h k hk1 hkn
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk
    · exact Subsingleton.elim _ _
    · rw [h2]; exact perm_fin_two _ (hder 2 le_rfl hkn)
    · exact h k hk hkn
  rcases perm_fin_three _ (hder 3 (by omega) h3n) with h3 | h3
  · left
    refine Strategy.ext (funext fun k ↦ funext fun hk1 ↦ funext fun hkn ↦ ?_)
    refine all (fun k ↦ finRotate k) rfl (fun k hk hkn ↦ ?_) k hk1 hkn
    rcases eq_or_lt_of_le hk with rfl | hk4
    · exact h3
    · exact (main k hk4 hkn).1 h3
  · right
    refine Strategy.ext (funext fun k ↦ funext fun hk1 ↦ funext fun hkn ↦ ?_)
    refine all (fun k ↦ (finRotate k)⁻¹) (by decide) (fun k hk hkn ↦ ?_) k hk1 hkn
    rcases eq_or_lt_of_le hk with rfl | hk4
    · exact h3
    · exact (main k hk4 hkn).2 h3

/-- The symmetry-corrected form of Conjecture 4.2. -/
theorem bestCubicConjectureUpToReversal_holds : BestCubicConjectureUpToReversal := by
  intro n hn S hS h1 h2
  by_contra h
  rcases eq_of_coeff_three_ge S hn hS (not_lt.mp h) with h | h
  · exact h1 h
  · exact h2 h

/-- Every deranged strategy has cubic coefficient at most that of the cyclic shift. -/
theorem coeff_three_le_cyclicShift (hS : S.IsDeranged) :
    S.genPoly.coeff 3 ≤ (cyclicShift n).genPoly.coeff 3 := by
  rw [coeff_three S hS, coeff_three _ (cyclicShift_isCyclic n).isDeranged]
  exact sum_le_sum fun I _ ↦ good_le S hS I

/-- The equality case. -/
theorem coeff_three_eq_iff (hn : 4 ≤ n) (hS : S.IsDeranged) :
    S.genPoly.coeff 3 = (cyclicShift n).genPoly.coeff 3 ↔
      S = cyclicShift n ∨ S = allCyclicShiftLeft n := by
  refine ⟨fun h ↦ eq_of_coeff_three_ge S hn hS h.ge, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · rw [genPoly_allCyclicShiftLeft]

end Papers.arxiv_2506_23452
