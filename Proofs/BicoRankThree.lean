import Proofs.BicoRank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/-!
# The rank of non-singular bicomplex matrices without entries in `O₂` can be at most 3

This sharpens `BicoRank.exists_rho_le`. The components of the matrix are `X⁻¹` and `(X S^s)⁻¹` with
`s = ⌊n / 2⌋`. If two rows of a submatrix are not separated by columns in the cyclic order, then
they are proportional. A non-singular submatrix of order 4 that contains a non-singular one of
order 3 would give two disjoint chords `{c, c + s}` and `{e, e + s}` of the `n`-cycle, but such
chords always cross.
-/

namespace BicoRank

open Matrix

/-- Two proportional rows. -/
theorem det_eq_zero_of_row {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} {a b : Fin k} (hab : a ≠ b)
    {t : ℂ} (h : ∀ j, M a j = t * M b j) : M.det = 0 := by
  have h1 : M = M.updateRow a (t • M b) := by
    rw [show t • M b = M a from (funext h).symm, updateRow_eq_self]
  rw [h1, det_updateRow_smul]
  refine mul_eq_zero_of_right _ (det_zero_of_row_eq hab ?_)
  rw [updateRow_self, updateRow_ne hab.symm]

section Combinatorics

/-- Four columns in four gaps, three of them (all but `c`) in three gaps. -/
theorem count {y1 y2 y3 w1 w2 w3 c : ℕ}
    (a1 : (y1 ≤ w1 ∧ w1 < y2) ∨ (y1 ≤ w2 ∧ w2 < y2) ∨ (y1 ≤ w3 ∧ w3 < y2))
    (a2 : (y2 ≤ w1 ∧ w1 < y3) ∨ (y2 ≤ w2 ∧ w2 < y3) ∨ (y2 ≤ w3 ∧ w3 < y3))
    (b1 : c < y1 ∨ w1 < y1 ∨ w2 < y1 ∨ w3 < y1)
    (b2 : y3 ≤ c ∨ y3 ≤ w1 ∨ y3 ≤ w2 ∨ y3 ≤ w3) :
    (c < y1 ∨ y3 ≤ c) ∧ ((y1 ≤ w1 ∧ w1 < y3 ∧ y1 ≤ w2 ∧ w2 < y3) ∨
      (y1 ≤ w1 ∧ w1 < y3 ∧ y1 ≤ w3 ∧ w3 < y3) ∨ (y1 ≤ w2 ∧ w2 < y3 ∧ y1 ≤ w3 ∧ w3 < y3)) := by
  rcases a1 with a1 | a1 | a1 <;> rcases a2 with a2 | a2 | a2 <;> omega

/-- Two chords of length `s = ⌊n / 2⌋` cross. -/
theorem cross {n s y1 y3 c c' e e' : ℕ} (h1 : 2 * s ≤ n) (h2 : n ≤ 2 * s + 1) (hc : c < n)
    (he : e < n) (hc' : c' = c + s ∧ c + s < n ∨ c' + n = c + s)
    (he' : e' = e + s ∧ e + s < n ∨ e' + n = e + s) (i1 : c < y1 ∨ y3 ≤ c) (i2 : c' < y1 ∨ y3 ≤ c')
    (i3 : y1 ≤ e) (i4 : e < y3) (i5 : y1 ≤ e') (i6 : e' < y3) : False := by
  omega

end Combinatorics

variable (m : ℕ)

theorem val_sub_of_le {i j r : Fin (m + 4)} (h : (i - r).val ≤ (j - r).val) :
    (j - i).val + (i - r).val = (j - r).val := by
  have h1 : j - i = (j - r) - (i - r) := (sub_sub_sub_cancel_right j i r).symm
  rw [h1, Fin.sub_val_of_le h]
  omega

theorem val_sub_of_lt {i j r : Fin (m + 4)} (h : (j - r).val < (i - r).val) :
    (j - i).val + (i - r).val = (m + 4) + (j - r).val := by
  have h1 : j - i = (j - r) - (i - r) := (sub_sub_sub_cancel_right j i r).symm
  have h2 := (Fin.coe_sub_iff_lt (a := j - r) (b := i - r)).2 h
  rw [h1, h2]
  have := (i - r).isLt
  omega

/-- In a non-singular submatrix of `X⁻¹` any two rows are separated by columns, on both sides. -/
theorem separated {k : ℕ} (f g : Fin k → Fin (m + 4)) (r : Fin (m + 4))
    (hd : ((P m).submatrix f g).det ≠ 0) {a b : Fin k}
    (hlt : (f a - r).val < (f b - r).val) :
    (∃ e, (f a - r).val ≤ (g e - r).val ∧ (g e - r).val < (f b - r).val) ∧
      ∃ e, (g e - r).val < (f a - r).val ∨ (f b - r).val ≤ (g e - r).val := by
  have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ hlt
  constructor
  · by_contra h
    push Not at h
    refine hd (det_eq_zero_of_row hab (t := (-2) ^ ((f b - r).val - (f a - r).val)) fun e => ?_)
    have h1 : (g e - f a).val = ((f b - r).val - (f a - r).val) + (g e - f b).val := by
      by_cases h2 : (f a - r).val ≤ (g e - r).val
      · have h3 := val_sub_of_le m h2
        have h4 := val_sub_of_le m (h e h2)
        omega
      · have h3 := val_sub_of_lt m (not_le.1 h2)
        have h4 := val_sub_of_lt m ((not_le.1 h2).trans hlt)
        omega
    simp only [submatrix_apply, P]
    rw [h1, pow_add]
    ring
  · by_contra h
    push Not at h
    refine hd (det_eq_zero_of_row hab.symm
      (t := (-2) ^ ((m + 4) - ((f b - r).val - (f a - r).val))) fun e => ?_)
    have h1 : (g e - f b).val =
        ((m + 4) - ((f b - r).val - (f a - r).val)) + (g e - f a).val := by
      have h3 := val_sub_of_le m (h e).1
      have h4 := val_sub_of_lt m (h e).2
      have := (f b - r).isLt
      omega
    simp only [submatrix_apply, P]
    rw [h1, pow_add]
    ring

/-- The matrix with components `X⁻¹` and `(X S^s)⁻¹`. -/
noncomputable def As (s : Fin (m + 4)) : Matrix (Fin (m + 4)) (Fin (m + 4)) C2 :=
  fun i j => (P m i j, P m (i - s) j)

/-- The inverse of `As`. -/
def Bs (s : Fin (m + 4)) : Matrix (Fin (m + 4)) (Fin (m + 4)) C2 :=
  fun i j => (X m i j, X m i (j - s))

theorem Bs_mul_As (s : Fin (m + 4)) : Bs m s * As m s = 1 := by
  have h : ∀ i j, ∑ k, X m i k * P m k j = (1 : Matrix (Fin (m + 4)) (Fin (m + 4)) ℂ) i j := by
    intro i j
    rw [← X_mul_P, Matrix.mul_apply]
  ext i j
  · simp only [Matrix.mul_apply, Bs, As, Prod.fst_sum, Prod.mk_mul_mk, h]
    simp only [Matrix.one_apply]
    split_ifs <;> rfl
  · simp only [Matrix.mul_apply, Bs, As, Prod.snd_sum, Prod.mk_mul_mk]
    refine ((Equiv.sum_comp (Equiv.subRight s)
      (fun k => X m i k * P m k j)).trans (h i j)).trans ?_
    simp only [Matrix.one_apply]
    split_ifs <;> rfl

theorem det_fst {k : ℕ} {s : Fin (m + 4)} {f g : Fin k → Fin (m + 4)}
    (h : IsUnit ((As m s).submatrix f g).det) : ((P m).submatrix f g).det ≠ 0 := by
  have h1 := (h.map (RingHom.fst ℂ ℂ)).ne_zero
  rw [RingHom.map_det] at h1
  exact h1

theorem det_snd {k : ℕ} {s : Fin (m + 4)} {f g : Fin k → Fin (m + 4)}
    (h : IsUnit ((As m s).submatrix f g).det) :
    ((P m).submatrix f fun e => g e + s).det ≠ 0 := by
  have h1 := (h.map (RingHom.snd ℂ ℂ)).ne_zero
  rw [RingHom.map_det] at h1
  have h2 : (RingHom.snd ℂ ℂ).mapMatrix ((As m s).submatrix f g) =
      (P m).submatrix f fun e => g e + s := by
    ext a b
    change P m (f a - s) (g b) = P m (f a) (g b + s)
    unfold P
    rw [show g b - (f a - s) = g b + s - f a by abel]
  rwa [h2] at h1

/-- The main lemma in terms of the three rows `x`, the row `r`, the three columns `y` and the
column `c`. The numbers are positions in the cycle that starts at `r`. -/
theorem no_nested {s : Fin (m + 4)} (hs : s.val = (m + 4) / 2) (f3 g3 : Fin 3 ↪o Fin (m + 4))
    (f4 g4 : Fin 4 ↪o Fin (m + 4)) (h3 : IsUnit ((As m s).submatrix f3 g3).det)
    (h4 : IsUnit ((As m s).submatrix f4 g4).det) (hf : Set.range f3 ⊆ Set.range f4)
    (hg : Set.range g3 ⊆ Set.range g4) : False := by
  -- the new row and the new column
  have new : ∀ (u : Fin 3 ↪o Fin (m + 4)) (v : Fin 4 ↪o Fin (m + 4)), Set.range u ⊆ Set.range v →
      ∃ z, (∃ a, v a = z) ∧ (∀ a, u a ≠ z) ∧ ∀ a, v a = z ∨ ∃ b, v a = u b := by
    intro u v huv
    have c3 : (Finset.univ.image u).card = 3 := by
      rw [Finset.card_image_of_injective _ u.injective]; rfl
    have c4 : (Finset.univ.image v).card = 4 := by
      rw [Finset.card_image_of_injective _ v.injective]; rfl
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := Finset.univ.image u) (t := Finset.univ.image v) (by rw [c3, c4]; norm_num)
    have hsub : insert z (Finset.univ.image u) ⊆ Finset.univ.image v := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hz
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, hb⟩ := huv ⟨a, rfl⟩
        exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_insert_of_notMem hz', c3, c4])
    refine ⟨z, ?_, fun a ha => hz' (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩), fun a => ?_⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hz
      exact ⟨a, ha⟩
    · have h1 : v a ∈ insert z (Finset.univ.image u) := by
        rw [heq]; exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_insert.1 h1 with h | h
      · exact Or.inl h
      · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
        exact Or.inr ⟨b, hb.symm⟩
  obtain ⟨r, ⟨r4, hr4⟩, hr3, -⟩ := new f3 f4 hf
  obtain ⟨c, -, -, hc4⟩ := new g3 g4 hg
  -- sort the rows
  let v : Fin 3 → ℕ := fun a => (f3 a - r).val
  have vinj : ∀ a b, v a = v b → a = b := fun a b h =>
    f3.injective (sub_left_injective (Fin.ext h))
  have vpos : ∀ a, 0 < v a := fun a => Nat.pos_of_ne_zero fun h =>
    hr3 a (sub_eq_zero.1 (Fin.ext h))
  obtain ⟨a1, a2, a3, h12, h23⟩ : ∃ a1 a2 a3, v a1 < v a2 ∧ v a2 < v a3 := by
    have e01 : v 0 ≠ v 1 := fun h => absurd (vinj _ _ h) (by decide)
    have e02 : v 0 ≠ v 2 := fun h => absurd (vinj _ _ h) (by decide)
    have e12 : v 1 ≠ v 2 := fun h => absurd (vinj _ _ h) (by decide)
    rcases lt_or_gt_of_ne e01 with h | h <;> rcases lt_or_gt_of_ne e02 with h' | h' <;>
      rcases lt_or_gt_of_ne e12 with h'' | h''
    · exact ⟨0, 1, 2, h, h''⟩
    · exact ⟨0, 2, 1, h', h''⟩
    · omega
    · exact ⟨2, 0, 1, h', h⟩
    · exact ⟨1, 0, 2, h, h'⟩
    · omega
    · exact ⟨1, 2, 0, h'', h'⟩
    · exact ⟨2, 1, 0, h'', h⟩
  have hrow : ∀ a, ∃ b, f4 b = f3 a := fun a => hf ⟨a, rfl⟩
  -- the consequences for one component
  have key : ∀ t : Fin (m + 4), ((P m).submatrix f3 fun e => g3 e + t).det ≠ 0 →
      ((P m).submatrix f4 fun e => g4 e + t).det ≠ 0 →
      ((c + t - r).val < v a1 ∨ v a3 ≤ (c + t - r).val) ∧ ((v a1 ≤ (g3 0 + t - r).val ∧
        (g3 0 + t - r).val < v a3 ∧ v a1 ≤ (g3 1 + t - r).val ∧ (g3 1 + t - r).val < v a3) ∨
      (v a1 ≤ (g3 0 + t - r).val ∧ (g3 0 + t - r).val < v a3 ∧ v a1 ≤ (g3 2 + t - r).val ∧
        (g3 2 + t - r).val < v a3) ∨
      (v a1 ≤ (g3 1 + t - r).val ∧ (g3 1 + t - r).val < v a3 ∧ v a1 ≤ (g3 2 + t - r).val ∧
        (g3 2 + t - r).val < v a3)) := by
    intro t d3 d4
    have p1 := (separated m _ _ r d3 h12).1
    have p2 := (separated m _ _ r d3 h23).1
    rw [Fin.exists_fin_succ, Fin.exists_fin_two] at p1 p2
    have hz : (f4 r4 - r).val = 0 := by rw [hr4, sub_self]; rfl
    obtain ⟨b1, hb1⟩ := hrow a1
    obtain ⟨b3, hb3⟩ := hrow a3
    have q1 := (separated m _ _ r d4 (a := r4) (b := b1) (by rw [hz, hb1]; exact vpos a1)).1
    have q3 := (separated m _ _ r d4 (a := r4) (b := b3) (by rw [hz, hb3]; exact vpos a3)).2
    rw [hz, hb1] at q1
    rw [hz, hb3] at q3
    have cols : ∀ T : ℕ → Prop, (∃ e, T (g4 e + t - r).val) → T (c + t - r).val ∨
        T (g3 0 + t - r).val ∨ T (g3 1 + t - r).val ∨ T (g3 2 + t - r).val := by
      rintro T ⟨e, he⟩
      rcases hc4 e with h | ⟨b, h⟩
      · rw [h] at he; exact Or.inl he
      · rw [h] at he
        fin_cases b
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl he))
        · exact Or.inr (Or.inr (Or.inr he))
    refine count p1 p2 (cols (fun x => x < v a1) ?_) (cols (fun x => v a3 ≤ x) ?_)
    · obtain ⟨e, -, he⟩ := q1
      exact ⟨e, he⟩
    · obtain ⟨e, he⟩ := q3
      exact ⟨e, he.resolve_left (Nat.not_lt_zero _)⟩
  obtain ⟨i1, i2⟩ := key 0 (by simpa using det_fst m h3) (by simpa using det_fst m h4)
  obtain ⟨j1, j2⟩ := key s (det_snd m h3) (det_snd m h4)
  simp only [add_zero] at i1 i2
  have shift : ∀ x : Fin (m + 4), (x + s - r).val = (x - r).val + s.val ∧
      (x - r).val + s.val < m + 4 ∨ (x + s - r).val + (m + 4) = (x - r).val + s.val := by
    intro x
    rw [show x + s - r = (x - r) + s by abel, Fin.val_add_eq_ite]
    split_ifs with h
    · right; omega
    · left; omega
  have fin : ∀ e, v a1 ≤ (g3 e - r).val → (g3 e - r).val < v a3 → v a1 ≤ (g3 e + s - r).val →
      (g3 e + s - r).val < v a3 → False := fun e k1 k2 k3 k4 =>
    cross (n := m + 4) (s := s.val) (by omega) (by omega) (c - r).isLt (g3 e - r).isLt (shift c)
      (shift (g3 e)) i1 j1 k1 k2 k3 k4
  rcases i2 with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ <;>
    rcases j2 with ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩
  · exact fin 0 k1 k2 l1 l2
  · exact fin 0 k1 k2 l1 l2
  · exact fin 1 k3 k4 l1 l2
  · exact fin 0 k1 k2 l1 l2
  · exact fin 0 k1 k2 l1 l2
  · exact fin 2 k3 k4 l3 l4
  · exact fin 1 k1 k2 l3 l4
  · exact fin 2 k3 k4 l3 l4
  · exact fin 1 k1 k2 l1 l2

/-- For every `n ≥ 4` there is a non-singular bicomplex `n × n` matrix without entries in `O₂` whose
rank is at most 3. -/
theorem exists_rho_le_three (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) C2,
      IsUnit A.det ∧ (∀ i j, IsUnit (A i j)) ∧ rho A ≤ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let s : Fin (m + 4) := ⟨(m + 4) / 2, by omega⟩
  refine ⟨As m s, Matrix.isUnit_det_of_right_inverse (mul_eq_one_comm.1 (Bs_mul_As m s)),
    fun i j => Prod.isUnit_iff.2 ⟨(P_ne_zero m _ _).isUnit, (P_ne_zero m _ _).isUnit⟩, ?_⟩
  by_contra h
  have h1 : 3 < rho (As m s) := by omega
  obtain ⟨f, g, hu, hn⟩ : HasChain (As m s) (rho (As m s)) := by
    classical
    exact Nat.findGreatest_of_ne_zero rfl (by unfold rho at h1; omega)
  have h2 := hn ⟨2, by omega⟩ ⟨3, h1⟩ (by simp)
  exact no_nested m rfl (f ⟨2, by omega⟩) (g ⟨2, by omega⟩) (f ⟨3, h1⟩) (g ⟨3, h1⟩) (hu _) (hu _)
    h2.1 h2.2

end BicoRank
