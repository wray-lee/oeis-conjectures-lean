import Proofs.LehmerFin_Defs
import Proofs.LehmerHomomesy_Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin

/-!
# The combinatorial part of the finite recursion

`patOf` is the bijection between words of insertion ranks and permutations, its
entries are the Lehmer code entries, `valF` of the initial family counts pattern
occurrences, `valF` only depends on one value of the family at each total width,
and the one-step sum over slots exchanges the insertion of a new leftmost letter
with the averaging inside `stepOne`.
-/

open Finset

namespace LehmerLim

/-- The first letter of `patOf (j+1) (i, s)` is `i`. -/
lemma patOf_zero {j : ℕ} (i : Fin (j + 1)) (s : Slots j) :
    patOf (j + 1) (i, s) 0 = i := by
  show ((finSuccEquiv' i).symm ((Equiv.optionCongr (patOf j s)) ((finSuccEquiv' 0) 0))) = i
  rw [show ((finSuccEquiv' 0) 0) = (none : Option (Fin j)) from finSuccEquiv'_at 0]
  simp

/-- The remaining letters of `patOf (j+1) (i, s)` are `patOf j s` with values shifted past `i`. -/
lemma patOf_succ {j : ℕ} (i : Fin (j + 1)) (s : Slots j) (p : Fin j) :
    patOf (j + 1) (i, s) p.succ = i.succAbove (patOf j s p) := by
  show (finSuccEquiv' i).symm ((Equiv.optionCongr (patOf j s)) ((finSuccEquiv' 0) p.succ)) = _
  rw [show ((finSuccEquiv' 0) p.succ) = some p from by
    rw [← Fin.succAbove_zero_apply p]; exact finSuccEquiv'_succAbove 0 p]
  simp

/-- Value formula for `succAbove`. -/
lemma succAbove_val {j : ℕ} (i : Fin (j + 1)) (v : Fin j) :
    (i.succAbove v).1 = if v.1 < i.1 then v.1 else v.1 + 1 := by
  by_cases h : v.1 < i.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt i v (Fin.lt_iff_val_lt_val.2 (by
      rw [Fin.val_castSucc]; exact h))]
    exact Fin.val_castSucc v
  · rw [if_neg h, Fin.succAbove_of_le_castSucc i v (Fin.le_iff_val_le_val.2 (by
      rw [Fin.val_castSucc]; omega))]
    exact Fin.val_succ v

/-- `patOf j` is injective, by induction on `j`. -/
lemma patOf_injective : ∀ (j : ℕ), Function.Injective (patOf j)
  | 0 => fun a b _ => Unit.ext a b
  | j + 1 => by
    intro s₁ s₂ h
    obtain ⟨i₁, t₁⟩ := s₁
    obtain ⟨i₂, t₂⟩ := s₂
    have hi : i₁ = i₂ := by
      have h0 := congrArg (fun σ : Equiv.Perm (Fin (j + 1)) => σ 0) h
      rw [patOf_zero, patOf_zero] at h0
      exact h0
    subst hi
    have ht : patOf j t₁ = patOf j t₂ := by
      ext p
      have hp := congrArg (fun σ : Equiv.Perm (Fin (j + 1)) => σ p.succ) h
      rw [patOf_succ, patOf_succ] at hp
      exact congrArg Fin.val ((Fin.strictMono_succAbove i₁).injective hp)
    rw [patOf_injective j ht]

/-- There are `j !` words of insertion ranks. -/
lemma card_slots : ∀ (j : ℕ), Fintype.card (Slots j) = j.factorial
  | 0 => rfl
  | j + 1 => by
    show Fintype.card (Fin (j + 1) × Slots j) = (j + 1) * j.factorial
    rw [Fintype.card_prod, Fintype.card_fin, card_slots j]

/-- The permutation with the given insertion ranks. -/
noncomputable def slotsEquiv (n : ℕ) : Slots n ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (patOf n)
    ((Fintype.bijective_iff_injective_and_card (patOf n)).mpr
      ⟨patOf_injective n, by rw [card_slots, Fintype.card_perm, Fintype.card_fin]⟩)

/-- The `p`-th entry of the word of insertion ranks. -/
def entry : (n : ℕ) → Slots n → Fin n → ℕ
  | 0, _, _ => 0
  | _ + 1, (i, s), p => if h : p.1 = 0 then i.1 else entry _ s ⟨p.1 - 1, by have := p.2; omega⟩

/-- `entry` at the zero position is the first insertion rank. -/
lemma entry_zero {j : ℕ} (i : Fin (j + 1)) (s : Slots j) :
    entry (j + 1) (i, s) 0 = i.1 := by simp [entry]

/-- `entry` at a successor position is the corresponding entry of the tail. -/
lemma entry_succ {j : ℕ} (i : Fin (j + 1)) (s : Slots j) (p : Fin j) :
    entry (j + 1) (i, s) p.succ = entry j s p := by
  have h1 : entry (j + 1) (i, s) p.succ =
      (if h : p.succ.1 = 0 then i.1 else entry j s ⟨p.succ.1 - 1, by have := p.2; omega⟩) := rfl
  rw [h1, dif_neg (by simp), show (⟨p.succ.1 - 1, by have := p.2; omega⟩ : Fin j) = p from
    Fin.ext (by simp)]

/-- The Lehmer code entry of `patOf n s` at `p` is the `p`-th insertion rank. -/
theorem lehmerCodeOf_patOf : ∀ (n : ℕ) (s : Slots n) (p : Fin n),
    (LehmerHomomesy.lehmerCodeOf (patOf n s) p).1 = entry n s p
  | 0, _, p => absurd p.2 (by simp)
  | j + 1, (i, s), p => by
    by_cases hp : p.1 = 0
    · have hp0 : p = 0 := Fin.ext hp
      subst hp0
      rw [entry_zero]
      show ((Finset.univ.filter fun q => (0 : Fin (j + 1)) < q ∧
        patOf (j + 1) (i, s) q < patOf (j + 1) (i, s) 0).card) = i.1
      rw [patOf_zero]
      have hbij : ((Finset.univ.filter fun q : Fin (j + 1) => (0 : Fin (j + 1)) < q ∧
          patOf (j + 1) (i, s) q < i).card) = (Finset.Iio i).card := by
        apply Finset.card_bij (fun q _ => patOf (j + 1) (i, s) q)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact Finset.mem_Iio.2 hq.2
        · intro a _ b _ h
          exact (patOf (j + 1) (i, s)).injective h
        · intro v hv
          obtain ⟨q, hq⟩ := (patOf (j + 1) (i, s)).surjective v
          refine ⟨q, ?_, hq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · have hne : q ≠ 0 := by
              intro hq0
              subst hq0
              rw [patOf_zero] at hq
              rw [← hq] at hv
              exact (lt_irrefl i) (Finset.mem_Iio.1 hv)
            exact Fin.pos_iff_ne_zero.2 hne
          · rw [hq]; exact Finset.mem_Iio.1 hv
      rw [hbij, Fin.card_Iio]
    · obtain ⟨p', hp'⟩ : ∃ p' : Fin j, p = p'.succ := by
        refine ⟨⟨p.1 - 1, by have := p.2; omega⟩, ?_⟩
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      subst hp'
      rw [entry_succ]
      show ((Finset.univ.filter fun q => p'.succ < q ∧
        patOf (j + 1) (i, s) q < patOf (j + 1) (i, s) p'.succ).card) = entry j s p'
      rw [patOf_succ, ← lehmerCodeOf_patOf j s p']
      have hbij : ((Finset.univ.filter fun q : Fin (j + 1) => p'.succ < q ∧
          patOf (j + 1) (i, s) q < i.succAbove (patOf j s p')).card) =
          ((Finset.univ.filter fun q' : Fin j => p' < q' ∧
            patOf j s q' < patOf j s p').card) := by
        apply Finset.card_bij (fun q hq => q.pred (by
          have h1 : p'.succ < q := (Finset.mem_filter.1 hq).2.1
          exact Fin.ne_of_gt (Fin.lt_of_le_of_lt (Fin.zero_le _) h1)))
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          obtain ⟨q', rfl⟩ : ∃ q' : Fin j, q = q'.succ := by
            have hne : q ≠ 0 := Fin.ne_of_gt (Fin.lt_of_le_of_lt (Fin.zero_le _) hq.1)
            rcases Fin.eq_zero_or_eq_succ q with hq0 | ⟨q'', hq''⟩
            · exact absurd hq0 hne
            · exact ⟨q'', hq''⟩
          rw [patOf_succ] at hq
          refine ⟨?_, ?_⟩
          · have h1 := hq.1
            rw [Fin.lt_def] at h1 ⊢
            simp only [Fin.val_succ] at h1
            have h2 : (q'.succ.pred (Fin.succ_ne_zero q')).1 = q'.1 := by
              rw [Fin.val_pred]; simp
            rw [h2]
            omega
          · have h2 : (q'.succ.pred (Fin.succ_ne_zero q')) = q' :=
              Fin.pred_succ q'
            rw [h2]
            have h3 := hq.2
            rw [Fin.lt_def] at h3
            rw [succAbove_val, succAbove_val] at h3
            rw [Fin.lt_def]
            split_ifs at h3 with h1 h2 h2 h3 h3 <;> omega
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hane : a ≠ 0 := Fin.ne_of_gt (Fin.lt_of_le_of_lt (Fin.zero_le _) ha.1)
          have hbne : b ≠ 0 := Fin.ne_of_gt (Fin.lt_of_le_of_lt (Fin.zero_le _) hb.1)
          obtain ⟨a', ha'⟩ : ∃ a' : Fin j, a = a'.succ := by
            rcases Fin.eq_zero_or_eq_succ a with ha0 | ⟨a'', ha''⟩
            · exact absurd ha0 hane
            · exact ⟨a'', ha''⟩
          obtain ⟨b', hb'⟩ : ∃ b' : Fin j, b = b'.succ := by
            rcases Fin.eq_zero_or_eq_succ b with hb0 | ⟨b'', hb''⟩
            · exact absurd hb0 hbne
            · exact ⟨b'', hb''⟩
          subst ha'; subst hb'
          have e1 : a'.succ.pred (Fin.succ_ne_zero a') = a' :=
            Fin.pred_succ a'
          have e2 : b'.succ.pred (Fin.succ_ne_zero b') = b' :=
            Fin.pred_succ b'
          rw [e1, e2] at h
          have : a' = b' := h
          subst this
          rfl
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨v.succ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [patOf_succ]
            refine ⟨?_, ?_⟩
            · have h1 := hv.1
              rw [Fin.lt_def] at h1 ⊢
              simp only [Fin.val_succ] at h1 ⊢
              omega
            · have h3 := hv.2
              rw [Fin.lt_def] at h3 ⊢
              rw [succAbove_val, succAbove_val]
              split_ifs at h3 ⊢ with h1 h2 h2 <;> omega
          · have h1 : v.succ.pred (Fin.succ_ne_zero v) = v :=
              Fin.pred_succ v
            exact h1
      exact hbij

/-- The tail positions of `J` after position `p`, as a finset of `Fin (n+1)`. -/
def tailFinset {n : ℕ} (J : Finset (Fin n)) (p : Fin n) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun q : Fin n => p < q ∧ q ∈ J).image Fin.succ

/-- The gap vector of the empty set in the zero state. -/
lemma gap0_eq : ∀ (F : Fin (0 + 1) → ℕ), F = 0 → True := fun _ _ => trivial

/-- For a new leftmost letter with rank `ℓ`, there is a unique gap index `i` with
`below g i ≤ ℓ ≤ below g i + g i`, when `∑ i, (g i + 1) = n + 1` and `ℓ < n + 1`. -/
lemma exists_unique_gap {j : ℕ} (g : Fin (j + 1) → ℕ) (ℓ : ℕ) (hℓ : ℓ < ∑ i, (g i + 1)) :
    ∃! i : Fin (j + 1), below g i ≤ ℓ ∧ ℓ ≤ below g i + g i := by
  have hbelow_succ : ∀ (i : Fin (j + 1)) (h : i.1 + 1 < j + 1),
      below g ⟨i.1 + 1, h⟩ = below g i + (g i + 1) := by
    intro i h
    unfold below
    have h1 : (Finset.Iio ⟨i.1 + 1, h⟩) = insert i (Finset.Iio i) := by
      ext x
      simp only [Finset.mem_Iio, Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxi : x = i
        · exact Or.inl hxi
        · right
          have h1 : x.1 < i.1 + 1 := hx
          have h2 : x.1 ≠ i.1 := fun hh => hxi (Fin.ext hh)
          omega
      · intro hx
        rcases hx with hxi | hx
        · rw [hxi]
          exact Nat.lt_succ_self i.1
        · exact lt_trans hx (Nat.lt_succ_self i.1)
    rw [h1, Finset.sum_insert (by simp)]
    exact Nat.add_comm _ _
  have hbelow_last : below g (Fin.last j) + (g (Fin.last j) + 1) = ∑ l, (g l + 1) := by
    unfold below
    have h1 : (Finset.Iio (Fin.last j)) = Finset.univ.erase (Fin.last j) := by
      ext x
      simp only [Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx
        refine fun hh => ?_
        subst hh
        exact lt_irrefl _ hx
      · intro hx
        have hne : x ≠ Fin.last j := hx
        have hx2 := x.2
        have hne2 : x.1 ≠ j := fun hh => hne (Fin.ext hh)
        rw [Fin.lt_def]
        simp only [Fin.val_last]
        omega
    rw [h1]
    have h2 := Finset.add_sum_erase Finset.univ (fun l => g l + 1) (Finset.mem_univ (Fin.last j))
    omega
  have hmono : ∀ {a b : Fin (j + 1)}, a < b → below g a ≤ below g b := by
    intro a b hab
    unfold below
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_Iio.2 (lt_trans (Finset.mem_Iio.1 hx) hab)
    · intro x _ _
      exact Nat.zero_le _
  have hex : ∃ i : Fin (j + 1), below g i ≤ ℓ ∧ ℓ ≤ below g i + g i := by
    by_cases hne : (Finset.univ.filter fun i : Fin (j + 1) => ℓ < below g i).Nonempty
    · obtain ⟨i, hi, hmin'⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i : Fin (j + 1) => ℓ < below g i) (fun i => i.1) hne
      have hi' : ℓ < below g i := (Finset.mem_filter.1 hi).2
      have hmin : ∀ k : Fin (j + 1), ℓ < below g k → i.1 ≤ k.1 := fun k hk =>
        hmin' k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
      by_cases hi0 : i.1 = 0
      · refine ⟨i, ?_, ?_⟩
        · have : below g i = 0 := by
            unfold below
            rw [Finset.sum_eq_zero]
            intro a ha
            have ha' : a < i := Finset.mem_Iio.1 ha
            have : a.1 < 0 := by
              have h1 : a.1 < i.1 := ha'
              omega
            exact absurd this (Nat.not_lt_zero a.1)
          omega
        · have hcontra : False := by
            have h3 : below g i = 0 := by
              unfold below
              rw [Finset.sum_eq_zero]
              intro a ha
              have ha' : a < i := Finset.mem_Iio.1 ha
              have : a.1 < 0 := by
                have h1' : a.1 < i.1 := ha'
                omega
              exact absurd this (Nat.not_lt_zero a.1)
            omega
          exact hcontra.elim
      · obtain ⟨i', hi'⟩ : ∃ i' : Fin (j + 1), i'.1 + 1 = i.1 := by
          have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
          refine ⟨⟨i.1 - 1, by have h1 := i.2; omega⟩, ?_⟩
          show i.1 - 1 + 1 = i.1
          omega
        have hle : below g i' ≤ ℓ := by
          by_contra hc
          have h1 : i.1 ≤ i'.1 := hmin i' (by omega)
          have h2 : i'.1 + 1 = i.1 := hi'
          omega
        refine ⟨i', hle, ?_⟩
        have h3 : below g i' + (g i' + 1) = below g i := by
          have hh : i'.1 + 1 < j + 1 := by rw [hi']; exact i.2
          have := hbelow_succ i' hh
          have heq : (⟨i'.1 + 1, hh⟩ : Fin (j + 1)) = i := Fin.ext hi'
          rw [heq] at this
          exact this.symm
        omega
    · refine ⟨Fin.last j, ?_, ?_⟩
      · have h1 : ∀ i, ¬ ℓ < below g i := by
          intro i hi
          exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
        have h2 := h1 (Fin.last j)
        omega
      · have h2 : below g (Fin.last j) + (g (Fin.last j) + 1) = ∑ l, (g l + 1) := hbelow_last
        have h3 : below g (Fin.last j) ≤ ℓ := by
          have h1 : ∀ i, ¬ ℓ < below g i := by
            intro i hi
            exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
          have h4 := h1 (Fin.last j)
          omega
        omega
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, ?_⟩
  rintro i hi
  by_contra hne
  rcases lt_trichotomy i₀ i with hlt | heq | hgt
  · have h1 : below g i ≤ ℓ := hi.1
    have h2 : ℓ ≤ below g i₀ + g i₀ := hi₀.2
    have hstep : below g i₀ + (g i₀ + 1) ≤ below g i := by
      by_cases hh : i₀.1 + 1 < j + 1
      · have hsucc := hbelow_succ i₀ hh
        have hle : (⟨i₀.1 + 1, hh⟩ : Fin (j + 1)) ≤ i := by
          rw [Fin.le_iff_val_le_val]
          have h1 : i₀.1 + 1 ≤ i.1 := by
            have := Fin.lt_iff_val_lt_val.1 hlt
            omega
          exact h1
        have hle2 : below g ⟨i₀.1 + 1, hh⟩ ≤ below g i := by
          by_cases hlt2 : (⟨i₀.1 + 1, hh⟩ : Fin (j + 1)) < i
          · exact hmono hlt2
          · have heq2 : (⟨i₀.1 + 1, hh⟩ : Fin (j + 1)) = i := by
              apply Fin.ext
              have h1 : i₀.1 + 1 ≤ i.1 := by
                have := Fin.lt_iff_val_lt_val.1 hlt
                omega
              have h2 : ¬ i₀.1 + 1 < i.1 := fun hh2 => hlt2 (Fin.lt_iff_val_lt_val.2 hh2)
              omega
            rw [heq2]
        omega
      · have hi0last : i₀ = Fin.last j := by
          apply Fin.ext
          have h1 := i₀.2
          have h2 : i₀.1 = j := by omega
          simp [Fin.val_last]
          omega
        subst hi0last
        have := Fin.lt_iff_val_lt_val.1 hlt
        have h2 : (Fin.last j).1 < j + 1 := by omega
        omega
    omega
  · exact hne heq.symm
  · have h1 : below g i₀ ≤ ℓ := hi₀.1
    have h2 : ℓ ≤ below g i + g i := hi.2
    have hstep : below g i + (g i + 1) ≤ below g i₀ := by
      by_cases hh : i.1 + 1 < j + 1
      · have hsucc := hbelow_succ i hh
        have hle2 : below g ⟨i.1 + 1, hh⟩ ≤ below g i₀ := by
          by_cases hlt2 : (⟨i.1 + 1, hh⟩ : Fin (j + 1)) < i₀
          · exact hmono hlt2
          · have heq2 : (⟨i.1 + 1, hh⟩ : Fin (j + 1)) = i₀ := by
              apply Fin.ext
              have h1 : i.1 + 1 ≤ i₀.1 := by
                have := Fin.lt_iff_val_lt_val.1 hgt
                omega
              have h2 : ¬ i.1 + 1 < i₀.1 := fun hh2 => hlt2 (Fin.lt_iff_val_lt_val.2 hh2)
              show i.1 + 1 = i₀.1
              omega
            rw [heq2]
        omega
      · have hilast : i = Fin.last j := by
          apply Fin.ext
          have h1 := i.2
          have h2 : i.1 = j := by omega
          simp [Fin.val_last]
          omega
        subst hilast
        have := Fin.lt_iff_val_lt_val.1 hgt
        omega
    omega

/-- The unique gap index for a new letter of rank `ℓ` in the state `g`. -/
noncomputable def gapIdx {j : ℕ} (g : Fin (j + 1) → ℕ) (ℓ : ℕ) (hℓ : ℓ < ∑ i, (g i + 1)) :
    Fin (j + 1) :=
  (exists_unique_gap g ℓ hℓ).choose

/-- The defining property of `gapIdx`. -/
lemma gapIdx_spec {j : ℕ} (g : Fin (j + 1) → ℕ) (ℓ : ℕ) (hℓ : ℓ < ∑ i, (g i + 1)) :
    below g (gapIdx g ℓ hℓ) ≤ ℓ ∧ ℓ ≤ below g (gapIdx g ℓ hℓ) + g (gapIdx g ℓ hℓ) :=
  (exists_unique_gap g ℓ hℓ).choose_spec.1

/-- A state of the recursion: the number of marked letters, their insertion-rank
word, and the gap vector. -/
abbrev St : Type := Σ j : ℕ, Slots j × (Fin (j + 1) → ℕ)

/-- Evaluation of a family at a state. -/
def appF (Φ : FFam) (x : St) : ℂ := Φ x.1 x.2.1 x.2.2

/-- A total version of `gapIdx`, defaulting to `0` outside its range. -/
noncomputable def gapIdxT {j : ℕ} (g : Fin (j + 1) → ℕ) (ℓ : ℕ) : Fin (j + 1) :=
  if h : ℓ < ∑ i, (g i + 1) then gapIdx g ℓ h else 0

/-- The defining property of `gapIdxT` within its range. -/
lemma gapIdxT_spec {j : ℕ} (g : Fin (j + 1) → ℕ) (ℓ : ℕ) (hℓ : ℓ < ∑ i, (g i + 1)) :
    below g (gapIdxT g ℓ) ≤ ℓ ∧ ℓ ≤ below g (gapIdxT g ℓ) + g (gapIdxT g ℓ) := by
  rw [gapIdxT, dif_pos hℓ]
  exact gapIdx_spec g ℓ hℓ

/-- Uniqueness of the gap index for `gapIdxT`. -/
lemma eq_gapIdxT_of_mem {j : ℕ} (g : Fin (j + 1) → ℕ) (ℓ : ℕ) (hℓ : ℓ < ∑ i, (g i + 1))
    {i : Fin (j + 1)} (hi : below g i ≤ ℓ ∧ ℓ ≤ below g i + g i) : i = gapIdxT g ℓ := by
  rw [gapIdxT, dif_pos hℓ]
  exact (exists_unique_gap g ℓ hℓ).choose_spec.2 i hi

/-- The sum `∑ i, (update g i v i + 1)` is `∑ i, (g i + 1) + 1`. -/
lemma sum_update_add_one {j : ℕ} (g : Fin (j + 1) → ℕ) (i : Fin (j + 1)) :
    ∑ l, (Function.update g i (g i + 1) l + 1) = (∑ l, (g l + 1)) + 1 := by
  rw [Fin.sum_univ_succAbove (fun l => Function.update g i (g i + 1) l + 1) i,
    Fin.sum_univ_succAbove (fun l => g l + 1) i]
  have h1 : ∀ l : Fin j, Function.update g i (g i + 1) (i.succAbove l) + 1 = g (i.succAbove l) + 1 :=
    fun l => by rw [Function.update_of_ne (Fin.succAbove_ne i l)]
  rw [Finset.sum_congr rfl fun l _ => h1 l]
  rw [Function.update_self]
  omega

/-- The value of `split` at a successor position. -/
lemma split_succAbove {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (g : Fin (j + 1) → ℕ)
    (l : Fin (j + 1)) :
    split i b b' g (i.castSucc.succAbove l) = Function.update g i b' l := by
  rw [split, Fin.insertNth_apply_succAbove]

/-- The sum `∑ i, (split i b b' g i + 1)` is `∑ i, (g i + 1) + 1`. -/
lemma sum_split_add_one {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (g : Fin (j + 1) → ℕ)
    (hbb : b + b' = g i) :
    ∑ l, (split i b b' g l + 1) = (∑ l, (g l + 1)) + 1 := by
  rw [Fin.sum_univ_succAbove (fun l => split i b b' g l + 1) i.castSucc,
    Fin.sum_univ_succAbove (fun l => g l + 1) i]
  have h0 : split i b b' g i.castSucc = b := by
    show Fin.insertNth (α := fun _ => ℕ) i.castSucc b (Function.update g i b') i.castSucc = b
    exact Fin.insertNth_apply_same (α := fun _ => ℕ) i.castSucc b _
  rw [h0]
  rw [Finset.sum_congr rfl fun l _ => by rw [split_succAbove]]
  rw [Fin.sum_univ_succAbove (fun l => Function.update g i b' l + 1) i]
  have h2 : ∀ l : Fin j, Function.update g i b' (i.succAbove l) + 1 = g (i.succAbove l) + 1 :=
    fun l => by rw [Function.update_of_ne (Fin.succAbove_ne i l)]
  rw [Finset.sum_congr rfl fun l _ => h2 l, Function.update_self]
  omega

/-- The state after following the marked subset `B` of the positions, built
backwards along the recursion: the new leftmost letter is unmarked or marked,
in the unique gap where its rank falls. -/
noncomputable def mark : (n : ℕ) → Slots n → (Fin n → Bool) → St
  | 0, _, _ => ⟨0, (), 0⟩
  | n + 1, (ℓ, s), B =>
    let x := mark n s (fun p => B p.succ)
    let g := x.2.2
    let i := gapIdxT g ℓ.1
    if B 0 = true then
      ⟨x.1 + 1, (i, x.2.1), split i (ℓ.1 - below g i) (below g i + g i - ℓ.1) g⟩
    else
      ⟨x.1, x.2.1, Function.update g i (g i + 1)⟩

/-- One step of `mark` when position `0` is marked. -/
lemma mark_succ_true (n : ℕ) (ℓ : Fin (n + 1)) (s : Slots n) (B : Fin (n + 1) → Bool)
    (hB : B 0 = true) :
    mark (n + 1) (ℓ, s) B =
      let x := mark n s (fun p => B p.succ)
      let g := x.2.2
      let i := gapIdxT g ℓ.1
      ⟨x.1 + 1, (i, x.2.1), split i (ℓ.1 - below g i) (below g i + g i - ℓ.1) g⟩ := by
  rw [mark]; exact if_pos hB

/-- One step of `mark` when position `0` is unmarked. -/
lemma mark_succ_false (n : ℕ) (ℓ : Fin (n + 1)) (s : Slots n) (B : Fin (n + 1) → Bool)
    (hB : B 0 = false) :
    mark (n + 1) (ℓ, s) B =
      let x := mark n s (fun p => B p.succ)
      let g := x.2.2
      let i := gapIdxT g ℓ.1
      ⟨x.1, x.2.1, Function.update g i (g i + 1)⟩ := by
  rw [mark]; exact if_neg (by simp [hB])

/-- The width invariant of `mark`: the gap widths sum to one more than the number
of positions processed. -/
lemma mark_width : ∀ (n : ℕ) (s : Slots n) (B : Fin n → Bool),
    ∑ i, ((mark n s B).2.2 i + 1) = n + 1
  | 0, _, _ => by
    change ∑ i : Fin 1, ((0 : Fin 1 → ℕ) i + 1) = 1
    simp
  | n + 1, (ℓ, s), B => by
    have h1 := mark_width n s (fun p => B p.succ)
    have hℓ : ℓ.1 < ∑ i, ((mark n s (fun p => B p.succ)).2.2 i + 1) := by
      rw [h1]; exact ℓ.2
    cases hB : B 0 with
    | true =>
      have hspec := gapIdxT_spec (mark n s (fun p => B p.succ)).2.2 ℓ.1 hℓ
      rw [mark_succ_true n ℓ s B hB]
      dsimp only
      rw [sum_split_add_one _ _ _ _ (by omega), h1]
    | false =>
      rw [mark_succ_false n ℓ s B hB]
      dsimp only
      rw [sum_update_add_one, h1]

/-- When `ℓ` is in range, `stepOne ℓ` picks out only the term at `gapIdxT g ℓ`. -/
lemma stepOne_eq_gapIdxT {j : ℕ} (ℓ : ℕ) (Φ : FFam) (t : Slots j) (g : Fin (j + 1) → ℕ)
    (hℓ : ℓ < ∑ i, (g i + 1)) :
    let i := gapIdxT g ℓ
    stepOne ℓ Φ j t g =
      Φ j t (Function.update g i (g i + 1)) +
        Φ (j + 1) (i, t) (split i (ℓ - below g i) (below g i + g i - ℓ) g) := by
  intro i
  unfold stepOne
  rw [Finset.sum_eq_single i]
  · exact if_pos (gapIdxT_spec g ℓ hℓ)
  · intro i' _ hne
    exact if_neg fun hc => hne (eq_gapIdxT_of_mem g ℓ hℓ hc)
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Expansion of `valF` as a sum over all marked subsets `B : Fin n → Bool`. -/
lemma valF_eq_sum_mark : ∀ (n : ℕ) (s : Slots n) (Φ : FFam),
    valF n s Φ = ∑ B : Fin n → Bool, appF Φ (mark n s B)
  | 0, _, Φ => by
    rw [Fintype.sum_unique]
    rfl
  | n + 1, (ℓ, s), Φ => by
    change valF n s (stepOne ℓ.1 Φ) = ∑ B : Fin (n + 1) → Bool, appF Φ (mark (n + 1) (ℓ, s) B)
    rw [valF_eq_sum_mark n s (stepOne ℓ.1 Φ)]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun B' _ => ?_
    have hsum : ∑ i, ((mark n s B').2.2 i + 1) = n + 1 := mark_width n s B'
    have hℓ : ℓ.1 < ∑ i, ((mark n s B').2.2 i + 1) := by rw [hsum]; exact ℓ.2
    rw [Fintype.sum_bool]
    have ht : (fun p : Fin n => Fin.cons (α := fun _ => Bool) true B' p.succ) = B' :=
      funext fun p => by simp
    have hf : (fun p : Fin n => Fin.cons (α := fun _ => Bool) false B' p.succ) = B' :=
      funext fun p => by simp
    change stepOne ℓ.1 Φ (mark n s B').1 (mark n s B').2.1 (mark n s B').2.2 =
      appF Φ (mark (n + 1) (ℓ, s) (Fin.cons (α := fun _ => Bool) true B')) +
        appF Φ (mark (n + 1) (ℓ, s) (Fin.cons (α := fun _ => Bool) false B'))
    rw [mark_succ_true n ℓ s (Fin.cons (α := fun _ => Bool) true B') rfl,
      mark_succ_false n ℓ s (Fin.cons (α := fun _ => Bool) false B') rfl]
    dsimp only [appF]
    rw [ht, hf, stepOne_eq_gapIdxT ℓ.1 Φ _ _ hℓ, add_comm]

/-- For any finite subset `M` of `Fin n`, the rank map `v ↦ (M.filter (· < v)).card`
maps `M` bijectively onto `{0, ..., M.card - 1}`. -/
lemma card_mem_filter_rank_eq {n : ℕ} (M : Finset (Fin n)) (r : ℕ) (hr : r < M.card) :
    (M.filter fun m => (M.filter (· < m)).card = r).card = 1 := by
  let e := M.orderEmbOfFin rfl
  have hmem_e : ∀ m ∈ M, ∃ a : Fin M.card, e a = m := fun m hm => by
    have hm' : m ∈ Finset.univ.image e := by
      rw [Finset.image_orderEmbOfFin_univ M rfl]; exact hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hm'
    exact ⟨a, ha⟩
  have hrank : ∀ a : Fin M.card, (M.filter (· < e a)).card = a.1 := by
    intro a
    symm
    rw [← Fin.card_Iio a]
    apply Finset.card_bij (fun b _ => e b)
    · intro b hb
      exact Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem M rfl b,
        e.strictMono (Finset.mem_Iio.1 hb)⟩
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro m hm
      obtain ⟨hmM, hmlt⟩ := Finset.mem_filter.1 hm
      obtain ⟨b, rfl⟩ := hmem_e m hmM
      exact ⟨b, Finset.mem_Iio.2 (e.lt_iff_lt.1 hmlt), rfl⟩
  rw [Finset.card_eq_one]
  refine ⟨e ⟨r, hr⟩, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hrm⟩
    obtain ⟨a, rfl⟩ := hmem_e m hm
    rw [hrank a] at hrm
    exact congrArg e (Fin.ext hrm)
  · rintro rfl
    exact ⟨Finset.orderEmbOfFin_mem M rfl ⟨r, hr⟩, hrank ⟨r, hr⟩⟩

/-- If `g l` counts the elements of `Fin n \ M` of `M`-rank `l`, then `below g i`
counts all elements of `Fin n` of `M`-rank `< i`. -/
lemma below_eq_card_rank_lt {n j : ℕ} (M : Finset (Fin n)) (hM : M.card = j)
    (g : Fin (j + 1) → ℕ)
    (hg : ∀ l : Fin (j + 1),
      g l = (Finset.univ.filter fun v : Fin n => v ∉ M ∧ (M.filter (· < v)).card = l.1).card)
    (i : Fin (j + 1)) :
    below g i = (Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card < i.1).card := by
  have hstep : ∀ l : Fin (j + 1), l.1 < j →
      g l + 1 = (Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card = l.1).card := by
    intro l hl
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card = l.1)
      (p := (· ∈ M))
    have h1 : (Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card = l.1).filter (· ∈ M) =
        M.filter fun m => (M.filter (· < m)).card = l.1 := by ext v; simp [and_comm]
    have h2 : (Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card = l.1).filter (· ∉ M) =
        Finset.univ.filter fun v : Fin n => v ∉ M ∧ (M.filter (· < v)).card = l.1 := by
      ext v; simp [and_comm]
    rw [h1, h2, card_mem_filter_rank_eq M l.1 (by omega), ← hg l] at hpart
    omega
  unfold below
  calc ∑ l ∈ Finset.Iio i, (g l + 1)
      = ∑ l ∈ Finset.Iio i,
          (Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card = l.1).card :=
        Finset.sum_congr rfl fun l hl => hstep l (by have := Finset.mem_Iio.1 hl; omega)
    _ = (Finset.univ.filter fun v : Fin n => (M.filter (· < v)).card < i.1).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨l, hl, hlv⟩; rw [hlv]; exact hl
          · intro hv; exact ⟨⟨(M.filter (· < v)).card, by omega⟩, hv, rfl⟩
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hva hvb
          have ha := (Finset.mem_filter.1 hva).2
          have hb := (Finset.mem_filter.1 hvb).2
          exact hab (Fin.ext (ha.symm.trans hb))

/-- Under the gap-count invariant, `gapIdxT g ℓ` equals the number of marked values `< ℓ`. -/
lemma gapIdxT_val_eq_card_lt {n j : ℕ} (M : Finset (Fin n)) (hM : M.card = j)
    (g : Fin (j + 1) → ℕ) (ℓ : Fin (n + 1))
    (hg : ∀ l : Fin (j + 1),
      g l = (Finset.univ.filter fun v : Fin n => v ∉ M ∧ (M.filter (· < v)).card = l.1).card)
    (hℓ : ℓ.1 < ∑ i, (g i + 1)) :
    (gapIdxT g ℓ.1).1 = (M.filter fun m => m.1 < ℓ.1).card := by
  set r := (M.filter fun m => m.1 < ℓ.1).card with hr_def
  have hr_le : r ≤ j := by rw [← hM]; exact Finset.card_filter_le _ _
  set i₀ : Fin (j + 1) := ⟨r, by omega⟩
  have hcard_lt : (Finset.univ.filter fun v : Fin n => v.1 < ℓ.1).card = ℓ.1 := by
    have hbij : (Finset.univ.filter fun v : Fin n => v.1 < ℓ.1).card =
        (Finset.range ℓ.1).card := by
      apply Finset.card_bij (fun v _ => v.1)
      · intro v hv; exact Finset.mem_range.2 (Finset.mem_filter.1 hv).2
      · intro a _ b _ h; exact Fin.ext h
      · intro x hx
        exact ⟨⟨x, by have := Finset.mem_range.1 hx; have := ℓ.2; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hx⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hlo : below g i₀ ≤ ℓ.1 := by
    rw [below_eq_card_rank_lt M hM g hg i₀, ← hcard_lt]
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    change (M.filter (· < v)).card < r at hv
    by_contra hge
    have hsub : M.filter (fun m => m.1 < ℓ.1) ⊆ M.filter (· < v) := fun m hm => by
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, show m.1 < v.1 by omega⟩
    have := Finset.card_le_card hsub
    omega
  have hhi : ℓ.1 ≤ below g i₀ + g i₀ := by
    rw [below_eq_card_rank_lt M hM g hg i₀, hg i₀, ← hcard_lt,
      ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hsub : M.filter (· < v) ⊆ M.filter (fun m => m.1 < ℓ.1) := fun m hm => by
        simp only [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, lt_trans hm.2 hv⟩
      by_cases hvM : v ∈ M
      · left
        have hss : M.filter (· < v) ⊂ M.filter (fun m => m.1 < ℓ.1) :=
          Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => by
            have : v ∈ M.filter (· < v) := by rw [he]; exact Finset.mem_filter.2 ⟨hvM, hv⟩
            exact lt_irrefl v (Finset.mem_filter.1 this).2⟩
        exact Finset.card_lt_card hss
      · rcases eq_or_lt_of_le (Finset.card_le_card hsub) with heq | hlt
        · exact Or.inr ⟨hvM, heq⟩
        · exact Or.inl hlt
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.1 hv1).2
      have h2 := (Finset.mem_filter.1 hv2).2.2
      change (M.filter (· < v)).card < r at h1
      change (M.filter (· < v)).card = r at h2
      omega
  exact congrArg Fin.val (eq_gapIdxT_of_mem g ℓ.1 hℓ ⟨hlo, hhi⟩).symm

/-- The set of marked positions encoded by `B : Fin n → Bool`. -/
def posSet {n : ℕ} (B : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun p => B p = true

/-- The set of marked values in `patOf n s` encoded by `B : Fin n → Bool`. -/
def markedSet (n : ℕ) (s : Slots n) (B : Fin n → Bool) : Finset (Fin n) :=
  (posSet B).image (patOf n s)

/-- `i.succAbove v < i` iff `v.1 < i.1`. -/
lemma succAbove_lt_self_iff {n : ℕ} (i : Fin (n + 1)) (v : Fin n) :
    i.succAbove v < i ↔ v.1 < i.1 := by
  rw [Fin.lt_def, succAbove_val]
  split_ifs with h <;> omega

/-- `i < i.succAbove v` iff `i.1 ≤ v.1`. -/
lemma self_lt_succAbove_iff {n : ℕ} (i : Fin (n + 1)) (v : Fin n) :
    i < i.succAbove v ↔ i.1 ≤ v.1 := by
  rw [Fin.lt_def, succAbove_val]
  split_ifs with h <;> omega

/-- `split i b b' g` evaluated at `i.castSucc.succAbove l` is `Function.update g i b' l`. -/
lemma split_at_same {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (g : Fin (j + 1) → ℕ) :
    split i b b' g i.castSucc = b := by
  change Fin.insertNth (α := fun _ => ℕ) i.castSucc b (Function.update g i b') i.castSucc = b
  exact Fin.insertNth_apply_same (α := fun _ => ℕ) i.castSucc b _

/-- Evaluation of `split i b b' g` at a position below `i`. -/
lemma split_of_lt {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (g : Fin (j + 1) → ℕ)
    (l : Fin (j + 2)) (hl : l.1 < i.1) :
    split i b b' g l = g ⟨l.1, by omega⟩ := by
  let l' : Fin (j + 1) := ⟨l.1, by omega⟩
  have heq : i.castSucc.succAbove l' = l := by
    rw [Fin.succAbove_castSucc_of_lt i l' (show l'.1 < i.1 from hl)]
    exact Fin.ext rfl
  calc split i b b' g l
      = split i b b' g (i.castSucc.succAbove l') := by rw [heq]
    _ = Function.update g i b' l' := split_succAbove i b b' g l'
    _ = g l' := Function.update_of_ne (fun h => by
          have := congrArg Fin.val h; change l.1 = i.1 at this; omega) _ _

/-- Evaluation of `split i b b' g` at `i.succ`. -/
lemma split_at_succ {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (g : Fin (j + 1) → ℕ) :
    split i b b' g i.succ = b' := by
  have heq : i.castSucc.succAbove i = i.succ := Fin.succAbove_castSucc_self i
  rw [← heq, split_succAbove, Function.update_self]

/-- Evaluation of `split i b b' g` at a position above `i.succ`. -/
lemma split_of_gt {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (g : Fin (j + 1) → ℕ)
    (l : Fin (j + 2)) (hl : i.1 + 1 < l.1) :
    split i b b' g l = g ⟨l.1 - 1, by have := l.2; omega⟩ := by
  let l' : Fin (j + 1) := ⟨l.1 - 1, by have := l.2; omega⟩
  have heq : i.castSucc.succAbove l' = l := by
    rw [Fin.succAbove_castSucc_of_le i l' (show i.1 ≤ l.1 - 1 by omega)]
    exact Fin.ext (by change l.1 - 1 + 1 = l.1; omega)
  calc split i b b' g l
      = split i b b' g (i.castSucc.succAbove l') := by rw [heq]
    _ = Function.update g i b' l' := split_succAbove i b b' g l'
    _ = g l' := Function.update_of_ne (fun h => by
          have := congrArg Fin.val h; change l.1 - 1 = i.1 at this; omega) _ _

/-- The marked positions for `B : Fin (n + 1) → Bool` with `B 0 = false`. -/
lemma posSet_false {n : ℕ} (B : Fin (n + 1) → Bool) (hB : B 0 = false) :
    posSet B = (posSet (fun p : Fin n => B p.succ)).image Fin.succ := by
  ext p
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hp
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · simp [hB] at hp
    · exact ⟨q, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact hq

/-- The marked positions for `B : Fin (n + 1) → Bool` with `B 0 = true`. -/
lemma posSet_true {n : ℕ} (B : Fin (n + 1) → Bool) (hB : B 0 = true) :
    posSet B = insert 0 ((posSet (fun p : Fin n => B p.succ)).image Fin.succ) := by
  ext p
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · intro hp
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, hp, rfl⟩
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact hB
    · exact hq

/-- The marked values for `B : Fin (n + 1) → Bool` with `B 0 = false`. -/
lemma markedSet_false {n : ℕ} (ℓ : Fin (n + 1)) (s : Slots n) (B : Fin (n + 1) → Bool)
    (hB : B 0 = false) :
    markedSet (n + 1) (ℓ, s) B =
      (markedSet n s (fun p => B p.succ)).image ℓ.succAbove := by
  unfold markedSet
  rw [posSet_false B hB, Finset.image_image, Finset.image_image]
  ext v
  simp only [Finset.mem_image, Function.comp_apply, patOf_succ]

/-- The marked values for `B : Fin (n + 1) → Bool` with `B 0 = true`. -/
lemma markedSet_true {n : ℕ} (ℓ : Fin (n + 1)) (s : Slots n) (B : Fin (n + 1) → Bool)
    (hB : B 0 = true) :
    markedSet (n + 1) (ℓ, s) B =
      insert ℓ ((markedSet n s (fun p => B p.succ)).image ℓ.succAbove) := by
  unfold markedSet
  rw [posSet_true B hB, Finset.image_insert, Finset.image_image, Finset.image_image, patOf_zero]
  congr 1

/-- Number of elements of `M'.image ℓ.succAbove` strictly below `ℓ`. -/
lemma card_image_succAbove_lt_self {n : ℕ} (ℓ : Fin (n + 1)) (M' : Finset (Fin n)) :
    ((M'.image ℓ.succAbove).filter (· < ℓ)).card = (M'.filter fun m => m.1 < ℓ.1).card := by
  symm
  apply Finset.card_bij (fun m _ => ℓ.succAbove m)
  · intro m hm
    obtain ⟨hm', hlt⟩ := Finset.mem_filter.1 hm
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hm', (succAbove_lt_self_iff ℓ m).2 hlt⟩
  · intro a _ b _ h; exact (Fin.strictMono_succAbove ℓ).injective h
  · intro w hw
    obtain ⟨hwM, hwlt⟩ := Finset.mem_filter.1 hw
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hwM
    exact ⟨m, Finset.mem_filter.2 ⟨hm', (succAbove_lt_self_iff ℓ m).1 hwlt⟩, rfl⟩

/-- Number of elements of `M'.image ℓ.succAbove` strictly below `ℓ.succAbove v`. -/
lemma card_image_succAbove_lt {n : ℕ} (ℓ : Fin (n + 1)) (M' : Finset (Fin n)) (v : Fin n) :
    ((M'.image ℓ.succAbove).filter (· < ℓ.succAbove v)).card = (M'.filter (· < v)).card := by
  symm
  apply Finset.card_bij (fun m _ => ℓ.succAbove m)
  · intro m hm
    obtain ⟨hm', hlt⟩ := Finset.mem_filter.1 hm
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hm', Fin.succAbove_lt_succAbove_iff.2 hlt⟩
  · intro a _ b _ h; exact (Fin.strictMono_succAbove ℓ).injective h
  · intro w hw
    obtain ⟨hwM, hwlt⟩ := Finset.mem_filter.1 hw
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hwM
    exact ⟨m, Finset.mem_filter.2 ⟨hm', Fin.succAbove_lt_succAbove_iff.1 hwlt⟩, rfl⟩

/-- The `M`-rank of `v` in `insert ℓ (M'.image ℓ.succAbove)` for `v = ℓ.succAbove u`. -/
lemma card_insert_image_lt {n : ℕ} (ℓ : Fin (n + 1)) (M' : Finset (Fin n)) (u : Fin n) :
    ((insert ℓ (M'.image ℓ.succAbove)).filter (· < ℓ.succAbove u)).card =
      (M'.filter (· < u)).card + if ℓ.1 ≤ u.1 then 1 else 0 := by
  rw [Finset.filter_insert]
  by_cases h : ℓ.1 ≤ u.1
  · rw [if_pos ((self_lt_succAbove_iff ℓ u).2 h), if_pos h,
      Finset.card_insert_of_notMem (by
        intro hm
        obtain ⟨m, _, heq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hm).1
        exact Fin.succAbove_ne ℓ m heq),
      card_image_succAbove_lt]
  · rw [if_neg (fun hlt => h ((self_lt_succAbove_iff ℓ u).1 hlt)), if_neg h,
      card_image_succAbove_lt, add_zero]

/-- The semantic invariant step when position `0` is unmarked. -/
lemma mark_sem_false {n j : ℕ} (ℓ : Fin (n + 1)) (s : Slots n) (B : Fin (n + 1) → Bool)
    (hB : B 0 = false) (t : Slots j) (g : Fin (j + 1) → ℕ)
    (hx : mark n s (fun p => B p.succ) = ⟨j, t, g⟩)
    (hcard' : (posSet (fun p => B p.succ)).card = j)
    (hpat' : ∀ a : Fin j,
      (patOf j t a).1 = ((markedSet n s (fun p => B p.succ)).filter
        (· < patOf n s ((posSet (fun p => B p.succ)).orderEmbOfFin hcard' a))).card)
    (hgap' : ∀ l : Fin (j + 1),
      g l = (Finset.univ.filter fun v : Fin n =>
        v ∉ markedSet n s (fun p => B p.succ) ∧
          ((markedSet n s (fun p => B p.succ)).filter (· < v)).card = l.1).card) :
    let i := gapIdxT g ℓ.1
    ∃ hcard : (posSet B).card = j,
      (∀ a : Fin j,
        (patOf j t a).1 = ((markedSet (n + 1) (ℓ, s) B).filter
          (· < patOf (n + 1) (ℓ, s) ((posSet B).orderEmbOfFin hcard a))).card) ∧
      (∀ l : Fin (j + 1),
        Function.update g i (g i + 1) l = (Finset.univ.filter fun v : Fin (n + 1) =>
          v ∉ markedSet (n + 1) (ℓ, s) B ∧
            ((markedSet (n + 1) (ℓ, s) B).filter (· < v)).card = l.1).card) := by
  intro i
  set B' : Fin n → Bool := fun p => B p.succ
  set M' := markedSet n s B'
  have hM'card : M'.card = j := by
    rw [show M' = (posSet B').image (patOf n s) from rfl,
      Finset.card_image_of_injective _ (patOf n s).injective, hcard']
  have hℓ : ℓ.1 < ∑ r, (g r + 1) := by
    have hw := mark_width n s B'
    rw [hx] at hw
    change ∑ r, (g r + 1) = n + 1 at hw
    rw [hw]; exact ℓ.2
  have hi_eq : i.1 = (M'.filter fun m => m.1 < ℓ.1).card :=
    gapIdxT_val_eq_card_lt M' hM'card g ℓ hgap' hℓ
  have hcard : (posSet B).card = j := by
    rw [posSet_false B hB, Finset.card_image_of_injective _ (Fin.succ_injective n), hcard']
  refine ⟨hcard, ?_, ?_⟩
  · intro a
    have hemb : (fun x : Fin j => ((posSet B').orderEmbOfFin hcard' x).succ) =
        (posSet B).orderEmbOfFin hcard := by
      apply Finset.orderEmbOfFin_unique hcard
      · intro x; rw [posSet_false B hB]
        exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)
      · exact (fun _ _ hab => Fin.succ_lt_succ_iff.2 ((Finset.orderEmbOfFin _ _).strictMono hab))
    have hea : (posSet B).orderEmbOfFin hcard a = ((posSet B').orderEmbOfFin hcard' a).succ :=
      (congrFun hemb a).symm
    rw [hea, patOf_succ, markedSet_false ℓ s B hB, card_image_succAbove_lt]
    exact hpat' a
  · intro l
    have hM := markedSet_false ℓ s B hB
    let S' : Finset (Fin n) := Finset.univ.filter fun u => u ∉ M' ∧ (M'.filter (· < u)).card = l.1
    have hsub : (Finset.univ.filter fun v : Fin (n + 1) =>
        v ∉ markedSet (n + 1) (ℓ, s) B ∧
          ((markedSet (n + 1) (ℓ, s) B).filter (· < v)).card = l.1) =
        if l = i then insert ℓ (S'.image ℓ.succAbove) else S'.image ℓ.succAbove := by
      ext v
      rw [hM]
      change (v ∈ Finset.univ.filter fun v =>
          v ∉ M'.image ℓ.succAbove ∧ ((M'.image ℓ.succAbove).filter (· < v)).card = l.1) ↔ _
      rcases eq_or_ne v ℓ with hvl | hne
      · subst v
        have hnotM : ℓ ∉ M'.image ℓ.succAbove := by
          intro hm; obtain ⟨m, _, heq⟩ := Finset.mem_image.1 hm; exact Fin.succAbove_ne ℓ m heq
        have hrk : ((M'.image ℓ.succAbove).filter (· < ℓ)).card = i.1 := by
          rw [card_image_succAbove_lt_self, hi_eq]
        have hnotImg : ℓ ∉ S'.image ℓ.succAbove := by
          intro hm; obtain ⟨m, _, heq⟩ := Finset.mem_image.1 hm; exact Fin.succAbove_ne ℓ m heq
        by_cases hl : l = i
        · rw [if_pos hl, hl]
          simp [hnotM, hrk]
        · rw [if_neg hl]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnotM,
            not_false_eq_true, hrk, hnotImg, iff_false]
          exact fun h => hl (Fin.ext h.symm)
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
        have hin : ℓ.succAbove u ∈ M'.image ℓ.succAbove ↔ u ∈ M' := by
          constructor
          · intro hm; obtain ⟨m, hm', heq⟩ := Finset.mem_image.1 hm
            rwa [(Fin.strictMono_succAbove ℓ).injective heq] at hm'
          · exact Finset.mem_image_of_mem _
        have hmemS : ℓ.succAbove u ∈ S'.image ℓ.succAbove ↔ u ∈ S' := by
          constructor
          · intro hm; obtain ⟨m, hm', heq⟩ := Finset.mem_image.1 hm
            rwa [(Fin.strictMono_succAbove ℓ).injective heq] at hm'
          · exact Finset.mem_image_of_mem _
        have hlhs : (ℓ.succAbove u ∈ Finset.univ.filter fun v =>
            v ∉ M'.image ℓ.succAbove ∧ ((M'.image ℓ.succAbove).filter (· < v)).card = l.1) ↔
            u ∈ S' := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hin,
            card_image_succAbove_lt, S']
        by_cases hl : l = i
        · rw [if_pos hl, Finset.mem_insert, or_iff_right (Fin.succAbove_ne ℓ u), hmemS, hlhs]
        · rw [if_neg hl, hmemS, hlhs]
    rw [hsub]
    by_cases hl : l = i
    · rw [if_pos hl, hl, Function.update_self,
        Finset.card_insert_of_notMem (by
          intro hm; obtain ⟨m, _, heq⟩ := Finset.mem_image.1 hm; exact Fin.succAbove_ne ℓ m heq),
        Finset.card_image_of_injective _ (Fin.strictMono_succAbove ℓ).injective, ← hl, hgap' l]
    · rw [if_neg hl, Function.update_of_ne hl,
        Finset.card_image_of_injective _ (Fin.strictMono_succAbove ℓ).injective, hgap' l]

/-- The semantic invariant step when position `0` is marked. -/
lemma mark_sem_true {n j : ℕ} (ℓ : Fin (n + 1)) (s : Slots n) (B : Fin (n + 1) → Bool)
    (hB : B 0 = true) (t : Slots j) (g : Fin (j + 1) → ℕ)
    (hx : mark n s (fun p => B p.succ) = ⟨j, t, g⟩)
    (hcard' : (posSet (fun p => B p.succ)).card = j)
    (hpat' : ∀ a : Fin j,
      (patOf j t a).1 = ((markedSet n s (fun p => B p.succ)).filter
        (· < patOf n s ((posSet (fun p => B p.succ)).orderEmbOfFin hcard' a))).card)
    (hgap' : ∀ l : Fin (j + 1),
      g l = (Finset.univ.filter fun v : Fin n =>
        v ∉ markedSet n s (fun p => B p.succ) ∧
          ((markedSet n s (fun p => B p.succ)).filter (· < v)).card = l.1).card) :
    let i := gapIdxT g ℓ.1
    ∃ hcard : (posSet B).card = j + 1,
      (∀ a : Fin (j + 1),
        (patOf (j + 1) (i, t) a).1 = ((markedSet (n + 1) (ℓ, s) B).filter
          (· < patOf (n + 1) (ℓ, s) ((posSet B).orderEmbOfFin hcard a))).card) ∧
      (∀ l : Fin (j + 2),
        split i (ℓ.1 - below g i) (below g i + g i - ℓ.1) g l =
          (Finset.univ.filter fun v : Fin (n + 1) =>
            v ∉ markedSet (n + 1) (ℓ, s) B ∧
              ((markedSet (n + 1) (ℓ, s) B).filter (· < v)).card = l.1).card) := by
  intro i
  set B' : Fin n → Bool := fun p => B p.succ
  set M' := markedSet n s B'
  have hM'card : M'.card = j := by
    rw [show M' = (posSet B').image (patOf n s) from rfl,
      Finset.card_image_of_injective _ (patOf n s).injective, hcard']
  have hℓ : ℓ.1 < ∑ r, (g r + 1) := by
    have hw := mark_width n s B'
    rw [hx] at hw
    change ∑ r, (g r + 1) = n + 1 at hw
    rw [hw]; exact ℓ.2
  have hspec : below g i ≤ ℓ.1 ∧ ℓ.1 ≤ below g i + g i := gapIdxT_spec g ℓ.1 hℓ
  have hi_eq : i.1 = (M'.filter fun m => m.1 < ℓ.1).card :=
    gapIdxT_val_eq_card_lt M' hM'card g ℓ hgap' hℓ
  have hM := markedSet_true ℓ s B hB
  have hcard : (posSet B).card = j + 1 := by
    rw [posSet_true B hB, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Fin.succ_injective n), hcard']
  have hr_le_of_lt : ∀ u : Fin n, u.1 < ℓ.1 → (M'.filter (· < u)).card ≤ i.1 := by
    intro u hu
    rw [hi_eq]
    exact Finset.card_le_card fun m hm => by
      obtain ⟨hm', hmu⟩ := Finset.mem_filter.1 hm
      exact Finset.mem_filter.2 ⟨hm', lt_trans hmu hu⟩
  have hr_lt_of_mem_lt : ∀ u : Fin n, u ∈ M' → u.1 < ℓ.1 → (M'.filter (· < u)).card < i.1 := by
    intro u huM hu
    rw [hi_eq]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun m hm => ?_, fun he => ?_⟩)
    · obtain ⟨hm', hmu⟩ := Finset.mem_filter.1 hm
      exact Finset.mem_filter.2 ⟨hm', lt_trans hmu hu⟩
    · have : u ∈ M'.filter (· < u) := by rw [he]; exact Finset.mem_filter.2 ⟨huM, hu⟩
      exact lt_irrefl u (Finset.mem_filter.1 this).2
  have hle_r_of_le : ∀ u : Fin n, ℓ.1 ≤ u.1 → i.1 ≤ (M'.filter (· < u)).card := by
    intro u hu
    rw [hi_eq]
    exact Finset.card_le_card fun m hm => by
      obtain ⟨hm', hml⟩ := Finset.mem_filter.1 hm
      exact Finset.mem_filter.2 ⟨hm', show m.1 < u.1 by omega⟩
  refine ⟨hcard, ?_, ?_⟩
  · intro a
    let e : Fin (j + 1) → Fin (n + 1) :=
      Fin.cons 0 (fun x : Fin j => ((posSet B').orderEmbOfFin hcard' x).succ)
    have hemb : e = (posSet B).orderEmbOfFin hcard := by
      apply Finset.orderEmbOfFin_unique hcard
      · intro x
        rw [posSet_true B hB]
        refine Fin.cases ?_ ?_ x
        · simp [e]
        · intro x'
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem (posSet B') hcard' x'))
      · intro x y hxy
        induction x using Fin.cases with
        | zero =>
          induction y using Fin.cases with
          | zero => exact absurd hxy (lt_irrefl _)
          | succ y' => simp [e, Fin.succ_pos]
        | succ x' =>
          induction y using Fin.cases with
          | zero => exact absurd hxy (not_lt_of_ge (Fin.zero_le _))
          | succ y' =>
            simp only [e, Fin.cons_succ]
            exact Fin.succ_lt_succ_iff.2
              (((posSet B').orderEmbOfFin hcard').strictMono (Fin.succ_lt_succ_iff.1 hxy))
    rw [← hemb, hM]
    refine Fin.cases ?_ ?_ a
    · simp only [e, Fin.cons_zero, patOf_zero]
      rw [Finset.filter_insert, if_neg (lt_irrefl ℓ), card_image_succAbove_lt_self, hi_eq]
    · intro a'
      simp only [e, Fin.cons_succ, patOf_succ, succAbove_val, card_insert_image_lt]
      set u := patOf n s ((posSet B').orderEmbOfFin hcard' a')
      have huM : u ∈ M' :=
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)
      rw [hpat' a']
      by_cases hlt : u.1 < ℓ.1
      · rw [if_pos (hr_lt_of_mem_lt u huM hlt), if_neg (by omega), add_zero]
      · rw [if_neg (not_lt_of_ge (hle_r_of_le u (by omega))), if_pos (by omega)]
  · intro l
    have hcard_lt : (Finset.univ.filter fun u : Fin n => u.1 < ℓ.1).card = ℓ.1 := by
      have hbij : (Finset.univ.filter fun u : Fin n => u.1 < ℓ.1).card =
          (Finset.range ℓ.1).card := by
        apply Finset.card_bij (fun u _ => u.1)
        · intro u hu; exact Finset.mem_range.2 (Finset.mem_filter.1 hu).2
        · intro a _ b _ h; exact Fin.ext h
        · intro x hx
          exact ⟨⟨x, by have := Finset.mem_range.1 hx; have := ℓ.2; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hx⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hbij_gen : ∀ (r : ℕ) (P : Fin n → Prop) [DecidablePred P],
        (∀ u, P u ↔ u ∉ M' ∧ (M'.filter (· < u)).card + (if ℓ.1 ≤ u.1 then 1 else 0) = r) →
        (Finset.univ.filter fun v : Fin (n + 1) =>
          v ∉ markedSet (n + 1) (ℓ, s) B ∧
            ((markedSet (n + 1) (ℓ, s) B).filter (· < v)).card = r).card =
          (Finset.univ.filter P).card := by
      intro r P _ hP
      symm
      apply Finset.card_bij (fun u _ => ℓ.succAbove u)
      · intro u hu
        have ⟨huM, hr⟩ := (hP u).1 (Finset.mem_filter.1 hu).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hM, Finset.mem_insert]
          rintro (heq | hm)
          · exact Fin.succAbove_ne ℓ u heq
          · obtain ⟨m, hm', heq⟩ := Finset.mem_image.1 hm
            exact huM ((Fin.strictMono_succAbove ℓ).injective heq ▸ hm')
        · rw [hM, card_insert_image_lt]; exact hr
      · intro a _ b _ h; exact (Fin.strictMono_succAbove ℓ).injective h
      · intro v hv
        obtain ⟨_, hvM, hvr⟩ := Finset.mem_filter.1 hv
        rw [hM, Finset.mem_insert, not_or] at hvM
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hvM.1
        have huM : u ∉ M' := fun hm => hvM.2 (Finset.mem_image_of_mem _ hm)
        rw [hM, card_insert_image_lt] at hvr
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP u).2 ⟨huM, hvr⟩⟩, rfl⟩
    have hleft_card : (Finset.univ.filter fun u : Fin n =>
        u ∉ M' ∧ (M'.filter (· < u)).card = i.1 ∧ u.1 < ℓ.1).card = ℓ.1 - below g i := by
      have hsub : (Finset.univ.filter fun u : Fin n => (M'.filter (· < u)).card < i.1) ⊆
          (Finset.univ.filter fun u : Fin n => u.1 < ℓ.1) := by
        intro u hu
        have h1 := (Finset.mem_filter.1 hu).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have := hle_r_of_le u (by omega)
        omega
      have hsdiff : (Finset.univ.filter fun u : Fin n =>
            u ∉ M' ∧ (M'.filter (· < u)).card = i.1 ∧ u.1 < ℓ.1) =
          (Finset.univ.filter fun u : Fin n => u.1 < ℓ.1) \
            (Finset.univ.filter fun u : Fin n => (M'.filter (· < u)).card < i.1) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
        constructor
        · rintro ⟨_, hr, hu⟩; exact ⟨hu, by omega⟩
        · rintro ⟨hu, hge⟩
          have hle := hr_le_of_lt u hu
          have hr : (M'.filter (· < u)).card = i.1 := by omega
          refine ⟨?_, hr, hu⟩
          intro huM
          have := hr_lt_of_mem_lt u huM hu
          omega
      rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hcard_lt,
        below_eq_card_rank_lt M' hM'card g hgap' i]
    by_cases hlt : l.1 < i.1
    · rw [split_of_lt i _ _ g l hlt, hgap' ⟨l.1, by omega⟩]
      symm
      refine hbij_gen l.1 _ fun u => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huM, hr⟩
        have hu : u.1 < ℓ.1 := by
          by_contra hge; have := hle_r_of_le u (by omega); omega
        exact ⟨huM, by rw [if_neg (by omega), add_zero]; exact hr⟩
      · rintro ⟨huM, hr⟩
        by_cases hu : ℓ.1 ≤ u.1
        · have := hle_r_of_le u hu; rw [if_pos hu] at hr; omega
        · rw [if_neg hu, add_zero] at hr; exact ⟨huM, hr⟩
    · by_cases heq : l.1 = i.1
      · have hl_eq : l = i.castSucc := Fin.ext heq
        rw [hl_eq, split_at_same, ← hleft_card]
        symm
        refine hbij_gen i.1 _ fun u => ?_
        change _ ↔ u ∉ M' ∧ (M'.filter (· < u)).card + (if ℓ.1 ≤ u.1 then 1 else 0) = i.1
        constructor
        · rintro ⟨huM, hr, hu⟩; exact ⟨huM, by rw [if_neg (by omega), add_zero]; exact hr⟩
        · rintro ⟨huM, hr⟩
          by_cases hu : ℓ.1 ≤ u.1
          · have := hle_r_of_le u hu; rw [if_pos hu] at hr; omega
          · rw [if_neg hu, add_zero] at hr; exact ⟨huM, hr, by omega⟩
      · by_cases heq1 : l.1 = i.1 + 1
        · have hl_eq : l = i.succ := Fin.ext heq1
          rw [hl_eq, split_at_succ]
          have hpart := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter fun u : Fin n => u ∉ M' ∧ (M'.filter (· < u)).card = i.1)
            (p := fun u : Fin n => u.1 < ℓ.1)
          have hp1 : (Finset.univ.filter fun u : Fin n =>
                u ∉ M' ∧ (M'.filter (· < u)).card = i.1).filter (fun u => u.1 < ℓ.1) =
              Finset.univ.filter fun u : Fin n =>
                u ∉ M' ∧ (M'.filter (· < u)).card = i.1 ∧ u.1 < ℓ.1 := by
            ext u; simp [and_assoc]
          have hp2 : (Finset.univ.filter fun u : Fin n =>
                u ∉ M' ∧ (M'.filter (· < u)).card = i.1).filter (fun u => ¬ u.1 < ℓ.1) =
              Finset.univ.filter fun u : Fin n =>
                u ∉ M' ∧ (M'.filter (· < u)).card = i.1 ∧ ℓ.1 ≤ u.1 := by
            ext u; simp [and_assoc]
          rw [hp1, hp2, hleft_card, ← hgap' i] at hpart
          have hright : (Finset.univ.filter fun v : Fin (n + 1) =>
              v ∉ markedSet (n + 1) (ℓ, s) B ∧
                ((markedSet (n + 1) (ℓ, s) B).filter (· < v)).card = (i.succ : Fin (j + 2)).1).card =
              (Finset.univ.filter fun u : Fin n =>
                u ∉ M' ∧ (M'.filter (· < u)).card = i.1 ∧ ℓ.1 ≤ u.1).card := by
            refine hbij_gen (i.1 + 1) _ fun u => ?_
            change _ ↔ u ∉ M' ∧ (M'.filter (· < u)).card + (if ℓ.1 ≤ u.1 then 1 else 0) = i.1 + 1
            constructor
            · rintro ⟨huM, hr, hu⟩; exact ⟨huM, by rw [if_pos hu, hr]⟩
            · rintro ⟨huM, hr⟩
              by_cases hu : ℓ.1 ≤ u.1
              · rw [if_pos hu] at hr; exact ⟨huM, by omega, hu⟩
              · have := hr_le_of_lt u (by omega); rw [if_neg hu, add_zero] at hr; omega
          rw [hright]; omega
        · have hgt : i.1 + 1 < l.1 := by omega
          rw [split_of_gt i _ _ g l hgt, hgap' ⟨l.1 - 1, by have := l.2; omega⟩]
          symm
          refine hbij_gen l.1 _ fun u => ?_
          change (u ∉ M' ∧ (M'.filter (· < u)).card = l.1 - 1) ↔
            u ∉ M' ∧ (M'.filter (· < u)).card + (if ℓ.1 ≤ u.1 then 1 else 0) = l.1
          constructor
          · rintro ⟨huM, hr⟩
            have hu : ℓ.1 ≤ u.1 := by
              by_contra hlt'; have := hr_le_of_lt u (by omega); omega
            exact ⟨huM, by rw [if_pos hu]; omega⟩
          · rintro ⟨huM, hr⟩
            by_cases hu : ℓ.1 ≤ u.1
            · rw [if_pos hu] at hr; exact ⟨huM, by omega⟩
            · have := hr_le_of_lt u (by omega); rw [if_neg hu, add_zero] at hr; omega

/-- The semantic invariant of `mark`: the count is `(posSet B).card`, `patOf` records
the `markedSet`-ranks of the marked values in increasing order of positions, and `g`
counts unmarked values in each gap. -/
lemma mark_sem : ∀ (n : ℕ) (s : Slots n) (B : Fin n → Bool),
    ∃ hcard : (posSet B).card = (mark n s B).1,
      (∀ a : Fin (mark n s B).1,
        (patOf (mark n s B).1 (mark n s B).2.1 a).1 =
          ((markedSet n s B).filter (· < patOf n s ((posSet B).orderEmbOfFin hcard a))).card) ∧
      (∀ l : Fin ((mark n s B).1 + 1),
        (mark n s B).2.2 l =
          (Finset.univ.filter fun v : Fin n =>
            v ∉ markedSet n s B ∧ ((markedSet n s B).filter (· < v)).card = l.1).card)
  | 0, s0, B => by
    have hemp : posSet B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro p; exact Fin.elim0 p
    refine ⟨by simp [hemp, mark], fun a => Fin.elim0 a, fun l => ?_⟩
    have hfl : (Finset.univ.filter fun v : Fin 0 =>
        v ∉ markedSet 0 s0 B ∧ ((markedSet 0 s0 B).filter (· < v)).card = l.1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro v; exact Fin.elim0 v
    rw [hfl, Finset.card_empty]; rfl
  | n + 1, (ℓ, s), B => by
    let B' : Fin n → Bool := fun p => B p.succ
    have hih := mark_sem n s B'
    have haux : ∀ (x : St), mark n s B' = x →
        (∃ hcard' : (posSet B').card = x.1,
          (∀ a : Fin x.1,
            (patOf x.1 x.2.1 a).1 =
              ((markedSet n s B').filter
                (· < patOf n s ((posSet B').orderEmbOfFin hcard' a))).card) ∧
          (∀ l : Fin (x.1 + 1),
            x.2.2 l =
              (Finset.univ.filter fun v : Fin n =>
                v ∉ markedSet n s B' ∧ ((markedSet n s B').filter (· < v)).card = l.1).card)) →
        ∃ hcard : (posSet B).card = (mark (n + 1) (ℓ, s) B).1,
          (∀ a : Fin (mark (n + 1) (ℓ, s) B).1,
            (patOf (mark (n + 1) (ℓ, s) B).1 (mark (n + 1) (ℓ, s) B).2.1 a).1 =
              ((markedSet (n + 1) (ℓ, s) B).filter
                (· < patOf (n + 1) (ℓ, s) ((posSet B).orderEmbOfFin hcard a))).card) ∧
          (∀ l : Fin ((mark (n + 1) (ℓ, s) B).1 + 1),
            (mark (n + 1) (ℓ, s) B).2.2 l =
              (Finset.univ.filter fun v : Fin (n + 1) =>
                v ∉ markedSet (n + 1) (ℓ, s) B ∧
                  ((markedSet (n + 1) (ℓ, s) B).filter (· < v)).card = l.1).card) := by
      rintro ⟨j, t, g⟩ hx ⟨hcard', hpat', hgap'⟩
      cases hB : B 0 with
      | false =>
        have hm : mark (n + 1) (ℓ, s) B = ⟨j, t, Function.update g (gapIdxT g ℓ.1) (g (gapIdxT g ℓ.1) + 1)⟩ := by
          rw [mark_succ_false n ℓ s B hB]
          exact congrArg (fun x : St =>
            (⟨x.1, x.2.1, Function.update x.2.2 (gapIdxT x.2.2 ℓ.1)
              (x.2.2 (gapIdxT x.2.2 ℓ.1) + 1)⟩ : St)) hx
        rw [hm]
        exact mark_sem_false ℓ s B hB t g hx hcard' hpat' hgap'
      | true =>
        have hm : mark (n + 1) (ℓ, s) B =
            ⟨j + 1, (gapIdxT g ℓ.1, t),
              split (gapIdxT g ℓ.1) (ℓ.1 - below g (gapIdxT g ℓ.1))
                (below g (gapIdxT g ℓ.1) + g (gapIdxT g ℓ.1) - ℓ.1) g⟩ := by
          rw [mark_succ_true n ℓ s B hB]
          exact congrArg (fun x : St =>
            (⟨x.1 + 1, (gapIdxT x.2.2 ℓ.1, x.2.1),
              split (gapIdxT x.2.2 ℓ.1) (ℓ.1 - below x.2.2 (gapIdxT x.2.2 ℓ.1))
                (below x.2.2 (gapIdxT x.2.2 ℓ.1) + x.2.2 (gapIdxT x.2.2 ℓ.1) - ℓ.1) x.2.2⟩ : St)) hx
        rw [hm]
        exact mark_sem_true ℓ s B hB t g hx hcard' hpat' hgap'
    exact haux _ rfl hih

/-- Two permutations of `Fin k` inducing the same strict order are equal. -/
lemma perm_eq_of_lt_iff {k : ℕ} {π₁ π₂ : Equiv.Perm (Fin k)}
    (h : ∀ a b : Fin k, π₁ a < π₁ b ↔ π₂ a < π₂ b) : π₁ = π₂ := by
  have hcard : ∀ (π : Equiv.Perm (Fin k)) (a : Fin k),
      (Finset.univ.filter fun b : Fin k => π b < π a).card = (π a).1 := by
    intro π a
    rw [← Fin.card_Iio (π a)]
    apply Finset.card_bij (fun b _ => π b)
    · intro b hb; exact Finset.mem_Iio.2 (Finset.mem_filter.1 hb).2
    · intro b₁ _ b₂ _ heq; exact π.injective heq
    · intro v hv
      refine ⟨π.symm v, ?_, π.apply_symm_apply v⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [π.apply_symm_apply]; exact Finset.mem_Iio.1 hv⟩
  ext a
  rw [← hcard π₁ a, ← hcard π₂ a]
  congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h b a]

/-- On elements of `M`, the `M`-rank is strictly monotone. -/
lemma card_filter_lt_iff_of_mem {n : ℕ} {M : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ M) (hv : v ∈ M) :
    (M.filter (· < u)).card < (M.filter (· < v)).card ↔ u < v := by
  have hlt : ∀ {x y : Fin n}, x ∈ M → x < y →
      (M.filter (· < x)).card < (M.filter (· < y)).card := fun {x y} hx hxy =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨fun m hm => by
        obtain ⟨hm', hmx⟩ := Finset.mem_filter.1 hm
        exact Finset.mem_filter.2 ⟨hm', lt_trans hmx hxy⟩,
       fun he => by
        have : x ∈ M.filter (· < x) := by rw [he]; exact Finset.mem_filter.2 ⟨hx, hxy⟩
        exact lt_irrefl x (Finset.mem_filter.1 this).2⟩)
  constructor
  · intro hcard
    rcases lt_trichotomy u v with h | h | h
    · exact h
    · subst h; exact absurd hcard (lt_irrefl _)
    · exact absurd (lt_trans hcard (hlt hv h)) (lt_irrefl _)
  · exact hlt hu

/-- Transport helper: `patOf j t` matches the occurrence order of `patOf n s`
along `(posSet B).orderEmbOfFin`. -/
lemma isOccGen_of_mark_sem {k n : ℕ} (s : Slots n) (B : Fin n → Bool)
    {j : ℕ} (t : Slots j) (hcard : (posSet B).card = j)
    (hpat : ∀ a : Fin j,
      (patOf j t a).1 =
        ((markedSet n s B).filter (· < patOf n s ((posSet B).orderEmbOfFin hcard a))).card)
    (hj : j = k) :
    LehmerHomomesy.isOccGen (hj ▸ patOf j t) (fun _ => false) (patOf n s)
      ((posSet B).orderEmbOfFin (hcard.trans hj)) := by
  subst hj
  refine ⟨((posSet B).orderEmbOfFin hcard).strictMono, fun _ h => absurd h Bool.false_ne_true,
    fun a b => ?_⟩
  have ha : patOf n s ((posSet B).orderEmbOfFin hcard a) ∈ markedSet n s B :=
    Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)
  have hb : patOf n s ((posSet B).orderEmbOfFin hcard b) ∈ markedSet n s B :=
    Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)
  exact (card_filter_lt_iff_of_mem ha hb).symm.trans (by
    rw [← hpat a, ← hpat b]
    exact (Fin.lt_def (a := patOf j t a) (b := patOf j t b)).symm)

/-- The value of the initial family counts classical pattern occurrences. -/
theorem valF_ffamOf {k n : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (s : Slots n) :
    valF n s (ffamOf k c) =
      ∑ pat, c pat * (LehmerHomomesy.occClassical pat (patOf n s) : ℂ) := by
  classical
  rw [valF_eq_sum_mark]
  have hsum_filter : (∑ B : Fin n → Bool, appF (ffamOf k c) (mark n s B)) =
      ∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool => (posSet B).card = k),
        appF (ffamOf k c) (mark n s B) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun B _ hB => ?_
    have hne : (mark n s B).1 ≠ k := fun h => by
      have ⟨hcard, _, _⟩ := mark_sem n s B
      exact hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard.trans h⟩)
    simp [appF, ffamOf, hne]
  rw [hsum_filter]
  have hbij : (∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool => (posSet B).card = k),
        appF (ffamOf k c) (mark n s B)) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx),
        ∑ pat : Equiv.Perm (Fin k),
          if LehmerHomomesy.isOccGen pat (fun _ => false) (patOf n s) idx then c pat else 0 := by
    refine Finset.sum_bij
      (fun B hB => ((posSet B).orderEmbOfFin (Finset.mem_filter.1 hB).2 : Fin k → Fin n))
      ?_ ?_ ?_ ?_
    · intro B hB
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ _, ((posSet B).orderEmbOfFin (Finset.mem_filter.1 hB).2).strictMono⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      have hP : posSet B₁ = posSet B₂ := by
        rw [← Finset.image_orderEmbOfFin_univ (posSet B₁) (Finset.mem_filter.1 hB₁).2,
          ← Finset.image_orderEmbOfFin_univ (posSet B₂) (Finset.mem_filter.1 hB₂).2, heq]
      funext p
      have hp : (B₁ p = true) ↔ (B₂ p = true) := by
        have := Finset.ext_iff.1 hP p
        simpa [posSet] using this
      cases h1 : B₁ p <;> cases h2 : B₂ p <;> simp_all
    · intro idx hidx
      have hmono : StrictMono idx := (Finset.mem_filter.1 hidx).2
      let B : Fin n → Bool := fun p => decide (p ∈ Finset.univ.image idx)
      have hPB : posSet B = Finset.univ.image idx := by
        ext p; simp [posSet, B]
      have hcard : (posSet B).card = k := by
        rw [hPB, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
          Fintype.card_fin]
      refine ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard⟩, ?_⟩
      exact (Finset.orderEmbOfFin_unique hcard
        (fun x => by rw [hPB]; exact Finset.mem_image_of_mem idx (Finset.mem_univ x)) hmono).symm
    · intro B hB
      obtain ⟨hcard, hpat, _⟩ := mark_sem n s B
      have hj : (mark n s B).1 = k := hcard.symm.trans (Finset.mem_filter.1 hB).2
      have hocc := isOccGen_of_mark_sem s B (mark n s B).2.1 hcard hpat hj
      have hpat_eq : appF (ffamOf k c) (mark n s B) = c (hj ▸ patOf (mark n s B).1 (mark n s B).2.1) := by
        simp [appF, ffamOf, hj]
      rw [hpat_eq]
      symm
      rw [Finset.sum_eq_single (hj ▸ patOf (mark n s B).1 (mark n s B).2.1)]
      · exact if_pos hocc
      · intro pat _ hne
        exact if_neg fun hocc' => hne (perm_eq_of_lt_iff fun a b => by
          rw [← hocc'.2.2 a b, hocc.2.2 a b])
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hbij, Finset.sum_comm]
  refine Finset.sum_congr rfl fun pat _ => ?_
  unfold LehmerHomomesy.occClassical LehmerHomomesy.occGen
  rw [← Finset.sum_filter (s := Finset.univ.filter (fun idx : Fin k → Fin n => StrictMono idx))]
  have hfeq : (Finset.univ.filter fun idx : Fin k → Fin n => StrictMono idx).filter
        (LehmerHomomesy.isOccGen pat (fun _ => false) (patOf n s)) =
      Finset.univ.filter (LehmerHomomesy.isOccGen pat (fun _ => false) (patOf n s)) := by
    ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [hfeq, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The standardization of `patOf (n+1) (i, s)` on the tail positions is `patOf n s`
composed with the value shift past `i`. -/
lemma patOf_succAbove_comp {n : ℕ} (i : Fin (n + 1)) (s : Slots n) (p : Fin n) :
    patOf (n + 1) (i, s) p.succ = i.succAbove (patOf n s p) :=
  patOf_succ i s p

/-- `stepOne` preserves the width hypothesis needed for `valF_congr`. -/
lemma stepOne_eq_of_width {n j : ℕ} (ℓ : ℕ) {Φ Φ' : FFam}
    (h : ∀ j' t g, ∑ i, (g i + 1) = n + 1 + 1 → Φ j' t g = Φ' j' t g)
    (t : Slots j) (g : Fin (j + 1) → ℕ) (hg : ∑ i, (g i + 1) = n + 1) :
    stepOne ℓ Φ j t g = stepOne ℓ Φ' j t g := by
  unfold stepOne
  apply Finset.sum_congr rfl
  intro i _
  by_cases hcond : below g i ≤ ℓ ∧ ℓ ≤ below g i + g i
  · rw [if_pos hcond, if_pos hcond,
      h j t _ (by rw [sum_update_add_one]; omega)]
    congr 1
    exact h (j + 1) (i, t) _ (by
      rw [sum_split_add_one i (ℓ - below g i) (below g i + g i - ℓ) g (by omega)]; omega)
  · rw [if_neg hcond, if_neg hcond]

/-- `valF` only depends on the values at the given total width. -/
theorem valF_congr : ∀ {n : ℕ} (s : Slots n) {Φ Φ' : FFam},
    (∀ j t g, ∑ i, (g i + 1) = n + 1 → Φ j t g = Φ' j t g) →
    valF n s Φ = valF n s Φ' := by
  intro n
  induction n with
  | zero =>
    intro s Φ Φ' h
    exact h 0 () 0 (by simp)
  | succ n ih =>
    intro s Φ Φ' h
    obtain ⟨ℓ, s'⟩ := s
    show valF n s' (stepOne ℓ.1 Φ) = valF n s' (stepOne ℓ.1 Φ')
    apply ih
    intro j t g hg
    exact stepOne_eq_of_width ℓ.1 h t g hg

/-- `stepOne` applied to a finite sum with coefficients. -/
lemma stepOne_sum_mul {j ℓ : ℕ} {ι : Type*} (t : Finset ι) (c : ι → ℂ) (Φ : ι → FFam)
    (s : Slots j) (g : Fin (j + 1) → ℕ) :
    stepOne ℓ (fun j' u g' => ∑ x ∈ t, c x * Φ x j' u g') j s g =
      ∑ x ∈ t, c x * stepOne ℓ (Φ x) j s g := by
  unfold stepOne
  simp only []
  have hcomm : ∀ i : Fin (j + 1),
      (if below g i ≤ ℓ ∧ ℓ ≤ below g i + g i then
        (∑ x ∈ t, c x * Φ x j s (Function.update g i (g i + 1))) +
          (∑ x ∈ t, c x * Φ x (j + 1) (i, s)
            (split i (ℓ - below g i) (below g i + g i - ℓ) g))
      else 0) =
      ∑ x ∈ t, c x * (if below g i ≤ ℓ ∧ ℓ ≤ below g i + g i then
        Φ x j s (Function.update g i (g i + 1)) +
          Φ x (j + 1) (i, s) (split i (ℓ - below g i) (below g i + g i - ℓ) g)
      else 0) := by
    intro i
    by_cases hcond : below g i ≤ ℓ ∧ ℓ ≤ below g i + g i
    · rw [if_pos hcond, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [if_pos hcond, mul_add]
    · rw [if_neg hcond]
      simp [if_neg hcond]
  rw [Finset.sum_congr rfl fun i _ => hcomm i, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

/-- `valF` of a finite sum of families with coefficients. -/
lemma valF_sum_mul : ∀ {n : ℕ} (s : Slots n) {ι : Type*} (t : Finset ι)
    (c : ι → ℂ) (Φ : ι → FFam),
    valF n s (fun j u g => ∑ x ∈ t, c x * Φ x j u g) =
      ∑ x ∈ t, c x * valF n s (Φ x) := by
  intro n
  induction n with
  | zero =>
    intro s ι t c Φ
    show (∑ x ∈ t, c x * Φ x 0 () 0) = ∑ x ∈ t, c x * Φ x 0 () 0
    rfl
  | succ n ih =>
    intro s ι t c Φ
    obtain ⟨ℓ, s'⟩ := s
    show valF n s' (stepOne ℓ.1 _) = _
    have hstep : stepOne ℓ.1 (fun j u g => ∑ x ∈ t, c x * Φ x j u g) =
        (fun j u g => ∑ x ∈ t, c x * stepOne ℓ.1 (Φ x) j u g) := by
      funext j u g
      exact stepOne_sum_mul t c Φ u g
    rw [hstep, ih s' t c (fun x => stepOne ℓ.1 (Φ x))]
    rfl

/-- Summing the one-step identity over all words of insertion ranks. -/
theorem sum_mul_valF_succ (n : ℕ) (w : ℕ → ℂ) (W : Slots n → ℂ) (Φ : FFam) :
    ∑ s : Slots (n + 1), w s.1.1 * W s.2 * valF (n + 1) s Φ =
      ∑ s : Slots n, W s * valF n s
        (fun j t g => ∑ ℓ ∈ range (n + 1), w ℓ * stepOne ℓ Φ j t g) := by
  have hval : ∀ s : Slots n,
      valF n s (fun j t g => ∑ ℓ ∈ range (n + 1), w ℓ * stepOne ℓ Φ j t g) =
        ∑ ℓ ∈ range (n + 1), w ℓ * valF n s (stepOne ℓ Φ) := fun s =>
    valF_sum_mul s (range (n + 1)) w (fun ℓ => stepOne ℓ Φ)
  have hrhs : (∑ s : Slots n, W s * valF n s
        (fun j t g => ∑ ℓ ∈ range (n + 1), w ℓ * stepOne ℓ Φ j t g)) =
      ∑ s : Slots n, ∑ ℓ ∈ range (n + 1), W s * (w ℓ * valF n s (stepOne ℓ Φ)) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [hval s, Finset.mul_sum]
  rw [hrhs, Finset.sum_comm]
  have hfiber : ∀ ℓ ∈ range (n + 1),
      (∑ s : Slots n, W s * (w ℓ * valF n s (stepOne ℓ Φ))) =
        ∑ s : Slots (n + 1), (if s.1.1 = ℓ then w s.1.1 * W s.2 * valF (n + 1) s Φ else 0) := by
    intro ℓ hℓ
    have hmap : ∀ s ∈ (Finset.univ : Finset (Slots (n + 1))),
        s.1.1 ∈ range (n + 1) := fun s _ => Finset.mem_range.2 s.1.2
    have hfib := Finset.sum_fiberwise_of_maps_to hmap
      (s := (Finset.univ : Finset (Slots (n + 1)))) (t := range (n + 1))
      (g := fun s : Slots (n + 1) => s.1.1)
      (f := fun s : Slots (n + 1) => w s.1.1 * W s.2 * valF (n + 1) s Φ)
    have hfilter : (∑ s : Slots (n + 1),
          (if s.1.1 = ℓ then w s.1.1 * W s.2 * valF (n + 1) s Φ else 0)) =
        ∑ s ∈ Finset.univ.filter (fun s : Slots (n + 1) => s.1.1 = ℓ),
          w s.1.1 * W s.2 * valF (n + 1) s Φ := by
      rw [Finset.sum_filter]
    rw [hfilter]
    symm
    apply Finset.sum_bij (fun s _ => s.2)
    · intro s _
      exact Finset.mem_univ _
    · intro a ha b hb h
      obtain ⟨ia, ta⟩ := a
      obtain ⟨ib, tb⟩ := b
      have ha' : ia.1 = ℓ := (Finset.mem_filter.1 ha).2
      have hb' : ib.1 = ℓ := (Finset.mem_filter.1 hb).2
      have hia : ia = ib := Fin.ext (by rw [ha', hb'])
      subst hia
      subst h
      rfl
    · intro s _
      exact ⟨⟨⟨ℓ, Finset.mem_range.1 hℓ⟩, s⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro s hs
      obtain ⟨i, t⟩ := s
      have hi : i.1 = ℓ := (Finset.mem_filter.1 hs).2
      have hieq : i = ⟨ℓ, Finset.mem_range.1 hℓ⟩ := Fin.ext hi
      subst hieq
      show w ℓ * W t * valF n t (stepOne ℓ Φ) = W t * (w ℓ * valF n t (stepOne ℓ Φ))
      ring
  rw [Finset.sum_congr rfl fun ℓ hℓ => hfiber ℓ hℓ, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.1.1 ∈ range (n + 1)
  · rw [Finset.sum_eq_single s.1.1]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · intro hb
      exact absurd hs hb
  · exfalso
    exact hs (Finset.mem_range.2 s.1.2)

end LehmerLim
