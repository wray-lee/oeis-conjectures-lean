import Proofs.LehmerHomomesy_Orbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The consecutive length-3 patterns under Lehmer code rotation (Elder et al.
2024, Problem 4.36): a digit classifier for the window
`(L_i, L_{i+1}, L_{i+2})`, exact parity counts for even `M = 2q`, and the
linear homomesy characterization `α 1 + α 4 = α 2 + α 3`.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-- Classifier of the relative order of `(x, y, z)` from three consecutive
Lehmer digits `(a, b, c)`: `0` for `123`, `1` for `132`, `2` for `213`,
`3` for `231`, `4` for `312`, `5` for `321`. -/
def consecPatCode (a b c : ℕ) : Fin 6 :=
  if a ≤ b then (if c < a then 3 else if c < b then 1 else 0)
  else (if c < b then 5 else if c < a - 1 then 4 else 2)

/-- The sign vector `(0, 1, -1, -1, 1, 0)` of the even-modulus parity counts. -/
def consecEps : Fin 6 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | 5 => 0

/-- Number of triples `(a, b, c)` with `a < 2q + 2`, `b < 2q + 1`, `c < 2q`,
`(a + c) % 2 = r`, and `consecPatCode a b c = p`. -/
def countEvenParity (q r : ℕ) (p : Fin 6) : ℤ :=
  ∑ a ∈ Finset.range (2 * q + 2), ∑ b ∈ Finset.range (2 * q + 1),
    ∑ c ∈ (Finset.range (2 * q)).filter (fun c => (a + c) % 2 = r),
      if consecPatCode a b c = p then (1 : ℤ) else 0

/-- Values of the six patterns `pat3` at the points `0, 1, 2`. -/
theorem pat3_apply (i : Fin 6) :
    (pat3 i 0, pat3 i 1, pat3 i 2) =
      if i = 0 then (0, 1, 2) else if i = 1 then (0, 2, 1)
      else if i = 2 then (1, 0, 2) else if i = 3 then (1, 2, 0)
      else if i = 4 then (2, 0, 1) else (2, 1, 0) := by
  fin_cases i <;> rfl

/-- Remaining-values rank form of a Lehmer digit: `(lehmerCodeOf σ k).1` equals
the number of values `< σ k` not used at any position `< k`. -/
private lemma lehmerCodeOf_eq_card_sdiff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (lehmerCodeOf σ k).1 =
      ((Finset.Iio (σ k)) \ ((Finset.univ.filter (· < k)).image σ)).card := by
  change ((Finset.univ : Finset (Fin n)).filter fun j => k < j ∧ σ j < σ k).card = _
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.2, ?_⟩
    rintro ⟨a, ha, hje⟩
    have hja : a = j := σ.injective hje
    subst hja
    exact lt_asymm hj.1 ha
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : σ.symm v ≠ k := by
      intro he
      have hveq : v = σ k := by rw [← he, σ.apply_symm_apply]
      exact lt_irrefl (σ k) (hveq ▸ hv.1)
    have hnotlt : ¬ σ.symm v < k := fun hlt => hv.2 ⟨σ.symm v, hlt, σ.apply_symm_apply v⟩
    exact ⟨lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne),
      by rw [σ.apply_symm_apply]; exact hv.1⟩

/-- Erasing an element from `Iio v \ S` decreases cardinality by `1` iff it lies in `Iio v \ S`. -/
private lemma card_sdiff_insert {α : Type*} [DecidableEq α] (T S : Finset α) (u : α)
    (hu : u ∉ S) :
    (T \ insert u S).card + (if u ∈ T then 1 else 0) = (T \ S).card := by
  have hset : T \ insert u S = (T \ S).erase u := by
    ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm, and_left_comm]
  rw [hset]
  by_cases hmem : u ∈ T
  · simp only [hmem, ↓reduceIte]
    have hmem' : u ∈ T \ S := Finset.mem_sdiff.mpr ⟨hmem, hu⟩
    have := Finset.card_erase_add_one hmem'
    omega
  · simp only [hmem, ↓reduceIte, add_zero]
    have hnot : u ∉ T \ S := fun h => hmem (Finset.mem_sdiff.mp h).1
    rw [Finset.erase_eq_of_notMem hnot]

/-- The six relative orders of three consecutive entries match `consecPatCode`. -/
theorem consecPatCode_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i.1 + 2 < n) (p : Fin 6) :
    (∀ a b : Fin 3, σ ⟨i.1 + a.1, by omega⟩ < σ ⟨i.1 + b.1, by omega⟩ ↔
      pat3 p a < pat3 p b) ↔
    consecPatCode (lehmerCodeOf σ i).1 (lehmerCodeOf σ ⟨i.1 + 1, by omega⟩).1
      (lehmerCodeOf σ ⟨i.1 + 2, hi⟩).1 = p := by
  let A : Fin n := i
  let B : Fin n := ⟨i.1 + 1, by omega⟩
  let C : Fin n := ⟨i.1 + 2, hi⟩
  let x := σ A
  let y := σ B
  let z := σ C
  let SA : Finset (Fin n) := (Finset.univ.filter (· < A)).image σ
  have hSB : (Finset.univ.filter (· < B)).image σ = insert x SA := by
    ext v
    simp only [SA, x, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j.1 < i.1 + 1 := hj
      by_cases hja : j.1 = i.1
      · left; exact congrArg σ (Fin.ext hja)
      · right; exact ⟨j, show j.1 < i.1 by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨A, show i.1 < i.1 + 1 by omega, rfl⟩
      · exact ⟨j, show j.1 < i.1 + 1 by have : j.1 < i.1 := hj; omega, rfl⟩
  have hSC : (Finset.univ.filter (· < C)).image σ = insert y (insert x SA) := by
    ext v
    simp only [SA, x, y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j.1 < i.1 + 2 := hj
      by_cases hjb : j.1 = i.1 + 1
      · left; exact congrArg σ (Fin.ext hjb)
      · by_cases hja : j.1 = i.1
        · right; left; exact congrArg σ (Fin.ext hja)
        · right; right; exact ⟨j, show j.1 < i.1 by omega, rfl⟩
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact ⟨B, show i.1 + 1 < i.1 + 2 by omega, rfl⟩
      · exact ⟨A, show i.1 < i.1 + 2 by omega, rfl⟩
      · exact ⟨j, show j.1 < i.1 + 2 by have : j.1 < i.1 := hj; omega, rfl⟩
  have hxSA : x ∉ SA := by
    simp only [SA, x, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro j hj heq
    have := σ.injective heq; subst this; exact lt_irrefl _ hj
  have hySA : y ∉ SA := by
    simp only [SA, y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro j hj heq
    have hjb : j = B := σ.injective heq
    have hj1 : j.1 < i.1 := hj
    have hb1 : j.1 = i.1 + 1 := congrArg Fin.val hjb
    omega
  have hzSA : z ∉ SA := by
    simp only [SA, z, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro j hj heq
    have hjc : j = C := σ.injective heq
    have hj1 : j.1 < i.1 := hj
    have hc1 : j.1 = i.1 + 2 := congrArg Fin.val hjc
    omega
  have hxy_ne : x ≠ y := fun h => by
    have := congrArg Fin.val (σ.injective h); simp [A, B] at this
  have hxz_ne : x ≠ z := fun h => by
    have := congrArg Fin.val (σ.injective h); simp [A, C] at this
  have hyz_ne : y ≠ z := fun h => by
    have := congrArg Fin.val (σ.injective h); simp [B, C] at this
  have hyIns : y ∉ insert x SA := by simp [hxy_ne.symm, hySA]
  let R : Fin n → ℕ := fun v => ((Finset.Iio v) \ SA).card
  have hR_lt : ∀ {u v : Fin n}, u ∉ SA → u < v → R u < R v := by
    intro u v huSA huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_Iio] at hw ⊢
      exact ⟨lt_trans hw.1 huv, hw.2⟩
    · intro heq
      have hmem : u ∈ (Finset.Iio v) \ SA := Finset.mem_sdiff.mpr ⟨Finset.mem_Iio.mpr huv, huSA⟩
      rw [← heq] at hmem
      exact lt_irrefl u (Finset.mem_Iio.mp (Finset.mem_sdiff.mp hmem).1)
  have ha_eq : (lehmerCodeOf σ A).1 = R x := lehmerCodeOf_eq_card_sdiff σ A
  have hb_eq : (lehmerCodeOf σ B).1 + (if x < y then 1 else 0) = R y := by
    rw [lehmerCodeOf_eq_card_sdiff σ B, hSB]
    simpa [Finset.mem_Iio] using card_sdiff_insert (Finset.Iio y) SA x hxSA
  have hc_eq : (lehmerCodeOf σ C).1 + (if y < z then 1 else 0) + (if x < z then 1 else 0) = R z := by
    rw [lehmerCodeOf_eq_card_sdiff σ C, hSC]
    have h1 := card_sdiff_insert (Finset.Iio z) (insert x SA) y hyIns
    have h2 := card_sdiff_insert (Finset.Iio z) SA x hxSA
    simp only [Finset.mem_Iio] at h1 h2
    change (Finset.Iio z \ insert y (insert x SA)).card + (if y < z then 1 else 0) +
      (if x < z then 1 else 0) = (Finset.Iio z \ SA).card
    omega
  have hcode_det : ∀ q : Fin 6,
      (x < y ↔ pat3 q 0 < pat3 q 1) → (x < z ↔ pat3 q 0 < pat3 q 2) →
      (y < z ↔ pat3 q 1 < pat3 q 2) →
      consecPatCode (lehmerCodeOf σ A).1 (lehmerCodeOf σ B).1 (lehmerCodeOf σ C).1 = q := by
    intro q h01 h02 h12
    have hRxRy : x < y → R x < R y := hR_lt hxSA
    have hRyRx : y < x → R y < R x := hR_lt hySA
    have hRxRz : x < z → R x < R z := hR_lt hxSA
    have hRzRx : z < x → R z < R x := hR_lt hzSA
    have hRyRz : y < z → R y < R z := hR_lt hySA
    have hRzRy : z < y → R z < R y := hR_lt hzSA
    fin_cases q <;>
      (try rw [eq_true (by decide : pat3 _ 0 < pat3 _ 1), iff_true] at h01) <;>
      (try rw [eq_false (by decide : ¬ pat3 _ 0 < pat3 _ 1), iff_false] at h01) <;>
      (try rw [eq_true (by decide : pat3 _ 0 < pat3 _ 2), iff_true] at h02) <;>
      (try rw [eq_false (by decide : ¬ pat3 _ 0 < pat3 _ 2), iff_false] at h02) <;>
      (try rw [eq_true (by decide : pat3 _ 1 < pat3 _ 2), iff_true] at h12) <;>
      (try rw [eq_false (by decide : ¬ pat3 _ 1 < pat3 _ 2), iff_false] at h12) <;>
      (have hxy' : x < y ∨ y < x := lt_or_gt_of_ne hxy_ne;
       have hxz' : x < z ∨ z < x := lt_or_gt_of_ne hxz_ne;
       have hyz' : y < z ∨ z < y := lt_or_gt_of_ne hyz_ne;
       simp only [consecPatCode] <;>
       split_ifs at hb_eq hc_eq ⊢ <;>
       (try have := hRxRy h01) <;> (try have := hRyRx (hxy'.resolve_left h01)) <;>
       (try have := hRxRz h02) <;> (try have := hRzRx (hxz'.resolve_left h02)) <;>
       (try have := hRyRz h12) <;> (try have := hRzRy (hyz'.resolve_left h12)) <;>
       first | rfl | omega | contradiction)
  have hval : ∀ t : Fin 3, σ ⟨i.1 + t.1, by omega⟩ =
      if t = 0 then x else if t = 1 then y else z := by
    intro t; fin_cases t <;> rfl
  constructor
  · intro hord
    exact hcode_det p (by simpa [hval] using hord 0 1) (by simpa [hval] using hord 0 2)
      (by simpa [hval] using hord 1 2)
  · intro hcode
    have hex : ∃ q : Fin 6, ∀ a b : Fin 3,
        σ ⟨i.1 + a.1, by omega⟩ < σ ⟨i.1 + b.1, by omega⟩ ↔ pat3 q a < pat3 q b := by
      have hsymm : ∀ {u v : Fin n} {r s : Fin 3},
          u ≠ v → r ≠ s → (u < v ↔ r < s) → (v < u ↔ s < r) := by
        intro u v r s huv hrs h
        constructor <;> intro hlt
        · rcases lt_or_gt_of_ne hrs with h1 | h1
          · exact absurd (h.mpr h1) (not_lt.mpr (le_of_lt hlt))
          · exact h1
        · rcases lt_or_gt_of_ne huv with h1 | h1
          · exact absurd (h.mp h1) (not_lt.mpr (le_of_lt hlt))
          · exact h1
      have mk : ∀ q : Fin 6,
          (x < y ↔ pat3 q 0 < pat3 q 1) → (x < z ↔ pat3 q 0 < pat3 q 2) →
          (y < z ↔ pat3 q 1 < pat3 q 2) →
          ∀ a b : Fin 3,
            σ ⟨i.1 + a.1, by omega⟩ < σ ⟨i.1 + b.1, by omega⟩ ↔ pat3 q a < pat3 q b := by
        intro q h01 h02 h12 a b
        have hp01 : pat3 q 0 ≠ pat3 q 1 := fun h => by have := (pat3 q).injective h; simp at this
        have hp02 : pat3 q 0 ≠ pat3 q 2 := fun h => by have := (pat3 q).injective h; simp at this
        have hp12 : pat3 q 1 ≠ pat3 q 2 := fun h => by have := (pat3 q).injective h; simp at this
        fin_cases a <;> fin_cases b <;> simp only [hval, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        · simp
        · exact h01
        · exact h02
        · exact hsymm hxy_ne hp01 h01
        · simp
        · exact h12
        · exact hsymm hxz_ne hp02 h02
        · exact hsymm hyz_ne hp12 h12
        · simp
      rcases lt_or_gt_of_ne hxy_ne with hxy | hyx <;>
      rcases lt_or_gt_of_ne hxz_ne with hxz | hzx <;>
      rcases lt_or_gt_of_ne hyz_ne with hyz | hzy
      · exact ⟨0, mk 0 (by simp [hxy]; decide) (by simp [hxz]; decide) (by simp [hyz]; decide)⟩
      · exact ⟨1, mk 1 (by simp [hxy]; decide) (by simp [hxz]; decide) (by simp [not_lt.mpr (le_of_lt hzy)]; decide)⟩
      · exact absurd (lt_trans hxy hyz) (not_lt.mpr (le_of_lt hzx))
      · exact ⟨3, mk 3 (by simp [hxy]; decide) (by simp [not_lt.mpr (le_of_lt hzx)]; decide) (by simp [not_lt.mpr (le_of_lt hzy)]; decide)⟩
      · exact ⟨2, mk 2 (by simp [not_lt.mpr (le_of_lt hyx)]; decide) (by simp [hxz]; decide) (by simp [hyz]; decide)⟩
      · exact absurd (lt_trans hxz hzy) (not_lt.mpr (le_of_lt hyx))
      · exact ⟨4, mk 4 (by simp [not_lt.mpr (le_of_lt hyx)]; decide) (by simp [not_lt.mpr (le_of_lt hzx)]; decide) (by simp [hyz]; decide)⟩
      · exact ⟨5, mk 5 (by simp [not_lt.mpr (le_of_lt hyx)]; decide) (by simp [not_lt.mpr (le_of_lt hzx)]; decide) (by simp [not_lt.mpr (le_of_lt hzy)]; decide)⟩
    obtain ⟨q, hq⟩ := hex
    have hqe : consecPatCode (lehmerCodeOf σ A).1 (lehmerCodeOf σ B).1 (lehmerCodeOf σ C).1 = q :=
      hcode_det q (by simpa [hval] using hq 0 1) (by simpa [hval] using hq 0 2)
        (by simpa [hval] using hq 1 2)
    have hpq : q = p := hqe.symm.trans hcode
    subst hpq
    exact hq

/-- Occurrences of a consecutive length-3 pattern equal the sum of window
indicators over `i : Fin (n - 2)`. -/
theorem occConsecutive_eq_sum_lehmer {n : ℕ} (p : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occConsecutive (pat3 p) σ : ℤ) =
      ∑ i : Fin (n - 2), if consecPatCode (lehmerCodeOf σ ⟨i.1, by omega⟩).1
          (lehmerCodeOf σ ⟨i.1 + 1, by omega⟩).1
          (lehmerCodeOf σ ⟨i.1 + 2, by omega⟩).1 = p then (1 : ℤ) else 0 := by
  classical
  have fwd : ∀ idx : Fin 3 → Fin n, isOccGen (pat3 p) (fun _ => true) σ idx →
      (idx 1).1 = (idx 0).1 + 1 ∧ (idx 2).1 = (idx 0).1 + 2 ∧
      ∀ h2lt : (idx 0).1 + 2 < n,
        consecPatCode (lehmerCodeOf σ ⟨(idx 0).1, by omega⟩).1
          (lehmerCodeOf σ ⟨(idx 0).1 + 1, by omega⟩).1
          (lehmerCodeOf σ ⟨(idx 0).1 + 2, h2lt⟩).1 = p := by
    intro idx ⟨_, hadj, hord⟩
    have e1 : (idx 1).1 = (idx 0).1 + 1 := hadj 0 rfl
    have e12 : (idx 2).1 = (idx 1).1 + 1 := hadj 1 rfl
    have e2 : (idx 2).1 = (idx 0).1 + 2 := by omega
    refine ⟨e1, e2, fun h2lt => ?_⟩
    have hidxeq : ∀ x : Fin 3, idx x = ⟨(idx 0).1 + x.1, by fin_cases x <;> omega⟩ := by
      intro x; fin_cases x <;> apply Fin.ext <;> simp [e1, e2]
    exact (consecPatCode_eq_iff σ ⟨(idx 0).1, by omega⟩ h2lt p).mp (fun a b => by
      have ha := hidxeq a; have hb := hidxeq b; have h := hord a b; rw [ha, hb] at h; exact h)
  have bwd : ∀ (s : Fin (n - 2)),
      consecPatCode (lehmerCodeOf σ ⟨s.1, by omega⟩).1
        (lehmerCodeOf σ ⟨s.1 + 1, by omega⟩).1
        (lehmerCodeOf σ ⟨s.1 + 2, by omega⟩).1 = p →
      isOccGen (pat3 p) (fun _ => true) σ (fun x => ⟨s.1 + x.1, by omega⟩) := by
    intro s hs
    have hs2 : s.1 + 2 < n := by have := s.2; omega
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy; change s.1 + x.1 < s.1 + y.1; omega
    · intro j _; fin_cases j <;> rfl
    · exact (consecPatCode_eq_iff σ ⟨s.1, by omega⟩ hs2 p).mpr hs
  have hbij : ((Finset.univ : Finset (Fin 3 → Fin n)).filter
        (isOccGen (pat3 p) (fun _ => true) σ)).card =
      ((Finset.univ : Finset (Fin (n - 2))).filter (fun i =>
        consecPatCode (lehmerCodeOf σ ⟨i.1, by omega⟩).1
          (lehmerCodeOf σ ⟨i.1 + 1, by omega⟩).1
          (lehmerCodeOf σ ⟨i.1 + 2, by omega⟩).1 = p)).card := by
    apply Finset.card_bij (fun idx hidx => ⟨(idx 0).1, by
      have h := fwd idx (Finset.mem_filter.mp hidx).2
      have := (idx 2).2; omega⟩)
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      have h := fwd idx hidx
      have := (idx 2).2
      exact h.2.2 (by omega)
    · intro idx₁ hidx₁ idx₂ hidx₂ heq
      have h1 := fwd idx₁ (Finset.mem_filter.mp hidx₁).2
      have h2 := fwd idx₂ (Finset.mem_filter.mp hidx₂).2
      have hs : (idx₁ 0).1 = (idx₂ 0).1 := by simpa using congrArg Fin.val heq
      funext x; apply Fin.ext; fin_cases x
      · exact hs
      · change (idx₁ 1).1 = (idx₂ 1).1; rw [h1.1, h2.1, hs]
      · change (idx₁ 2).1 = (idx₂ 2).1; rw [h1.2.1, h2.2.1, hs]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨fun x => ⟨i.1 + x.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, bwd i hi⟩, Fin.ext rfl⟩
  unfold occConsecutive occGen
  rw [hbij, Finset.card_filter]
  push_cast
  rfl

/-- The start block at position `0` is the window indicator at `i = 0`. -/
theorem occStartBlock_eq_lehmer {n : ℕ} (hn : 3 ≤ n) (p : Fin 6)
    (σ : Equiv.Perm (Fin n)) :
    (occStartBlock (pat3 p) σ : ℤ) =
      if consecPatCode (lehmerCodeOf σ ⟨0, by omega⟩).1
          (lehmerCodeOf σ ⟨1, by omega⟩).1
          (lehmerCodeOf σ ⟨2, by omega⟩).1 = p then (1 : ℤ) else 0 := by
  classical
  have hlt : (⟨0, by omega⟩ : Fin n).1 + 2 < n := by dsimp only; omega
  let f0 : Fin 3 → Fin n := fun x => ⟨x.1, by omega⟩
  have hf0 : isOccGen (pat3 p) (fun _ => true) σ f0 ↔
      consecPatCode (lehmerCodeOf σ ⟨0, by omega⟩).1
        (lehmerCodeOf σ ⟨1, by omega⟩).1
        (lehmerCodeOf σ ⟨2, by omega⟩).1 = p := by
    constructor
    · intro hocc
      exact (consecPatCode_eq_iff σ ⟨0, by omega⟩ hlt p).mp (fun a b => by
        simpa [f0] using hocc.2.2 a b)
    · intro hc
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy; exact hxy
      · intro j _; fin_cases j <;> rfl
      · intro a b
        simpa [f0] using (consecPatCode_eq_iff σ ⟨0, by omega⟩ hlt p).mpr hc a b
  have hfilt_eq : (Finset.univ.filter fun idx : Fin 3 → Fin n =>
      isOccGen (pat3 p) (fun _ => true) σ idx ∧ (idx 0).1 = 0) =
      if consecPatCode (lehmerCodeOf σ ⟨0, by omega⟩).1
          (lehmerCodeOf σ ⟨1, by omega⟩).1
          (lehmerCodeOf σ ⟨2, by omega⟩).1 = p then {f0} else ∅ := by
    by_cases hc : consecPatCode (lehmerCodeOf σ ⟨0, by omega⟩).1
        (lehmerCodeOf σ ⟨1, by omega⟩).1
        (lehmerCodeOf σ ⟨2, by omega⟩).1 = p
    · simp only [hc, ↓reduceIte]
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hadj, _⟩, h0⟩
        have h01 : (idx 1).1 = (idx 0).1 + 1 := hadj 0 rfl
        have h12 : (idx 2).1 = (idx 1).1 + 1 := hadj 1 rfl
        have e1 : (idx 1).1 = 1 := by omega
        have e2 : (idx 2).1 = 2 := by omega
        funext x; apply Fin.ext; fin_cases x <;> simp [f0, h0, e1, e2]
      · rintro rfl; exact ⟨hf0.mpr hc, rfl⟩
    · simp only [hc, ↓reduceIte]
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hocc h0
      have h01 : (idx 1).1 = (idx 0).1 + 1 := hocc.2.1 0 rfl
      have h12 : (idx 2).1 = (idx 1).1 + 1 := hocc.2.1 1 rfl
      have e1 : (idx 1).1 = 1 := by omega
      have e2 : (idx 2).1 = 2 := by omega
      have heq : idx = f0 := by funext x; apply Fin.ext; fin_cases x <;> simp [f0, h0, e1, e2]
      exact hc (hf0.mp (heq ▸ hocc))
  unfold occStartBlock
  rw [hfilt_eq]
  split_ifs <;> simp

/-- The end block at position `n - 3` is the window indicator at `i = n - 3`. -/
theorem occEndBlock_eq_lehmer {n : ℕ} (hn : 3 ≤ n) (p : Fin 6)
    (σ : Equiv.Perm (Fin n)) :
    (occEndBlock (pat3 p) σ : ℤ) =
      if consecPatCode (lehmerCodeOf σ ⟨n - 3, by omega⟩).1
          (lehmerCodeOf σ ⟨n - 2, by omega⟩).1
          (lehmerCodeOf σ ⟨n - 1, by omega⟩).1 = p then (1 : ℤ) else 0 := by
  classical
  have hlt : (⟨n - 3, by omega⟩ : Fin n).1 + 2 < n := by dsimp only; omega
  have hidx1 : (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hidx2 : (⟨n - 3 + 2, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  let fE : Fin 3 → Fin n := fun x => ⟨n - 3 + x.1, by omega⟩
  have hfE : isOccGen (pat3 p) (fun _ => true) σ fE ↔
      consecPatCode (lehmerCodeOf σ ⟨n - 3, by omega⟩).1
        (lehmerCodeOf σ ⟨n - 2, by omega⟩).1
        (lehmerCodeOf σ ⟨n - 1, by omega⟩).1 = p := by
    have hcc := consecPatCode_eq_iff σ ⟨n - 3, by omega⟩ hlt p
    rw [hidx1, hidx2] at hcc
    constructor
    · intro hocc; exact hcc.mp (fun a b => hocc.2.2 a b)
    · intro hc
      refine ⟨?_, ?_, hcc.mpr hc⟩
      · intro x y hxy; change n - 3 + x.1 < n - 3 + y.1; omega
      · intro j _; fin_cases j <;> rfl
  have hfilt_eq : (Finset.univ.filter fun idx : Fin 3 → Fin n =>
      isOccGen (pat3 p) (fun _ => true) σ idx ∧ (idx 2).1 + 1 = n) =
      if consecPatCode (lehmerCodeOf σ ⟨n - 3, by omega⟩).1
          (lehmerCodeOf σ ⟨n - 2, by omega⟩).1
          (lehmerCodeOf σ ⟨n - 1, by omega⟩).1 = p then {fE} else ∅ := by
    by_cases hc : consecPatCode (lehmerCodeOf σ ⟨n - 3, by omega⟩).1
        (lehmerCodeOf σ ⟨n - 2, by omega⟩).1
        (lehmerCodeOf σ ⟨n - 1, by omega⟩).1 = p
    · simp only [hc, ↓reduceIte]
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hadj, _⟩, h2⟩
        have e1 : (idx 1).1 = (idx 0).1 + 1 := hadj 0 rfl
        have e2 : (idx 2).1 = (idx 1).1 + 1 := hadj 1 rfl
        funext x; apply Fin.ext; fin_cases x <;> dsimp [fE] <;> omega
      · rintro rfl; exact ⟨hfE.mpr hc, by dsimp [fE]; omega⟩
    · simp only [hc, ↓reduceIte]
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hocc h2
      have e1 : (idx 1).1 = (idx 0).1 + 1 := hocc.2.1 0 rfl
      have e2 : (idx 2).1 = (idx 1).1 + 1 := hocc.2.1 1 rfl
      have heq : idx = fE := by funext x; apply Fin.ext; fin_cases x <;> dsimp [fE] <;> omega
      exact hc (hfE.mp (heq ▸ hocc))
  unfold occEndBlock
  rw [hfilt_eq]
  split_ifs <;> simp

/-! ### Exact even-modulus parity counts -/

private def altSign (m : ℕ) : ℤ := if m % 2 = 0 then 1 else -1

private lemma altSign_add (a c : ℕ) : altSign (a + c) = altSign a * altSign c := by
  unfold altSign; split_ifs <;> omega

private lemma sum_range_altSign (m : ℕ) :
    ∑ c ∈ Finset.range m, altSign c = ((m % 2 : ℕ) : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold altSign
    split_ifs <;> omega

private lemma sum_range_altSign_Ico (M l u : ℕ) (hlu : l ≤ u) (huM : u ≤ M) :
    ∑ c ∈ Finset.range M, (if l ≤ c ∧ c < u then altSign c else 0) =
      ((u % 2 : ℕ) : ℤ) - ((l % 2 : ℕ) : ℤ) := by
  have h1 : ∀ k ≤ M, ∑ c ∈ Finset.range M, (if c < k then altSign c else 0) =
      ((k % 2 : ℕ) : ℤ) := by
    intro k hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range M).filter (· < k) = Finset.range k := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, sum_range_altSign]
  have hsplit : ∀ c ∈ Finset.range M,
      (if l ≤ c ∧ c < u then altSign c else 0) =
        (if c < u then altSign c else 0) - (if c < l then altSign c else 0) := by
    intro c _; split_ifs <;> omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, h1 u huM, h1 l (le_trans hlu huM)]

private lemma sum_range_two_mul (m : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ Finset.range (2 * m), f a = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma countEvenParity_sub_eq_alt (q : ℕ) (p : Fin 6) :
    countEvenParity q 0 p - countEvenParity q 1 p =
      ∑ a ∈ Finset.range (2 * q + 2), altSign a *
        ∑ b ∈ Finset.range (2 * q + 1),
          ∑ c ∈ Finset.range (2 * q),
            if consecPatCode a b c = p then altSign c else 0 := by
  unfold countEvenParity
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro c _
  have hmul := altSign_add a c
  unfold altSign at hmul ⊢
  split_ifs <;> omega

/-- Exact parity discrepancy on an even-modulus window `M = 2q`:
`countEvenParity q 0 p - countEvenParity q 1 p = consecEps p * q * (q + 1)`. -/
theorem countEvenParity_diff (q : ℕ) (_hq : 1 ≤ q) (p : Fin 6) :
    countEvenParity q 0 p - countEvenParity q 1 p =
      consecEps p * ((q : ℤ) * (q + 1)) := by
  have hsum2k : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (2 * (k : ℤ)) = (m : ℤ) * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum_rev : ∑ k ∈ Finset.range (q + 1), (2 * (q : ℤ) - 2 * (k : ℤ)) =
      (q : ℤ) * (q + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, hsum2k]
    simp only [nsmul_eq_mul]; push_cast; ring
  have hsum_le : ∀ a ∈ Finset.range (2 * q + 2), ∀ b ∈ Finset.range (2 * q + 1),
      (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 0 then altSign c else 0) +
      (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 1 then altSign c else 0) +
      (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 3 then altSign c else 0) = 0 := by
    intro a _ b _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hab : a ≤ b
    · have hpt : ∀ c ∈ Finset.range (2 * q),
          (if consecPatCode a b c = 0 then altSign c else 0) +
          (if consecPatCode a b c = 1 then altSign c else 0) +
          (if consecPatCode a b c = 3 then altSign c else 0) = altSign c := by
        intro c _
        by_cases h1 : c < a
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < b <;> simp [consecPatCode, hab, h1, h2]
      rw [Finset.sum_congr rfl hpt, sum_range_altSign]; norm_num
    · have hpt : ∀ c ∈ Finset.range (2 * q),
          (if consecPatCode a b c = 0 then altSign c else 0) +
          (if consecPatCode a b c = 1 then altSign c else 0) +
          (if consecPatCode a b c = 3 then altSign c else 0) = 0 := by
        intro c _
        by_cases h1 : c < b
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < a - 1 <;> simp [consecPatCode, hab, h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const_zero]
  have hsum_gt : ∀ a ∈ Finset.range (2 * q + 2), ∀ b ∈ Finset.range (2 * q + 1),
      (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 2 then altSign c else 0) +
      (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 4 then altSign c else 0) +
      (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 5 then altSign c else 0) = 0 := by
    intro a _ b _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hab : a ≤ b
    · have hpt : ∀ c ∈ Finset.range (2 * q),
          (if consecPatCode a b c = 2 then altSign c else 0) +
          (if consecPatCode a b c = 4 then altSign c else 0) +
          (if consecPatCode a b c = 5 then altSign c else 0) = 0 := by
        intro c _
        by_cases h1 : c < a
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < b <;> simp [consecPatCode, hab, h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const_zero]
    · have hpt : ∀ c ∈ Finset.range (2 * q),
          (if consecPatCode a b c = 2 then altSign c else 0) +
          (if consecPatCode a b c = 4 then altSign c else 0) +
          (if consecPatCode a b c = 5 then altSign c else 0) = altSign c := by
        intro c _
        by_cases h1 : c < b
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < a - 1 <;> simp [consecPatCode, hab, h1, h2]
      rw [Finset.sum_congr rfl hpt, sum_range_altSign]; norm_num
  have h0 : countEvenParity q 0 0 - countEvenParity q 1 0 = 0 := by
    rw [countEvenParity_sub_eq_alt]
    have hinner : ∀ a ∈ Finset.range (2 * q + 2),
        (∑ b ∈ Finset.range (2 * q + 1),
          ∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 0 then altSign c else 0) =
        ∑ b ∈ Finset.range (2 * q + 1), if a ≤ b then -((b % 2 : ℕ) : ℤ) else 0 := by
      intro a ha
      apply Finset.sum_congr rfl; intro b hb
      have hb' : b ≤ 2 * q := by rw [Finset.mem_range] at hb; omega
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte]
        have hpt : ∀ c ∈ Finset.range (2 * q),
            (if consecPatCode a b c = 0 then altSign c else 0) =
              (if b ≤ c ∧ c < 2 * q then altSign c else 0) := by
          intro c hc; rw [Finset.mem_range] at hc
          simp only [consecPatCode, hab, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [Finset.sum_congr rfl hpt, sum_range_altSign_Ico (2 * q) b (2 * q) hb' (le_refl _)]
        have hev : (2 * q) % 2 = 0 := by omega
        rw [hev]; norm_num
      · simp only [hab, ↓reduceIte]
        apply Finset.sum_eq_zero; intro c _
        by_cases h1 : c < b
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < a - 1 <;> simp [consecPatCode, hab, h1, h2]
    rw [Finset.sum_congr rfl (fun a ha => by rw [hinner a ha])]
    have h2 : 2 * q + 2 = 2 * (q + 1) := by omega
    rw [h2, sum_range_two_mul]
    apply Finset.sum_eq_zero; intro k _
    have hsign0 : altSign (2 * k) = 1 := by unfold altSign; simp
    have hsign1 : altSign (2 * k + 1) = -1 := by unfold altSign; simp [show (2 * k + 1) % 2 = 1 by omega]
    rw [hsign0, hsign1, one_mul, neg_one_mul]
    have heq : (∑ b ∈ Finset.range (2 * q + 1), if 2 * k ≤ b then -((b % 2 : ℕ) : ℤ) else 0) =
        ∑ b ∈ Finset.range (2 * q + 1), if 2 * k + 1 ≤ b then -((b % 2 : ℕ) : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro b _
      by_cases h : b = 2 * k
      · subst h; simp
      · have hiff : (2 * k ≤ b) ↔ (2 * k + 1 ≤ b) := by omega
        simp [hiff]
    rw [heq]; ring
  have h3 : countEvenParity q 0 3 - countEvenParity q 1 3 = -((q : ℤ) * (q + 1)) := by
    rw [countEvenParity_sub_eq_alt]
    have hinner : ∀ a ∈ Finset.range (2 * q + 2),
        (∑ b ∈ Finset.range (2 * q + 1),
          ∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 3 then altSign c else 0) =
        ∑ b ∈ Finset.range (2 * q + 1), if a ≤ b then ((a % 2 : ℕ) : ℤ) else 0 := by
      intro a _
      apply Finset.sum_congr rfl; intro b hb
      have hb' : b ≤ 2 * q := by rw [Finset.mem_range] at hb; omega
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte]
        have hpt : ∀ c ∈ Finset.range (2 * q),
            (if consecPatCode a b c = 3 then altSign c else 0) =
              (if 0 ≤ c ∧ c < a then altSign c else 0) := by
          intro c _
          simp only [consecPatCode, hab, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [Finset.sum_congr rfl hpt, sum_range_altSign_Ico (2 * q) 0 a (Nat.zero_le a) (le_trans hab hb')]
        norm_num
      · simp only [hab, ↓reduceIte]
        apply Finset.sum_eq_zero; intro c _
        by_cases h1 : c < b
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < a - 1 <;> simp [consecPatCode, hab, h1, h2]
    rw [Finset.sum_congr rfl (fun a ha => by rw [hinner a ha])]
    have h2 : 2 * q + 2 = 2 * (q + 1) := by omega
    rw [h2, sum_range_two_mul]
    have hpair : ∀ k ∈ Finset.range (q + 1),
        altSign (2 * k) * (∑ b ∈ Finset.range (2 * q + 1), if 2 * k ≤ b then (((2 * k) % 2 : ℕ) : ℤ) else 0) +
        altSign (2 * k + 1) * (∑ b ∈ Finset.range (2 * q + 1), if 2 * k + 1 ≤ b then (((2 * k + 1) % 2 : ℕ) : ℤ) else 0) =
        -(2 * (q : ℤ) - 2 * (k : ℤ)) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hm0 : (2 * k) % 2 = 0 := by omega
      have hm1 : (2 * k + 1) % 2 = 1 := by omega
      have hs1 : altSign (2 * k + 1) = -1 := by unfold altSign; simp [hm1]
      rw [hm0, hm1, hs1]
      simp only [Nat.cast_zero, ite_self, Finset.sum_const_zero, mul_zero, zero_add, Nat.cast_one,
        neg_one_mul, neg_inj]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.range (2 * q + 1)).filter (2 * k + 1 ≤ ·)).card = 2 * q - 2 * k := by
        have hsub : (Finset.range (2 * q + 1)).filter (2 * k + 1 ≤ ·) =
            Finset.Ico (2 * k + 1) (2 * q + 1) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hsub, Nat.card_Ico]; omega
      rw [hcard]
      omega
    rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib, hsum_rev]
  have h1 : countEvenParity q 0 1 - countEvenParity q 1 1 = (q : ℤ) * (q + 1) := by
    have htot : (countEvenParity q 0 0 - countEvenParity q 1 0) +
        (countEvenParity q 0 1 - countEvenParity q 1 1) +
        (countEvenParity q 0 3 - countEvenParity q 1 3) = 0 := by
      rw [countEvenParity_sub_eq_alt, countEvenParity_sub_eq_alt, countEvenParity_sub_eq_alt,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro a ha
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have : ∑ b ∈ Finset.range (2 * q + 1),
          ((∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 0 then altSign c else 0) +
           (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 1 then altSign c else 0) +
           (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 3 then altSign c else 0)) = 0 :=
        Finset.sum_eq_zero (fun b hb => hsum_le a ha b hb)
      rw [this, mul_zero]
    linarith
  have h5 : countEvenParity q 0 5 - countEvenParity q 1 5 = 0 := by
    rw [countEvenParity_sub_eq_alt]
    have hinner : ∀ a ∈ Finset.range (2 * q + 2),
        (∑ b ∈ Finset.range (2 * q + 1),
          ∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 5 then altSign c else 0) =
        ∑ b ∈ Finset.range (2 * q + 1), if b < a then ((b % 2 : ℕ) : ℤ) else 0 := by
      intro a _
      apply Finset.sum_congr rfl; intro b hb
      have hb' : b ≤ 2 * q := by rw [Finset.mem_range] at hb; omega
      by_cases hab : a ≤ b
      · have hnot : ¬ b < a := by omega
        simp only [hnot, ↓reduceIte]
        apply Finset.sum_eq_zero; intro c _
        by_cases h1 : c < a
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < b <;> simp [consecPatCode, hab, h1, h2]
      · have hba : b < a := by omega
        simp only [hba, ↓reduceIte]
        have hpt : ∀ c ∈ Finset.range (2 * q),
            (if consecPatCode a b c = 5 then altSign c else 0) =
              (if 0 ≤ c ∧ c < b then altSign c else 0) := by
          intro c _
          simp only [consecPatCode, hab, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [Finset.sum_congr rfl hpt, sum_range_altSign_Ico (2 * q) 0 b (Nat.zero_le b) hb']
        norm_num
    rw [Finset.sum_congr rfl (fun a ha => by rw [hinner a ha])]
    have h2 : 2 * q + 2 = 2 * (q + 1) := by omega
    rw [h2, sum_range_two_mul]
    apply Finset.sum_eq_zero; intro k _
    have hsign0 : altSign (2 * k) = 1 := by unfold altSign; simp
    have hsign1 : altSign (2 * k + 1) = -1 := by unfold altSign; simp [show (2 * k + 1) % 2 = 1 by omega]
    rw [hsign0, hsign1, one_mul, neg_one_mul]
    have heq : (∑ b ∈ Finset.range (2 * q + 1), if b < 2 * k then ((b % 2 : ℕ) : ℤ) else 0) =
        ∑ b ∈ Finset.range (2 * q + 1), if b < 2 * k + 1 then ((b % 2 : ℕ) : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro b _
      by_cases h : b = 2 * k
      · subst h; simp
      · have hiff : (b < 2 * k) ↔ (b < 2 * k + 1) := by omega
        simp [hiff]
    rw [heq]; ring
  have h2 : countEvenParity q 0 2 - countEvenParity q 1 2 = -((q : ℤ) * (q + 1)) := by
    rw [countEvenParity_sub_eq_alt]
    have hinner : ∀ a ∈ Finset.range (2 * q + 2),
        (∑ b ∈ Finset.range (2 * q + 1),
          ∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 2 then altSign c else 0) =
        ∑ b ∈ Finset.range (2 * q + 1), if b < a then -(((a - 1) % 2 : ℕ) : ℤ) else 0 := by
      intro a ha
      have ha' : a - 1 ≤ 2 * q := by rw [Finset.mem_range] at ha; omega
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : a ≤ b
      · have hnot : ¬ b < a := by omega
        simp only [hnot, ↓reduceIte]
        apply Finset.sum_eq_zero; intro c _
        by_cases h1 : c < a
        · simp [consecPatCode, hab, h1]
        · by_cases h2 : c < b <;> simp [consecPatCode, hab, h1, h2]
      · have hba : b < a := by omega
        simp only [hba, ↓reduceIte]
        have hpt : ∀ c ∈ Finset.range (2 * q),
            (if consecPatCode a b c = 2 then altSign c else 0) =
              (if a - 1 ≤ c ∧ c < 2 * q then altSign c else 0) := by
          intro c hc; rw [Finset.mem_range] at hc
          simp only [consecPatCode, hab, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [Finset.sum_congr rfl hpt, sum_range_altSign_Ico (2 * q) (a - 1) (2 * q) ha' (le_refl _)]
        have hev : (2 * q) % 2 = 0 := by omega
        rw [hev]; norm_num
    rw [Finset.sum_congr rfl (fun a ha => by rw [hinner a ha])]
    have h2 : 2 * q + 2 = 2 * (q + 1) := by omega
    rw [h2, sum_range_two_mul]
    have hpair : ∀ k ∈ Finset.range (q + 1),
        altSign (2 * k) * (∑ b ∈ Finset.range (2 * q + 1), if b < 2 * k then -(((2 * k - 1) % 2 : ℕ) : ℤ) else 0) +
        altSign (2 * k + 1) * (∑ b ∈ Finset.range (2 * q + 1), if b < 2 * k + 1 then -(((2 * k + 1 - 1) % 2 : ℕ) : ℤ) else 0) =
        -(2 * (k : ℤ)) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hm1 : (2 * k + 1 - 1) % 2 = 0 := by omega
      have hs0 : altSign (2 * k) = 1 := by unfold altSign; simp
      rw [hm1, hs0]
      simp only [Nat.cast_zero, neg_zero, ite_self, Finset.sum_const_zero, mul_zero, add_zero,
        one_mul]
      cases k with
      | zero => simp
      | succ k =>
        have hm0 : (2 * (k + 1) - 1) % 2 = 1 := by omega
        rw [hm0]
        simp only [Nat.cast_one]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.range (2 * q + 1)).filter (· < 2 * (k + 1))).card = 2 * (k + 1) := by
          have hsub : (Finset.range (2 * q + 1)).filter (· < 2 * (k + 1)) =
              Finset.range (2 * (k + 1)) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hsub, Finset.card_range]
        rw [hcard]; push_cast; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib, hsum2k]
  have h4 : countEvenParity q 0 4 - countEvenParity q 1 4 = (q : ℤ) * (q + 1) := by
    have htot : (countEvenParity q 0 2 - countEvenParity q 1 2) +
        (countEvenParity q 0 4 - countEvenParity q 1 4) +
        (countEvenParity q 0 5 - countEvenParity q 1 5) = 0 := by
      rw [countEvenParity_sub_eq_alt, countEvenParity_sub_eq_alt, countEvenParity_sub_eq_alt,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro a ha
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have : ∑ b ∈ Finset.range (2 * q + 1),
          ((∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 2 then altSign c else 0) +
           (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 4 then altSign c else 0) +
           (∑ c ∈ Finset.range (2 * q), if consecPatCode a b c = 5 then altSign c else 0)) = 0 :=
        Finset.sum_eq_zero (fun b hb => hsum_gt a ha b hb)
      rw [this, mul_zero]
    linarith
  fin_cases p <;> simp only [consecEps, zero_mul, one_mul, neg_one_mul] <;> assumption

private lemma alpha_countEven (α : Fin 6 → ℤ) (q r : ℕ) :
    (∑ p : Fin 6, α p * countEvenParity q r p) =
      ∑ a ∈ Finset.range (2 * q + 2), ∑ b ∈ Finset.range (2 * q + 1),
        ∑ c ∈ (Finset.range (2 * q)).filter (fun c => (a + c) % 2 = r),
          ∑ p : Fin 6, α p * (if consecPatCode a b c = p then (1 : ℤ) else 0) := by
  unfold countEvenParity
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]

/-- The headline characterization: the linear statistic
`∑ i, α i * occConsecutive (pat3 i)` is homomesic under Lehmer code
rotation iff `α 1 + α 4 = α 2 + α 3`. -/
theorem consec3_linear_homomesic_iff {n : ℕ} (hn : 4 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occConsecutive (pat3 i) σ : ℤ)) ↔
    α 1 + α 4 = α 2 + α 3 := by
  classical
  let g : ℕ → ℕ → ℕ → ℤ := fun a b c =>
    ∑ p : Fin 6, α p * (if consecPatCode a b c = p then (1 : ℤ) else 0)
  have hstat : ∀ (σ : Equiv.Perm (Fin n)),
      (∑ i : Fin 6, α i * (occConsecutive (pat3 i) σ : ℤ)) =
        ∑ w : Fin (n - 2), g (lehmerCodeOf σ ⟨w.1, by omega⟩).1
          (lehmerCodeOf σ ⟨w.1 + 1, by omega⟩).1
          (lehmerCodeOf σ ⟨w.1 + 2, by omega⟩).1 := by
    intro σ
    have h1 : (∑ i : Fin 6, α i * (occConsecutive (pat3 i) σ : ℤ)) =
        ∑ i : Fin 6, ∑ w : Fin (n - 2), α i *
          (if consecPatCode (lehmerCodeOf σ ⟨w.1, by omega⟩).1
            (lehmerCodeOf σ ⟨w.1 + 1, by omega⟩).1
            (lehmerCodeOf σ ⟨w.1 + 2, by omega⟩).1 = i then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl; intro i _
      rw [occConsecutive_eq_sum_lehmer i σ, Finset.mul_sum]
    rw [h1, Finset.sum_comm]
  have horbit : ∀ (σ : Equiv.Perm (Fin n)),
      (∑ k ∈ Finset.range (orbitPeriod n),
          ∑ i : Fin 6, α i * (occConsecutive (pat3 i) ((lehmerRot ^ k) σ) : ℤ)) =
        ∑ w : Fin (n - 2), ∑ k ∈ Finset.range (orbitPeriod n),
          g (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨w.1, by omega⟩).1
            (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨w.1 + 1, by omega⟩).1
            (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨w.1 + 2, by omega⟩).1 := by
    intro σ
    rw [Finset.sum_congr rfl (fun k _ => hstat ((lehmerRot ^ k) σ)), Finset.sum_comm]
  have hwin : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin (n - 2)),
      (∑ k ∈ Finset.range (orbitPeriod n),
          g (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨w.1, by omega⟩).1
            (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨w.1 + 1, by omega⟩).1
            (lehmerCodeOf ((lehmerRot ^ k) σ) ⟨w.1 + 2, by omega⟩).1) =
        if Odd (n - w.1 - 2) then
          ((orbitPeriod n / ((n - w.1) * (n - w.1 - 1) * (n - w.1 - 2)) : ℕ) : ℤ) *
            ∑ a ∈ Finset.range (n - w.1), ∑ b ∈ Finset.range (n - w.1 - 1),
              ∑ c ∈ Finset.range (n - w.1 - 2), g a b c
        else
          ((orbitPeriod n / ((n - w.1) * (n - w.1 - 1) * ((n - w.1 - 2) / 2)) : ℕ) : ℤ) *
            ∑ p : Fin 6, α p * countEvenParity ((n - w.1 - 2) / 2)
              (((lehmerCodeOf σ ⟨w.1, by omega⟩).1 +
                (lehmerCodeOf σ ⟨w.1 + 2, by omega⟩).1) % 2) p := by
    intro σ w
    have hi2 : w.1 + 2 < n := by have := w.2; omega
    by_cases hodd : Odd (n - w.1 - 2)
    · simp only [hodd, ↓reduceIte]
      exact sum_consec_triple_odd_fn_eq σ ⟨w.1, by omega⟩ hi2 hodd g
    · simp only [hodd, ↓reduceIte]
      have heven : Even (n - w.1 - 2) := Nat.not_odd_iff_even.mp hodd
      rw [sum_consec_triple_even_fn_eq σ ⟨w.1, by omega⟩ hi2 heven g]
      obtain ⟨q, hq⟩ := heven
      have hM : n - w.1 - 2 = 2 * q := by omega
      have ha : n - w.1 = 2 * q + 2 := by omega
      have hb : n - w.1 - 1 = 2 * q + 1 := by omega
      have hdiv : (n - w.1 - 2) / 2 = q := by omega
      congr 1
      let r := ((lehmerCodeOf σ ⟨w.1, by omega⟩).1 + (lehmerCodeOf σ ⟨w.1 + 2, by omega⟩).1) % 2
      change (∑ a ∈ Finset.range (n - w.1), ∑ b ∈ Finset.range (n - w.1 - 1),
        ∑ c ∈ (Finset.range (n - w.1 - 2)).filter (fun c => (a + c) % 2 = r), g a b c) =
        ∑ p : Fin 6, α p * countEvenParity ((n - w.1 - 2) / 2) r p
      rw [hdiv, hM, hb, ha]
      exact (alpha_countEven α q r).symm
  have hsum_eps : (∑ p : Fin 6, α p * consecEps p) = α 1 + α 4 - (α 2 + α 3) := by
    rw [Fin.sum_univ_six]; simp [consecEps]; ring
  have hdiff0 : ∀ (q : ℕ) (hq : 1 ≤ q),
      (∑ p : Fin 6, α p * countEvenParity q 0 p) -
        (∑ p : Fin 6, α p * countEvenParity q 1 p) =
        (∑ p : Fin 6, α p * consecEps p) * ((q : ℤ) * (q + 1)) := by
    intro q hq
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [← mul_sub, countEvenParity_diff q hq p]; ring
  constructor
  · -- Necessity: compare the zero code (all even windows have parity 0)
    -- against `cneg` (all even windows have parity 1).
    intro hhom
    rw [isHomomesicZ_iff_sum_eq] at hhom
    let cpos : LehmerCode n := fun i => ⟨0, by have := i.2; omega⟩
    let cneg : LehmerCode n := fun i => ⟨if (n - i.1) % 4 = 0 then 1 else 0, by
      have := i.2; split_ifs <;> omega⟩
    let σpos : Equiv.Perm (Fin n) := (lehmerEquiv n).symm cpos
    let σneg : Equiv.Perm (Fin n) := (lehmerEquiv n).symm cneg
    have hcodepos : ∀ i : Fin n, (lehmerCodeOf σpos i).1 = 0 := by
      intro i
      have h1 : lehmerCodeOf σpos = cpos := by
        rw [← lehmerEquiv_apply]; exact (lehmerEquiv n).apply_symm_apply cpos
      rw [h1]
    have hcodeneg : ∀ i : Fin n, (lehmerCodeOf σneg i).1 =
        if (n - i.1) % 4 = 0 then 1 else 0 := by
      intro i
      have h1 : lehmerCodeOf σneg = cneg := by
        rw [← lehmerEquiv_apply]; exact (lehmerEquiv n).apply_symm_apply cneg
      rw [h1]
    have heq : (∑ k ∈ Finset.range (orbitPeriod n),
          ∑ i : Fin 6, α i * (occConsecutive (pat3 i) ((lehmerRot ^ k) σpos) : ℤ)) -
        (∑ k ∈ Finset.range (orbitPeriod n),
          ∑ i : Fin 6, α i * (occConsecutive (pat3 i) ((lehmerRot ^ k) σneg) : ℤ)) = 0 := by
      linarith [hhom σpos σneg]
    rw [horbit σpos, horbit σneg, ← Finset.sum_sub_distrib] at heq
    let weight : Fin (n - 2) → ℤ := fun w =>
      if Odd (n - w.1 - 2) then 0 else
        ((orbitPeriod n / ((n - w.1) * (n - w.1 - 1) * ((n - w.1 - 2) / 2)) : ℕ) : ℤ) *
          ((((n - w.1 - 2) / 2 : ℕ) : ℤ) * ((((n - w.1 - 2) / 2 : ℕ) : ℤ) + 1))
    have hterm : ∀ w : Fin (n - 2),
        (∑ k ∈ Finset.range (orbitPeriod n),
            g (lehmerCodeOf ((lehmerRot ^ k) σpos) ⟨w.1, by omega⟩).1
              (lehmerCodeOf ((lehmerRot ^ k) σpos) ⟨w.1 + 1, by omega⟩).1
              (lehmerCodeOf ((lehmerRot ^ k) σpos) ⟨w.1 + 2, by omega⟩).1) -
          (∑ k ∈ Finset.range (orbitPeriod n),
            g (lehmerCodeOf ((lehmerRot ^ k) σneg) ⟨w.1, by omega⟩).1
              (lehmerCodeOf ((lehmerRot ^ k) σneg) ⟨w.1 + 1, by omega⟩).1
              (lehmerCodeOf ((lehmerRot ^ k) σneg) ⟨w.1 + 2, by omega⟩).1) =
          (∑ p : Fin 6, α p * consecEps p) * weight w := by
      intro w
      rw [hwin σpos w, hwin σneg w]
      dsimp only [weight]
      by_cases hodd : Odd (n - w.1 - 2)
      · simp only [hodd, ↓reduceIte, sub_self, mul_zero]
      · simp only [hodd, ↓reduceIte]
        have hw2 : w.1 < n - 2 := w.2
        have heven : Even (n - w.1 - 2) := Nat.not_odd_iff_even.mp hodd
        obtain ⟨q, hq⟩ := heven
        have hqpos : 1 ≤ (n - w.1 - 2) / 2 := by omega
        have hrpos : ((lehmerCodeOf σpos ⟨w.1, by omega⟩).1 +
            (lehmerCodeOf σpos ⟨w.1 + 2, by omega⟩).1) % 2 = 0 := by
          rw [hcodepos, hcodepos]
        have hrneg : ((lehmerCodeOf σneg ⟨w.1, by omega⟩).1 +
            (lehmerCodeOf σneg ⟨w.1 + 2, by omega⟩).1) % 2 = 1 := by
          rw [hcodeneg, hcodeneg]
          change ((if (n - w.1) % 4 = 0 then 1 else 0) +
            (if (n - (w.1 + 2)) % 4 = 0 then 1 else 0)) % 2 = 1
          split_ifs <;> omega
        rw [hrpos, hrneg, ← mul_sub, hdiff0 ((n - w.1 - 2) / 2) hqpos]
        ring
    have hprod : (∑ p : Fin 6, α p * consecEps p) * (∑ w : Fin (n - 2), weight w) = 0 := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_congr rfl (fun w _ => hterm w)]
      exact heq
    have hw_nonneg : ∀ w ∈ (Finset.univ : Finset (Fin (n - 2))), (0 : ℤ) ≤ weight w := by
      intro w _
      dsimp only [weight]
      split_ifs
      · exact le_refl 0
      · positivity
    let w0 : Fin (n - 2) := ⟨n - 4, by omega⟩
    have hw0_pos : (0 : ℤ) < weight w0 := by
      dsimp only [weight, w0]
      have hnotodd : ¬ Odd (n - (n - 4) - 2) := by
        have : n - (n - 4) - 2 = 2 := by omega
        rw [this]; decide
      simp only [hnotodd, ↓reduceIte]
      have h4eq : n - (n - 4) = 4 := by omega
      have hd : (n - (n - 4)) * (n - (n - 4) - 1) * ((n - (n - 4) - 2) / 2) = 12 := by
        rw [h4eq]
      have hq1 : (n - (n - 4) - 2) / 2 = 1 := by omega
      rw [hd, hq1]
      have hdvd : 12 ∣ orbitPeriod n := by
        have h4 : 4 ∣ orbitPeriod n := dvd_orbitPeriod (by omega) (by omega)
        have h3 : 3 ∣ orbitPeriod n := dvd_orbitPeriod (by omega) (by omega)
        have hcop : Nat.Coprime 4 3 := by decide
        simpa using hcop.mul_dvd_of_dvd_of_dvd h4 h3
      have hpos : 0 < orbitPeriod n / 12 := by
        have hP := orbitPeriod_pos n
        obtain ⟨m, hm⟩ := hdvd
        have hm0 : 0 < m := by omega
        rw [hm, Nat.mul_div_cancel_left _ (by omega)] ; exact hm0
      have hposZ : (0 : ℤ) < ((orbitPeriod n / 12 : ℕ) : ℤ) := Nat.cast_pos.mpr hpos
      simp only [Nat.cast_one]
      linarith
    have hW_pos : (0 : ℤ) < ∑ w : Fin (n - 2), weight w :=
      lt_of_lt_of_le hw0_pos (Finset.single_le_sum hw_nonneg (Finset.mem_univ w0))
    have heps0 : ∑ p : Fin 6, α p * consecEps p = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact h
      · linarith
    linarith [hsum_eps]
  · -- Sufficiency: `α 1 + α 4 = α 2 + α 3` makes every even window independent of parity.
    intro hrel
    rw [isHomomesicZ_iff_sum_eq]
    intro σ τ
    rw [horbit σ, horbit τ]
    apply Finset.sum_congr rfl; intro w _
    rw [hwin σ w, hwin τ w]
    by_cases hodd : Odd (n - w.1 - 2)
    · simp only [hodd, ↓reduceIte]
    · simp only [hodd, ↓reduceIte]
      congr 1
      have hw2 : w.1 < n - 2 := w.2
      have heven : Even (n - w.1 - 2) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨q, hq⟩ := heven
      have hqpos : 1 ≤ (n - w.1 - 2) / 2 := by omega
      have heq01 : (∑ p : Fin 6, α p * countEvenParity ((n - w.1 - 2) / 2) 0 p) =
          ∑ p : Fin 6, α p * countEvenParity ((n - w.1 - 2) / 2) 1 p := by
        have hd := hdiff0 ((n - w.1 - 2) / 2) hqpos
        have heps0 : α 1 + α 4 - (α 2 + α 3) = 0 := by linarith
        rw [hsum_eps, heps0, zero_mul] at hd
        linarith
      have hmod : ∀ m : ℕ, m % 2 = 0 ∨ m % 2 = 1 := fun m => by omega
      rcases hmod ((lehmerCodeOf σ ⟨w.1, by omega⟩).1 +
        (lehmerCodeOf σ ⟨w.1 + 2, by omega⟩).1) with hs | hs <;>
      rcases hmod ((lehmerCodeOf τ ⟨w.1, by omega⟩).1 +
        (lehmerCodeOf τ ⟨w.1 + 2, by omega⟩).1) with ht | ht <;>
      rw [hs, ht]
      · exact heq01
      · exact heq01.symm

end LehmerHomomesy
