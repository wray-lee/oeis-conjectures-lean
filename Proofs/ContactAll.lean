import Proofs.ContactTouch
import Proofs.ContactMain

/-!
# Conjecture 6.6 of Elizalde and Rubey

The five statements of the conjecture are equivalent. Bottom and top contacts are the common east
steps with `B` and `T`, right and left contacts are the common north steps with `B` and `T`.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

/-- The pairs of statistics `(f, g)` and `(f', g')` have the same joint distribution on the paths
between `T` and `B`. -/
def SameDist (m : ℕ) (T B : Finset ℕ) (f g f' g' : Finset ℕ → ℕ) : Prop :=
  ∀ i j, cnt m T B f g i j = cnt m T B f' g' i j

lemma cnt_comm (m : ℕ) (f g : Finset ℕ → ℕ) (a b : ℕ) :
    cnt m T B f g a b = cnt m T B g f b a := by
  rw [cnt, cnt]
  congr 1
  exact filter_congr fun P _ => and_comm

/-- The pair (left, right) is symmetric. -/
lemma cnt_left_right {m : ℕ} (hR : Region m T B) (a b : ℕ) :
    cnt m T B (fun P => nc m P T) (fun P => nc m P B) a b =
      cnt m T B (fun P => nc m P B) (fun P => nc m P T) a b := by
  have h := cnt_top_bot hR.rf a b
  rw [cnt_rf hR, cnt_rf hR] at h
  simp only [ec_rf] at h
  exact h.symm

/-- Reflection exchanges (bottom, left) ~ (bottom, top) and (bottom, left) ~ (left, right). -/
lemma equi_rf {m : ℕ} (hR : Region m T B) : Equi m (rf m B) (rf m T) ↔
    SameDist m T B (fun P => ec m P B) (fun P => nc m P T) (fun P => nc m P T)
      (fun P => nc m P B) := by
  have h1 : ∀ i j, cnt m (rf m B) (rf m T) (fun P => ec m P (rf m T)) (fun P => nc m P (rf m B)) i j
      = cnt m T B (fun P => ec m P B) (fun P => nc m P T) j i := fun i j => by
    rw [cnt_rf hR]; simp only [ec_rf, nc_rf]; exact cnt_comm _ _ _ _ _
  have h2 : ∀ i j, cnt m (rf m B) (rf m T) (fun P => ec m P (rf m T)) (fun P => ec m P (rf m B)) i j
      = cnt m T B (fun P => nc m P T) (fun P => nc m P B) j i := fun i j => by
    rw [cnt_rf hR]; simp only [ec_rf]; rw [cnt_left_right hR]; exact cnt_comm _ _ _ _ _
  constructor
  · intro h i j; rw [← h1 j i, ← h2 j i]; exact h j i
  · intro h i j; rw [h1, h2]; exact h j i

/-- If `T = (NE)^n`, then every left contact is followed by a top contact and conversely. -/
lemma left_eq_top {n : ℕ} {P : Finset ℕ} (hP : P ∈ Paths (2 * n) (evens n) B) :
    nc (2 * n) P (evens n) = ec (2 * n) P (evens n) := by
  obtain ⟨-, -, hb⟩ := mem_Paths.1 hP
  have mE : ∀ i, i ∈ evens n ↔ i < 2 * n ∧ i % 2 = 0 := fun i => by
    rw [evens, mem_filter, mem_range]
  have hE := ht_evens n
  refine card_nbij' (fun i => i + 1) (fun i => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 (mem_coe.1 hi)
    have h1 := mem_range.1 h1
    have h5 := (mE i).1 h3
    have h6 := ht_succ_mem h2
    have h7 := hE i h1.le
    have h8 := hE (i + 1) (by omega)
    change i + 1 ∈ _
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), fun h9 => ?_, fun h9 => ?_, by omega⟩)
    · have h10 := ht_succ_mem h9
      have h11 := (hb (i + 1 + 1) (by omega)).2
      have h12 := hE (i + 1 + 1) (by omega)
      omega
    · have := (mE _).1 h9; omega
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 (mem_coe.1 hi)
    have h1 := mem_range.1 h1
    have h5 : i % 2 = 1 := by
      by_contra h5
      exact h3 ((mE i).2 ⟨h1, by omega⟩)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h6 := (hb j (by omega)).2
    have h7 := hE j (by omega)
    have h8 := hE (j + 1) (by omega)
    have h9 := ht_step P j
    simp only [Nat.add_sub_cancel]
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), mem_iff_ht.2 (by omega),
      (mE j).2 (by omega), by omega⟩)
  · intro i _; simp
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 (mem_coe.1 hi)
    have h1 := mem_range.1 h1
    have : i ≠ 0 := by rintro rfl; exact h3 ((mE 0).2 ⟨h1, rfl⟩)
    simp only; omega

/-- If `B = (EN)^n`, then the numbers of bottom and right contacts agree. -/
lemma bot_eq_right {n : ℕ} {P : Finset ℕ} (hR : Region (2 * n) T (odds n))
    (hP : P ∈ Paths (2 * n) T (odds n)) : ec (2 * n) P (odds n) = nc (2 * n) P (odds n) := by
  have h1 := rf_mem_Paths hR hP
  rw [rf_odds] at h1
  have h2 := left_eq_top h1
  rwa [← rf_odds, nc_rf, ec_rf] at h2

/-- If one boundary is the staircase, then (i) holds. -/
lemma equi_of_staircase {m n : ℕ} (hR : Region m T B) (hm : m = 2 * n)
    (h : T = evens n ∨ B = odds n) : Equi m T B := by
  subst hm
  intro i j
  rcases h with rfl | rfl
  · rw [cnt, cnt]
    congr 1
    exact filter_congr fun P hP => by rw [left_eq_top hP]
  · rw [← cnt_top_right hR, ← cnt_top_bot hR, cnt, cnt]
    congr 1
    exact filter_congr fun P hP => by rw [bot_eq_right hR hP]

/-- **Conjecture 6.6 of Elizalde and Rubey.** Let `T` and `B` be two lattice paths that meet only
at their common ends. The five statements are equivalent; in them `ec m P B`, `ec m P T`,
`nc m P T`, `nc m P B` are the numbers of bottom, top, left and right contacts of `P`. -/
theorem conjecture_6_6 {m : ℕ} (hR : Region m T B) : List.TFAE [
    SameDist m T B (fun P => ec m P B) (fun P => nc m P T) (fun P => ec m P B) (fun P => ec m P T),
    SameDist m T B (fun P => ec m P B) (fun P => nc m P T) (fun P => nc m P T) (fun P => nc m P B),
    SameDist m T B (fun P => ec m P T) (fun P => nc m P B) (fun P => ec m P B) (fun P => ec m P T),
    SameDist m T B (fun P => ec m P T) (fun P => nc m P B) (fun P => nc m P T) (fun P => nc m P B),
    ∃ n, m = 2 * n ∧ (T = evens n ∨ B = odds n)] := by
  tfae_have 1 ↔ 3 := forall₂_congr fun i j => by rw [cnt_top_right hR]
  tfae_have 2 ↔ 4 := forall₂_congr fun i j => by rw [cnt_top_right hR]
  tfae_have 1 → 5 := fun h => equi_staircase_all hR h
  tfae_have 5 → 1 := fun ⟨n, hm, h⟩ => equi_of_staircase hR hm h
  tfae_have 2 → 5 := fun h => by
    obtain ⟨n, rfl, h1⟩ := equi_staircase_all hR.rf ((equi_rf hR).2 h)
    refine ⟨n, rfl, ?_⟩
    rcases h1 with h1 | h1
    · right; rw [← rf_rf hR.subB, h1, rf_evens]
    · left; rw [← rf_rf hR.subT, h1, rf_odds]
  tfae_have 5 → 2 := fun ⟨n, hm, h⟩ => by
    subst hm
    refine (equi_rf hR).1 (equi_of_staircase hR.rf rfl ?_)
    rcases h with rfl | rfl
    · right; exact rf_evens n
    · left; exact rf_odds n
  tfae_finish

/-- The conjecture is not about an empty class: this is a region for (v). -/
example (n : ℕ) : Region (2 * n) (evens n) (low n) := region_low n

end Contacts
