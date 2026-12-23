import Proofs.LehmerEdge_Length
import Proofs.LehmerEdge_K7Orbit

/-!
Length seven at `n = 9` with one free gap and adjacent last letters: the window
sums leave four patterns, which are excluded by orbit sums.
-/

set_option Elab.async false

namespace LehmerHomomesy

open Finset

/-- The prefixes that the window sums leave, for the last letter `u`. -/
def acc7 (u : ℕ) (bs : List Bool) (vs : List ℕ) : Bool :=
  (u == 2 && (bs == [true, true, true, true, false] && vs == [1, 4, 5, 0, 6, 3])) ||
  ((u == 4 && (bs == [true, true, true, true, false] && vs == [5, 2, 1, 6, 0, 3])) ||
  ((u == 0 && (bs == [true, true, true, false, true] && vs == [2, 1, 5, 4, 6, 3])) ||
  (u == 6 && (bs == [true, true, true, false, true] && vs == [4, 5, 1, 2, 0, 3]))))

def exc7 : Bool :=
  allB 1 [] fun bs => allV 7 2 [] fun vs => allLt 7 fun u =>
    (u == 0 || stageA (acc7 u) 7 2 1 true 1 u 3 1 bs vs) &&
      (u == 6 || stageA (acc7 u) 7 2 1 true (-1) u 3 1 bs vs)

theorem exc7_ok : exc7 = true := by decide +kernel

theorem adj7_eq {adj : Fin (5 + 2 - 1) → Bool} {B : List Bool} {M : Fin (7 - 1) → Bool}
    (hl : B.length = 5) (h : ∀ i < B.length, B.getD i false = maskOf adj i)
    (hy : maskOf adj 5 = true)
    (hM : ∀ i : Fin (7 - 1), M i = if i.1 < 5 then B.getD i.1 false else true) : adj = M := by
  funext i
  have h1 := maskOf_apply adj (show i.1 < 5 + 2 - 1 from i.2)
  rw [hM i]
  split_ifs with hi
  · rw [h i.1 (by omega), h1]
  · exact h1.symm.trans ((congrArg (maskOf adj) (show i.1 = 5 by omega)).trans hy)

theorem pat7_vals {pat : Equiv.Perm (Fin (5 + 2))} {V : List ℕ} {u : ℕ} (hl : V.length = 6)
    (h : ∀ i < V.length, V.getD i 0 = letter pat i) (hu : letter pat (5 + 1) = u) (i : Fin 7) :
    (pat i).1 = (V ++ [u]).getD i.1 0 := by
  have e : (pat i).1 = letter pat i.1 := (letter_eq pat i.2).symm
  rw [e]
  rcases Nat.lt_or_ge i.1 6 with hi | hi
  · rw [List.getD_append _ _ _ _ (by omega), h i.1 (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), hl, show i.1 = 5 + 1 by omega, hu]
    rfl

theorem case7 (pat : Equiv.Perm (Fin (5 + 2))) (adj : Fin (5 + 2 - 1) → Bool)
    (h4 : ¬ (maskOf adj (5 - 2) = true ∧ maskOf adj (5 - 1) = true))
    (hz : zc (maskOf adj) 5 = 1) (hy : maskOf adj 5 = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (5 + 2 + 2)) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  obtain ⟨hlt, hinj⟩ := letter_facts (by norm_num : 2 ≤ 5) pat
  obtain ⟨bs, h1, h2, h3⟩ := allB_apply (m := maskOf adj) 1 [] exc7_ok (by simp)
  obtain ⟨vs, h5, h6, h7⟩ := allV_apply hlt hinj 2 [] (by simp) h1 (by simp)
  rw [List.length_nil, zero_add] at h2 h6
  have h8 := allLt_apply h5 (letter pat (5 + 1)) (hlt _ (by norm_num))
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h8
  have hs := fun e he => stageA_true (acc := acc7 (letter pat (5 + 1))) (e := e)
    (u := letter pat (5 + 1)) (by norm_num : 2 ≤ 5) (by norm_num : 1 ≤ 2) pat adj h4 hhom
    (fun _ => rfl) he 3 1 bs vs rfl h2 h3 h6 h7
  rw [hz, hy] at hs
  have hu := hlt (5 + 1) (by norm_num)
  have hu' := hlt 5 (by norm_num)
  have hne : letter pat (5 + 1) ≠ letter pat 5 := fun h => by
    have := hinj _ (by norm_num) _ (by norm_num) h
    omega
  have key : ∃ bs' vs', acc7 (letter pat (5 + 1)) bs' vs' = true ∧
      (∀ i < bs'.length, bs'.getD i false = maskOf adj i) ∧
        ∀ i < vs'.length, vs'.getD i 0 = letter pat i := by
    by_cases hlast : letter pat (5 + 1) < letter pat 5
    · rw [sg_pos hlast] at hs
      rcases h8.2 with h | h
      · omega
      · exact hs (-1) (fun p D bs vs h => h) h
    · rw [sg_neg hlast] at hs
      rcases h8.1 with h | h
      · omega
      · exact hs 1 (fun p D bs vs h => h) h
  obtain ⟨B, V, ha, hB, hV⟩ := key
  unfold acc7 at ha
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
  rcases ha with ⟨hu, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
  · obtain rfl := adj7_eq (M := mask7a) rfl hB hy (by decide)
    exact except7_a pat (pat7_vals rfl hV hu) hhom
  · obtain rfl := adj7_eq (M := mask7a) rfl hB hy (by decide)
    exact except7_b pat (pat7_vals rfl hV hu) hhom
  · obtain rfl := adj7_eq (M := mask7b) rfl hB hy (by decide)
    exact except7_c pat (pat7_vals rfl hV hu) hhom
  · obtain rfl := adj7_eq (M := mask7b) rfl hB hy (by decide)
    exact except7_d pat (pat7_vals rfl hV hu) hhom

end LehmerHomomesy
