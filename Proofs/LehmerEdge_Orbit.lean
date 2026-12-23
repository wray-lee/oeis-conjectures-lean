import Proofs.LehmerChar_Except
import Mathlib.Data.List.GetD

/-!
Orbit sums of a pattern count from an explicit list of admissible position
tuples.
-/

namespace LehmerHomomesy

open Finset LehmerCharExcept

/-- Strictly increasing lists. -/
def incr : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true

theorem incr_iff : ∀ l : List ℕ,
    incr l = true ↔ ∀ i, i + 1 < l.length → l.getD i 0 < l.getD (i + 1) 0
  | [] => by simp [incr]
  | [a] => by simp [incr]
  | a :: b :: l => by
    rw [incr, Bool.and_eq_true, incr_iff (b :: l)]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ i => exact h2 i (by simpa using hi)
    · intro h
      exact ⟨Nat.ble_eq_true_of_le (h 0 (by simp)), fun i hi => h (i + 1) (by simpa using hi)⟩

/-- The values of `p` at the positions `t` are in the order prescribed by `q`. -/
def hit (q p t : List ℕ) : Bool := incr (q.map fun j => p.getD (t.getD j 0) 0)

def cnt (T : List (List ℕ)) (q p : List ℕ) : ℕ := (T.filter (hit q p)).length

/-- `T` lists the admissible position tuples. -/
def Places (n k : ℕ) (adj : Fin (k - 1) → Bool) (T : List (List ℕ)) : Prop :=
  ∀ t, t ∈ T ↔ ∃ idx : Fin k → Fin n, (StrictMono idx ∧ ∀ i : Fin (k - 1), adj i = true →
    (idx ⟨i.1 + 1, by omega⟩).1 = (idx ⟨i.1, by omega⟩).1 + 1) ∧
      List.ofFn (fun i => (idx i).1) = t

theorem hit_iff {n k : ℕ} (pat : Equiv.Perm (Fin (k + 1))) (q : List ℕ) (hl : q.length = k + 1)
    (hq : ∀ j : Fin (k + 1), q.getD j.1 0 = (pat.symm j).1) (σ : Equiv.Perm (Fin n))
    (idx : Fin (k + 1) → Fin n) :
    hit q (permList σ) (List.ofFn fun i => (idx i).1) = true ↔
      ∀ a b, σ (idx a) < σ (idx b) ↔ pat a < pat b := by
  have hx : ∀ j : ℕ, ∀ hj : j < k + 1, (q.map fun j => (permList σ).getD
      ((List.ofFn fun i => (idx i).1).getD j 0) 0).getD j 0 =
        (σ (idx (pat.symm ⟨j, hj⟩))).1 := by
    intro j hj
    have e : ∀ i : Fin (k + 1), (List.ofFn fun i => (idx i).1).getD i.1 0 = (idx i).1 := by
      intro i
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
      ← List.getD_eq_getElem q 0 (by omega), hq ⟨j, hj⟩, e]
    exact getAt_permList σ _ (idx _).2
  unfold hit
  rw [incr_iff, List.length_map, hl]
  constructor
  · intro h
    have hm : StrictMono fun j : Fin (k + 1) => σ (idx (pat.symm j)) := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      have := h i.1 (by omega)
      rw [hx _ (by omega), hx _ (by omega)] at this
      exact this
    intro a b
    have := hm.lt_iff_lt (a := pat a) (b := pat b)
    simpa using this
  · intro h i hi
    rw [hx _ (by omega), hx _ hi]
    refine (h _ _).2 ?_
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Nat.lt_succ_self i

theorem occGen_eq_cnt {n k : ℕ} (pat : Equiv.Perm (Fin (k + 1))) (adj : Fin (k + 1 - 1) → Bool)
    {T : List (List ℕ)} (hT : Places n (k + 1) adj T) (hnd : T.Nodup) (q : List ℕ)
    (hl : q.length = k + 1) (hq : ∀ j : Fin (k + 1), q.getD j.1 0 = (pat.symm j).1)
    (σ : Equiv.Perm (Fin n)) : occGen pat adj σ = cnt T q (permList σ) := by
  unfold occGen cnt
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  refine card_bij (fun idx _ => List.ofFn fun i => (idx i).1) ?_ ?_ ?_
  · intro idx h
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 h).2
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨(hT _).2 ⟨idx, ⟨h1, h2⟩, rfl⟩, (hit_iff pat q hl hq σ idx).2 h3⟩
  · intro a _ b _ h
    funext i
    exact Fin.ext (congrFun (List.ofFn_injective h) i)
  · intro t h
    rw [List.mem_toFinset, List.mem_filter] at h
    obtain ⟨idx, h1, rfl⟩ := (hT _).1 h.1
    exact ⟨idx, mem_filter.2 ⟨mem_univ _, h1.1, h1.2, (hit_iff pat q hl hq σ idx).1 h.2⟩, rfl⟩

/-- Different orbit sums at the zero code and at a code with a single `1`. -/
theorem not_homomesic_of_cnt {n k P s₁ s₂ c : ℕ} (hc : c + 1 < n) (hP : orbitPeriod n = P)
    (pat : Equiv.Perm (Fin (k + 1))) (adj : Fin (k + 1 - 1) → Bool)
    {T : List (List ℕ)} (hT : Places n (k + 1) adj T) (hnd : T.Nodup) (q : List ℕ)
    (hl : q.length = k + 1) (hq : ∀ j : Fin (k + 1), q.getD j.1 0 = (pat.symm j).1)
    (h1 : WitnessData.sumScalarOverOrbit (cnt T q) (WitnessData.orbitPerms n P (zeroCode n)) = s₁)
    (h2 : WitnessData.sumScalarOverOrbit (cnt T q) (WitnessData.orbitPerms n P (unitCode n c)) = s₂)
    (hne : s₁ ≠ s₂) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  intro hf
  have heq := (isHomomesicZ_iff_sum_eq _).mp hf ((lehmerEquiv n).symm (codeZero n))
    ((lehmerEquiv n).symm (codeUnit n c hc))
  have hg := orbit_scalar_sum hP (cnt T q) (fun σ => (occGen pat adj σ : ℤ))
    fun σ => by rw [occGen_eq_cnt pat adj hT hnd q hl hq σ]
  have hg₁ := hg (codeZero n)
  have hg₂ := hg (codeUnit n c hc)
  rw [codeList_codeZero, h1, sum_orbitFinset_eq_sum_range] at hg₁
  rw [codeList_codeUnit, h2, sum_orbitFinset_eq_sum_range] at hg₂
  exact hne (Nat.cast_injective (hg₁.symm.trans (heq.trans hg₂)))

/-- The inverse of a permutation from its values. -/
theorem symm_vals {k : ℕ} (pat : Equiv.Perm (Fin k)) (V q : List ℕ)
    (h : ∀ i : Fin k, (pat i).1 = V.getD i.1 0)
    (hd : ∀ i j : Fin k, j.1 = V.getD i.1 0 → q.getD j.1 0 = i.1) (j : Fin k) :
    q.getD j.1 0 = (pat.symm j).1 := by
  refine hd _ _ ?_
  have h1 := h (pat.symm j)
  rwa [Equiv.apply_symm_apply] at h1

end LehmerHomomesy
