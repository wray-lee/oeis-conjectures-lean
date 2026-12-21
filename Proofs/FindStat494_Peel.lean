import Proofs.FindStat494_Defs
import Proofs.FindStat494_Telescope
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Rev
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
8-pattern two-sided weighted permutation sums, one-step peeling, vertex reversal,
and the exact double-peel reduction from `Fin 30` to `Fin 6` in `ZMod 31`.

For `M ≥ 6`, a front pattern `pat : Pat` controls the presence of the three spine
edges `(0, 1), (0, 2), (1, 2)`, and a tail pattern `tailPat : Pat` controls the
presence of the three tail edges `(M - 2, M - 1), (M - 3, M - 1), (M - 3, M - 2)`.
Because `M ≥ 6`, front and tail edges are disjoint, and peeling vertex `0` leaves
`tailPat` and all exponents on vertices `≥ 3` untouched.
-/

namespace FindStat494

/-- Presence bits `(p01, p02, p12)` for the three boundary edges at one end. -/
abbrev Pat := Bool × Bool × Bool

/-- All three boundary edges present. -/
def allPat : Pat := (true, true, true)

/-- Front pattern after peeling vertex `0`: `(0, 1)` inherits old `(1, 2)`,
while `(0, 2)` and `(1, 2)` inherit old `(1, 3)` and `(2, 3)` (both present). -/
def basePat (p : Pat) : Pat := (p.2.2, true, true)

/-- Presence bit of edge `(0, j + 1)` for `j : Fin 3` (`(0, 3)` is always present). -/
def edge0Bit (p : Pat) (j : Fin 3) : Bool :=
  match j with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => true

/-- Toggle the spine edge between distinct `u, v : Fin 3` in `p`. -/
def toggleEdge (p : Pat) (u v : Fin 3) : Pat :=
  let a := min u.val v.val
  let b := max u.val v.val
  if a = 0 ∧ b = 1 then (!p.1, p.2.1, p.2.2)
  else if a = 0 ∧ b = 2 then (p.1, !p.2.1, p.2.2)
  else (p.1, p.2.1, !p.2.2)

/-- The boundary pattern for `j : Fin 3`: start from `basePat p` and toggle edge
`(j, h)` for every `h ≠ j` with `edge0Bit p h = true`. -/
def boundaryPat (p : Pat) (j : Fin 3) : Pat :=
  let p0 := if edge0Bit p 0 ∧ (0 : Fin 3) ≠ j then toggleEdge (basePat p) j 0 else basePat p
  let p1 := if edge0Bit p 1 ∧ (1 : Fin 3) ≠ j then toggleEdge p0 j 1 else p0
  if edge0Bit p 2 ∧ (2 : Fin 3) ≠ j then toggleEdge p1 j 2 else p1

/-- Sign factor `(-1)^{#{h < j : edge0Bit p h = true}}` pulled out of the boundary
edge toggles for `j : Fin 3`. -/
def boundarySign (p : Pat) (j : Fin 3) : ZMod 31 :=
  (if edge0Bit p 0 ∧ (0 : ℕ) < j.val then (-1 : ZMod 31) else 1)
    * (if edge0Bit p 1 ∧ (1 : ℕ) < j.val then (-1 : ZMod 31) else 1)

/-- The active boundary set `{j : Fin 3 | edge0Bit p j = true}`. -/
def activeSet (p : Pat) : Finset (Fin 3) :=
  Finset.univ.filter fun j => edge0Bit p j = true

/-- All edges `(i, j)` of `G_3` on `Fin M`: `i < j ≤ i + 3`. -/
def graphEdges (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ p.2.1 ≤ p.1.1 + 3

theorem mem_graphEdges {M : ℕ} {p : Fin M × Fin M} :
    p ∈ graphEdges M ↔ p.1.1 < p.2.1 ∧ p.2.1 ≤ p.1.1 + 3 := by
  simp [graphEdges]

/-- Presence predicate of edge `(i, j)` in `G_3(M)` under front pattern `pat`
and tail pattern `tailPat`. -/
def edgePresent (M : ℕ) (pat tailPat : Pat) (i j : ℕ) : Bool :=
  if i = 0 ∧ j = 1 then pat.1
  else if i = 0 ∧ j = 2 then pat.2.1
  else if i = 1 ∧ j = 2 then pat.2.2
  else if i + 2 = M ∧ j + 1 = M then tailPat.1
  else if i + 3 = M ∧ j + 1 = M then tailPat.2.1
  else if i + 3 = M ∧ j + 2 = M then tailPat.2.2
  else true

theorem edgePresent_allPat (M i j : ℕ) :
    edgePresent M allPat allPat i j = true := by
  unfold edgePresent allPat
  split_ifs <;> rfl

theorem edgePresent_succ (N : ℕ) (pat tailPat : Pat) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) :
    edgePresent (N + 7) pat tailPat i j
      = edgePresent (N + 6) (basePat pat) tailPat (i - 1) (j - 1) := by
  unfold edgePresent basePat
  split_ifs <;> first | rfl | omega

/-- Inversion sign of edge `p = (i, j)` in vertex listing `τ` (where `τ.symm v`
is the rank of vertex `v`). -/
def edgeSign {M : ℕ} (τ : Equiv.Perm (Fin M)) (p : Fin M × Fin M) : ZMod 31 :=
  if τ.symm p.2 < τ.symm p.1 then -1 else 1

theorem edgeSign_mul_self {M : ℕ} (τ : Equiv.Perm (Fin M)) (p : Fin M × Fin M) :
    edgeSign τ p * edgeSign τ p = 1 := by
  unfold edgeSign
  split_ifs <;> norm_num

theorem edgeSign_eq_neg_one_or_one {M : ℕ} (τ : Equiv.Perm (Fin M)) (p : Fin M × Fin M) :
    edgeSign τ p = -1 ∨ edgeSign τ p = 1 := by
  unfold edgeSign
  split_ifs <;> simp

/-- Two-sided pattern sign of listing `τ : Perm (Fin M)`. -/
def signP2 {M : ℕ} (τ : Equiv.Perm (Fin M)) (pat tailPat : Pat) : ZMod 31 :=
  ∏ p ∈ graphEdges M,
    if edgePresent M pat tailPat p.1.1 p.2.1 then edgeSign τ p else 1

/-- Pattern-weighted permutation sum on `Fin M` with vertex exponents `e`. -/
def weightedSum2 {M : ℕ} (e : Fin M → ℕ) (pat tailPat : Pat) : ZMod 31 :=
  ∑ τ : Equiv.Perm (Fin M),
    signP2 τ pat tailPat * simplexVal (List.ofFn fun k => e (τ k))

/-- Connection between `signP2 τ allPat allPat` and `invLe3 τ.symm`. -/
theorem signP2_allPat {M : ℕ} (τ : Equiv.Perm (Fin M)) :
    signP2 τ allPat allPat = (-1 : ZMod 31) ^ invLe3 τ.symm := by
  unfold signP2
  have h1 : (∏ p ∈ graphEdges M,
      if edgePresent M allPat allPat p.1.1 p.2.1 then edgeSign τ p else 1)
      = ∏ p ∈ graphEdges M, edgeSign τ p := by
    apply Finset.prod_congr rfl
    intro p _
    rw [edgePresent_allPat, if_pos rfl]
  rw [h1]
  unfold edgeSign
  rw [← Finset.prod_filter_mul_prod_filter_not (graphEdges M)
    (fun p => τ.symm p.2 < τ.symm p.1)]
  have hneg : (∏ p ∈ (graphEdges M).filter (fun p => τ.symm p.2 < τ.symm p.1),
      if τ.symm p.2 < τ.symm p.1 then (-1 : ZMod 31) else 1)
      = (-1 : ZMod 31) ^ ((graphEdges M).filter (fun p => τ.symm p.2 < τ.symm p.1)).card := by
    rw [← Finset.prod_const (-1 : ZMod 31)]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [if_pos hp.2]
  have hpos : (∏ p ∈ (graphEdges M).filter (fun p => ¬ τ.symm p.2 < τ.symm p.1),
      if τ.symm p.2 < τ.symm p.1 then (-1 : ZMod 31) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [if_neg hp.2]
  rw [hneg, hpos, mul_one]
  congr 1
  unfold invLe3 graphEdges
  rw [Finset.filter_filter]
  congr 1
  ext p
  simp only [and_assoc]

/-- At zero exponents and `allPat`, `weightedSum2 * Nat.factorial M = altSum M` in `ZMod 31`
for `M ≤ 30`. -/
theorem weightedSum2_zero_mul_factorial {M : ℕ} (hM : M ≤ 30) :
    weightedSum2 (M := M) (fun _ => 0) allPat allPat * ((Nat.factorial M : ℕ) : ZMod 31)
      = ((altSum M : ℤ) : ZMod 31) := by
  unfold weightedSum2
  have hsimp : simplexVal (List.ofFn fun _ : Fin M => (0 : ℕ))
      = simplexVal (List.replicate M 0) := by
    rw [List.ofFn_const]
  have h1 : (∑ τ : Equiv.Perm (Fin M),
      signP2 τ allPat allPat * simplexVal (List.ofFn fun _ : Fin M => (0 : ℕ)))
      = (∑ τ : Equiv.Perm (Fin M), (-1 : ZMod 31) ^ invLe3 τ.symm)
        * simplexVal (List.replicate M 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τ _
    rw [signP2_allPat, hsimp]
  rw [h1, mul_assoc, simplexVal_replicate_mul_factorial hM, mul_one]
  have hinv : (∑ τ : Equiv.Perm (Fin M), (-1 : ZMod 31) ^ invLe3 τ.symm)
      = ∑ σ : Equiv.Perm (Fin M), (-1 : ZMod 31) ^ invLe3 σ :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin M))) (fun σ => (-1 : ZMod 31) ^ invLe3 σ)
  rw [hinv]
  unfold altSum
  push_cast
  rfl

/-- Bijection inserting value `0` at rank `k0` into listing `ρ` on `Fin (N + 6)`. -/
noncomputable def uninsertEquiv (N : ℕ) :
    (Fin (N + 7) × Equiv.Perm (Fin (N + 6))) ≃ Equiv.Perm (Fin (N + 7)) :=
  (Equiv.prodCongr (Equiv.refl (Fin (N + 7))) (Equiv.inv (Equiv.Perm (Fin (N + 6))))).trans
    (Equiv.Perm.decomposeFin'.symm.trans (Equiv.inv (Equiv.Perm (Fin (N + 7)))))

noncomputable def uninsert (N : ℕ) (k0 : Fin (N + 7)) (ρ : Equiv.Perm (Fin (N + 6))) :
    Equiv.Perm (Fin (N + 7)) :=
  uninsertEquiv N ⟨k0, ρ⟩

theorem uninsert_symm (N : ℕ) (k0 : Fin (N + 7)) (ρ : Equiv.Perm (Fin (N + 6))) :
    (uninsert N k0 ρ).symm = Equiv.Perm.decomposeFin'Symm k0 ρ.symm := by
  ext x
  simp [uninsert, uninsertEquiv, Equiv.Perm.inv_def, Equiv.Perm.decomposeFin'_symm]

theorem uninsert_symm_zero (N : ℕ) (k0 : Fin (N + 7)) (ρ : Equiv.Perm (Fin (N + 6))) :
    (uninsert N k0 ρ).symm 0 = k0 := by
  rw [uninsert_symm, Equiv.Perm.decomposeFin'Symm_zero]

theorem uninsert_apply_k0 (N : ℕ) (k0 : Fin (N + 7)) (ρ : Equiv.Perm (Fin (N + 6))) :
    uninsert N k0 ρ k0 = 0 := by
  have h := uninsert_symm_zero N k0 ρ
  calc uninsert N k0 ρ k0 = uninsert N k0 ρ ((uninsert N k0 ρ).symm 0) := by rw [h]
    _ = 0 := Equiv.apply_symm_apply _ _

theorem uninsert_symm_succ (N : ℕ) (k0 : Fin (N + 7)) (ρ : Equiv.Perm (Fin (N + 6)))
    (w : Fin (N + 6)) :
    (uninsert N k0 ρ).symm w.succ = k0.succAbove (ρ.symm w) := by
  rw [uninsert_symm, Equiv.Perm.decomposeFin'Symm_succ]

theorem uninsert_apply_succAbove (N : ℕ) (k0 : Fin (N + 7))
    (ρ : Equiv.Perm (Fin (N + 6))) (j : Fin (N + 6)) :
    uninsert N k0 ρ (k0.succAbove j) = (ρ j).succ := by
  have h : (uninsert N k0 ρ).symm (ρ j).succ = k0.succAbove j := by
    rw [uninsert_symm_succ, Equiv.symm_apply_apply]
  rw [← h, Equiv.apply_symm_apply]

theorem succAbove_lt_self_iff {n : ℕ} (i : Fin (n + 1)) (w : Fin n) :
    (i.succAbove w).val < i.val ↔ w.val < i.val := by
  rcases lt_or_ge (Fin.castSucc w) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt i w h, Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc i w h, Fin.val_succ]
    have hle : i.val ≤ w.val := Fin.le_iff_val_le_val.mp h
    constructor <;> intro _ <;> omega

/-- Restricting exponents after peeling vertex `0`. -/
def restExp {M : ℕ} (e : Fin (M + 1) → ℕ) : Fin M → ℕ :=
  fun v => e v.succ

/-- Increasing the exponent at vertex `v` by `d`. -/
def modExp {M : ℕ} (e : Fin M → ℕ) (v : Fin M) (d : ℕ) : Fin M → ℕ :=
  Function.update e v (e v + d)

theorem ofFn_succAbove {n : ℕ} (f : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    List.ofFn f = (List.ofFn fun j => f (i.succAbove j)).insertIdx i.val (f i) := by
  apply List.ext_getElem
  · have hle : i.val ≤ (List.ofFn fun j => f (i.succAbove j)).length := by
      rw [List.length_ofFn]; omega
    rw [List.length_ofFn, List.length_insertIdx_of_le_length hle, List.length_ofFn]
  · intro t ht1 ht2
    have ht : t < n + 1 := by simpa using ht1
    rw [List.getElem_ofFn]
    rcases lt_trichotomy t i.val with hlt | rfl | hgt
    · rw [List.getElem_insertIdx_of_lt hlt, List.getElem_ofFn]
      congr 1
      have hlt' : Fin.castSucc (⟨t, by omega⟩ : Fin n) < i := by
        simpa [Fin.lt_def] using hlt
      rw [Fin.succAbove_of_castSucc_lt i _ hlt']
      rfl
    · rw [List.getElem_insertIdx_self]
    · have hgt' : i.val < t := hgt
      rw [List.getElem_insertIdx_of_gt hgt', List.getElem_ofFn]
      congr 1
      have hle' : i ≤ Fin.castSucc (⟨t - 1, by omega⟩ : Fin n) := by
        simp [Fin.le_iff_val_le_val]; omega
      rw [Fin.succAbove_of_le_castSucc i _ hle']
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

theorem ofFn_uninsert (N : ℕ) (e : Fin (N + 7) → ℕ) (k0 : Fin (N + 7))
    (ρ : Equiv.Perm (Fin (N + 6))) :
    List.ofFn (fun k => e (uninsert N k0 ρ k))
      = (List.ofFn fun j => restExp e (ρ j)).insertIdx k0.val (e 0) := by
  rw [ofFn_succAbove (fun k => e (uninsert N k0 ρ k)) k0, uninsert_apply_k0]
  congr 1
  congr 1
  funext j
  rw [uninsert_apply_succAbove]
  rfl

/-- Position of vertex `j : Fin 3` in listing `ρ : Perm (Fin (N + 6))`. -/
def bPos {N : ℕ} (ρ : Equiv.Perm (Fin (N + 6))) (j : Fin 3) : ℕ :=
  (ρ.symm ⟨j.val, by have := j.2; omega⟩).val

theorem ofFn_modExp {N : ℕ} (e : Fin (N + 6) → ℕ) (ρ : Equiv.Perm (Fin (N + 6)))
    (j : Fin 3) (d : ℕ) :
    let v : Fin (N + 6) := ⟨j.val, by have := j.2; omega⟩
    let es := List.ofFn fun k => e (ρ k)
    List.ofFn (fun k => modExp e v d (ρ k))
      = es.set (bPos ρ j) (es.get ⟨bPos ρ j, by rw [List.length_ofFn]; exact (ρ.symm v).2⟩ + d) := by
  intro v es
  apply List.ext_getElem
  · simp [es]
  · intro t ht1 ht2
    have ht1' : t < N + 6 := by rw [List.length_ofFn] at ht1; exact ht1
    rw [List.getElem_ofFn]
    by_cases ht : t = bPos ρ j
    · subst ht
      rw [List.getElem_set_self, List.get_eq_getElem]
      have hρ : ρ ⟨bPos ρ j, (ρ.symm v).2⟩ = v := Equiv.apply_symm_apply ρ v
      have hes : es[bPos ρ j]'(by rw [List.length_ofFn]; exact (ρ.symm v).2) = e v := by
        simp only [es, List.getElem_ofFn, hρ]
      rw [hρ, hes]
      simp [modExp]
    · rw [List.getElem_set_ne (Ne.symm ht), List.getElem_ofFn]
      have hne : ρ ⟨t, ht1'⟩ ≠ v := by
        intro heq
        apply ht
        have hfin : (⟨t, ht1'⟩ : Fin (N + 6)) = ρ.symm v := by
          rw [← heq, Equiv.symm_apply_apply]
        exact congrArg Fin.val hfin
      simp [modExp, hne]

/-- Factorization of `signP2` under `uninsert`. -/
theorem signP2_uninsert (N : ℕ) (k0 : Fin (N + 7)) (ρ : Equiv.Perm (Fin (N + 6)))
    (pat tailPat : Pat) :
    signP2 (uninsert N k0 ρ) pat tailPat
      = (∏ j ∈ activeSet pat,
          if bPos ρ j < k0.val then (-1 : ZMod 31) else 1)
        * signP2 ρ (basePat pat) tailPat := by
  unfold signP2
  rw [← Finset.prod_filter_mul_prod_filter_not (graphEdges (N + 7)) (fun p => p.1.1 = 0)]
  congr 1
  · have hset : (graphEdges (N + 7)).filter (fun p => p.1.1 = 0)
        = {(0, ⟨1, by omega⟩), (0, ⟨2, by omega⟩), (0, ⟨3, by omega⟩)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_graphEdges, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, h0⟩
        have : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
        rcases this with hb | hb | hb
        · exact Or.inl ⟨h0, hb⟩
        · exact Or.inr (Or.inl ⟨h0, hb⟩)
        · exact Or.inr (Or.inr ⟨h0, hb⟩)
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨by omega, by omega⟩, ha⟩
    rw [hset]
    have hne12 : ((0 : Fin (N + 7)), (⟨1, by omega⟩ : Fin (N + 7)))
        ∉ ({(0, ⟨2, by omega⟩), (0, ⟨3, by omega⟩)} : Finset _) := by simp
    have hne23 : ((0 : Fin (N + 7)), (⟨2, by omega⟩ : Fin (N + 7)))
        ∉ ({(0, ⟨3, by omega⟩)} : Finset _) := by simp
    rw [Finset.prod_insert hne12, Finset.prod_insert hne23, Finset.prod_singleton]
    have hfc : ∀ (j : Fin 3),
        edgeSign (uninsert N k0 ρ) (0, ⟨j.val + 1, by have := j.2; omega⟩)
          = if bPos ρ j < k0.val then (-1 : ZMod 31) else 1 := by
      intro j
      unfold edgeSign bPos
      have hsucc : (⟨j.val + 1, by have := j.2; omega⟩ : Fin (N + 7))
          = Fin.succ ⟨j.val, by have := j.2; omega⟩ := rfl
      rw [hsucc, uninsert_symm_zero, uninsert_symm_succ]
      change (if (k0.succAbove (ρ.symm ⟨j.val, _⟩)).val < k0.val then (-1 : ZMod 31) else 1)
        = if (ρ.symm ⟨j.val, _⟩).val < k0.val then (-1 : ZMod 31) else 1
      simp only [succAbove_lt_self_iff]
    have hp0 : edgePresent (N + 7) pat tailPat ((0 : Fin (N + 7)), (⟨1, by omega⟩ : Fin (N + 7))).1.1
        ((0 : Fin (N + 7)), (⟨1, by omega⟩ : Fin (N + 7))).2.1 = pat.1 := by
      unfold edgePresent; simp
    have hp1 : edgePresent (N + 7) pat tailPat ((0 : Fin (N + 7)), (⟨2, by omega⟩ : Fin (N + 7))).1.1
        ((0 : Fin (N + 7)), (⟨2, by omega⟩ : Fin (N + 7))).2.1 = pat.2.1 := by
      unfold edgePresent; simp
    have hp2 : edgePresent (N + 7) pat tailPat ((0 : Fin (N + 7)), (⟨3, by omega⟩ : Fin (N + 7))).1.1
        ((0 : Fin (N + 7)), (⟨3, by omega⟩ : Fin (N + 7))).2.1 = true := by
      unfold edgePresent; simp
    have hf0 : edgeSign (uninsert N k0 ρ) (0, ⟨1, by omega⟩)
        = if bPos ρ 0 < k0.val then (-1 : ZMod 31) else 1 := hfc 0
    have hf1 : edgeSign (uninsert N k0 ρ) (0, ⟨2, by omega⟩)
        = if bPos ρ 1 < k0.val then (-1 : ZMod 31) else 1 := hfc 1
    have hf2 : edgeSign (uninsert N k0 ρ) (0, ⟨3, by omega⟩)
        = if bPos ρ 2 < k0.val then (-1 : ZMod 31) else 1 := hfc 2
    simp only [hp0, hp1, hp2, hf0, hf1, hf2, ite_true]
    have hact : (∏ j ∈ activeSet pat, if bPos ρ j < k0.val then (-1 : ZMod 31) else 1)
        = ∏ j : Fin 3, if edge0Bit pat j = true
            then (if bPos ρ j < k0.val then (-1 : ZMod 31) else 1) else 1 := by
      unfold activeSet
      rw [Finset.prod_filter]
    rw [hact, Fin.prod_univ_three]
    simp only [edge0Bit, ite_true]
    ring
  · refine Finset.prod_bij (fun p hp =>
        (p.1.pred (by
            simp only [Finset.mem_filter, mem_graphEdges] at hp
            exact Fin.ne_of_val_ne hp.2),
         p.2.pred (by
            simp only [Finset.mem_filter, mem_graphEdges] at hp
            exact Fin.ne_of_val_ne (by change p.2.1 ≠ 0; omega)))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_graphEdges] at hp ⊢
      simp only [Fin.val_pred]
      omega
    · intro p1 hp1 p2 hp2 heq
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_pred] at heq
      simp only [Finset.mem_filter, mem_graphEdges] at hp1 hp2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      simp only [mem_graphEdges] at hq
      refine ⟨(q.1.succ, q.2.succ), ?_, by simp⟩
      simp only [Finset.mem_filter, mem_graphEdges, Fin.val_succ]
      omega
    · intro p hp
      simp only [Finset.mem_filter, mem_graphEdges] at hp
      have hp1 : p.1 ≠ 0 := Fin.ne_of_val_ne hp.2
      have hp2 : p.2 ≠ 0 := Fin.ne_of_val_ne (by change p.2.1 ≠ 0; omega)
      have hpres : edgePresent (N + 7) pat tailPat p.1.1 p.2.1
          = edgePresent (N + 6) (basePat pat) tailPat (p.1.pred hp1).1 (p.2.pred hp2).1 := by
        simpa [Fin.val_pred] using edgePresent_succ N pat tailPat (by omega) hp.1.1
      rw [hpres]
      congr 1
      unfold edgeSign
      have h1 : (uninsert N k0 ρ).symm p.1 = k0.succAbove (ρ.symm (p.1.pred hp1)) := by
        conv_lhs => rw [← Fin.succ_pred p.1 hp1]
        exact uninsert_symm_succ N k0 ρ (p.1.pred hp1)
      have h2 : (uninsert N k0 ρ).symm p.2 = k0.succAbove (ρ.symm (p.2.pred hp2)) := by
        conv_lhs => rw [← Fin.succ_pred p.2 hp2]
        exact uninsert_symm_succ N k0 ρ (p.2.pred hp2)
      rw [h1, h2]
      simp only [(Fin.strictMono_succAbove k0).lt_iff_lt]

/-- Pointwise boundary toggle identity for `signP2`. -/
theorem signP2_boundary (N : ℕ) (ρ : Equiv.Perm (Fin (N + 6)))
    (pat tailPat : Pat) (j : Fin 3) (hj : j ∈ activeSet pat) :
    signP2 ρ (basePat pat) tailPat
        * (∏ h ∈ activeSet pat,
            if bPos ρ h < bPos ρ j then (-1 : ZMod 31) else 1)
      = boundarySign pat j * signP2 ρ (boundaryPat pat j) tailPat := by
  have hsplit : ∀ p : Pat,
      signP2 ρ p tailPat
        = (∏ e ∈ ({(⟨0, by omega⟩, ⟨1, by omega⟩),
                    (⟨0, by omega⟩, ⟨2, by omega⟩),
                    (⟨1, by omega⟩, ⟨2, by omega⟩)} : Finset (Fin (N + 6) × Fin (N + 6))),
              if edgePresent (N + 6) p tailPat e.1.1 e.2.1 then edgeSign ρ e else 1)
          * (∏ e ∈ (graphEdges (N + 6)).filter (fun e => ¬ (e.1.1 ≤ 1 ∧ e.2.1 ≤ 2)),
              if edgePresent (N + 6) p tailPat e.1.1 e.2.1 then edgeSign ρ e else 1) := by
    intro p
    unfold signP2
    rw [← Finset.prod_filter_mul_prod_filter_not (graphEdges (N + 6))
      (fun e => e.1.1 ≤ 1 ∧ e.2.1 ≤ 2)]
    congr 1
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_graphEdges, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, ha, hb⟩
      have : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) := by omega
      rcases this with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hsplit (basePat pat), hsplit (boundaryPat pat j)]
  have hnon : (∏ e ∈ (graphEdges (N + 6)).filter (fun e => ¬ (e.1.1 ≤ 1 ∧ e.2.1 ≤ 2)),
      if edgePresent (N + 6) (basePat pat) tailPat e.1.1 e.2.1 then edgeSign ρ e else 1)
      = (∏ e ∈ (graphEdges (N + 6)).filter (fun e => ¬ (e.1.1 ≤ 1 ∧ e.2.1 ≤ 2)),
      if edgePresent (N + 6) (boundaryPat pat j) tailPat e.1.1 e.2.1 then edgeSign ρ e else 1) := by
    apply Finset.prod_congr rfl
    intro e he
    simp only [Finset.mem_filter, mem_graphEdges] at he
    unfold edgePresent
    have h01 : ¬ (e.1.1 = 0 ∧ e.2.1 = 1) := by omega
    have h02 : ¬ (e.1.1 = 0 ∧ e.2.1 = 2) := by omega
    have h12 : ¬ (e.1.1 = 1 ∧ e.2.1 = 2) := by omega
    simp only [if_neg h01, if_neg h02, if_neg h12]
  rw [hnon]
  let S3 : Finset (Fin (N + 6) × Fin (N + 6)) :=
    {(⟨0, by omega⟩, ⟨1, by omega⟩),
     (⟨0, by omega⟩, ⟨2, by omega⟩),
     (⟨1, by omega⟩, ⟨2, by omega⟩)}
  set Pbase : ZMod 31 := ∏ e ∈ S3,
      if edgePresent (N + 6) (basePat pat) tailPat e.1.1 e.2.1 then edgeSign ρ e else 1
  set Pbnd : ZMod 31 := ∏ e ∈ S3,
      if edgePresent (N + 6) (boundaryPat pat j) tailPat e.1.1 e.2.1 then edgeSign ρ e else 1
  set Prest : ZMod 31 := ∏ e ∈ (graphEdges (N + 6)).filter (fun e => ¬ (e.1.1 ≤ 1 ∧ e.2.1 ≤ 2)),
      if edgePresent (N + 6) (boundaryPat pat j) tailPat e.1.1 e.2.1 then edgeSign ρ e else 1
  set Pact : ZMod 31 := ∏ h ∈ activeSet pat, if bPos ρ h < bPos ρ j then (-1 : ZMod 31) else 1
  suffices hspine : Pbase * Pact = boundarySign pat j * Pbnd by
    calc (Pbase * Prest) * Pact = (Pbase * Pact) * Prest := by ring
      _ = (boundarySign pat j * Pbnd) * Prest := by rw [hspine]
      _ = boundarySign pat j * (Pbnd * Prest) := by ring
  dsimp only [Pbase, Pbnd, Pact, S3]
  have hne1 : ((⟨0, by omega⟩ : Fin (N + 6)), (⟨1, by omega⟩ : Fin (N + 6)))
      ∉ ({(⟨0, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)} : Finset _) := by simp
  have hne2 : ((⟨0, by omega⟩ : Fin (N + 6)), (⟨2, by omega⟩ : Fin (N + 6)))
      ∉ ({(⟨1, by omega⟩, ⟨2, by omega⟩)} : Finset _) := by simp
  rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton,
      Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton]
  have hep01 : ∀ p : Pat, edgePresent (N + 6) p tailPat 0 1 = p.1 := fun _ => by unfold edgePresent; simp
  have hep02 : ∀ p : Pat, edgePresent (N + 6) p tailPat 0 2 = p.2.1 := fun _ => by unfold edgePresent; simp
  have hep12 : ∀ p : Pat, edgePresent (N + 6) p tailPat 1 2 = p.2.2 := fun _ => by unfold edgePresent; simp
  simp only [hep01, hep02, hep12]
  have hact : (∏ h ∈ activeSet pat, if bPos ρ h < bPos ρ j then (-1 : ZMod 31) else 1)
      = ∏ h : Fin 3, if edge0Bit pat h = true
          then (if bPos ρ h < bPos ρ j then (-1 : ZMod 31) else 1) else 1 := by
    unfold activeSet; rw [Finset.prod_filter]
  rw [hact, Fin.prod_univ_three]
  set f01 := edgeSign ρ (⟨0, by omega⟩, ⟨1, by omega⟩)
  set f02 := edgeSign ρ (⟨0, by omega⟩, ⟨2, by omega⟩)
  set f12 := edgeSign ρ (⟨1, by omega⟩, ⟨2, by omega⟩)
  have hf01 : f01 = -1 ∨ f01 = 1 := edgeSign_eq_neg_one_or_one ρ (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hf02 : f02 = -1 ∨ f02 = 1 := edgeSign_eq_neg_one_or_one ρ (⟨0, by omega⟩, ⟨2, by omega⟩)
  have hf12 : f12 = -1 ∨ f12 = 1 := edgeSign_eq_neg_one_or_one ρ (⟨1, by omega⟩, ⟨2, by omega⟩)
  have ht_lt : ∀ (u v : Fin 3), u.val < v.val →
      (if bPos ρ u < bPos ρ v then (-1 : ZMod 31) else 1)
        = - edgeSign ρ (⟨u.val, by have := u.2; omega⟩, ⟨v.val, by have := v.2; omega⟩) := by
    intro u v huv
    unfold bPos edgeSign
    dsimp only
    have hne : ρ.symm ⟨u.val, by have := u.2; omega⟩ ≠ ρ.symm ⟨v.val, by have := v.2; omega⟩ := by
      intro heq
      have := ρ.symm.injective heq
      simp only [Fin.ext_iff] at this
      omega
    have hne' : (ρ.symm ⟨u.val, by have := u.2; omega⟩).val
        ≠ (ρ.symm ⟨v.val, by have := v.2; omega⟩).val := fun h => hne (Fin.ext h)
    by_cases hlt : (ρ.symm ⟨u.val, by have := u.2; omega⟩).val
        < (ρ.symm ⟨v.val, by have := v.2; omega⟩).val
    · have hnot : ¬ (ρ.symm ⟨v.val, by have := v.2; omega⟩) < (ρ.symm ⟨u.val, by have := u.2; omega⟩) := by
        show ¬ (ρ.symm _).val < (ρ.symm _).val; omega
      simp only [hlt, hnot, ite_true, ite_false]
    · have hgt : (ρ.symm ⟨v.val, by have := v.2; omega⟩) < (ρ.symm ⟨u.val, by have := u.2; omega⟩) := by
        show (ρ.symm _).val < (ρ.symm _).val; omega
      simp only [hlt, hgt, ite_true, ite_false]; norm_num
  have ht_gt : ∀ (u v : Fin 3), u.val < v.val →
      (if bPos ρ v < bPos ρ u then (-1 : ZMod 31) else 1)
        = edgeSign ρ (⟨u.val, by have := u.2; omega⟩, ⟨v.val, by have := v.2; omega⟩) := by
    intro u v _
    rfl
  have h01_lt : (if bPos ρ 0 < bPos ρ 1 then (-1 : ZMod 31) else 1) = -f01 := ht_lt 0 1 (by decide)
  have h02_lt : (if bPos ρ 0 < bPos ρ 2 then (-1 : ZMod 31) else 1) = -f02 := ht_lt 0 2 (by decide)
  have h12_lt : (if bPos ρ 1 < bPos ρ 2 then (-1 : ZMod 31) else 1) = -f12 := ht_lt 1 2 (by decide)
  have h10_gt : (if bPos ρ 1 < bPos ρ 0 then (-1 : ZMod 31) else 1) = f01 := ht_gt 0 1 (by decide)
  have h20_gt : (if bPos ρ 2 < bPos ρ 0 then (-1 : ZMod 31) else 1) = f02 := ht_gt 0 2 (by decide)
  have h21_gt : (if bPos ρ 2 < bPos ρ 1 then (-1 : ZMod 31) else 1) = f12 := ht_gt 1 2 (by decide)
  have hself : ∀ (u : Fin 3), (if bPos ρ u < bPos ρ u then (-1 : ZMod 31) else 1) = 1 :=
    fun u => by simp [lt_irrefl]
  have hm0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
  have hm1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
  have hm2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
  rcases pat with ⟨p01, p02, p12⟩
  fin_cases j
  · simp only [hm0] at hj ⊢
    rw [activeSet, Finset.mem_filter] at hj
    have hp01 : p01 = true := by simpa [edge0Bit] using hj.2
    subst hp01
    rcases hf01 with hf01 | hf01 <;> rcases hf02 with hf02 | hf02 <;> rcases hf12 with hf12 | hf12 <;>
      cases p02 <;> cases p12 <;>
      simp only [basePat, boundaryPat, boundarySign, edge0Bit, toggleEdge, h10_gt, h20_gt, hself,
        hf01, hf02, hf12] <;> decide
  · simp only [hm1] at hj ⊢
    rw [activeSet, Finset.mem_filter] at hj
    have hp02 : p02 = true := by simpa [edge0Bit] using hj.2
    subst hp02
    rcases hf01 with hf01 | hf01 <;> rcases hf02 with hf02 | hf02 <;> rcases hf12 with hf12 | hf12 <;>
      cases p01 <;> cases p12 <;>
      simp only [basePat, boundaryPat, boundarySign, edge0Bit, toggleEdge, h01_lt, h21_gt, hself,
        hf01, hf02, hf12] <;> decide
  · simp only [hm2]
    rcases hf01 with hf01 | hf01 <;> rcases hf02 with hf02 | hf02 <;> rcases hf12 with hf12 | hf12 <;>
      cases p01 <;> cases p02 <;> cases p12 <;>
      simp only [basePat, boundaryPat, boundarySign, edge0Bit, toggleEdge, h02_lt, h12_lt, hself,
        hf01, hf02, hf12] <;> decide

/-- The one-step peeling identity for `M = N + 7 → N + 6` with arbitrary tail
pattern `tailPat` and arbitrary spectator exponents on vertices `≥ 3`. -/
theorem peel_step2 (N : ℕ) (e : Fin (N + 7) → ℕ) (pat tailPat : Pat)
    (hsum : (∑ v, e v) + (N + 7) ≤ 30) :
    weightedSum2 e pat tailPat
      = ((∑ j ∈ activeSet pat,
            (2 : ZMod 31) * boundarySign pat j
              * weightedSum2 (modExp (restExp e) ⟨j.val, by have := j.2; omega⟩ (e 0 + 1))
                  (boundaryPat pat j) tailPat)
          + (-1 : ZMod 31) ^ (activeSet pat).card
              * weightedSum2 (restExp e) (basePat pat) tailPat)
        * invTab (e 0 + 1) := by
  have ha_le : e 0 + 1 ≤ 30 := by
    have h0 : e 0 ≤ ∑ v, e v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  have hinv_mul : invTab (e 0 + 1) * ((e 0 + 1 : ℕ) : ZMod 31) = 1 :=
    invTab_mul (by omega) ha_le
  suffices hmain : ((e 0 + 1 : ℕ) : ZMod 31) * weightedSum2 e pat tailPat
      = (∑ j ∈ activeSet pat,
            (2 : ZMod 31) * boundarySign pat j
              * weightedSum2 (modExp (restExp e) ⟨j.val, by have := j.2; omega⟩ (e 0 + 1))
                  (boundaryPat pat j) tailPat)
        + (-1 : ZMod 31) ^ (activeSet pat).card
            * weightedSum2 (restExp e) (basePat pat) tailPat by
    calc weightedSum2 e pat tailPat
        = (invTab (e 0 + 1) * ((e 0 + 1 : ℕ) : ZMod 31)) * weightedSum2 e pat tailPat := by
            rw [hinv_mul, one_mul]
      _ = invTab (e 0 + 1) * (((e 0 + 1 : ℕ) : ZMod 31) * weightedSum2 e pat tailPat) := by ring
      _ = invTab (e 0 + 1) * _ := by rw [hmain]
      _ = _ := by ring
  unfold weightedSum2
  rw [← Equiv.sum_comp (uninsertEquiv N), Fintype.sum_prod_type_right, Finset.mul_sum]
  have hinner : ∀ ρ : Equiv.Perm (Fin (N + 6)),
      ((e 0 + 1 : ℕ) : ZMod 31)
          * (∑ k0 : Fin (N + 7),
              signP2 (uninsert N k0 ρ) pat tailPat
                * simplexVal (List.ofFn fun k => e (uninsert N k0 ρ k)))
        = (∑ j ∈ activeSet pat,
            (2 : ZMod 31) * boundarySign pat j
              * (signP2 ρ (boundaryPat pat j) tailPat
                  * simplexVal (List.ofFn fun k =>
                      modExp (restExp e) ⟨j.val, by have := j.2; omega⟩ (e 0 + 1) (ρ k))))
          + (-1 : ZMod 31) ^ (activeSet pat).card
              * (signP2 ρ (basePat pat) tailPat
                  * simplexVal (List.ofFn fun k => restExp e (ρ k))) := by
    intro ρ
    set es := List.ofFn fun k : Fin (N + 6) => restExp e (ρ k)
    have hlen : es.length = N + 6 := List.length_ofFn
    have hsum_es : es.sum = ∑ v : Fin (N + 6), restExp e v := by
      have h1 : es.sum = ∑ k : Fin (N + 6), restExp e (ρ k) := Fin.sum_ofFn _
      rw [h1]
      exact Equiv.sum_comp ρ (restExp e)
    have hrest_sum : (∑ v : Fin (N + 6), restExp e v) + e 0 = ∑ v : Fin (N + 7), e v := by
      symm
      rw [Fin.sum_univ_succ, add_comm]
      rfl
    have hbound : weights es + e 0 + 1 ≤ 30 := by
      unfold weights
      omega
    set Bnat : Finset ℕ := (activeSet pat).image Fin.val
    set posNat : ℕ → ℕ := fun m =>
      if h : m < N + 6 then (ρ.symm ⟨m, h⟩).val else 0
    have hinj : Set.InjOn posNat Bnat := by
      intro x hx y hy hxy
      simp only [Bnat, Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨jx, _, rfl⟩ := hx
      obtain ⟨jy, _, rfl⟩ := hy
      have hxlt : jx.val < N + 6 := by have := jx.2; omega
      have hylt : jy.val < N + 6 := by have := jy.2; omega
      simp only [posNat, dif_pos hxlt, dif_pos hylt] at hxy
      have heq := ρ.symm.injective (Fin.ext hxy)
      exact congrArg (Fin.val : Fin (N + 6) → ℕ) heq
    have hpos_lt : ∀ m ∈ Bnat, posNat m < es.length := by
      intro m hm
      simp only [Bnat, Finset.mem_image] at hm
      obtain ⟨j, _, rfl⟩ := hm
      have hjlt : j.val < N + 6 := by have := j.2; omega
      simp only [posNat, dif_pos hjlt, hlen]
      exact (ρ.symm ⟨j.val, hjlt⟩).2
    have hthresh : ∀ k : ℕ,
        (∏ j ∈ activeSet pat, if bPos ρ j < k then (-1 : ZMod 31) else 1)
          = threshSign Bnat posNat k := by
      intro k
      unfold threshSign
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext h)]
      apply Finset.prod_congr rfl
      intro j _
      have hjlt : j.val < N + 6 := by have := j.2; omega
      simp only [bPos, posNat, dif_pos hjlt]
      rfl
    have hrew : (∑ k0 : Fin (N + 7),
          signP2 (uninsert N k0 ρ) pat tailPat
            * simplexVal (List.ofFn fun k => e (uninsert N k0 ρ k)))
        = signP2 ρ (basePat pat) tailPat
          * (∑ k ∈ Finset.range (es.length + 1),
              threshSign Bnat posNat k * simplexValFrom 0 (es.insertIdx k (e 0))) := by
      rw [Finset.mul_sum, hlen, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k0 _
      rw [signP2_uninsert, ofFn_uninsert, hthresh k0.val]
      unfold simplexVal
      ring
    rw [hrew]
    have htel := telescope_sum (es := es) (a := e 0) (B := Bnat) (pos := posNat)
      hbound hinj hpos_lt
    have hcast : ((e 0 + 1 : ℕ) : ZMod 31) = (e 0 : ZMod 31) + 1 := by push_cast; ring
    calc ((e 0 + 1 : ℕ) : ZMod 31)
          * (signP2 ρ (basePat pat) tailPat
              * ∑ k ∈ Finset.range (es.length + 1),
                  threshSign Bnat posNat k * simplexValFrom 0 (es.insertIdx k (e 0)))
        = signP2 ρ (basePat pat) tailPat
          * (((e 0 : ZMod 31) + 1)
              * ∑ k ∈ Finset.range (es.length + 1),
                  threshSign Bnat posNat k * simplexValFrom 0 (es.insertIdx k (e 0))) := by
            rw [hcast]; ring
      _ = signP2 ρ (basePat pat) tailPat
          * ((∑ m ∈ Bnat, 2 * threshSign Bnat posNat (posNat m) * phiVal 0 es (e 0) (posNat m))
              + (-1 : ZMod 31) ^ Bnat.card * simplexValFrom 0 es) := by rw [htel]
      _ = (∑ j ∈ activeSet pat,
            (2 : ZMod 31) * boundarySign pat j
              * (signP2 ρ (boundaryPat pat j) tailPat
                  * simplexVal (List.ofFn fun k =>
                      modExp (restExp e) ⟨j.val, by have := j.2; omega⟩ (e 0 + 1) (ρ k))))
          + (-1 : ZMod 31) ^ (activeSet pat).card
              * (signP2 ρ (basePat pat) tailPat
                  * simplexVal (List.ofFn fun k => restExp e (ρ k))) := by
            rw [mul_add, Finset.mul_sum]
            have hcard : Bnat.card = (activeSet pat).card :=
              Finset.card_image_of_injective _ Fin.val_injective
            congr 1
            · rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
              apply Finset.sum_congr rfl
              intro j hj
              have hjlt : j.val < N + 6 := by have := j.2; omega
              have hposj : posNat j.val = bPos ρ j := by simp [posNat, dif_pos hjlt, bPos]
              have hbjlt : bPos ρ j < es.length := by rw [hlen]; exact (ρ.symm ⟨j.val, hjlt⟩).2
              have hphi : phiVal 0 es (e 0) (bPos ρ j)
                  = simplexVal (List.ofFn fun k =>
                      modExp (restExp e) ⟨j.val, hjlt⟩ (e 0 + 1) (ρ k)) := by
                rw [phiVal_eq_simplexValFrom_mod 0 es (e 0) (bPos ρ j) hbjlt,
                    ← ofFn_modExp (restExp e) ρ j (e 0 + 1)]
                rfl
              have hsb := signP2_boundary N ρ pat tailPat j hj
              rw [hposj, ← hthresh (bPos ρ j), hphi]
              calc signP2 ρ (basePat pat) tailPat
                    * (2 * (∏ h ∈ activeSet pat,
                        if bPos ρ h < bPos ρ j then (-1 : ZMod 31) else 1)
                      * simplexVal (List.ofFn fun k =>
                          modExp (restExp e) ⟨j.val, hjlt⟩ (e 0 + 1) (ρ k)))
                  = 2 * (signP2 ρ (basePat pat) tailPat
                        * (∏ h ∈ activeSet pat,
                            if bPos ρ h < bPos ρ j then (-1 : ZMod 31) else 1))
                      * simplexVal (List.ofFn fun k =>
                          modExp (restExp e) ⟨j.val, hjlt⟩ (e 0 + 1) (ρ k)) := by ring
                _ = 2 * (boundarySign pat j * signP2 ρ (boundaryPat pat j) tailPat)
                      * simplexVal (List.ofFn fun k =>
                          modExp (restExp e) ⟨j.val, hjlt⟩ (e 0 + 1) (ρ k)) := by rw [hsb]
                _ = _ := by ring
            · rw [hcard]; unfold simplexVal; ring
  have hsum_inner : ∑ ρ : Equiv.Perm (Fin (N + 6)),
      ((e 0 + 1 : ℕ) : ZMod 31)
        * (∑ k0 : Fin (N + 7),
            signP2 (uninsert N k0 ρ) pat tailPat
              * simplexVal (List.ofFn fun k => e (uninsert N k0 ρ k)))
      = ∑ ρ : Equiv.Perm (Fin (N + 6)),
          ((∑ j ∈ activeSet pat,
              (2 : ZMod 31) * boundarySign pat j
                * (signP2 ρ (boundaryPat pat j) tailPat
                    * simplexVal (List.ofFn fun k =>
                        modExp (restExp e) ⟨j.val, by have := j.2; omega⟩ (e 0 + 1) (ρ k))))
            + (-1 : ZMod 31) ^ (activeSet pat).card
                * (signP2 ρ (basePat pat) tailPat
                    * simplexVal (List.ofFn fun k => restExp e (ρ k)))) :=
    Finset.sum_congr rfl (fun ρ _ => hinner ρ)
  change ∑ ρ : Equiv.Perm (Fin (N + 6)),
      ((e 0 + 1 : ℕ) : ZMod 31)
        * (∑ k0 : Fin (N + 7),
            signP2 (uninsert N k0 ρ) pat tailPat
              * simplexVal (List.ofFn fun k => e (uninsert N k0 ρ k))) = _
  rw [hsum_inner, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
  · rw [← Finset.mul_sum]

/-- Global reversal sign at `M = 18`: `(-1)^{48 - absent(pat)} = (-1)^{absent(pat)}`. -/
def revSign18 (pat : Pat) : ZMod 31 :=
  (if pat.1 then 1 else -1) * (if pat.2.1 then 1 else -1) * (if pat.2.2 then 1 else -1)

/-- Vertex reversal on `Fin 18`: moves front pattern `pat` and front exponents to
the tail, multiplying `weightedSum2` by `revSign18 pat`. -/
theorem rev_weightedSum2_18 (e : Fin 18 → ℕ) (pat : Pat) :
    weightedSum2 (M := 18) e pat allPat
      = revSign18 pat * weightedSum2 (M := 18) (fun v => e v.rev) allPat pat := by
  unfold weightedSum2
  rw [Finset.mul_sum]
  let revEquiv : Equiv.Perm (Fin 18) ≃ Equiv.Perm (Fin 18) :=
    { toFun := fun τ => τ.trans Fin.revPerm
      invFun := fun τ => τ.trans Fin.revPerm
      left_inv := fun τ => by ext k; simp
      right_inv := fun τ => by ext k; simp }
  conv_rhs => rw [← Equiv.sum_comp revEquiv]
  apply Finset.sum_congr rfl
  intro τ _
  have hlist : (List.ofFn fun k : Fin 18 => e (revEquiv τ k).rev)
      = List.ofFn fun k : Fin 18 => e (τ k) := by
    congr 1
    funext k
    simp [revEquiv]
  dsimp only
  rw [hlist]
  suffices hsign : signP2 τ pat allPat = revSign18 pat * signP2 (revEquiv τ) allPat pat by
    rw [hsign]; ring
  have hrev_prod : signP2 (revEquiv τ) allPat pat
      = revSign18 pat * signP2 τ pat allPat := by
    unfold signP2
    have hbij : (∏ q ∈ graphEdges 18,
          if edgePresent 18 allPat pat q.1.1 q.2.1 then edgeSign (revEquiv τ) q else 1)
        = ∏ p ∈ graphEdges 18,
            if edgePresent 18 pat allPat p.1.1 p.2.1 then -edgeSign τ p else 1 := by
      refine Finset.prod_bij (fun q _ => (q.2.rev, q.1.rev)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [mem_graphEdges, Fin.val_rev] at hq ⊢
        have hq1 := q.1.2; have hq2 := q.2.2
        omega
      · intro q1 _ q2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Fin.rev_injective heq.2) (Fin.rev_injective heq.1)
      · intro p hp
        refine ⟨(p.2.rev, p.1.rev), ?_, by simp⟩
        simp only [mem_graphEdges, Fin.val_rev] at hp ⊢
        have hp1 := p.1.2; have hp2 := p.2.2
        omega
      · intro q hq
        simp only [mem_graphEdges] at hq
        have hpres : edgePresent 18 allPat pat q.1.1 q.2.1
            = edgePresent 18 pat allPat q.2.rev.1 q.1.rev.1 := by
          have hq1 := q.1.2; have hq2 := q.2.2
          unfold edgePresent allPat
          simp only [Fin.val_rev]
          split_ifs <;> first | rfl | omega
        dsimp only
        rw [← hpres]
        split_ifs with h
        · unfold edgeSign
          have hs1 : (revEquiv τ).symm q.1 = τ.symm q.1.rev := by
            simp [revEquiv]
          have hs2 : (revEquiv τ).symm q.2 = τ.symm q.2.rev := by
            simp [revEquiv]
          rw [hs1, hs2]
          have hne : τ.symm q.1.rev ≠ τ.symm q.2.rev := by
            intro heq
            have := τ.symm.injective heq
            have := Fin.rev_injective this
            have := congrArg Fin.val this
            omega
          by_cases hlt : τ.symm q.2.rev < τ.symm q.1.rev
          · have hnot : ¬ τ.symm q.1.rev < τ.symm q.2.rev := not_lt_of_gt hlt
            simp only [hlt, hnot, ite_true, ite_false]
          · have hlt' : τ.symm q.1.rev < τ.symm q.2.rev := lt_of_le_of_ne (le_of_not_gt hlt) hne
            simp only [hlt, hlt', ite_true, ite_false]; norm_num
        · rfl
    rw [hbij]
    have hfactor : ∀ p ∈ graphEdges 18,
        (if edgePresent 18 pat allPat p.1.1 p.2.1 then -edgeSign τ p else 1)
          = (if edgePresent 18 pat allPat p.1.1 p.2.1 then (-1 : ZMod 31) else 1)
            * (if edgePresent 18 pat allPat p.1.1 p.2.1 then edgeSign τ p else 1) := by
      intro p _
      split_ifs <;> ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    suffices hsignprod : (∏ p ∈ graphEdges 18,
        if edgePresent 18 pat allPat p.1.1 p.2.1 = true then (-1 : ZMod 31) else 1)
        = revSign18 pat by
      exact congrArg (· * (∏ p ∈ graphEdges 18,
        if edgePresent 18 pat allPat p.1.1 p.2.1 = true then edgeSign τ p else 1)) hsignprod
    rw [← Finset.prod_filter_mul_prod_filter_not (graphEdges 18)
      (fun p => p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)]
    have hfront : (graphEdges 18).filter (fun p => p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)
        = {(⟨0, by omega⟩, ⟨1, by omega⟩),
           (⟨0, by omega⟩, ⟨2, by omega⟩),
           (⟨1, by omega⟩, ⟨2, by omega⟩)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_graphEdges, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, ha, hb⟩
        have : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) := by omega
        rcases this with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have hne1 : ((⟨0, by omega⟩ : Fin 18), (⟨1, by omega⟩ : Fin 18))
        ∉ ({(⟨0, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)} : Finset _) := by simp
    have hne2 : ((⟨0, by omega⟩ : Fin 18), (⟨2, by omega⟩ : Fin 18))
        ∉ ({(⟨1, by omega⟩, ⟨2, by omega⟩)} : Finset _) := by simp
    have hpf : (∏ p ∈ (graphEdges 18).filter (fun p => p.1.1 ≤ 1 ∧ p.2.1 ≤ 2),
        if edgePresent 18 pat allPat p.1.1 p.2.1 = true then (-1 : ZMod 31) else 1)
        = - revSign18 pat := by
      rw [hfront, Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton]
      have e01 : edgePresent 18 pat allPat 0 1 = pat.1 := by unfold edgePresent; simp
      have e02 : edgePresent 18 pat allPat 0 2 = pat.2.1 := by unfold edgePresent; simp
      have e12 : edgePresent 18 pat allPat 1 2 = pat.2.2 := by unfold edgePresent; simp
      simp only [e01, e02, e12]
      unfold revSign18
      rcases pat with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> decide
    have hcard_ge : (graphEdges 18).card = 48 := by
      have h1 : (graphEdges 18).card =
          ∑ a : Fin 18, ((Finset.univ : Finset (Fin 18)).filter
            (fun b => a.1 < b.1 ∧ b.1 ≤ a.1 + 3)).card := by
        rw [graphEdges, Finset.card_filter, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.card_filter]
      have h2 : ∀ a : Fin 18,
          ((Finset.univ : Finset (Fin 18)).filter
            (fun b => a.1 < b.1 ∧ b.1 ≤ a.1 + 3)).card = min (17 - a.1) 3 := by
        intro a
        rw [← Finset.card_range (min (17 - a.1) 3)]
        refine Finset.card_bij (fun b _ => b.1 - (a.1 + 1)) ?_ ?_ ?_
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hb ⊢
          have hb2 := b.2; omega
        · intro b1 hb1 b2 hb2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_range] at hk
          have ha2 := a.2
          refine ⟨⟨a.1 + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [h1, Finset.sum_congr rfl (fun a _ => h2 a),
          Fin.sum_univ_eq_sum_range (fun a => min (17 - a) 3) 18]
      decide
    have hcard_rest : ((graphEdges 18).filter (fun p => ¬ (p.1.1 ≤ 1 ∧ p.2.1 ≤ 2))).card = 45 := by
      have htot := Finset.card_filter_add_card_filter_not (s := graphEdges 18)
        (p := fun p => p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)
      have hf3 : ((graphEdges 18).filter (fun p => p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)).card = 3 := by
        rw [hfront, Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
          Finset.card_singleton]
      omega
    have hpr : (∏ p ∈ (graphEdges 18).filter (fun p => ¬ (p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)),
        if edgePresent 18 pat allPat p.1.1 p.2.1 = true then (-1 : ZMod 31) else 1)
        = (-1 : ZMod 31) := by
      have heq : (∏ p ∈ (graphEdges 18).filter (fun p => ¬ (p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)),
          if edgePresent 18 pat allPat p.1.1 p.2.1 = true then (-1 : ZMod 31) else 1)
          = ∏ _p ∈ (graphEdges 18).filter (fun p => ¬ (p.1.1 ≤ 1 ∧ p.2.1 ≤ 2)), (-1 : ZMod 31) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp only [Finset.mem_filter, mem_graphEdges] at hp
        have htrue : edgePresent 18 pat allPat p.1.1 p.2.1 = true := by
          unfold edgePresent allPat
          split_ifs <;> first | rfl | omega
        simp only [htrue, ite_true]
      rw [heq, Finset.prod_const, hcard_rest]
      decide
    rw [hpf, hpr]
    ring
  have hsq : revSign18 pat * revSign18 pat = 1 := by
    rcases pat with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide
  rw [hrev_prod, ← mul_assoc, hsq, one_mul]

end FindStat494
