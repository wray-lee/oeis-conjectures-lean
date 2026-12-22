import Proofs.ToricPath_Values
import Proofs.ToricPath_Pairs
import Proofs.ToricPath_Transfer
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! Translation of index sets and its pair corollary.
The map `v ↦ v'` with `v' 0 = v 0` and `v' (c + 1) = v c + (v (k-1) - v (k-2))` is a bijection on increasing
value tuples. It translates every index by one and all the values involved by the same amount, and a common
translation of the labels does not change a sum over `n - 1` consecutive steps of toric promotion. -/

namespace ToricPromotionPath

variable {n : ℕ} [NeZero n]

/-- A common translation of the labels does not change the block sum. -/
theorem block_sum_translate (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) {m : ℕ} (D : ℕ) (u u' : Fin m → Fin n)
    (h0 : ∀ a, 0 < (u a).1) (hD : ∀ a, (u' a).1 = (u a).1 + D) (h : (Fin m → Fin m → Prop) → ℚ) :
    ∑ t ∈ Finset.range (n - 1), h (fun a b => Before (u a) (u b) (toric^[t] σ)) =
      ∑ t ∈ Finset.range (n - 1), h (fun a b => Before (u' a) (u' b) (toric^[t] σ)) := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have key : ∀ (w : Fin m → Fin n) (s : Fin m → Fin (n - 1)), (∀ a, w a = stone (s a)) →
      ∑ t ∈ Finset.range (n - 1), h (fun a b => Before (w a) (w b) (toric^[t] σ)) =
        ∑ x : Fin (n - 1), h (fun a b => Before (stone (s a + x)) (stone (s b + x)) σ) := by
    intro w s hw
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : x.1 • (1 : Fin (n - 1)) = x :=
      Fin.ext (by rw [nsmul_one_val hn, Nat.mod_eq_of_lt x.2])
    congr 1
    funext a b
    rw [hw a, hw b, before_iter_stone' hn, hx]
  let s : Fin m → Fin (n - 1) := fun a => ⟨(u a).1 - 1, by have := (u a).2; have := h0 a; omega⟩
  let δ : Fin (n - 1) := ⟨D % (n - 1), Nat.mod_lt _ (by omega)⟩
  have hs : ∀ a, u a = stone (s a) := fun a =>
    Fin.ext (by have := h0 a; change (u a).1 = (u a).1 - 1 + 1; omega)
  have hs' : ∀ a, u' a = stone (s a + δ) := fun a => by
    refine Fin.ext ?_
    have h1 := h0 a
    have h2 := hD a
    have h3 := (u' a).2
    have h4 : (s a + δ).1 = (u a).1 - 1 + D := by
      rw [Fin.val_add]
      change ((u a).1 - 1 + D % (n - 1)) % (n - 1) = _
      rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [stone_val, h4]
    omega
  rw [key u s hs, key u' (fun a => s a + δ) hs',
    ← Equiv.sum_comp (Equiv.addRight δ) (fun x => h (fun a b => Before (stone (s a + x)) (stone (s b + x)) σ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  funext a b
  simp only [Equiv.coe_addRight]
  rw [add_assoc, add_comm δ x, add_assoc, add_comm δ x]

/-- Increasing value tuples. -/
abbrev Inc (n k : ℕ) := {v : Fin k → Fin n // StrictMono v}

theorem Inc.le {n k : ℕ} (v : Inc n k) {a b : Fin k} (h : a.1 ≤ b.1) : (v.1 a).1 ≤ (v.1 b).1 :=
  v.2.monotone h

theorem Inc.lt {n k : ℕ} (v : Inc n k) {a b : Fin k} (h : a.1 < b.1) : (v.1 a).1 < (v.1 b).1 :=
  v.2 h

/-- The last gap `v (k-1) - v (k-2)`. -/
def lastGap {n k : ℕ} (hk : 2 ≤ k) (v : Inc n k) : ℕ :=
  (v.1 ⟨k - 1, by omega⟩).1 - (v.1 ⟨k - 2, by omega⟩).1

theorem lastGap_spec {n k : ℕ} (hk : 2 ≤ k) (v : Inc n k) :
    0 < lastGap hk v ∧ (v.1 ⟨k - 2, by omega⟩).1 + lastGap hk v = (v.1 ⟨k - 1, by omega⟩).1 := by
  have h := v.lt (a := ⟨k - 2, by omega⟩) (b := ⟨k - 1, by omega⟩) (by change k - 2 < k - 1; omega)
  unfold lastGap
  omega

/-- Move the last gap to the front. -/
def rotGap {n k : ℕ} (hk : 2 ≤ k) (v : Inc n k) : Inc n k :=
  ⟨fun c => if c.1 = 0 then v.1 c else
      ⟨(v.1 ⟨c.1 - 1, by have := c.2; omega⟩).1 + lastGap hk v, by
        have h1 := v.le (a := ⟨c.1 - 1, by have := c.2; omega⟩) (b := ⟨k - 2, by omega⟩)
          (by change c.1 - 1 ≤ k - 2; have := c.2; omega)
        have h2 := (lastGap_spec hk v).2
        have h3 := (v.1 ⟨k - 1, by omega⟩).2
        omega⟩, by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    have hpos := (lastGap_spec hk v).1
    rw [Fin.lt_def]
    by_cases ha : a.1 = 0
    · have h1 := v.le (a := a) (b := ⟨b.1 - 1, by have := b.2; omega⟩) (by change a.1 ≤ b.1 - 1; omega)
      simp only [ha, if_true, if_neg (show ¬ b.1 = 0 by omega)]
      omega
    · have h1 := v.lt (a := ⟨a.1 - 1, by have := a.2; omega⟩) (b := ⟨b.1 - 1, by have := b.2; omega⟩)
        (by change a.1 - 1 < b.1 - 1; omega)
      simp only [if_neg ha, if_neg (show ¬ b.1 = 0 by omega)]
      omega⟩

theorem rotGap_zero {n k : ℕ} (hk : 2 ≤ k) (v : Inc n k) (c : Fin k) (hc : c.1 = 0) :
    (rotGap hk v).1 c = v.1 c := if_pos hc

theorem rotGap_succ {n k : ℕ} (hk : 2 ≤ k) (v : Inc n k) (c c' : Fin k) (hc : c'.1 = c.1 + 1) :
    ((rotGap hk v).1 c').1 = (v.1 c).1 + lastGap hk v := by
  have h : (rotGap hk v).1 c' = _ := if_neg (show ¬ c'.1 = 0 by omega)
  rw [h]
  have : (⟨c'.1 - 1, by have := c'.2; omega⟩ : Fin k) = c := Fin.ext (by change c'.1 - 1 = c.1; omega)
  simp only [this]

theorem rotGap_injective {n k : ℕ} (hk : 2 ≤ k) : Function.Injective (rotGap (n := n) hk) := by
  intro v w hvw
  have hc : ∀ c, (rotGap hk v).1 c = (rotGap hk w).1 c := fun c => by rw [hvw]
  have h0 : v.1 ⟨0, by omega⟩ = w.1 ⟨0, by omega⟩ := by
    have := hc ⟨0, by omega⟩
    rwa [rotGap_zero hk v _ rfl, rotGap_zero hk w _ rfl] at this
  have hs : ∀ c : Fin k, c.1 + 1 < k → (v.1 c).1 + lastGap hk v = (w.1 c).1 + lastGap hk w := by
    intro c hck
    rw [← rotGap_succ hk v c ⟨c.1 + 1, hck⟩ rfl, ← rotGap_succ hk w c ⟨c.1 + 1, hck⟩ rfl, hvw]
  have hD : lastGap hk v = lastGap hk w := by
    have h1 := hs ⟨0, by omega⟩ (by change 0 + 1 < k; omega)
    rw [h0] at h1
    omega
  refine Subtype.ext (funext fun c => Fin.ext ?_)
  by_cases hck : c.1 + 1 < k
  · have := hs c hck
    omega
  · have h1 := hs ⟨k - 2, by omega⟩ (by change k - 2 + 1 < k; omega)
    have h2 := (lastGap_spec hk v).2
    have h3 := (lastGap_spec hk w).2
    have h4 : c = ⟨k - 1, by omega⟩ := Fin.ext (by change c.1 = k - 1; have := c.2; omega)
    rw [h4]
    omega

open Classical in
/-- The block sum of `h (order of v ∘ ι)` over all increasing value tuples `v`. -/
noncomputable def blockSum {k m : ℕ} (ι : Fin m → Fin k) (h : (Fin m → Fin m → Prop) → ℚ)
    (σ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ v : Inc n k, ∑ t ∈ Finset.range (n - 1), h (fun a b => Before (v.1 (ι a)) (v.1 (ι b)) (toric^[t] σ))

theorem blockSum_succ (hn : 3 ≤ n) {k m : ℕ} (ι ι' : Fin m → Fin k) (h0 : ∀ a, 0 < (ι a).1)
    (hs : ∀ a, (ι' a).1 = (ι a).1 + 1) (h : (Fin m → Fin m → Prop) → ℚ) (σ : Equiv.Perm (Fin n)) :
    blockSum ι h σ = blockSum ι' h σ := by
  classical
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨a₀⟩⟩
  · have : ι = ι' := funext fun a => hm.elim a
    rw [this]
  have hk : 2 ≤ k := by have := (ι' a₀).2; have := hs a₀; omega
  unfold blockSum
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (rotGap_injective (n := n) hk))) (fun v : Inc n k => ∑ t ∈ Finset.range (n - 1),
      h (fun a b => Before (v.1 (ι' a)) (v.1 (ι' b)) (toric^[t] σ))))
  refine Finset.sum_congr rfl fun v _ => ?_
  refine block_sum_translate hn σ (lastGap hk v) _ _ (fun a => ?_) (fun a => ?_) h
  · have := v.lt (a := ⟨0, by omega⟩) (b := ι a) (h0 a)
    omega
  · exact rotGap_succ hk v (ι a) (ι' a) (hs a)

theorem blockSum_add (hn : 3 ≤ n) {k m : ℕ} (h : (Fin m → Fin m → Prop) → ℚ) (σ : Equiv.Perm (Fin n)) :
    ∀ (τ : ℕ) (ι ι' : Fin m → Fin k), (∀ a, 0 < (ι a).1) → (∀ a, (ι' a).1 = (ι a).1 + τ) →
      blockSum ι h σ = blockSum ι' h σ := by
  intro τ
  induction τ with
  | zero =>
    intro ι ι' _ hs
    rw [show ι = ι' from funext fun a => Fin.ext (hs a).symm]
  | succ τ ih =>
    intro ι ι' h0 hs
    let ι'' : Fin m → Fin k := fun a => ⟨(ι a).1 + τ, by have := (ι' a).2; have := hs a; omega⟩
    rw [ih ι ι'' h0 fun _ => rfl]
    exact blockSum_succ hn ι'' ι' (fun a => Nat.lt_of_lt_of_le (h0 a) (Nat.le_add_right _ _)) hs h σ

/-- Translation of index sets: the values `ι a` and `ι' a` of the pattern are translates and avoid `0`;
`h` is any function of the left-to-right order in which these values occur in the pattern. -/
theorem pattern_translate_homomesic (hn : 3 ≤ n) {k m : ℕ} (ι ι' : Fin m → Fin k)
    (hι : StrictMono ι) (h0 : ∀ a, 0 < (ι a).1) (h0' : ∀ a, 0 < (ι' a).1)
    (hgap : ∀ a b, (ι b).1 + (ι' a).1 = (ι' b).1 + (ι a).1) (h : (Fin m → Fin m → Prop) → ℚ) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
      (h (fun a b => q.symm (ι a) < q.symm (ι b)) - h (fun a b => q.symm (ι' a) < q.symm (ι' b))) *
        patternCount q σ) 0 := by
  classical
  have heq : ∀ σ : Equiv.Perm (Fin n), blockSum ι h σ = blockSum ι' h σ := by
    intro σ
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨a₀⟩⟩
    · rw [show ι = ι' from funext fun a => hm.elim a]
    rcases Nat.le_total (ι a₀).1 (ι' a₀).1 with hle | hle
    · exact blockSum_add hn h σ ((ι' a₀).1 - (ι a₀).1) ι ι' h0 fun a => by have := hgap a a₀; omega
    · exact (blockSum_add hn h σ ((ι a₀).1 - (ι' a₀).1) ι' ι h0' fun a => by have := hgap a a₀; omega).symm
  refine isHomomesic_of_block toric_injective (N := n - 1) (by omega) fun σ => ?_
  have hf := fun τ : Equiv.Perm (Fin n) => values_formula (k := k)
    (fun R => h (fun a b => R (ι a) (ι b)) - h (fun a b => R (ι' a) (ι' b))) τ
  have hsub : ∀ g : (Fin k → Fin n) → ℚ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v), g v = ∑ v : Inc n k, g v.1 :=
    fun g => Finset.sum_subtype _ (fun v => by simp) g
  have e : ∀ κ : Fin m → Fin k, ∑ t ∈ Finset.range (n - 1), ∑ v : Inc n k,
      h (fun a b => Before (v.1 (κ a)) (v.1 (κ b)) (toric^[t] σ)) = blockSum κ h σ :=
    fun κ => Finset.sum_comm
  rw [mul_zero]
  calc birkhoffSum toric _ (n - 1) σ
      = ∑ t ∈ Finset.range (n - 1), ∑ v : Inc n k,
          (h (fun a b => Before (v.1 (ι a)) (v.1 (ι b)) (toric^[t] σ)) -
            h (fun a b => Before (v.1 (ι' a)) (v.1 (ι' b)) (toric^[t] σ))) :=
        Finset.sum_congr rfl fun t _ => (hf (toric^[t] σ)).trans (hsub _)
    _ = 0 := by
        simp only [Finset.sum_sub_distrib]
        rw [e ι, e ι', heq σ, sub_self]

/-- A family of homomesic combinations of classical pattern counts of any length `k`, for all `n`:
the pairs of values `(i, j)` and `(i', j')` have the same gap and avoid the smallest value `0`. -/
theorem pattern_family_homomesic (hn : 3 ≤ n) {k : ℕ} (i j i' j' : Fin k) (hi : 0 < i.1) (hi' : 0 < i'.1)
    (hij : i < j) (hgap : j.1 + i'.1 = j'.1 + i.1) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
      ((if q.symm i < q.symm j then (1 : ℚ) else 0) - if q.symm i' < q.symm j' then 1 else 0) *
        patternCount q σ) 0 := by
  classical
  have hij' : i.1 < j.1 := hij
  have h := pattern_translate_homomesic hn ![i, j] ![i', j']
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> simp <;> omega) (by intro a; fin_cases a <;> simp <;> omega)
    (by intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega)
    (fun R => if R 0 1 then 1 else 0)
  convert h using 6 <;> exact Iff.rfl

end ToricPromotionPath
