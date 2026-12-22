import Proofs.ToricPath_Basic
import Proofs.ToricPath_Transfer
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Rat
/-! Pair statistics for toric promotion on the path: the orbit sum of a linear
combination of pair statistics is expressed through the cyclic pair counts `N_d`. -/

namespace ToricPromotionPath

variable {n : ℕ} [NeZero n]

open Finset Function

/-- The stone labelled `v + 1` (for `v : Fin (n - 1)`). -/
def stone (v : Fin (n - 1)) : Fin n := ⟨v.1 + 1, by have := v.2; omega⟩

theorem stone_ne_zero (v : Fin (n - 1)) : stone v ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [stone] at hv

theorem stone_val (v : Fin (n - 1)) : (stone v).1 = v.1 + 1 := rfl

theorem val_one_fin {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m).1 = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

/-- The value of `-1` in `Fin (n - 1)`. -/
theorem neg_one_sub_one_val (hn : 2 ≤ n) [NeZero (n - 1)] :
    ((-1 : Fin (n - 1))).1 = n - 2 := by
  rw [Fin.val_neg', Fin.val_one' (n - 1)]
  by_cases hn2 : n = 2
  · subst hn2
    rfl
  · have hmod1 : 1 % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, Nat.mod_eq_of_lt (by omega : n - 1 - 1 < n - 1)]
    omega

/-- `down` on a stone label is the stone `v - 1` (indices mod `n - 1`). -/
theorem down_stone (hn : 2 ≤ n) [NeZero (n - 1)] (v : Fin (n - 1)) :
    down (stone v) = stone (v + (-1 : Fin (n - 1))) := by
  apply Fin.ext
  by_cases hv0 : v = 0
  · subst hv0
    have heq : stone (0 : Fin (n - 1)) = (1 : Fin n) := by
      apply Fin.ext
      rw [stone_val]
      simp only [Fin.val_zero, Nat.zero_add]
      exact (val_one_fin (m := n) (by omega)).symm
    have hdown0 : down (stone (0 : Fin (n - 1))) = -1 := by
      rw [heq]
      unfold down
      rw [if_pos rfl]
    have e1 : (down (stone (0 : Fin (n - 1)))).1 = n - 1 := by
      rw [hdown0, neg_one_eq (n := n) (by omega)]
    have e2 : ((0 : Fin (n - 1)) + (-1 : Fin (n - 1))).1 = n - 2 := by
      rw [zero_add]
      exact neg_one_sub_one_val hn
    rw [e1, stone_val, e2]
    omega
  · have hv1 : 1 ≤ v.1 := by
      rcases Nat.eq_zero_or_pos v.1 with hh | hh
      · exfalso; exact hv0 (Fin.ext hh)
      · exact hh
    have hs1 : stone v ≠ 1 := by
      intro hcon
      apply hv0
      apply Fin.ext
      have hvv := congrArg Fin.val hcon
      rw [stone_val, val_one_fin (m := n) (by omega)] at hvv
      simp only [Fin.val_zero]
      omega
    have hds : down (stone v) = stone v - 1 := by
      unfold down
      rw [if_neg hs1]
    have hsub := Fin.val_sub_one_of_ne_zero (i := stone v) (stone_ne_zero v)
    have hval : (v + (-1 : Fin (n - 1))).1 = v.1 - 1 := by
      rw [Fin.val_add, neg_one_sub_one_val hn]
      have hv2 := v.2
      have e1 : v.1 + (n - 2) = (v.1 - 1) + (n - 1) := by omega
      rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hds, hsub, stone_val, stone_val, hval]
    omega



/-- Iterating `down_stone`: `down^[t] (stone v) = stone (v + t • (-1))`. -/
theorem down_iter_stone (hn : 2 ≤ n) [NeZero (n - 1)] (t : ℕ) (v : Fin (n - 1)) :
    down^[t] (stone v) = stone (v + t • (-1 : Fin (n - 1))) := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, down_stone hn]
    congr 1
    rw [succ_nsmul]
    abel

/-- Every nonzero label is a stone. -/
theorem exists_stone (x : Fin n) (hx : x ≠ 0) :
    ∃ v : Fin (n - 1), stone v = x := by
  have h1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with hh | hh
    · exfalso; exact hx (Fin.ext hh)
    · exact hh
  have h2 := x.2
  refine ⟨⟨x.1 - 1, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [stone]
  omega

/-- `down` preserves nonzeroness of stones, and its iterates. -/
theorem down_stone_ne_zero (hn : 2 ≤ n) [NeZero (n - 1)] (v : Fin (n - 1)) :
    down (stone v) ≠ 0 := by
  rw [down_stone hn]
  exact stone_ne_zero _

/-- Transfer along one toric step, in stone coordinates. -/
theorem before_toric_stone (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (u v : Fin (n - 1)) :
    Before (down (stone u)) (down (stone v)) (toric σ) ↔ Before (stone u) (stone v) σ :=
  before_toric hn σ _ _ (stone_ne_zero u) (stone_ne_zero v)

/-- The cyclic pair count `N_d`. -/
noncomputable def Ncount (d : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) (stone (v + d)) σ).card

/-- Stone labels are distinct iff indices are distinct. -/
theorem stone_inj {u v : Fin (n - 1)} (h : stone u = stone v) : u = v := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [stone] at hv
  omega

theorem stone_add_ne [NeZero (n - 1)] {d : Fin (n - 1)} (hd : d ≠ 0) (v : Fin (n - 1)) :
    stone (v + d) ≠ stone v := by
  intro hcon
  have h2 : v + d = v := stone_inj hcon
  have h3 : d = 0 := by
    have h4 : v + d = v + 0 := by rw [h2, add_zero]
    exact add_left_cancel h4
  exact hd h3

/-- For distinct positions, exactly one of `a < b`, `b < a` holds. -/
theorem before_xor {a b : Fin n} (σ : Equiv.Perm (Fin n)) (ha : a ≠ b) :
    (Before a b σ ↔ ¬ Before b a σ) := by
  unfold Before
  constructor
  · intro h h2
    exact absurd (lt_trans h h2) (lt_irrefl _)
  · intro h
    by_contra hcon
    push_neg at hcon
    have hne : σ.symm a ≠ σ.symm b := fun hc => ha (σ.symm.injective hc)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hlt (not_lt.mpr hcon)
    · exact h hgt

/-- `N_d + N_{-d} = n - 1`: exactly one direction holds for each pair `(v, v + d)`
(when `d ≠ 0`), and reindexing `v ↦ v - d` identifies `N_{-d}` with the opposite count. -/
theorem Ncount_add_neg [NeZero (n - 1)] (hn : 3 ≤ n) {d : Fin (n - 1)} (hd : d ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    (Ncount d σ : ℚ) + (Ncount (-d) σ : ℚ) = (n - 1 : ℚ) := by
  have hne : ∀ v : Fin (n - 1), stone v ≠ stone (v + d) := by
    intro v hc
    have h2 : v = v + d := stone_inj hc
    have h3 : d = 0 := by
      have h4 : v + d = v + 0 := by rw [← h2, add_zero]
      exact add_left_cancel h4
    exact hd h3
  -- reindex `N_{-d}` by `u = v - d`
  have hreindex : Ncount (-d) σ =
      (Finset.univ.filter fun u : Fin (n - 1) => Before (stone (u + d)) (stone u) σ).card := by
    unfold Ncount
    apply Finset.card_bij (fun v _ => v + (-d))
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have e : v + (-d) + d = v := by abel
      rw [e]
      exact hv
    · intro v₁ _ v₂ _ h
      have : v₁ = v₂ := by
        have h2 := congrArg (fun w : Fin (n - 1) => w + d) h
        have e1 : v₁ + (-d) + d = v₁ := by abel
        have e2 : v₂ + (-d) + d = v₂ := by abel
        rw [e1, e2] at h2
        exact h2
      exact this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨u + d, ?_, ?_⟩
      · have e : u + d + (-d) = u := by abel
        rw [e]
        exact hu
      · abel
  -- the two filters partition the universe
  have hpart : (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) (stone (v + d)) σ).card +
      (Finset.univ.filter fun u : Fin (n - 1) => Before (stone (u + d)) (stone u) σ).card = n - 1 := by
    have hall : ∀ v : Fin (n - 1),
        (Before (stone v) (stone (v + d)) σ ∨ Before (stone (v + d)) (stone v) σ) ∧
        ¬ (Before (stone v) (stone (v + d)) σ ∧ Before (stone (v + d)) (stone v) σ) := by
      intro v
      unfold Before
      have hne2 : σ.symm (stone v) ≠ σ.symm (stone (v + d)) :=
        fun hc => hne v (σ.symm.injective hc)
      rcases lt_trichotomy (σ.symm (stone v)) (σ.symm (stone (v + d))) with h | h | h
      · exact ⟨Or.inl h, fun hc => absurd (lt_trans hc.1 hc.2) (lt_irrefl _)⟩
      · exact absurd h hne2
      · exact ⟨Or.inr h, fun hc => absurd (lt_trans hc.2 hc.1) (lt_irrefl _)⟩
    have hdisj : Disjoint (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) (stone (v + d)) σ)
        (Finset.univ.filter fun u : Fin (n - 1) => Before (stone (u + d)) (stone u) σ) := by
      rw [Finset.disjoint_left]
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact fun hc => (hall v).2 ⟨hv, hc⟩
    have hunion : (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) (stone (v + d)) σ) ∪
        (Finset.univ.filter fun u : Fin (n - 1) => Before (stone (u + d)) (stone u) σ) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (hall v).1 trivial
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    have h1 : (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) (stone (v + d)) σ).card +
        (Finset.univ.filter fun u : Fin (n - 1) => Before (stone (u + d)) (stone u) σ).card =
        (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) (stone (v + d)) σ).card +
        (Finset.univ.filter fun u : Fin (n - 1) => Before (stone (u + d)) (stone u) σ).card := rfl
    omega
  unfold Ncount at hreindex ⊢
  rw [hreindex]
  have hnp : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    have h : n - 1 + 1 = n := by omega
    have h2 := congrArg (Nat.cast (R := ℚ)) h
    push_cast at h2
    exact eq_sub_of_add_eq h2
  have hcast : ∀ a b : ℕ, a + b = n - 1 → (a : ℚ) + (b : ℚ) = (n : ℚ) - 1 := by
    intro a b hab
    have h1 : (a : ℚ) + (b : ℚ) = ((a + b : ℕ) : ℚ) := by simp
    rw [h1, hab, hnp]
  exact hcast _ _ hpart


/-- Transfer along `t` toric steps, in stone coordinates. -/
theorem before_iter_stone (hn : 3 ≤ n) [NeZero (n - 1)] (σ : Equiv.Perm (Fin n)) (t : ℕ)
    (u v : Fin (n - 1)) :
    Before (stone (u + t • (-1 : Fin (n - 1)))) (stone (v + t • (-1 : Fin (n - 1))))
        (toric^[t] σ) ↔ Before (stone u) (stone v) σ := by
  induction t generalizing u v with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (stone (u + (t + 1) • (-1 : Fin (n - 1)))) =
        down (stone (u + t • (-1 : Fin (n - 1)))) := by
      rw [down_stone (by omega)]
      congr 1
      rw [succ_nsmul]
      abel
    have h2 : (stone (v + (t + 1) • (-1 : Fin (n - 1)))) =
        down (stone (v + t • (-1 : Fin (n - 1)))) := by
      rw [down_stone (by omega)]
      congr 1
      rw [succ_nsmul]
      abel
    rw [h1, h2, before_toric_stone hn]
    exact ih _ _

/-- `t • (-1)` in `Fin (n - 1)` has value `(n - 1 - t % (n - 1)) % (n - 1)`. -/
theorem nsmul_neg_one_val [NeZero (n - 1)] (hn : 3 ≤ n) (t : ℕ) :
    (t • (-1 : Fin (n - 1))).1 = (n - 1 - t % (n - 1)) % (n - 1) := by
  have hpos : 0 < n - 1 := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t % (n - 1) < n - 1 := Nat.mod_lt _ hpos
    have hL : (n - 1 - t % (n - 1)) % (n - 1) < n - 1 := Nat.mod_lt _ hpos
    have stepmod : ((n - 1 - t % (n - 1)) % (n - 1) + (n - 2)) % (n - 1) =
        (n - 1 - (t + 1) % (n - 1)) % (n - 1) := by
      by_cases hc0 : t % (n - 1) = 0
      · have hsucc0 : (t + 1) % (n - 1) = 1 := by
          have h1 : (t + 1) % (n - 1) = (t % (n - 1) + 1) % (n - 1) := by
            rw [Nat.add_mod]
            have hm2 : (1 : ℕ) % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n - 1)
            rw [hm2, hc0]
          rw [h1, hc0]
          simp only [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega : 1 < n - 1)
        have eL : (n - 1 - t % (n - 1)) % (n - 1) = 0 := by
          rw [hc0, Nat.sub_zero, Nat.mod_self]
        rw [eL, hsucc0]
        have e2 : (0 + (n - 2)) % (n - 1) = n - 2 := by
          simp only [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have e3 : (n - 1 - 1) % (n - 1) = n - 2 := by
          have e : n - 1 - 1 = n - 2 := by omega
          rw [e]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e2, e3]
      · have h1 : (n - 1 - t % (n - 1)) % (n - 1) = n - 1 - t % (n - 1) := by
          apply Nat.mod_eq_of_lt
          omega
        rw [h1]
        have hsucc : (t + 1) % (n - 1) = (t % (n - 1) + 1) % (n - 1) := by
          rw [Nat.add_mod]
          have hm2 : (1 : ℕ) % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n - 1)
          rw [hm2]
        rw [hsucc]
        by_cases hc : t % (n - 1) = n - 2
        · have e1 : (t % (n - 1) + 1) % (n - 1) = 0 := by
            rw [hc]
            have e : n - 2 + 1 = n - 1 := by omega
            rw [e, Nat.mod_self]
          rw [e1]
          have eL : n - 1 - t % (n - 1) = 1 := by omega
          rw [eL]
          have e2 : (1 + (n - 2)) % (n - 1) = 0 := by
            have e : 1 + (n - 2) = n - 1 := by omega
            rw [e, Nat.mod_self]
          have e3 : (n - 1 - 0) % (n - 1) = 0 := by rw [Nat.sub_zero, Nat.mod_self]
          rw [e2, e3]
        · have e1 : (t % (n - 1) + 1) % (n - 1) = t % (n - 1) + 1 := by
            apply Nat.mod_eq_of_lt
            omega
          rw [e1]
          have hge : n - 1 - t % (n - 1) ≥ 2 := by omega
          have e3 : (n - 1 - t % (n - 1)) + (n - 2) = ((n - 1 - (t % (n - 1) + 1))) + (n - 1) := by omega
          have e4 : (n - 1 - (t % (n - 1) + 1)) % (n - 1) = n - 1 - (t % (n - 1) + 1) := by
            apply Nat.mod_eq_of_lt
            omega
          rw [e3, Nat.add_mod_right, e4]
    rw [succ_nsmul, Fin.val_add, ih, neg_one_sub_one_val (by omega : 2 ≤ n)]
    exact stepmod


/-- Transfer in the direction needed for orbit sums (`down` inverse is `+1`). -/
theorem before_iter_stone' (hn : 3 ≤ n) [NeZero (n - 1)] (σ : Equiv.Perm (Fin n)) (t : ℕ)
    (u v : Fin (n - 1)) :
    Before (stone u) (stone v) (toric^[t] σ) ↔
      Before (stone (u + t • (1 : Fin (n - 1)))) (stone (v + t • (1 : Fin (n - 1)))) σ := by
  induction t generalizing u v with
  | zero => simp
  | succ t ih =>
    have hdown1 : ∀ w : Fin (n - 1), down (stone (w + 1)) = stone w := by
      intro w
      rw [down_stone (by omega)]
      congr 1
      abel
    have hstep := before_toric_stone hn (toric^[t] σ) (u + 1) (v + 1)
    rw [hdown1 u, hdown1 v] at hstep
    have htor : toric (toric^[t] σ) = toric^[t + 1] σ := by
      rw [Function.iterate_succ_apply']
    rw [htor] at hstep
    have hih := ih (u + 1) (v + 1)
    have e1 : (u + 1) + t • (1 : Fin (n - 1)) = u + (t + 1) • (1 : Fin (n - 1)) := by
      rw [succ_nsmul]
      abel
    have e2 : (v + 1) + t • (1 : Fin (n - 1)) = v + (t + 1) • (1 : Fin (n - 1)) := by
      rw [succ_nsmul]
      abel
    rw [e1, e2] at hih
    exact hstep.trans hih

/-- The value of `t • 1` in `Fin (n - 1)`. -/
theorem nsmul_one_val [NeZero (n - 1)] (hn : 3 ≤ n) (t : ℕ) :
    (t • (1 : Fin (n - 1))).1 = t % (n - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpos : 0 < n - 1 := by omega
    have h1 : (1 : Fin (n - 1)).1 = 1 % (n - 1) := Fin.val_one' (n - 1)
    rw [succ_nsmul, Fin.val_add, ih, h1]
    have h2 : (1 : ℕ) % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n - 1)
    rw [h2]
    have h3 : (t % (n - 1) + 1) % (n - 1) = (t + 1) % (n - 1) := by
      conv_rhs => rw [Nat.add_mod]
      have hm2 : (1 : ℕ) % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n - 1)
      rw [hm2]
    exact h3


/-- The orbit sum of a single pair statistic `Before (stone u) (stone (u + d))`
over a full period `n - 1` (as a sum over `t ∈ range (n - 1)`). -/
theorem orbit_sum_pair (hn : 3 ≤ n) [NeZero (n - 1)] (σ : Equiv.Perm (Fin n))
    (u d : Fin (n - 1)) :
    (∑ t ∈ Finset.range (n - 1),
      (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0)) =
      (Ncount d σ : ℚ) := by
  have hstep : ∀ t : ℕ,
      (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0) =
      (if Before (stone (u + t • (1 : Fin (n - 1))))
          (stone ((u + t • (1 : Fin (n - 1))) + d)) σ then (1 : ℚ) else 0) := by
    intro t
    have h := before_iter_stone' hn σ t u (u + d)
    have e2 : (u + d) + t • (1 : Fin (n - 1)) = (u + t • (1 : Fin (n - 1))) + d := by abel
    rw [e2] at h
    by_cases hc : Before (stone u) (stone (u + d)) (toric^[t] σ)
    · rw [if_pos hc, if_pos (h.mp hc)]
    · rw [if_neg hc, if_neg (fun hh => hc (h.mpr hh))]
  rw [Finset.sum_congr rfl (fun t _ => hstep t)]
  -- The map `t ↦ u + t • 1` from `Fin (n - 1)` to itself is a bijection
  -- (`Equiv.addLeft u` composed with `t ↦ t • 1 = ↑t`).
  have hcast1 : ∀ t : Fin (n - 1), t.1 • (1 : Fin (n - 1)) = t := by
    intro t
    have h1 := nsmul_one_val hn t.1
    have ht := t.2
    apply Fin.ext
    rw [h1, Nat.mod_eq_of_lt ht]
  have hsum1 : (∑ t ∈ Finset.range (n - 1),
        (if Before (stone (u + t • (1 : Fin (n - 1))))
            (stone ((u + t • (1 : Fin (n - 1))) + d)) σ then (1 : ℚ) else 0)) =
      ∑ w : Fin (n - 1), (if Before (stone w) (stone (w + d)) σ then (1 : ℚ) else 0) := by
    have h1 : (∑ w : Fin (n - 1), (if Before (stone w) (stone (w + d)) σ then (1 : ℚ) else 0)) =
        ∑ w : Fin (n - 1), (if Before (stone (u + w)) (stone ((u + w) + d)) σ then (1 : ℚ) else 0) := by
      exact (Equiv.sum_comp (Equiv.addLeft u) (fun w =>
        if Before (stone w) (stone (w + d)) σ then (1 : ℚ) else 0)).symm
    rw [h1]
    have h2 : (∑ w : Fin (n - 1), (if Before (stone (u + w)) (stone ((u + w) + d)) σ then (1 : ℚ) else 0)) =
        ∑ w : Fin (n - 1), (if Before (stone (u + w.1 • (1 : Fin (n - 1))))
            (stone ((u + w.1 • (1 : Fin (n - 1))) + d)) σ then (1 : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [hcast1 w]
    rw [h2]
    have himg : (Finset.univ (α := Fin (n - 1))).image Fin.val = Finset.range (n - 1) := Finset.image_fin_univ
    rw [← himg]
    rw [Finset.sum_image]
    · intro x _ y _ hxy
      exact Fin.ext hxy
  rw [hsum1]
  unfold Ncount
  rw [← Finset.sum_filter, Finset.sum_const]
  have h2 : ∀ k : ℕ, k • (1 : ℚ) = (k : ℚ) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ih]; simp
  exact h2 _


/-- The difference `d` of two nonzero labels `x ≤ y`: `d = ⟨y.1 - x.1, _⟩`. -/
def diffOf {x y : Fin n} (hx : x ≠ 0) (hxy : x.1 ≤ y.1) : Fin (n - 1) := ⟨y.1 - x.1, by
  have h1 := x.isLt
  have h2 := y.isLt
  have hx1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with hh | hh
    · exfalso; exact hx (Fin.ext hh)
    · exact hh
  omega⟩

theorem stone_add_diffOf {x y : Fin n} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.1 ≤ y.1) :
    ∃ u : Fin (n - 1), stone u = x ∧ stone (u + diffOf hx hxy) = y := by
  obtain ⟨u, hu⟩ := exists_stone x hx
  refine ⟨u, hu, ?_⟩
  have hx1 : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with hh | hh
    · exfalso; exact hx (Fin.ext hh)
    · exact hh
  have hu2 : u.val = x.val - 1 := by
    have hv := congrArg Fin.val hu
    simp only [stone] at hv
    omega
  have hy2 := y.isLt
  have hx2 := x.isLt
  apply Fin.ext
  have e1 : (u + diffOf hx hxy).1 = (u.val + (y.val - x.val)) % (n - 1) := Fin.val_add _ _
  have e2 : u.val + (y.val - x.val) = y.val - 1 := by omega
  have e3 : (stone (u + diffOf hx hxy)).val = (u + diffOf hx hxy).val + 1 := rfl
  rw [e3, e1, e2, Nat.mod_eq_of_lt (by omega : y.val - 1 < n - 1)]
  omega

/-- Orbit sum over one full period (`n - 1` steps) of a general pair combination. -/
theorem orbit_sum (hn : 3 ≤ n) [NeZero (n - 1)] (c : Fin n → Fin n → ℚ)
    (σ : Equiv.Perm (Fin n)) :
    birkhoffSum toric
        (fun τ : Equiv.Perm (Fin n) => ∑ x, ∑ y,
          if 0 < x ∧ x < y ∧ Before x y τ then c x y else 0) (n - 1) σ =
      ∑ d : Fin (n - 1), (∑ x : Fin n, ∑ y : Fin n,
        if 0 < x ∧ x.1 + d.1 = y.1 then c x y else 0) * (Ncount d σ : ℚ) := by
  unfold birkhoffSum
  -- sum over t of F_c (toric^[t] σ); swap sums with x, y
  rw [Finset.sum_comm]
  -- now: ∑ x, ∑ y, ∑ t, term; swap t inside
  have hsplit : ∀ x y : Fin n, ∀ t : ℕ,
      (if 0 < x ∧ x < y ∧ Before x y (toric^[t] σ) then c x y else 0) =
      if 0 < x ∧ x < y then c x y * (if Before x y (toric^[t] σ) then (1 : ℚ) else 0) else 0 := by
    intro x y t
    by_cases hxy : 0 < x ∧ x < y
    · rw [if_pos hxy]
      by_cases hb : Before x y (toric^[t] σ)
      · have hfull : 0 < x ∧ x < y ∧ Before x y (toric^[t] σ) := ⟨hxy.1, hxy.2, hb⟩
        rw [if_pos hfull, if_pos hb, mul_one]
      · have hfull : ¬ (0 < x ∧ x < y ∧ Before x y (toric^[t] σ)) := fun hh => hb hh.2.2
        rw [if_neg hfull, if_neg hb]; simp
    · have hfull : ¬ (0 < x ∧ x < y ∧ Before x y (toric^[t] σ)) :=
        fun hh => hxy ⟨hh.1, hh.2.1⟩
      rw [if_neg hfull, if_neg hxy]
  -- swap the t-sum inside: ∑ t, ∑ x, ∑ y  →  ∑ x, ∑ y, ∑ t
  rw [Finset.sum_congr rfl (g := fun x => ∑ y, ∑ t ∈ Finset.range (n - 1),
    (if 0 < x ∧ x < y ∧ Before x y (toric^[t] σ) then c x y else 0)) (fun x _ => by
    rw [Finset.sum_comm])]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by
    rw [Finset.sum_congr rfl (fun t _ => hsplit x y t)]))]
  -- `Ncount 0 σ = 0` since `Before v v` is false
  have hN0 : Ncount 0 σ = 0 := by
    unfold Ncount
    rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
    intro v _
    simp [Before]
  -- The t-sum for a fixed pair `(x, y)` with `0 < x < y`, in stone coordinates.
  have hpair : ∀ (u : Fin (n - 1)) (d : Fin (n - 1)),
      (∑ t ∈ Finset.range (n - 1),
        c (stone u) (stone (u + d)) *
          (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0)) =
      c (stone u) (stone (u + d)) * (Ncount d σ : ℚ) := by
    intro u d
    have h2 : (∑ t ∈ Finset.range (n - 1),
        (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0)) =
        (Ncount d σ : ℚ) := orbit_sum_pair hn σ u d
    calc (∑ t ∈ Finset.range (n - 1),
          c (stone u) (stone (u + d)) *
            (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0))
        = c (stone u) (stone (u + d)) * (∑ t ∈ Finset.range (n - 1),
            (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0)) :=
          (Finset.mul_sum (s := Finset.range (n - 1))
            (f := fun t => if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0)
            (a := c (stone u) (stone (u + d)))).symm
      _ = c (stone u) (stone (u + d)) * (Ncount d σ : ℚ) := by rw [h2]
  -- Group the `(x, y)` sum by the difference `d = y - x` in `Fin (n - 1)`.
  have hgroup : (∑ x : Fin n, ∑ y : Fin n,
        (∑ t ∈ Finset.range (n - 1),
          (if 0 < x ∧ x < y then c x y * (if Before x y (toric^[t] σ) then (1 : ℚ) else 0) else 0))) =
      ∑ d : Fin (n - 1), (∑ x : Fin n, ∑ y : Fin n,
        if 0 < x ∧ x.1 + d.1 = y.1 then c x y else 0) * (Ncount d σ : ℚ) := by
    have step1 : ∀ x y : Fin n,
        (∑ t ∈ Finset.range (n - 1),
          (if 0 < x ∧ x < y then c x y * (if Before x y (toric^[t] σ) then (1 : ℚ) else 0) else 0)) =
        if 0 < x ∧ x < y then
          (∑ d : Fin (n - 1), (if x.1 + d.1 = y.1 then c x y * (Ncount d σ : ℚ) else 0))
        else 0 := by
      intro x y
      by_cases hxy : 0 < x ∧ x < y
      · have hx0 : x ≠ 0 := by
          intro hcon
          subst hcon
          exact lt_irrefl _ hxy.1
        have hy0 : y ≠ 0 := by
          intro hcon
          subst hcon
          have hv : x.1 < (0 : Fin n).1 := hxy.2
          have e0 : (0 : Fin n).1 = 0 := rfl
          omega
        have hle : x.1 ≤ y.1 := by
          have h := hxy.2
          rw [Fin.lt_def] at h
          omega
        obtain ⟨u, hu, hu2⟩ := stone_add_diffOf hx0 hy0 hle
        have hdiffval : (diffOf hx0 hle).1 = y.1 - x.1 := rfl
        rw [if_pos hxy]
        have hsum_eq : (∑ t ∈ Finset.range (n - 1),
            (if 0 < x ∧ x < y then c x y * (if Before x y (toric^[t] σ) then (1 : ℚ) else 0) else 0)) =
            ∑ t ∈ Finset.range (n - 1),
              c x y * (if Before x y (toric^[t] σ) then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [if_pos hxy]
        rw [hsum_eq]
        have ht1 : ∀ t : ℕ, c x y * (if Before x y (toric^[t] σ) then (1 : ℚ) else 0) =
            c (stone u) (stone (u + diffOf hx0 hle)) *
              (if Before (stone u) (stone (u + diffOf hx0 hle)) (toric^[t] σ) then (1 : ℚ) else 0) := by
          intro t
          rw [hu, hu2]
        rw [Finset.sum_congr rfl (fun t _ => ht1 t), hpair u (diffOf hx0 hle), hu, hu2]
        rw [Finset.sum_eq_single (diffOf hx0 hle)]
        · have e1 : x.1 + (diffOf hx0 hle).1 = y.1 := by
            rw [hdiffval]
            omega
          rw [if_pos e1]
        · intro d _ hdne
          rw [if_neg]
          intro heq
          apply hdne
          apply Fin.ext
          rw [hdiffval]
          omega
        · intro hcon
          exact absurd (Finset.mem_univ (diffOf hx0 hle)) hcon
      · rw [if_neg hxy]
        apply Finset.sum_eq_zero
        intro t _
        rw [if_neg hxy]
    -- Step 2: push the outer `if` into the d-sum, cycle sums, factor `Ncount d σ`.
    have step2 : (∑ x : Fin n, ∑ y : Fin n,
          if 0 < x ∧ x < y then
            (∑ d : Fin (n - 1), (if x.1 + d.1 = y.1 then c x y * (Ncount d σ : ℚ) else 0))
          else 0) =
        ∑ d : Fin (n - 1), (∑ x : Fin n, ∑ y : Fin n,
          if 0 < x ∧ x.1 + d.1 = y.1 then c x y else 0) * (Ncount d σ : ℚ) := by
      have hpush : ∀ x y : Fin n,
          (if 0 < x ∧ x < y then
            (∑ d : Fin (n - 1), (if x.1 + d.1 = y.1 then c x y * (Ncount d σ : ℚ) else 0))
          else 0) =
          ∑ d : Fin (n - 1),
            (if 0 < x ∧ x < y then (if x.1 + d.1 = y.1 then c x y * (Ncount d σ : ℚ) else 0) else 0) := by
        intro x y
        by_cases h : 0 < x ∧ x < y
        · rw [if_pos h]
          apply Finset.sum_congr rfl
          intro d _
          rw [if_pos h]
        · rw [if_neg h]
          symm
          apply Finset.sum_eq_zero
          intro d _
          rw [if_neg h]
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpush x y))]
      rw [Finset.sum_comm_cycle]
      apply Finset.sum_congr rfl
      intro d _
      have hsm : ∀ (f : Fin n → Fin n → ℚ),
          (∑ x : Fin n, ∑ y : Fin n, f x y) * (Ncount d σ : ℚ) =
          ∑ x : Fin n, ∑ y : Fin n, f x y * (Ncount d σ : ℚ) := by
        intro f
        exact (Finset.sum_mul (s := Finset.univ) (f := fun x => ∑ y : Fin n, f x y)
          (a := (Ncount d σ : ℚ))).trans
          (Finset.sum_congr rfl (fun x _ => Finset.sum_mul (s := Finset.univ)
            (f := fun y => f x y) (a := (Ncount d σ : ℚ))))
      rw [hsm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : 0 < x ∧ x < y
      · by_cases heq : x.1 + d.1 = y.1
        · have hfull : 0 < x ∧ x.1 + d.1 = y.1 := ⟨hxy.1, heq⟩
          rw [if_pos hxy, if_pos heq, if_pos hfull]
        · have hfull : ¬ (0 < x ∧ x.1 + d.1 = y.1) := fun hh => heq hh.2
          rw [if_pos hxy, if_neg heq, if_neg hfull]
          simp
      · by_cases heq : x.1 + d.1 = y.1
        · rw [if_neg hxy]
          by_cases h0x : 0 < x
          · have hnlt : ¬ x < y := fun hh => hxy ⟨h0x, hh⟩
            have hd1 : d.1 = 0 := by
              have h1 : ¬ x.1 < y.1 := by
                intro hh
                apply hnlt
                rw [Fin.lt_def]
                exact hh
              omega
            have hd : d = 0 := by
              apply Fin.ext
              show d.1 = 0
              exact hd1
            rw [hd, hN0]
            simp
          · have hfull : ¬ (0 < x ∧ x.1 + d.1 = y.1) := fun hh => h0x hh.1
            rw [if_neg hfull]
            simp
        · have hfull : ¬ (0 < x ∧ x.1 + d.1 = y.1) := fun hh => heq hh.2
          rw [if_neg hxy, if_neg hfull]
          simp
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => step1 x y))]
    exact step2
  exact hgroup


/-- The pair-combination statistic, as a function of a labelling. -/
noncomputable def pairStat (c : Fin n → Fin n → ℚ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then c x y else 0

/-- The coefficient of `Ncount d σ` in `orbit_sum`, for `d : Fin (n - 1)`. -/
noncomputable def coeffC (c : Fin n → Fin n → ℚ) (d : Fin (n - 1)) : ℚ :=
  ∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + d.1 = y.1 then c x y else 0

/-- `Ncount` at `toric^[t] σ`: shifting the base by `t` steps adds `t • 1` to the
index of the first stone.  Precisely, `Ncount d (toric^[t] σ)` counts
`Before (stone (w + t•1)) (stone (w + d + t•1)) σ` over `w`, which after
reindexing `w' = w + t•1` is `#{w' | Before (stone w') (stone (w' + d)) σ}`. -/
theorem Ncount_iterate (hn : 3 ≤ n) [NeZero (n - 1)] (σ : Equiv.Perm (Fin n)) (t : ℕ)
    (d : Fin (n - 1)) :
    Ncount d (toric^[t] σ) = Ncount d σ := by
  unfold Ncount
  apply Finset.card_bij (fun w _ => w + t • (1 : Fin (n - 1)))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h := (before_iter_stone' hn σ t w (w + d)).mp hw
    have e2 : (w + d) + t • (1 : Fin (n - 1)) = (w + t • (1 : Fin (n - 1))) + d := by abel
    rw [e2] at h
    exact h
  · intro w₁ _ w₂ _ h
    exact add_right_cancel h
  · intro w' hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    refine ⟨w' - t • (1 : Fin (n - 1)), ?_, by abel⟩
    have h := (before_iter_stone' hn σ t (w' - t • (1 : Fin (n - 1))))
      ((w' - t • (1 : Fin (n - 1))) + d)
    have e1 : (w' - t • (1 : Fin (n - 1))) + t • (1 : Fin (n - 1)) = w' := by abel
    have e2 : ((w' - t • (1 : Fin (n - 1))) + d) + t • (1 : Fin (n - 1)) = w' + d := by abel
    rw [e1, e2] at h
    exact h.mpr hw'

/-- `pairStat` is invariant under `toric^[n - 1]` (the off-period direction:
`(n - 1) • 1 = 0` in `Fin (n - 1)`, so `before_iter_stone'` at `t = n - 1` is the
identity on stone indices). -/
theorem pairStat_iterate_N (hn : 3 ≤ n) [NeZero (n - 1)] (c : Fin n → Fin n → ℚ)
    (σ : Equiv.Perm (Fin n)) :
    pairStat c (toric^[n - 1] σ) = pairStat c σ := by
  have hord : (n - 1) • (1 : Fin (n - 1)) = 0 := by
    apply Fin.ext
    rw [nsmul_one_val hn]
    simp
  unfold pairStat
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : 0 < x ∧ x < y ∧ Before x y (toric^[n - 1] σ)
  · rw [if_pos hxy]
    have hx0 : x ≠ 0 := fun hcon => by
      rw [hcon] at hxy
      exact lt_irrefl _ hxy.1
    have hy0 : y ≠ 0 := fun hcon => by
      rw [hcon] at hxy
      have hv : x.1 < (0 : Fin n).1 := hxy.2.1
      have e0 : (0 : Fin n).1 = 0 := rfl
      omega
    obtain ⟨u, hu⟩ := exists_stone x hx0
    obtain ⟨v, hv⟩ := exists_stone y hy0
    have h := (before_iter_stone' hn σ (n - 1) u v).mp (by rw [hu, hv]; exact hxy.2.2)
    rw [hord] at h
    simp only [add_zero] at h
    have hfull : 0 < x ∧ x < y ∧ Before x y σ := ⟨hxy.1, hxy.2.1, by rw [← hu, ← hv]; exact h⟩
    rw [if_pos hfull]
  · rw [if_neg hxy]
    by_cases hcond : 0 < x ∧ x < y
    · have hx0 : x ≠ 0 := fun hcon => by
        rw [hcon] at hcond
        exact lt_irrefl _ hcond.1
      have hy0 : y ≠ 0 := fun hcon => by
        rw [hcon] at hcond
        have hv : x.1 < (0 : Fin n).1 := hcond.2
        have e0 : (0 : Fin n).1 = 0 := rfl
        omega
      obtain ⟨u, hu⟩ := exists_stone x hx0
      obtain ⟨v, hv⟩ := exists_stone y hy0
      have hnot : ¬ Before (stone u) (stone v) σ := by
        intro hh
        apply hxy
        refine ⟨hcond.1, hcond.2, ?_⟩
        have h2 := (before_iter_stone' hn σ (n - 1) u v).mpr (by
          rw [hord]
          simpa using hh)
        rwa [hu, hv] at h2
      have hfull : ¬ (0 < x ∧ x < y ∧ Before x y σ) := fun hh => hnot (by rw [hu, hv]; exact hh.2.2)
      rw [if_neg hfull]
    · have hfull : ¬ (0 < x ∧ x < y ∧ Before x y σ) :=
        fun hh => hcond ⟨hh.1, hh.2.1⟩
      rw [if_neg hfull]


/-- `Ncount 0 σ = 0`. -/
theorem Ncount_zero [NeZero (n - 1)] (σ : Equiv.Perm (Fin n)) : Ncount 0 σ = 0 := by
  unfold Ncount
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro v _
  simp [Before]

/-- The value of `-d` for `d ≠ 0` in `Fin (n - 1)`. -/
theorem neg_val_of_ne [NeZero (n - 1)] {d : Fin (n - 1)} (hd : d ≠ 0) :
    (-d).1 = (n - 1) - d.1 := by
  have h1 : 1 ≤ d.1 := by
    rcases Nat.eq_zero_or_pos d.1 with hh | hh
    · exfalso; exact hd (Fin.ext hh)
    · exact hh
  have h2 := d.2
  rw [Fin.val_neg']
  exact Nat.mod_eq_of_lt (by omega)

/-- Block value for a symmetric coefficient family: if `coeffC c d = coeffC c (-d)`
for all `d ≠ 0`, every block sum of length `n - 1` equals
`(n - 1) * ((∑_{d ≠ 0} coeffC c d) / 2)`. -/
theorem block_symmetric (hn : 3 ≤ n) [NeZero (n - 1)] (c : Fin n → Fin n → ℚ)
    (hcond : ∀ d : Fin (n - 1), d ≠ 0 → coeffC c d = coeffC c (-d)) (σ : Equiv.Perm (Fin n)) :
    birkhoffSum toric (pairStat c) (n - 1) σ =
      ((n - 1 : ℕ) : ℚ) * ((∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
        coeffC c d) / 2) := by
  have hblock : birkhoffSum toric (pairStat c) (n - 1) σ =
      ∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ) := orbit_sum hn c σ
  have hcoeff : ∀ d : Fin (n - 1), coeffC c (-d) = coeffC c d := by
    intro d
    by_cases hd : d = 0
    · subst hd
      simp
    · exact (hcond d hd).symm
  have hreindex : (∑ d : Fin (n - 1), coeffC c (-d) * (Ncount (-d) σ : ℚ)) =
      ∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ) := by
    exact Fintype.sum_equiv (Equiv.neg (Fin (n - 1)))
      (fun d => coeffC c (-d) * (Ncount (-d) σ : ℚ))
      (fun d => coeffC c d * (Ncount d σ : ℚ)) (fun d => rfl)
  have h2S : 2 * (∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ)) =
      ∑ d : Fin (n - 1), coeffC c d * ((Ncount d σ : ℚ) + (Ncount (-d) σ : ℚ)) := by
    have h1 : (∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ)) +
        (∑ d : Fin (n - 1), coeffC c d * (Ncount (-d) σ : ℚ)) =
        2 * (∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ)) := by
      have h2 : (∑ d : Fin (n - 1), coeffC c d * (Ncount (-d) σ : ℚ)) =
          ∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ) := by
        calc (∑ d : Fin (n - 1), coeffC c d * (Ncount (-d) σ : ℚ))
            = ∑ d : Fin (n - 1), coeffC c (-d) * (Ncount (-d) σ : ℚ) := by
              apply Finset.sum_congr rfl
              intro d _
              rw [hcoeff d]
          _ = ∑ d : Fin (n - 1), coeffC c d * (Ncount d σ : ℚ) := hreindex
      rw [h2]
      ring
    rw [← h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    exact (mul_add _ _ _).symm
  have hsum : (∑ d : Fin (n - 1), coeffC c d * ((Ncount d σ : ℚ) + (Ncount (-d) σ : ℚ))) =
      ((n - 1 : ℕ) : ℚ) * (∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
        coeffC c d) := by
    have hfilter : (∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
          coeffC c d * ((Ncount d σ : ℚ) + (Ncount (-d) σ : ℚ))) =
        ∑ d : Fin (n - 1), coeffC c d * ((Ncount d σ : ℚ) + (Ncount (-d) σ : ℚ)) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro d _ hdnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hdnot
      subst hdnot
      simp [Ncount_zero σ]
    rw [← hfilter]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by
      simpa using (Finset.mem_filter.mp hd).2
    have hN : (Ncount d σ : ℚ) + (Ncount (-d) σ : ℚ) = ((n - 1 : ℕ) : ℚ) := by
      have h := Ncount_add_neg hn hd0 σ
      have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        have hh : n - 1 + 1 = n := by omega
        have h2 := congrArg (Nat.cast (R := ℚ)) hh
        push_cast at h2
        exact eq_sub_of_add_eq h2
      rw [hcast]
      exact h
    rw [hN]
    ring
  have key : 2 * birkhoffSum toric (pairStat c) (n - 1) σ =
      ((n - 1 : ℕ) : ℚ) * (∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
        coeffC c d) := by
    rw [hblock, h2S, hsum]
  linarith [key]


/-- The labelling whose stone word (labels `≠ 0` in position order) is given by
`w`: position `0` gets label `0`, position `r + 1` gets `stone (w r)`. -/
noncomputable def σOfWord (hn : 2 ≤ n) (w : Equiv.Perm (Fin (n - 1))) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i => if h : i.1 = 0 then 0 else stone (w ⟨i.1 - 1, by have h2 := i.2; omega⟩))
    (by
      constructor
      · intro a b hab
        dsimp only at hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by rw [ha, hb])
        · rw [dif_pos ha, dif_neg hb] at hab
          exact absurd hab.symm (stone_ne_zero _)
        · rw [dif_neg ha, dif_pos hb] at hab
          exact absurd hab (stone_ne_zero _)
        · rw [dif_neg ha, dif_neg hb] at hab
          have h2 : w ⟨a.1 - 1, by have h3 := a.2; omega⟩ =
              w ⟨b.1 - 1, by have h3 := b.2; omega⟩ := stone_inj hab
          have h3 := w.injective h2
          have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h3
          apply Fin.ext
          have ha1 : 1 ≤ a.1 := by omega
          have hb1 : 1 ≤ b.1 := by omega
          omega
      · intro z
        by_cases hz : z = 0
        · refine ⟨0, ?_⟩
          dsimp only
          rw [dif_pos (show (0 : Fin n).1 = 0 from rfl), hz]
        · obtain ⟨v, hv⟩ := exists_stone z hz
          refine ⟨⟨(w.symm v).1 + 1, by have h2 := (w.symm v).2; omega⟩, ?_⟩
          dsimp only
          have hpos : ¬ (⟨(w.symm v).1 + 1, by have h2 := (w.symm v).2; omega⟩ : Fin n).1 = 0 := by
            simp
          rw [dif_neg hpos]
          have e1 : (⟨(w.symm v).1 + 1 - 1, by have h2 := (w.symm v).2; omega⟩ : Fin (n - 1)) =
              w.symm v := Fin.ext (by simp)
          rw [e1, Equiv.apply_symm_apply, hv])

theorem σOfWord_apply_succ (hn : 2 ≤ n) (w : Equiv.Perm (Fin (n - 1))) (r : Fin (n - 1)) :
    σOfWord hn w ⟨r.1 + 1, by have h2 := r.2; omega⟩ = stone (w r) := by
  show (if h : (⟨r.1 + 1, by have h2 := r.2; omega⟩ : Fin n).1 = 0 then (0 : Fin n)
    else stone (w ⟨(⟨r.1 + 1, by have h2 := r.2; omega⟩ : Fin n).1 - 1, by
      have h2 := (⟨r.1 + 1, by have h3 := r.2; omega⟩ : Fin n).2; omega⟩)) = stone (w r)
  rw [dif_neg (by simp)]
  congr 2

theorem σOfWord_apply_zero (hn : 2 ≤ n) (w : Equiv.Perm (Fin (n - 1))) :
    σOfWord hn w 0 = 0 := by
  show (if h : (0 : Fin n).1 = 0 then (0 : Fin n)
    else stone (w ⟨(0 : Fin n).1 - 1, by have h2 := (0 : Fin n).2; omega⟩)) = 0
  rw [dif_pos (show (0 : Fin n).1 = 0 from rfl)]

/-- Position of a stone in `σOfWord w`. -/
theorem σOfWord_symm_stone (hn : 2 ≤ n) (w : Equiv.Perm (Fin (n - 1))) (v : Fin (n - 1)) :
    (σOfWord hn w).symm (stone v) = ⟨(w.symm v).1 + 1, by have h2 := (w.symm v).2; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  rw [σOfWord_apply_succ hn]
  exact congrArg stone (Equiv.apply_symm_apply w v).symm

/-- `Before` in `σOfWord w` is comparison of word ranks. -/
theorem before_σOfWord (hn : 2 ≤ n) (w : Equiv.Perm (Fin (n - 1))) (a b : Fin (n - 1)) :
    Before (stone a) (stone b) (σOfWord hn w) ↔ (w.symm a).1 < (w.symm b).1 := by
  unfold Before
  rw [σOfWord_symm_stone hn, σOfWord_symm_stone hn, Fin.lt_def]
  simp only [Fin.val_mk]
  omega

/-- `Ncount` as a sum of indicators. -/
theorem Ncount_eq_sum [NeZero (n - 1)] (d : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) :
    (Ncount d σ : ℚ) =
      ∑ v : Fin (n - 1), (if Before (stone v) (stone (v + d)) σ then (1 : ℚ) else 0) := by
  unfold Ncount
  exact (Finset.sum_boole _ Finset.univ).symm


/-- The rank permutation swapping the word positions of `u` and `u + e`. -/
noncomputable def wordSwap (w : Equiv.Perm (Fin (n - 1))) (u e : Fin (n - 1)) :
    Equiv.Perm (Fin (n - 1)) :=
  w * Equiv.swap (w.symm u) (w.symm (u + e))

theorem wordSwap_symm (w : Equiv.Perm (Fin (n - 1))) (u e : Fin (n - 1)) (a : Fin (n - 1)) :
    (wordSwap w u e).symm a =
      Equiv.swap (w.symm u) (w.symm (u + e)) (w.symm a) := by
  rw [Equiv.symm_apply_eq]
  unfold wordSwap
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self, Equiv.apply_symm_apply]

theorem wordSwap_symm_val (w : Equiv.Perm (Fin (n - 1))) (u e : Fin (n - 1)) (a : Fin (n - 1)) :
    ((wordSwap w u e).symm a).1 =
      if a = u then (w.symm (u + e)).1
      else if a = u + e then (w.symm u).1
      else (w.symm a).1 := by
  rw [wordSwap_symm]
  by_cases ha : a = u
  · subst ha
    rw [if_pos rfl, Equiv.swap_apply_left]
  · by_cases ha2 : a = u + e
    · subst ha2
      rw [if_neg ha, if_pos rfl, Equiv.swap_apply_right]
    · rw [if_neg ha, if_neg ha2]
      have hne1 : w.symm a ≠ w.symm u := fun hc => ha ((w.symm).injective hc)
      have hne2 : w.symm a ≠ w.symm (u + e) := fun hc => ha2 ((w.symm).injective hc)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]


/-- The effect of swapping adjacent stones `u, u + e` on `Ncount`:
only the pairs `(u, u+e)` (when `d = e`) and `(u+e, u)` (when `d = -e`) flip. -/
theorem Ncount_swap_adjacent (hn : 3 ≤ n) [NeZero (n - 1)] (hn2 : 2 ≤ n)
    (w : Equiv.Perm (Fin (n - 1))) {u e : Fin (n - 1)} (he : e ≠ 0)
    (hadj : (w.symm (u + e)).1 = (w.symm u).1 + 1) (d : Fin (n - 1)) :
    (Ncount d (σOfWord hn2 (wordSwap w u e)) : ℚ) =
    (Ncount d (σOfWord hn2 w) : ℚ) +
      (if d = e then (if Before (stone u) (stone (u + e)) (σOfWord hn2 w)
        then (-1 : ℚ) else 1) else 0) +
      (if d = -e then (if Before (stone (u + e)) (stone u) (σOfWord hn2 w)
        then (-1 : ℚ) else 1) else 0) := by
  have hne : u ≠ u + e := by
    intro hc
    have h2 : e = 0 := add_left_cancel (a := u) (b := e) (c := 0) (by rw [← hc, add_zero])
    exact he h2
  -- rank comparison after the swap, for a pair of stones `(a, b)` neither of which
  -- is `u` or `u + e` on the left, and `b` also avoiding both
  have hflip : ∀ a b : Fin (n - 1), a ≠ u → a ≠ u + e → b ≠ u → b ≠ u + e →
      (Before (stone a) (stone b) (σOfWord hn2 (wordSwap w u e)) ↔
        Before (stone a) (stone b) (σOfWord hn2 w)) := by
    intro a b ha1 ha2 hb1 hb2
    rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
      if_neg ha1, if_neg ha2, if_neg hb1, if_neg hb2]
  -- the two special indicators in the swapped sum
  have hspec_e : (if Before (stone u) (stone (u + e)) (σOfWord hn2 (wordSwap w u e))
        then (1 : ℚ) else 0) =
      1 - (if Before (stone u) (stone (u + e)) (σOfWord hn2 w) then (1 : ℚ) else 0) := by
    have hiff : (Before (stone u) (stone (u + e)) (σOfWord hn2 (wordSwap w u e)) ↔
        ¬ Before (stone u) (stone (u + e)) (σOfWord hn2 w)) := by
      have hne2 : u + e ≠ u := fun hc => hne hc.symm
      rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
        if_pos rfl, if_neg hne2, if_pos rfl]
      omega
    by_cases hc : Before (stone u) (stone (u + e)) (σOfWord hn2 (wordSwap w u e))
    · rw [if_pos hc, if_neg (fun hh => (hiff.mp hc) hh)]
      norm_num
    · have hnot : Before (stone u) (stone (u + e)) (σOfWord hn2 w) := by
        by_contra hcon
        exact hc (hiff.mpr hcon)
      rw [if_neg hc, if_pos hnot]
      norm_num
  -- The indicator at `v = u + e` is unchanged unless `d = -e`, in which case it flips.
  have hspec_ne : ∀ d : Fin (n - 1), d = -e →
      (if Before (stone (u + e)) (stone (u + e + d)) (σOfWord hn2 (wordSwap w u e))
        then (1 : ℚ) else 0) =
      1 - (if Before (stone (u + e)) (stone (u + e + d)) (σOfWord hn2 w) then (1 : ℚ) else 0) := by
    intro d hd_eq
    by_cases hb1 : u + e + d = u
    · have hd : d = -e := by
        have h3 := congrArg (fun z => z + (-(u + e))) hb1
        have e1 : (u + e + d) + (-(u + e)) = d := by abel
        have e2 : u + (-(u + e)) = -e := by abel
        rw [e1, e2] at h3
        exact h3
      subst hd
      have e1 : u + e + -e = u := by abel
      rw [e1]
      have hiff : (Before (stone (u + e)) (stone u) (σOfWord hn2 (wordSwap w u e)) ↔
          ¬ Before (stone (u + e)) (stone u) (σOfWord hn2 w)) := by
        have hne2 : u + e ≠ u := fun hc => hne hc.symm
        rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
          if_neg hne2, if_pos rfl, if_pos rfl]
        omega
      by_cases hc : Before (stone (u + e)) (stone u) (σOfWord hn2 (wordSwap w u e))
      · have hnot : ¬ Before (stone (u + e)) (stone u) (σOfWord hn2 w) := hiff.mp hc
        rw [if_pos hc, if_neg hnot]
        norm_num
      · have hnot : Before (stone (u + e)) (stone u) (σOfWord hn2 w) := by
          by_contra hcon
          exact hc (hiff.mpr hcon)
        rw [if_neg hc, if_pos hnot]
        norm_num
    · exfalso
      apply hb1
      rw [hd_eq]
      abel
  have hne2 : u + e ≠ u := fun hc => hne hc.symm
  have hval_ne : ∀ {x y : Fin (n - 1)}, x ≠ y → (w.symm x).1 ≠ (w.symm y).1 := by
    intro x y hxy hvals
    exact hxy ((w.symm).injective (Fin.ext hvals))
  -- one special stone against an outside stone: the comparison is preserved,
  -- since the swapped ranks are adjacent
  have hleft_u : ∀ b : Fin (n - 1), b ≠ u → b ≠ u + e →
      (Before (stone u) (stone b) (σOfWord hn2 (wordSwap w u e)) ↔
        Before (stone u) (stone b) (σOfWord hn2 w)) := by
    intro b hb1 hb2
    have hv : (w.symm b).1 ≠ (w.symm (u + e)).1 := hval_ne hb2
    have hv2 : (w.symm b).1 ≠ (w.symm u).1 := hval_ne hb1
    rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
      if_pos rfl, if_neg hb1, if_neg hb2]
    omega
  have hleft_ue : ∀ b : Fin (n - 1), b ≠ u → b ≠ u + e →
      (Before (stone (u + e)) (stone b) (σOfWord hn2 (wordSwap w u e)) ↔
        Before (stone (u + e)) (stone b) (σOfWord hn2 w)) := by
    intro b hb1 hb2
    have hv : (w.symm b).1 ≠ (w.symm u).1 := hval_ne hb1
    have hv2 : (w.symm b).1 ≠ (w.symm (u + e)).1 := hval_ne hb2
    rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
      if_neg hne2, if_pos rfl, if_neg hb1, if_neg hb2]
    omega
  have hright_u : ∀ a : Fin (n - 1), a ≠ u → a ≠ u + e →
      (Before (stone a) (stone u) (σOfWord hn2 (wordSwap w u e)) ↔
        Before (stone a) (stone u) (σOfWord hn2 w)) := by
    intro a ha1 ha2
    have hv : (w.symm a).1 ≠ (w.symm u).1 := hval_ne ha1
    have hv2 : (w.symm a).1 ≠ (w.symm (u + e)).1 := hval_ne ha2
    rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
      if_neg ha1, if_neg ha2, if_pos rfl]
    omega
  have hright_ue : ∀ a : Fin (n - 1), a ≠ u → a ≠ u + e →
      (Before (stone a) (stone (u + e)) (σOfWord hn2 (wordSwap w u e)) ↔
        Before (stone a) (stone (u + e)) (σOfWord hn2 w)) := by
    intro a ha1 ha2
    have hv : (w.symm a).1 ≠ (w.symm (u + e)).1 := hval_ne ha2
    have hv2 : (w.symm a).1 ≠ (w.symm u).1 := hval_ne ha1
    rw [before_σOfWord hn2, before_σOfWord hn2, wordSwap_symm_val, wordSwap_symm_val,
      if_neg ha1, if_neg ha2, if_neg hne2, if_pos rfl]
    omega
  -- the term at `v = u`
  have hs1 : (if Before (stone u) (stone (u + d)) (σOfWord hn2 (wordSwap w u e))
        then (1 : ℚ) else 0) =
      (if Before (stone u) (stone (u + d)) (σOfWord hn2 w) then (1 : ℚ) else 0) +
        (if d = e then (if Before (stone u) (stone (u + e)) (σOfWord hn2 w)
          then (-1 : ℚ) else 1) else 0) := by
    by_cases hd : d = e
    · rw [hd, hspec_e]
      by_cases hc : Before (stone u) (stone (u + e)) (σOfWord hn2 w)
      · rw [if_pos hc, if_pos hc, if_pos rfl]; norm_num
      · rw [if_neg hc, if_neg hc, if_pos rfl]; norm_num
    · rw [if_neg hd]
      simp only [add_zero]
      by_cases hd0 : d = 0
      · subst hd0
        rw [add_zero]
        have hf1 : ¬ Before (stone u) (stone u) (σOfWord hn2 (wordSwap w u e)) := by
          unfold Before
          exact lt_irrefl _
        have hf2 : ¬ Before (stone u) (stone u) (σOfWord hn2 w) := by
          unfold Before
          exact lt_irrefl _
        rw [if_neg hf1, if_neg hf2]
      · have hb1 : u + d ≠ u := by
          intro hc
          exact hd0 (add_left_cancel (a := u) (b := d) (c := 0) (by rw [add_zero]; exact hc))
        have hb2 : u + d ≠ u + e := by
          intro hc
          exact hd (add_left_cancel hc)
        have hiff := hleft_u (u + d) hb1 hb2
        by_cases hc : Before (stone u) (stone (u + d)) (σOfWord hn2 (wordSwap w u e))
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]
  -- the term at `v = u + e`
  have hs2 : (if Before (stone (u + e)) (stone (u + e + d)) (σOfWord hn2 (wordSwap w u e))
        then (1 : ℚ) else 0) =
      (if Before (stone (u + e)) (stone (u + e + d)) (σOfWord hn2 w) then (1 : ℚ) else 0) +
        (if d = -e then (if Before (stone (u + e)) (stone u) (σOfWord hn2 w)
          then (-1 : ℚ) else 1) else 0) := by
    by_cases hd : d = -e
    · rw [hspec_ne d hd]
      have e1 : u + e + d = u := by rw [hd]; abel
      rw [e1, if_pos hd]
      by_cases hc : Before (stone (u + e)) (stone u) (σOfWord hn2 w)
      · rw [if_pos hc, if_pos hc]; norm_num
      · rw [if_neg hc, if_neg hc]; norm_num
    · rw [if_neg hd]
      simp only [add_zero]
      by_cases hd0 : d = 0
      · subst hd0
        rw [add_zero]
        have hf1 : ¬ Before (stone (u + e)) (stone (u + e)) (σOfWord hn2 (wordSwap w u e)) := by
          unfold Before
          exact lt_irrefl _
        have hf2 : ¬ Before (stone (u + e)) (stone (u + e)) (σOfWord hn2 w) := by
          unfold Before
          exact lt_irrefl _
        rw [if_neg hf1, if_neg hf2]
      · have hb1 : u + e + d ≠ u := by
          intro hc
          apply hd
          have h3 := congrArg (fun z => z + (-(u + e))) hc
          have e1 : (u + e + d) + (-(u + e)) = d := by abel
          have e2 : u + (-(u + e)) = -e := by abel
          rw [e1, e2] at h3
          exact h3
        have hb2 : u + e + d ≠ u + e := by
          intro hc
          exact hd0 (add_left_cancel (a := u + e) (b := d) (c := 0)
            (by rw [add_zero]; exact hc))
        have hiff := hleft_ue (u + e + d) hb1 hb2
        by_cases hc : Before (stone (u + e)) (stone (u + e + d)) (σOfWord hn2 (wordSwap w u e))
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]
  -- every other term is unchanged
  have hmain : ∀ v : Fin (n - 1), v ≠ u → v ≠ u + e →
      (if Before (stone v) (stone (v + d)) (σOfWord hn2 (wordSwap w u e)) then (1 : ℚ) else 0) =
        (if Before (stone v) (stone (v + d)) (σOfWord hn2 w) then (1 : ℚ) else 0) := by
    intro v hv1 hv2
    by_cases hb1 : v + d = u
    · rw [hb1]
      have hiff := hright_u v hv1 hv2
      by_cases hc : Before (stone v) (stone u) (σOfWord hn2 (wordSwap w u e))
      · rw [if_pos hc, if_pos (hiff.mp hc)]
      · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]
    · by_cases hb2 : v + d = u + e
      · rw [hb2]
        have hiff := hright_ue v hv1 hv2
        by_cases hc : Before (stone v) (stone (u + e)) (σOfWord hn2 (wordSwap w u e))
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]
      · have hiff := hflip v (v + d) hv1 hv2 hb1 hb2
        by_cases hc : Before (stone v) (stone (v + d)) (σOfWord hn2 (wordSwap w u e))
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]
  -- split the sum at `u` and `u + e`
  have hsplit : ∀ g : Fin (n - 1) → ℚ, (∑ v, g v) =
      g u + g (u + e) + ∑ v ∈ (Finset.univ.erase u).erase (u + e), g v := by
    intro g
    have step1 : (∑ v, g v) = g u + ∑ v ∈ Finset.univ.erase u, g v :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ u)).symm
    have hmem : u + e ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ _⟩
    have step2 : (∑ v ∈ Finset.univ.erase u, g v) =
        g (u + e) + ∑ v ∈ (Finset.univ.erase u).erase (u + e), g v :=
      (Finset.add_sum_erase (Finset.univ.erase u) g hmem).symm
    rw [step1, step2]
    ring
  have hrest : (∑ v ∈ (Finset.univ.erase u).erase (u + e),
        (if Before (stone v) (stone (v + d)) (σOfWord hn2 (wordSwap w u e)) then (1 : ℚ) else 0)) =
      ∑ v ∈ (Finset.univ.erase u).erase (u + e),
        (if Before (stone v) (stone (v + d)) (σOfWord hn2 w) then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv2 : v ≠ u + e := (Finset.mem_erase.mp hv).1
    have hv1 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    exact hmain v hv1 hv2
  rw [Ncount_eq_sum, Ncount_eq_sum, hsplit, hsplit, hs1, hs2, hrest]
  ring

/-- Complete classification of homomesic combinations of the pair statistics on the labels `≠ 0`. -/
theorem pair_combination_homomesic_iff (hn : 3 ≤ n) (c : Fin n → Fin n → ℚ) :
    (∃ μ, IsHomomesic toric (fun σ : Equiv.Perm (Fin n) =>
        ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then c x y else 0) μ) ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 →
        (∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + d = y.1 then c x y else 0) =
          ∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + (n - 1 - d) = y.1 then c x y else 0 := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  constructor
  · -- Only-if: compare the block sums at two words differing by one adjacent swap.
    rintro ⟨μ, hμ⟩
    intro d0 hd1 hd2
    have hf : ∀ a : Equiv.Perm (Fin n),
        (fun σ : Equiv.Perm (Fin n) =>
          ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then c x y else 0) (toric^[n - 1] a) =
          (fun σ : Equiv.Perm (Fin n) =>
            ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then c x y else 0) a :=
      fun a => pairStat_iterate_N hn c a
    set e : Fin (n - 1) := ⟨d0, by omega⟩ with he_def
    have he_ne : e ≠ 0 := by
      intro hc
      have hv := congrArg Fin.val hc
      rw [he_def, Fin.val_zero] at hv
      exact (by omega : d0 ≠ 0) hv
    set u : Fin (n - 1) := 0 with hu_def
    set w : Equiv.Perm (Fin (n - 1)) := Equiv.swap e ⟨1, by omega⟩ with hw_def
    have h0e : (0 : Fin (n - 1)) ≠ e := by
      intro hc
      have hv := congrArg Fin.val hc
      rw [Fin.val_zero, he_def] at hv
      exact (by omega : d0 ≠ 0) hv.symm
    have h01 : (0 : Fin (n - 1)) ≠ ⟨1, by omega⟩ := by
      intro hc
      have hv := congrArg Fin.val hc
      rw [Fin.val_zero] at hv
      exact absurd hv (by norm_num)
    have hw1 : (w.symm u).1 = 0 := by
      rw [hw_def, Equiv.symm_swap, hu_def, Equiv.swap_apply_of_ne_of_ne h0e h01, Fin.val_zero]
    have hw2 : (w.symm (u + e)).1 = 1 := by
      rw [hw_def, Equiv.symm_swap, hu_def, zero_add, Equiv.swap_apply_left]
    have hadj : (w.symm (u + e)).1 = (w.symm u).1 + 1 := by rw [hw1, hw2]
    have hb := block_of_isHomomesic hf hμ (σOfWord hn2 w)
    have hbs := block_of_isHomomesic hf hμ (σOfWord hn2 (wordSwap w u e))
    rw [orbit_sum hn c] at hb hbs
    have hcoef : ∀ d : Fin (n - 1), coeffC c d =
        ∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + d.1 = y.1 then c x y else 0 :=
      fun d => rfl
    simp only [← hcoef] at hb hbs
    have hb1 : Before (stone u) (stone (u + e)) (σOfWord hn2 w) := by
      rw [before_σOfWord hn2, hw1, hw2]
      exact Nat.one_pos
    have hb2 : ¬ Before (stone (u + e)) (stone u) (σOfWord hn2 w) := by
      rw [before_σOfWord hn2, hw1, hw2]
      omega
    have hterm : ∀ d' : Fin (n - 1),
        coeffC c d' * ((Ncount d' (σOfWord hn2 (wordSwap w u e)) : ℚ) -
          (Ncount d' (σOfWord hn2 w) : ℚ)) =
          coeffC c d' * ((if d' = e then (-1 : ℚ) else 0) +
            (if d' = -e then (1 : ℚ) else 0)) := by
      intro d'
      have hswap := Ncount_swap_adjacent hn hn2 w he_ne hadj d'
      rw [hswap, if_pos hb1, if_neg hb2]
      ring
    have hsingle : ∀ (a : Fin (n - 1)) (v : ℚ),
        (∑ d' : Fin (n - 1), coeffC c d' * (if d' = a then v else 0)) = coeffC c a * v := by
      intro a v
      rw [Finset.sum_eq_single a
        (fun b _ hb => by rw [if_neg hb, mul_zero]) (by simp), if_pos rfl]
    have hsum' : (∑ d' : Fin (n - 1), coeffC c d' *
          ((Ncount d' (σOfWord hn2 (wordSwap w u e)) : ℚ) -
            (Ncount d' (σOfWord hn2 w) : ℚ))) =
        coeffC c (-e) - coeffC c e := by
      have h1 : (∑ d' : Fin (n - 1), coeffC c d' *
            ((Ncount d' (σOfWord hn2 (wordSwap w u e)) : ℚ) -
              (Ncount d' (σOfWord hn2 w) : ℚ))) =
          ∑ d' : Fin (n - 1), coeffC c d' *
            ((if d' = e then (-1 : ℚ) else 0) + (if d' = -e then (1 : ℚ) else 0)) :=
        Finset.sum_congr rfl fun d' _ => hterm d'
      rw [h1]
      have hdist : ∀ d' : Fin (n - 1), coeffC c d' *
            ((if d' = e then (-1 : ℚ) else 0) + (if d' = -e then (1 : ℚ) else 0)) =
          coeffC c d' * (if d' = e then (-1 : ℚ) else 0) +
            coeffC c d' * (if d' = -e then (1 : ℚ) else 0) :=
        fun d' => mul_add _ _ _
      rw [Finset.sum_congr rfl (fun d' _ => hdist d'), Finset.sum_add_distrib,
        hsingle e (-1), hsingle (-e) 1]
      ring
    have hdiff2 : (∑ d' : Fin (n - 1), coeffC c d' *
          ((Ncount d' (σOfWord hn2 (wordSwap w u e)) : ℚ) -
            (Ncount d' (σOfWord hn2 w) : ℚ))) = 0 := by
      have h2 : (∑ d' : Fin (n - 1), coeffC c d' *
            ((Ncount d' (σOfWord hn2 (wordSwap w u e)) : ℚ) -
              (Ncount d' (σOfWord hn2 w) : ℚ))) =
          ∑ d' : Fin (n - 1), (coeffC c d' * (Ncount d' (σOfWord hn2 (wordSwap w u e)) : ℚ) -
            coeffC c d' * (Ncount d' (σOfWord hn2 w) : ℚ)) :=
        Finset.sum_congr rfl fun d' _ => mul_sub _ _ _
      rw [h2, Finset.sum_sub_distrib, hb, hbs]
      simp
    have hCe : coeffC c e = coeffC c (-e) := by linarith [hsum', hdiff2]
    unfold coeffC at hCe
    rw [neg_val_of_ne he_ne] at hCe
    simpa [he_def] using hCe
  · -- If: the coefficient symmetry makes every block sum constant.
    intro hcond
    have hsymm : ∀ d : Fin (n - 1), d ≠ 0 → coeffC c d = coeffC c (-d) := by
      intro d hd
      have hd1 : 1 ≤ d.1 := by
        by_contra hlt
        push_neg at hlt
        have hz : d.1 = (0 : Fin (n - 1)).1 := by
          show d.1 = (0 : Fin (n - 1)).1
          have e0 : (0 : Fin (n - 1)).1 = 0 := rfl
          omega
        exact hd (Fin.ext hz)
      have hd2 : d.1 ≤ n - 2 := by have h3 := d.2; omega
      have h := hcond d.1 hd1 hd2
      unfold coeffC
      rw [neg_val_of_ne hd]
      exact h
    refine ⟨(∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0), coeffC c d) / 2, ?_⟩
    apply isHomomesic_of_block toric_injective (by omega : 0 < n - 1)
    intro a
    exact block_symmetric hn c hsymm a

/-- The antipodal pair statistic for odd `n = 2m + 1` is homomesic with average `1 / 2`. -/
theorem before_antipode_homomesic {m : ℕ} (hm : 1 ≤ m) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin (2 * m + 1)) =>
      if Before ⟨1, by omega⟩ ⟨m + 1, by omega⟩ σ then 1 else 0) (1 / 2) := by
  have hn : 3 ≤ 2 * m + 1 := by omega
  haveI : NeZero (2 * m + 1 - 1) := ⟨by omega⟩
  haveI : NeZero (2 * m) := ⟨by omega⟩
  set u : Fin (2 * m) := 0 with hu_def
  set d : Fin (2 * m) := ⟨m, by omega⟩ with hd_def
  have hu1 : u.1 = 0 := rfl
  have hd1 : d.1 = m := rfl
  have he1 : (⟨1, by omega⟩ : Fin (2 * m + 1)) = stone u := by
    apply Fin.ext
    show 1 = u.1 + 1
    rw [hu1]
  have he2 : (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) = stone (u + d) := by
    apply Fin.ext
    show m + 1 = (u + d).1 + 1
    rw [Fin.val_add, hu1, hd1, Nat.mod_eq_of_lt (show 0 + m < 2 * m by omega)]
    omega
  have hd0 : d ≠ 0 := by
    intro hc
    have hv := congrArg Fin.val hc
    rw [hd1, Fin.val_zero] at hv
    omega
  have hnegd : -d = d := by
    apply Fin.ext
    have h1 : (-d).1 = (2 * m) - d.1 := neg_val_of_ne (n := 2 * m + 1) hd0
    show (-d).1 = d.1
    rw [h1, hd1]
    omega
  have hprop : ∀ τ : Equiv.Perm (Fin (2 * m + 1)),
      (Before ⟨1, by omega⟩ ⟨m + 1, by omega⟩ τ ↔ Before (stone u) (stone (u + d)) τ) := by
    intro τ
    rw [he1, he2]
  apply isHomomesic_of_block toric_injective (show 0 < 2 * m by omega)
  intro σ
  unfold birkhoffSum
  dsimp only
  have hterm : ∀ t : ℕ,
      (if Before ⟨1, by omega⟩ ⟨m + 1, by omega⟩ (toric^[t] σ) then (1 : ℚ) else 0) =
        (if Before (stone u) (stone (u + d)) (toric^[t] σ) then (1 : ℚ) else 0) :=
    fun t => if_congr (hprop (toric^[t] σ)) rfl rfl
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  have hpair := orbit_sum_pair hn σ u d
  simp only [show (2 * m + 1) - 1 = 2 * m from by omega] at hpair
  rw [hpair]
  have hnd := Ncount_add_neg hn hd0 σ
  rw [hnegd] at hnd
  have ecast : ((2 * m + 1 : ℕ) : ℚ) - 1 = 2 * (m : ℚ) := by
    push_cast
    ring
  rw [ecast] at hnd
  have ecast2 : ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) := by push_cast; ring
  rw [ecast2]
  linarith [hnd]

/-- Gaussian sum over `Fin` values, in `ℚ`. -/
theorem sum_range_cast (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The quadratic sum `∑_{k < m} k (m - k) = m (m - 1) (m + 1) / 6`, in `ℚ`. -/
theorem sum_range_mul_sub (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) * ((m : ℚ) - k)) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ k ∈ Finset.range m, (k : ℚ) * (((m + 1 : ℕ) : ℚ) - (k : ℚ))) =
        (∑ k ∈ Finset.range m, (k : ℚ) * ((m : ℚ) - k)) +
          ∑ k ∈ Finset.range m, (k : ℚ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [hsplit, ih, sum_range_cast]
    push_cast
    ring

/-- The coefficient for the weight `y - x`: `coeffC` at difference `d` is `d.1 * (n - 1 - d.1)`. -/
theorem coeffC_quadratic (hn : 3 ≤ n) [NeZero (n - 1)] (d : Fin (n - 1)) :
    coeffC (fun x y : Fin n => ((y.1 : ℚ) - x.1)) d =
      (d.1 : ℚ) * (((n - 1) - d.1 : ℕ) : ℚ) := by
  have hinner : ∀ x : Fin n,
      (∑ y : Fin n, if 0 < x ∧ x.1 + d.1 = y.1 then ((y.1 : ℚ) - x.1) else 0) =
        if 1 ≤ x.1 ∧ x.1 + d.1 < n then (d.1 : ℚ) else 0 := by
    intro x
    by_cases hx : 1 ≤ x.1 ∧ x.1 + d.1 < n
    · rw [if_pos hx]
      have hx0 : 0 < x := Fin.lt_def.mpr (by
        have e0 : (0 : Fin n).1 = 0 := rfl
        omega)
      set y0 : Fin n := ⟨x.1 + d.1, hx.2⟩ with hy0_def
      have hval : (∑ y : Fin n, if 0 < x ∧ x.1 + d.1 = y.1 then ((y.1 : ℚ) - x.1) else 0) =
          (if 0 < x ∧ x.1 + d.1 = y0.1 then ((y0.1 : ℚ) - x.1) else 0) := by
        apply Finset.sum_eq_single y0
        · intro y _ hyne
          rw [if_neg]
          intro hcond
          exact hyne (Fin.ext hcond.2.symm)
        · simp
      rw [hval, if_pos ⟨hx0, rfl⟩]
      show ((y0.1 : ℚ) - x.1) = (d.1 : ℚ)
      have e0 : y0.1 = x.1 + d.1 := rfl
      rw [e0]
      push_cast
      ring
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro hcond
      apply hx
      constructor
      · have hh := hcond.1
        rw [Fin.lt_def, Fin.val_zero] at hh
        omega
      · rw [hcond.2]
        exact y.2
  unfold coeffC
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : Fin n => 1 ≤ x.1 ∧ x.1 + d.1 < n).card =
      n - 1 - d.1 := by
    have step : (Finset.univ.filter fun x : Fin n => 1 ≤ x.1 ∧ x.1 + d.1 < n).card =
        ((Finset.range n).filter fun j => 1 ≤ j ∧ j + d.1 < n).card := by
      apply Finset.card_bij (fun x _ => x.1)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨x.2, hx.1, hx.2⟩
      · intro x _ y _ h
        exact Fin.ext h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨⟨j, hj.1⟩, by simp [hj.2.1, hj.2.2], rfl⟩
    rw [step]
    have hset : (Finset.range n).filter (fun j => 1 ≤ j ∧ j + d.1 < n) =
        Finset.Ico 1 (n - d.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hd2 := d.2
      omega
    rw [hset, Nat.card_Ico]
    have hd2 := d.2
    omega
  rw [hcard]
  ring

/-- The sum of `y - x` over the pairs of labels `2 ≤ x < y` with `x` to the left of `y`. -/
theorem noninversion_sum_homomesic (hn : 3 ≤ n) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) =>
      ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then ((y.1 : ℚ) - x.1) else 0)
      ((n : ℚ) * (n - 1) * (n - 2) / 12) := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have hsymm : ∀ d : Fin (n - 1), d ≠ 0 →
      coeffC (fun x y : Fin n => ((y.1 : ℚ) - x.1)) d =
        coeffC (fun x y : Fin n => ((y.1 : ℚ) - x.1)) (-d) := by
    intro d hd
    have hd2 := d.2
    have hd1 : 1 ≤ d.1 := by
      by_contra hlt
      push_neg at hlt
      have hz : d.1 = (0 : Fin (n - 1)).1 := by
        show d.1 = (0 : Fin (n - 1)).1
        have e0 : (0 : Fin (n - 1)).1 = 0 := rfl
        omega
      exact hd (Fin.ext hz)
    rw [coeffC_quadratic hn d, coeffC_quadratic hn (-d), neg_val_of_ne hd]
    have e1 : (n - 1) - ((n - 1) - d.1) = d.1 := by omega
    rw [e1]
    ring
  have hμ : ((∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
        coeffC (fun x y : Fin n => ((y.1 : ℚ) - x.1)) d) / 2) =
      (n : ℚ) * (n - 1) * (n - 2) / 12 := by
    have step : (∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
          coeffC (fun x y : Fin n => ((y.1 : ℚ) - x.1)) d) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
          (d.1 : ℚ) * (((n - 1) - d.1 : ℕ) : ℚ) :=
      Finset.sum_congr rfl fun d _ => coeffC_quadratic hn d
    have hfull : (∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0),
          (d.1 : ℚ) * (((n - 1) - d.1 : ℕ) : ℚ)) =
        ∑ d : Fin (n - 1), (d.1 : ℚ) * (((n - 1) - d.1 : ℕ) : ℚ) := by
      have h0 : ((0 : Fin (n - 1)).1 : ℚ) * (((n - 1) - (0 : Fin (n - 1)).1 : ℕ) : ℚ) = 0 := by
        rw [show ((0 : Fin (n - 1)).1) = 0 from rfl]
        simp
      have h1 := Finset.add_sum_erase Finset.univ
        (fun d : Fin (n - 1) => (d.1 : ℚ) * (((n - 1) - d.1 : ℕ) : ℚ)) (Finset.mem_univ 0)
      have h2 : Finset.univ.erase 0 =
          Finset.univ.filter (fun d : Fin (n - 1) => d ≠ 0) := by
        ext x
        simp
      rw [h0, h2] at h1
      simpa using h1
    have hrange : (∑ d : Fin (n - 1), (d.1 : ℚ) * (((n - 1) - d.1 : ℕ) : ℚ)) =
        ∑ k ∈ Finset.range (n - 1), (k : ℚ) * (((n - 1 : ℕ) : ℚ) - (k : ℚ)) := by
      have himg : Finset.univ.image Fin.val = Finset.range (n - 1) := Finset.image_fin_univ
      rw [← himg]
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_sub (show k.1 ≤ n - 1 by have h3 := k.2; omega)]
    rw [step, hfull, hrange, sum_range_mul_sub]
    have hcast : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    ring
  apply isHomomesic_of_block toric_injective (by omega : 0 < n - 1)
  intro a
  rw [← hμ]
  exact block_symmetric hn _ hsymm a

end ToricPromotionPath
