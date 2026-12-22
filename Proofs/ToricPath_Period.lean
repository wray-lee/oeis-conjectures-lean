import Proofs.ToricPath_Basic
import Proofs.ToricPath_Pairs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! Period of toric promotion on the path: every orbit has length `n - 1`.

Sweep grouping: expand `toric^[n-1]` into `n (n-1)` toggle steps
`0, 1, ..., n-1, 0, 1, ...`.  The state after `k` steps is
`σk k σ = prefixPerm (k % n) (toric^[k / n] σ)`.  The stone token originally
labelled `x ≠ 0` then carries label `tokLab k x = cur (k % n) (down^[k / n] x)`
(the coin token `0` carries label `k % n`).  At step `k` with `k % n ≠ n - 1`
the visited token is the one with `tokLab k x = k % n + 1`; writing its
word-rank as `p`, the coin gap (number of stones before the coin token)
is sent to `Equiv.swap ⟨p, _⟩ ⟨p+1, _⟩` applied to it.  The visited token's
rank is independent of the sweep, so every sweep acts on the gap by the
same permutation `cσ`, a product of all `n-1` path-edge swaps.  We show
`cσ` is an `n`-cycle (induction on the number of edges, using
`Equiv.Perm.IsCycle.swap_mul`), hence `cσ^n = 1`.  After `n` sweeps the
state is `σ` again.  The transfer lemma (`before_iter_stone`) gives
`(n-1) ∣ L` for every period `L`, and `Function.minimalPeriod_dvd` finishes. -/

namespace ToricPromotionPath

variable {n : ℕ} [NeZero n]

open Finset Function

/-- State after `k` steps of the infinite periodic toggle sequence
`0, 1, ..., n-1, 0, 1, ...`, starting from `σ`. -/
def σk (k : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  prefixPerm (k % n) (toric^[k / n] σ)

/-- Current label of token `x` after `k` steps.  For `x = 0` (the coin
token) this is `k % n`; for a stone token `x ≠ 0` it is
`cur (k % n) (down^[k / n] x)`. -/
def tokLab (k : ℕ) (x : Fin n) : Fin n :=
  if x = 0 then ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩
  else cur (k % n) (down^[k / n] x)

theorem σk_zero (σ : Equiv.Perm (Fin n)) : σk 0 σ = σ := by
  simp [σk, prefix_zero]

theorem tokLab_zero (x : Fin n) : tokLab 0 x = x := by
  by_cases hx : x = 0
  · subst hx
    simp [tokLab]
  · have h1 : ¬ x.1 ≤ 0 := by
      have h2 : x.1 ≠ 0 := fun hh => hx (Fin.ext hh)
      omega
    simp [tokLab, hx, cur, h1]

/-- Inside a round, division and remainder increment simply. -/
theorem div_succ_mid {k m : ℕ} (hm : 0 < m) (hk : k % m + 1 < m) :
    (k + 1) / m = k / m ∧ (k + 1) % m = k % m + 1 := by
  have h1 : m * (k / m) + (k % m) = k := Nat.div_add_mod k m
  have h2 : k % m < m := Nat.mod_lt _ hm
  have hdiv : (k + 1) / m = k / m := by
    apply Nat.div_eq_of_lt_le
    · have h5 : (k / m) * m ≤ k + 1 := by
        have h6 : (k / m) * m + (k % m) = k := by rw [mul_comm]; exact h1
        omega
      exact h5
    · have h3 : k + 1 < (k / m + 1) * m := by
        have h6 : (k / m) * m + (k % m) = k := by rw [mul_comm]; exact h1
        have h7 : (k / m + 1) * m = (k / m) * m + m := by ring
        rw [h7]
        omega
      exact h3
  have hmod : (k + 1) % m = k % m + 1 := by
    have h1' : m * ((k + 1) / m) + ((k + 1) % m) = k + 1 := Nat.div_add_mod (k + 1) m
    rw [hdiv] at h1'
    omega
  exact ⟨hdiv, hmod⟩

/-- One step of the state inside a round (`k % n + 1 < n`): the next toggle
is `⟨k % n, _⟩`, via `prefix_succ`. -/
theorem σk_succ_mid (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k % n + 1 < n) :
    σk (k + 1) σ = toggle ⟨k % n, by omega⟩ (σk k σ) := by
  have h := div_succ_mid hn hk
  unfold σk
  rw [h.1, h.2, prefix_succ (by omega : k % n < n)]

/-- Iterating `down` keeps a nonzero label nonzero (`down` maps `1` to
`n - 1 ≠ 0` and `x ≥ 2` to `x - 1 ≥ 1`). -/
theorem down_iter_ne_zero (hn : 3 ≤ n) (t : ℕ) {x : Fin n} (hx : x ≠ 0) :
    down^[t] x ≠ 0 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hne : down^[t] x ≠ 0 := ih hx
    have hdown : down (down^[t] x) =
        if down^[t] x = 1 then (-1 : Fin n) else down^[t] x - 1 := rfl
    rw [hdown]
    by_cases h3 : down^[t] x = 1
    · rw [if_pos h3, neg_one_eq (by omega : 2 ≤ n)]
      intro hc
      have hv := congrArg Fin.val hc
      have h4 : (⟨n - 1, by omega⟩ : Fin n).1 = n - 1 := rfl
      rw [h4] at hv
      simp at hv
      omega
    · rw [if_neg h3]
      intro hc
      have hv : ((down^[t] x - 1 : Fin n)).1 = 0 := by
        have h8 := congrArg Fin.val hc
        simpa using h8
      rw [Fin.val_sub_one_of_ne_zero hne] at hv
      have h6 : (1 : Fin n).1 = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have h7 : 1 ≤ (down^[t] x).1 := Nat.pos_of_ne_zero (fun hh => hne (Fin.ext hh))
      have h5 : (down^[t] x).1 = (1 : Fin n).1 := by omega
      exact h3 (Fin.ext h5)

/-- One step of the stone-token labels inside a round: this is
`cur_step_val` transported along `down^[k / n]`. -/
theorem tokLab_succ_mid (hn : 3 ≤ n) (k : ℕ)
    (hk : k % n + 1 < n) (x : Fin n) (hx : x ≠ 0) :
    (tokLab (k + 1) x).1 =
      if (tokLab k x).1 = k % n + 1 then k % n else (tokLab k x).1 := by
  have h := div_succ_mid (by omega : 0 < n) hk
  have hne : down^[k / n] x ≠ 0 := down_iter_ne_zero hn _ hx
  have htok_k : tokLab k x = cur (k % n) (down^[k / n] x) := by
    simp [tokLab, hx]
  have htok_succ : tokLab (k + 1) x = cur (k % n + 1) (down^[k / n] x) := by
    simp [tokLab, hx, h.1, h.2]
  rw [htok_k, htok_succ]
  exact cur_step_val hne (k % n)

/-- Coin gap after `k` steps: the number of stone tokens strictly before
the coin token, as an element of `Fin n`. -/
noncomputable def gapAt (k : ℕ) (σ : Equiv.Perm (Fin n)) : Fin n :=
  ⟨(Finset.univ.filter fun y : Fin n =>
    y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)).card, by
    have hsub : Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) ⊆ Finset.univ.erase 0 := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ y⟩
    have h1 := Finset.card_le_card hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ,
      Fintype.card_fin] at h1
    have hn0 : 0 < n := NeZero.pos n
    omega⟩

/-- Word-rank of a stone token `x ≠ 0` in `σ`: the number of stones before
it.  This is the `p` of the one-step gap law. -/
noncomputable def rankOf (σ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) x σ).card

theorem rankOf_lt (σ : Equiv.Perm (Fin n)) (x : Fin n) (hx : x ≠ 0) :
    rankOf σ x < n - 1 := by
  obtain ⟨v, hv⟩ := exists_stone x hx
  have hnotmem : v ∉ Finset.univ.filter (fun v : Fin (n - 1) => Before (stone v) x σ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hv]
    simp [Before]
  have hsub : Finset.univ.filter (fun v : Fin (n - 1) => Before (stone v) x σ) ⊂
      Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro w _
      exact Finset.mem_univ w
    · intro heq
      apply hnotmem
      rw [heq]
      exact Finset.mem_univ v
  have hcard := Finset.card_lt_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Every stone token has a distinct rank, and the ranks are exactly
`0, ..., n - 2` (used to see that a sweep applies every path-edge swap
exactly once). -/
theorem rankOf_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun v : Fin (n - 1) => rankOf σ (stone v)) := by
  intro a b hab
  by_contra hne
  have h1 : σ.symm (stone a) < σ.symm (stone b) ∨ σ.symm (stone b) < σ.symm (stone a) := by
    have hne2 : stone a ≠ stone b := fun hh => hne (stone_inj hh)
    have hlt : σ.symm (stone a) ≠ σ.symm (stone b) :=
      fun hh => hne2 (σ.symm.injective hh)
    exact lt_or_gt_of_ne hlt
  rcases h1 with hlt | hgt
  · have hsub : Finset.univ.filter (fun v : Fin (n - 1) => Before (stone v) (stone a) σ) ⊂
        Finset.univ.filter (fun v : Fin (n - 1) => Before (stone v) (stone b) σ) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        unfold Before at hv ⊢
        omega
      · intro heq
        have hmem : a ∈ Finset.univ.filter (fun v : Fin (n - 1) =>
            Before (stone v) (stone b) σ) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hlt
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have h2 : ¬ σ.symm (stone a) < σ.symm (stone a) := lt_irrefl _
        exact h2 hmem
    have hlt2 := Finset.card_lt_card hsub
    simp only [] at hab
    unfold rankOf at hab
    omega
  · have hsub : Finset.univ.filter (fun v : Fin (n - 1) => Before (stone v) (stone b) σ) ⊂
        Finset.univ.filter (fun v : Fin (n - 1) => Before (stone v) (stone a) σ) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        unfold Before at hv ⊢
        omega
      · intro heq
        have hmem : b ∈ Finset.univ.filter (fun v : Fin (n - 1) =>
            Before (stone v) (stone a) σ) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hgt
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have h2 : ¬ σ.symm (stone b) < σ.symm (stone b) := lt_irrefl _
        exact h2 hmem
    have hlt2 := Finset.card_lt_card hsub
    simp only [rankOf] at hab
    omega

/-- `cur k` is injective on nonzero labels (from `cur_inj` in Basic). -/
theorem cur_inj' {k : ℕ} {x y : Fin n} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : cur k x = cur k y) : x = y :=
  cur_inj hx hy h

/-- `tokLab k` is injective: the coin token maps to `k % n`, stone tokens to
`cur (k%n) (down^[k/n] x)`, and `cur` never takes value `k % n` on nonzero
labels (`cur_val_ne`); `down^[t]` is injective on nonzero labels because
`down` is a cyclic shift there (`down_stone` in Pairs). -/
theorem tokLab_injective (hn : 3 ≤ n) (k : ℕ) :
    Function.Injective (tokLab (n := n) k) := by
  intro x y hxy
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · exact hy0.symm
    · have h1 : tokLab k y ≠ ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := by
        simp only [tokLab, hy0, if_neg]
        exact cur_ne_coin (Nat.mod_lt k (NeZero.pos n))
          (down_iter_ne_zero hn _ hy0)
      have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
      rw [h2] at hxy
      exact absurd hxy.symm h1
  · by_cases hy0 : y = 0
    · subst hy0
      have h1 : tokLab k x ≠ ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := by
        simp only [tokLab, hx0, if_neg]
        exact cur_ne_coin (Nat.mod_lt k (NeZero.pos n))
          (down_iter_ne_zero hn _ hx0)
      have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
      rw [h2] at hxy
      exact absurd hxy h1
    · have h1 : cur (k % n) (down^[k / n] x) = cur (k % n) (down^[k / n] y) := by
        have hx' : tokLab k x = cur (k % n) (down^[k / n] x) := by simp [tokLab, hx0]
        have hy' : tokLab k y = cur (k % n) (down^[k / n] y) := by simp [tokLab, hy0]
        rw [← hx', ← hy']
        exact hxy
      have h2 : down^[k / n] x = down^[k / n] y :=
        cur_inj' (down_iter_ne_zero hn _ hx0) (down_iter_ne_zero hn _ hy0) h1
      -- `down` is injective on nonzero labels: it corresponds to `-1` shift on
      -- stone indices (`down_stone`), and stone is injective.
      have h3 : ∀ t : ℕ, ∀ a b : Fin n, a ≠ 0 → b ≠ 0 → down^[t] a = down^[t] b → a = b := by
        intro t
        induction t with
        | zero => intro a b _ _ h; exact h
        | succ t ih =>
          intro a b ha hb h
          rw [Function.iterate_succ_apply'] at h
          have ha' : down^[t] a ≠ 0 := down_iter_ne_zero hn _ ha
          have hb' : down^[t] b ≠ 0 := down_iter_ne_zero hn _ hb
          obtain ⟨u, hu⟩ := exists_stone (down^[t] a) ha'
          obtain ⟨v, hv⟩ := exists_stone (down^[t] b) hb'
          have h4 : down (stone u) = down (stone v) := by
            have hb'2 : down (down^[t] b) = down^[t + 1] b := by
              rw [Function.iterate_succ_apply']
            rw [hu, hv, hb'2]
            exact h
          haveI : NeZero (n - 1) := ⟨by omega⟩
          rw [down_stone (by omega : 2 ≤ n), down_stone (by omega : 2 ≤ n)] at h4
          have h5 : u + (-1 : Fin (n - 1)) = v + (-1 : Fin (n - 1)) := stone_inj h4
          have h6 : u = v := add_right_cancel h5
          have h7 : down^[t] a = down^[t] b := by rw [← hu, ← hv, h6]
          exact ih a b ha hb h7
      exact h3 (k / n) x y hx0 hy0 h2

/-- On a finite type, injectivity gives surjectivity, hence existence of the
visited token at every step. -/
theorem exists_tokLab_eq (hn : 3 ≤ n) (k : ℕ) (y : Fin n) :
    ∃ x : Fin n, tokLab k x = y :=
  ((tokLab_injective hn k).bijective_of_finite).2 y

/-- The visited token at a mid-round step: the unique token whose current
label is `k % n + 1`. -/
noncomputable def visitedTok (hn : 3 ≤ n) (k : ℕ)
    (hk : k % n + 1 < n) : Fin n :=
  Classical.choose (exists_tokLab_eq hn k ⟨k % n + 1, hk⟩)

theorem visitedTok_spec (hn : 3 ≤ n) (k : ℕ) (hk : k % n + 1 < n) :
    tokLab k (visitedTok hn k hk) = ⟨k % n + 1, hk⟩ :=
  Classical.choose_spec (exists_tokLab_eq hn k ⟨k % n + 1, hk⟩)

theorem visitedTok_ne_zero (hn : 3 ≤ n) (k : ℕ) (hk : k % n + 1 < n) :
    visitedTok hn k hk ≠ 0 := by
  intro hc
  have h1 := visitedTok_spec hn k hk
  rw [hc] at h1
  have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
  rw [h2] at h1
  have hv := congrArg Fin.val h1
  simp at hv

/-- After one mid-round step, the visited token becomes the coin token:
its new label is `k % n` (by `tokLab_succ_mid`). -/
theorem visitedTok_next (hn : 3 ≤ n) (k : ℕ) (hk : k % n + 1 < n) :
    tokLab (k + 1) (visitedTok hn k hk) = ⟨k % n, by omega⟩ := by
  have h1 := tokLab_succ_mid hn k hk (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
  have h2 := visitedTok_spec hn k hk
  have h3 : (tokLab k (visitedTok hn k hk)).1 = k % n + 1 := by
    rw [h2]
  rw [h3, if_pos rfl] at h1
  apply Fin.ext
  rw [h1]

/-- Coin token after a mid-round step: `tokLab (k+1) 0 = ⟨k%n+1, _⟩`,
i.e. the old coin stops being the coin (its label becomes `k % n + 1`),
and the visited token takes label `k % n`. -/
theorem tokLab_zero_succ_mid (k : ℕ) (hk : k % n + 1 < n) :
    tokLab (k + 1) (0 : Fin n) = ⟨k % n + 1, hk⟩ := by
  have h := div_succ_mid (NeZero.pos n) hk
  apply Fin.ext
  show (k + 1) % n = k % n + 1
  exact h.2

/-- Gap value at step `k` as a natural number. -/
theorem gapAt_val (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (gapAt k σ).1 = (Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)).card := rfl

/-- The label of the coin token after `k` steps is `⟨k % n, _⟩`. -/
theorem tokLab_coin (k : ℕ) : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl

/-- Position comparisons for stone tokens are preserved between step `k`
and step `k + 1` except for the visited token and the coin token (this is
the content of `inv_step` inside a round, transported along `down`). -/
theorem before_tokLab_succ (hn : 3 ≤ n) (k : ℕ) (hk : k % n + 1 < n)
    (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hx : x ≠ 0) (hy : y ≠ 0) :
    Before (tokLab (k + 1) x) (tokLab (k + 1) y) (σk (k + 1) σ) ↔
      Before (tokLab k x) (tokLab k y) (σk k σ) := by
  have hdiv := div_succ_mid (NeZero.pos n) hk
  have hσ : σk (k + 1) σ = toggle ⟨k % n, by omega⟩ (σk k σ) :=
    σk_succ_mid (NeZero.pos n) σ k hk
  have hne_x : down^[k / n] x ≠ 0 := down_iter_ne_zero hn _ hx
  have hne_y : down^[k / n] y ≠ 0 := down_iter_ne_zero hn _ hy
  have htkx : tokLab k x = cur (k % n) (down^[k / n] x) := by simp [tokLab, hx]
  have htky : tokLab k y = cur (k % n) (down^[k / n] y) := by simp [tokLab, hy]
  have htkx' : tokLab (k + 1) x = cur (k % n + 1) (down^[k / n] x) := by
    simp [tokLab, hx, hdiv.1, hdiv.2]
  have htky' : tokLab (k + 1) y = cur (k % n + 1) (down^[k / n] y) := by
    simp [tokLab, hy, hdiv.1, hdiv.2]
  rw [hσ, htkx', htky', htkx, htky]
  exact inv_step (by omega : k % n + 1 < n) (σk k σ) hne_x hne_y

/-- Membership in the new gap filter: for a stone token `y ≠ x` (the
visited token), `y` is counted in the new gap iff it was already counted
in the old gap.  Proof: unfold the toggle at step `k`.  In the
nonadjacent case the two labels `⟨k%n⟩, ⟨k%n+1⟩` swap positions, turning
the new comparison into the old one; in the adjacent case the state is
unchanged and the two labels sit at adjacent positions, so any third
label lies on the same side of both. -/
theorem mem_gap_succ_mid (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k % n + 1 < n) {y : Fin n} (hy : y ≠ 0)
    (hyx : y ≠ visitedTok hn k hk) :
    (y ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
    (y ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  set x := visitedTok hn k hk with hx_def
  have hx0 : x ≠ 0 := visitedTok_ne_zero hn k hk
  have hσ : σk (k + 1) σ = toggle ⟨k % n, by omega⟩ (σk k σ) :=
    σk_succ_mid (NeZero.pos n) σ k hk
  have hk1 : (⟨k % n, by omega⟩ : Fin n) + 1 = ⟨k % n + 1, hk⟩ := by
    apply Fin.ext
    have h6 := Fin.val_add_one_of_lt' (i := (⟨k % n, by omega⟩ : Fin n))
      (show (⟨k % n, by omega⟩ : Fin n).1 + 1 < n by
        have h7 : (⟨k % n, by omega⟩ : Fin n).1 = k % n := rfl
        omega)
    simpa using h6
  have htkx : tokLab k x = ⟨k % n + 1, hk⟩ := visitedTok_spec hn k hk
  have htkx' : tokLab (k + 1) x = ⟨k % n, by omega⟩ := visitedTok_next hn k hk
  have htk0 : tokLab (k + 1) (0 : Fin n) = ⟨k % n + 1, hk⟩ :=
    tokLab_zero_succ_mid k hk
  have htk0' : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
  have htky : tokLab (k + 1) y = tokLab k y := by
    have h1 := tokLab_succ_mid hn k hk y hy
    have h2 : (tokLab k y).1 ≠ k % n + 1 := by
      intro hc
      have h3 : tokLab k y = ⟨k % n + 1, hk⟩ := Fin.ext hc
      rw [← htkx] at h3
      exact hyx ((tokLab_injective hn k) h3)
    rw [if_neg h2] at h1
    exact Fin.ext h1
  rw [hσ, htk0, htky]
  unfold toggle
  rw [hk1]
  by_cases hadj : Adj ((σk k σ).symm ⟨k % n, by omega⟩)
      ((σk k σ).symm ⟨k % n + 1, hk⟩)
  · rw [if_pos hadj]
    constructor
    · intro h
      refine ⟨hy, ?_⟩
      have hzne1 : tokLab k y ≠ ⟨k % n, by omega⟩ := by
        intro hc
        have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
        exact hy ((tokLab_injective hn k) h2)
      have hzne2 : tokLab k y ≠ ⟨k % n + 1, hk⟩ := by
        intro hc
        rw [← htkx] at hc
        exact hyx ((tokLab_injective hn k) hc)
      have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n, by omega⟩ :=
        fun hh => hzne1 ((σk k σ).symm.injective hh)
      have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ :=
        fun hh => hzne2 ((σk k σ).symm.injective hh)
      have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n, by omega⟩) ↔
          ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n + 1, hk⟩) :=
        adj_lt_iff_left (a := (σk k σ).symm ⟨k % n, by omega⟩)
          (b := (σk k σ).symm ⟨k % n + 1, hk⟩)
          (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
      exact hiff.mpr h.2
    · intro h
      refine ⟨hy, ?_⟩
      have hzne1 : tokLab k y ≠ ⟨k % n, by omega⟩ := by
        intro hc
        have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
        exact hy ((tokLab_injective hn k) h2)
      have hzne2 : tokLab k y ≠ ⟨k % n + 1, hk⟩ := by
        intro hc
        rw [← htkx] at hc
        exact hyx ((tokLab_injective hn k) hc)
      have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n, by omega⟩ :=
        fun hh => hzne1 ((σk k σ).symm.injective hh)
      have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ :=
        fun hh => hzne2 ((σk k σ).symm.injective hh)
      have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n, by omega⟩) ↔
          ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n + 1, hk⟩) :=
        adj_lt_iff_left (a := (σk k σ).symm ⟨k % n, by omega⟩)
          (b := (σk k σ).symm ⟨k % n + 1, hk⟩)
          (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
      exact hiff.mp h.2
  · rw [if_neg hadj]
    constructor
    · intro h
      refine ⟨hy, ?_⟩
      have h1 : (Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) * σk k σ).symm
          (tokLab k y) = (σk k σ).symm (Equiv.swap ⟨k % n, by omega⟩
            ⟨k % n + 1, hk⟩ (tokLab k y)) := symm_swap_mul _ _ _ _
      have h2 : (Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) * σk k σ).symm
          ⟨k % n + 1, hk⟩ = (σk k σ).symm ⟨k % n, by omega⟩ := by
        rw [symm_swap_mul, Equiv.swap_apply_right]
      have h3 : Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) (tokLab k y) =
          tokLab k y := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hc
          rw [hc] at htky
          have h4 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
          exact hy ((tokLab_injective hn k) h4)
        · intro hc
          exact hyx ((tokLab_injective hn k) (by rw [hc, htkx]))
      unfold Before at h ⊢
      rw [h1, h2, h3] at h
      rw [htk0']
      exact h.2
    · intro h
      refine ⟨hy, ?_⟩
      have h1 : (Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) * σk k σ).symm
          ⟨k % n + 1, hk⟩ = (σk k σ).symm ⟨k % n, by omega⟩ := by
        rw [symm_swap_mul, Equiv.swap_apply_right]
      have h3 : Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) (tokLab k y) =
          tokLab k y := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hc
          have h4 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
          exact hy ((tokLab_injective hn k) h4)
        · intro hc
          exact hyx ((tokLab_injective hn k) (by rw [hc, htkx]))
      unfold Before at h ⊢
      rw [h1, symm_swap_mul, h3]
      exact h.2

/-- Stone order is invariant along the steps: for stone tokens `y, x`,
their relative order in `σk k σ` (via current labels) agrees with that
in `σ` (via original labels), by iterating `before_tokLab_succ` inside
rounds and `before_toric` across rounds. -/
theorem before_tokLab_all (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    {y x : Fin n} (hy : y ≠ 0) (hx : x ≠ 0) :
    Before (tokLab k y) (tokLab k x) (σk k σ) ↔ Before y x σ := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨vy, hvy⟩ := exists_stone y hy
  obtain ⟨vx, hvx⟩ := exists_stone x hx
  -- stone coordinates: tokLab on a stone token agrees with cur/down on its label
  have htok_y : tokLab k y = cur (k % n) (down^[k / n] (stone vy)) := by
    simp [tokLab, hy, hvy]
  have htok_x : tokLab k x = cur (k % n) (down^[k / n] (stone vx)) := by
    simp [tokLab, hx, hvx]
  rw [σk, htok_y, htok_x]
  have h1 := inv_prefix hn (toric^[k / n] σ) (k := k % n) (by
    have h2 : k % n < n := Nat.mod_lt _ (NeZero.pos n)
    omega) (x := down^[k / n] (stone vy)) (y := down^[k / n] (stone vx))
    (down_iter_ne_zero hn _ (stone_ne_zero vy)) (down_iter_ne_zero hn _ (stone_ne_zero vx))
  rw [h1]
  have h2 : down^[k / n] (stone vy) = stone (vy + (k / n) • (-1 : Fin (n - 1))) :=
    down_iter_stone (by omega) _ _
  have h3 : down^[k / n] (stone vx) = stone (vx + (k / n) • (-1 : Fin (n - 1))) :=
    down_iter_stone (by omega) _ _
  rw [h2, h3]
  exact (before_iter_stone hn σ (k / n) vy vx).trans (by rw [hvy, hvx])

/-- The rank of a stone token does not change along the steps. -/
theorem rankOf_tokLab (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (x : Fin n) (hx : x ≠ 0) :
    rankOf σ x =
      (Finset.univ.filter fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card := by
  have h1 : ∀ y : Fin n, y ≠ 0 →
      (Before (tokLab k y) (tokLab k x) (σk k σ) ↔ Before y x σ) :=
    fun y hy => before_tokLab_all hn σ k hy hx
  unfold rankOf
  have hcard : (Finset.univ.filter fun v : Fin (n - 1) => Before (stone v) x σ).card =
      (Finset.univ.filter fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card := by
    apply Finset.card_bij (fun v _ => stone v)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨stone_ne_zero v, ?_⟩
      have h2 := (h1 (stone v) (stone_ne_zero v)).mpr hv
      exact h2
    · intro a _ b _ hab
      exact stone_inj hab
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨v, hv⟩ := exists_stone y hy.1
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hv]
        exact (h1 y hy.1).mp hy.2
      · exact hv
  exact hcard

/-- One-step gap law, in `ℕ` values: the new gap is obtained from the old
gap by swapping the values `p` and `p + 1`, where `p = rankOf σ x` for the
visited token `x`.  Both gaps are computed by counting stone tokens
before the coin token; by `mem_gap_succ_mid` the two filters agree except
possibly on `x` itself, and the membership of `x` differs exactly in the
adjacent case, which swaps the two endpoint values. -/
theorem gapAt_succ_mid_val (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k % n + 1 < n) :
    (gapAt (k + 1) σ).1 =
      (Equiv.swap ⟨rankOf σ (visitedTok hn k hk), by
        have h1 := rankOf_lt σ (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
        omega⟩
        ⟨rankOf σ (visitedTok hn k hk) + 1, by
        have h1 := rankOf_lt σ (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
        omega⟩ (gapAt k σ)).1 := by
  set x := visitedTok hn k hk with hx_def
  have hx0 : x ≠ 0 := visitedTok_ne_zero hn k hk
  have hσ : σk (k + 1) σ = toggle ⟨k % n, by omega⟩ (σk k σ) :=
    σk_succ_mid (NeZero.pos n) σ k hk
  have hk1 : (⟨k % n, by omega⟩ : Fin n) + 1 = ⟨k % n + 1, hk⟩ := by
    apply Fin.ext
    have h6 := Fin.val_add_one_of_lt' (i := (⟨k % n, by omega⟩ : Fin n))
      (show (⟨k % n, by omega⟩ : Fin n).1 + 1 < n by
        have h7 : (⟨k % n, by omega⟩ : Fin n).1 = k % n := rfl
        omega)
    simpa using h6
  have htkx : tokLab k x = ⟨k % n + 1, hk⟩ := visitedTok_spec hn k hk
  have htkx' : tokLab (k + 1) x = ⟨k % n, by omega⟩ := visitedTok_next hn k hk
  have htk0 : tokLab (k + 1) (0 : Fin n) = ⟨k % n + 1, hk⟩ :=
    tokLab_zero_succ_mid k hk
  have htk0' : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
  show (Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)).card = _
  -- the two filters agree on every `y ≠ x`
  have hagree : ∀ y : Fin n, y ≠ x →
      ((y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
        (y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ))) := by
    intro y hyx
    by_cases hy0 : y = 0
    · subst hy0
      simp [htk0, htk0']
    · have h2 := mem_gap_succ_mid hn σ k hk (y := y) hy0 hyx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2
  -- membership of `x` itself, by toggle branch
  have hmem_old : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) ↔
      Before (tokLab k x) (tokLab k 0) (σk k σ) := by
    simp [hx0]
  have hmem_new : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
      Before (tokLab (k + 1) x) (tokLab (k + 1) 0) (σk (k + 1) σ) := by
    simp [hx0]
  -- membership of `x` itself in the two filters
  have hx_old_iff : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) ↔
      (σk k σ).symm ⟨k % n + 1, hk⟩ < (σk k σ).symm ⟨k % n, by omega⟩ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [htkx, htk0']
    exact ⟨fun h => h.2, fun h => ⟨hx0, h⟩⟩
  have hx_new_iff : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
      (σk (k + 1) σ).symm ⟨k % n, by omega⟩ < (σk (k + 1) σ).symm ⟨k % n + 1, hk⟩ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [htkx', htk0]
    exact ⟨fun h => h.2, fun h => ⟨hx0, h⟩⟩
  rw [hσ] at hx_new_iff
  unfold toggle at hx_new_iff
  rw [hk1] at hx_new_iff
  by_cases hadj : Adj ((σk k σ).symm ⟨k % n, by omega⟩)
      ((σk k σ).symm ⟨k % n + 1, hk⟩)
  · rw [if_pos hadj] at hx_new_iff
    -- In the adjacent case the state is unchanged, so `hx_new_iff` says `x`
    -- is in the new filter iff `pos ⟨k%n⟩ < pos ⟨k%n+1⟩`, while `hx_old_iff`
    -- says `x` is in the old filter iff the reverse holds.  Exactly one holds.
    have hlt_or : (σk k σ).symm ⟨k % n, by omega⟩ < (σk k σ).symm ⟨k % n + 1, hk⟩ ∨
        (σk k σ).symm ⟨k % n + 1, hk⟩ < (σk k σ).symm ⟨k % n, by omega⟩ := by
      have hne : (σk k σ).symm ⟨k % n, by omega⟩ ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ := by
        intro hc
        have h2 := congrArg (fun q => σk k σ q) hc
        simp only [Equiv.apply_symm_apply] at h2
        have h3 := congrArg Fin.val h2
        have h4 : (⟨k % n, by omega⟩ : Fin n).1 = k % n := rfl
        have h5 : (⟨k % n + 1, hk⟩ : Fin n).1 = k % n + 1 := rfl
        rw [h4, h5] at h3
        omega
      exact lt_or_gt_of_ne hne
    -- the filters differ only on `x`
    have hfilter : ∀ y : Fin n, y ≠ x →
        ((y ∈ Finset.univ.filter fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
         (y ∈ Finset.univ.filter fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ))) := by
      intro y hyx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hagree y hyx
    -- card comparison reformulated via erase: both filters have the same
    -- intersection with `univ.erase x`, because they agree on every `y ≠ x`
    set Fnew := Finset.univ.filter (fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) with hFnew
    set Fold := Finset.univ.filter (fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) with hFold
    have herase : Fnew.erase x = Fold.erase x := by
      ext y
      simp only [hFnew, hFold, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hyx, hy⟩
        refine ⟨hyx, ?_⟩
        exact (hagree y hyx).mp hy
      · rintro ⟨hyx, hy⟩
        refine ⟨hyx, ?_⟩
        exact (hagree y hyx).mpr hy
    have hcard_new : Fnew.card = (Fnew.erase x).card + (if x ∈ Fnew then 1 else 0) := by
      by_cases hxF : x ∈ Fnew
      · rw [if_pos hxF, ← Finset.card_erase_add_one hxF]
      · have h2 : Fnew.erase x = Fnew := Finset.erase_eq_of_notMem hxF
        rw [if_neg hxF, h2]
        simp
    have hcard_old : Fold.card = (Fold.erase x).card + (if x ∈ Fold then 1 else 0) := by
      by_cases hxF : x ∈ Fold
      · rw [if_pos hxF, ← Finset.card_erase_add_one hxF]
      · have h2 : Fold.erase x = Fold := Finset.erase_eq_of_notMem hxF
        rw [if_neg hxF, h2]
        simp
    have hgap_old : (gapAt k σ).1 = Fold.card := rfl
    rw [hcard_new, herase]
    -- now case on which side of the adjacent pair is left
    rcases hlt_or with hlt | hgt
    · -- pos ⟨k%n⟩ < pos ⟨k%n+1⟩: x ∈ Fnew, x ∉ Fold (by the two iffs)
      have hx_new_mem : x ∈ Fnew := by
        have h2 : Before (tokLab (k + 1) x) (tokLab (k + 1) 0) (σk k σ) := by
          rw [htkx', htk0]
          exact hlt
        have h3 : σk (k + 1) σ = σk k σ := by
          rw [hσ]
          unfold toggle
          rw [hk1, if_pos hadj]
        simp only [hFnew, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx0, by rw [h3]; exact h2⟩
      have hx_old_not : x ∉ Fold := by
        intro hm
        have h2 := hx_old_iff.mp hm
        omega
      rw [if_pos hx_new_mem]
      -- old gap equals p: count stones before ⟨k%n⟩; rank filter counts
      -- stones before tokLab k x = ⟨k%n+1⟩; adjacent positions with
      -- pos ⟨k%n⟩ < pos ⟨k%n+1⟩ give the same count.
      have hrank : rankOf σ x =
          (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card :=
        rankOf_tokLab hn σ k x hx0
      have hgap_eq : (gapAt k σ).1 = rankOf σ x := by
        rw [gapAt_val, hrank, htkx, htk0']
        apply Finset.card_bij (fun y _ => y)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, ?_⟩
          have hzne1 : tokLab k y ≠ ⟨k % n, by omega⟩ := by
            intro hc
            have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
            exact hy.1 ((tokLab_injective hn k) h2)
          have hzne2 : tokLab k y ≠ ⟨k % n + 1, hk⟩ := by
            intro hc
            rw [← htkx] at hc
            have h2 : y = x := (tokLab_injective hn k) hc
            subst h2
            have hlt : (σk k σ).symm (tokLab k x) < (σk k σ).symm ⟨k % n, by omega⟩ := hy.2
            rw [htkx] at hlt
            exact absurd hlt (by omega)
          have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n, by omega⟩ :=
            fun hh => hzne1 ((σk k σ).symm.injective hh)
          have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ :=
            fun hh => hzne2 ((σk k σ).symm.injective hh)
          have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n, by omega⟩) ↔
              ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n + 1, hk⟩) :=
            adj_lt_iff_left (a := (σk k σ).symm ⟨k % n, by omega⟩)
              (b := (σk k σ).symm ⟨k % n + 1, hk⟩)
              (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
          exact hiff.mp hy.2
        · intro a _ b _ hab
          exact hab
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hy.1, ?_⟩
          have hzne1 : tokLab k y ≠ ⟨k % n, by omega⟩ := by
            intro hc
            have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
            exact hy.1 ((tokLab_injective hn k) h2)
          have hzne2 : tokLab k y ≠ ⟨k % n + 1, hk⟩ := by
            intro hc
            rw [← htkx] at hc
            have h2 : y = x := (tokLab_injective hn k) hc
            subst h2
            have hlt : (σk k σ).symm (tokLab k x) < (σk k σ).symm ⟨k % n + 1, hk⟩ := hy.2
            rw [htkx] at hlt
            exact absurd hlt (by omega)
          have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n, by omega⟩ :=
            fun hh => hzne1 ((σk k σ).symm.injective hh)
          have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ :=
            fun hh => hzne2 ((σk k σ).symm.injective hh)
          have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n, by omega⟩) ↔
              ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n + 1, hk⟩) :=
            adj_lt_iff_left (a := (σk k σ).symm ⟨k % n, by omega⟩)
              (b := (σk k σ).symm ⟨k % n + 1, hk⟩)
              (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
          exact hiff.mpr hy.2
      -- now compute the swap value: gapAt k σ = ⟨p, _⟩, swap sends it to p+1
      have hgapFin : gapAt k σ = ⟨rankOf σ x, by
          have h1 := rankOf_lt σ x hx0
          omega⟩ := Fin.ext hgap_eq
      rw [hgapFin]
      rw [Equiv.swap_apply_left]
      have herase_eq : (Fold.erase x).card = rankOf σ x := by
        have h2 : Fold.erase x = Fold := Finset.erase_eq_of_notMem hx_old_not
        rw [h2]
        have h3 : Fold.card = (gapAt k σ).1 := rfl
        rw [h3]
        exact hgap_eq
      rw [hx_def] at herase_eq
      rw [hx_def]
      simp only [Fin.val_mk]
      omega
    · -- pos ⟨k%n+1⟩ < pos ⟨k%n⟩: x ∈ Fold (old), x ∉ Fnew; old gap = p+1
      have hx_old_mem : x ∈ Fold := by
        have h2 : (σk k σ).symm ⟨k % n + 1, hk⟩ < (σk k σ).symm ⟨k % n, by omega⟩ := hgt
        have h3 := hx_old_iff.mpr h2
        simp only [hFold, Finset.mem_filter, Finset.mem_univ, true_and] at h3 ⊢
        exact h3
      have hx_new_not : x ∉ Fnew := by
        intro hm
        have h3 : σk (k + 1) σ = σk k σ := by
          rw [hσ]
          unfold toggle
          rw [hk1, if_pos hadj]
        have h2 := hx_new_iff.mp (by
          simp only [hFnew, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          rw [h3] at hm
          exact hm)
        omega
      rw [if_neg hx_new_not]
      have hrank : rankOf σ x =
          (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card :=
        rankOf_tokLab hn σ k x hx0
      have hgap_eq : (gapAt k σ).1 = rankOf σ x + 1 := by
        have hset : (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) =
            insert x (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx
            constructor
            · intro _
              exact Or.inl rfl
            · intro h
              rcases h with _
              · exact ⟨hx0, by
                    have h2 : Before (tokLab k x) (tokLab k 0) (σk k σ) := by
                      rw [htkx, htk0']
                      exact hgt
                    exact h2⟩
          · constructor
            · intro h
              refine Or.inr ⟨h.1, ?_⟩
              have hzne1 : tokLab k y ≠ ⟨k % n, by omega⟩ := by
                intro hc
                have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
                exact h.1 ((tokLab_injective hn k) h2)
              have hzne2 : tokLab k y ≠ ⟨k % n + 1, hk⟩ := by
                intro hc
                rw [← htkx] at hc
                exact hyx ((tokLab_injective hn k) hc)
              have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n, by omega⟩ :=
                fun hh => hzne1 ((σk k σ).symm.injective hh)
              have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ :=
                fun hh => hzne2 ((σk k σ).symm.injective hh)
              have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n, by omega⟩) ↔
                  ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n + 1, hk⟩) :=
                adj_lt_iff_left (a := (σk k σ).symm ⟨k % n, by omega⟩)
                  (b := (σk k σ).symm ⟨k % n + 1, hk⟩)
                  (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
              rw [htkx]
              exact hiff.mp h.2
            · intro h
              rcases h with h | h
              · exact absurd h hyx
              · refine ⟨h.1, ?_⟩
                have hzne1 : tokLab k y ≠ ⟨k % n, by omega⟩ := by
                  intro hc
                  have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
                  exact h.1 ((tokLab_injective hn k) h2)
                have hzne2 : tokLab k y ≠ ⟨k % n + 1, hk⟩ := by
                  intro hc
                  rw [← htkx] at hc
                  exact hyx ((tokLab_injective hn k) hc)
                have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n, by omega⟩ :=
                  fun hh => hzne1 ((σk k σ).symm.injective hh)
                have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm ⟨k % n + 1, hk⟩ :=
                  fun hh => hzne2 ((σk k σ).symm.injective hh)
                have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n, by omega⟩) ↔
                    ((σk k σ).symm (tokLab k y) < (σk k σ).symm ⟨k % n + 1, hk⟩) :=
                  adj_lt_iff_left (a := (σk k σ).symm ⟨k % n, by omega⟩)
                    (b := (σk k σ).symm ⟨k % n + 1, hk⟩)
                    (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
                rw [htkx] at h
                exact hiff.mpr h.2
        rw [gapAt_val, hset, Finset.card_insert_of_notMem, ← hrank]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          have h2 : Before (tokLab k x) (tokLab k x) (σk k σ) := h.2
          simp [Before] at h2
      have hgapFin : gapAt k σ = ⟨rankOf σ x + 1, by
          have h1 := rankOf_lt σ x hx0
          omega⟩ := Fin.ext hgap_eq
      rw [hgapFin, Equiv.swap_apply_right]
      have herase_eq : (Fold.erase x).card = rankOf σ x := by
        have h2 : (Fold.erase x).card + 1 = Fold.card := Finset.card_erase_add_one hx_old_mem
        have h3 : Fold.card = (gapAt k σ).1 := rfl
        omega
      rw [hx_def] at herase_eq
      rw [hx_def]
      simp only [Fin.val_mk]
      omega
  · rw [if_neg hadj] at hx_new_iff
    have hswap1 : (Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) *
        σk k σ).symm ⟨k % n, by omega⟩ = (σk k σ).symm ⟨k % n + 1, hk⟩ := by
      rw [symm_swap_mul, Equiv.swap_apply_left]
    have hswap2 : (Equiv.swap (⟨k % n, by omega⟩ : Fin n) (⟨k % n + 1, hk⟩ : Fin n) *
        σk k σ).symm ⟨k % n + 1, hk⟩ = (σk k σ).symm ⟨k % n, by omega⟩ := by
      rw [symm_swap_mul, Equiv.swap_apply_right]
    rw [hswap1, hswap2] at hx_new_iff
    -- both filters equal as sets
    have hfilter_eq : (Finset.univ.filter fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) =
        (Finset.univ.filter fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyx : y = x
      · subst hyx
        have hσeq : σk (k + 1) σ = Equiv.swap (⟨k % n, by omega⟩ : Fin n)
            (⟨k % n + 1, hk⟩ : Fin n) * σk k σ := by
          rw [hσ]
          unfold toggle
          rw [hk1, if_neg hadj]
        constructor
        · intro h
          have h2 : (σk k σ).symm ⟨k % n + 1, hk⟩ < (σk k σ).symm ⟨k % n, by omega⟩ := by
            have h3 : x ∈ Finset.univ.filter (fun y : Fin n =>
                y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact h
            rw [hσeq] at h3
            have h4 := hx_new_iff.mp h3
            exact h4
          exact ⟨hx0, by rw [htkx, htk0']; exact h2⟩
        · intro h
          have h2 : (σk k σ).symm ⟨k % n + 1, hk⟩ < (σk k σ).symm ⟨k % n, by omega⟩ := by
            have h3 : Before (tokLab k x) (tokLab k 0) (σk k σ) := h.2
            rw [htkx, htk0'] at h3
            exact h3
          have h4 := hx_new_iff.mpr h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h4
          rw [hσeq]
          exact h4
      · exact hagree y hyx
    have hcard_eq : (gapAt (k + 1) σ).1 = (gapAt k σ).1 := by
      rw [gapAt_val, gapAt_val, hfilter_eq]
    -- the swap fixes the gap: gap ∉ {p, p+1} in the nonadjacent case.
    -- Indeed gap = p iff x ∉ old filter ∧ …; use rankOf_tokLab counting:
    -- #before-coin = #before-x or #before-x ± 1 according as x is before coin.
    have hrank : rankOf σ x =
        (Finset.univ.filter fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card :=
      rankOf_tokLab hn σ k x hx0
    have hgap_ne : (gapAt k σ).1 ≠ rankOf σ x ∧ (gapAt k σ).1 ≠ rankOf σ x + 1 := by
      rw [gapAt_val, hrank]
      set Fcoin := Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) with hFcoin
      set Fx := Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)) with hFx
      have hpos_ne : (σk k σ).symm (tokLab k x) ≠ (σk k σ).symm (tokLab k 0) := by
        intro hc
        have h2 : tokLab k x = tokLab k (0 : Fin n) :=
          (σk k σ).symm.injective hc
        exact hx0 ((tokLab_injective hn k) h2)
      by_cases hlt : (σk k σ).symm (tokLab k x) < (σk k σ).symm (tokLab k 0)
      · have hsub : Fx ⊆ Fcoin := by
          intro y hy
          simp only [hFx, hFcoin, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, ?_⟩
          unfold Before at hy ⊢
          omega
        have hxmem : x ∈ Fcoin := by
          simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hx0, hlt⟩
        have hxnot : x ∉ Fx := by
          simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          exact absurd h.2 (by simp [Before])
        have hstrict : Fx ⊂ Fcoin := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro heq
          rw [← heq] at hxmem
          exact hxnot hxmem
        have hcard1 : Fx.card < Fcoin.card := Finset.card_lt_card hstrict
        -- a second strict step: Fx ∪ {x} ⊊ Fcoin by nonadjacency
        have hmid : ∃ z ∈ Fcoin, z ∉ insert x Fx := by
          -- nonadjacency: positions of tokLab k x and tokLab k 0 differ by ≥ 2 in val,
          -- so the position strictly between them holds some stone token z
          have hgap2 : ((σk k σ).symm (tokLab k x)).1 + 2 ≤
              ((σk k σ).symm (tokLab k 0)).1 := by
            have hltv : ((σk k σ).symm (tokLab k x)).1 <
                ((σk k σ).symm (tokLab k 0)).1 := Fin.lt_def.mp hlt
            have hadjv : ¬ (((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 =
                ((σk k σ).symm ⟨k % n + 1, hk⟩).1 + 1) := by
              intro hc
              apply hadj
              exact Or.inr hc.symm
            have hlink0 : ((σk k σ).symm (tokLab k 0)).1 =
                ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 := rfl
            have hlinkx : ((σk k σ).symm (tokLab k x)).1 =
                ((σk k σ).symm ⟨k % n + 1, hk⟩).1 := by rw [htkx]
            omega
          have h7 : ((σk k σ).symm (tokLab k x)).1 + 1 <
              ((σk k σ).symm (tokLab k 0)).1 := by omega
          have hposlt : ((σk k σ).symm (tokLab k x)).1 + 1 < n := by
            have h2 := ((σk k σ).symm (tokLab k 0)).2
            omega
          obtain ⟨z, hzlabel⟩ : ∃ z : Fin n, tokLab k z =
              σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by
            exact ⟨Classical.choose (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩)),
              Classical.choose_spec (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩))⟩
          refine ⟨z, ?_, ?_⟩
          · simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro hz0
              have hzlabel0 : tokLab k (0 : Fin n) =
                  σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by
                rw [← hzlabel, hz0]
              have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
              have h4 := congrArg (fun q => (σk k σ).symm q) hzlabel0
              simp only [Equiv.symm_apply_apply] at h4
              have h5 := congrArg Fin.val h4
              simp only [Fin.val_mk] at h5
              have hval0 : ((σk k σ).symm (tokLab k (0 : Fin n))).1 =
                  ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 := by
                rw [h2]
              have h5' : ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 =
                  ((σk k σ).symm (tokLab k 0)).1 := rfl
              omega
            · unfold Before
              rw [hzlabel]
              have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩) =
                  ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by simp
              rw [h3]
              exact Fin.lt_def.mpr (by simp only [Fin.val_mk]; omega)
          · simp only [Finset.mem_insert, not_or]
            constructor
            · intro hz_eq
              rw [hz_eq] at hzlabel
              have h2 := congrArg (fun q => (σk k σ).symm q) hzlabel
              simp only [Equiv.symm_apply_apply] at h2
              have h6 := congrArg Fin.val h2
              simp only [Fin.val_mk] at h6
              omega
            · simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
              intro h
              have h2 : (σk k σ).symm (tokLab k z) < (σk k σ).symm (tokLab k x) := h.2
              rw [hzlabel] at h2
              have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩) =
                  ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by simp
              rw [h3] at h2
              have h4 := Fin.lt_def.mp h2
              simp only [Fin.val_mk] at h4
              omega
        have hcard2 : (insert x Fx).card < Fcoin.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro y hy
            simp only [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hxmem
            · exact hsub hy
          · intro heq
            obtain ⟨z, hzF, hznot⟩ := hmid
            rw [← heq] at hzF
            exact hznot hzF
        have hcard3 : (insert x Fx).card = Fx.card + 1 := by
          rw [Finset.card_insert_of_notMem hxnot]
        constructor <;> omega
      · have hgt : (σk k σ).symm (tokLab k 0) < (σk k σ).symm (tokLab k x) :=
          lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hpos_ne)
        have hsub : Fcoin ⊆ Fx := by
          intro y hy
          simp only [hFx, hFcoin, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, ?_⟩
          unfold Before at hy ⊢
          omega
        have hxnotF : x ∉ Fx := by
          simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          exact absurd h.2 (by simp [Before])
        have hxnotC : x ∉ Fcoin := by
          simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          unfold Before at h
          omega
        have hmid : ∃ z ∈ Fx, z ∉ Fcoin := by
          -- coin before x, nonadjacent: a stone token sits strictly between
          have hgap2 : ((σk k σ).symm (tokLab k 0)).1 + 2 ≤
              ((σk k σ).symm (tokLab k x)).1 := by
            have hgtv : ((σk k σ).symm (tokLab k 0)).1 <
                ((σk k σ).symm (tokLab k x)).1 := Fin.lt_def.mp hgt
            have hadjv : ¬ (((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 + 1 =
                ((σk k σ).symm ⟨k % n + 1, hk⟩).1) := by
              intro hc
              apply hadj
              exact Or.inl hc
            have hlink0 : ((σk k σ).symm (tokLab k 0)).1 =
                ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 := rfl
            have hlinkx : ((σk k σ).symm (tokLab k x)).1 =
                ((σk k σ).symm ⟨k % n + 1, hk⟩).1 := by rw [htkx]
            omega
          have h7 : ((σk k σ).symm (tokLab k 0)).1 + 1 <
              ((σk k σ).symm (tokLab k x)).1 := by omega
          have hposlt : ((σk k σ).symm (tokLab k 0)).1 + 1 < n := by
            have h2 := ((σk k σ).symm (tokLab k x)).2
            omega
          obtain ⟨z, hzlabel⟩ : ∃ z : Fin n, tokLab k z =
              σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by
            exact ⟨Classical.choose (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩)),
              Classical.choose_spec (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩))⟩
          refine ⟨z, ?_, ?_⟩
          · simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro hz0
              have hzlabel0 : tokLab k (0 : Fin n) =
                  σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by
                rw [← hzlabel, hz0]
              have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
              have h4 := congrArg (fun q => (σk k σ).symm q) hzlabel0
              simp only [Equiv.symm_apply_apply] at h4
              have h5 := congrArg Fin.val h4
              simp only [Fin.val_mk] at h5
              have hval0 : ((σk k σ).symm (tokLab k (0 : Fin n))).1 =
                  ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 := by
                rw [h2]
              have h5' : ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 =
                  ((σk k σ).symm (tokLab k 0)).1 := rfl
              omega
            · unfold Before
              rw [hzlabel]
              have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩) =
                  ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by simp
              rw [h3]
              exact Fin.lt_def.mpr (by simp only [Fin.val_mk]; omega)
          · simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
            intro h
            have h2 : (σk k σ).symm (tokLab k z) < (σk k σ).symm (tokLab k 0) := h.2
            rw [hzlabel] at h2
            have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩) =
                ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by simp
            rw [h3] at h2
            have h4 := Fin.lt_def.mp h2
            simp only [Fin.val_mk] at h4
            omega
        have hstrict : Fcoin ⊂ Fx := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro heq
          obtain ⟨z, hzF, hzC⟩ := hmid
          rw [← heq] at hzF
          exact hzC hzF
        have hcard1 : Fcoin.card < Fx.card := Finset.card_lt_card hstrict
        constructor <;> omega
    have hfix : Equiv.swap (⟨rankOf σ (visitedTok hn k hk), by
        have h1 := rankOf_lt σ (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
        omega⟩ : Fin n) (⟨rankOf σ (visitedTok hn k hk) + 1, by
        have h1 := rankOf_lt σ (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
        omega⟩ : Fin n) (gapAt k σ) = gapAt k σ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro hc
        apply hgap_ne.1
        have h2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at h2
        exact h2
      · intro hc
        apply hgap_ne.2
        have h2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at h2
        exact h2
    have hgoal : (gapAt (k + 1) σ).1 =
        (Equiv.swap (⟨rankOf σ (visitedTok hn k hk), by
          have h1 := rankOf_lt σ (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
          omega⟩ : Fin n) (⟨rankOf σ (visitedTok hn k hk) + 1, by
          have h1 := rankOf_lt σ (visitedTok hn k hk) (visitedTok_ne_zero hn k hk)
          omega⟩ : Fin n) (gapAt k σ)).1 := by
      rw [hcard_eq, hfix]
    exact hgoal

/-- The token visited at step `k`: the unique token whose current label is
the cyclic successor of the coin label `k % n`.  At a mid step this is
`visitedTok`; at a wrap step it is the token carrying label `0`. -/
noncomputable def visitedAt (hn : 3 ≤ n) (k : ℕ) : Fin n :=
  Classical.choose (exists_tokLab_eq hn k ⟨(k % n + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)

theorem visitedAt_spec (hn : 3 ≤ n) (k : ℕ) :
    tokLab k (visitedAt hn k) = ⟨(k % n + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
  Classical.choose_spec (exists_tokLab_eq hn k ⟨(k % n + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)

theorem visitedAt_ne_zero (hn : 3 ≤ n) (k : ℕ) : visitedAt hn k ≠ 0 := by
  intro hc
  have h1 := visitedAt_spec hn k
  rw [hc] at h1
  have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
  rw [h2] at h1
  have h3 := congrArg Fin.val h1
  simp only [Fin.val_mk] at h3
  have h4 : k % n < n := Nat.mod_lt k (NeZero.pos n)
  by_cases h5 : k % n + 1 < n
  · rw [Nat.mod_eq_of_lt h5] at h3
    omega
  · have h6 : k % n = n - 1 := by omega
    have h7 : (k % n + 1) % n = 0 := by
      rw [h6]
      have h8 : n - 1 + 1 = n := by omega
      rw [h8, Nat.mod_self]
    rw [h7] at h3
    omega

theorem visitedAt_mid (hn : 3 ≤ n) (k : ℕ) (hk : k % n + 1 < n) :
    visitedAt hn k = visitedTok hn k hk := by
  apply (tokLab_injective hn k)
  rw [visitedTok_spec]
  have h1 : (⟨(k % n + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = ⟨k % n + 1, hk⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [Nat.mod_eq_of_lt hk]
  rw [visitedAt_spec, h1]

/-- Stone label of a token just before its round: the `Fin (n-1)` index
`v` with `stone v = down^[k / n] x`. -/
theorem exists_down_stone (hn : 3 ≤ n) (k : ℕ) {x : Fin n} (hx : x ≠ 0) :
    ∃ v : Fin (n - 1),
      (down^[k / n] x).1 = v.1 + 1 ∧ stone v = down^[k / n] x := by
  have hne : down^[k / n] x ≠ 0 := down_iter_ne_zero hn _ hx
  obtain ⟨v, hv⟩ := exists_stone _ hne
  exact ⟨v, by rw [← hv, stone_val], hv⟩

theorem mod_add_mod (a b m : ℕ) : (a % m + b % m) % m = (a + b) % m := by
  rw [← Nat.add_mod]

theorem mod_succ_succ (a m : ℕ) : ((a + 1) % m + 1) % m = (a + 2) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Purely arithmetic: the stone-coordinate shift `u + t • (-1)` has value
`(u + (n - 1 - t % (n - 1)) % (n - 1)) % (n - 1)`, and adding `t % (n - 1)`
recovers `u` modulo `n - 1`. -/
theorem shift_val (hn : 3 ≤ n) [NeZero (n - 1)] (u : Fin (n - 1)) (t : ℕ) :
    (u + t • (-1 : Fin (n - 1))).1 =
      (u.1 + (n - 1 - t % (n - 1)) % (n - 1)) % (n - 1) := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  rw [Fin.val_add, nsmul_neg_one_val hn t]

theorem shift_val_add (hn : 3 ≤ n) [NeZero (n - 1)] (u : Fin (n - 1)) (t : ℕ) :
    ((u + t • (-1 : Fin (n - 1))).1 + t % (n - 1)) % (n - 1) = u.1 := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  rw [shift_val hn u t]
  by_cases hs : t % (n - 1) = 0
  · rw [hs]
    simp [Nat.mod_eq_of_lt u.2]
  · have hpos : 0 < t % (n - 1) := Nat.pos_of_ne_zero hs
    have hw : (n - 1 - t % (n - 1)) % (n - 1) = (n - 1 - t % (n - 1)) := by
      apply Nat.mod_eq_of_lt
      have h6 : t % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      omega
    rw [hw, mod_add_mod]
    have h7 : u.1 + (n - 1 - t % (n - 1)) + t =
        u.1 + (n - 1) + (t - t % (n - 1)) := by
      have h6 : t % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      have h8 : t % (n - 1) ≤ t := Nat.mod_le _ _
      omega
    rw [h7, show (t - t % (n - 1)) = (n - 1) * (t / (n - 1)) from by
      have h9 := Nat.div_add_mod t (n - 1)
      omega, Nat.add_mul_mod_self_left, Nat.add_mod_right,
      Nat.mod_eq_of_lt u.2]

/-- The visited token's stone coordinate at step `k`: with `r = k / n` and
`t = k % n`, its original label satisfies
`(visitedAt k).1 - 1 = (t + r) % (n - 1)`. -/
theorem visitedAt_val (hn : 3 ≤ n) (k : ℕ) :
    (visitedAt hn k).1 - 1 = (k % n + k / n) % (n - 1) := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have hvisited_ne := visitedAt_ne_zero hn k
  have hspec := visitedAt_spec hn k
  have htok : tokLab k (visitedAt hn k) =
      cur (k % n) (down^[k / n] (visitedAt hn k)) := by
    simp [tokLab, hvisited_ne]
  rw [htok] at hspec
  obtain ⟨u, hu⟩ := exists_stone _ hvisited_ne
  have hflow : down^[k / n] (visitedAt hn k) =
      stone (u + (k / n) • (-1 : Fin (n - 1))) := by
    rw [← hu]
    exact down_iter_stone (by omega) _ u
  have hflowval : (down^[k / n] (visitedAt hn k)).1 =
      (u + (k / n) • (-1 : Fin (n - 1))).1 + 1 := by
    rw [hflow, stone_val]
  have htarget : ((cur (k % n) (down^[k / n] (visitedAt hn k))).1) =
      (k % n + 1) % n := by
    have h2 := congrArg Fin.val hspec
    simpa using h2
  have hne0 : down^[k / n] (visitedAt hn k) ≠ 0 := down_iter_ne_zero hn _ hvisited_ne
  have huv : u.1 = (visitedAt hn k).1 - 1 := by
    have h1 := congrArg Fin.val hu
    simp only [stone, Fin.val_mk] at h1
    omega
  have hshift := shift_val_add hn u (k / n)
  by_cases hle : (down^[k / n] (visitedAt hn k)).1 ≤ k % n
  · have hcur := cur_val_of_le hne0 hle
    rw [hcur] at htarget
    have htn : k % n = n - 1 := by
      by_contra hcon
      have hlt : k % n + 1 < n := by
        have h1 : k % n < n := Nat.mod_lt k (NeZero.pos n)
        omega
      rw [Nat.mod_eq_of_lt hlt] at htarget
      omega
    have hpos : 1 ≤ (down^[k / n] (visitedAt hn k)).1 := by
      have h1 : (down^[k / n] (visitedAt hn k)).1 ≠ 0 :=
        fun hh => hne0 (Fin.ext hh)
      omega
    have hsucc : (down^[k / n] (visitedAt hn k)).1 - 1 = 0 := by
      have h2 : (k % n + 1) % n = 0 := by
        rw [htn]
        have h3 : n - 1 + 1 = n := by omega
        rw [h3, Nat.mod_self]
      rw [h2] at htarget
      omega
    rw [hflowval] at hsucc
    have hgoal : u.1 = (k / n) % (n - 1) := by
      have h1 : ((u + (k / n) • (-1 : Fin (n - 1))).1 + 1) - 1 = 0 := hsucc
      have h2 : (u + (k / n) • (-1 : Fin (n - 1))).1 = 0 := by omega
      rw [h2] at hshift
      simpa using hshift.symm
    rw [← huv, hgoal, htn]
    have h1 : (n - 1 + k / n) % (n - 1) = (k / n) % (n - 1) := by
      rw [Nat.add_mod]
      simp
    exact h1.symm
  · have hcur := cur_val_of_gt hle
    rw [hcur] at htarget
    have htn : k % n + 1 < n := by
      by_contra hcon
      have h1 : k % n = n - 1 := by
        have h2 : k % n < n := Nat.mod_lt k (NeZero.pos n)
        omega
      rw [h1] at htarget
      have h2 : (n - 1 + 1) % n = 0 := by
        have h3 : n - 1 + 1 = n := by omega
        rw [h3, Nat.mod_self]
      rw [h2] at htarget
      have h3 : (down^[k / n] (visitedAt hn k)).1 < n :=
        (down^[k / n] (visitedAt hn k)).2
      omega
    rw [Nat.mod_eq_of_lt htn] at htarget
    have htarget2 : (down^[k / n] (visitedAt hn k)).1 - 1 = k % n := by omega
    rw [hflowval] at htarget2
    have h2 : (u + (k / n) • (-1 : Fin (n - 1))).1 = k % n := by omega
    rw [h2] at hshift
    have hgoal : u.1 = (k % n + (k / n) % (n - 1)) % (n - 1) := by
      have h1 : (k % n + (k / n) % (n - 1)) % (n - 1) = u.1 := by
        rw [← hshift]
      exact h1.symm
    rw [← huv, hgoal, Nat.add_mod, Nat.mod_mod]
    exact mod_add_mod (k % n) (k / n) (n - 1)

/-- The visited token is periodic with period `n - 1`: this is the sweep
grouping. -/
theorem visitedAt_periodic (hn : 3 ≤ n) (k : ℕ) :
    visitedAt hn (k + (n - 1)) = visitedAt hn k := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have hkey : (k + (n - 1)) % n + (k + (n - 1)) / n =
      (k % n + k / n) + (n - 1) ∨
      (k + (n - 1)) % n + (k + (n - 1)) / n = (k % n + k / n) := by
    have h4 := Nat.div_add_mod k n
    by_cases h0 : k % n = 0
    · left
      have hmod : (k + (n - 1)) % n = n - 1 := by
        have h1 : k + (n - 1) = n * (k / n) + (n - 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have hdiv : (k + (n - 1)) / n = k / n := by
        apply Nat.div_eq_of_lt_le
        · have h10 : (k / n) * n = n * (k / n) := by ring
          rw [h10]
          have h4' : n * (k / n) + k % n = k := h4
          omega
        · have h10 : (k / n + 1) * n = n * (k / n) + n := by ring
          rw [h10]
          have h4' : n * (k / n) + k % n = k := h4
          omega
      rw [hmod, hdiv, h0]
      omega
    · right
      have ht0 : 1 ≤ k % n := Nat.pos_of_ne_zero h0
      have htn : k % n < n := Nat.mod_lt k (NeZero.pos n)
      have hdecomp : k + (n - 1) = n * (k / n + 1) + (k % n - 1) := by
        have h4' : n * (k / n) + k % n = k := h4
        have h10 : n * (k / n + 1) = n * (k / n) + n := by ring
        omega
      have hmod : (k + (n - 1)) % n = k % n - 1 := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k % n - 1 < n)]
      have hdiv : (k + (n - 1)) / n = k / n + 1 := by
        apply Nat.div_eq_of_lt_le
        · have h10 : (k / n + 1) * n = n * (k / n) + n := by ring
          rw [h10, hdecomp]
          have h4' : n * (k / n) + k % n = k := h4
          have h11 : n * (k / n + 1) = n * (k / n) + n := by ring
          omega
        · have h10 : (k / n + 1 + 1) * n = n * (k / n) + 2 * n := by ring
          rw [h10, hdecomp]
          have h4' : n * (k / n) + k % n = k := h4
          have h11 : n * (k / n + 1) = n * (k / n) + n := by ring
          omega
      rw [hmod, hdiv]
      omega
  have h1 := visitedAt_val hn (k + (n - 1))
  have h2 := visitedAt_val hn k
  have hmod : ((k + (n - 1)) % n + (k + (n - 1)) / n) % (n - 1) =
      (k % n + k / n) % (n - 1) := by
    rcases hkey with h | h
    · rw [h]
      rw [Nat.add_mod_right]
    · rw [h]
  rw [hmod] at h1
  have hval : (visitedAt hn (k + (n - 1))).1 = (visitedAt hn k).1 := by
    have hne1 : visitedAt hn (k + (n - 1)) ≠ 0 := visitedAt_ne_zero hn _
    have hne2 : visitedAt hn k ≠ 0 := visitedAt_ne_zero hn _
    have hp1 : 1 ≤ (visitedAt hn (k + (n - 1))).1 :=
      Nat.pos_of_ne_zero (fun hh => hne1 (Fin.ext hh))
    have hp2 : 1 ≤ (visitedAt hn k).1 :=
      Nat.pos_of_ne_zero (fun hh => hne2 (Fin.ext hh))
    omega
  exact Fin.ext hval

/-- One step across a round boundary (`k % n = n - 1`): the next toggle is
`⟨n - 1⟩`, via `toric_eq_toggle_prefix`. -/
theorem σk_succ_wrap (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k % n = n - 1) :
    σk (k + 1) σ = toggle ⟨n - 1, by omega⟩ (σk k σ) := by
  have hdiv : (k + 1) / n = k / n + 1 ∧ (k + 1) % n = 0 := by
    have h4 := Nat.div_add_mod k n
    have htn : k % n < n := Nat.mod_lt k (NeZero.pos n)
    have hdecomp : k + 1 = n * (k / n + 1) := by
      have h10 : n * (k / n + 1) = n * (k / n) + n := by ring
      omega
    constructor
    · rw [hdecomp]
      exact Nat.mul_div_cancel_left _ (by omega : 0 < n)
    · rw [hdecomp, Nat.mul_mod_right]
  unfold σk
  rw [hdiv.1, hdiv.2, hk]
  simp only [prefix_zero]
  rw [Function.iterate_succ_apply']
  exact toric_eq_toggle_prefix (by omega) _

/-- The visited token at a wrap step carries label `0`; the token with
`tokLab k x = 0` is a genuine stone token. -/
theorem tokLab_succ_wrap (hn : 3 ≤ n) (k : ℕ) (hk : k % n = n - 1)
    {y : Fin n} (hy : y ≠ 0) (hyx : tokLab k y ≠ 0) :
    tokLab (k + 1) y = tokLab k y := by
  have hdiv : (k + 1) / n = k / n + 1 ∧ (k + 1) % n = 0 := by
    have h4 := Nat.div_add_mod k n
    have htn : k % n < n := Nat.mod_lt k (NeZero.pos n)
    have hdecomp : k + 1 = n * (k / n + 1) := by
      have h10 : n * (k / n + 1) = n * (k / n) + n := by ring
      omega
    constructor
    · rw [hdecomp]
      exact Nat.mul_div_cancel_left _ (by omega : 0 < n)
    · rw [hdecomp, Nat.mul_mod_right]
  have hne : down^[k / n] y ≠ 0 := down_iter_ne_zero hn _ hy
  have htok_succ : tokLab (k + 1) y = down^[k / n + 1] y := by
    have hne' : down^[k / n + 1] y ≠ 0 := down_iter_ne_zero hn _ hy
    have hcond : ¬ (down^[k / n + 1] y).1 ≤ 0 := by
      intro hh
      have : (down^[k / n + 1] y).1 = 0 := by omega
      exact hne' (Fin.ext this)
    unfold tokLab
    rw [if_neg hy, hdiv.1, hdiv.2]
    unfold cur
    rw [if_neg hcond]
  have htok_k : tokLab k y = cur (k % n) (down^[k / n] y) := by
    simp [tokLab, hy]
  rw [htok_succ, htok_k, hk]
  rw [Function.iterate_succ_apply']
  have hdown : down (down^[k / n] y) =
      if down^[k / n] y = 1 then (-1 : Fin n) else down^[k / n] y - 1 := rfl
  rw [hdown]
  by_cases h3 : down^[k / n] y = 1
  · exfalso
    apply hyx
    rw [htok_k, hk, h3, cur_last_one (by omega : 2 ≤ n)]
  · rw [if_neg h3]
    have hcur := cur_val_of_le hne (show (down^[k / n] y).1 ≤ n - 1 from by
      have := (down^[k / n] y).2; omega)
    apply Fin.ext
    rw [Fin.val_sub_one_of_ne_zero hne]
    exact hcur.symm

/-- One toggle step, abstractly: if step `k` toggles labels `a, b` (with
`b = a + 1`), the visited token `x` carries `b` before and `a` after, all
other stone labels are unchanged, and the coin token swaps `a, b`, then
membership in the coin-gap filter is unchanged for every `y ∉ {0, x}`. -/
theorem mem_gap_succ_gen (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    {a b x : Fin n}
    (hσ : σk (k + 1) σ = toggle a (σk k σ))
    (hk1 : a + 1 = b)
    (htkx : tokLab k x = b) (htkx' : tokLab (k + 1) x = a)
    (htk0 : tokLab (k + 1) (0 : Fin n) = b)
    (htk0' : tokLab k (0 : Fin n) = a)
    (htok : ∀ y : Fin n, y ≠ 0 → y ≠ x → tokLab (k + 1) y = tokLab k y)
    {y : Fin n} (hy : y ≠ 0) (hyx : y ≠ x) :
    (y ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
    (y ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) := by
  have htky : tokLab (k + 1) y = tokLab k y := htok y hy hyx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hσ, htk0, htk0', htky]
  unfold toggle
  rw [hk1]
  by_cases hadj : Adj ((σk k σ).symm a)
      ((σk k σ).symm b)
  · rw [if_pos hadj]
    constructor
    · intro h
      refine ⟨hy, ?_⟩
      have hzne1 : tokLab k y ≠ a := by
        intro hc
        have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
        exact hy ((tokLab_injective hn k) h2)
      have hzne2 : tokLab k y ≠ b := by
        intro hc
        rw [← htkx] at hc
        exact hyx ((tokLab_injective hn k) hc)
      have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm a :=
        fun hh => hzne1 ((σk k σ).symm.injective hh)
      have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm b :=
        fun hh => hzne2 ((σk k σ).symm.injective hh)
      have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm a) ↔
          ((σk k σ).symm (tokLab k y) < (σk k σ).symm b) :=
        adj_lt_iff_left (a := (σk k σ).symm a)
          (b := (σk k σ).symm b)
          (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
      exact hiff.mpr h.2
    · intro h
      refine ⟨hy, ?_⟩
      have hzne1 : tokLab k y ≠ a := by
        intro hc
        have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
        exact hy ((tokLab_injective hn k) h2)
      have hzne2 : tokLab k y ≠ b := by
        intro hc
        rw [← htkx] at hc
        exact hyx ((tokLab_injective hn k) hc)
      have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm a :=
        fun hh => hzne1 ((σk k σ).symm.injective hh)
      have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm b :=
        fun hh => hzne2 ((σk k σ).symm.injective hh)
      have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm a) ↔
          ((σk k σ).symm (tokLab k y) < (σk k σ).symm b) :=
        adj_lt_iff_left (a := (σk k σ).symm a)
          (b := (σk k σ).symm b)
          (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
      exact hiff.mp h.2
  · rw [if_neg hadj]
    constructor
    · intro h
      refine ⟨hy, ?_⟩
      have h1 : (Equiv.swap (a : Fin n) (b : Fin n) * σk k σ).symm
          (tokLab k y) = (σk k σ).symm (Equiv.swap a
            b (tokLab k y)) := symm_swap_mul _ _ _ _
      have h2 : (Equiv.swap (a : Fin n) (b : Fin n) * σk k σ).symm
          b = (σk k σ).symm a := by
        rw [symm_swap_mul, Equiv.swap_apply_right]
      have h3 : Equiv.swap (a : Fin n) (b : Fin n) (tokLab k y) =
          tokLab k y := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hc
          rw [hc] at htky
          have h4 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
          exact hy ((tokLab_injective hn k) h4)
        · intro hc
          exact hyx ((tokLab_injective hn k) (by rw [hc, htkx]))
      unfold Before at h ⊢
      rw [h1, h2, h3] at h
      exact h.2
    · intro h
      refine ⟨hy, ?_⟩
      have h1 : (Equiv.swap (a : Fin n) (b : Fin n) * σk k σ).symm
          b = (σk k σ).symm a := by
        rw [symm_swap_mul, Equiv.swap_apply_right]
      have h3 : Equiv.swap (a : Fin n) (b : Fin n) (tokLab k y) =
          tokLab k y := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hc
          have h4 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
          exact hy ((tokLab_injective hn k) h4)
        · intro hc
          exact hyx ((tokLab_injective hn k) (by rw [hc, htkx]))
      unfold Before at h ⊢
      rw [h1, symm_swap_mul, h3]
      exact h.2



/-- One-step gap law, abstractly: under the same hypotheses as
`mem_gap_succ_gen`, the coin gap is sent by `swap ⟨p, _⟩ ⟨p + 1, _⟩` where
`p = rankOf σ x` is the visited token's word-rank. -/
theorem gapAt_succ_gen (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    {a b x : Fin n} (hx0 : x ≠ 0) (hab : a ≠ b)
    (hσ : σk (k + 1) σ = toggle a (σk k σ))
    (hk1 : a + 1 = b)
    (htkx : tokLab k x = b) (htkx' : tokLab (k + 1) x = a)
    (htk0 : tokLab (k + 1) (0 : Fin n) = b)
    (htk0' : tokLab k (0 : Fin n) = a)
    (htok : ∀ y : Fin n, y ≠ 0 → y ≠ x → tokLab (k + 1) y = tokLab k y) :
    (gapAt (k + 1) σ).1 =
      (Equiv.swap ⟨rankOf σ x, by
        have h1 := rankOf_lt σ x hx0
        omega⟩
        ⟨rankOf σ x + 1, by
        have h1 := rankOf_lt σ x hx0
        omega⟩ (gapAt k σ)).1 := by
  show (Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)).card = _
  -- the two filters agree on every `y ≠ x`
  have hagree : ∀ y : Fin n, y ≠ x →
      ((y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
        (y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ))) := by
    intro y hyx
    by_cases hy0 : y = 0
    · subst hy0
      simp [htk0, htk0']
    · have h2 := mem_gap_succ_gen hn σ k hσ hk1 htkx htkx' htk0 htk0' htok hy0 hyx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2
  -- membership of `x` itself, by toggle branch
  have hmem_old : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) ↔
      Before (tokLab k x) (tokLab k 0) (σk k σ) := by
    simp [hx0]
  have hmem_new : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
      Before (tokLab (k + 1) x) (tokLab (k + 1) 0) (σk (k + 1) σ) := by
    simp [hx0]
  -- membership of `x` itself in the two filters
  have hx_old_iff : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) ↔
      (σk k σ).symm b < (σk k σ).symm a := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [htkx, htk0']
    exact ⟨fun h => h.2, fun h => ⟨hx0, h⟩⟩
  have hx_new_iff : (x ∈ Finset.univ.filter fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
      (σk (k + 1) σ).symm a < (σk (k + 1) σ).symm b := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [htkx', htk0]
    exact ⟨fun h => h.2, fun h => ⟨hx0, h⟩⟩
  rw [hσ] at hx_new_iff
  unfold toggle at hx_new_iff
  rw [hk1] at hx_new_iff
  by_cases hadj : Adj ((σk k σ).symm a)
      ((σk k σ).symm b)
  · rw [if_pos hadj] at hx_new_iff
    -- In the adjacent case the state is unchanged, so `hx_new_iff` says `x`
    -- is in the new filter iff `pos ⟨k%n⟩ < pos ⟨k%n+1⟩`, while `hx_old_iff`
    -- says `x` is in the old filter iff the reverse holds.  Exactly one holds.
    have hlt_or : (σk k σ).symm a < (σk k σ).symm b ∨
        (σk k σ).symm b < (σk k σ).symm a := by
      have hne : (σk k σ).symm a ≠ (σk k σ).symm b :=
        fun hc => hab ((σk k σ).symm.injective hc)
      exact lt_or_gt_of_ne hne
    -- the filters differ only on `x`
    have hfilter : ∀ y : Fin n, y ≠ x →
        ((y ∈ Finset.univ.filter fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) ↔
         (y ∈ Finset.univ.filter fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ))) := by
      intro y hyx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hagree y hyx
    -- card comparison reformulated via erase: both filters have the same
    -- intersection with `univ.erase x`, because they agree on every `y ≠ x`
    set Fnew := Finset.univ.filter (fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) with hFnew
    set Fold := Finset.univ.filter (fun y : Fin n =>
      y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) with hFold
    have herase : Fnew.erase x = Fold.erase x := by
      ext y
      simp only [hFnew, hFold, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hyx, hy⟩
        refine ⟨hyx, ?_⟩
        exact (hagree y hyx).mp hy
      · rintro ⟨hyx, hy⟩
        refine ⟨hyx, ?_⟩
        exact (hagree y hyx).mpr hy
    have hcard_new : Fnew.card = (Fnew.erase x).card + (if x ∈ Fnew then 1 else 0) := by
      by_cases hxF : x ∈ Fnew
      · rw [if_pos hxF, ← Finset.card_erase_add_one hxF]
      · have h2 : Fnew.erase x = Fnew := Finset.erase_eq_of_notMem hxF
        rw [if_neg hxF, h2]
        simp
    have hcard_old : Fold.card = (Fold.erase x).card + (if x ∈ Fold then 1 else 0) := by
      by_cases hxF : x ∈ Fold
      · rw [if_pos hxF, ← Finset.card_erase_add_one hxF]
      · have h2 : Fold.erase x = Fold := Finset.erase_eq_of_notMem hxF
        rw [if_neg hxF, h2]
        simp
    have hgap_old : (gapAt k σ).1 = Fold.card := rfl
    rw [hcard_new, herase]
    -- now case on which side of the adjacent pair is left
    rcases hlt_or with hlt | hgt
    · -- pos ⟨k%n⟩ < pos ⟨k%n+1⟩: x ∈ Fnew, x ∉ Fold (by the two iffs)
      have hx_new_mem : x ∈ Fnew := by
        have h2 : Before (tokLab (k + 1) x) (tokLab (k + 1) 0) (σk k σ) := by
          rw [htkx', htk0]
          exact hlt
        have h3 : σk (k + 1) σ = σk k σ := by
          rw [hσ]
          unfold toggle
          rw [hk1, if_pos hadj]
        simp only [hFnew, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx0, by rw [h3]; exact h2⟩
      have hx_old_not : x ∉ Fold := by
        intro hm
        have h2 := hx_old_iff.mp hm
        omega
      rw [if_pos hx_new_mem]
      -- old gap equals p: count stones before ⟨k%n⟩; rank filter counts
      -- stones before tokLab k x = ⟨k%n+1⟩; adjacent positions with
      -- pos ⟨k%n⟩ < pos ⟨k%n+1⟩ give the same count.
      have hrank : rankOf σ x =
          (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card :=
        rankOf_tokLab hn σ k x hx0
      have hgap_eq : (gapAt k σ).1 = rankOf σ x := by
        rw [gapAt_val, hrank, htkx, htk0']
        apply Finset.card_bij (fun y _ => y)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, ?_⟩
          have hzne1 : tokLab k y ≠ a := by
            intro hc
            have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
            exact hy.1 ((tokLab_injective hn k) h2)
          have hzne2 : tokLab k y ≠ b := by
            intro hc
            rw [← htkx] at hc
            have h2 : y = x := (tokLab_injective hn k) hc
            have hlt : (σk k σ).symm (tokLab k x) < (σk k σ).symm a := by
              have h3 : (σk k σ).symm (tokLab k y) < (σk k σ).symm a := hy.2
              rw [h2] at h3
              exact h3
            rw [htkx] at hlt
            exact absurd hlt (by omega)
          have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm a :=
            fun hh => hzne1 ((σk k σ).symm.injective hh)
          have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm b :=
            fun hh => hzne2 ((σk k σ).symm.injective hh)
          have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm a) ↔
              ((σk k σ).symm (tokLab k y) < (σk k σ).symm b) :=
            adj_lt_iff_left (a := (σk k σ).symm a)
              (b := (σk k σ).symm b)
              (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
          exact hiff.mp hy.2
        · intro a _ b _ hab
          exact hab
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hy.1, ?_⟩
          have hzne1 : tokLab k y ≠ a := by
            intro hc
            have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
            exact hy.1 ((tokLab_injective hn k) h2)
          have hzne2 : tokLab k y ≠ b := by
            intro hc
            rw [← htkx] at hc
            have h2 : y = x := (tokLab_injective hn k) hc
            have h3 : (σk k σ).symm (tokLab k y) < (σk k σ).symm b := hy.2
            rw [h2, htkx] at h3
            exact absurd h3 (by omega)
          have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm a :=
            fun hh => hzne1 ((σk k σ).symm.injective hh)
          have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm b :=
            fun hh => hzne2 ((σk k σ).symm.injective hh)
          have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm a) ↔
              ((σk k σ).symm (tokLab k y) < (σk k σ).symm b) :=
            adj_lt_iff_left (a := (σk k σ).symm a)
              (b := (σk k σ).symm b)
              (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
          exact hiff.mpr hy.2
      -- now compute the swap value: gapAt k σ = ⟨p, _⟩, swap sends it to p+1
      have hgapFin : gapAt k σ = ⟨rankOf σ x, by
          have h1 := rankOf_lt σ x hx0
          omega⟩ := Fin.ext hgap_eq
      rw [hgapFin]
      rw [Equiv.swap_apply_left]
      have herase_eq : (Fold.erase x).card = rankOf σ x := by
        have h2 : Fold.erase x = Fold := Finset.erase_eq_of_notMem hx_old_not
        rw [h2]
        have h3 : Fold.card = (gapAt k σ).1 := rfl
        rw [h3]
        exact hgap_eq
      simp only [Fin.val_mk]
      omega
    · -- pos ⟨k%n+1⟩ < pos ⟨k%n⟩: x ∈ Fold (old), x ∉ Fnew; old gap = p+1
      have hx_old_mem : x ∈ Fold := by
        have h2 : (σk k σ).symm b < (σk k σ).symm a := hgt
        have h3 := hx_old_iff.mpr h2
        simp only [hFold, Finset.mem_filter, Finset.mem_univ, true_and] at h3 ⊢
        exact h3
      have hx_new_not : x ∉ Fnew := by
        intro hm
        have h3 : σk (k + 1) σ = σk k σ := by
          rw [hσ]
          unfold toggle
          rw [hk1, if_pos hadj]
        have h2 := hx_new_iff.mp (by
          simp only [hFnew, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          rw [h3] at hm
          exact hm)
        omega
      rw [if_neg hx_new_not]
      have hrank : rankOf σ x =
          (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card :=
        rankOf_tokLab hn σ k x hx0
      have hgap_eq : (gapAt k σ).1 = rankOf σ x + 1 := by
        have hset : (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) =
            insert x (Finset.univ.filter fun y : Fin n =>
            y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hyx : y = x
          · constructor
            · intro _
              exact Or.inl hyx
            · intro h
              rcases h with _
              · exact ⟨hyx.symm ▸ hx0, by
                    have h2 : Before (tokLab k y) (tokLab k 0) (σk k σ) := by
                      rw [hyx, htkx, htk0']
                      exact hgt
                    exact h2⟩
          · constructor
            · intro h
              refine Or.inr ⟨h.1, ?_⟩
              have hzne1 : tokLab k y ≠ a := by
                intro hc
                have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
                exact h.1 ((tokLab_injective hn k) h2)
              have hzne2 : tokLab k y ≠ b := by
                intro hc
                rw [← htkx] at hc
                exact hyx ((tokLab_injective hn k) hc)
              have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm a :=
                fun hh => hzne1 ((σk k σ).symm.injective hh)
              have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm b :=
                fun hh => hzne2 ((σk k σ).symm.injective hh)
              have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm a) ↔
                  ((σk k σ).symm (tokLab k y) < (σk k σ).symm b) :=
                adj_lt_iff_left (a := (σk k σ).symm a)
                  (b := (σk k σ).symm b)
                  (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
              rw [htkx]
              have h2' : (σk k σ).symm (tokLab k y) < (σk k σ).symm a := by
                rw [← htk0']
                exact h.2
              exact hiff.mp h2'
            · intro h
              rcases h with h | h
              · exact absurd h hyx
              · refine ⟨h.1, ?_⟩
                have hzne1 : tokLab k y ≠ a := by
                  intro hc
                  have h2 : tokLab k y = tokLab k (0 : Fin n) := by rw [hc, htk0']
                  exact h.1 ((tokLab_injective hn k) h2)
                have hzne2 : tokLab k y ≠ b := by
                  intro hc
                  rw [← htkx] at hc
                  exact hyx ((tokLab_injective hn k) hc)
                have hpos1 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm a :=
                  fun hh => hzne1 ((σk k σ).symm.injective hh)
                have hpos2 : (σk k σ).symm (tokLab k y) ≠ (σk k σ).symm b :=
                  fun hh => hzne2 ((σk k σ).symm.injective hh)
                have hiff : ((σk k σ).symm (tokLab k y) < (σk k σ).symm a) ↔
                    ((σk k σ).symm (tokLab k y) < (σk k σ).symm b) :=
                  adj_lt_iff_left (a := (σk k σ).symm a)
                    (b := (σk k σ).symm b)
                    (z := (σk k σ).symm (tokLab k y)) hadj hpos1 hpos2
                rw [htkx] at h
                have hgoal2 : Before (tokLab k y) (tokLab k 0) (σk k σ) := by
                  rw [htk0']
                  exact hiff.mpr h.2
                exact hgoal2
        rw [gapAt_val, hset, Finset.card_insert_of_notMem, ← hrank]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          have h2 : Before (tokLab k x) (tokLab k x) (σk k σ) := h.2
          simp [Before] at h2
      have hgapFin : gapAt k σ = ⟨rankOf σ x + 1, by
          have h1 := rankOf_lt σ x hx0
          omega⟩ := Fin.ext hgap_eq
      rw [hgapFin, Equiv.swap_apply_right]
      have herase_eq : (Fold.erase x).card = rankOf σ x := by
        have h2 : (Fold.erase x).card + 1 = Fold.card := Finset.card_erase_add_one hx_old_mem
        have h3 : Fold.card = (gapAt k σ).1 := rfl
        omega
      simp only [Fin.val_mk]
      omega
  · rw [if_neg hadj] at hx_new_iff
    have hswap1 : (Equiv.swap (a : Fin n) (b : Fin n) *
        σk k σ).symm a = (σk k σ).symm b := by
      rw [symm_swap_mul, Equiv.swap_apply_left]
    have hswap2 : (Equiv.swap (a : Fin n) (b : Fin n) *
        σk k σ).symm b = (σk k σ).symm a := by
      rw [symm_swap_mul, Equiv.swap_apply_right]
    rw [hswap1, hswap2] at hx_new_iff
    -- both filters equal as sets
    have hfilter_eq : (Finset.univ.filter fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) =
        (Finset.univ.filter fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyx : y = x
      · have hσeq : σk (k + 1) σ = Equiv.swap (a : Fin n)
            (b : Fin n) * σk k σ := by
          rw [hσ]
          unfold toggle
          rw [hk1, if_neg hadj]
        constructor
        · intro h
          have h2 : (σk k σ).symm b < (σk k σ).symm a := by
            have h3 : y ∈ Finset.univ.filter (fun y : Fin n =>
                y ≠ 0 ∧ Before (tokLab (k + 1) y) (tokLab (k + 1) 0) (σk (k + 1) σ)) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact h
            rw [hσeq] at h3
            rw [hyx] at h3
            have h4 := hx_new_iff.mp h3
            exact h4
          exact ⟨hyx.symm ▸ hx0, by rw [hyx, htkx, htk0']; exact h2⟩
        · intro h
          have h2 : (σk k σ).symm b < (σk k σ).symm a := by
            have h3 : Before (tokLab k y) (tokLab k 0) (σk k σ) := h.2
            rw [hyx, htkx, htk0'] at h3
            exact h3
          have h4 := hx_new_iff.mpr h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h4
          rw [← hyx] at h4
          rw [hσeq]
          exact h4
      · exact hagree y hyx
    have hcard_eq : (gapAt (k + 1) σ).1 = (gapAt k σ).1 := by
      rw [gapAt_val, gapAt_val, hfilter_eq]
    -- the swap fixes the gap: gap ∉ {p, p+1} in the nonadjacent case.
    -- Indeed gap = p iff x ∉ old filter ∧ …; use rankOf_tokLab counting:
    -- #before-coin = #before-x or #before-x ± 1 according as x is before coin.
    have hrank : rankOf σ x =
        (Finset.univ.filter fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)).card :=
      rankOf_tokLab hn σ k x hx0
    have hgap_ne : (gapAt k σ).1 ≠ rankOf σ x ∧ (gapAt k σ).1 ≠ rankOf σ x + 1 := by
      rw [gapAt_val, hrank]
      set Fcoin := Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k 0) (σk k σ)) with hFcoin
      set Fx := Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab k y) (tokLab k x) (σk k σ)) with hFx
      have hpos_ne : (σk k σ).symm (tokLab k x) ≠ (σk k σ).symm (tokLab k 0) := by
        intro hc
        have h2 : tokLab k x = tokLab k (0 : Fin n) :=
          (σk k σ).symm.injective hc
        exact hx0 ((tokLab_injective hn k) h2)
      by_cases hlt : (σk k σ).symm (tokLab k x) < (σk k σ).symm (tokLab k 0)
      · have hsub : Fx ⊆ Fcoin := by
          intro y hy
          simp only [hFx, hFcoin, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, ?_⟩
          unfold Before at hy ⊢
          omega
        have hxmem : x ∈ Fcoin := by
          simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hx0, hlt⟩
        have hxnot : x ∉ Fx := by
          simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          exact absurd h.2 (by simp [Before])
        have hstrict : Fx ⊂ Fcoin := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro heq
          rw [← heq] at hxmem
          exact hxnot hxmem
        have hcard1 : Fx.card < Fcoin.card := Finset.card_lt_card hstrict
        -- a second strict step: Fx ∪ {x} ⊊ Fcoin by nonadjacency
        have hmid : ∃ z ∈ Fcoin, z ∉ insert x Fx := by
          -- nonadjacency: positions of tokLab k x and tokLab k 0 differ by ≥ 2 in val,
          -- so the position strictly between them holds some stone token z
          have hgap2 : ((σk k σ).symm (tokLab k x)).1 + 2 ≤
              ((σk k σ).symm (tokLab k 0)).1 := by
            have hltv : ((σk k σ).symm (tokLab k x)).1 <
                ((σk k σ).symm (tokLab k 0)).1 := Fin.lt_def.mp hlt
            have hadjv : ¬ (((σk k σ).symm a).1 =
                ((σk k σ).symm b).1 + 1) := by
              intro hc
              apply hadj
              exact Or.inr hc.symm
            have hlink0 : ((σk k σ).symm (tokLab k 0)).1 =
                ((σk k σ).symm a).1 := by rw [htk0']
            have hlinkx : ((σk k σ).symm (tokLab k x)).1 =
                ((σk k σ).symm b).1 := by rw [htkx]
            omega
          have h7 : ((σk k σ).symm (tokLab k x)).1 + 1 <
              ((σk k σ).symm (tokLab k 0)).1 := by omega
          have hposlt : ((σk k σ).symm (tokLab k x)).1 + 1 < n := by
            have h2 := ((σk k σ).symm (tokLab k 0)).2
            omega
          obtain ⟨z, hzlabel⟩ : ∃ z : Fin n, tokLab k z =
              σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by
            exact ⟨Classical.choose (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩)),
              Classical.choose_spec (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩))⟩
          refine ⟨z, ?_, ?_⟩
          · simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro hz0
              have hzlabel0 : tokLab k (0 : Fin n) =
                  σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by
                rw [← hzlabel, hz0]
              have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
              have h4 := congrArg (fun q => (σk k σ).symm q) hzlabel0
              simp only [Equiv.symm_apply_apply] at h4
              have h5 := congrArg Fin.val h4
              simp only [Fin.val_mk] at h5
              have hval0 : ((σk k σ).symm (tokLab k (0 : Fin n))).1 =
                  ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 := by
                rw [h2]
              have h5' : ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 =
                  ((σk k σ).symm (tokLab k 0)).1 := rfl
              omega
            · unfold Before
              rw [hzlabel]
              have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩) =
                  ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by simp
              rw [h3]
              exact Fin.lt_def.mpr (by simp only [Fin.val_mk]; omega)
          · simp only [Finset.mem_insert, not_or]
            constructor
            · intro hz_eq
              rw [hz_eq] at hzlabel
              have h2 := congrArg (fun q => (σk k σ).symm q) hzlabel
              simp only [Equiv.symm_apply_apply] at h2
              have h6 := congrArg Fin.val h2
              simp only [Fin.val_mk] at h6
              omega
            · simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
              intro h
              have h2 : (σk k σ).symm (tokLab k z) < (σk k σ).symm (tokLab k x) := h.2
              rw [hzlabel] at h2
              have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩) =
                  ⟨((σk k σ).symm (tokLab k x)).1 + 1, hposlt⟩ := by simp
              rw [h3] at h2
              have h4 := Fin.lt_def.mp h2
              simp only [Fin.val_mk] at h4
              omega
        have hcard2 : (insert x Fx).card < Fcoin.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro y hy
            simp only [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hxmem
            · exact hsub hy
          · intro heq
            obtain ⟨z, hzF, hznot⟩ := hmid
            rw [← heq] at hzF
            exact hznot hzF
        have hcard3 : (insert x Fx).card = Fx.card + 1 := by
          rw [Finset.card_insert_of_notMem hxnot]
        constructor <;> omega
      · have hgt : (σk k σ).symm (tokLab k 0) < (σk k σ).symm (tokLab k x) :=
          lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hpos_ne)
        have hsub : Fcoin ⊆ Fx := by
          intro y hy
          simp only [hFx, hFcoin, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, ?_⟩
          unfold Before at hy ⊢
          omega
        have hxnotF : x ∉ Fx := by
          simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          exact absurd h.2 (by simp [Before])
        have hxnotC : x ∉ Fcoin := by
          simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          unfold Before at h
          omega
        have hmid : ∃ z ∈ Fx, z ∉ Fcoin := by
          -- coin before x, nonadjacent: a stone token sits strictly between
          have hgap2 : ((σk k σ).symm (tokLab k 0)).1 + 2 ≤
              ((σk k σ).symm (tokLab k x)).1 := by
            have hgtv : ((σk k σ).symm (tokLab k 0)).1 <
                ((σk k σ).symm (tokLab k x)).1 := Fin.lt_def.mp hgt
            have hadjv : ¬ (((σk k σ).symm a).1 + 1 =
                ((σk k σ).symm b).1) := by
              intro hc
              apply hadj
              exact Or.inl hc
            have hlink0 : ((σk k σ).symm (tokLab k 0)).1 =
                ((σk k σ).symm a).1 := by rw [htk0']
            have hlinkx : ((σk k σ).symm (tokLab k x)).1 =
                ((σk k σ).symm b).1 := by rw [htkx]
            omega
          have h7 : ((σk k σ).symm (tokLab k 0)).1 + 1 <
              ((σk k σ).symm (tokLab k x)).1 := by omega
          have hposlt : ((σk k σ).symm (tokLab k 0)).1 + 1 < n := by
            have h2 := ((σk k σ).symm (tokLab k x)).2
            omega
          obtain ⟨z, hzlabel⟩ : ∃ z : Fin n, tokLab k z =
              σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by
            exact ⟨Classical.choose (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩)),
              Classical.choose_spec (exists_tokLab_eq hn k
              (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩))⟩
          refine ⟨z, ?_, ?_⟩
          · simp only [hFx, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro hz0
              have hzlabel0 : tokLab k (0 : Fin n) =
                  σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by
                rw [← hzlabel, hz0]
              have h2 : tokLab k (0 : Fin n) = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := rfl
              have h4 := congrArg (fun q => (σk k σ).symm q) hzlabel0
              simp only [Equiv.symm_apply_apply] at h4
              have h5 := congrArg Fin.val h4
              simp only [Fin.val_mk] at h5
              have hval0 : ((σk k σ).symm (tokLab k (0 : Fin n))).1 =
                  ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 := by
                rw [h2]
              have h5' : ((σk k σ).symm ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩).1 =
                  ((σk k σ).symm (tokLab k 0)).1 := rfl
              omega
            · unfold Before
              rw [hzlabel]
              have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩) =
                  ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by simp
              rw [h3]
              exact Fin.lt_def.mpr (by simp only [Fin.val_mk]; omega)
          · simp only [hFcoin, Finset.mem_filter, Finset.mem_univ, true_and]
            intro h
            have h2 : (σk k σ).symm (tokLab k z) < (σk k σ).symm (tokLab k 0) := h.2
            rw [hzlabel] at h2
            have h3 : (σk k σ).symm (σk k σ ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩) =
                ⟨((σk k σ).symm (tokLab k 0)).1 + 1, hposlt⟩ := by simp
            rw [h3] at h2
            have h4 := Fin.lt_def.mp h2
            simp only [Fin.val_mk] at h4
            omega
        have hstrict : Fcoin ⊂ Fx := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro heq
          obtain ⟨z, hzF, hzC⟩ := hmid
          rw [← heq] at hzF
          exact hzC hzF
        have hcard1 : Fcoin.card < Fx.card := Finset.card_lt_card hstrict
        constructor <;> omega
    have hfix : Equiv.swap (⟨rankOf σ (x), by
        have h1 := rankOf_lt σ (x) (hx0)
        omega⟩ : Fin n) (⟨rankOf σ (x) + 1, by
        have h1 := rankOf_lt σ (x) (hx0)
        omega⟩ : Fin n) (gapAt k σ) = gapAt k σ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro hc
        apply hgap_ne.1
        have h2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at h2
        exact h2
      · intro hc
        apply hgap_ne.2
        have h2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at h2
        exact h2
    have hgoal : (gapAt (k + 1) σ).1 =
        (Equiv.swap (⟨rankOf σ (x), by
          have h1 := rankOf_lt σ (x) (hx0)
          omega⟩ : Fin n) (⟨rankOf σ (x) + 1, by
          have h1 := rankOf_lt σ (x) (hx0)
          omega⟩ : Fin n) (gapAt k σ)).1 := by
      rw [hcard_eq, hfix]
    exact hgoal

theorem wrap_succ_mod (hn : 3 ≤ n) (k : ℕ) (hk : k % n = n - 1) :
    (k + 1) % n = 0 ∧ (k + 1) / n = k / n + 1 := by
  have h4 := Nat.div_add_mod k n
  have htn : k % n < n := Nat.mod_lt k (NeZero.pos n)
  have hdecomp : k + 1 = n * (k / n + 1) := by
    have h10 : n * (k / n + 1) = n * (k / n) + n := by ring
    omega
  constructor
  · rw [hdecomp, Nat.mul_mod_right]
  · rw [hdecomp]
    exact Nat.mul_div_cancel_left _ (by omega : 0 < n)

theorem tokLab_visitedAt_wrap (hn : 3 ≤ n) (k : ℕ) (hk : k % n = n - 1) :
    tokLab k (visitedAt hn k) = 0 := by
  have h1 := visitedAt_spec hn k
  apply Fin.ext
  rw [h1]
  simp only [Fin.val_mk]
  rw [hk]
  have h2 : n - 1 + 1 = n := by omega
  rw [h2, Nat.mod_self]
  rfl

theorem tokLab_succ_visitedAt_wrap (hn : 3 ≤ n) (k : ℕ) (hk : k % n = n - 1) :
    tokLab (k + 1) (visitedAt hn k) = ⟨n - 1, by omega⟩ := by
  have hx0 : visitedAt hn k ≠ 0 := visitedAt_ne_zero hn k
  have hdiv := wrap_succ_mod hn k hk
  have hne : down^[k / n] (visitedAt hn k) ≠ 0 := down_iter_ne_zero hn _ hx0
  have htok_succ : tokLab (k + 1) (visitedAt hn k) = down^[k / n + 1] (visitedAt hn k) := by
    have hne' : down^[k / n + 1] (visitedAt hn k) ≠ 0 := down_iter_ne_zero hn _ hx0
    have hcond : ¬ (down^[k / n + 1] (visitedAt hn k)).1 ≤ 0 := by
      intro hh
      have : (down^[k / n + 1] (visitedAt hn k)).1 = 0 := by omega
      exact hne' (Fin.ext this)
    unfold tokLab
    rw [if_neg hx0, hdiv.2, hdiv.1]
    unfold cur
    rw [if_neg hcond]
  have hflow1 : down^[k / n] (visitedAt hn k) = 1 := by
    have htok_k : tokLab k (visitedAt hn k) =
        cur (k % n) (down^[k / n] (visitedAt hn k)) := by
      simp [tokLab, hx0]
    have hspec0 := tokLab_visitedAt_wrap hn k hk
    rw [htok_k, hk] at hspec0
    have hcur1 : cur (n - 1) (1 : Fin n) = 0 := cur_last_one (by omega : 2 ≤ n)
    have hone0 : (1 : Fin n) ≠ 0 := by
      intro hc
      have hv := congrArg Fin.val hc
      rw [Fin.val_one'] at hv
      simp at hv
      omega
    exact cur_inj hne hone0 (by rw [hspec0, hcur1])
  rw [htok_succ, Function.iterate_succ_apply', hflow1]
  have hdown1 : down (1 : Fin n) = ⟨n - 1, by omega⟩ := by
    rw [show down (1 : Fin n) = (-1 : Fin n) from by unfold down; rw [if_pos rfl],
      neg_one_eq (by omega : 2 ≤ n)]
  exact hdown1

theorem tokLab_zero_succ_wrap (hn : 3 ≤ n) (k : ℕ) (hk : k % n = n - 1) :
    tokLab (k + 1) (0 : Fin n) = 0 := by
  have hdiv := wrap_succ_mod hn k hk
  unfold tokLab
  rw [if_pos rfl]
  apply Fin.ext
  simp only [Fin.val_mk]
  rw [hdiv.1]
  rfl

theorem neg_one_fin_add_one (hn : 3 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add]
  have h1 : (1 : Fin n).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  simp only [Fin.val_mk, Fin.val_zero]
  have h2 : n - 1 + 1 = n := by omega
  rw [h2, Nat.mod_self]

/-- One-step gap law at a wrap step (`k % n = n - 1`), in `Fin n` form. -/
theorem gapAt_succ_wrap (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k % n = n - 1) :
    gapAt (k + 1) σ =
      Equiv.swap ⟨rankOf σ (visitedAt hn k), by
        have h1 := rankOf_lt σ (visitedAt hn k) (visitedAt_ne_zero hn k)
        omega⟩
        ⟨rankOf σ (visitedAt hn k) + 1, by
        have h1 := rankOf_lt σ (visitedAt hn k) (visitedAt_ne_zero hn k)
        omega⟩ (gapAt k σ) := by
  have hx0 : visitedAt hn k ≠ 0 := visitedAt_ne_zero hn k
  have hab : (⟨n - 1, by omega⟩ : Fin n) ≠ 0 := by
    intro hc
    have hv := congrArg Fin.val hc
    simp only [Fin.val_mk, Fin.val_zero] at hv
    omega
  apply Fin.ext
  exact gapAt_succ_gen hn σ k hx0 hab (σk_succ_wrap hn σ k hk)
    (neg_one_fin_add_one hn)
    (tokLab_visitedAt_wrap hn k hk)
    (tokLab_succ_visitedAt_wrap hn k hk)
    (tokLab_zero_succ_wrap hn k hk)
    (Fin.ext (by simp [tokLab, hk]))
    (fun y hy hyx => tokLab_succ_wrap hn k hk hy (fun hc => by
      apply hyx
      apply (tokLab_injective hn k)
      rw [tokLab_visitedAt_wrap hn k hk]
      exact hc))

/-- One-step gap law at a mid step, in `Fin n` form. -/
theorem gapAt_succ_mid (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k % n + 1 < n) :
    gapAt (k + 1) σ =
      Equiv.swap ⟨rankOf σ (visitedAt hn k), by
        have h1 := rankOf_lt σ (visitedAt hn k) (visitedAt_ne_zero hn k)
        omega⟩
        ⟨rankOf σ (visitedAt hn k) + 1, by
        have h1 := rankOf_lt σ (visitedAt hn k) (visitedAt_ne_zero hn k)
        omega⟩ (gapAt k σ) := by
  have hval := gapAt_succ_mid_val hn σ k hk
  simp only [visitedAt_mid hn k hk]
  exact Fin.ext hval

/-- Unified one-step gap law for every step `k`. -/
theorem gapAt_succ_all (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    gapAt (k + 1) σ =
      Equiv.swap ⟨rankOf σ (visitedAt hn k), by
        have h1 := rankOf_lt σ (visitedAt hn k) (visitedAt_ne_zero hn k)
        omega⟩
        ⟨rankOf σ (visitedAt hn k) + 1, by
        have h1 := rankOf_lt σ (visitedAt hn k) (visitedAt_ne_zero hn k)
        omega⟩ (gapAt k σ) := by
  by_cases hk : k % n + 1 < n
  · exact gapAt_succ_mid hn σ k hk
  · have hmod : k % n < n := Nat.mod_lt k (NeZero.pos n)
    have hwrap : k % n = n - 1 := by omega
    exact gapAt_succ_wrap hn σ k hwrap

/-- The edge swap on gap values for word-rank `p`: `p ↔ p + 1`. -/
noncomputable def edgeSwap (p : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨p.1, by have h1 := p.2; omega⟩ ⟨p.1 + 1, by have h1 := p.2; omega⟩

/-- One-step gap map at step `k`: the edge swap for the visited token. -/
noncomputable def stepFun (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  edgeSwap ⟨rankOf σ (visitedAt hn k), rankOf_lt σ _ (visitedAt_ne_zero hn k)⟩

theorem stepFun_apply (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    stepFun hn σ k (gapAt k σ) = gapAt (k + 1) σ := by
  have h := gapAt_succ_all hn σ k
  unfold stepFun edgeSwap
  rw [← h]

theorem edgeSwap_congr_val {p q : Fin (n - 1)} (h : p.1 = q.1) :
    edgeSwap p = edgeSwap q := by
  unfold edgeSwap
  rw [Fin.ext h]

theorem stepFun_periodic (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    stepFun hn σ (k + (n - 1)) = stepFun hn σ k := by
  unfold stepFun
  apply edgeSwap_congr_val
  simp only [Fin.val_mk]
  rw [visitedAt_periodic hn k]

theorem stepFun_add_mul_period (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (s k : ℕ) :
    stepFun hn σ (k + s * (n - 1)) = stepFun hn σ k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show k + (s + 1) * (n - 1) = (k + s * (n - 1)) + (n - 1) from by ring,
      stepFun_periodic hn σ, ih]

/-- The sweep permutation: composite of the `n - 1` step maps over one
sweep, in visit order, as a permutation. -/
noncomputable def cycPerm (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  (List.finRange (n - 1)).foldl (fun acc j => stepFun hn σ j.1 * acc) 1

/-- One sweep (from a multiple of `n - 1`) acts on the gap by `cycPerm`. -/
theorem gapAt_sweep_at (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (s : ℕ) :
    gapAt ((s + 1) * (n - 1)) σ = cycPerm hn σ (gapAt (s * (n - 1)) σ) := by
  have hgen : ∀ j : ℕ, j ≤ n - 1 →
      gapAt (s * (n - 1) + j) σ =
        ((List.finRange (n - 1)).take j).foldl
          (fun acc i => stepFun hn σ (s * (n - 1) + i.1) * acc) 1
          (gapAt (s * (n - 1)) σ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j < n - 1 := Nat.lt_of_succ_le hj
      have htake : (List.finRange (n - 1)).take (j + 1) =
          (List.finRange (n - 1)).take j ++ [⟨j, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem]
        · rw [List.getElem_finRange]
          congr 1
        · simp [hlt]
      rw [show s * (n - 1) + (j + 1) = (s * (n - 1) + j) + 1 from by omega]
      rw [← stepFun_apply hn σ (s * (n - 1) + j), ih (by omega : j ≤ n - 1)]
      rw [htake, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [← Equiv.Perm.mul_apply]
  have hfin := hgen (n - 1) (le_refl _)
  rw [show s * (n - 1) + (n - 1) = (s + 1) * (n - 1) from by ring] at hfin
  rw [hfin]
  have htake_all : (List.finRange (n - 1)).take (n - 1) = List.finRange (n - 1) := by
    rw [List.take_of_length_le]
    simp
  rw [htake_all]
  unfold cycPerm
  congr 1
  have hfold : ∀ (l : List (Fin (n - 1))) (acc : Equiv.Perm (Fin n)),
      l.foldl (fun a i => stepFun hn σ (s * (n - 1) + i.1) * a) acc =
        l.foldl (fun a i => stepFun hn σ i.1 * a) acc := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [Nat.add_comm (s * (n - 1)) i.1, stepFun_add_mul_period hn σ s i.1]
      exact ih _
  exact hfold _ _

/-- Support of `swap x m * f` when `x` is moved by `f` and `m` is fixed. -/
theorem support_swap_mul_new {α : Type*} [DecidableEq α] [Fintype α]
    {f : Equiv.Perm α} {x m : α} (hx : f x ≠ x) (hm : f m = m) :
    (Equiv.swap x m * f).support = insert m f.support := by
  have hxm : x ≠ m := by
    intro hc
    rw [hc, hm] at hx
    exact hx rfl
  have hfx_ne_m : f x ≠ m := by
    intro hc
    have h2 : f x = f m := by rw [hc, hm]
    have h3 : x = m := f.injective h2
    exact hxm h3
  ext y
  simp only [Equiv.Perm.mem_support, Finset.mem_insert]
  by_cases hym : y = m
  · subst hym
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      simp [Equiv.Perm.mul_apply, hm, hxm]
  · by_cases hyx : y = x
    · subst hyx
      constructor
      · intro _
        exact Or.inr hx
      · intro _
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hfx_ne_m]
        exact hx
    · by_cases hfx : f y = x
      · constructor
        · intro _
          exact Or.inr (by rw [hfx]; exact fun hc => hyx hc.symm)
        · intro _
          intro hc
          rw [Equiv.Perm.mul_apply, hfx, Equiv.swap_apply_left] at hc
          exact hym hc.symm
      · have hfm : f y ≠ m ∨ y = m := by
          by_cases hh : f y = m
          · right
            have h2 : f y = f m := by rw [hh, hm]
            exact f.injective h2
          · exact Or.inl hh
        have hgy : (Equiv.swap x m * f) y = f y := by
          rw [Equiv.Perm.mul_apply]
          apply Equiv.swap_apply_of_ne_of_ne
          · rcases hfm with h | h
            · exact fun hc => hfx hc
            · exact absurd h hym
          · rcases hfm with h | h
            · exact h
            · exact absurd h hym
        rw [hgy]
        constructor
        · intro hc
          exact Or.inr hc
        · intro hc
          rcases hc with hc | hc
          · exact absurd hc hym
          · exact hc

/-- Adjoining a new point `m` to a cycle `f` at a moved point `x`:
`swap x m * f` is again a cycle. -/
theorem isCycle_swap_mul_new {α : Type*} [DecidableEq α] [Fintype α]
    {f : Equiv.Perm α} (hf : Equiv.Perm.IsCycle f) {x m : α}
    (hx : f x ≠ x) (hm : f m = m) :
    Equiv.Perm.IsCycle (Equiv.swap x m * f) := by
  have hxm : x ≠ m := by
    intro hc
    rw [hc, hm] at hx
    exact hx rfl
  have hg_support : ∀ y : α, (Equiv.swap x m * f) y ≠ y ↔ y = m ∨ f y ≠ y := by
    intro y
    have h := Finset.ext_iff.mp (support_swap_mul_new hx hm) y
    simp only [Equiv.Perm.mem_support, Finset.mem_insert] at h
    exact h
  have hg_x : (Equiv.swap x m * f) x ≠ x := (hg_support x).mpr (Or.inr hx)
  have hpow : ∀ k : ℕ, (f ^ k) x = f^[k] x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  have horbit_ne_m : ∀ j : ℕ, f^[j] x ≠ m := by
    intro j
    induction j with
    | zero => exact fun hc => hxm hc
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro hc
      have h2 : f (f^[j] x) = f m := by rw [hc, hm]
      exact ih (f.injective h2)
  have hper_pos : 0 < Function.minimalPeriod f x := by
    have hmem : x ∈ Function.periodicPts f :=
      ⟨orderOf f, orderOf_pos f, by
        have h1 : (f ^ orderOf f) x = x := by rw [pow_orderOf_eq_one]; rfl
        rw [hpow] at h1
        exact h1⟩
    exact Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hne_of_lt : ∀ j : ℕ, 0 < j → j < Function.minimalPeriod f x → f^[j] x ≠ x := by
    intro j hj0 hj hc
    have hdvd : Function.minimalPeriod f x ∣ j :=
      Function.IsPeriodicPt.minimalPeriod_dvd hc
    have := Nat.le_of_dvd hj0 hdvd
    omega
  have hkey : ∀ j : ℕ, j ≤ Function.minimalPeriod f x →
      (Equiv.swap x m * f)^[j] x = if j = Function.minimalPeriod f x then m else f^[j] x := by
    intro j hj
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [if_neg (by omega : (0 : ℕ) ≠ Function.minimalPeriod f x)]
    | succ j ih =>
      have hjle : j ≤ Function.minimalPeriod f x := Nat.le_of_succ_le hj
      have hij := ih hjle
      rw [Function.iterate_succ_apply', hij]
      by_cases hcase : j = Function.minimalPeriod f x
      · omega
      · rw [if_neg hcase]
        by_cases htop : j + 1 = Function.minimalPeriod f x
        · rw [if_pos htop]
          rw [Equiv.Perm.mul_apply,
            show f (f^[j] x) = f^[j + 1] x from (Function.iterate_succ_apply' f j x).symm]
          have hper : f^[Function.minimalPeriod f x] x = x :=
            Function.isPeriodicPt_minimalPeriod f x
          rw [htop, hper, Equiv.swap_apply_left]
        · rw [if_neg htop]
          rw [Equiv.Perm.mul_apply]
          have h1 : f^[j + 1] x ≠ x := hne_of_lt (j + 1) (by omega) (by omega)
          have h2 : f^[j + 1] x ≠ m := horbit_ne_m _
          rw [show f (f^[j] x) = f^[j + 1] x from (Function.iterate_succ_apply' f j x).symm]
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
  refine ⟨x, hg_x, ?_⟩
  intro y hy
  rcases (hg_support y).mp hy with hym | hfy
  · refine ⟨(Function.minimalPeriod f x : ℤ), ?_⟩
    have h1 := hkey (Function.minimalPeriod f x) (le_refl _)
    rw [if_pos rfl] at h1
    have h2 : ((Equiv.swap x m * f) ^ (Function.minimalPeriod f x : ℤ)) x =
        ((Equiv.swap x m * f)^[Function.minimalPeriod f x] : α → α) x := by
      rw [zpow_natCast]
      rfl
    rw [hym, h2, h1]
  · obtain ⟨j₀, hj₀⟩ := hf.exists_pow_eq hx hfy
    set q := j₀ / Function.minimalPeriod f x with hq
    set r := j₀ % Function.minimalPeriod f x with hr
    have hdecomp : j₀ = r + Function.minimalPeriod f x * q := by
      rw [hr, hq]
      have := Nat.div_add_mod j₀ (Function.minimalPeriod f x)
      omega
    have hfr : f^[r] x = y := by
      rw [← hj₀, hpow, hdecomp]
      have h1 : ∀ t : ℕ, f^[r + Function.minimalPeriod f x * t] x = f^[r] x := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show r + Function.minimalPeriod f x * (t + 1) =
              (r + Function.minimalPeriod f x * t) + Function.minimalPeriod f x from by ring,
            Function.iterate_add_minimalPeriod_eq, ih]
      exact (h1 q).symm
    have hrlt : r < Function.minimalPeriod f x := Nat.mod_lt _ hper_pos
    have hrle : r ≠ Function.minimalPeriod f x := by omega
    have h1 := hkey r (by omega)
    rw [if_neg hrle] at h1
    refine ⟨(r : ℤ), ?_⟩
    have h2 : ((Equiv.swap x m * f) ^ (r : ℤ)) x =
        ((Equiv.swap x m * f)^[r] : α → α) x := by
      rw [zpow_natCast]
      rfl
    rw [h2, h1, hfr]

/-- Product of edge swaps over a list of word-ranks, in list order. -/
noncomputable def pathProd (l : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (l.map edgeSwap).prod

theorem swap_conj_apply (A : Equiv.Perm (Fin n)) (a b : Fin n) :
    A * Equiv.swap a b * A⁻¹ = Equiv.swap (A a) (A b) := by
  apply Equiv.ext
  intro z
  by_cases hz : z = A a
  · rw [hz]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · by_cases hz2 : z = A b
    · rw [hz2]
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    · have h1 : A⁻¹ z ≠ a := by
        intro hc
        apply hz
        rw [← hc]
        simp
      have h2 : A⁻¹ z ≠ b := by
        intro hc
        apply hz2
        rw [← hc]
        simp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [Equiv.swap_apply_of_ne_of_ne hz hz2]

theorem pathProd_support_le (l : List (Fin (n - 1))) (m : ℕ)
    (hl : ∀ v ∈ l, v.1 < m) :
    (pathProd l).support ⊆ Finset.univ.filter (fun j : Fin n => j.1 < m + 1) := by
  unfold pathProd
  induction l with
  | nil =>
    simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    have h1 : (edgeSwap v).support ⊆ Finset.univ.filter (fun j : Fin n => j.1 < m + 1) := by
      have hv := hl v (by simp)
      unfold edgeSwap
      rw [Equiv.Perm.support_swap]
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl
        · simp only [Fin.val_mk]; omega
        · simp only [Fin.val_mk]; omega
      · intro hc
        have hv2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at hv2
        omega
    have h2 := ih (fun w hw => hl w (by simp [hw]))
    have h3 := Equiv.Perm.support_mul_le (edgeSwap v) (l.map edgeSwap).prod
    intro j hj
    have hj' := h3 hj
    simp only [Finset.mem_union] at hj'
    rcases hj' with h | h
    · exact h1 h
    · exact h2 h

theorem pathProd_apply_of_gt (l : List (Fin (n - 1))) (m : ℕ)
    (hl : ∀ v ∈ l, v.1 + 1 < m) (j : Fin n) (hj : m ≤ j.1) :
    pathProd l j = j := by
  unfold pathProd
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    have hv := hl v (by simp)
    have h1 : edgeSwap v j = j := by
      unfold edgeSwap
      apply Equiv.swap_apply_of_ne_of_ne
      · intro hc
        have hv2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at hv2
        omega
      · intro hc
        have hv2 := congrArg Fin.val hc
        simp only [Fin.val_mk] at hv2
        omega
    rw [Equiv.Perm.mul_apply, ih (fun w hw => hl w (by simp [hw])), h1]

theorem list_split_mem {α : Type*} (l : List α) {v : α} (h : v ∈ l) :
    ∃ s t : List α, l = s ++ v :: t := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a = v
    · exact ⟨[], l, by simp [ha]⟩
    · have h' : v ∈ l := by
        simp only [List.mem_cons] at h
        rcases h with h | h
        · exact (ha h.symm).elim
        · exact h
      obtain ⟨s, t, hs⟩ := ih h'
      exact ⟨a :: s, t, by rw [hs]; simp⟩

theorem list_eq_singleton_of_all_eq {α : Type*} {l : List α} {v : α}
    (hnd : l.Nodup) (hmem : v ∈ l) (hall : ∀ w ∈ l, w = v) : l = [v] := by
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    have hav : a = v := hall a (by simp)
    have hl' : l = [] := by
      by_contra hne
      obtain ⟨b, hb⟩ : ∃ b, b ∈ l := by
        cases l with
        | nil => exact absurd rfl hne
        | cons b t => exact ⟨b, by simp⟩
      have hbv : b = v := hall b (by simp [hb])
      rw [List.nodup_cons] at hnd
      apply hnd.1
      rw [hav, ← hbv]
      exact hb
    rw [hl', hav]

/-- The product of the path-edge swaps over any ordering of the edges
`0, …, m` is an `(m+2)`-cycle supported on `{j | j.1 < m + 2}`.
Induction deleting the last edge `(m, m+1)`. -/
theorem cycle_prod_path (m : ℕ) (hm : m < n - 1) (l : List (Fin (n - 1)))
    (hnd : l.Nodup) (hl : ∀ v ∈ l, v.1 ≤ m)
    (hcov : ∀ i : ℕ, i ≤ m → ∃ v ∈ l, v.1 = i) :
    (pathProd l).IsCycle ∧
      (pathProd l).support = Finset.univ.filter (fun j : Fin n => j.1 < m + 2) := by
  induction m generalizing l with
  | zero =>
    haveI : NeZero (n - 1) := ⟨by omega⟩
    obtain ⟨v, hvl, hv⟩ := hcov 0 (by omega)
    have hall : ∀ w ∈ l, w = v := by
      intro w hw
      have hw1 := hl w hw
      apply Fin.ext
      omega
    have hle : l = [v] := list_eq_singleton_of_all_eq hnd hvl hall
    have hv0 : v.1 = 0 := hv
    subst hle
    have he1 : (⟨v.1, by have h1 := v.2; omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hv0
    have he2 : (⟨v.1 + 1, by have h1 := v.2; omega⟩ : Fin n) = ⟨1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro hc
      have hv2 := congrArg Fin.val hc
      simp only [Fin.val_mk] at hv2
      omega
    constructor
    · unfold pathProd edgeSwap
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [he1, he2]
      exact Equiv.Perm.isCycle_swap hne01
    · unfold pathProd edgeSwap
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [he1, he2, Equiv.Perm.support_swap hne01]
      apply Finset.ext
      intro j
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · simp
        · simp
      · intro hj
        have hj2 : j.1 < 2 := hj
        have hc : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hc with h | h
        · left
          apply Fin.ext
          simp [h]
        · right
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
  | succ m ih =>
    have hm' : m < n - 1 := by omega
    obtain ⟨vstar, hvstar_mem, hvstar_val⟩ := hcov (m + 1) (le_refl _)
    obtain ⟨l₁, l₂, hl_split⟩ := list_split_mem l hvstar_mem
    have hnd_split : ((l₁ ++ [vstar]) ++ l₂).Nodup := by
      have h2 : l₁ ++ vstar :: l₂ = (l₁ ++ [vstar]) ++ l₂ := by simp
      rw [hl_split, h2] at hnd
      exact hnd
    have hdisj := List.disjoint_of_nodup_append hnd_split
    have hnd_s : (l₁ ++ [vstar]).Nodup := List.Nodup.of_append_left hnd_split
    have hdisj_s := List.disjoint_of_nodup_append hnd_s
    have hnd_l1 : l₁.Nodup := List.Nodup.of_append_left hnd_s
    have hnd_l2 : l₂.Nodup := List.Nodup.of_append_right hnd_split
    have hvstar_notin_l1 : vstar ∉ l₁ := by
      intro hc
      rw [List.disjoint_left] at hdisj_s
      exact hdisj_s hc (by simp)
    have hvstar_notin_l2 : vstar ∉ l₂ := by
      intro hc
      rw [List.disjoint_left] at hdisj
      exact hdisj (by simp) hc
    have hnd_l' : (l₁ ++ l₂).Nodup := by
      have h3 : List.Disjoint l₁ l₂ := by
        rw [List.disjoint_left] at hdisj ⊢
        intro x hx1 hx2
        exact hdisj (List.mem_append_left _ hx1) hx2
      exact List.Nodup.append hnd_l1 hnd_l2 h3
    have hl1 : ∀ v ∈ l₁, v.1 ≤ m := by
      intro v hv
      have hv1 := hl v (by rw [hl_split]; exact List.mem_append_left _ hv)
      by_contra hcon
      push_neg at hcon
      have hvm : v.1 = m + 1 := by omega
      have hveq : v = vstar := Fin.ext (by rw [hvm, hvstar_val])
      exact hvstar_notin_l1 (hveq ▸ hv)
    have hl2 : ∀ v ∈ l₂, v.1 ≤ m := by
      intro v hv
      have hv1 := hl v (by rw [hl_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv))
      by_contra hcon
      push_neg at hcon
      have hvm : v.1 = m + 1 := by omega
      have hveq : v = vstar := Fin.ext (by rw [hvm, hvstar_val])
      exact hvstar_notin_l2 (hveq ▸ hv)
    have hcov' : ∀ i : ℕ, i ≤ m → ∃ v ∈ l₁ ++ l₂, v.1 = i := by
      intro i hi
      obtain ⟨v, hvm, hv⟩ := hcov i (by omega)
      by_cases hveq : v = vstar
      · have : i = m + 1 := by rw [← hv, hveq, hvstar_val]
        omega
      · refine ⟨v, ?_, hv⟩
        rw [hl_split] at hvm
        simp only [List.mem_append, List.mem_cons] at hvm ⊢
        rcases hvm with h | h | h
        · exact Or.inl h
        · exact absurd h hveq
        · exact Or.inr h
    obtain ⟨hf_cycle, hf_supp⟩ := ih hm' (l₁ ++ l₂) hnd_l'
      (by intro v hv; simp only [List.mem_append] at hv
          rcases hv with h | h
          · exact hl1 v h
          · exact hl2 v h) hcov'
    set A := pathProd l₁ with hA
    set B := pathProd l₂ with hB
    set f := pathProd (l₁ ++ l₂) with hf_def
    have hf_eq : f = A * B := by
      rw [hf_def, hA, hB]
      simp only [pathProd, List.map_append, List.prod_append]
    have hprod : pathProd l = A * edgeSwap vstar * B := by
      rw [hl_split]
      unfold pathProd
      rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      rfl
    have hA_fix : A ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := by
      apply pathProd_apply_of_gt l₁ (m + 2)
      · intro v hv
        have := hl1 v hv
        omega
      · simp
    have hA_supp : A.support ⊆ Finset.univ.filter (fun j : Fin n => j.1 < m + 2) := by
      have h := pathProd_support_le l₁ (m + 1) (fun v hv => by
        have := hl1 v hv; omega)
      exact h
    set xpt := A ⟨m + 1, by omega⟩ with hxpt
    have hxpt_lt : xpt.1 < m + 2 := by
      by_contra hge
      push Not at hge
      have hfix : A xpt = xpt := by
        have hgt : ∀ v ∈ l₁, v.1 + 1 < xpt.1 := by
          intro v hv
          have hv1 := hl1 v hv
          omega
        exact pathProd_apply_of_gt l₁ xpt.1 hgt xpt (le_refl _)
      have h2 : (⟨m + 1, by omega⟩ : Fin n) = xpt := by
        have h3 : A⁻¹ xpt = ⟨m + 1, by omega⟩ := by
          rw [hxpt]
          simp
        have h4 : A⁻¹ xpt = xpt := by
          have h5 : A⁻¹ (A xpt) = xpt := by simp
          rwa [hfix] at h5
        rw [h4] at h3
        exact h3.symm
      have h4 := congrArg Fin.val h2
      simp only [Fin.val_mk] at h4
      omega
    have hxpt_ne : f xpt ≠ xpt := by
      have hmem : xpt ∈ f.support := by
        rw [hf_supp]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact Equiv.Perm.mem_support.mp hmem
    have hf_fix : f ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := by
      have h1 : (⟨m + 2, by omega⟩ : Fin n) ∉ f.support := by
        rw [hf_supp]
        simp
      by_contra hc
      exact h1 (Equiv.Perm.mem_support.mpr hc)
    have hconj : pathProd l =
        Equiv.swap xpt ⟨m + 2, by omega⟩ * f := by
      rw [hprod, hf_eq]
      have h1 : A * edgeSwap vstar * B =
          (A * edgeSwap vstar * A⁻¹) * (A * B) := by group
      rw [h1]
      have h2 : edgeSwap vstar =
          Equiv.swap ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ := by
        unfold edgeSwap
        congr 1
        · apply Fin.ext
          simp only [Fin.val_mk, hvstar_val]
        · apply Fin.ext
          simp only [Fin.val_mk, hvstar_val]
      rw [h2, swap_conj_apply, hA_fix]
    constructor
    · rw [hconj]
      exact isCycle_swap_mul_new hf_cycle hxpt_ne hf_fix
    · rw [hconj, support_swap_mul_new hxpt_ne hf_fix, hf_supp]
      apply Finset.ext
      intro j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hj)
        · simp
        · omega
      · intro hj
        by_cases hj2 : j.1 = m + 2
        · left
          apply Fin.ext
          simp [hj2]
        · right
          omega

/-- The sweep permutation is the product of its edge swaps in reverse
visit order (the fold computes `s_{n-2} * … * s_0`). -/
theorem cycPerm_eq_pathProd (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cycPerm hn σ =
      pathProd ((List.finRange (n - 1)).map
        (fun j => (⟨rankOf σ (visitedAt hn j.1),
          rankOf_lt σ _ (visitedAt_ne_zero hn _)⟩ : Fin (n - 1)))).reverse := by
  have hfold : ∀ (l : List (Fin (n - 1))) (acc : Equiv.Perm (Fin n)),
      l.foldl (fun a j => stepFun hn σ j.1 * a) acc =
        ((l.reverse.map (fun j => stepFun hn σ j.1)).prod) * acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [ih (stepFun hn σ a.1 * acc), mul_assoc]
  unfold cycPerm pathProd
  rw [hfold]
  simp only [List.map_reverse, List.map_map, mul_one, stepFun, Function.comp_def]

/-- At step `j < n - 1` (round 0), the visited token is the stone with
original label `j + 1`. -/
theorem visitedAt_of_lt (hn : 3 ≤ n) {j : ℕ} (hj : j < n - 1) :
    visitedAt hn j = stone ⟨j, hj⟩ := by
  have h1 := visitedAt_val hn j
  have hmod : j % n = j := Nat.mod_eq_of_lt (by omega)
  have hdiv : j / n = 0 := Nat.div_eq_of_lt (by omega)
  rw [hmod, hdiv] at h1
  simp only [add_zero, Nat.mod_eq_of_lt hj] at h1
  have hne : visitedAt hn j ≠ 0 := visitedAt_ne_zero hn j
  apply Fin.ext
  have h2 : (visitedAt hn j).1 - 1 = j := h1
  have h3 : (visitedAt hn j).1 ≥ 1 := by
    by_contra hc
    push Not at hc
    have : (visitedAt hn j).1 = 0 := by omega
    exact hne (Fin.ext this)
  simp only [stone_val, Fin.val_mk]
  omega

/-- The sweep permutation is an `n`-cycle: its edge list satisfies the
hypotheses of `cycle_prod_path` at `m = n - 2`. -/
theorem cycPerm_isCycle (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (cycPerm hn σ).IsCycle ∧ (cycPerm hn σ).support = Finset.univ := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  set rankFn : Fin (n - 1) → Fin (n - 1) := fun j =>
    ⟨rankOf σ (visitedAt hn j.1), rankOf_lt σ _ (visitedAt_ne_zero hn _)⟩ with hrankFn
  have rankFn_val : ∀ j : Fin (n - 1),
      (rankFn j).1 = rankOf σ (stone j) := by
    intro j
    show rankOf σ (visitedAt hn j.1) = rankOf σ (stone j)
    rw [visitedAt_of_lt hn j.2]
  have hinj : Function.Injective rankFn := by
    intro a b hab
    have h1 : rankOf σ (stone a) = rankOf σ (stone b) := by
      have h2 := congrArg Fin.val hab
      rw [rankFn_val a, rankFn_val b] at h2
      exact h2
    exact rankOf_injective σ h1
  have hbij : Function.Bijective rankFn := hinj.bijective_of_finite
  set l := ((List.finRange (n - 1)).map rankFn).reverse with hl_def
  have hnd : l.Nodup := by
    rw [hl_def, List.nodup_reverse]
    rw [List.nodup_map_iff hinj]
    exact List.nodup_finRange _
  have hle : ∀ v ∈ l, v.1 ≤ n - 2 := by
    intro v hv
    rw [hl_def, List.mem_reverse, List.mem_map] at hv
    obtain ⟨j, _, rfl⟩ := hv
    have h1 := (rankFn j).2
    omega
  have hcov : ∀ i : ℕ, i ≤ n - 2 → ∃ v ∈ l, v.1 = i := by
    intro i hi
    obtain ⟨j, hj⟩ := hbij.2 ⟨i, by omega⟩
    refine ⟨rankFn j, ?_, ?_⟩
    · rw [hl_def, List.mem_reverse, List.mem_map]
      exact ⟨j, List.mem_finRange j, rfl⟩
    · have h2 := congrArg Fin.val hj
      simp only [Fin.val_mk] at h2
      rw [h2]
  obtain ⟨hcyc, hsupp⟩ := cycle_prod_path (n - 2) (by omega) l hnd hle hcov
  rw [cycPerm_eq_pathProd hn σ]
  refine ⟨hcyc, ?_⟩
  rw [hsupp]
  apply Finset.eq_univ_of_forall
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := j.2
  omega

/-- The sweep permutation has order `n`. -/
theorem cycPerm_pow_n (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (cycPerm hn σ) ^ n = 1 := by
  have h := (cycPerm_isCycle hn σ).1
  have hord : orderOf (cycPerm hn σ) = n := by
    rw [h.orderOf, (cycPerm_isCycle hn σ).2]
    simp
  have h1 := pow_orderOf_eq_one (cycPerm hn σ)
  rwa [hord] at h1

/-- After `n` sweeps the coin gap is restored. -/
theorem gapAt_full (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    gapAt (n * (n - 1)) σ = gapAt 0 σ := by
  have hgen : ∀ s : ℕ, gapAt (s * (n - 1)) σ = (cycPerm hn σ)^[s] (gapAt 0 σ) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      have h1 := gapAt_sweep_at hn σ s
      rw [ih] at h1
      exact h1
  have h1 := hgen n
  have hpow : ∀ (g : Equiv.Perm (Fin n)) (g₀ : Fin n), ((g)^[n] : Fin n → Fin n) g₀ =
      (g ^ n) g₀ := by
    intro g g₀
    have h2 : ∀ k : ℕ, (g ^ k) g₀ = g^[k] g₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
    exact (h2 n).symm
  rw [hpow, cycPerm_pow_n hn σ] at h1
  simpa using h1

theorem tokLab_full (hn : 3 ≤ n) (x : Fin n) : tokLab (n * (n - 1)) x = x := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have hdiv : (n * (n - 1)) % n = 0 ∧ (n * (n - 1)) / n = n - 1 := by
    constructor
    · exact Nat.mul_mod_right _ _
    · rw [Nat.mul_div_cancel_left _ (by omega : 0 < n)]
  by_cases hx0 : x = 0
  · subst hx0
    unfold tokLab
    rw [if_pos rfl]
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [hdiv.1]
    rfl
  · unfold tokLab
    rw [if_neg hx0, hdiv.1, hdiv.2]
    have hne : down^[n - 1] x ≠ 0 := down_iter_ne_zero hn _ hx0
    have hcur0 : cur 0 (down^[n - 1] x) = down^[n - 1] x := by
      unfold cur
      rw [if_neg (by
        intro hh
        have h1 : (down^[n - 1] x).1 = 0 := by omega
        exact hne (Fin.ext h1))]
    rw [hcur0]
    obtain ⟨v, hv⟩ := exists_stone x hx0
    rw [← hv, down_iter_stone (by omega) _ v]
    have hnsmul : (n - 1) • (-1 : Fin (n - 1)) = 0 := by
      apply Fin.ext
      rw [nsmul_neg_one_val hn]
      have h2 : (n - 1) % (n - 1) = 0 := Nat.mod_self _
      rw [h2]
      simp
    rw [hnsmul, add_zero]

/-- The number of labels before `a` in `ρ` is the value of `ρ.symm a`. -/
theorem val_symm_eq_card_before (ρ : Equiv.Perm (Fin n)) (a : Fin n) :
    (ρ.symm a).1 = (Finset.univ.filter (fun b : Fin n => Before b a ρ)).card := by
  have h1 : (Finset.univ.filter (fun b : Fin n => Before b a ρ)).card =
      (Finset.Iio (ρ.symm a)).card := by
    apply Finset.card_bij (fun b _ => ρ.symm b)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hb ⊢
      exact hb
    · intro b₁ _ b₂ _ h
      exact ρ.symm.injective h
    · intro c hc
      simp only [Finset.mem_Iio] at hc
      refine ⟨ρ c, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [Before] using hc
  rw [h1, Fin.card_Iio]

/-- Splitting a before-count at the coin label `0`. -/
theorem card_before_split (ρ : Equiv.Perm (Fin n)) (a : Fin n) :
    (Finset.univ.filter (fun b : Fin n => Before b a ρ)).card =
      (Finset.univ.filter (fun b : Fin n => b ≠ 0 ∧ Before b a ρ)).card +
        (if Before 0 a ρ then 1 else 0) := by
  have h := Finset.card_filter_add_card_filter_not (p := fun b : Fin n => b ≠ 0)
    (s := Finset.univ.filter (fun b : Fin n => Before b a ρ))
  simp only [Finset.filter_filter] at h
  have heq1 : (Finset.univ.filter (fun b : Fin n => Before b a ρ ∧ b ≠ 0)) =
      Finset.univ.filter (fun b : Fin n => b ≠ 0 ∧ Before b a ρ) := by
    apply Finset.filter_congr
    intro b _
    exact and_comm
  have heq2 : (Finset.univ.filter (fun b : Fin n => Before b a ρ ∧ ¬b ≠ 0)) =
      Finset.univ.filter (fun b : Fin n => ¬b ≠ 0 ∧ Before b a ρ) := by
    apply Finset.filter_congr
    intro b _
    exact and_comm
  rw [heq1, heq2] at h
  have hcard2 : (Finset.univ.filter (fun b : Fin n => ¬b ≠ 0 ∧ Before b a ρ)).card =
      (if Before 0 a ρ then 1 else 0) := by
    by_cases h0 : Before 0 a ρ
    · rw [if_pos h0]
      have hsub : Finset.univ.filter (fun b : Fin n => ¬b ≠ 0 ∧ Before b a ρ) = {0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨by simp [h0], ?_⟩
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact of_not_not hb.1
      rw [hsub]
      simp
    · rw [if_neg h0]
      have hempty : Finset.univ.filter (fun b : Fin n => ¬b ≠ 0 ∧ Before b a ρ) = ∅ := by
        apply Finset.filter_false_of_mem
        intro b _
        by_cases hb : b = 0
        · subst hb
          simp [h0]
        · simp [hb]
      rw [hempty]
      simp
  omega

/-- After `n (n - 1)` steps the state is restored: the stone order is
preserved (`before_tokLab_all` + `tokLab_full`) and the coin position is
restored (`gapAt_full`). -/
theorem σk_full_eq (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σk (n * (n - 1)) σ = σ := by
  have hK := n * (n - 1)
  have hsymm0 : (σk (n * (n - 1)) σ).symm 0 = σ.symm 0 := by
    apply Fin.ext
    rw [val_symm_eq_card_before, val_symm_eq_card_before]
    have hsplit1 := card_before_split (σk (n * (n - 1)) σ) 0
    have hsplit2 := card_before_split σ 0
    rw [hsplit1, hsplit2]
    have h0a : ¬ Before (0 : Fin n) 0 (σk (n * (n - 1)) σ) := by simp [Before]
    have h0b : ¬ Before (0 : Fin n) 0 σ := by simp [Before]
    rw [if_neg h0a, if_neg h0b]
    simp only [add_zero]
    have hgap := gapAt_full hn σ
    have hsetK : (Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before y 0 (σk (n * (n - 1)) σ))) =
        Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab (n * (n - 1)) y) (tokLab (n * (n - 1)) 0)
          (σk (n * (n - 1)) σ)) := by
      apply Finset.filter_congr
      intro y _
      rw [tokLab_full hn y, tokLab_full hn 0]
    have hset0 : (Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before y 0 σ)) =
        Finset.univ.filter (fun y : Fin n =>
        y ≠ 0 ∧ Before (tokLab 0 y) (tokLab 0 0) (σk 0 σ)) := by
      apply Finset.filter_congr
      intro y _
      rw [tokLab_zero y, tokLab_zero 0]
      congr 2
      rw [σk_zero]
    rw [hsetK, hset0]
    have hg1 : (gapAt (n * (n - 1)) σ).1 =
        (Finset.univ.filter (fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab (n * (n - 1)) y) (tokLab (n * (n - 1)) 0)
            (σk (n * (n - 1)) σ))).card := rfl
    have hg2 : (gapAt 0 σ).1 =
        (Finset.univ.filter (fun y : Fin n =>
          y ≠ 0 ∧ Before (tokLab 0 y) (tokLab 0 0) (σk 0 σ))).card := rfl
    rw [← hg1, ← hg2, hgap]
  have hval_all : ∀ a : Fin n, ((σk (n * (n - 1)) σ).symm a).1 = (σ.symm a).1 := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      exact congrArg Fin.val hsymm0
    · have ht : ((σk (n * (n - 1)) σ).symm a).1 =
          (Finset.univ.filter (fun b : Fin n =>
            b ≠ 0 ∧ Before b a (σk (n * (n - 1)) σ))).card +
            (if Before 0 a (σk (n * (n - 1)) σ) then 1 else 0) := by
        rw [val_symm_eq_card_before, card_before_split]
      have hq : (σ.symm a).1 =
          (Finset.univ.filter (fun b : Fin n =>
            b ≠ 0 ∧ Before b a σ)).card +
            (if Before 0 a σ then 1 else 0) := by
        rw [val_symm_eq_card_before, card_before_split]
      have hcount : (Finset.univ.filter (fun b : Fin n =>
          b ≠ 0 ∧ Before b a (σk (n * (n - 1)) σ))).card =
          (Finset.univ.filter (fun b : Fin n =>
          b ≠ 0 ∧ Before b a σ)).card := by
        apply Finset.card_bij (fun b _ => b)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          refine ⟨hb.1, ?_⟩
          have h2 : Before (tokLab (n * (n - 1)) b) (tokLab (n * (n - 1)) a)
              (σk (n * (n - 1)) σ) ↔ Before b a σ :=
            before_tokLab_all hn σ _ hb.1 ha0
          rw [tokLab_full hn b, tokLab_full hn a] at h2
          exact h2.mp hb.2
        · intro b1 _ b2 _ h
          exact h
        · intro b hb
          refine ⟨b, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          refine ⟨hb.1, ?_⟩
          have h2 : Before (tokLab (n * (n - 1)) b) (tokLab (n * (n - 1)) a)
              (σk (n * (n - 1)) σ) ↔ Before b a σ :=
            before_tokLab_all hn σ _ hb.1 ha0
          rw [tokLab_full hn b, tokLab_full hn a] at h2
          exact h2.mpr hb.2
      rw [hcount] at ht
      have hP : ((σk (n * (n - 1)) σ).symm 0).1 = (σ.symm 0).1 := congrArg Fin.val hsymm0
      have hnev1 : ((σk (n * (n - 1)) σ).symm a).1 ≠ ((σk (n * (n - 1)) σ).symm 0).1 :=
        fun hc => ha0 ((σk (n * (n - 1)) σ).symm.injective (Fin.ext hc))
      have hnev2 : (σ.symm a).1 ≠ (σ.symm 0).1 :=
        fun hc => ha0 (σ.symm.injective (Fin.ext hc))
      rw [ht, hq]
      by_cases hc1 : ((σk (n * (n - 1)) σ).symm 0).1 < ((σk (n * (n - 1)) σ).symm a).1
      · have hcb : Before (0 : Fin n) a (σk (n * (n - 1)) σ) := hc1
        rw [if_pos hcb] at ht
        rw [if_pos hcb]
        by_cases hc2 : (σ.symm 0).1 < (σ.symm a).1
        · have hcb2 : Before (0 : Fin n) a σ := hc2
          rw [if_pos hcb2] at hq
          rw [if_pos hcb2]
        · have hcb2 : ¬ Before (0 : Fin n) a σ := fun hh => hc2 hh
          rw [if_neg hcb2] at hq
          rw [if_neg hcb2]
          omega
      · have hcb : ¬ Before (0 : Fin n) a (σk (n * (n - 1)) σ) := fun hh => hc1 hh
        rw [if_neg hcb] at ht
        rw [if_neg hcb]
        by_cases hc2 : (σ.symm 0).1 < (σ.symm a).1
        · have hcb2 : Before (0 : Fin n) a σ := hc2
          rw [if_pos hcb2] at hq
          rw [if_pos hcb2]
          omega
        · have hcb2 : ¬ Before (0 : Fin n) a σ := fun hh => hc2 hh
          rw [if_neg hcb2] at hq
          rw [if_neg hcb2]
  apply Equiv.ext
  intro a
  have hb : σ.symm (σ a) = a := Equiv.symm_apply_apply σ a
  have h2 : ((σk (n * (n - 1)) σ).symm (σ a)).1 = a.1 := by
    rw [hval_all (σ a), hb]
  have h3 : (σk (n * (n - 1)) σ).symm (σ a) = a := Fin.ext h2
  have h4 : σ a = σk (n * (n - 1)) σ a := by
    conv_rhs => rw [← h3]
    exact (Equiv.apply_symm_apply _ _).symm
  exact h4.symm

/-- If `toric^[L] σ = σ`, then `(n - 1) ∣ L`: the stone order is invariant
under the `L`-shift, and a stone's rank determines its index. -/
theorem dvd_of_period (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (L : ℕ)
    (hper : toric^[L] σ = σ) : (n - 1) ∣ L := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  have hshift : ∀ v : Fin (n - 1), v + L • (-1 : Fin (n - 1)) = v := by
    intro v
    have hrank : rankOf σ (stone (v + L • (-1 : Fin (n - 1)))) = rankOf σ (stone v) := by
      unfold rankOf
      apply Finset.card_bij (fun w _ => w - L • (-1 : Fin (n - 1)))
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have h := before_iter_stone hn σ L (w - L • (-1 : Fin (n - 1))) v
        rw [hper] at h
        have h2 : (w - L • (-1 : Fin (n - 1))) + L • (-1 : Fin (n - 1)) = w :=
          sub_add_cancel w _
        rw [h2] at h
        exact h.mp hw
      · intro w1 _ w2 _ h
        exact sub_left_injective h
      · intro w hw
        refine ⟨w + L • (-1 : Fin (n - 1)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have h := before_iter_stone hn σ L w v
          rw [hper] at h
          exact h.mpr hw
        · exact add_sub_cancel_right w _
    exact rankOf_injective σ hrank
  have h1 := hshift ⟨0, by omega⟩
  have h2 : L • (-1 : Fin (n - 1)) = 0 := by
    have h3 : (⟨0, by omega⟩ : Fin (n - 1)) + L • (-1 : Fin (n - 1)) =
        (⟨0, by omega⟩ : Fin (n - 1)) + 0 := by rw [add_zero]; exact h1
    exact add_left_cancel h3
  have hval : (L % (n - 1)) = 0 := by
    have h3 := congrArg Fin.val h2
    rw [nsmul_neg_one_val hn] at h3
    simp only [Fin.val_zero] at h3
    by_cases hw : L % (n - 1) = 0
    · exact hw
    · have hpos : 0 < L % (n - 1) := Nat.pos_of_ne_zero hw
      have hlt : L % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      have h4 : (n - 1 - L % (n - 1)) % (n - 1) = n - 1 - L % (n - 1) := by
        apply Nat.mod_eq_of_lt
        omega
      rw [h4] at h3
      omega
  exact Nat.dvd_of_mod_eq_zero hval

/-- Every orbit of toric promotion on the path has size `n - 1`:
`toric^[n - 1] σ = σ` (state restored after `n (n - 1)` toggles) and
`(n - 1) ∣ L` for every period `L`. -/
theorem minimalPeriod_toric (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.minimalPeriod toric σ = n - 1 := by
  have hper : Function.IsPeriodicPt toric (n - 1) σ := by
    have h1 := σk_full_eq hn σ
    unfold σk at h1
    have hdiv : (n * (n - 1)) % n = 0 ∧ (n * (n - 1)) / n = n - 1 := by
      constructor
      · exact Nat.mul_mod_right _ _
      · rw [Nat.mul_div_cancel_left _ (by omega : 0 < n)]
    rw [hdiv.1, hdiv.2, prefix_zero] at h1
    exact h1
  have hdvd1 : Function.minimalPeriod toric σ ∣ n - 1 :=
    hper.minimalPeriod_dvd
  have hper2 : Function.IsPeriodicPt toric (Function.minimalPeriod toric σ) σ :=
    Function.isPeriodicPt_minimalPeriod toric σ
  have hdvd2 : (n - 1) ∣ Function.minimalPeriod toric σ :=
    dvd_of_period hn σ _ hper2
  exact Nat.dvd_antisymm hdvd1 hdvd2

end ToricPromotionPath
