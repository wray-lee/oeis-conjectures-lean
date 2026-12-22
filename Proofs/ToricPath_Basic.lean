import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs

/-! Basic definitions and the key lemma for toric promotion on the path.
A labelling is `σ : Equiv.Perm (Fin n)`, position ↦ label; label `0` is the label `1`
of the paper. -/

namespace ToricPromotionPath

variable {n : ℕ} [NeZero n]

/-- Adjacent positions on the path. -/
def Adj (a b : Fin n) : Prop := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1

instance (a b : Fin n) : Decidable (Adj a b) := by unfold Adj; infer_instance

/-- Swap the labels `i` and `i + 1` (cyclically) unless they sit on adjacent vertices. -/
def toggle (i : Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if Adj (σ.symm i) (σ.symm (i + 1)) then σ else Equiv.swap i (i + 1) * σ

/-- Toric promotion: the toggles `0, 1, …, n - 1` applied in this order. -/
def toric (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (List.finRange n).foldl (fun s i => toggle i s) σ

/-- The label `x` is to the left of the label `y`. -/
def Before (x y : Fin n) (σ : Equiv.Perm (Fin n)) : Prop := σ.symm x < σ.symm y

instance (x y : Fin n) (σ : Equiv.Perm (Fin n)) : Decidable (Before x y σ) := by
  unfold Before; infer_instance

/-- `f` has the same average `c` on every orbit of `T`. -/
def IsHomomesic {α : Type*} (T : α → α) (f : α → ℚ) (c : ℚ) : Prop :=
  ∀ a, 0 < Function.minimalPeriod T a ∧
    birkhoffSum T f (Function.minimalPeriod T a) a = Function.minimalPeriod T a * c

/-- The cyclic relabelling `v ↦ v - 1` of the nonzero labels (`1 ↦ n - 1`). -/
def down (x : Fin n) : Fin n := if x = 1 then -1 else x - 1

/-- Adjacency is symmetric. -/
theorem adj_symm {a b : Fin n} : Adj a b ↔ Adj b a := by
  unfold Adj; constructor <;> intro h <;> rcases h with h | h <;> simp_all

/-- Positions of labels after left-multiplying by a swap:
`(swap i j * σ).symm x = σ.symm (swap i j x)`. -/
theorem symm_swap_mul (i j : Fin n) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (Equiv.swap i j * σ).symm x = σ.symm (Equiv.swap i j x) := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
    Equiv.swap_apply_self]

/-- Prefix of the toggle sequence: `prefixPerm k σ` is obtained from `σ` by applying
toggles `0, …, k - 1` in order. -/
def prefixPerm (k : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ((List.finRange n).take k).foldl (fun s i => toggle i s) σ

theorem prefix_zero (σ : Equiv.Perm (Fin n)) : prefixPerm 0 σ = σ := rfl

theorem prefix_succ {k : ℕ} (hk : k < n) (σ : Equiv.Perm (Fin n)) :
    prefixPerm (k + 1) σ = toggle ⟨k, hk⟩ (prefixPerm k σ) := by
  unfold prefixPerm
  rw [List.take_succ_eq_append_getElem (l := List.finRange n) (i := k)
    (by simp [hk]), List.foldl_append]
  congr 1
  rw [List.getElem_finRange]
  rfl

/-- `toric σ` is the last toggle applied to the prefixPerm of length `n - 1`. -/
theorem toric_eq_toggle_prefix (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    toric σ = toggle ⟨n - 1, by omega⟩ (prefixPerm (n - 1) σ) := by
  have h2 : n - 1 + 1 = n := by omega
  have hsteps : prefixPerm n σ = toric σ := by
    unfold prefixPerm toric
    rw [List.take_of_length_le (by simp)]
  rw [← hsteps]
  have hsucc := prefix_succ (k := n - 1) (by omega) σ
  rw [h2] at hsucc
  exact hsucc

/-- `cur k x` is the current label of the stone originally labelled `x` after the toggles
`0, …, k - 1` have been applied: it is `x - 1` if `x ≤ k`, and `x` otherwise. -/
def cur (k : ℕ) (x : Fin n) : Fin n := if x.1 ≤ k then x - 1 else x

theorem cur_val_of_le {k : ℕ} {x : Fin n} (hx0 : x ≠ 0) (h : x.1 ≤ k) :
    (cur k x).1 = x.1 - 1 := by
  unfold cur
  rw [if_pos h]
  have h1 := Fin.val_sub_one_of_ne_zero (i := x) hx0
  exact h1

theorem cur_val_of_gt {k : ℕ} {x : Fin n} (h : ¬ x.1 ≤ k) :
    (cur k x).1 = x.1 := by
  unfold cur
  rw [if_neg h]

theorem cur_val_ne {x : Fin n} (hx0 : x ≠ 0) (k : ℕ) : (cur k x).1 ≠ k := by
  have hx1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · exfalso; exact hx0 (Fin.ext h)
    · exact h
  by_cases h : x.1 ≤ k
  · rw [cur_val_of_le hx0 h]; omega
  · rw [cur_val_of_gt h]; omega

theorem cur_ne_coin {k : ℕ} (hk : k < n) {x : Fin n} (hx0 : x ≠ 0) :
    cur k x ≠ ⟨k, hk⟩ :=
  Fin.ne_of_val_ne (cur_val_ne hx0 k)

theorem cur_step_val {x : Fin n} (hx0 : x ≠ 0) (k : ℕ) :
    (cur (k + 1) x).1 = if (cur k x).1 = k + 1 then k else (cur k x).1 := by
  have hx1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · exfalso; exact hx0 (Fin.ext h)
    · exact h
  by_cases h1 : x.1 ≤ k
  · have h2 : x.1 ≤ k + 1 := by omega
    have hck : (cur k x).1 = x.1 - 1 := cur_val_of_le hx0 h1
    have hne : ¬ (cur k x).1 = k + 1 := by omega
    rw [if_neg hne, cur_val_of_le hx0 h2, cur_val_of_le hx0 h1]
  · have hck : (cur k x).1 = x.1 := cur_val_of_gt h1
    by_cases h2 : (cur k x).1 = k + 1
    · have hxeq : x.1 = k + 1 := by omega
      rw [if_pos h2, cur_val_of_le hx0 (by omega : x.1 ≤ k + 1)]
      omega
    · have h3 : ¬ x.1 ≤ k + 1 := by
        intro hle
        apply h2
        have hne : x.1 ≠ k + 1 := by omega
        by_cases he : x.1 = k + 1
        · omega
        · omega
      rw [if_neg h2, cur_val_of_gt h3, cur_val_of_gt h1]

theorem cur_eq_of_val_ne {k : ℕ} {x : Fin n} (hx0 : x ≠ 0) (hne : (cur k x).1 ≠ k + 1) :
    cur (k + 1) x = cur k x := by
  apply Fin.ext
  rw [cur_step_val hx0 k, if_neg hne]

theorem cur_inj {k : ℕ} {x y : Fin n} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h : cur k x = cur k y) : x = y := by
  have hx1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with hh | hh
    · exfalso; exact hx0 (Fin.ext hh)
    · exact hh
  have hy1 : 1 ≤ y.1 := by
    rcases Nat.eq_zero_or_pos y.1 with hh | hh
    · exfalso; exact hy0 (Fin.ext hh)
    · exact hh
  have hval : (cur k x).1 = (cur k y).1 := by rw [h]
  apply Fin.ext
  by_cases hx : x.1 ≤ k <;> by_cases hy : y.1 ≤ k
  · rw [cur_val_of_le hx0 hx, cur_val_of_le hy0 hy] at hval; omega
  · rw [cur_val_of_le hx0 hx, cur_val_of_gt hy] at hval; omega
  · rw [cur_val_of_gt hx, cur_val_of_le hy0 hy] at hval; omega
  · rw [cur_val_of_gt hx, cur_val_of_gt hy] at hval; exact hval

/-- If `a b` are adjacent positions and `z` is a third position, then `z` lies on the same
side of `a` as of `b`. -/
theorem adj_lt_iff_right {a b z : Fin n} (hadj : Adj a b) (hza : z ≠ a) (hzb : z ≠ b) :
    (a < z ↔ b < z) := by
  have h1 : z.1 ≠ a.1 := fun e => hza (Fin.ext e)
  have h2 : z.1 ≠ b.1 := fun e => hzb (Fin.ext e)
  rcases hadj with h | h <;> rw [Fin.lt_def, Fin.lt_def] <;> omega

theorem adj_lt_iff_left {a b z : Fin n} (hadj : Adj a b) (hza : z ≠ a) (hzb : z ≠ b) :
    (z < a ↔ z < b) := by
  have h1 : z.1 ≠ a.1 := fun e => hza (Fin.ext e)
  have h2 : z.1 ≠ b.1 := fun e => hzb (Fin.ext e)
  rcases hadj with h | h <;> rw [Fin.lt_def, Fin.lt_def] <;> omega

/-- One toggle step of the invariant: after toggling `k`, the stones other than the coin
keep their left-to-right order when their labels are updated by `cur`. -/
theorem inv_step {k : ℕ} (hk : k + 1 < n) (s : Equiv.Perm (Fin n)) {x y : Fin n}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    Before (cur (k + 1) x) (cur (k + 1) y) (toggle ⟨k, by omega⟩ s) ↔
      Before (cur k x) (cur k y) s := by
  by_cases hxy : x = y
  · subst hxy
    simp [Before]
  have hxy' : cur k x ≠ cur k y := fun h => hxy (cur_inj hx0 hy0 h)
  have hk1 : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
    apply Fin.ext
    have := Fin.val_add_one_of_lt' (i := (⟨k, by omega⟩ : Fin n)) (by exact hk)
    simpa using this
  -- rewriting the toggle in terms of `⟨k + 1, hk⟩`
  unfold toggle
  rw [hk1]
  by_cases hadj : Adj (s.symm ⟨k, by omega⟩) (s.symm ⟨k + 1, hk⟩)
  · rw [if_pos hadj]
    -- coin position `a`, visited stone position `b`
    set a := s.symm ⟨k, by omega⟩ with ha
    set b := s.symm ⟨k + 1, hk⟩ with hb
    by_cases hux : (cur k x).1 = k + 1
    · have hcurx : cur (k + 1) x = ⟨k, by omega⟩ := by
        apply Fin.ext
        rw [cur_step_val hx0 k, if_pos hux]
      have hvy : (cur k y).1 ≠ k + 1 := by
        intro hv
        apply hxy'
        apply Fin.ext
        rw [hux, hv]
      have hcury : cur (k + 1) y = cur k y := cur_eq_of_val_ne hy0 hvy
      have hux' : cur k x = ⟨k + 1, hk⟩ := Fin.ext hux
      rw [hcurx, hcury, hux']
      unfold Before
      rw [← ha, ← hb]
      have hzne_a : s.symm (cur k y) ≠ a := by
        intro hc
        have : cur k y = ⟨k, by omega⟩ := by
          have h2 := congrArg (fun p => s p) hc
          simpa [ha] using h2
        exact cur_ne_coin (by omega) hy0 this
      have hzne_b : s.symm (cur k y) ≠ b := by
        intro hc
        have : cur k y = ⟨k + 1, hk⟩ := by
          have h2 := congrArg (fun p => s p) hc
          simpa [hb] using h2
        apply hvy
        rw [this]
      exact adj_lt_iff_right hadj hzne_a hzne_b
    · by_cases hvy : (cur k y).1 = k + 1
      · have hcury : cur (k + 1) y = ⟨k, by omega⟩ := by
          apply Fin.ext
          rw [cur_step_val hy0 k, if_pos hvy]
        have hcurx : cur (k + 1) x = cur k x := cur_eq_of_val_ne hx0 hux
        have hvy' : cur k y = ⟨k + 1, hk⟩ := Fin.ext hvy
        rw [hcurx, hcury, hvy']
        unfold Before
        rw [← ha, ← hb]
        have hzne_a : s.symm (cur k x) ≠ a := by
          intro hc
          have : cur k x = ⟨k, by omega⟩ := by
            have h2 := congrArg (fun p => s p) hc
            simpa [ha] using h2
          exact cur_ne_coin (by omega) hx0 this
        have hzne_b : s.symm (cur k x) ≠ b := by
          intro hc
          have : cur k x = ⟨k + 1, hk⟩ := by
            have h2 := congrArg (fun p => s p) hc
            simpa [hb] using h2
          exact hux (by rw [this])
        exact adj_lt_iff_left hadj hzne_a hzne_b
      · rw [cur_eq_of_val_ne hx0 hux, cur_eq_of_val_ne hy0 hvy]
  · rw [if_neg hadj]
    -- the swap sends the updated labels back to the old ones
    have keyx : Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (cur (k + 1) x) = cur k x := by
      by_cases hux : (cur k x).1 = k + 1
      · have hcurx : cur (k + 1) x = ⟨k, by omega⟩ := by
          apply Fin.ext
          rw [cur_step_val hx0 k, if_pos hux]
        have hux' : cur k x = ⟨k + 1, hk⟩ := Fin.ext hux
        rw [hcurx, Equiv.swap_apply_left, hux']
      · have hcurx : cur (k + 1) x = cur k x := cur_eq_of_val_ne hx0 hux
        have h1 : cur k x ≠ ⟨k, by omega⟩ := cur_ne_coin (by omega) hx0
        have h2 : cur k x ≠ ⟨k + 1, hk⟩ := Fin.ne_of_val_ne hux
        rw [hcurx, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have keyy : Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (cur (k + 1) y) = cur k y := by
      by_cases hvy : (cur k y).1 = k + 1
      · have hcury : cur (k + 1) y = ⟨k, by omega⟩ := by
          apply Fin.ext
          rw [cur_step_val hy0 k, if_pos hvy]
        have hvy' : cur k y = ⟨k + 1, hk⟩ := Fin.ext hvy
        rw [hcury, Equiv.swap_apply_left, hvy']
      · have hcury : cur (k + 1) y = cur k y := cur_eq_of_val_ne hy0 hvy
        have h1 : cur k y ≠ ⟨k, by omega⟩ := cur_ne_coin (by omega) hy0
        have h2 : cur k y ≠ ⟨k + 1, hk⟩ := Fin.ne_of_val_ne hvy
        rw [hcury, Equiv.swap_apply_of_ne_of_ne h1 h2]
    unfold Before
    rw [symm_swap_mul, symm_swap_mul, keyx, keyy]

/-- The invariant after any initial segment of the toggles (all but possibly the last). -/
theorem inv_prefix (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n - 1)
    {x y : Fin n} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    Before (cur k x) (cur k y) (prefixPerm k σ) ↔ Before x y σ := by
  induction k with
  | zero =>
    rw [prefix_zero]
    have hcur0 : ∀ z : Fin n, z ≠ 0 → cur 0 z = z := by
      intro z hz0
      apply Fin.ext
      have hz1 : 1 ≤ z.1 := by
        rcases Nat.eq_zero_or_pos z.1 with hh | hh
        · exfalso; exact hz0 (Fin.ext hh)
        · exact hh
      rw [cur_val_of_gt (by omega : ¬ z.1 ≤ 0)]
    rw [hcur0 x hx0, hcur0 y hy0]
  | succ k ih =>
    have hk1 : k + 1 < n := by omega
    have ih' := ih (by omega : k ≤ n - 1)
    rw [prefix_succ (by omega : k < n) σ]
    exact (inv_step hk1 (prefixPerm k σ) hx0 hy0).trans ih'

/-- The value of `-1` in `Fin n` for `n ≥ 2`: it is the label `n - 1`. -/
theorem neg_one_eq (hn : 2 ≤ n) : (-1 : Fin n) = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin n).1 = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_neg', h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- After the first `n - 1` toggles, the stone originally labelled `1` has current label `0`. -/
theorem cur_last_one (hn : 2 ≤ n) : cur (n - 1) (1 : Fin n) = 0 := by
  apply Fin.ext
  have h1 : (1 : Fin n).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hne : (1 : Fin n) ≠ 0 := by
    intro hcon
    have hv := congrArg Fin.val hcon
    rw [h1] at hv
    simp at hv
  rw [cur_val_of_le hne (by rw [h1]; omega), h1]
  simp

/-- The last toggle `n - 1` acts on the labels `n - 1` and `0`, and sends the current
labels `x - 1` of the stones to `down x`. -/
theorem before_toric (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (x y : Fin n) (hx : x ≠ 0) (hy : y ≠ 0) :
    Before (down x) (down y) (toric σ) ↔ Before x y σ := by
  have hn1 : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite]
    have h1 : (1 : Fin n).1 = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    simp only [Fin.isValue, Fin.val_zero]
    rw [if_pos (by omega)]
    omega
  -- `down x = swap (n-1) 0 (cur (n-1) x)` and the symmetric identity
  have hdown_cur : ∀ z : Fin n, z ≠ 0 →
      Equiv.swap ⟨n - 1, by omega⟩ (0 : Fin n) (down z) = cur (n - 1) z := by
    intro z hz0
    by_cases hz1 : z = 1
    · subst hz1
      have hdz : down (1 : Fin n) = ⟨n - 1, by omega⟩ := by
        unfold down
        rw [if_pos rfl]
        exact neg_one_eq (by omega)
      have hcur1 : cur (n - 1) (1 : Fin n) = 0 := by
        exact cur_last_one (by omega)
      rw [hdz, Equiv.swap_apply_left, hcur1]
    · have hz1' : z ≠ 1 := hz1
      have hdz : down z = z - 1 := by unfold down; rw [if_neg hz1']
      have hcurz : cur (n - 1) z = z - 1 := by
        apply Fin.ext
        rw [cur_val_of_le hz0 (by omega : z.1 ≤ n - 1)]
        have hz2 : z.1 ≠ 1 := by
          intro hzz
          apply hz1'
          apply Fin.ext
          have h1 : (1 : Fin n).1 = 1 := by
            rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          rw [h1]; exact hzz
        have hz3 : z.1 ≠ 0 := by
          intro hzz; exact hz0 (Fin.ext hzz)
        have hsub := Fin.val_sub_one_of_ne_zero (i := z) hz0
        rw [← hsub]
      have hne0 : down z ≠ 0 := by
        rw [hdz]
        intro hc
        have hv := congrArg Fin.val hc
        rw [Fin.val_sub_one_of_ne_zero hz0] at hv
        have hz1v : z.1 ≠ 1 := by
          intro hzz
          apply hz1'
          apply Fin.ext
          have h1 : (1 : Fin n).1 = 1 := by
            rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          rw [h1]; exact hzz
        have hz0v : z.1 ≠ 0 := by
          intro hzz; exact hz0 (Fin.ext hzz)
        simp at hv
        omega
      have hnelast : down z ≠ ⟨n - 1, by omega⟩ := by
        rw [hdz]
        intro hc
        have hv := congrArg Fin.val hc
        have hsub := Fin.val_sub_one_of_ne_zero (i := z) hz0
        rw [hsub] at hv
        have hzlt : z.1 ≤ n - 1 := by omega
        have hz1v : z.1 ≠ 1 := by
          intro hzz
          apply hz1'
          apply Fin.ext
          have h1 : (1 : Fin n).1 = 1 := by
            rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          rw [h1]; exact hzz
        have hz0v : z.1 ≠ 0 := by
          intro hzz; exact hz0 (Fin.ext hzz)
        have hv2 : z.1 - 1 = n - 1 := hv
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hnelast hne0, hdz, ← hcurz]
  have hcur_down : ∀ z : Fin n, z ≠ 0 →
      down z = Equiv.swap ⟨n - 1, by omega⟩ (0 : Fin n) (cur (n - 1) z) := by
    intro z hz0
    have h := hdown_cur z hz0
    rw [← h, Equiv.swap_apply_self]
  -- now unfold the last toggle
  rw [toric_eq_toggle_prefix (by omega) σ]
  unfold toggle
  rw [hn1]
  set s := prefixPerm (n - 1) σ with hs
  have hinv := inv_prefix hn σ (k := n - 1) (by omega) hx hy
  by_cases hadj : Adj (s.symm ⟨n - 1, by omega⟩) (s.symm (0 : Fin n))
  · rw [if_pos hadj]
    -- in the adjacent case, `down` and `cur (n-1)` differ only at the label `1`,
    -- whose two positions (labels `0` and `n-1`) are adjacent
    have hstep : Before (down x) (down y) s ↔ Before (cur (n - 1) x) (cur (n - 1) y) s := by
      by_cases hx1 : x = 1
      · by_cases hy1 : y = 1
        · subst hx1; subst hy1; simp [Before]
        · have hdx : down x = ⟨n - 1, by omega⟩ := by
            subst hx1
            unfold down
            rw [if_pos rfl]
            exact neg_one_eq (by omega)
          have hcx : cur (n - 1) x = 0 := by
            rw [hx1]
            exact cur_last_one (by omega)
          have hdy : down y = cur (n - 1) y := by
            have h := hcur_down y hy
            by_cases hy1' : y = 1
            · exact absurd hy1' hy1
            · have hz1' : y ≠ 1 := hy1'
              have hdz : down y = y - 1 := by unfold down; rw [if_neg hz1']
              have hcurz : cur (n - 1) y = y - 1 := by
                apply Fin.ext
                rw [cur_val_of_le hy (by omega : y.1 ≤ n - 1)]
                have hsub := Fin.val_sub_one_of_ne_zero (i := y) hy
                rw [← hsub]
              rw [hdz, hcurz]
          have hne_a : s.symm (cur (n - 1) y) ≠ s.symm ⟨n - 1, by omega⟩ := by
            intro hc
            have h2 : cur (n - 1) y = ⟨n - 1, by omega⟩ := by
              have h3 := congrArg (fun p => s p) hc
              simpa using h3
            exact cur_val_ne hy (n - 1) (by rw [h2] )
          have hne_b : s.symm (cur (n - 1) y) ≠ s.symm (0 : Fin n) := by
            intro hc
            have h2 : cur (n - 1) y = 0 := by
              have h3 := congrArg (fun p => s p) hc
              simpa using h3
            have hv := congrArg Fin.val h2
            rw [cur_val_of_le hy (by omega : y.1 ≤ n - 1)] at hv
            have hy1v : y.1 ≠ 1 := by
              intro hzz
              apply hy1
              apply Fin.ext
              have h1 : (1 : Fin n).1 = 1 := by
                rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
              rw [h1]; exact hzz
            have hy0v : y.1 ≠ 0 := by
              intro hzz; exact hy (Fin.ext hzz)
            simp at hv
            omega
          unfold Before
          rw [hdx, hdy]
          rw [hcx] at *
          exact adj_lt_iff_right hadj hne_a hne_b
      · by_cases hy1 : y = 1
        · have hdy : down y = ⟨n - 1, by omega⟩ := by
            subst hy1
            unfold down
            rw [if_pos rfl]
            exact neg_one_eq (by omega)
          have hcy : cur (n - 1) y = 0 := by
            subst hy1
            exact cur_last_one (by omega)
          have hdx : down x = cur (n - 1) x := by
            have hz1' : x ≠ 1 := hx1
            have hdz : down x = x - 1 := by unfold down; rw [if_neg hz1']
            have hcurz : cur (n - 1) x = x - 1 := by
              apply Fin.ext
              rw [cur_val_of_le hx (by omega : x.1 ≤ n - 1)]
              have hsub := Fin.val_sub_one_of_ne_zero (i := x) hx
              rw [← hsub]
            rw [hdz, hcurz]
          have hne_a : s.symm (cur (n - 1) x) ≠ s.symm ⟨n - 1, by omega⟩ := by
            intro hc
            have h2 : cur (n - 1) x = ⟨n - 1, by omega⟩ := by
              have h3 := congrArg (fun p => s p) hc
              simpa using h3
            exact cur_val_ne hx (n - 1) (by rw [h2])
          have hne_b : s.symm (cur (n - 1) x) ≠ s.symm (0 : Fin n) := by
            intro hc
            have h2 : cur (n - 1) x = 0 := by
              have h3 := congrArg (fun p => s p) hc
              simpa using h3
            have hv := congrArg Fin.val h2
            rw [cur_val_of_le hx (by omega : x.1 ≤ n - 1)] at hv
            have hx1v : x.1 ≠ 1 := by
              intro hzz
              apply hx1
              apply Fin.ext
              have h1 : (1 : Fin n).1 = 1 := by
                rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
              rw [h1]; exact hzz
            have hx0v : x.1 ≠ 0 := by
              intro hzz; exact hx (Fin.ext hzz)
            simp at hv
            omega
          unfold Before
          rw [hdx, hdy]
          rw [hcy] at *
          exact adj_lt_iff_left hadj hne_a hne_b
        · have hdx : down x = cur (n - 1) x := by
            have hdz : down x = x - 1 := by unfold down; rw [if_neg hx1]
            have hcurz : cur (n - 1) x = x - 1 := by
              apply Fin.ext
              rw [cur_val_of_le hx (by omega : x.1 ≤ n - 1)]
              have hsub := Fin.val_sub_one_of_ne_zero (i := x) hx
              rw [← hsub]
            rw [hdz, hcurz]
          have hdy : down y = cur (n - 1) y := by
            have hdz : down y = y - 1 := by unfold down; rw [if_neg hy1]
            have hcurz : cur (n - 1) y = y - 1 := by
              apply Fin.ext
              rw [cur_val_of_le hy (by omega : y.1 ≤ n - 1)]
              have hsub := Fin.val_sub_one_of_ne_zero (i := y) hy
              rw [← hsub]
            rw [hdz, hcurz]
          rw [hdx, hdy]
    exact hstep.trans hinv
  · rw [if_neg hadj]
    unfold Before at *
    rw [symm_swap_mul, symm_swap_mul, hdown_cur x hx, hdown_cur y hy]
    exact hinv

/-- Anchor: Defant, Example 1.2, `45123 ↦ 34521`. -/
theorem toric_example : ∀ σ : Equiv.Perm (Fin 5),
    (List.ofFn σ = [3, 4, 0, 1, 2]) → List.ofFn (toric σ) = [2, 3, 4, 1, 0] := by
  intro σ hσ
  -- the permutation with `List.ofFn σ0 = [3, 4, 0, 1, 2]`, as a product of swaps
  let σ0 : Equiv.Perm (Fin 5) :=
    Equiv.swap 0 2 * Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 3
  have hσ0 : List.ofFn σ0 = [3, 4, 0, 1, 2] := by decide
  have hσeq : σ = σ0 := by
    have h : (σ : Fin 5 → Fin 5) = (σ0 : Fin 5 → Fin 5) :=
      List.ofFn_inj.mp (by rw [hσ, hσ0])
    exact Equiv.ext (fun i => congrFun h i)
  rw [hσeq]
  decide

end ToricPromotionPath
