import Proofs.ZSF_Lower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Categorical `±1` product construction

On ordered pairs, `catG` evaluates the edge label at the canonical
(lexicographically smaller) endpoint: `f = sP · sC · sK ∈ {±1}`. The `sC`
factor is `+1` when the canonical cycle step goes up by one (including the
wrap pair read in the direction `m-1 → 0`) and `-1` otherwise (the wrap pair
in the direction `0 → m-1`); hence, in each path slice, the two cycle contributions (read in the
canonical direction of that slice; see `cat_cycle_fan` /
`cat_cycle_fan_in`) cancel and the slice sum vanishes.
`catG` is symmetric by construction, and `catFlow` is its `Sym2.lift`.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- Lexicographic `≤` on triples `Fin n × Fin m × Fin p` via `.val` coordinates:
the canonical direction. -/
def lexLe {n m p : ℕ} (v w : Fin n × Fin m × Fin p) : Prop :=
  v.1.val < w.1.val ∨ (v.1.val = w.1.val ∧ (v.2.1.val < w.2.1.val ∨
    (v.2.1.val = w.2.1.val ∧ v.2.2.val ≤ w.2.2.val)))

instance instDecidableLexLe {n m p : ℕ} (v w : Fin n × Fin m × Fin p) :
    Decidable (lexLe v w) := by
  unfold lexLe
  infer_instance

/-- The lexicographically smaller endpoint of `v, w`. -/
def canon {n m p : ℕ} (v w : Fin n × Fin m × Fin p) : Fin n × Fin m × Fin p :=
  if lexLe v w then v else w

/-- Path sign along the canonical direction (+1 for the step up, −1 down). -/
def sgnP (a b : ℕ) : ℤ := if b = a + 1 then 1 else -1

/-- Cycle sign in the canonical direction: `+1` when `b` is one plain step
above `a` or when `a` is the last point and `b = 0` (the wrap step read
backwards), `-1` otherwise. -/
def sgnC (m a b : ℕ) : ℤ := if b = a + 1 ∨ (a + 1 = m ∧ b = 0) then 1 else -1

/-- Complete-graph sign along the canonical direction. -/
def sgnK (a b : ℕ) : ℤ := if b > a then 1 else -1

/-- Ordered-pair value function of the categorical construction. -/
def catG {n m p : ℕ} (v w : Fin n × Fin m × Fin p) : ℤ :=
  let a := canon v w
  let b := if lexLe v w then w else v
  sgnP a.1.val b.1.val * sgnC m a.2.1.val b.2.1.val * sgnK a.2.2.val b.2.2.val

/-- Lexicographic trichotomy helper: if `lexLe u v` fails then the swapped
pair satisfies `lexLe v u`. (Also covers `u = v`, where both hold.) -/
theorem lexLe_total {n m p : ℕ} (u v : Fin n × Fin m × Fin p) :
    lexLe u v ∨ lexLe v u := by
  unfold lexLe
  by_cases h1 : u.1.val < v.1.val
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : v.1.val < u.1.val
    · exact Or.inr (Or.inl h2)
    · have he1 : u.1.val = v.1.val := by omega
      by_cases h3 : u.2.1.val < v.2.1.val
      · exact Or.inl (Or.inr ⟨he1, Or.inl h3⟩)
      · by_cases h4 : v.2.1.val < u.2.1.val
        · exact Or.inr (Or.inr ⟨he1.symm, Or.inl h4⟩)
        · have he2 : u.2.1.val = v.2.1.val := by omega
          by_cases h5 : u.2.2.val ≤ v.2.2.val
          · exact Or.inl (Or.inr ⟨he1, Or.inr ⟨he2, h5⟩⟩)
          · have h6 : v.2.2.val ≤ u.2.2.val := by omega
            exact Or.inr (Or.inr ⟨he1.symm, Or.inr ⟨he2.symm, h6⟩⟩)

/-- Canonical pair swap: `(canon v w, other)` equals `(canon w v, other')`. -/
theorem canon_swap {n m p : ℕ} (v w : Fin n × Fin m × Fin p) :
    (canon v w = canon w v) ∧
      ((if lexLe v w then w else v) = (if lexLe w v then v else w)) := by
  unfold canon
  by_cases hvw : lexLe v w
  · rw [if_pos hvw]
    by_cases hwv : lexLe w v
    · rw [if_pos hwv, if_pos hvw, if_pos hwv]
      have heq : v = w := by
        have h1 : v.1.val ≤ w.1.val := by
          rcases hvw with h | ⟨h, -⟩
          · omega
          · omega
        have h2 : w.1.val ≤ v.1.val := by
          rcases hwv with h | ⟨h, -⟩
          · omega
          · omega
        have e1 : v.1.val = w.1.val := by omega
        have h3 : v.2.1.val ≤ w.2.1.val := by
          rcases hvw with h | ⟨he1v, h⟩
          · rcases hwv with h' | ⟨he1w, h'⟩
            · omega
            · rcases h' with h2 | ⟨h2e, h2⟩
              · omega
              · omega
          · rcases h with h | ⟨h2e, h⟩
            · omega
            · omega
        have h4 : w.2.1.val ≤ v.2.1.val := by
          rcases hwv with h | ⟨he1v, h⟩
          · rcases hvw with h' | ⟨he1w, h'⟩
            · omega
            · rcases h' with h2 | ⟨h2e, h2⟩
              · omega
              · omega
          · rcases h with h | ⟨h2e, h⟩
            · omega
            · omega
        have e2 : v.2.1.val = w.2.1.val := by omega
        have h5 : v.2.2.val ≤ w.2.2.val := by
          rcases hvw with h | ⟨-, h⟩
          · omega
          · rcases h with h | ⟨h2, h⟩
            · omega
            · omega
        have h6 : w.2.2.val ≤ v.2.2.val := by
          rcases hwv with h | ⟨-, h⟩
          · omega
          · rcases h with h | ⟨h2, h⟩
            · omega
            · omega
        have e3 : v.2.2.val = w.2.2.val := by omega
        exact Prod.ext (Fin.eq_of_val_eq e1) (Prod.ext (Fin.eq_of_val_eq e2) (Fin.eq_of_val_eq e3))
      rw [heq]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hwv, if_pos hvw, if_neg hwv]
      exact ⟨rfl, rfl⟩
  · rw [if_neg hvw]
    by_cases hwv : lexLe w v
    · rw [if_pos hwv, if_neg hvw, if_pos hwv]
      exact ⟨rfl, rfl⟩
    · have htot := lexLe_total v w
      rcases htot with h | h
      · exact absurd h hvw
      · exact absurd h hwv

/-- `catG` is symmetric (it only reads the unordered pair `{v, w}`). -/
theorem catG_symm {n m p : ℕ} (v w : Fin n × Fin m × Fin p) :
    catG v w = catG w v := by
  obtain ⟨hcanon, hother⟩ := canon_swap v w
  unfold catG
  rw [hcanon, hother]

/-- The categorical flow as a function on unordered edges. -/
noncomputable def catFlow {n m p : ℕ} : Sym2 (Fin n × Fin m × Fin p) → ℤ :=
  Sym2.lift ⟨catG, catG_symm⟩

/-- `catFlow` agrees with `catG` on ordered edges. -/
theorem catFlow_mk {n m p : ℕ} (v w : Fin n × Fin m × Fin p) :
    catFlow s(v, w) = catG v w := by
  rw [catFlow, Sym2.lift_mk]

/-- On a canonical adjacent pair every sign factor is `±1`. -/
theorem catG_abs {n m p : ℕ} (hm : 3 ≤ m) {v w : Fin n × Fin m × Fin p}
    (h : (catProd n m p).Adj v w) : |catG v w| = 1 := by
  rw [catProd_adj] at h
  obtain ⟨-, h1, h2, h3⟩ := h
  have hP : |sgnP (canon v w).1.val (if lexLe v w then w else v).1.val| = 1 := by
    unfold sgnP
    by_cases hc : (if lexLe v w then w else v).1.val = (canon v w).1.val + 1
    · rw [if_pos hc]; norm_num
    · rw [if_neg hc]; norm_num
  have hC : |sgnC m (canon v w).2.1.val (if lexLe v w then w else v).2.1.val| = 1 := by
    unfold sgnC
    by_cases hc : (if lexLe v w then w else v).2.1.val = (canon v w).2.1.val + 1 ∨
        ((canon v w).2.1.val + 1 = m ∧ (if lexLe v w then w else v).2.1.val = 0)
    · rw [if_pos hc]; norm_num
    · rw [if_neg hc]; norm_num
  have hK : |sgnK (canon v w).2.2.val (if lexLe v w then w else v).2.2.val| = 1 := by
    unfold sgnK
    by_cases hc : (if lexLe v w then w else v).2.2.val > (canon v w).2.2.val
    · rw [if_pos hc]; norm_num
    · rw [if_neg hc]; norm_num
  unfold catG
  simp only [abs_mul]
  rw [hP, hC, hK]
  norm_num

/-- The two cycle signs read **from `j`** (outgoing direction): `sgnC` is
evaluated at `(j, j')`, not at the canonical endpoint pair. This is the
cancellation behind the slice sums: in a slice
`i' > i` the canonical direction is `v → (i', ·, ·)`, so the `sC` factor is
`sgnC m j j'` (outgoing from `j`), and `j' = j+1` contributes `+1` while
`j' = j-1` contributes `-1` (with the wrap pair `{0, m-1}` contributing
`+1`/`-1` in the two directions). The older `sgnC'` (canonical-endpoint
reading) made this lemma false at every interior `j` (both signs `+1`). -/
theorem cat_cycle_fan {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    ∀ j₁ ∈ Finset.univ.filter ((cycleG m).Adj j),
      ∀ j₂ ∈ Finset.univ.filter ((cycleG m).Adj j), j₁ ≠ j₂ →
      sgnC m j.val j₁.val + sgnC m j.val j₂.val = 0 := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hjm := j.isLt
  have hj₁a : (cycleG m).Adj j j₁ := by
    have hmem : j₁ ∈ Finset.univ.filter ((cycleG m).Adj j) := hj₁
    simpa using hmem
  have hj₂a : (cycleG m).Adj j j₂ := by
    have hmem : j₂ ∈ Finset.univ.filter ((cycleG m).Adj j) := hj₂
    simpa using hmem
  -- Each neighbour is j+1 (sign +1) or j-1 (sign -1) at the value level.
  have hsgn : ∀ x : Fin m, (cycleG m).Adj j x →
      (x.val = (j.val + 1) % m ∧ sgnC m j.val x.val = 1) ∨
      (x.val = (j.val + m - 1) % m ∧ sgnC m j.val x.val = -1) := by
    intro x hx
    rw [cycleG_adj] at hx
    obtain ⟨-, hdisj⟩ := hx
    rcases hdisj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, ?_⟩
      · have hlt : j.val + 1 < m ∨ j.val + 1 = m := by omega
        rcases hlt with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt]; exact h.symm
        · rw [heq, Nat.mod_self]; omega
      · unfold sgnC
        rw [if_pos (Or.inl h.symm)]
    · right
      refine ⟨?_, ?_⟩
      · have heq : j.val + m - 1 = (j.val - 1) + m := by omega
        have hlt : j.val - 1 < m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        omega
      · unfold sgnC
        rw [if_neg]
        · push_neg
          constructor
          · omega
          · intro _
            omega
    · right
      refine ⟨?_, ?_⟩
      · have hmeq : (j.val + m - 1) % m = m - 1 := by
          rw [h1]
          have heq : (0 : ℕ) + m - 1 = m - 1 := by omega
          rw [heq]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmeq]
        omega
      · unfold sgnC
        rw [if_neg]
        · push_neg
          constructor
          · omega
          · intro _
            omega
    · left
      refine ⟨?_, ?_⟩
      · have h2' : (j.val + 1) % m = 0 := by rw [h2]; exact Nat.mod_self m
        rw [h1, h2']
      · unfold sgnC
        rw [if_pos (Or.inr ⟨h2, h1⟩)]
  have hj₁' : (cycleG m).Adj j j₁ := by
    exact hj₁a
  have hj₂' : (cycleG m).Adj j j₂ := by
    exact hj₂a
  rcases hsgn j₁ hj₁' with ⟨hv1, hs1⟩ | ⟨hv1, hs1⟩
  · rcases hsgn j₂ hj₂' with ⟨hv2, hs2⟩ | ⟨hv2, hs2⟩
    · exfalso
      apply hne
      exact Fin.eq_of_val_eq (by rw [hv1, hv2])
    · rw [hs1, hs2]; norm_num
  · rcases hsgn j₂ hj₂' with ⟨hv2, hs2⟩ | ⟨hv2, hs2⟩
    · rw [hs1, hs2]; norm_num
    · exfalso
      apply hne
      exact Fin.eq_of_val_eq (by rw [hv1, hv2])

/-- Companion fan in the incoming direction: the two signs `sgnC m j' j`
also cancel. Used in the `i' < i` slices of `cat_slice_sum`, where the
canonical direction is `(i', ·, ·) → v`. -/
theorem cat_cycle_fan_in {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    ∀ j₁ ∈ Finset.univ.filter ((cycleG m).Adj j),
      ∀ j₂ ∈ Finset.univ.filter ((cycleG m).Adj j), j₁ ≠ j₂ →
      sgnC m j₁.val j.val + sgnC m j₂.val j.val = 0 := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hjm := j.isLt
  have hj₁a : (cycleG m).Adj j j₁ := by
    have hmem : j₁ ∈ Finset.univ.filter ((cycleG m).Adj j) := hj₁
    simpa using hmem
  have hj₂a : (cycleG m).Adj j j₂ := by
    have hmem : j₂ ∈ Finset.univ.filter ((cycleG m).Adj j) := hj₂
    simpa using hmem
  have hsgn : ∀ x : Fin m, (cycleG m).Adj j x →
      (x.val = (j.val + 1) % m ∧ sgnC m x.val j.val = -1) ∨
      (x.val = (j.val + m - 1) % m ∧ sgnC m x.val j.val = 1) := by
    intro x hx
    rw [cycleG_adj] at hx
    obtain ⟨-, hdisj⟩ := hx
    rcases hdisj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, ?_⟩
      · have hlt : j.val + 1 < m ∨ j.val + 1 = m := by omega
        rcases hlt with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt]; exact h.symm
        · rw [heq, Nat.mod_self]; omega
      · unfold sgnC
        rw [if_neg]
        · push_neg
          constructor
          · omega
          · intro _
            omega
    · right
      refine ⟨?_, ?_⟩
      · have heq : j.val + m - 1 = (j.val - 1) + m := by omega
        have hlt : j.val - 1 < m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        omega
      · unfold sgnC
        rw [if_pos (Or.inl (by omega))]
    · right
      -- wrap 0 -> m-1: incoming sign sgnC m (m-1) 0 = +1 via a+1=m, b=0 branch
      refine ⟨?_, ?_⟩
      · have hmeq : (j.val + m - 1) % m = m - 1 := by
          rw [h1]
          have heq : (0 : ℕ) + m - 1 = m - 1 := by omega
          rw [heq]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmeq]
        omega
      · unfold sgnC
        rw [if_pos (Or.inr ⟨h2, h1⟩)]
    · left
      refine ⟨?_, ?_⟩
      · have h2' : (j.val + 1) % m = 0 := by rw [h2]; exact Nat.mod_self m
        rw [h1, h2']
      · unfold sgnC
        rw [if_neg]
        · push_neg
          constructor
          · omega
          · intro _
            omega
  have hj₁' : (cycleG m).Adj j j₁ := by
    exact hj₁a
  have hj₂' : (cycleG m).Adj j j₂ := by
    exact hj₂a
  rcases hsgn j₁ hj₁' with ⟨hv1, hs1⟩ | ⟨hv1, hs1⟩
  · rcases hsgn j₂ hj₂' with ⟨hv2, hs2⟩ | ⟨hv2, hs2⟩
    · exfalso
      apply hne
      exact Fin.eq_of_val_eq (by rw [hv1, hv2])
    · rw [hs1, hs2]; norm_num
  · rcases hsgn j₂ hj₂' with ⟨hv2, hs2⟩ | ⟨hv2, hs2⟩
    · rw [hs1, hs2]; norm_num
    · exfalso
      apply hne
      exact Fin.eq_of_val_eq (by rw [hv1, hv2])

/-- Slice-wise vertex sum for the categorical construction: for each path
neighbour `i'`, the values `(i', ·, ·)` sum to zero.
Proof route: the slice value factors as `sP · sC · sK` with `sP` constant on
the slice; for `i' > i` the `sC` factors are the outgoing signs of
`cat_cycle_fan`, for `i' < i` the incoming signs of `cat_cycle_fan_in`, and
either pair sums to `0` against the common `sK`-sum. -/
theorem cat_slice_sum {n m p : ℕ} (hm : 3 ≤ m) (v : Fin n × Fin m × Fin p)
    (i' : Fin n) (hi' : (pathG n).Adj v.1 i') :
    ∑ w ∈ (Finset.univ.filter ((cycleG m).Adj v.2.1)) ×ˢ
        (Finset.univ.filter ((completeG p).Adj v.2.2)),
      catFlow s(v, (i', w.1, w.2)) = 0 := by
  classical
  rw [pathG_adj] at hi'
  obtain ⟨-, hdisj⟩ := hi'
  have hCcard := card_cycle_nbrs hm v.2.1
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hCcard
  have hxmem : x ∈ Finset.univ.filter ((cycleG m).Adj v.2.1) := by
    rw [hset]; exact Finset.mem_insert_self x _
  have hymem : y ∈ Finset.univ.filter ((cycleG m).Adj v.2.1) := by
    rw [hset]
    simp [hxy.symm]
  have hfanout : sgnC m v.2.1.val x.val + sgnC m v.2.1.val y.val = 0 :=
    cat_cycle_fan hm v.2.1 x hxmem y hymem hxy
  have hfanin : sgnC m x.val v.2.1.val + sgnC m y.val v.2.1.val = 0 :=
    cat_cycle_fan_in hm v.2.1 x hxmem y hymem hxy
  -- Per-k' pair values, in terms of the canonical signs.
  have hval_up : ∀ j' : Fin m, ∀ k' : Fin p,
      lexLe v (i', j', k') →
      catG v (i', j', k') =
        sgnP v.1.val i'.val * sgnC m v.2.1.val j'.val * sgnK v.2.2.val k'.val := by
    intro j' k' hlex
    unfold catG canon
    rw [if_pos hlex, if_pos hlex]
  have hval_dn : ∀ j' : Fin m, ∀ k' : Fin p,
      ¬lexLe v (i', j', k') →
      catG v (i', j', k') =
        sgnP i'.val v.1.val * sgnC m j'.val v.2.1.val * sgnK k'.val v.2.2.val := by
    intro j' k' hlex
    unfold catG canon
    rw [if_neg hlex, if_neg hlex]
  -- Expand the sum over the two cycle neighbours.
  rw [Finset.sum_product]
  have hinner : ∀ k' ∈ Finset.univ.filter ((completeG p).Adj v.2.2),
      (∑ j' ∈ Finset.univ.filter ((cycleG m).Adj v.2.1),
        catFlow s(v, (i', j', k'))) = 0 := by
    intro k' _
    rw [hset, Finset.sum_pair hxy]
    rcases hdisj with hup | hdn
    · have hlexx : lexLe v (i', x, k') := by
        unfold lexLe
        simp only
        exact Or.inl (by omega)
      have hlexy : lexLe v (i', y, k') := by
        unfold lexLe
        simp only
        exact Or.inl (by omega)
      rw [catFlow_mk, catFlow_mk, hval_up x k' hlexx, hval_up y k' hlexy]
      have e : sgnP v.1.val i'.val * sgnC m v.2.1.val x.val * sgnK v.2.2.val k'.val +
          sgnP v.1.val i'.val * sgnC m v.2.1.val y.val * sgnK v.2.2.val k'.val = 0 := by
        have h2 : sgnC m v.2.1.val x.val + sgnC m v.2.1.val y.val = 0 := hfanout
        calc sgnP v.1.val i'.val * sgnC m v.2.1.val x.val * sgnK v.2.2.val k'.val +
              sgnP v.1.val i'.val * sgnC m v.2.1.val y.val * sgnK v.2.2.val k'.val
            = sgnP v.1.val i'.val * sgnK v.2.2.val k'.val *
              (sgnC m v.2.1.val x.val + sgnC m v.2.1.val y.val) := by ring
          _ = 0 := by rw [h2]; simp
      exact e
    · have hlexx : ¬lexLe v (i', x, k') := by
        unfold lexLe
        simp only
        omega
      have hlexy : ¬lexLe v (i', y, k') := by
        unfold lexLe
        simp only
        omega
      rw [catFlow_mk, catFlow_mk, hval_dn x k' hlexx, hval_dn y k' hlexy]
      have e : sgnP i'.val v.1.val * sgnC m x.val v.2.1.val * sgnK k'.val v.2.2.val +
          sgnP i'.val v.1.val * sgnC m y.val v.2.1.val * sgnK k'.val v.2.2.val = 0 := by
        have h2 : sgnC m x.val v.2.1.val + sgnC m y.val v.2.1.val = 0 := hfanin
        calc sgnP i'.val v.1.val * sgnC m x.val v.2.1.val * sgnK k'.val v.2.2.val +
              sgnP i'.val v.1.val * sgnC m y.val v.2.1.val * sgnK k'.val v.2.2.val
            = sgnP i'.val v.1.val * sgnK k'.val v.2.2.val *
              (sgnC m x.val v.2.1.val + sgnC m y.val v.2.1.val) := by ring
          _ = 0 := by rw [h2]; simp
      exact e
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro k' hk'
  have hk'' : k' ∈ Finset.univ.filter ((completeG p).Adj v.2.2) := hk'
  exact hinner k' hk''

/-- The categorical construction is a zero-sum 2-flow:
values `±1`, vertex sums vanish. -/
theorem cat_isFlow {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    IsZeroSumFlow (catProd n m p) 2 catFlow := by
  constructor
  · intro a b hab
    rw [catFlow_mk]
    have h1 := catG_abs hm hab
    constructor
    · intro hzero
      rw [hzero] at h1
      simp at h1
    · have h10 : ((2 : ℕ) : ℤ) = 2 := by norm_num
      rw [h10, h1]
      norm_num
  · intro v
    rw [cat_ne_filter]
    -- Sum over i' first, then over (j',k') in the slice.
    rw [Finset.sum_product]
    apply Finset.sum_eq_zero
    intro i' hi'
    have hi'' : (pathG n).Adj v.1 i' := by
      have hmem : i' ∈ Finset.univ.filter ((pathG n).Adj v.1) := hi'
      simpa using hmem
    exact cat_slice_sum hm v i' hi''

end ZSFlow
