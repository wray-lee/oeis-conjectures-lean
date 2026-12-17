import Proofs.Conj3U_Bad
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): C1 tail exclusion

C1 tail branch (`d+2r ≤ s`, `kk (s+d) = 1`), following
`.scratch/r50-conj3/lean-uniq/c1tail-plan.txt` steps 1-4 (elementary form of
paper Lemma lem:G Steps 1, 3, 4):

- At `t+2d` (`t = s+a`, row R6 `(0,1)`) the x-set with b-lag `kk (s+d) = 1`
  gives `kk (t+2d) ∈ {-1, 0}`.
- `kk (t+2d) = 0`: the `v_d` chain (`c1_vd_excl` below; extracted from
  `c1_low_excl`, which needs only `kk (t+2d) = 0`, plus `kk (t+b) = 1`).
- `kk (t+2d) = -1`: extended bits for all `v` give, for `v ≥ n-a`,
  `kk v = -kk (v-b)` and `kk v = -kk (v-a)`, hence period `d` on
  `[n-2a, ∞)` and antiperiod `r` on `[n-a, ∞)`.  If `d` is odd, iterating
  antiperiod `r` `d` times against period `d` gives `kk x = 0` for large `x`,
  then downward propagation (`kk (v-b) = -kk v`) gives `kk ≡ 0` on
  `[4d+2r, ∞)`, contradicting `kk (t+2d) = -1` (as `t+2d ≥ 4d+3r`).  If `d`
  is even (then `r`, `a`, `b` all odd by coprimality), Bezout gives
  `i` with `r*i ≡ -1 (mod d)`, `i` odd, hence `kk (x+1) = -kk x` on
  `[4d+2r+1, ∞)` after downward propagation; paper Step 1 gives
  `kk w = 1` for `w = s+3d`, the `a+1` (even) alternating steps give
  `kk (u+1) = 1` (`u = t+3d ∈ R8`), whose x-bit forces `kk q ∈ {-2,-1}` for
  `q = u+1-b = s+2d+1 ∈ R6`, but `q`'s x-bit with b-lag `kk (s-r+1) = 0`
  (minimality, `r ≥ 2`) gives `kk q ∈ {0,1}`: contradiction.

The periodicity conclusions need the tail recurrences at every level, which
is why the even-`d` branch propagates the `+1` antiperiodicity down to
`[4d+2r+1, ∞)` first (via `kk (v-b) = -kk v` for `v ≥ n-a` and period `d`)
before applying it at `w`.
-/

namespace Leaper

open SimpleGraph

private theorem lagZ_at' {kk : ℕ → ℤ} {t v w : ℕ} (h : t ≤ v) (e : v - t = w) :
    lagZ kk t v = kk w := by
  simp only [lagZ, if_pos h, e]

/-- `k1xE = 0` and `k1yE = 0` for `v ≥ 6d+3r` (the last if-branch), by the
chain itself. -/
private theorem k1pat_tail {d r v : ℕ} (h : 6 * d + 3 * r ≤ v) :
    k1xE d r v = 0 ∧ k1yE d r v = 0 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r),
      if_neg (by omega : ¬ v < 2 * d + 2 * r),
      if_neg (by omega : ¬ v < 3 * d + r),
      if_neg (by omega : ¬ v < 3 * d + 2 * r),
      if_neg (by omega : ¬ v < 5 * d + 2 * r),
      if_neg (by omega : ¬ v < 5 * d + 3 * r),
      if_neg (by omega : ¬ v < 6 * d + 3 * r)]

/-! ## The `v_d` chain for `kk (t+2d) = 0` -/

/-- If `kk (t+2d) = 0` (`t2d := s+a+2d`), contradiction: truncated y at
`t+b+d ∈ R8` gives `kk (t+b+d) = -kk (t+2d) = 0`, but R9 at `v_d` needs
`kk (t+b+d) = kk (t+b) = 1`.  (Extracted from `c1_low_excl`; only
`kk (t+2d) = 0` is used.) -/
theorem c1_vd_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r)
    (h0 : kk (s + (d + r) + 2 * d) = 0) : False := by
  obtain ⟨-, -, -, htb⟩ := c1_common hd hr hbits hmin hs h1 h2
  have hw1 : kk (s + (d + r) + (2 * d + r) + d) = -kk (s + (d + r) + 2 * d) := by
    have htr := local_truncB hbits (v := s + (d + r) + (2 * d + r) + d)
      (by omega) (by omega)
    have hpat : k1yE d r (s + (d + r) + (2 * d + r) + d) = 0 :=
      (k1pat_R8 (by omega) (by omega) (by omega)).2
    have eA : lagZ kk (d + r) (s + (d + r) + (2 * d + r) + d) =
        kk (s + (d + r) + 2 * d) := lagZ_at' (by omega) (by omega)
    rw [hpat, eA] at htr
    simp at htr
    omega
  obtain ⟨hlagEq, -⟩ := local_R9 hbits
    (v := s + (d + r) + (d + r) + (2 * d + r) + d) (by omega) (by omega)
  have eA : lagZ kk (d + r) (s + (d + r) + (d + r) + (2 * d + r) + d) =
      kk (s + (d + r) + (2 * d + r) + d) := lagZ_at' (by omega) (by omega)
  have eB : lagZ kk (2 * d + r) (s + (d + r) + (d + r) + (2 * d + r) + d) =
      kk (s + (d + r) + (2 * d + r)) := lagZ_at' (by omega) (by omega)
  rw [eA, eB, hw1, h0, htb] at hlagEq
  omega

/-! ## Extended relations for all `v` -/

/-- The y-relation `kk v = -lagZ kk a v` for `v ≥ n-b = 5d+3r`, for all `v`
(not only `v < n`): strong induction on `v`; past `n` use the x-recursion at
`w`, `w-a` (`dx = 0` there since `w-a ≥ n-a`), `dy w = 0`, and the y-relation
at `w-b` with the double lags identified.  The x-relation
`kk v = -lagZ kk b v` for `v ≥ n-a` is immediate from the x-recursion and
`dx v = 0`. -/
theorem kk_tail_rels {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) :
    (∀ v, 6 * d + 3 * r ≤ v → kk v = -lagZ kk (2 * d + r) v) ∧
      (∀ v, 5 * d + 3 * r ≤ v → kk v = -lagZ kk (d + r) v) := by
  have hdx0 : ∀ v, 6 * d + 3 * r ≤ v → k1dx d r F v = 0 := by
    intro v hv
    have hA : indA F (d + r) v = 0 := indA_zero_of_ge (by omega)
    simp [k1dx, hA, (k1pat_tail hv).1]
  have hdy0 : ∀ v, 5 * d + 3 * r ≤ v → k1dy d r F v = 0 := by
    intro v hv
    have hB : indB F (2 * d + r) v = 0 := indB_zero_of_ge (by omega)
    have hy : k1yE d r v = 0 := by
      rcases (by omega : v < 6 * d + 3 * r ∨ 6 * d + 3 * r ≤ v) with h | h
      · exact (k1pat_R8 (d := d) (r := r) (v := v) (by omega) (by omega) (by omega)).2
      · exact (k1pat_tail h).2
    simp [k1dy, hB, hy]
  refine ⟨fun v hv => by have h := hkk v; rw [hdx0 v hv] at h; omega, ?_⟩
  intro v
  induction v using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hw' : w < 7 * d + 4 * r
    · obtain ⟨-, h2⟩ := hbits w hw'
      have hB : indB F (2 * d + r) w = 0 := indB_zero_of_ge (by omega)
      have hy : k1yE d r w = 0 := by
        rcases (by omega : w < 6 * d + 3 * r ∨ 6 * d + 3 * r ≤ w) with h | h
        · exact (k1pat_R8 (d := d) (r := r) (v := w) (by omega) (by omega) (by omega)).2
        · exact (k1pat_tail h).2
      rw [hB, hy] at h2
      simp at h2
      omega
    · have hby := ih (w - (2 * d + r)) (by omega) (by omega)
      have hk := hkk w
      have hkwa := hkk (w - (d + r))
      have hlagw : lagZ kk (2 * d + r) w = kk (w - (2 * d + r)) := by
        simp [lagZ, if_pos (by omega : 2 * d + r ≤ w)]
      have hlaga : lagZ kk (d + r) w = kk (w - (d + r)) := by
        simp [lagZ, if_pos (by omega : d + r ≤ w)]
      have hdouble : lagZ kk (d + r) (w - (2 * d + r)) =
          lagZ kk (2 * d + r) (w - (d + r)) := by
        by_cases hc : d + r ≤ w - (2 * d + r)
        · have hc2 : 2 * d + r ≤ w - (d + r) := by omega
          simp only [lagZ, if_pos hc, if_pos hc2]
          exact congrArg kk (by omega)
        · have hc2 : ¬ 2 * d + r ≤ w - (d + r) := by omega
          simp [lagZ, if_neg hc, if_neg hc2]
      have hdwa : k1dx d r F (w - (d + r)) = 0 := hdx0 _ (by omega)
      rw [hlagw, hdx0 w (by omega)] at hk
      simp at hk
      rw [hlaga]
      -- `kk (w-b) = -lagZ kk a (w-b) - dy (w-b)` needs `dy (w-b) = 0` too:
      -- `w-b ≥ n-b` since `w ≥ n`.  And `kk (w-a) = dx (w-a) - lagZ kk b (w-a)`.
      have hdywb : k1dy d r F (w - (2 * d + r)) = 0 := hdy0 _ (by omega)
      -- From the induction hypothesis in defect form:
      have hby' : kk (w - (2 * d + r)) + lagZ kk (d + r) (w - (2 * d + r)) = 0 := by
        have h := hby
        omega
      rw [hdwa] at hkwa
      simp at hkwa
      omega

/-- Unfolded tail relations: for `x ≥ 6d+3r`,
`kk x = -kk (x-b)` and `kk x = -kk (x-a)`. -/
theorem kk_tail_anti {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) {x : ℕ} (hx : 6 * d + 3 * r ≤ x) :
    kk x = -kk (x - (2 * d + r)) ∧ kk x = -kk (x - (d + r)) := by
  obtain ⟨hx', hy'⟩ := kk_tail_rels hd hr hkk hbits
  have eB : lagZ kk (2 * d + r) x = kk (x - (2 * d + r)) := by
    simp [lagZ, if_pos (by omega : 2 * d + r ≤ x)]
  have eA : lagZ kk (d + r) x = kk (x - (d + r)) := by
    simp [lagZ, if_pos (by omega : d + r ≤ x)]
  have h1 := hx' x hx
  have h2 := hy' x (by omega)
  rw [eB] at h1
  rw [eA] at h2
  exact ⟨h1, h2⟩

/-- Period `d` on `[5d+2r, ∞)`: `kk x = kk (x-d)`.  At `x+b ≥ 6d+3r`:
`kk (x+b) = -kk x` (b-anti) and `kk (x+b) = -kk (x+b-a) = -kk (x+d)` (a-anti),
so `kk (x+d) = kk x`; period at `x+d` (after shifting index) gives
`kk (x+d) = kk x`... precisely: `kk_tail_anti` at `x + (2*d+r)` yields
`kk (x+d) = kk x`, and `kk_tail_anti` at `x + (d+r) + d`... Use instead:
`kk (x+d) = kk x` for all `x ≥ 5d+2r` just proved; applying this with
`x := x₀ - d` (`x₀ ≥ 5d+2r`, so `x₀-d ≥ 5d+2r-d`... need `x₀ ≥ 6d+2r`).
So period in the form `kk x = kk (x-d)` holds for `x ≥ 6d+2r`, and the
forward form `kk (x+d) = kk x` holds for `x ≥ 5d+2r`.  We prove both
statements' needed consequence directly: antiperiod `r` (below) only needs
the backward form at level `x ≥ 6d+3r`. -/
theorem kk_tail_period {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) {x : ℕ} (hx : 6 * d + 2 * r ≤ x) :
    kk x = kk (x - d) := by
  obtain ⟨hB, hA⟩ := kk_tail_anti hd hr hkk hbits (x := x + (2 * d + r)) (by omega)
  have e1 : x + (2 * d + r) - (2 * d + r) = x := by omega
  have e2 : x + (2 * d + r) - (d + r) = x + d := by omega
  rw [e1] at hB
  rw [e2] at hA
  obtain ⟨hB2, hA2⟩ := kk_tail_anti hd hr hkk hbits (x := x + (d + r)) (by omega)
  have e3 : x + (d + r) - (2 * d + r) = x - d := by omega
  have e4 : x + (d + r) - (d + r) = x := by omega
  rw [e3] at hB2
  rw [e4] at hA2
  -- hB: kk (x+b) = -kk x; hA: kk (x+b) = -kk (x+d); hB2: kk (x+a) = -kk (x-d);
  -- hA2: kk (x+a) = -kk x.  Hence kk (x+d) = kk x and kk (x-d) = kk x.
  omega

/-- Antiperiod `r` on `[6d+3r, ∞)`: `kk x = -kk (x-r)`.  Via
`kk x = -kk (x-a)` and `kk (x-r) = kk (x-r-d) = kk (x-a)` (period at `x-r`,
valid since `x-r ≥ 6d+2r`). -/
theorem kk_tail_anti_r {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) {x : ℕ} (hx : 6 * d + 3 * r ≤ x) :
    kk x = -kk (x - r) := by
  have hper : kk (x - r) = kk (x - r - d) :=
    kk_tail_period hd hr hkk hbits (x := x - r) (by omega)
  have e1 : x - r - d = x - (d + r) := by omega
  rw [e1] at hper
  obtain ⟨-, h2⟩ := kk_tail_anti hd hr hkk hbits hx
  omega

/-! ## Iterations and downward propagation -/

/-- `j` antiperiod-`r` steps: `kk (x - j*r) = (-1)^j • kk x` in the form
`Even j → kk (x-j*r) = kk x`, `Odd j → kk (x-j*r) = -kk x`, for
`x - j*r ≥ 6d+3r`. -/
theorem kk_tail_anti_r_iter {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) :
    ∀ (j x : ℕ), x ≥ 6 * d + 3 * r + j * r →
      (Even j → kk (x - j * r) = kk x) ∧ (Odd j → kk (x - j * r) = -kk x) := by
  intro j
  induction j with
  | zero =>
    intro x _
    exact ⟨fun _ => by simp, fun h => by
      obtain ⟨k, hk⟩ := h
      exact absurd hk (by omega)⟩
  | succ j ih =>
    intro x hx
    have hsucc : (j + 1) * r = j * r + r := by ring
    obtain ⟨ihE, ihO⟩ := ih x (by omega)
    have step : kk (x - j * r) = -kk (x - j * r - r) :=
      kk_tail_anti_r hd hr hkk hbits (x := x - j * r) (by omega)
    have e : x - j * r - r = x - (j + 1) * r := by omega
    rw [e] at step
    constructor
    · intro hEven
      have hjodd : Odd j := by
        have hne : ¬ Even j := Nat.even_add_one.mp hEven
        exact Nat.not_even_iff_odd.mp hne
      have h1 := ihO hjodd
      omega
    · intro hOdd
      have hjeven : Even j := by
        by_contra hcon
        have hoddj : Odd j := Nat.not_even_iff_odd.mp hcon
        obtain ⟨k, hk⟩ := hOdd
        obtain ⟨k', hk'⟩ := hoddj
        omega
      have h1 := ihE hjeven
      omega

/-- `j` period-`d` steps downward: `kk (x - j*d) = kk x` for
`x - j*d ≥ 6d+2r`. -/
theorem kk_tail_period_iter {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) :
    ∀ (j x : ℕ), x ≥ 6 * d + 2 * r + j * d → kk (x - j * d) = kk x := by
  intro j
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    have hsucc : (j + 1) * d = j * d + d := by ring
    have h := ih x (by omega)
    have hstep : kk (x - j * d) = kk (x - j * d - d) :=
      kk_tail_period hd hr hkk hbits (by omega)
    have e : x - j * d - d = x - (j + 1) * d := by omega
    rw [e] at hstep
    omega

/-- Downward propagation of a vanishing/antiperiodic tail along b-steps:
if `kk v = 0` for all `v ≥ N` (`N ≥ n-a-b`), then `kk v = 0` for all
`v ≥ N - b`... precisely: if `kk x = 0` for `x ≥ 6d+3r + d*r` (the zone from
`d` odd-iteration) then `kk x = 0` for `x ≥ 4d+2r`: two downward b-steps
(`kk (v-b) = -kk v` for `v ≥ 6d+3r`) plus period-`d` shifts (period needs
level `≥ 6d+2r`, available in the range above `4d+2r` only after one b-step
lands ≥ `6d+2r`... `4d+2r+b = 6d+3r` ✓ and `4d+2r+2b = 8d+4r`).
Upward direction is cleaner: prove `kk x = 0` for `x ≥ 4d+2r` by writing
`x = y + 2b` with `y ≥ 4d+2r`... circular.  Instead: for `x ≥ 4d+2r`, pick
`k` with `x + k*b ≥ 6d+3r + d*r` (possible for `k = 2` since `b = 2d+r > 0`
and `x + 2b ≥ 4d+2r + 4d+2r = 8d+4r ≥ 6d+3r + d*r`?  `8d+4r vs 6d+3r+dr`:
not for large `d*r` vs `8d+4r` when `r` close to `d`.  Take `k` large
abstractly: `x + k*b ≥ N` for some `k` since `b > 0` (Archimedean: use
`k = N` crude bound, `x + N*b ≥ N`).  Then `kk x = (-1)^k kk (x + k*b)` by
iterated b-antiperiodicity *upward* (`kk (y+b) = -kk y` for `y+b ≥ 6d+3r`,
i.e. `y ≥ 4d+2r`): this is exactly the upward iteration below. -/
theorem kk_tail_b_iter {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) :
    ∀ (k x : ℕ), x ≥ 4 * d + 3 * r → kk (x + k * (2 * d + r)) = (-1 : ℤ) ^ k * kk x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have h := ih x hx
    have hstep : kk (x + (k + 1) * (2 * d + r)) =
        -kk (x + (k + 1) * (2 * d + r) - (2 * d + r)) :=
      (kk_tail_anti hd hr hkk hbits (x := x + (k + 1) * (2 * d + r)) (by
        have e1 : (k + 1) * (2 * d + r) = k * (2 * d + r) + (2 * d + r) := by ring
        omega)).1
    have e : x + (k + 1) * (2 * d + r) - (2 * d + r) = x + k * (2 * d + r) := by ring_nf; omega
    rw [e] at hstep
    rw [hstep, h]
    rw [pow_succ]
    ring

/-- Zero tail: if `kk x = 0` for all `x ≥ N` (some `N`), then `kk x = 0` for
all `x ≥ 4d+2r`: choose `k` with `x + k*b ≥ N` (take `k = N`, `b ≥ 1`), then
`kk (x + k*b) = (-1)^k kk x` and the left side is `0`. -/
theorem kk_zero_tail {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) {N : ℕ}
    (hN : ∀ x, N ≤ x → kk x = 0) {x : ℕ} (hx : 4 * d + 3 * r ≤ x) :
    kk x = 0 := by
  have hb : 0 < 2 * d + r := by omega
  have hge : N ≤ x + N * (2 * d + r) := by
    cases N with
    | zero => omega
    | succ m =>
      have h1 : (m + 1) * (2 * d + r) ≥ m + 1 := by
        have hb1 : 1 ≤ 2 * d + r := by omega
        calc m + 1 = (m + 1) * 1 := by ring
          _ ≤ (m + 1) * (2 * d + r) := Nat.mul_le_mul_left _ hb1
      omega
  have h := kk_tail_b_iter hd hr hkk hbits N x (by omega)
  rw [hN (x + N * (2 * d + r)) hge] at h
  have hne : ((-1 : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
  exact (mul_eq_zero.mp h.symm).resolve_left hne

/-! ## Step-1 lemma: from `kk (t+2d) = -1` to `kk w = 1` -/

/-- Paper lem:G Step 1: with `kk (t+2d) = -1`, `kk (s+3*d) = 1`.
At `u = t+3d ∈ R8` (`local_truncB`): `kk u = -kk (s+3d)` (`u-a = s+3d`);
at `u+a ∈ R9` (`local_R9`): `kk u = kk (t+2d)` since the lags at `u+a`
are `kk u` (a-lag) and `kk (t+2d)` (b-lag, `(u+a)-b = t+2d`). -/
theorem c1_step1_kw {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk)
    (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r) (h3 : d + 2 * r ≤ s)
    (hm1 : kk (s + (d + r) + 2 * d) = -1) :
    kk (s + 3 * d) = 1 := by
  have htr := local_truncB hbits (v := s + (d + r) + 3 * d) (by omega) (by omega)
  have hpat : k1yE d r (s + (d + r) + 3 * d) = 0 :=
    (k1pat_R8 (by omega) (by omega) (by omega)).2
  have eA : lagZ kk (d + r) (s + (d + r) + 3 * d) = kk (s + 3 * d) :=
    lagZ_at' (by omega) (by omega)
  rw [hpat, eA] at htr
  simp at htr
  obtain ⟨hlagEq, -⟩ := local_R9 hbits
    (v := s + (d + r) + 3 * d + (d + r)) (by omega) (by omega)
  have eA2 : lagZ kk (d + r) (s + (d + r) + 3 * d + (d + r)) =
      kk (s + (d + r) + 3 * d) := lagZ_at' (by omega) (by omega)
  have eB2 : lagZ kk (2 * d + r) (s + (d + r) + 3 * d + (d + r)) =
      kk (s + (d + r) + 2 * d) := lagZ_at' (by omega) (by omega)
  rw [eA2, eB2, hm1] at hlagEq
  omega

/-! ## Odd \`d\`: zero tail -/

/-- If \`d\` is odd, \`kk x = 0\` for \`x ≥ 6d+3r + d*r\`: \`d\`
antiperiod-\`r\` steps give \`kk (x - d*r) = -kk x\` (\`d\` odd),
\`d\` period-\`d\` steps give \`kk (x - d*r) = kk x\`
(needs \`x - d*r ≥ 6d+2r\`, i.e. the stated bound). -/
theorem kk_zero_of_odd {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) (hdO : Odd d) {x : ℕ}
    (hx : 6 * d + 3 * r + d * r ≤ x) : kk x = 0 := by
  obtain ⟨ihE, ihO⟩ := kk_tail_anti_r_iter hd hr hkk hbits d x (by
    have e : d * r = d * r := rfl
    omega)
  have h1 : kk (x - d * r) = -kk x := ihO hdO
  have h2 : kk (x - d * r) = kk x := by
    have hper := kk_tail_period_iter hd hr hkk hbits r x (by
      have e1 : r * d = d * r := by ring
      omega)
    have e2 : r * d = d * r := by ring
    rw [e2] at hper
    exact hper
  omega

/-! ## Even \`d\`: antiperiod-1 -/

/-- \`d\` even (coprime forces \`r\` odd): there is \`i\` with
\`r*i ≡ d-1 (mod d)\` and \`i\` odd.  From Bezout in \`ZMod d\`:
\(r\` is a unit, take \`i₀ = (-r⁻¹).val\`; \`i₀\` is odd since
\`r*i₀ + 1 ≡ 0 (mod d)\` with \`d\` even and \`r\` odd forces
\`i₀\` odd (parity: \`r*i₀+1\` even). -/
theorem exists_i_of_even {d r : ℕ} (hd : 0 < d) (hdE : Even d)
    (hcop : Nat.Coprime r d) (hrO : Odd r) :
    ∃ i : ℕ, Odd i ∧ (r * i) % d = d - 1 := by
  have hbez : (Nat.gcd r d : ℤ) = (r : ℤ) * (Nat.gcdA r d) + (d : ℤ) * (Nat.gcdB r d) :=
    Nat.gcd_eq_gcd_ab r d
  rw [hcop] at hbez
  set A : ℤ := Nat.gcdA r d with hAdef
  set B : ℤ := Nat.gcdB r d with hBdef
  have hmod_d : (0:ℤ) < d := by exact_mod_cast hd
  obtain ⟨q, hq⟩ : ∃ q : ℤ, -A = (d : ℤ) * q + ((-A) % (d : ℤ)) :=
    ⟨((-A) / (d : ℤ)), by rw [Int.mul_ediv_add_emod]⟩
  set i0z : ℤ := (-A) % (d : ℤ) with hi0zdef
  have hi0_nonneg : 0 ≤ i0z := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
  have hi0_lt : i0z < d := Int.emod_lt_of_pos _ hmod_d
  set i0 : ℕ := i0z.toNat with hi0def
  have hi0z_eq : (i0 : ℤ) = i0z := Int.toNat_of_nonneg hi0_nonneg
  have hlt : i0 < d := by
    have : (i0 : ℤ) < d := by rw [hi0z_eq]; exact hi0_lt
    exact_mod_cast this
  have hdivz : (d : ℤ) ∣ (r : ℤ) * (i0 : ℤ) + 1 := by
    have e1 : (r : ℤ) * (i0 : ℤ) + 1 = (r : ℤ) * i0z + 1 := by rw [hi0z_eq]
    have e2 : (r : ℤ) * i0z + 1 = (r : ℤ) * (-A - (d : ℤ) * q) + 1 := by
      have h : i0z = -A - (d : ℤ) * q := by rw [hq]; ring
      rw [h]
    rw [e1, e2]
    have e3 : (r : ℤ) * (-A - (d : ℤ) * q) + 1 =
        -( (r : ℤ) * A + (d : ℤ) * B) + 1 + (d : ℤ) * B - (r : ℤ) * (d : ℤ) * q := by ring
    rw [e3, ← hbez]
    refine ⟨B - (r : ℤ) * q, ?_⟩
    ring
  have hdivz' : (d : ℤ) ∣ ((r * i0 + 1 : ℕ) : ℤ) := by
    push_cast
    exact hdivz
  have hdiv : d ∣ (r * i0 + 1) := Int.natCast_dvd_natCast.mp hdivz' 
  have hmod : (r * i0 + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hle : (r * i0) % d + 1 ≤ d := by
    have := Nat.mod_lt (r * i0) hd
    omega
  have hcase : (r * i0) % d = d - 1 := by
    have hgt1 : 1 < d := by
      obtain ⟨k, hk⟩ := hdE
      omega
    have he : (r * i0 + 1) % d = ((r * i0) % d + 1) % d := by
      have h1 : 1 % d = 1 := Nat.mod_eq_of_lt hgt1
      rw [Nat.add_mod, h1]
    have h3 : ((r * i0) % d + 1) % d = 0 := by rw [← he]; exact hmod
    by_cases hc2 : (r * i0) % d + 1 < d
    · rw [Nat.mod_eq_of_lt hc2] at h3
      omega
    · have h4 : (r * i0) % d + 1 = d := by omega
      omega
  refine ⟨i0, ?_, hcase⟩
  by_contra hc
  have hi0E : Even i0 := Nat.not_odd_iff_even.mp hc
  obtain ⟨k₁, hk₁⟩ := hdE
  obtain ⟨k₂, hk₂⟩ := hi0E
  obtain ⟨m, hm⟩ := hdiv
  have hpar : r * i0 + 1 = 2 * (r * k₂) + 1 := by rw [hk₂]; ring
  rw [hm, hk₁] at hpar
  have h2 : 2 * (k₁ * m) = 2 * (r * k₂) + 1 := by
    rw [← hpar]
    ring
  omega


/-! ## Odd `d` branch -/

theorem c1_tail_odd_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r)
    (h3 : d + 2 * r ≤ s) (hm1 : kk (s + (d + r) + 2 * d) = -1)
    (hdO : Odd d) : False := by
  have hzero : ∀ x, 6 * d + 3 * r + d * r ≤ x → kk x = 0 :=
    fun x hx => kk_zero_of_odd hd hr hkk hbits hdO hx
  have hz : kk (s + (d + r) + 2 * d) = 0 :=
    kk_zero_tail hd hr hkk hbits (N := 6 * d + 3 * r + d * r) hzero
      (x := s + (d + r) + 2 * d) (by omega)
  omega

/-! ## Even `d` branch -/

/-- Even `d`: `kk (x+1) = -kk x` on the tail `x ≥ 6d+3r` (via Bezout `i` odd
and the period `d`). -/
theorem kk_step1_tail_even {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) (hdE : Even d) (hrO : Odd r)
    (hcop : Nat.Coprime r d) :
    ∀ x, 6 * d + 3 * r ≤ x → kk (x + 1) = -kk x := by
  obtain ⟨i, hiO, hi⟩ := exists_i_of_even hd hdE hcop hrO
  obtain ⟨m, hm⟩ : ∃ m, r * i = d * m + (d - 1) := by
    refine ⟨(r * i) / d, ?_⟩
    have h := Nat.div_add_mod (r * i) d
    omega
  have hri : i * r = d * m + (d - 1) := by
    rw [mul_comm i r]; exact hm
  have hK : 1 + i * r = d * (m + 1) := by
    have hge : 1 ≤ d := hd
    have hdm : d = (d - 1) + 1 := (Nat.sub_add_cancel hge).symm
    calc 1 + i * r = 1 + (d * m + (d - 1)) := by rw [hri]
      _ = d * m + (d - 1 + 1) := by ring
      _ = d * m + d := by rw [Nat.sub_add_cancel hge]
      _ = d * (m + 1) := by ring
  intro x hx
  have hiter := kk_tail_anti_r_iter hd hr hkk hbits i (x + 1 + i * r) (by
    have e : (x + 1 + i * r) = (x + 1) + i * r := by ring
    omega)
  have hanti : kk (x + 1 + i * r - i * r) = -kk (x + 1 + i * r) := hiter.2 hiO
  have e1 : x + 1 + i * r - i * r = x + 1 := by omega
  rw [e1] at hanti
  have e2 : x + 1 + i * r = x + d * (m + 1) := by omega
  have hper : kk (x + d * (m + 1)) = kk x := by
    have h := kk_tail_period_iter hd hr hkk hbits (m + 1) (x + d * (m + 1)) (by
      have hmul : (m + 1) * d = d * (m + 1) := by ring
      omega)
    have e : x + d * (m + 1) - (m + 1) * d = x := by
      have hmul : (m + 1) * d = d * (m + 1) := by ring
      omega
    rw [e] at h
    exact h.symm
  rw [e2] at hanti
  rw [hper] at hanti
  exact hanti

/-- Downward propagation: `kk (v+1) = -kk v` for `v ≥ 4d+2r` (from the tail
`kk (v+1) = -kk v` at `v` and at `v+b`, using the b-lag at `v+b`). -/
theorem kk_step1_down_even {d r : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk)
    (htail : ∀ x, 6 * d + 3 * r ≤ x → kk (x + 1) = -kk x) :
    ∀ v, 4 * d + 2 * r ≤ v → kk (v + 1) = -kk v := by
  intro v hv
  have hy1 : kk (v + (2 * d + r)) = -kk v := by
    have h := kk_tail_anti hd hr hkk hbits (x := v + (2 * d + r)) (by omega)
    have e : v + (2 * d + r) - (2 * d + r) = v := by omega
    rw [e] at h
    exact h.1
  have hy2 : kk (v + (2 * d + r) + 1) = -kk (v + 1) := by
    have h := kk_tail_anti hd hr hkk hbits (x := v + 1 + (2 * d + r)) (by omega)
    have e : v + 1 + (2 * d + r) - (2 * d + r) = v + 1 := by omega
    rw [e] at h
    have e2 : v + 1 + (2 * d + r) = v + (2 * d + r) + 1 := by omega
    rw [e2] at h
    exact h.1
  have hst := htail (v + (2 * d + r)) (by omega)
  omega

/-- Iterate `kk (u+1) = -kk u`: `kk (v + 2k) = kk v`. -/
theorem kk_step_iter_even {kk : ℕ → ℤ} {v : ℕ}
    (hstep : ∀ u, v ≤ u → kk (u + 1) = -kk u) :
    ∀ k, kk (v + 2 * k) = kk v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : kk (v + 2 * (k + 1)) = -kk (v + 2 * k + 1) := by
      have := hstep (v + 2 * k + 1) (by omega)
      have e : v + 2 * k + 1 + 1 = v + 2 * (k + 1) := by ring
      rw [e] at this
      exact this
    have h2 : kk (v + 2 * k + 1) = -kk (v + 2 * k) := hstep (v + 2 * k) (by omega)
    rw [h1, h2, ih]
    ring

theorem c1_tail_even_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r)
    (h3 : d + 2 * r ≤ s) (hm1 : kk (s + (d + r) + 2 * d) = -1)
    (hdE : Even d) : False := by
  have hrO : Odd r := by
    by_contra hc
    have hrE : Even r := Nat.not_odd_iff_even.mp hc
    obtain ⟨k₁, hk₁⟩ := hdE
    obtain ⟨k₂, hk₂⟩ := hrE
    have hcop2 : Nat.Coprime (2 * k₂) (2 * k₁) := by
      have e1 : 2 * k₂ = r := by omega
      have e2 : 2 * k₁ = d := by omega
      rw [e1, e2]; exact hcop
    have h2dvd : 2 ∣ Nat.gcd (2 * k₂) (2 * k₁) :=
      Nat.dvd_gcd (dvd_mul_right 2 k₂) (dvd_mul_right 2 k₁)
    rw [hcop2] at h2dvd
    omega
  have haO : Odd (d + r) := by
    obtain ⟨k₁, hk₁⟩ := hdE
    obtain ⟨k₂, hk₂⟩ := hrO
    exact ⟨k₁ + k₂, by omega⟩
  have htail := kk_step1_tail_even hd hr hkk hbits hdE hrO hcop
  have hdown := kk_step1_down_even hd hr hkk hbits htail
  have hkw : kk (s + 3 * d) = 1 := c1_step1_kw hd hr hbits h1 h2 h3 hm1
  have ha1E : Even (d + r + 1) := by
    obtain ⟨k, hk⟩ := haO
    exact ⟨k + 1, by omega⟩
  obtain ⟨k, hk⟩ := ha1E
  have hiter := kk_step_iter_even (v := s + 3 * d)
    (fun u hu => hdown u (by omega)) k
  have e : s + 3 * d + 2 * k = s + (d + r) + 3 * d + 1 := by omega
  rw [e] at hiter
  have hkv1 : kk (s + (d + r) + 3 * d + 1) = 1 := by rw [hiter, hkw]
  set v1 := s + (d + r) + 3 * d + 1 with hv1def
  set q := s + 2 * d + 1 with hqdef
  have hv1_n : v1 < 7 * d + 4 * r := by omega
  have hq_n : q < 7 * d + 4 * r := by omega
  have hx_v1 : k1xE d r v1 = 1 :=
    (k1pat_R8 (d := d) (r := r) (v := v1) (by omega) (by omega) (by omega)).1
  have hx_q : k1xE d r q = 0 :=
    (k1pat_R6 (d := d) (r := r) (v := q) (by omega) (by omega) (by omega)).1
  have hlag_v1 : lagZ kk (2 * d + r) v1 = kk q := by
    apply lagZ_at'
    · omega
    · rw [hv1def, hqdef]; omega
  have hr2 : 2 ≤ r := by
    obtain ⟨ki, hki⟩ := hrO
    obtain ⟨kj, hkj⟩ := hdE
    omega
  have hr0 : 1 ≤ r := by omega
  have hlag_q : lagZ kk (2 * d + r) q = 0 := by
    by_cases h : 2 * d + r ≤ q
    · rw [lagZ_eq_zero_of_min hmin h]
      rw [hqdef]
      omega
    · exact lagZ_eq_zero_of_lt (by omega)
  have hb1 := (hbits v1 hv1_n).1
  have hb2 := (hbits q hq_n).1
  rw [hx_v1, hlag_v1, hkv1] at hb1
  rw [hx_q, hlag_q] at hb2
  simp at hb1 hb2
  have hle1 := indA_le_one (E := F) (d + r) v1
  have hle2 := indA_le_one (E := F) (d + r) q
  omega

/-! ## C1 tail exclusion and assembly -/

theorem c1_tail_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r)
    (h3 : d + 2 * r ≤ s) (h4 : kk (s + d) = 1) : False := by
  -- `kk (t+2d) ∈ {-1, 0}`: row R6 x-set with b-lag `kk (s+d) = 1`.
  have hm10 : kk (s + (d + r) + 2 * d) = -1 ∨ kk (s + (d + r) + 2 * d) = 0 := by
    have hloc := local_interior hbits (v := s + (d + r) + 2 * d) (by omega) (by omega)
    have hpat : k1xE d r (s + (d + r) + 2 * d) = 0 ∧
        k1yE d r (s + (d + r) + 2 * d) = 1 :=
      k1pat_R6 (d := d) (r := r) (v := s + (d + r) + 2 * d) (by omega) (by omega) (by omega)
    have eB : lagZ kk (2 * d + r) (s + (d + r) + 2 * d) = kk (s + d) :=
      lagZ_at' (by omega) (by omega)
    rw [eB, h4, hpat.1] at hloc
    obtain ⟨hx, -⟩ := hloc
    simp at hx
    omega
  rcases hm10 with hm1 | h0
  · rcases Nat.even_or_odd d with hdE | hdO
    · exact c1_tail_even_excl hd hr hmr hcop hkk hbits hmin hs h1 h2 h3 hm1 hdE
    · exact c1_tail_odd_excl hd hr hkk hbits hmin hs h1 h2 h3 hm1 hdO
  · exact c1_vd_excl hd hr hbits hmin hs h1 h2 h0

theorem c1_excl {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hkk : ∀ v, kk v = k1dx d r F v - lagZ kk (2 * d + r) v)
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : 2 * d ≤ s) (h2 : s < 2 * d + r) : False := by
  obtain ⟨hmem, hlow⟩ := c1_sd_mem hd hr hbits hmin hs h1 h2
  by_cases hlt : s < d + 2 * r
  · exact c1_low_excl hd hr hbits hmin hs h1 h2 (hlow hlt)
  · rcases hmem with h0 | h1'
    · exact c1_low_excl hd hr hbits hmin hs h1 h2 h0
    · exact c1_tail_excl hd hr hmr hcop hkk hbits hmin hs h1 h2 (by omega) h1'

end Leaper
