import Proofs.Conj3U_Least

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): good least indices close 4-cycles

Route B (direct sweep on a tour): when the least nonzero defect index `s`
lies in a good family (`P1 = [a, a+m)`, `P2 = [2a, 2a+m)`, `kk s = 1`), the
rhombus switch `R_s` is flipped in `F`, and the 4-cycle cut out by `R_s`
(singlek1 of the paper, proved for `E △ R_p`) persists as a closed set in
any 2-factor `F` with defect `kk` whose least nonzero index is `s`:
every other admissible centre is `> s`, and a short lag computation shows
no other switch touches the cycle's edges (the persistence step of the
paper's H2, recast through the defect sequence instead of admissible sets).

This module proves the two closure lemmas `good_P1_closed` /
`good_P2_closed` (Stubs statements verbatim), plus the edge-equality lemma
`eq_of_kk_zero` re-stated for two tours both matching the table
(Stubs' version takes the table as an `E0` hypothesis; here both tours take
it directly — see `.scratch/r50-conj3/lean-uniq/changes.txt`).

A preceding probe (`.scratch/r50-conj3/lean-uniq/probe-good/probe.py`,
d ≤ 7, all admissible pairs, full 2-factor enumeration) verified: at a good
least index the 4-cycle is always a component of `F`, and the defect values
at the positions used below are forced as recorded in the comments.
-/

namespace Leaper

open SimpleGraph

/-! ## Defect values at a good least index -/

/-- At `v = s` (least nonzero, lags `0`) with pattern `(0,1)` and `kk s = 1`:
`indA F a s = 1`, `indB F b s = 0` (i.e. the `a`-edge at `s` is in `F`, the
`b`-edge is not).  From the two bits equations at `s`. -/
private theorem ind_at_good {d r s : ℕ}
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (hpat : k1xE d r s = 0 ∧ k1yE d r s = 1)
    (hsn : s < 7 * d + 4 * r) :
    indA F (d + r) s = 1 ∧ indB F (2 * d + r) s = 0 := by
  obtain ⟨h1, h2⟩ := hbits s hsn
  have hlagB : lagZ kk (2 * d + r) s = 0 := by
    by_cases h : 2 * d + r ≤ s
    · exact lagZ_eq_zero_of_min hmin h (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  have hlagA : lagZ kk (d + r) s = 0 := by
    by_cases h : d + r ≤ s
    · exact lagZ_eq_zero_of_min hmin h (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  rw [hlagB, hpat.1, hs] at h1
  rw [hlagA, hpat.2, hs] at h2
  simp at h1 h2
  omega

/-- Forced value `kk (s + (d+r)) = 0` when `s` is a good least index with
latent pattern `(0,1)` at `s + (d+r)`... precise form needed below:
at `v = s + a` the lag pair is `(kk s, kk (s - d)) = (1, 0)`, and for the
`(0,1)` pattern the local rule gives `kk (s+a) = 0`.  Here `s - d < s` uses
`0 < d`. -/
private theorem kk_sa_of_good {d r s : ℕ} (hd : 0 < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1)
    (hpat : k1xE d r (s + (d + r)) = 0 ∧ k1yE d r (s + (d + r)) = 1)
    (hvn : s + (d + r) + (2 * d + r) < 7 * d + 4 * r) :
    kk (s + (d + r)) = 0 := by
  have hloc := local_interior hbits (v := s + (d + r))
    (by omega) (by omega)
  -- lags at `s + a`: `lagZ kk b (s+a) = kk (s+a-b) = kk (s-d) = 0`,
  -- `lagZ kk a (s+a) = kk s = 1`.  (If `s < d` the `s - d` below is the
  -- truncated value `0 < s` only when `s > 0`; when `s = 0` the lag index
  -- `s + a - b = 0`... `kk 0 = 0` by `hmin` applied at `u = 0 < s` needs
  -- `0 < s`; if `s = 0` then `kk 0 = hs = 1` and the `b`-lag at `s+a` is
  -- `kk (s-d) = kk 0 = 1` — but then `s + a < b` and the lag is `0` by the
  -- guard.  `hmin` at `s - d` with `s - d < s` covers both: if `s ≤ d`
  -- then either `s = 0` (guard: `2d+r > s+a`) or `s - d = 0 < s`.)
  have hlagB : lagZ kk (2 * d + r) (s + (d + r)) = 0 := by
    by_cases h : 2 * d + r ≤ s + (d + r)
    · have e : s + (d + r) - (2 * d + r) = s - d := by omega
      simp only [lagZ, if_pos h, e]
      exact hmin (s - d) (by omega)
    · simp [lagZ, if_neg h]
  have hlagA : lagZ kk (d + r) (s + (d + r)) = 1 := by
    have e : s + (d + r) - (d + r) = s := by omega
    simp only [lagZ, if_pos (by omega : d + r ≤ s + (d + r)), e]
    exact hs
  rw [hlagB, hpat.1] at hloc
  rw [hlagA, hpat.2] at hloc
  obtain ⟨hx, hy⟩ := hloc
  simp at hx hy
  omega

/-- Forced value `kk (s + (2d+r)) = 0` at a good least index with pattern
`(0,1)` at `s+b` and `kk (s+d) = 0`... precise form: at `v = s+b`,
`lagZ kk b (s+b) = kk s = 1`, `lagZ kk a (s+b) = kk (s+d)`; for pattern
`(0,1)` the local rule forces `kk (s+b) = 0` **provided** `kk (s+d) = 0`.
For P2 (`s ∈ R4`) `s+d ∈ R5` has lags `< s`, giving `kk (s+d) ∈ {0}`... in
fact pattern `(1,0)` at `(0,0)` gives `{-1, 0}`; the value is pinned by
`kk (s+d) = 0` only after using that `s+d`'s own lags vanish and the
interior rule's second component... We instead derive `kk (s+d) = 0`
directly in each caller from the row of `s+d` (see `good_P2_closed`:
`s+d ∈ R5` with lag pair `(kk (s-r), kk (s-a)) = (0,0)` gives options
`{-1, 0}` from the x-side and `{0}` from the y-side intersected... the
y-side at pattern `(1,0)`, lags `(0,0)`: `kk ∈ {yE - 0, yE - 0 - 1} = {0, -1}`;
x-side: `kk ∈ {-1 - 0, 1 - 1 - 0} = {-1, 0}`... both give `{-1,0}` — so
`kk (s+d)` is NOT forced to 0 by locality at `s+d` alone.  The P1 proof in
the paper pins `kk (s+d) = 0` via `s+d ∈ R3` (pattern `(0,0)` → `{0}`), and
for P2 the value `kk (s+b) = 0` comes from the x-side at `s+b` intersected
with the y-side using `kk (s+d) ∈ {-1, 0}`:
x-set `{-1, 0}` (kb=1), y-set `{1 - kk(s+d), -kk(s+d)}`: if `kk(s+d) = -1`,
y-set `{2, 1}`, intersection empty — contradiction; hence `kk (s+d) = 0`
and `kk (s+b) = 0`.  This lemma packages exactly that two-step. -/
private theorem kk_sbd_of_good {d r s : ℕ} (hd : 0 < d) (hrd : r ≤ d) (hr0 : 0 < r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1)
    (hpatB : k1xE d r (s + (2 * d + r)) = 0 ∧ k1yE d r (s + (2 * d + r)) = 1)
    (hpatD : k1xE d r (s + d) = 1 ∧ k1yE d r (s + d) = 0)
    (hbnd : s + (2 * d + r) + (2 * d + r) < 7 * d + 4 * r) :
    kk (s + d) = 0 ∧ kk (s + (2 * d + r)) = 0 := by
  -- `kk (s+d) ∈ {-1, 0}` from locality at `s+d` (lags `(0,0)`, pattern `(1,0)`).
  have hDloc := local_interior hbits (v := s + d) (by omega) (by omega)
  have hlagBD : lagZ kk (2 * d + r) (s + d) = 0 := by
    by_cases h : 2 * d + r ≤ s + d
    · have e : s + d - (2 * d + r) = s - d - r := by omega
      simp only [lagZ, if_pos h, e]
      exact hmin (s - d - r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  have hlagAD : lagZ kk (d + r) (s + d) = 0 := by
    by_cases h : d + r ≤ s + d
    · have e : s + d - (d + r) = s - r := by omega
      simp only [lagZ, if_pos h, e]
      exact hmin (s - r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  rw [hlagBD, hpatD.1] at hDloc
  rw [hlagAD, hpatD.2] at hDloc
  obtain ⟨hDx, -⟩ := hDloc
  simp at hDx
  -- locality at `s+b`: lag pair `(kk (s+d), kk s)`.
  have hBloc := local_interior hbits (v := s + (2 * d + r)) (by omega) (by omega)
  have hlagBB : lagZ kk (2 * d + r) (s + (2 * d + r)) = 1 := by
    have e : s + (2 * d + r) - (2 * d + r) = s := by omega
    simp only [lagZ, if_pos (by omega : 2 * d + r ≤ s + (2 * d + r)), e]
    exact hs
  have hlagAB : lagZ kk (d + r) (s + (2 * d + r)) = kk (s + d) := by
    have e : s + (2 * d + r) - (d + r) = s + d := by omega
    simp only [lagZ, if_pos (by omega : d + r ≤ s + (2 * d + r)), e]
  rw [hlagBB, hpatB.1] at hBloc
  rw [hlagAB, hpatB.2] at hBloc
  obtain ⟨hBx, hBy⟩ := hBloc
  simp at hBx hBy
  omega

/-! ## Closure helpers -/

/-- Transport: an `F`-edge going up by `t` from `u` forces the indicator. -/
private theorem indA_one_of_fut {n t : ℕ} {F : Finset (Sym2 (Fin n))} {u v : Fin n}
    (he : s(u, v) ∈ F) (h : v.val = u.val + t) : indA F t u.val = 1 := by
  have hn : u.val + t < n := by
    have := v.isLt
    omega
  rw [indA_eq_one_iff hn]
  have e1 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
  have e2 : (⟨u.val + t, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
  rw [e1, e2]
  exact he

private theorem indB_one_of_fut {n t : ℕ} {F : Finset (Sym2 (Fin n))} {u v : Fin n}
    (he : s(u, v) ∈ F) (h : v.val = u.val + t) : indB F t u.val = 1 := by
  have hn : u.val + t < n := by
    have := v.isLt
    omega
  rw [indB_eq_one_iff hn]
  have e1 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
  have e2 : (⟨u.val + t, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
  rw [e1, e2]
  exact he

/-- Transport: an `F`-edge coming up by `t` into `u` forces the past indicator. -/
private theorem indA_one_of_past {n t : ℕ} {F : Finset (Sym2 (Fin n))} {u v : Fin n}
    (he : s(u, v) ∈ F) (h : u.val = v.val + t) : indA F t (u.val - t) = 1 := by
  have hn : u.val - t + t < n := by
    have := u.isLt
    omega
  rw [indA_eq_one_iff hn]
  have e1 : (⟨u.val - t, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
  have e2 : (⟨u.val - t + t, by omega⟩ : Fin n) = u := Fin.ext (by simp; omega)
  rw [e1, e2, Sym2.eq_swap]
  exact he

private theorem indB_one_of_past {n t : ℕ} {F : Finset (Sym2 (Fin n))} {u v : Fin n}
    (he : s(u, v) ∈ F) (h : u.val = v.val + t) : indB F t (u.val - t) = 1 := by
  have hn : u.val - t + t < n := by
    have := u.isLt
    omega
  rw [indB_eq_one_iff hn]
  have e1 : (⟨u.val - t, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
  have e2 : (⟨u.val - t + t, by omega⟩ : Fin n) = u := Fin.ext (by simp; omega)
  rw [e1, e2, Sym2.eq_swap]
  exact he

/-- Closure at one vertex from its four candidate edges: if every candidate
neighbour that can occur (`v.val = u ± a`, `u ± b` in value) lands in `S`,
then `S` is closed at `u`.  (An `F`-edge at `u` has its other endpoint at
one of the four values, by `piGraph_diff_of_mem`.) -/
private theorem closed_at {d r : ℕ} {F : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    (hsubF : F ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset)
    {u : Fin (7 * d + 4 * r)} {S : Finset (Fin (7 * d + 4 * r))}
    (hfA : ∀ v, v.val = u.val + (d + r) → s(u, v) ∈ F → v ∈ S)
    (hpA : ∀ v, u.val = v.val + (d + r) → s(u, v) ∈ F → v ∈ S)
    (hfB : ∀ v, v.val = u.val + (2 * d + r) → s(u, v) ∈ F → v ∈ S)
    (hpB : ∀ v, u.val = v.val + (2 * d + r) → s(u, v) ∈ F → v ∈ S) :
    ∀ v, s(u, v) ∈ F → v ∈ S := by
  intro v hv
  obtain ⟨x, y, heq, hd⟩ := piGraph_diff_of_mem (hsubF hv)
  have hmem : u ∈ s(x, y) := by
    rw [← heq, Sym2.mem_iff]
    exact Or.inl rfl
  rw [Sym2.mem_iff] at hmem
  have hvF : s(u, v) ∈ F := hv
  -- Value-level: `v.val - u.val ∈ {±a, ±b}` from `heq` + `hd`; feed the
  -- matching candidate clause (no Fin substitution needed).
  have hval : v.val = u.val + (d + r) ∨ u.val = v.val + (d + r) ∨
      v.val = u.val + (2 * d + r) ∨ u.val = v.val + (2 * d + r) := by
    rw [Sym2.eq, Sym2.rel_iff'] at heq
    rcases heq with h | h
    · have h1 : u.val = x.val := congrArg Fin.val (congrArg Prod.fst h)
      have h2 : v.val = y.val := congrArg Fin.val (congrArg Prod.snd h)
      rcases hd with hd | hd | hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · have h1 : u.val = y.val := congrArg Fin.val (congrArg Prod.fst h)
      have h2 : v.val = x.val := congrArg Fin.val (congrArg Prod.snd h)
      rcases hd with hd | hd | hd | hd
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
  rcases hval with h | h | h | h
  · exact hfA v h hvF
  · exact hpA v h hvF
  · exact hfB v h hvF
  · exact hpB v h hvF

/-- (P1) forced values `kk (s+d) = 0` (pattern `(0,0)` at `s+d ∈ R3`, lags
`< s`) and `kk (s+b) = 0` (pattern `(0,1)` at `s+b ∈ R6`, lag pair
`(kk (s+d), kk s) = (0, 1)`). -/
private theorem kk_sd_sb_P1 {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1) (h1 : d + r ≤ s) (h2 : s < 2 * d) :
    kk (s + d) = 0 ∧ kk (s + (2 * d + r)) = 0 := by
  have hpatD : k1xE d r (s + d) = 0 ∧ k1yE d r (s + d) = 0 :=
    k1pat_R3 (by omega) (by omega)
  have hDloc := local_interior hbits (v := s + d) (by omega) (by omega)
  have hlagBD : lagZ kk (2 * d + r) (s + d) = 0 := by
    have hle : 2 * d + r ≤ s + d ∨ ¬ 2 * d + r ≤ s + d := by omega
    rcases hle with hle | hle
    · have e : s + d - (2 * d + r) = s - d - r := by omega
      simp only [lagZ, if_pos hle, e]
      exact hmin (s - d - r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  have hlagAD : lagZ kk (d + r) (s + d) = 0 := by
    have hle : d + r ≤ s + d ∨ ¬ d + r ≤ s + d := by omega
    rcases hle with hle | hle
    · have e : s + d - (d + r) = s - r := by omega
      simp only [lagZ, if_pos hle, e]
      exact hmin (s - r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  rw [hlagBD, hpatD.1] at hDloc
  rw [hlagAD, hpatD.2] at hDloc
  obtain ⟨hDx, hDy⟩ := hDloc
  simp at hDx hDy
  have hsd : kk (s + d) = 0 := by omega
  have hpatB : k1xE d r (s + (2 * d + r)) = 0 ∧ k1yE d r (s + (2 * d + r)) = 1 :=
    k1pat_R6 (by omega) (by omega) (by omega)
  have hBloc := local_interior hbits (v := s + (2 * d + r)) (by omega) (by omega)
  have hlagBB : lagZ kk (2 * d + r) (s + (2 * d + r)) = 1 := by
    have e : s + (2 * d + r) - (2 * d + r) = s := by omega
    simp only [lagZ, if_pos (by omega : 2 * d + r ≤ s + (2 * d + r)), e]
    exact hs
  have hlagAB : lagZ kk (d + r) (s + (2 * d + r)) = kk (s + d) := by
    have e : s + (2 * d + r) - (d + r) = s + d := by omega
    simp only [lagZ, if_pos (by omega : d + r ≤ s + (2 * d + r)), e]
  rw [hlagBB, hpatB.1] at hBloc
  rw [hlagAB, hsd, hpatB.2] at hBloc
  obtain ⟨hBx, hBy⟩ := hBloc
  simp at hBx hBy
  exact ⟨hsd, by omega⟩

/-! ## Good families -/

/-- Least index in `P2 = [2a, 2a+m)` with `kk s = 1`: the 4-cycle
`{s-b, s-b+a, s, s+a}` is closed in `F`, nonempty and proper.

The four F-edges on the cycle (paper singlek1(i), defect form):
at `s-b ∈ R1`: bits `(x=1, y=1)` — wait, defect form: vertex `p-b = r+i` has
`kk (p-b) = 0` (index `< s`), lags `0`, table `(1,1)`, so `x = 1`, `y = 1`
(edges to `p-b+a` and to `p`).
At `p-b+a ∈ R2`: `kk = 0` (index `< s`? `p-b+a = d+2r+i < 2a+i = p = s`
since `d+2r < 2d+2r`), lags `0`, table `(0,1)`, so `x = 0`, `y = 1`
(edge to `p+a`; the `x`-edge to `p-b+2a` absent).
At `s`: `indA = 1`, `indB = 0` (edge to `s+a`; past edges: `x_{s-a}` —
`s-a = s-d-r`... `s - a = (2a+i) - a = a + i ∈ R2` with `kk = 0`, lags
`(kk (s-a-b), kk (s-2a)) = (0,0)`, table `(0,1)` gives `kk (s-a) = 0`,
already known; the past-a edge at `s` is `x_{s-a} = 0` since table
`x^E = 0` at `s-a` and `kk (s-a) = kk (s-2a) = 0`... in bits terms:
`indA F a (s-a) = xE (s-a) + lagZ kk b (s-a) + kk (s-a) = 0 + 0 + 0`;
past-b edge at `s` is `y_{s-b} = 1` — that is the cycle edge `{s-b, s}`.
At `s+a`: `kk (s+a) = 0` (forced, `kk_sa_of_good`), lag pair
`(kk s, kk (s-d)) = (1, 0)`, table `(0,1)` (row R6), so `x = 1`, `y = 0`:
edges to `s+2a`?? no: `x_{s+a} = 1` is the edge `{s+a, s+2a}` — that LEAVES
the cycle set `{s-b, s-b+a, s, s+a}`!  Hold on: `x_{s+a}` with `s+a ∈ R6`
has table `x^E = 0`, so `x = kk (s+a) + kk (s+a-b) = 0 + kk (s-d) = 0`.
I mis-read: bits: `indA F a v = xE v + lagZ kk b v + kk v`; at `v = s+a`,
`lagZ kk b (s+a) = kk (s+a-b) = kk (s-d) = 0`, `kk (s+a) = 0`, `xE = 0`,
so `x = 0`.  Good: the leaving `a`-edge is absent.  Its other edge
`y_{s+a}`: `yE = 1`, `lagZ kk a (s+a) = kk s = 1`, so `y = 1 - 1 - 0 = 0`:
the leaving `b`-edge `{s+a, s+a+b}` absent.  And its past-a edge
`x_s = 1` (the cycle edge `{s, s+a}`), past-b edge `y_{s-b+a}`: `y` at
`s-b+a` is table `1` with lags `0` → `1`: cycle edge `{s-b+a, s+a}`.
So each vertex has its two cycle edges present and both leaving edges
absent — closure by the sweep form: at each vertex the four candidate
indicators are classified, the two leaving ones vanish, and any `F`-edge
`s(u,v)` with `u ∈ S` must be one of the candidates (via `hsubF` +
`piGraph_diff_of_mem`), hence lands in `S`.

Formalising "the two leaving edges vanish" for all four vertices is the
bulk; we do it vertex by vertex with `have`s computing the four bits at
each cycle vertex from `hbits` + lag vanishing + `kk_sa_of_good`. -/
theorem good_P2_closed {d r s : ℕ} (hd : 0 < d) (hr : r < d)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hsubF : F ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset)
    (hs : kk s = 1) (h1 : 2 * d + 2 * r ≤ s) (h2 : s < 3 * d + r) :
    ∃ S : Finset (Fin (7 * d + 4 * r)), S.Nonempty ∧ (∃ v, v ∉ S) ∧
      ∀ u ∈ S, ∀ v, s(u, v) ∈ F → v ∈ S := by
  -- The four cycle vertices by value: `w₀ = s - b`, `w₁ = s - b + a = s - d`,
  -- `w₂ = s`, `w₃ = s + a`.  All `< n` from `h1`, `h2`, `hr`.
  set w₀ : Fin (7 * d + 4 * r) := ⟨s - (2 * d + r), by omega⟩ with hw₀
  set w₁ : Fin (7 * d + 4 * r) := ⟨s - d, by omega⟩ with hw₁
  set w₂ : Fin (7 * d + 4 * r) := ⟨s, by omega⟩ with hw₂
  set w₃ : Fin (7 * d + 4 * r) := ⟨s + (d + r), by omega⟩ with hw₃
  have hw₀v : w₀.val = s - (2 * d + r) := rfl
  have hw₁v : w₁.val = s - d := rfl
  have hw₂v : w₂.val = s := rfl
  have hw₃v : w₃.val = s + (d + r) := rfl
  -- `kk` at the three low vertices: `< s`, hence `0`.  At `s + a`: forced `0`.
  have hkk₀ : kk w₀.val = 0 := hmin _ (by omega)
  have hkk₁ : kk w₁.val = 0 := hmin _ (by omega)
  have hpat₀ : k1xE d r w₀.val = 1 ∧ k1yE d r w₀.val = 1 := by
    rw [hw₀v]
    exact k1pat_R1 (by omega)
  have hpat₁ : k1xE d r w₁.val = 0 ∧ k1yE d r w₁.val = 1 := by
    rw [hw₁v]
    exact k1pat_R2 (by omega) (by omega)
  have hpat₂ : k1xE d r w₂.val = 0 ∧ k1yE d r w₂.val = 1 := by
    rw [hw₂v]
    exact k1pat_R4 (by omega) (by omega)
  have hpat₃ : k1xE d r w₃.val = 0 ∧ k1yE d r w₃.val = 1 := by
    rw [hw₃v]
    exact k1pat_R6 (by omega) (by omega) (by omega)
  have hkk₃ : kk w₃.val = 0 := by
    have h := kk_sa_of_good hd hbits hmin hs (s := s)
      (by exact hpat₃) (by omega)
    exact h
  -- Indicator values at the four vertices, from bits + vanishing lags.
  -- At `w₀`: lags below `0` guard out (`w₀ < a`, `w₀ < b`... `w₀ = s-b < b`
  -- since `s < 3d+r` → `w₀ < d`; both lags vanish by guard).
  have hind₀A : indA F (d + r) w₀.val = 1 := by
    obtain ⟨h1', -⟩ := hbits w₀.val (by omega)
    have e1 : lagZ kk (2 * d + r) w₀.val = 0 := by
      by_cases h : 2 * d + r ≤ w₀.val
      · exact lagZ_eq_zero_of_min hmin h (by
          have : w₀.val - (2 * d + r) < s := by omega
          exact this)
      · exact lagZ_eq_zero_of_lt (by omega)
    rw [hkk₀, hpat₀.1, e1] at h1'
    simp at h1'
    omega
  have hind₀B : indB F (2 * d + r) w₀.val = 1 := by
    obtain ⟨-, h2'⟩ := hbits w₀.val (by omega)
    have e1 : lagZ kk (d + r) w₀.val = 0 := by
      by_cases h : d + r ≤ w₀.val
      · exact lagZ_eq_zero_of_min hmin h (by
          have : w₀.val - (d + r) < s := by omega
          exact this)
      · exact lagZ_eq_zero_of_lt (by omega)
    rw [hkk₀, hpat₀.2, e1] at h2'
    simp at h2'
    omega
  have hind₁A : indA F (d + r) w₁.val = 0 := by
    obtain ⟨h1', -⟩ := hbits w₁.val (by omega)
    have e1 : lagZ kk (2 * d + r) w₁.val = 0 := by
      by_cases h : 2 * d + r ≤ w₁.val
      · exact lagZ_eq_zero_of_min hmin h (by
          have : w₁.val - (2 * d + r) < s := by omega
          exact this)
      · exact lagZ_eq_zero_of_lt (by omega)
    rw [hkk₁, hpat₁.1, e1] at h1'
    simp at h1'
    omega
  have hind₁B : indB F (2 * d + r) w₁.val = 1 := by
    obtain ⟨-, h2'⟩ := hbits w₁.val (by omega)
    have e1 : lagZ kk (d + r) w₁.val = 0 := by
      by_cases h : d + r ≤ w₁.val
      · exact lagZ_eq_zero_of_min hmin h (by
          have : w₁.val - (d + r) < s := by omega
          exact this)
      · exact lagZ_eq_zero_of_lt (by omega)
    rw [hkk₁, hpat₁.2, e1] at h2'
    simp at h2'
    omega
  have hind₂ := ind_at_good hbits hmin hs (by exact hpat₂) (by omega)
  have hind₂A : indA F (d + r) w₂.val = 1 := by
    exact hind₂.1
  have hind₂B : indB F (2 * d + r) w₂.val = 0 := by
    exact hind₂.2
  -- At `w₃ = s + a`: lags `(kk (s-d), kk s) = (0, 1)`; `kk w₃ = 0`.
  have hind₃A : indA F (d + r) w₃.val = 0 := by
    obtain ⟨h1', -⟩ := hbits w₃.val (by omega)
    have e1 : lagZ kk (2 * d + r) w₃.val = 0 := by
      have e : w₃.val - (2 * d + r) = s - d := by rw [hw₃v]; omega
      by_cases h : 2 * d + r ≤ w₃.val
      · simp only [lagZ, if_pos h, e]
        have := hmin (s - d) (by omega)
        exact this
      · exact lagZ_eq_zero_of_lt (by omega)
    rw [hkk₃, hpat₃.1, e1] at h1'
    simp at h1'
    omega
  have hind₃B : indB F (2 * d + r) w₃.val = 0 := by
    obtain ⟨-, h2'⟩ := hbits w₃.val (by omega)
    have e1 : lagZ kk (d + r) w₃.val = 1 := by
      have e : w₃.val - (d + r) = s := by rw [hw₃v]; omega
      simp only [lagZ, if_pos (by rw [hw₃v]; omega : d + r ≤ w₃.val), e]
      exact hs
    rw [hkk₃, hpat₃.2, e1] at h2'
    simp at h2'
    omega
  refine ⟨{w₀, w₁, w₂, w₃}, ⟨w₂, by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩, ⟨⟨s + (2 * d + r), by omega⟩, ?_⟩, ?_⟩
  · -- `s + b ∉ S`: its value differs from each cycle value by a positive
    -- offset (`b`, `b - a = d`, `a + b`, ...), so omega closes each case.
    -- (Vertex `0` would also work when `r ≥ 1`, but `good_P2_closed` has no
    -- `r > 0` hypothesis and at `r = 0, s = 2d` the vertex `w₀` *is* `0`.)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push_neg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hw₀v] at hv0
      omega
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hw₁v] at hv0
      omega
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hw₂v] at hv0
      omega
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hw₃v] at hv0
      omega
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    -- Each membership case: closure via `closed_at` with two cycle neighbours
    -- and the two leaving indicators vanishing (hind values above).
    rcases hu with rfl | rfl | rfl | rfl
    · -- `u = w₀`: future-a → `w₁` (in S), future-b → `w₂` (in S);
      -- past neighbours impossible (`w₀ < a`, `w₀ < b` by value).
      have hcl := closed_at hsubF (u := w₀) (S := {w₀, w₁, w₂, w₃})
        (by
          intro vv hvv he
          have h1 := indA_one_of_fut he (by omega : vv.val = w₀.val + (d + r))
          rw [hw₀v] at h1
          have e : w₀.val + (d + r) = w₁.val := by rw [hw₀v, hw₁v]; omega
          have : vv = w₁ := Fin.ext (by omega)
          simp [this])
        (by
          intro vv hvv he
          have : w₀.val < d + r := by rw [hw₀v]; omega
          omega)
        (by
          intro vv hvv he
          have h1 := indB_one_of_fut he (by omega : vv.val = w₀.val + (2 * d + r))
          have : vv = w₂ := Fin.ext (by rw [hw₀v, hw₂v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have : w₀.val < 2 * d + r := by rw [hw₀v]; omega
          omega)
      exact hcl v hv
    · -- `u = w₁`: fut-a absent (hind₁A = 0), fut-b → `w₃`, past-a → `w₀`,
      -- past-b impossible? `w₁ - b = s - d - (2d+r) < 0` guard: `w₁.val < b`.
      have hcl := closed_at hsubF (u := w₁) (S := {w₀, w₁, w₂, w₃})
        (by
          intro vv hvv he
          have h1 := indA_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have h1 := indA_one_of_past he (by omega : w₁.val = vv.val + (d + r))
          have e : w₁.val - (d + r) = w₀.val := by rw [hw₁v, hw₀v]; omega
          rw [e] at h1
          have : vv = w₀ := Fin.ext (by omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indB_one_of_fut he (by omega : vv.val = w₁.val + (2 * d + r))
          have : vv = w₃ := Fin.ext (by rw [hw₁v, hw₃v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have : w₁.val < 2 * d + r := by rw [hw₁v]; omega
          omega)
      exact hcl v hv
    · -- `u = w₂ = s`: fut-a → `w₃` (hind₂A = 1, consistent), fut-b absent
      -- (hind₂B = 0), past-a absent (bits at w₁: hind₁A = 0 is the a-edge
      -- from w₁, i.e. past-a at s is hind₁A), past-b → `w₀` (hind₀B = 1).
      have hcl := closed_at hsubF (u := w₂) (S := {w₀, w₁, w₂, w₃})
        (by
          intro vv hvv he
          have : vv = w₃ := Fin.ext (by rw [hw₂v, hw₃v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indA_one_of_past he hvv
          have e : w₂.val - (d + r) = s - (d + r) := by rw [hw₂v]
          rw [e] at h1
          have hind : indA F (d + r) (s - (d + r)) = 0 := by
            obtain ⟨hb1, -⟩ := hbits (s - (d + r)) (by omega)
            have hpat : k1xE d r (s - (d + r)) = 0 := by
              have h := k1pat_R2 (show d + r ≤ s - (d + r) by omega)
                (show s - (d + r) < 2 * d + r by omega)
              exact h.1
            have hkk : kk (s - (d + r)) = 0 := hmin _ (by omega)
            have eB : lagZ kk (2 * d + r) (s - (d + r)) = 0 := by
              by_cases h : 2 * d + r ≤ s - (d + r)
              · exact lagZ_eq_zero_of_min hmin h (by omega)
              · exact lagZ_eq_zero_of_lt (by omega)
            rw [hkk, hpat, eB] at hb1
            simp at hb1
            omega
          omega)
        (by
          intro vv hvv he
          have h1 := indB_one_of_fut he (by omega : vv.val = w₂.val + (2 * d + r))
          rw [hw₂v] at h1
          omega)
        (by
          intro vv hvv he
          have h1 := indB_one_of_past he (by omega : w₂.val = vv.val + (2 * d + r))
          have e : w₂.val - (2 * d + r) = w₀.val := by rw [hw₂v, hw₀v]
          rw [e] at h1
          have : vv = w₀ := Fin.ext (by omega)
          simp [this])
      exact hcl v hv
    · -- `u = w₃ = s + a`: fut-a absent (hind₃A), fut-b absent (hind₃B),
      -- past-a → `w₂` (hind₂A... past-a indicator at w₃ is `indA F a (w₃-a)
      -- = indA F a s = hind₂A = 1`), past-b → `w₁` (hind₁B).
      have hcl := closed_at hsubF (u := w₃) (S := {w₀, w₁, w₂, w₃})
        (by
          intro vv hvv he
          have h1 := indA_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have h1 := indA_one_of_past he (by omega : w₃.val = vv.val + (d + r))
          have e : w₃.val - (d + r) = w₂.val := by rw [hw₃v, hw₂v]; omega
          rw [e] at h1
          have : vv = w₂ := Fin.ext (by omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indB_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have h1 := indB_one_of_past he (by omega : w₃.val = vv.val + (2 * d + r))
          have e : w₃.val - (2 * d + r) = w₁.val := by rw [hw₃v, hw₁v]; omega
          rw [e] at h1
          have : vv = w₁ := Fin.ext (by omega)
          simp [this])
      exact hcl v hv

/-- (P1) chain step 1: `kk (s + d - r) = 0`.  `s + d - r ∈ R3` (pattern
`(0,0)`), lags `kk (s - 2r)`, `kk (s - d - 2r)` both `< s`. -/
private theorem kk_sdmr_P1 {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (h1 : d + r ≤ s) (h2 : s < 2 * d) :
    kk (s + d - r) = 0 ∨ kk (s + d - r) = 1 := by
  have hpat : k1xE d r (s + d - r) = 0 ∧ k1yE d r (s + d - r) = 1 :=
    k1pat_R2 (by omega) (by omega)
  have hva : s + d - r + (d + r) < 7 * d + 4 * r := by
    have e : s + d - r + (d + r) = s + 2 * d := by omega
    omega
  have hvb : s + d - r + (2 * d + r) < 7 * d + 4 * r := by
    have e : s + d - r + (2 * d + r) = s + 3 * d := by omega
    omega
  have hloc := local_interior hbits (v := s + d - r) hva hvb
  have eB : lagZ kk (2 * d + r) (s + d - r) = 0 := by
    by_cases h : 2 * d + r ≤ s + d - r
    · have e : s + d - r - (2 * d + r) = s - d - 2 * r := by omega
      simp only [lagZ, if_pos h, e]
      exact hmin (s - d - 2 * r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  have eA : lagZ kk (d + r) (s + d - r) = 0 := by
    by_cases h : d + r ≤ s + d - r
    · have e : s + d - r - (d + r) = s - 2 * r := by omega
      simp only [lagZ, if_pos h, e]
      exact hmin (s - 2 * r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  rw [eB, hpat.1] at hloc
  rw [eA, hpat.2] at hloc
  obtain ⟨hx, -⟩ := hloc
  simp at hx
  omega

/-- (P1) chain step 2: `kk (s + 2d) = 0`.  `s + 2d ∈ R5` (pattern `(1,0)`),
lag pair `(kk (s + d - r), kk (s - r)) = (0, 0)`; both locality options
collapse to `{-1, 0}` — the value `0` is then forced at the *next* position
`z₂ - a = s + 3d + r` (step 3), whose `y`-set excludes `-1`.  So this step
only records `kk (s + 2d) ∈ {-1, 0}`, closed by step 3 below. -/
private theorem kk_s2d_P1 {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hsdmr : kk (s + d - r) = 0 ∨ kk (s + d - r) = 1)
    (h1 : d + r ≤ s) (h2 : s < 2 * d) :
    kk (s + 2 * d) = -1 ∨ kk (s + 2 * d) = 0 := by
  have hpat : k1xE d r (s + 2 * d) = 1 ∧ k1yE d r (s + 2 * d) = 0 :=
    k1pat_R5 (by omega) (by omega) (by omega)
  have hloc := local_interior hbits (v := s + 2 * d) (by omega) (by omega)
  have eB : lagZ kk (2 * d + r) (s + 2 * d) = 0 := by
    by_cases h : 2 * d + r ≤ s + 2 * d
    · have e : s + 2 * d - (2 * d + r) = s - r := by omega
      simp only [lagZ, if_pos h, e]
      exact hmin (s - r) (by omega)
    · exact lagZ_eq_zero_of_lt (by omega)
  have eA : lagZ kk (d + r) (s + 2 * d) = kk (s + d - r) := by
    have e : s + 2 * d - (d + r) = s + d - r := by omega
    simp only [lagZ, if_pos (by omega : d + r ≤ s + 2 * d), e]
  rw [eB, hpat.1] at hloc
  rw [eA, hpat.2] at hloc
  obtain ⟨hx, hy⟩ := hloc
  simp at hx hy
  rcases hsdmr with h0 | h1'
  · omega
  · omega

/-- (P1) chain step 3: `kk (s + 3d + r) = 0`.  `s + 3d + r ∈ R6` (pattern
`(0,1)`), lag pair `(kk (s + 2d), kk (s + d))`; with `kk (s + 2d) ∈ {-1, 0}`
both options at this position force `kk (s+2d) = 0` — wait, this position's
*own* value is what step 4 needs (`z₂ - a = s + 3d + r`); its value is
forced to `0` once `kk (s + 2d) = 0`, and `kk (s + 2d) = -1` gives an empty
intersection at this position, contradiction.  So both values are `0`. -/
private theorem kk_s3dr_P1 {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hs : kk s = 1)
    (hsdmr : kk (s + d - r) = 0 ∨ kk (s + d - r) = 1) (hkksd : kk (s + d) = 0)
    (h1 : d + r ≤ s) (h2 : s < 2 * d) :
    kk (s + 2 * d) = 0 ∧ kk (s + 3 * d + r) = 0 := by
  have hs2d := kk_s2d_P1 hd hr hmr hbits hmin hsdmr h1 h2
  have hpat : k1xE d r (s + 3 * d + r) = 0 ∧ k1yE d r (s + 3 * d + r) = 1 :=
    k1pat_R6 (by omega) (by omega) (by omega)
  have hloc := local_interior hbits (v := s + 3 * d + r) (by omega) (by omega)
  have eB : lagZ kk (2 * d + r) (s + 3 * d + r) = kk (s + d) := by
    have e : s + 3 * d + r - (2 * d + r) = s + d := by omega
    simp only [lagZ, if_pos (by omega : 2 * d + r ≤ s + 3 * d + r), e]
  have eA : lagZ kk (d + r) (s + 3 * d + r) = kk (s + 2 * d) := by
    have e : s + 3 * d + r - (d + r) = s + 2 * d := by omega
    simp only [lagZ, if_pos (by omega : d + r ≤ s + 3 * d + r), e]
  rw [eB, hkksd, hpat.1] at hloc
  rw [eA, hpat.2] at hloc
  obtain ⟨hx, hy⟩ := hloc
  simp at hx hy
  -- The `kk (s + 2d) = -1` branch survives here (`kk (s+3d+r) = 1`) but dies
  -- at `z₁`: `kk z₂ = -kk (s+3d+r) = -1` (truncB), `local_R9` at `z₃` gives
  -- `kk z₁ = kk z₂ = -1`, contradicting the x-bit at `z₁` (`indA ∈ {0,1}`).
  -- KK at `s+3d+r` is forced to `0`: value `1` propagates
  -- (`kk z₂ = -1` by truncB, `kk z₁ = -1` by local_R9 at `z₃`) to an
  -- impossible x-bit at `z₁`.  And `kk (s + 2d) = -1` would force
  -- `kk (s+3d+r) ∈ {2, 1}` at its own position, also impossible.
  have hk3 : kk (s + 3 * d + r) = 0 := by
    by_contra hne
    have hkk3 : kk (s + 3 * d + r) = 1 := by
      rcases hx with hx | hx <;> omega
    have hkksa : kk (s + (d + r)) = 0 := by
      have hpatA : k1xE d r (s + (d + r)) = 0 ∧ k1yE d r (s + (d + r)) = 1 :=
        k1pat_R4 (by omega) (by omega)
      exact kk_sa_of_good hd hbits hmin hs hpatA (by omega)
    have hpatZ₂ : k1yE d r (s + 2 * (2 * d + r)) = 0 :=
      (k1pat_R8 (by omega) (by omega) (by omega)).2
    have htr := local_truncB hbits (v := s + 2 * (2 * d + r)) (by omega) (by omega)
    have eA2 : lagZ kk (d + r) (s + 2 * (2 * d + r)) = kk (s + 3 * d + r) := by
      have e : s + 2 * (2 * d + r) - (d + r) = s + 3 * d + r := by omega
      simp only [lagZ, if_pos (by omega : d + r ≤ s + 2 * (2 * d + r)), e]
    rw [hpatZ₂, eA2, hkk3] at htr
    have hkkZ₂ : kk (s + 2 * (2 * d + r)) = -1 := by omega
    have hR9 := local_R9 hbits (v := s + (d + r) + 2 * (2 * d + r))
      (by omega) (by omega)
    obtain ⟨hlagEq, -⟩ := hR9
    have eA3 : lagZ kk (d + r) (s + (d + r) + 2 * (2 * d + r)) =
        kk (s + 2 * (2 * d + r)) := by
      have e : s + (d + r) + 2 * (2 * d + r) - (d + r) = s + 2 * (2 * d + r) := by omega
      simp only [lagZ, if_pos (by omega : d + r ≤ s + (d + r) + 2 * (2 * d + r)), e]
    have eB3 : lagZ kk (2 * d + r) (s + (d + r) + 2 * (2 * d + r)) =
        kk (s + (d + r) + (2 * d + r)) := by
      have e : s + (d + r) + 2 * (2 * d + r) - (2 * d + r) =
          s + (d + r) + (2 * d + r) := by omega
      simp only [lagZ, if_pos (by omega : 2 * d + r ≤ s + (d + r) + 2 * (2 * d + r)), e]
    rw [eA3, hkkZ₂, eB3] at hlagEq
    obtain ⟨h1z, -⟩ := hbits (s + (d + r) + (2 * d + r)) (by omega)
    have hpatZ₁ : k1xE d r (s + (d + r) + (2 * d + r)) = 0 :=
      (k1pat_R6 (by omega) (by omega) (by omega)).1
    have eB1 : lagZ kk (2 * d + r) (s + (d + r) + (2 * d + r)) = kk (s + (d + r)) := by
      have e : s + (d + r) + (2 * d + r) - (2 * d + r) = s + (d + r) := by omega
      simp only [lagZ, if_pos (by omega : 2 * d + r ≤ s + (d + r) + (2 * d + r)), e]
    rw [eB1, hpatZ₁, hkksa] at h1z
    simp at h1z
    have hle := indA_le_one (E := F) (d + r) (s + (d + r) + (2 * d + r))
    omega
  have hs2d0 : kk (s + 2 * d) = 0 := by
    rcases hs2d with hbad | hgood
    · rw [hbad] at hy
      rcases hy with hy | hy <;> omega
    · exact hgood
  exact ⟨hs2d0, hk3⟩

/-- Least index in `P1 = [a, a+m)` with `kk s = 1`: the 4-cycle
`{s+b, s+a+b, s+2b, s+a+2b}` is closed in `F`, nonempty and proper. -/
theorem good_P1_closed {d r s : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (7 * d + 4 * r)))} {kk : ℕ → ℤ}
    (hbits : IsK1Bits d r F kk) (hmin : ∀ u < s, kk u = 0)
    (hsubF : F ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset)
    (hs : kk s = 1) (h1 : d + r ≤ s) (h2 : s < 2 * d) :
    ∃ S : Finset (Fin (7 * d + 4 * r)), S.Nonempty ∧ (∃ v, v ∉ S) ∧
      ∀ u ∈ S, ∀ v, s(u, v) ∈ F → v ∈ S := by
  -- Cycle vertices by value: `z₀ = s+b`, `z₁ = s+a+b`, `z₂ = s+2b`,
  -- `z₃ = s+a+2b`.  All `< n` from `h1`, `h2`, `hr`, `hmr`.
  set z₀ : Fin (7 * d + 4 * r) := ⟨s + (2 * d + r), by omega⟩ with hz₀
  set z₁ : Fin (7 * d + 4 * r) := ⟨s + (d + r) + (2 * d + r), by omega⟩ with hz₁
  set z₂ : Fin (7 * d + 4 * r) := ⟨s + 2 * (2 * d + r), by omega⟩ with hz₂
  set z₃ : Fin (7 * d + 4 * r) := ⟨s + (d + r) + 2 * (2 * d + r), by omega⟩ with hz₃
  have hz₀v : z₀.val = s + (2 * d + r) := rfl
  have hz₁v : z₁.val = s + (d + r) + (2 * d + r) := rfl
  have hz₂v : z₂.val = s + 2 * (2 * d + r) := rfl
  have hz₃v : z₃.val = s + (d + r) + 2 * (2 * d + r) := rfl
  -- Patterns: `z₀, z₁ ∈ R6`; `z₂ ∈ R8`; `z₃ ∈ R9`.
  have hpat₀ : k1xE d r z₀.val = 0 ∧ k1yE d r z₀.val = 1 := by
    rw [hz₀v]
    exact k1pat_R6 (by omega) (by omega) (by omega)
  have hpat₁ : k1xE d r z₁.val = 0 ∧ k1yE d r z₁.val = 1 := by
    rw [hz₁v]
    exact k1pat_R6 (by omega) (by omega) (by omega)
  have hpat₂ : k1xE d r z₂.val = 1 ∧ k1yE d r z₂.val = 0 := by
    rw [hz₂v]
    exact k1pat_R8 (by omega) (by omega) (by omega)
  have hpat₃ : k1xE d r z₃.val = 0 ∧ k1yE d r z₃.val = 0 := by
    rw [hz₃v]
    exact k1pat_R9 (by omega) (by omega)
  -- Forced defect values.
  obtain ⟨hkksd, hkksb⟩ := kk_sd_sb_P1 hd hr hmr hbits hmin hs h1 h2
  have hsdmr := kk_sdmr_P1 hd hr hmr hbits hmin h1 h2
  obtain ⟨-, hkk3dr⟩ := kk_s3dr_P1 hd hr hmr hbits hmin hs hsdmr hkksd h1 h2
  have hkksa : kk (s + (d + r)) = 0 := by
    have hpat : k1xE d r (s + (d + r)) = 0 ∧ k1yE d r (s + (d + r)) = 1 :=
      k1pat_R4 (by omega) (by omega)
    exact kk_sa_of_good hd hbits hmin hs hpat (by omega)
  -- `kk z₂ = 0` by truncB (`lagZ kk a z₂ = kk (s + 3d + r) = 0`).
  have hkkz₂ : kk z₂.val = 0 := by
    have h := local_truncB hbits (v := z₂.val) (by rw [hz₂v]; omega) (by omega)
    have eA : lagZ kk (d + r) z₂.val = 0 := by
      have e : z₂.val - (d + r) = s + 3 * d + r := by rw [hz₂v]; omega
      simp only [lagZ, if_pos (by rw [hz₂v]; omega : d + r ≤ z₂.val), e]
      exact hkk3dr
    rw [hpat₂.2, eA] at h
    simp at h
    omega
  -- `kk z₁ = kk z₂ = 0`, `kk z₃ = 0` by local_R9 at `z₃`.
  have hR9 := local_R9 hbits (v := z₃.val) (by rw [hz₃v]; omega) (by omega)
  obtain ⟨hlagEq, hkkz₃eq⟩ := hR9
  have eA3 : lagZ kk (d + r) z₃.val = 0 := by
    have e : z₃.val - (d + r) = s + 2 * (2 * d + r) := by rw [hz₃v]; omega
    simp only [lagZ, if_pos (by rw [hz₃v]; omega : d + r ≤ z₃.val), e]
    have : s + 2 * (2 * d + r) = z₂.val := by rw [hz₂v]
    rw [this]
    exact hkkz₂
  have eB3 : lagZ kk (2 * d + r) z₃.val = kk z₁.val := by
    have e : z₃.val - (2 * d + r) = s + (d + r) + (2 * d + r) := by rw [hz₃v]; omega
    simp only [lagZ, if_pos (by rw [hz₃v]; omega : 2 * d + r ≤ z₃.val), e]
    have : s + (d + r) + (2 * d + r) = z₁.val := by rw [hz₁v]
    rw [this]
  have hkkz₃ : kk z₃.val = 0 := by rw [eA3] at hkkz₃eq; simpa using hkkz₃eq
  have hkkz₁ : kk z₁.val = 0 := by
    rw [eA3, eB3] at hlagEq
    omega
  -- Indicator values at the four vertices (bits + lags above).
  have hind₀A : indA F (d + r) z₀.val = 1 := by
    obtain ⟨h1', -⟩ := hbits z₀.val (by omega)
    have eB : lagZ kk (2 * d + r) z₀.val = 1 := by
      have e : z₀.val - (2 * d + r) = s := by rw [hz₀v]; omega
      simp only [lagZ, if_pos (by rw [hz₀v]; omega : 2 * d + r ≤ z₀.val), e]
      exact hs
    have hkk : kk z₀.val = 0 := by rw [hz₀v]; exact hkksb
    rw [eB, hpat₀.1, hkk] at h1'
    simp at h1'
    omega
  have hind₀B : indB F (2 * d + r) z₀.val = 1 := by
    obtain ⟨-, h2'⟩ := hbits z₀.val (by omega)
    have eA : lagZ kk (d + r) z₀.val = 0 := by
      have e : z₀.val - (d + r) = s + d := by rw [hz₀v]; omega
      simp only [lagZ, if_pos (by rw [hz₀v]; omega : d + r ≤ z₀.val), e]
      exact hkksd
    have hkk : kk z₀.val = 0 := by rw [hz₀v]; exact hkksb
    rw [eA, hpat₀.2, hkk] at h2'
    simp at h2'
    omega
  have hind₁A : indA F (d + r) z₁.val = 0 := by
    obtain ⟨h1', -⟩ := hbits z₁.val (by omega)
    have eB : lagZ kk (2 * d + r) z₁.val = 0 := by
      have e : z₁.val - (2 * d + r) = s + (d + r) := by rw [hz₁v]; omega
      simp only [lagZ, if_pos (by rw [hz₁v]; omega : 2 * d + r ≤ z₁.val), e]
      exact hkksa
    rw [eB, hpat₁.1, hkkz₁] at h1'
    simp at h1'
    omega
  have hind₁B : indB F (2 * d + r) z₁.val = 1 := by
    obtain ⟨-, h2'⟩ := hbits z₁.val (by omega)
    have eA : lagZ kk (d + r) z₁.val = 0 := by
      have e : z₁.val - (d + r) = s + (2 * d + r) := by rw [hz₁v]; omega
      simp only [lagZ, if_pos (by rw [hz₁v]; omega : d + r ≤ z₁.val), e]
      exact hkksb
    rw [eA, hpat₁.2, hkkz₁] at h2'
    simp at h2'
    omega
  have hind₂A : indA F (d + r) z₂.val = 1 := by
    obtain ⟨h1', -⟩ := hbits z₂.val (by omega)
    have eB : lagZ kk (2 * d + r) z₂.val = 0 := by
      have e : z₂.val - (2 * d + r) = s + (2 * d + r) := by rw [hz₂v]; omega
      simp only [lagZ, if_pos (by rw [hz₂v]; omega : 2 * d + r ≤ z₂.val), e]
      exact hkksb
    rw [eB, hpat₂.1, hkkz₂] at h1'
    simp at h1'
    omega
  have hind₂B : indB F (2 * d + r) z₂.val = 0 := by
    apply indB_zero_of_ge
    rw [hz₂v]; omega
  have hind₃A : indA F (d + r) z₃.val = 0 := by
    obtain ⟨h1', -⟩ := hbits z₃.val (by omega)
    rw [eB3, hpat₃.1, hkkz₃, hkkz₁] at h1'
    simp at h1'
    omega
  have hind₃B : indB F (2 * d + r) z₃.val = 0 := by
    obtain ⟨-, h2'⟩ := hbits z₃.val (by omega)
    rw [eA3, hpat₃.2, hkkz₃] at h2'
    simp at h2'
    omega
  -- Leaving-edge absences at the two past positions not covered above:
  -- past-a at `z₀` is `indA F a (s + d)` (bits: R3, lags `< s`, `kk = 0`);
  -- past-b at `z₁` is `indB F b (s + a)` (bits: R4, lags `(kk s, 0)`);
  -- past-a at `z₂` is `indA F a (s + 3d + r)` (bits: R6, lags `(0, kk (s+d))`).
  have hind_sda : indA F (d + r) (s + d) = 0 := by
    obtain ⟨h1', -⟩ := hbits (s + d) (by omega)
    have hpat : k1xE d r (s + d) = 0 := (k1pat_R3 (by omega) (by omega)).1
    have eB : lagZ kk (2 * d + r) (s + d) = 0 := by
      by_cases h : 2 * d + r ≤ s + d
      · have e : s + d - (2 * d + r) = s - d - r := by omega
        simp only [lagZ, if_pos h, e]
        exact hmin (s - d - r) (by omega)
      · exact lagZ_eq_zero_of_lt (by omega)
    rw [eB, hpat, hkksd] at h1'
    simp at h1'
    omega
  have hind_sab : indB F (2 * d + r) (s + (d + r)) = 0 := by
    obtain ⟨-, h2'⟩ := hbits (s + (d + r)) (by omega)
    have hpat : k1yE d r (s + (d + r)) = 1 :=
      (k1pat_R4 (by omega) (by omega)).2
    have eA : lagZ kk (d + r) (s + (d + r)) = 1 := by
      have e : s + (d + r) - (d + r) = s := by omega
      simp only [lagZ, if_pos (by omega : d + r ≤ s + (d + r)), e]
      exact hs
    rw [eA, hpat, hkksa] at h2'
    simp at h2'
    omega
  have hind_3dr : indA F (d + r) (s + 3 * d + r) = 0 := by
    obtain ⟨h1', -⟩ := hbits (s + 3 * d + r) (by omega)
    have hpat : k1xE d r (s + 3 * d + r) = 0 :=
      (k1pat_R6 (by omega) (by omega) (by omega)).1
    have eB : lagZ kk (2 * d + r) (s + 3 * d + r) = 0 := by
      have e : s + 3 * d + r - (2 * d + r) = s + d := by omega
      simp only [lagZ, if_pos (by omega : 2 * d + r ≤ s + 3 * d + r), e]
      exact hkksd
    rw [eB, hpat, hkk3dr] at h1'
    simp at h1'
    omega
  have hinds := ind_at_good hbits hmin hs (k1pat_R2 (by omega) (by omega)) (by omega)
  refine ⟨{z₀, z₁, z₂, z₃}, ⟨z₀, by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩, ⟨⟨s, by omega⟩, ?_⟩, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    push_neg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hz₀v] at hv0
      omega
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hz₁v] at hv0
      omega
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hz₂v] at hv0
      omega
    · intro hcontra
      have hv0 := congrArg Fin.val hcontra
      simp only [] at hv0
      rw [hz₃v] at hv0
      omega
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · -- `u = z₀`: fut-a → `z₁`, fut-b → `z₂`; past-a absent (hind_sda),
      -- past-b absent (hinds.2 : indB at s = 0).
      have hcl := closed_at hsubF (u := z₀) (S := {z₀, z₁, z₂, z₃})
        (by
          intro vv hvv he
          have : vv = z₁ := Fin.ext (by rw [hz₀v, hz₁v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indA_one_of_past he hvv
          have e : z₀.val - (d + r) = s + d := by rw [hz₀v]; omega
          rw [e] at h1
          omega)
        (by
          intro vv hvv he
          have : vv = z₂ := Fin.ext (by rw [hz₀v, hz₂v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indB_one_of_past he hvv
          have e : z₀.val - (2 * d + r) = s := by rw [hz₀v]; omega
          rw [e] at h1
          omega)
      exact hcl v hv
    · -- `u = z₁`: fut-a absent (hind₁A), fut-b → `z₃`, past-a → `z₀`
      -- (hind₀A consistent but membership only needs the value identity),
      -- past-b absent (hind_sab).
      have hcl := closed_at hsubF (u := z₁) (S := {z₀, z₁, z₂, z₃})
        (by
          intro vv hvv he
          have h1 := indA_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have : vv = z₀ := Fin.ext (by rw [hz₁v, hz₀v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have : vv = z₃ := Fin.ext (by rw [hz₁v, hz₃v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indB_one_of_past he hvv
          have e : z₁.val - (2 * d + r) = s + (d + r) := by rw [hz₁v]; omega
          rw [e] at h1
          omega)
      exact hcl v hv
    · -- `u = z₂`: fut-a → `z₃`, fut-b absent (hind₂B), past-a absent
      -- (hind_3dr), past-b → `z₀`.
      have hcl := closed_at hsubF (u := z₂) (S := {z₀, z₁, z₂, z₃})
        (by
          intro vv hvv he
          have : vv = z₃ := Fin.ext (by rw [hz₂v, hz₃v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indA_one_of_past he hvv
          have e : z₂.val - (d + r) = s + 3 * d + r := by rw [hz₂v]; omega
          rw [e] at h1
          omega)
        (by
          intro vv hvv he
          have h1 := indB_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have : vv = z₀ := Fin.ext (by rw [hz₂v, hz₀v] at *; omega)
          simp [this])
      exact hcl v hv
    · -- `u = z₃`: fut-a absent (hind₃A), fut-b absent (hind₃B),
      -- past-a → `z₂`, past-b → `z₁`.
      have hcl := closed_at hsubF (u := z₃) (S := {z₀, z₁, z₂, z₃})
        (by
          intro vv hvv he
          have h1 := indA_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have : vv = z₂ := Fin.ext (by rw [hz₃v, hz₂v] at *; omega)
          simp [this])
        (by
          intro vv hvv he
          have h1 := indB_one_of_fut he hvv
          omega)
        (by
          intro vv hvv he
          have : vv = z₁ := Fin.ext (by rw [hz₃v, hz₁v] at *; omega)
          simp [this])
      exact hcl v hv

/-- Indicators determine the edge set: two 2-factors whose `indA`/`indB`
both equal the table have the same edge set.  (Re-stated for two tours —
route B needs "any two tours equal the table, hence equal each other";
the Stubs version with an `E0` witness is the same proof read with
`E1 := F`, `E2 := E0` after forgetting which side carries `kk`.) -/
theorem eq_of_kk_zero {d r : ℕ}
    {F₁ F₂ : Finset (Sym2 (Fin (7 * d + 4 * r)))}
    (hF₁ : ∀ v, indA F₁ (d + r) v = k1xE d r v ∧ indB F₁ (2 * d + r) v = k1yE d r v)
    (hF₂ : ∀ v, indA F₂ (d + r) v = k1xE d r v ∧ indB F₂ (2 * d + r) v = k1yE d r v)
    (hsubF₁ : F₁ ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset)
    (hsubF₂ : F₂ ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset) :
    F₁ = F₂ := by
  -- Both indicators coincide everywhere, hence every edge of one lies in
  -- the other: an edge of `F₁` is an `a`- or `b`-edge from its lower
  -- endpoint, read by `indA_eq_one_iff`/`indB_eq_one_iff` and transported
  -- through the equal indicator values.
  have key : ∀ {G₁ G₂ : Finset (Sym2 (Fin (7 * d + 4 * r)))},
      (∀ v, indA G₁ (d + r) v = indA G₂ (d + r) v ∧
        indB G₁ (2 * d + r) v = indB G₂ (2 * d + r) v) →
      G₁ ⊆ (piGraph (d + r) (2 * d + r) (7 * d + 4 * r)).edgeFinset → G₁ ⊆ G₂ := by
    intro G₁ G₂ hind hsub e he
    obtain ⟨u, w, rfl, hd⟩ := piGraph_diff_of_mem (hsub he)
    rcases hd with hd | hd | hd | hd
    · -- `u + a = w`: `a`-edge from lower endpoint `u`.
      have hmem : s(u, w) ∈ G₂ := by
        have h1 := (hF₁ u.val).1
        have h2 := (hF₂ u.val).1
        have hge : ∀ {G : Finset (Sym2 (Fin (7 * d + 4 * r)))},
            s(u, w) ∈ G → indA G (d + r) u.val = 1 := by
          intro G hG
          rw [indA_eq_one_iff (by
            have := w.isLt
            omega : u.val + (d + r) < 7 * d + 4 * r)]
          have e1 : (⟨u.val, by omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext rfl
          have e2 : (⟨u.val + (d + r), by
              have := w.isLt
              omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext (by simp; omega)
          rw [e1, e2]
          exact hG
        have h3 := hge he
        rw [(hind u.val).1] at h3
        have h4 : indA G₂ (d + r) u.val = 1 := h3
        rw [indA_eq_one_iff (by
          have := w.isLt
          omega : u.val + (d + r) < 7 * d + 4 * r)] at h4
        have e1 : (⟨u.val, by omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext rfl
        have e2 : (⟨u.val + (d + r), by
            have := w.isLt
            omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext (by simp; omega)
        rw [e1, e2] at h4
        exact h4
      exact hmem
    · -- `w + a = u`: `a`-edge from lower endpoint `w`, symmetric.
      have hmem : s(u, w) ∈ G₂ := by
        have hge : ∀ {G : Finset (Sym2 (Fin (7 * d + 4 * r)))},
            s(u, w) ∈ G → indA G (d + r) w.val = 1 := by
          intro G hG
          rw [indA_eq_one_iff (by
            have := u.isLt
            omega : w.val + (d + r) < 7 * d + 4 * r)]
          have e1 : (⟨w.val, by omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext rfl
          have e2 : (⟨w.val + (d + r), by
              have := u.isLt
              omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext (by simp; omega)
          rw [e1, e2, Sym2.eq_swap]
          exact hG
        have h3 := hge he
        rw [(hind w.val).1] at h3
        rw [indA_eq_one_iff (by
          have := u.isLt
          omega : w.val + (d + r) < 7 * d + 4 * r)] at h3
        have e1 : (⟨w.val, by omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext rfl
        have e2 : (⟨w.val + (d + r), by
            have := u.isLt
            omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext (by simp; omega)
        rw [e1, e2] at h3
        rw [Sym2.eq_swap]
        exact h3
      exact hmem
    · -- `u + b = w`: `b`-edge from lower endpoint `u`.
      have hge : ∀ {G : Finset (Sym2 (Fin (7 * d + 4 * r)))},
          s(u, w) ∈ G → indB G (2 * d + r) u.val = 1 := by
        intro G hG
        rw [indB_eq_one_iff (by
          have := w.isLt
          omega : u.val + (2 * d + r) < 7 * d + 4 * r)]
        have e1 : (⟨u.val, by omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext rfl
        have e2 : (⟨u.val + (2 * d + r), by
            have := w.isLt
            omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext (by simp; omega)
        rw [e1, e2]
        exact hG
      have h3 := hge he
      rw [(hind u.val).2] at h3
      rw [indB_eq_one_iff (by
        have := w.isLt
        omega : u.val + (2 * d + r) < 7 * d + 4 * r)] at h3
      have e1 : (⟨u.val, by omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext rfl
      have e2 : (⟨u.val + (2 * d + r), by
          have := w.isLt
          omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext (by simp; omega)
      rw [e1, e2] at h3
      exact h3
    · -- `w + b = u`: `b`-edge from lower endpoint `w`, symmetric.
      have hge : ∀ {G : Finset (Sym2 (Fin (7 * d + 4 * r)))},
          s(u, w) ∈ G → indB G (2 * d + r) w.val = 1 := by
        intro G hG
        rw [indB_eq_one_iff (by
          have := u.isLt
          omega : w.val + (2 * d + r) < 7 * d + 4 * r)]
        have e1 : (⟨w.val, by omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext rfl
        have e2 : (⟨w.val + (2 * d + r), by
            have := u.isLt
            omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext (by simp; omega)
        rw [e1, e2, Sym2.eq_swap]
        exact hG
      have h3 := hge he
      rw [(hind w.val).2] at h3
      rw [indB_eq_one_iff (by
        have := u.isLt
        omega : w.val + (2 * d + r) < 7 * d + 4 * r)] at h3
      have e1 : (⟨w.val, by omega⟩ : Fin (7 * d + 4 * r)) = w := Fin.ext rfl
      have e2 : (⟨w.val + (2 * d + r), by
          have := u.isLt
          omega⟩ : Fin (7 * d + 4 * r)) = u := Fin.ext (by simp; omega)
      rw [e1, e2] at h3
      rw [Sym2.eq_swap]
      exact h3
  have hind : ∀ v, indA F₁ (d + r) v = indA F₂ (d + r) v ∧
      indB F₁ (2 * d + r) v = indB F₂ (2 * d + r) v := by
    intro v
    exact ⟨(hF₁ v).1.trans (hF₂ v).1.symm, (hF₁ v).2.trans (hF₂ v).2.symm⟩
  exact Finset.Subset.antisymm (key hind hsubF₁) (key (fun v => ⟨(hind v).1.symm, (hind v).2.symm⟩) hsubF₂)

end Leaper
