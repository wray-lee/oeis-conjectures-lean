import Proofs.Leaper_Bridge

/-!
# Beluhov Conjecture 3 uniqueness, alpha = 2 (k = 1): definitions and table facts

Definitions from the blueprint stubs (`k1xE`/`k1yE` indicator table of the
explicit tour, lags, defects), parameter conversion, the nine-region pattern
lemmas, and the table degree equation `k1tab_deg` (the pure-arithmetic fact
that the table satisfies the sweep degree equation, replacing the
`exists_k1E0` unpacking step: `defect_eq` will use `k1tab_deg` in place of
`E0`'s degree equation plus its indicator table).
-/

namespace Leaper

open SimpleGraph

/-! ## Indicators, lags, defect -/

/-- The `x`-indicator (`a`-edge `(v, v+a)`) of the explicit tour `E` for `k = 1`,
nine regions in `(d, r)` coordinates: boundaries
`d+r, 2d+r, 2d+2r, 3d+r (=2a+m), 3d+2r (=2a+d), 5d+2r (=T), 5d+3r (=T+r), 6d+3r (=T+a)`. -/
def k1xE (d r v : ℕ) : ℕ :=
  if v < d + r then 1
  else if v < 2 * d + r then 0
  else if v < 2 * d + 2 * r then 0
  else if v < 3 * d + r then 0
  else if v < 3 * d + 2 * r then 1
  else if v < 5 * d + 2 * r then 0
  else if v < 5 * d + 3 * r then 1
  else if v < 6 * d + 3 * r then 1
  else 0

/-- The `y`-indicator (`b`-edge `(v, v+b)`) of the explicit tour `E` for `k = 1`. -/
def k1yE (d r v : ℕ) : ℕ :=
  if v < d + r then 1
  else if v < 2 * d + r then 1
  else if v < 2 * d + 2 * r then 0
  else if v < 3 * d + r then 1
  else if v < 3 * d + 2 * r then 0
  else if v < 5 * d + 2 * r then 1
  else if v < 5 * d + 3 * r then 1
  else if v < 6 * d + 3 * r then 0
  else 0

/-- Lagged value of an integer sequence, `0` below the lag (avoids truncated
subtraction on `ℕ → ℤ` sequences). -/
def lagZ (kk : ℕ → ℤ) (s v : ℕ) : ℤ :=
  if s ≤ v then kk (v - s) else 0

/-- `x`-defect of `F` against the explicit tour table. -/
noncomputable def k1dx (d r : ℕ) (F : Finset (Sym2 (Fin (7 * d + 4 * r)))) (v : ℕ) : ℤ :=
  (indA F (d + r) v : ℤ) - (k1xE d r v : ℤ)

/-- `y`-defect of `F` against the explicit tour table. -/
noncomputable def k1dy (d r : ℕ) (F : Finset (Sym2 (Fin (7 * d + 4 * r)))) (v : ℕ) : ℤ :=
  (indB F (2 * d + r) v : ℤ) - (k1yE d r v : ℤ)

/-- The two `bits` equations for a defect sequence `kk` (paper eq. `bitsk1`). -/
def IsK1Bits (d r : ℕ) (F : Finset (Sym2 (Fin (7 * d + 4 * r)))) (kk : ℕ → ℤ) : Prop :=
  ∀ v < 7 * d + 4 * r,
    ((indA F (d + r) v : ℤ) = (k1xE d r v : ℤ) + lagZ kk (2 * d + r) v + kk v) ∧
    ((indB F (2 * d + r) v : ℤ) = (k1yE d r v : ℤ) - lagZ kk (d + r) v - kk v)

/-! ## Parameters: `(a, b) <-> (d, r)` at `alpha = 2` -/

theorem k1_param_eq {a b : ℕ} (hab : a < b) (hb2 : b < 2 * a)
    (hk1 : b / (b - a) = 2) :
    a = (b - a) + a % (b - a) ∧ b = 2 * (b - a) + a % (b - a) ∧
      2 * (b / (b - a)) * b - (b - a) = 7 * (b - a) + 4 * (a % (b - a)) := by
  have hda : 0 < b - a := by omega
  have hmod : a % (b - a) < b - a := Nat.mod_lt _ hda
  have hmod2 : b % (b - a) = a % (b - a) := by
    have e : b = a + (b - a) := by omega
    have h := congrArg (fun x => x % (b - a)) e
    rw [Nat.add_mod_right] at h
    exact h
  have h1 : b = (b - a) * (b / (b - a)) + b % (b - a) :=
    (Nat.div_add_mod b (b - a)).symm
  have hdiv : a / (b - a) = 1 := by
    apply Nat.le_antisymm
    · have hlt : a / (b - a) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hda]
        have h1' : b = (b - a) * 2 + (a % (b - a)) := by
          rw [hk1, hmod2] at h1
          omega
        omega
      exact Nat.lt_succ_iff.mp hlt
    · rw [Nat.le_div_iff_mul_le hda]
      omega
  have h2 : a = (b - a) + a % (b - a) := by
    have := Nat.div_add_mod a (b - a)
    rw [hdiv] at this
    omega
  refine ⟨h2, ?_, ?_⟩
  · omega
  · rw [hk1]
    omega

/-! ## Out-of-range indicators and lags -/

/-- Indicator guards: out-of-range future indicators vanish.  (No equivalent
lemma in `Leaper_Bridge`; the `dif_neg` expansion there is used inline only.
Name kept from Stubs.) -/
theorem indA_zero_of_ge {n : ℕ} {E : Finset (Sym2 (Fin n))} {a v : ℕ}
    (h : ¬ v + a < n) : indA E a v = 0 := by
  simp only [indA, h, ↓reduceDIte]

theorem indB_zero_of_ge {n : ℕ} {E : Finset (Sym2 (Fin n))} {b v : ℕ}
    (h : ¬ v + b < n) : indB E b v = 0 := by
  simp only [indB, h, ↓reduceDIte]

theorem lagZ_eq_zero_of_lt {kk : ℕ → ℤ} {s v : ℕ} (h : v < s) :
    lagZ kk s v = 0 := by
  simp only [lagZ, if_neg (by omega : ¬ s ≤ v)]

theorem lagZ_eq_zero_of_min {kk : ℕ → ℤ} {s t v : ℕ}
    (hmin : ∀ u < s, kk u = 0) (h1 : t ≤ v) (h2 : v - t < s) :
    lagZ kk t v = 0 := by
  simp only [lagZ, if_pos h1]
  exact hmin _ h2

/-! ## The nine regions -/

theorem k1pat_R1 {d r v : ℕ} (h : v < d + r) :
    k1xE d r v = 1 ∧ k1yE d r v = 1 := by
  constructor <;> simp only [k1xE, k1yE, if_pos h]

theorem k1pat_R2 {d r v : ℕ} (h1 : d + r ≤ v) (h2 : v < 2 * d + r) :
    k1xE d r v = 0 ∧ k1yE d r v = 1 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r), if_pos h2]

theorem k1pat_R3 {d r v : ℕ} (h1 : 2 * d + r ≤ v) (h2 : v < 2 * d + 2 * r) :
    k1xE d r v = 0 ∧ k1yE d r v = 0 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r), if_pos h2]

theorem k1pat_R4 {d r v : ℕ} (h1 : 2 * d + 2 * r ≤ v) (h2 : v < 3 * d + r) :
    k1xE d r v = 0 ∧ k1yE d r v = 1 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r),
      if_neg (by omega : ¬ v < 2 * d + 2 * r), if_pos h2]

theorem k1pat_R5 {d r v : ℕ} (hrd : r ≤ d) (h1 : 3 * d + r ≤ v) (h2 : v < 3 * d + 2 * r) :
    k1xE d r v = 1 ∧ k1yE d r v = 0 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r),
      if_neg (by omega : ¬ v < 2 * d + 2 * r),
      if_neg (by omega : ¬ v < 3 * d + r), if_pos h2]

theorem k1pat_R6 {d r v : ℕ} (hrd : r ≤ d) (h1 : 3 * d + 2 * r ≤ v) (h2 : v < 5 * d + 2 * r) :
    k1xE d r v = 0 ∧ k1yE d r v = 1 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r),
      if_neg (by omega : ¬ v < 2 * d + 2 * r),
      if_neg (by omega : ¬ v < 3 * d + r),
      if_neg (by omega : ¬ v < 3 * d + 2 * r), if_pos h2]

theorem k1pat_R7 {d r v : ℕ} (hrd : r ≤ d) (h1 : 5 * d + 2 * r ≤ v) (h2 : v < 5 * d + 3 * r) :
    k1xE d r v = 1 ∧ k1yE d r v = 1 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r),
      if_neg (by omega : ¬ v < 2 * d + 2 * r),
      if_neg (by omega : ¬ v < 3 * d + r),
      if_neg (by omega : ¬ v < 3 * d + 2 * r),
      if_neg (by omega : ¬ v < 5 * d + 2 * r), if_pos h2]

theorem k1pat_R8 {d r v : ℕ} (hrd : r ≤ d) (h1 : 5 * d + 3 * r ≤ v) (h2 : v < 6 * d + 3 * r) :
    k1xE d r v = 1 ∧ k1yE d r v = 0 := by
  constructor <;>
    simp only [k1xE, k1yE, if_neg (by omega : ¬ v < d + r),
      if_neg (by omega : ¬ v < 2 * d + r),
      if_neg (by omega : ¬ v < 2 * d + 2 * r),
      if_neg (by omega : ¬ v < 3 * d + r),
      if_neg (by omega : ¬ v < 3 * d + 2 * r),
      if_neg (by omega : ¬ v < 5 * d + 2 * r),
      if_neg (by omega : ¬ v < 5 * d + 3 * r), if_pos h2]

theorem k1pat_R9 {d r v : ℕ} (h1 : 6 * d + 3 * r ≤ v) (h2 : v < 7 * d + 4 * r) :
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

/-! ## Table degree equation -/

/-- Pure-arithmetic table degree equation: at every `v < n` the table's
past-a + past-b + fut-a + fut-b equals 2 (out-of-range terms are 0).  This
replaces the degree equation of the explicit tour `E0` (plus `hE0tab`) in
`defect_eq`: the sweep for `F` minus this equation gives the defect equation
directly, with no unpacking of `exists_tour_conj3`'s tour.  Proof: on each of
the 14 intervals cut out by `v`, `v - (d+r)`, `v - (2d+r)` against the nine
row boundaries, `k1pat_R*` fixes all four values and `omega` finishes. -/
theorem k1tab_deg {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (hv : v < 7 * d + 4 * r) :
    (if d + r ≤ v then k1xE d r (v - (d + r)) else 0) +
      (if 2 * d + r ≤ v then k1yE d r (v - (2 * d + r)) else 0) +
      k1xE d r v + k1yE d r v = 2 := by
  -- The 14 intervals (v-row split by where v-(d+r) and v-(2d+r) land).
  rcases (by omega : v < d + r ∨ d + r ≤ v ∧ v < 2 * d + r ∨
      2 * d + r ≤ v ∧ v < 2 * d + 2 * r ∨ 2 * d + 2 * r ≤ v ∧ v < 3 * d + r ∨
      3 * d + r ≤ v ∧ v < 3 * d + 2 * r ∨ 3 * d + 2 * r ≤ v ∧ v < 5 * d + 2 * r ∨
      5 * d + 2 * r ≤ v ∧ v < 5 * d + 3 * r ∨
      5 * d + 3 * r ≤ v ∧ v < 6 * d + 3 * r ∨ 6 * d + 3 * r ≤ v) with
    hvh1 | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ |
    ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | ⟨hvh1, hvh2⟩ | hvh1
  · -- R1: both past terms absent, fut = 1 + 1.
    obtain ⟨hx, hy⟩ := k1pat_R1 hvh1
    rw [if_neg (by omega : ¬ d + r ≤ v), if_neg (by omega : ¬ 2 * d + r ≤ v), hx, hy]
  · -- R2: past-a is R1 (x=1), fut = 0 + 1.
    obtain ⟨hxR, hyR⟩ := k1pat_R1 (show v - (d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R2 hvh1 hvh2
    rw [if_pos hvh1, hxR] at *
    have e1 : (if 2 * d + r ≤ v then k1yE d r (v - (2 * d + r)) else 0) = 0 :=
      if_neg (by omega)
    rw [e1, hx, hy]
  · -- R3: past-a is R1 (x=1), past-b is R1 (y=1), fut = 0 + 0.
    obtain ⟨hxA, _⟩ := k1pat_R1 (show v - (d + r) < d + r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R1 (show v - (2 * d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R3 hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R4: past-a is R2 (x=0), past-b is R1 (y=1), fut = 0 + 1.
    obtain ⟨hxA, _⟩ := k1pat_R2 (show d + r ≤ v - (d + r) by omega)
      (show v - (d + r) < 2 * d + r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R1 (show v - (2 * d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R4 hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R5: past-a is R2 (x=0), past-b is R1 (y=1), fut = 1 + 0.
    obtain ⟨hxA, _⟩ := k1pat_R2 (show d + r ≤ v - (d + r) by omega)
      (show v - (d + r) < 2 * d + r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R1 (show v - (2 * d + r) < d + r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R5 (by omega) hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R6: split by past-a rows {R3, R4, R5, R6}: [3d+2r,3d+3r), [3d+3r,4d+2r),
    -- [4d+2r,4d+3r), [4d+3r,5d+2r); past-b rows {R2, R2, R3, R4} follow by omega.
    rcases (by omega : v < 3 * d + 3 * r ∨ 3 * d + 3 * r ≤ v ∧ v < 4 * d + 2 * r ∨
        4 * d + 2 * r ≤ v ∧ v < 4 * d + 3 * r ∨
        4 * d + 3 * r ≤ v ∧ v < 5 * d + 2 * r ∨ 5 * d + 2 * r ≤ v) with
      hv61 | ⟨hv61, hv62⟩ | ⟨hv61, hv62⟩ | ⟨hv61, hv62⟩ | hv61
    · obtain ⟨hxA, _⟩ := k1pat_R3 (show 2 * d + r ≤ v - (d + r) by omega)
        (show v - (d + r) < 2 * d + 2 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R2 (show d + r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 2 * d + r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R4 (show 2 * d + 2 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 3 * d + r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R2 (show d + r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 2 * d + r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R5 (by omega) (show 3 * d + r ≤ v - (d + r) by omega)
        (show v - (d + r) < 3 * d + 2 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R3 (show 2 * d + r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 2 * d + 2 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 5 * d + 2 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R4 (show 2 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 3 * d + r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R6 (by omega) hvh1 (by omega)
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · -- R7 (v ≥ 5d+2r already excluded by outer R6 upper bound): derive from
      -- hvh1 : 3d+2r ≤ v ∧ hvh2 : v < 5d+2r contradictory with hv61.
      omega
  · -- R7: past-a is R6 (x=0), past-b is R5 (y=0), fut = 1 + 1.
    obtain ⟨hxA, _⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (d + r) by omega)
      (show v - (d + r) < 5 * d + 2 * r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R5 (by omega) (show 3 * d + r ≤ v - (2 * d + r) by omega)
      (show v - (2 * d + r) < 3 * d + 2 * r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R7 (by omega) hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R8: past-a is R6 (x=0), past-b is R6 (y=1), fut = 1 + 0.
    obtain ⟨hxA, _⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (d + r) by omega)
      (show v - (d + r) < 5 * d + 2 * r by omega)
    obtain ⟨_, hyB⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (2 * d + r) by omega)
      (show v - (2 * d + r) < 5 * d + 2 * r by omega)
    obtain ⟨hx, hy⟩ := k1pat_R8 (by omega) hvh1 hvh2
    rw [if_pos (by omega : d + r ≤ v), hxA,
      if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
  · -- R9: split by past-a rows {R7, R8} and past-b rows {R6, R7}:
    -- [6d+3r,6d+4r): w=R7,u=R6; [6d+4r,7d+3r): w=R8,u=R6; [7d+3r,7d+4r): w=R8,u=R7.
    rcases (by omega : v < 6 * d + 4 * r ∨ 6 * d + 4 * r ≤ v ∧ v < 7 * d + 3 * r ∨
        7 * d + 3 * r ≤ v ∧ v < 7 * d + 4 * r ∨ 7 * d + 4 * r ≤ v) with
      hv91 | ⟨hv91, hv92⟩ | ⟨hv91, hv92⟩ | hv91
    · obtain ⟨hxA, _⟩ := k1pat_R7 (by omega) (show 5 * d + 2 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 5 * d + 3 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 5 * d + 2 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R9 (by omega) hv
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R8 (by omega) (show 5 * d + 3 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 6 * d + 3 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R6 (by omega) (show 3 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 5 * d + 2 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R9 (by omega) hv
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · obtain ⟨hxA, _⟩ := k1pat_R8 (by omega) (show 5 * d + 3 * r ≤ v - (d + r) by omega)
        (show v - (d + r) < 6 * d + 3 * r by omega)
      obtain ⟨_, hyB⟩ := k1pat_R7 (by omega) (show 5 * d + 2 * r ≤ v - (2 * d + r) by omega)
        (show v - (2 * d + r) < 5 * d + 3 * r by omega)
      obtain ⟨hx, hy⟩ := k1pat_R9 (by omega) hv
      rw [if_pos (by omega : d + r ≤ v), hxA,
        if_pos (by omega : 2 * d + r ≤ v), hyB, hx, hy]
    · omega

end Leaper
