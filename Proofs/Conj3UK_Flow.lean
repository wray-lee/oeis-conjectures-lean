import Proofs.Conj3UK_Tail

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: flow step lemmas and chaining

Table-independent part of the dual flow argument:

* move tags `KMove` (`Am`, `Ap`, `Bm`, `Bp`), successor rows `knext`, row weights `kwt`
  (from `kxE`, `kyE`, zero on the truncated tail rows);
* `kstep_Am`, `kstep_Ap`, `kstep_Bm`, `kstep_Bp`: each move is one `bits` inequality
  `c * kk w <= wt + (-c) * kk far` (`kk far := 0` when `far < 0`) for `IsKBits` solutions;
* `kflow_bound_of_move`: generic chaining by strong induction on a ranking `rho`, giving
  `c * kk w <= B w c` for any bound function `B` dominating `wt + B (next)`;
* `kflow_G5`: the G5 corollary (off cells `kk = 0`, on cells `kk ∈ {0, eps t}`).
-/

namespace Leaper

open SimpleGraph

/-! ## Move tags, successor rows, row weights -/

/-- Flow move tags: `Am`/`Ap` use the `x`-equation (lag `b`), `Bm`/`Bp` the `y`-equation
(lag `a`); `m` = minus, `p` = plus. -/
inductive KMove : Type
  | Am
  | Ap
  | Bm
  | Bp
  deriving DecidableEq

/-- Weight of an `x`-equation move at row `u` with sign `c`; `0` on the truncated tail
`u >= n - a`. -/
def kwtX (k d r : ℕ) (c : ℤ) (u : ℕ) : ℤ :=
  if 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤ u then 0
  else if c = 1 then 1 - (kxE k d r u : ℤ) else (kxE k d r u : ℤ)

/-- Weight of a `y`-equation move at row `u` with sign `c`; `0` on the truncated tail
`u >= n - b`. -/
def kwtY (k d r : ℕ) (c : ℤ) (u : ℕ) : ℤ :=
  if 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ u then 0
  else if c = 1 then (kyE k d r u : ℤ) else 1 - (kyE k d r u : ℤ)

/-- Weight of the move `m` taken at state `(w, c)`. -/
def kwt (k d r : ℕ) (c : ℤ) (m : KMove) (w : ℕ) : ℤ :=
  match m with
  | KMove.Am => kwtX k d r c w
  | KMove.Ap => kwtX k d r c (w + (2 * k * d + r))
  | KMove.Bm => kwtY k d r c w
  | KMove.Bp => kwtY k d r c (w + ((2 * k - 1) * d + r))

/-- Successor row of the move `m` from state row `w` (as an integer; `< 0` is an exit). -/
def knext (k d r : ℕ) (m : KMove) (w : ℕ) : ℤ :=
  match m with
  | KMove.Am => (w : ℤ) - (2 * k * d + r)
  | KMove.Ap => (w : ℤ) + (2 * k * d + r)
  | KMove.Bm => (w : ℤ) - ((2 * k - 1) * d + r)
  | KMove.Bp => (w : ℤ) + ((2 * k - 1) * d + r)

/-- Value of `kk` at an integer row (exit rows `< 0` carry `0`). -/
def kstepVal (kk : ℕ → ℤ) (far : ℤ) : ℤ :=
  if 0 ≤ far then kk far.toNat else 0

/-- Legality of a move at row `w`: up-steps must land below `n`. -/
def KLegal (k d r : ℕ) (w : ℕ) : KMove → Prop
  | KMove.Am => True
  | KMove.Ap => w + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d
  | KMove.Bm => True
  | KMove.Bp => w + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d

/-! ## Row weight evaluation by sign -/

theorem kwtX_one (k d r u : ℕ) :
    kwtX k d r 1 u =
      if 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤ u then 0
      else 1 - (kxE k d r u : ℤ) := by
  unfold kwtX
  rw [if_pos rfl]

theorem kwtX_neg (k d r u : ℕ) :
    kwtX k d r (-1) u =
      if 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤ u then 0
      else (kxE k d r u : ℤ) := by
  unfold kwtX
  rw [if_neg (by norm_num : ¬ ((-1 : ℤ) = 1))]

theorem kwtY_one (k d r u : ℕ) :
    kwtY k d r 1 u =
      if 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ u then 0
      else (kyE k d r u : ℤ) := by
  unfold kwtY
  rw [if_pos rfl]

theorem kwtY_neg (k d r u : ℕ) :
    kwtY k d r (-1) u =
      if 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ u then 0
      else 1 - (kyE k d r u : ℤ) := by
  unfold kwtY
  rw [if_neg (by norm_num : ¬ ((-1 : ℤ) = 1))]

/-! ## `kstepVal` helpers -/

/-- `kstepVal kk u = kk u.toNat` for `0 ≤ u`. -/
theorem kstepVal_of_nonneg {kk : ℕ → ℤ} {u : ℤ} (h : 0 ≤ u) : kstepVal kk u = kk u.toNat := by
  unfold kstepVal
  rw [if_pos h]

/-- `kstepVal` is `0` at negative rows. -/
theorem kstepVal_of_neg {kk : ℕ → ℤ} {u : ℤ} (h : u < 0) : kstepVal kk u = 0 := by
  unfold kstepVal
  rw [if_neg (show ¬ (0 ≤ u) from by omega)]

/-! ## Row inequalities from the two `bits` equations -/

/-- `x`-row inequality at row `u < n`: one `x`-equation step, valid for both signs. -/
theorem krow_x {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {u : ℕ} (hu : u < 4 * k * (2 * k * d + r) - d)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk u ≤ kwtX k d r c u + (-c) * lagZK kk (2 * k * d + r) u := by
  have hk1 : 1 ≤ k := by omega
  by_cases hle : 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤ u
  · obtain ⟨hx, -⟩ := hbits u hu
    have hA0 : indA F ((2 * k - 1) * d + r) u = 0 := kindA_zero_of_ge (by omega)
    have hxE0 : kxE k d r u = 0 := ktail_kxE_zero hk1 hd hr hmr hle hu
    rw [hA0, hxE0] at hx
    simp only [Nat.cast_zero] at hx
    rcases hc with rfl | rfl
    · rw [kwtX_one, if_pos hle, one_mul, neg_one_mul]
      omega
    · rw [kwtX_neg, if_pos hle, neg_one_mul, neg_neg]
      omega
  · obtain ⟨hx, -⟩ := hbits u hu
    have hle1 : (indA F ((2 * k - 1) * d + r) u : ℤ) ≤ 1 := by
      exact_mod_cast indA_le_one (E := F) ((2 * k - 1) * d + r) u
    have hge0 : (0 : ℤ) ≤ (indA F ((2 * k - 1) * d + r) u : ℤ) := by
      exact_mod_cast Nat.zero_le _
    have hX1 : (kxE k d r u : ℤ) ≤ 1 := by exact_mod_cast kxE_le_one k d r u
    have hX0 : (0 : ℤ) ≤ (kxE k d r u : ℤ) := by exact_mod_cast Nat.zero_le _
    rcases hc with rfl | rfl
    · rw [kwtX_one, if_neg hle, one_mul, neg_one_mul]
      omega
    · rw [kwtX_neg, if_neg hle, neg_one_mul, neg_neg]
      omega

/-- `y`-row inequality at row `u < n`: one `y`-equation step, valid for both signs. -/
theorem krow_y {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {u : ℕ} (hu : u < 4 * k * (2 * k * d + r) - d)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk u ≤ kwtY k d r c u + (-c) * lagZK kk ((2 * k - 1) * d + r) u := by
  have hk1 : 1 ≤ k := by omega
  by_cases hle : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ u
  · obtain ⟨-, hy⟩ := hbits u hu
    have hB0 : indB F (2 * k * d + r) u = 0 := kindB_zero_of_ge (by omega)
    have hyE0 : kyE k d r u = 0 := ktail_kyE_zero hk hd hr hmr hle hu
    rw [hB0, hyE0] at hy
    simp only [Nat.cast_zero] at hy
    rcases hc with rfl | rfl
    · rw [kwtY_one, if_pos hle, one_mul, neg_one_mul]
      omega
    · rw [kwtY_neg, if_pos hle, neg_one_mul, neg_neg]
      omega
  · obtain ⟨-, hy⟩ := hbits u hu
    have hle1 : (indB F (2 * k * d + r) u : ℤ) ≤ 1 := by
      exact_mod_cast indB_le_one (E := F) (2 * k * d + r) u
    have hge0 : (0 : ℤ) ≤ (indB F (2 * k * d + r) u : ℤ) := by
      exact_mod_cast Nat.zero_le _
    have hY1 : (kyE k d r u : ℤ) ≤ 1 := by exact_mod_cast kyE_le_one k d r u
    have hY0 : (0 : ℤ) ≤ (kyE k d r u : ℤ) := by exact_mod_cast Nat.zero_le _
    rcases hc with rfl | rfl
    · rw [kwtY_one, if_neg hle, one_mul, neg_one_mul]
      omega
    · rw [kwtY_neg, if_neg hle, neg_one_mul, neg_neg]
      omega

/-! ## `lagZK` and `kstepVal` agreement with `knext` -/

theorem kstepVal_sub {kk : ℕ → ℤ} {s w : ℕ} :
    kstepVal kk ((w : ℤ) - s) = lagZK kk s w := by
  by_cases h : s ≤ w
  · have h0 : (0 : ℤ) ≤ (w : ℤ) - s := by omega
    rw [kstepVal_of_nonneg h0]
    unfold lagZK
    rw [if_pos h]
    have h1 : ((w : ℤ) - s).toNat = w - s := by omega
    rw [h1]
  · have hneg : (w : ℤ) - s < 0 := by omega
    rw [kstepVal_of_neg hneg]
    unfold lagZK
    rw [if_neg h]

theorem kstepVal_natCast {kk : ℕ → ℤ} (u : ℕ) : kstepVal kk (u : ℤ) = kk u := by
  unfold kstepVal
  rw [if_pos (Int.natCast_nonneg u), Int.toNat_natCast]

theorem knext_Ap_eq (k d r w : ℕ) :
    knext k d r KMove.Ap w = ((w + (2 * k * d + r) : ℕ) : ℤ) := by
  simp only [knext]
  push_cast
  omega

theorem knat_cast_pred {k : ℕ} (hk : 1 ≤ k) : (((2 * k - 1 : ℕ) : ℤ)) = 2 * (k : ℤ) - 1 :=
  k_cast_n2a hk

theorem knext_Bp_eq {k d r w : ℕ} (hk : 1 ≤ k) :
    knext k d r KMove.Bp w = ((w + ((2 * k - 1) * d + r) : ℕ) : ℤ) := by
  simp only [knext]
  push_cast
  rw [knat_cast_pred hk]

theorem kstepVal_knext_Am {kk : ℕ → ℤ} (k d r w : ℕ) :
    kstepVal kk (knext k d r KMove.Am w) = lagZK kk (2 * k * d + r) w := by
  simp only [knext]
  exact kstepVal_sub

theorem kstepVal_knext_Bm {kk : ℕ → ℤ} {k d r w : ℕ} (hk : 1 ≤ k) :
    kstepVal kk (knext k d r KMove.Bm w) = lagZK kk ((2 * k - 1) * d + r) w := by
  simp only [knext]
  have h : ((w : ℤ) - ((2 * (k : ℤ) - 1) * (d : ℤ) + (r : ℤ))) =
      ((w : ℤ) - (((2 * k - 1 : ℕ) * d + r : ℕ) : ℤ)) := by
    push_cast
    rw [knat_cast_pred hk]
  rw [h, kstepVal_sub]

theorem kstepVal_knext_Ap {kk : ℕ → ℤ} (k d r w : ℕ) :
    kstepVal kk (knext k d r KMove.Ap w) = kk (w + (2 * k * d + r)) := by
  rw [knext_Ap_eq, kstepVal_natCast]

theorem kstepVal_knext_Bp {kk : ℕ → ℤ} {k d r w : ℕ} (hk : 1 ≤ k) :
    kstepVal kk (knext k d r KMove.Bp w) = kk (w + ((2 * k - 1) * d + r)) := by
  rw [knext_Bp_eq hk, kstepVal_natCast]

/-! ## Move step lemmas -/

/-- `Am` move (row `w`, `x`-equation, lag `b`):
`c * kk w <= wt + (-c) * kk (w - b)` (`kk := 0` at exit rows). -/
theorem kstep_Am {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ} (hw : w < 4 * k * (2 * k * d + r) - d)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk w ≤ kwt k d r c KMove.Am w + (-c) * kstepVal kk (knext k d r KMove.Am w) := by
  change c * kk w ≤ kwtX k d r c w + (-c) * kstepVal kk (knext k d r KMove.Am w)
  rw [kstepVal_knext_Am]
  exact krow_x hk hd hr hmr hbits hw hc

/-- `Ap` move (row `w + b`, `x`-equation, lag `b`; needs `w + b < n`). -/
theorem kstep_Ap {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ} (hw : w < 4 * k * (2 * k * d + r) - d)
    (hwb : w + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk w ≤ kwt k d r c KMove.Ap w + (-c) * kstepVal kk (knext k d r KMove.Ap w) := by
  change c * kk w ≤ kwtX k d r c (w + (2 * k * d + r)) +
    (-c) * kstepVal kk (knext k d r KMove.Ap w)
  rw [kstepVal_knext_Ap]
  have hrow := krow_x hk hd hr hmr hbits hwb hc
  have hlag : lagZK kk (2 * k * d + r) (w + (2 * k * d + r)) = kk w := by
    unfold lagZK
    rw [if_pos (by omega : 2 * k * d + r ≤ w + (2 * k * d + r))]
    congr 1
    omega
  rw [hlag] at hrow
  rcases hc with rfl | rfl <;> omega

/-- `Bm` move (row `w`, `y`-equation, lag `a`):
`c * kk w <= wt + (-c) * kk (w - a)` (`kk := 0` at exit rows). -/
theorem kstep_Bm {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ} (hw : w < 4 * k * (2 * k * d + r) - d)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk w ≤ kwt k d r c KMove.Bm w + (-c) * kstepVal kk (knext k d r KMove.Bm w) := by
  change c * kk w ≤ kwtY k d r c w + (-c) * kstepVal kk (knext k d r KMove.Bm w)
  rw [kstepVal_knext_Bm (by omega : 1 ≤ k)]
  exact krow_y hk hd hr hmr hbits hw hc

/-- `Bp` move (row `w + a`, `y`-equation, lag `a`; needs `w + a < n`). -/
theorem kstep_Bp {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ} (hw : w < 4 * k * (2 * k * d + r) - d)
    (hwa : w + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk w ≤ kwt k d r c KMove.Bp w + (-c) * kstepVal kk (knext k d r KMove.Bp w) := by
  change c * kk w ≤ kwtY k d r c (w + ((2 * k - 1) * d + r)) +
    (-c) * kstepVal kk (knext k d r KMove.Bp w)
  rw [kstepVal_knext_Bp (by omega : 1 ≤ k)]
  have hrow := krow_y hk hd hr hmr hbits hwa hc
  have hlag : lagZK kk ((2 * k - 1) * d + r) (w + ((2 * k - 1) * d + r)) = kk w := by
    unfold lagZK
    rw [if_pos (by omega : (2 * k - 1) * d + r ≤ w + ((2 * k - 1) * d + r))]
    congr 1
    omega
  rw [hlag] at hrow
  rcases hc with rfl | rfl <;> omega

/-- Unified move step: any legal move from `w < n` satisfies
`c * kk w <= kwt + (-c) * kstepVal (knext)`. -/
theorem kstep_move {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ} (hw : w < 4 * k * (2 * k * d + r) - d)
    {m : KMove} (hleg : KLegal k d r w m) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    c * kk w ≤ kwt k d r c m w + (-c) * kstepVal kk (knext k d r m w) := by
  cases m with
  | Am => exact kstep_Am hk hd hr hmr hbits hw hc
  | Ap => exact kstep_Ap hk hd hr hmr hbits hw hleg hc
  | Bm => exact kstep_Bm hk hd hr hmr hbits hw hc
  | Bp => exact kstep_Bp hk hd hr hmr hbits hw hleg hc

/-! ## Generic chaining by a ranking -/

/-- Generic chaining theorem (strong induction on `rho`).  Given a move choice
`mv : ℕ → ℤ → KMove`, a ranking `rho : ℕ → ℤ → ℕ` and a bound function
`B : ℕ → ℤ → ℤ` (interpreted as `0` at exit rows `far < 0`), if for every `w < n` and
`c ∈ {1, -1}`:
* the chosen move is legal,
* its successor row `far` is either an exit (`far < 0`) or `far < n` with
  `rho far.toNat (-c) < rho w c`, and
* `wt + B far (-c) ≤ B w c` (with `B far (-c) := 0` at exits),
then `c * kk w ≤ B w c`.  (Iterated, this is `c * kk w ≤` sum of weights along the chain.) -/
theorem kflow_bound_of_rank {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk)
    (mv : ℕ → ℤ → KMove) (rho : ℕ → ℤ → ℕ) (B : ℕ → ℤ → ℤ)
    (hleg : ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      KLegal k d r w (mv w c))
    (hrho : ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      knext k d r (mv w c) w < 0 ∨
        (knext k d r (mv w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ) ∧
          rho (knext k d r (mv w c) w).toNat (-c) < rho w c))
    (hB : ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      kwt k d r c (mv w c) w +
        kstepVal (fun u => B u (-c)) (knext k d r (mv w c) w) ≤ B w c) :
    ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 → c * kk w ≤ B w c := by
  have aux : ∀ R : ℕ, ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      rho w c < R → c * kk w ≤ B w c := by
    intro R
    induction R using Nat.strong_induction_on with
    | _ R ih =>
      intro w hw c hc hlt
      have hstep := kstep_move hk hd hr hmr hbits hw (hleg w hw c hc) hc
      have hBc := hB w hw c hc
      by_cases hneg : knext k d r (mv w c) w < 0
      · have hkz : kstepVal kk (knext k d r (mv w c) w) = 0 := kstepVal_of_neg hneg
        have hBz : kstepVal (fun u => B u (-c)) (knext k d r (mv w c) w) = 0 :=
          kstepVal_of_neg hneg
        rw [hkz, mul_zero, add_zero] at hstep
        rw [hBz, add_zero] at hBc
        rcases hc with rfl | rfl
        · exact hstep.trans hBc
        · exact hstep.trans hBc
      · have h0 : 0 ≤ knext k d r (mv w c) w := by omega
        rcases hrho w hw c hc with hneg' | ⟨hfar, hlt'⟩
        · exact absurd hneg' hneg
        set f := (knext k d r (mv w c) w).toNat with hf
        have hcast : ((f : ℕ) : ℤ) = knext k d r (mv w c) w := by
          rw [hf]
          exact Int.toNat_of_nonneg h0
        have hnatZ : (f : ℤ) < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ) := by
          rw [hcast]; exact hfar
        have hnat : f < 4 * k * (2 * k * d + r) - d := by exact_mod_cast hnatZ
        have hkv : kstepVal kk (knext k d r (mv w c) w) = kk f :=
          kstepVal_of_nonneg h0
        have hBv : kstepVal (fun u => B u (-c)) (knext k d r (mv w c) w) =
            B f (-c) := kstepVal_of_nonneg h0
        rw [hkv] at hstep
        rw [hBv] at hBc
        have hc' : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> simp
        have hih := ih (rho w c) hlt f hnat (-c) hc' hlt'
        exact hstep.trans ((add_le_add (le_refl _) hih).trans hBc)
  intro w hw c hc
  exact aux (rho w c + 1) w hw c hc (by omega)

/-! ## Cells -/

/-- `A`-cell predicate: `w = A(t,j,l) = kcellA k d r t j l` with `1 ≤ t ≤ 2k-1`, `j < t`,
`l < d - r`. -/
def KIsCellA (k d r w : ℕ) : Prop :=
  ∃ t j l, 1 ≤ t ∧ t ≤ 2 * k - 1 ∧ j < t ∧ l < d - r ∧ w = kcellA k d r t j l

/-- `B`-cell predicate: `w = B(t,j,l) = kcellB k d r t j l`. -/
def KIsCellB (k d r w : ℕ) : Prop :=
  ∃ t j l, 1 ≤ t ∧ t ≤ 2 * k - 1 ∧ j < t ∧ l < d - r ∧ w = kcellB k d r t j l

theorem keps_one_or_neg_one (t : ℕ) : keps t = 1 ∨ keps t = -1 := by
  unfold keps
  split_ifs <;> simp

/-! ## G5 corollary -/

/-- A cell bound gives the binary value: if `eps = ±1`, `eps * kk w ≤ 1` and
`(-eps) * kk w ≤ 0`, then `kk w = 0 ∨ kk w = eps`. -/
theorem kcell_mem_of_bound {kk : ℕ → ℤ} {B : ℤ → ℤ} {w : ℕ} {eps : ℤ}
    (h : ∀ c, c = 1 ∨ c = -1 → c * kk w ≤ B c)
    (heps : eps = 1 ∨ eps = -1) (h1 : B eps ≤ 1) (h2 : B (-eps) ≤ 0) :
    kk w = 0 ∨ kk w = eps := by
  have hc1 : eps = 1 ∨ eps = -1 := heps
  have hc2 : -eps = 1 ∨ -eps = -1 := by rcases heps with h | h <;> simp [h]
  have ha := h eps hc1
  have hb := h (-eps) hc2
  rcases heps with h | h
  · rw [h] at ha hb h1 h2
    rw [h]
    norm_num at ha hb h1 h2
    omega
  · rw [h] at ha hb h1 h2
    rw [h]
    norm_num at ha hb h1 h2
    omega

/-- G5 from a flow bound: if `B` vanishes off cells and at a cell with sign `eps(t)` obeys
`B w eps(t) ≤ 1`, `B w (-eps(t)) ≤ 0`, then `kk = 0` off cells and `kk ∈ {0, eps(t)}` on
cells (both `A` and `B` cells). -/
theorem kG5_of_flow {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk)
    (mv : ℕ → ℤ → KMove) (rho : ℕ → ℤ → ℕ) (B : ℕ → ℤ → ℤ)
    (hleg : ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      KLegal k d r w (mv w c))
    (hrho : ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      knext k d r (mv w c) w < 0 ∨
        (knext k d r (mv w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ) ∧
          rho (knext k d r (mv w c) w).toNat (-c) < rho w c))
    (hB : ∀ w, w < 4 * k * (2 * k * d + r) - d → ∀ c, c = 1 ∨ c = -1 →
      kwt k d r c (mv w c) w +
        kstepVal (fun u => B u (-c)) (knext k d r (mv w c) w) ≤ B w c)
    (hB_off : ∀ w, w < 4 * k * (2 * k * d + r) - d → ¬ KIsCellA k d r w →
      ¬ KIsCellB k d r w → B w 1 = 0 ∧ B w (-1) = 0)
    (hB_A : ∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      B (kcellA k d r t j l) (keps t) ≤ 1 ∧ B (kcellA k d r t j l) (-(keps t)) ≤ 0)
    (hB_B : ∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      B (kcellB k d r t j l) (keps t) ≤ 1 ∧ B (kcellB k d r t j l) (-(keps t)) ≤ 0) :
    (∀ w, w < 4 * k * (2 * k * d + r) - d → ¬ KIsCellA k d r w →
        ¬ KIsCellB k d r w → kk w = 0) ∧
      (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
        kk (kcellA k d r t j l) = 0 ∨ kk (kcellA k d r t j l) = keps t) ∧
      (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
        kk (kcellB k d r t j l) = 0 ∨ kk (kcellB k d r t j l) = keps t) := by
  have hbound := kflow_bound_of_rank hk hd hr hmr hbits mv rho B hleg hrho hB
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hA hB'
    have h1 := hbound w hw 1 (Or.inl rfl)
    have h2 := hbound w hw (-1) (Or.inr rfl)
    obtain ⟨hz1, hz2⟩ := hB_off w hw hA hB'
    rw [hz1, one_mul] at h1
    rw [hz2, neg_one_mul] at h2
    omega
  · intro t j l ht ht2 hj hl
    have hw := kcellA_lt_n (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
      hk1 hd hr ht ht2 hj hl
    obtain ⟨hb1, hb2⟩ := hB_A t j l ht ht2 hj hl
    exact kcell_mem_of_bound (hbound (kcellA k d r t j l) hw) (keps_one_or_neg_one t) hb1 hb2
  · intro t j l ht ht2 hj hl
    have hw := kcellB_lt_n (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
      hk1 hd hr ht
    obtain ⟨hb1, hb2⟩ := hB_B t j l ht ht2 hj hl
    exact kcell_mem_of_bound (hbound (kcellB k d r t j l) hw) (keps_one_or_neg_one t) hb1 hb2

end Leaper
