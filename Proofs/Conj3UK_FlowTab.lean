import Proofs.Conj3UK_FlowTail
import Mathlib.Tactic.Ring

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: flow certificate table

The 38-row tail-exit certificate table, plus the table-independent parts of the flow argument (tail exits, `Conj3UK_FlowTail`):

* block parameters `kba`, `kbb`, `kbZ`, `kbm` and block coordinates `kbq`, `kbu`, `kbs`, `kbcc`
  of a state `w < Qb` (`w = q a + (s d + cc)`, `s d + cc < a`, `cc < d`);
* the nine `S`-row predicates `kS1T`, `kS2aT`, ..., `kS8T` and the thirteen `Bp` `P`-row
  predicates `kP1T`, ..., `kP29T`, their disjunctions `kSRowT`, `kSBmT`, `kPBpT`;
* the move `kmvT`, rank `krhoT`, closed-form bound `kwantT`, and tightness predicate `kTabTight`;
* `kT_leg`: every move chosen by `kmvT` at `w < Qb` is legal;
* `kT_rho`: rank decrease for `krhoT` (P rows automatic, S rows by S-closure);
* `kT_B_off`, `kT_B_A`, `kT_B_B`: the bound `kwantT` vanishes off cells and has the right sign
  values at cells (closed form both ways);
* `kG5_of_tab`: G5 for `IsKBits` solutions assuming only `kTabTight` (per-row tightness step).
-/

namespace Leaper

open SimpleGraph

/-! ## Block parameters and block coordinates -/

/-- `a = (2k-1) d + r`. -/
def kba (k d r : ℕ) : ℕ := (2 * k - 1) * d + r

/-- `b = 2k d + r`. -/
def kbb (k d r : ℕ) : ℕ := 2 * k * d + r

/-- `Z = 2k`. -/
def kbZ (k : ℕ) : ℕ := 2 * k

/-- `m = d - r`. -/
def kbm (d r : ℕ) : ℕ := d - r

/-- Block quotient `q = w / a`. -/
def kbq (k d r w : ℕ) : ℕ := w / kba k d r

/-- Within-block offset `u = w % a`. -/
def kbu (k d r w : ℕ) : ℕ := w % kba k d r

/-- Quotient `s = u / d`. -/
def kbs (k d r w : ℕ) : ℕ := kbu k d r w / d

/-- Remainder `cc = u % d`. -/
def kbcc (k d r w : ℕ) : ℕ := kbu k d r w % d

/-! ## Basic parameter facts -/

theorem kba_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) : 0 < kba k d r := by
  unfold kba
  have h1 : 0 < (2 * k - 1) * d := Nat.mul_pos (by omega) hd
  omega

theorem kbb_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) : 0 < kbb k d r := by
  unfold kbb
  exact k_cell_b_pos hk hd

theorem kbb_eq_kba_add {k d r : ℕ} (hk : 1 ≤ k) : kbb k d r = kba k d r + d := by
  unfold kbb kba
  exact k_b_def k d r hk

theorem kbZ_mul_d_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    kbZ k * d = kba k d r + kbm d r := by
  unfold kbZ kba kbm
  have h1 : 2 * k * d = (2 * k - 1) * d + d := by
    have h : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem kba_eq_Zm1 {k d r : ℕ} : (kbZ k - 1) * d + r = kba k d r := rfl

theorem kba_eq_Zm2 {k d r : ℕ} (hk : 1 ≤ k) :
    (kbZ k - 2) * d + d + r = kba k d r := by
  unfold kbZ kba
  have h : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  rw [h, Nat.add_mul, Nat.one_mul]

theorem kbm_pos {d r : ℕ} (hr : r < d) : 0 < kbm d r := by
  unfold kbm; omega

theorem kbm_lt_d {d r : ℕ} (hd : 0 < d) (hr : 0 < r) : kbm d r < d := by
  unfold kbm
  exact Nat.sub_lt hd hr

/-- `cc < m` in addition form `cc + r < d`. -/
theorem kcc_lt_kbm_iff {d r cc : ℕ} (hr : r < d) : cc < kbm d r ↔ cc + r < d := by
  unfold kbm; omega

/-! ## Block representation -/

theorem kblock_repr (k d r w : ℕ) :
    w = kbq k d r w * kba k d r + (kbs k d r w * d + kbcc k d r w) := by
  have h1 := Nat.div_add_mod w (kba k d r)
  have h2 := Nat.div_add_mod (w % kba k d r) d
  have h1' : w / kba k d r * kba k d r + w % kba k d r = w := by
    rw [Nat.mul_comm]; exact h1
  have h2' : (w % kba k d r) / d * d + (w % kba k d r) % d = w % kba k d r := by
    rw [Nat.mul_comm]; exact h2
  simp only [kbq, kbs, kbcc, kbu]
  omega

theorem kbq_of_repr {k d r q s cc : ℕ} (hsd : s * d + cc < kba k d r) :
    kbq k d r (q * kba k d r + (s * d + cc)) = q := by
  unfold kbq
  exact div_mul_add q (kba k d r) (s * d + cc) (by omega) hsd

theorem kbu_of_repr {k d r q s cc : ℕ} (hsd : s * d + cc < kba k d r) :
    kbu k d r (q * kba k d r + (s * d + cc)) = s * d + cc := by
  unfold kbu
  exact mod_mul_add q (kba k d r) (s * d + cc) hsd

theorem kbs_of_repr {k d r q s cc : ℕ} (hcc : cc < d) (hsd : s * d + cc < kba k d r) :
    kbs k d r (q * kba k d r + (s * d + cc)) = s := by
  unfold kbs
  rw [kbu_of_repr hsd]
  exact div_mul_add s d cc (by omega) hcc

theorem kbcc_of_repr {k d r q s cc : ℕ} (hcc : cc < d) (hsd : s * d + cc < kba k d r) :
    kbcc k d r (q * kba k d r + (s * d + cc)) = cc := by
  unfold kbcc
  rw [kbu_of_repr hsd]
  exact mod_mul_add s d cc hcc

/-! ## Row predicates (addition form) -/

/-- `S1`: `q<=Z-2, q even, c=1, u<(q+1)d`. -/
def kS1T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 2 ≤ kbZ k ∧ kbq k d r w % 2 = 0 ∧ c = 1 ∧
    kbu k d r w < kbq k d r w * d + d

/-- `S2a`: `q<=Z-4, q even, c=-1, u>=a-d`. -/
def kS2aT (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 4 ≤ kbZ k ∧ kbq k d r w % 2 = 0 ∧ c = -1 ∧
    kba k d r ≤ kbu k d r w + d

/-- `S2b`: `q==Z-2, c=-1, u>=a-r`. -/
def kS2bT (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 2 = kbZ k ∧ c = -1 ∧ kba k d r ≤ kbu k d r w + r

/-- `S3`: `q<=Z-3, q odd, c=-1, u<(q+1)d`. -/
def kS3T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 3 ≤ kbZ k ∧ kbq k d r w % 2 = 1 ∧ c = -1 ∧
    kbu k d r w < kbq k d r w * d + d

/-- `S4`: `q==Z-1, c=-1, u<(Z-2)d`. -/
def kS4T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 1 = kbZ k ∧ c = -1 ∧ kbu k d r w + 2 * d < kbZ k * d

/-- `S5`: `q<=Z-3, q odd, c=1, u>=a-d`. -/
def kS5T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 3 ≤ kbZ k ∧ kbq k d r w % 2 = 1 ∧ c = 1 ∧
    kba k d r ≤ kbu k d r w + d

/-- `S6`: `q==Z-1, c=1, u>=a-r`. -/
def kS6T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 1 = kbZ k ∧ c = 1 ∧ kba k d r ≤ kbu k d r w + r

/-- `S7`: `q==Z, c=1, m<=u<(Z-2)d`. -/
def kS7T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k ∧ c = 1 ∧ d ≤ kbu k d r w + r ∧
    kbu k d r w + 2 * d < kbZ k * d

/-- `S8`: `Z+1<=q<=2Z-1`, `c = eps(q)`, `u<(Z-2)d`,
`(cc>=m and s>=q-Z-1) or s>=q-Z+1`. -/
def kS8T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ 2 * kbZ k ∧
    c = (if kbq k d r w % 2 = 0 then (1 : ℤ) else -1) ∧
    kbu k d r w + 2 * d < kbZ k * d ∧
    ((d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k)

/-- `P1` (Bp): `q<=Z-2, q even, c=1, (q+1)d<=u<(Z-1)d`. -/
def kP1T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 2 ≤ kbZ k ∧ kbq k d r w % 2 = 0 ∧ c = 1 ∧
    kbq k d r w * d + d ≤ kbu k d r w ∧ kbu k d r w + d < kbZ k * d

/-- `P4` (Bp): `q==Z-2, c=-1, a-d<=u<a-r`. -/
def kP4T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 2 = kbZ k ∧ c = -1 ∧ kba k d r ≤ kbu k d r w + d ∧
    kbu k d r w + r < kba k d r

/-- `P8` (Bp): `q==Z-1, c=1, a-2r<=u<a-r`. -/
def kP8T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 1 = kbZ k ∧ c = 1 ∧ kba k d r ≤ kbu k d r w + 2 * r ∧
    kbu k d r w + r < kba k d r

/-- `P9` (Bp): `q<=Z-3, q odd, c=-1, (q+1)d<=u<(Z-1)d`. -/
def kP9T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 3 ≤ kbZ k ∧ kbq k d r w % 2 = 1 ∧ c = -1 ∧
    kbq k d r w * d + d ≤ kbu k d r w ∧ kbu k d r w + d < kbZ k * d

/-- `P12` (Bp): `q==Z, c=1, u<m`. -/
def kP12T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k ∧ c = 1 ∧ kbu k d r w + r < d

/-- `P15` (Bp): `q==Z, c=-1, u>=a-2r`. -/
def kP15T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k ∧ c = -1 ∧ kba k d r ≤ kbu k d r w + 2 * r

/-- `P17` (Bp): `q==Z+1, u<U0, c=1, u>=a-2r`. -/
def kP17T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k + 1 ∧ kbu k d r w + r < kbZ k * d ∧ c = 1 ∧
    kba k d r ≤ kbu k d r w + 2 * r

/-- `P19` (Bp): `q==Z+1, u<U0, c=-1, u<(Z-2)d, cc<m, s<=1`. -/
def kP19T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k + 1 ∧ kbu k d r w + r < kbZ k * d ∧ c = -1 ∧
    kbu k d r w + 2 * d < kbZ k * d ∧ kbcc k d r w + r < d ∧ kbs k d r w ≤ 1

/-- `P20` (Bp): `Z+2<=q<=2Z-2, q even, c=1, u<(Z-2)d, s<=q-Z,
(cc<m or s<=q-Z-2)`. -/
def kP20T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 2 ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧
    kbq k d r w % 2 = 0 ∧ c = 1 ∧ kbu k d r w + 2 * d < kbZ k * d ∧
    kbs k d r w + kbZ k ≤ kbq k d r w ∧
    (kbcc k d r w + r < d ∨ kbs k d r w + kbZ k + 2 ≤ kbq k d r w)

/-- `P23` (Bp): `Z+2<=q<=2Z-2, q even, c=-1, u>=a-2r`. -/
def kP23T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 2 ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧
    kbq k d r w % 2 = 0 ∧ c = -1 ∧ kba k d r ≤ kbu k d r w + 2 * r

/-- `P24` (Bp): `Z+3<=q<=2Z-3, q odd, c=-1, u<(Z-2)d, s<=q-Z,
(cc<m or s<=q-Z-2)`. -/
def kP24T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 3 ≤ kbq k d r w ∧ kbq k d r w + 3 ≤ 2 * kbZ k ∧
    kbq k d r w % 2 = 1 ∧ c = -1 ∧ kbu k d r w + 2 * d < kbZ k * d ∧
    kbs k d r w + kbZ k ≤ kbq k d r w ∧
    (kbcc k d r w + r < d ∨ kbs k d r w + kbZ k + 2 ≤ kbq k d r w)

/-- `P27` (Bp): `Z+1<=q<=2Z-3, q odd, c=1, u>=a-2r, (q>=Z+2 or u>=U0)`. -/
def kP27T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 1 ≤ kbq k d r w ∧ kbq k d r w + 3 ≤ 2 * kbZ k ∧
    kbq k d r w % 2 = 1 ∧ c = 1 ∧ kba k d r ≤ kbu k d r w + 2 * r ∧
    (kbZ k + 2 ≤ kbq k d r w ∨ kbZ k * d ≤ kbu k d r w + r)

/-- `P29` (Bp): `q==2Z-1, c=-1`. -/
def kP29T (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 1 = 2 * kbZ k ∧ c = -1

instance (k d r w : ℕ) (c : ℤ) : Decidable (kS1T k d r w c) := by unfold kS1T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS2aT k d r w c) := by unfold kS2aT; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS2bT k d r w c) := by unfold kS2bT; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS3T k d r w c) := by unfold kS3T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS4T k d r w c) := by unfold kS4T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS5T k d r w c) := by unfold kS5T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS6T k d r w c) := by unfold kS6T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS7T k d r w c) := by unfold kS7T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kS8T k d r w c) := by unfold kS8T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP1T k d r w c) := by unfold kP1T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP4T k d r w c) := by unfold kP4T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP8T k d r w c) := by unfold kP8T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP9T k d r w c) := by unfold kP9T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP12T k d r w c) := by unfold kP12T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP15T k d r w c) := by unfold kP15T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP17T k d r w c) := by unfold kP17T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP19T k d r w c) := by unfold kP19T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP20T k d r w c) := by unfold kP20T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP23T k d r w c) := by unfold kP23T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP24T k d r w c) := by unfold kP24T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP27T k d r w c) := by unfold kP27T; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kP29T k d r w c) := by unfold kP29T; infer_instance

/-- The `S` rows (8 logical rows, `S2` split into `S2a`/`S2b`). -/
def kSRowT (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kS1T k d r w c ∨ kS2aT k d r w c ∨ kS2bT k d r w c ∨ kS3T k d r w c ∨
    kS4T k d r w c ∨ kS5T k d r w c ∨ kS6T k d r w c ∨ kS7T k d r w c ∨
    kS8T k d r w c

/-- `S` rows whose chosen move is `Bm` (`S2a, S2b, S5, S6`). -/
def kSBmT (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kS2aT k d r w c ∨ kS2bT k d r w c ∨ kS5T k d r w c ∨ kS6T k d r w c

/-- The 13 `P` rows whose chosen move is `Bp`. -/
def kPBpT (k d r : ℕ) (w : ℕ) (c : ℤ) : Prop :=
  kP1T k d r w c ∨ kP4T k d r w c ∨ kP8T k d r w c ∨ kP9T k d r w c ∨
    kP12T k d r w c ∨ kP15T k d r w c ∨ kP17T k d r w c ∨ kP19T k d r w c ∨
    kP20T k d r w c ∨ kP23T k d r w c ∨ kP24T k d r w c ∨ kP27T k d r w c ∨
    kP29T k d r w c

instance (k d r w : ℕ) (c : ℤ) : Decidable (kSRowT k d r w c) := by
  unfold kSRowT; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kSBmT k d r w c) := by
  unfold kSBmT; infer_instance
instance (k d r w : ℕ) (c : ℤ) : Decidable (kPBpT k d r w c) := by
  unfold kPBpT; infer_instance

/-! ## Move, rank, bound -/

/-- Move rule of the table: `S` rows go down (`Bm` on `S2a,S2b,S5,S6`, `Am` otherwise),
`P` rows go up (`Bp` on the 13 `Bp` rows, `Ap` otherwise). -/
def kmvT (k d r : ℕ) (w : ℕ) (c : ℤ) : KMove :=
  if kSRowT k d r w c then
    (if kSBmT k d r w c then KMove.Bm else KMove.Am)
  else
    (if kPBpT k d r w c then KMove.Bp else KMove.Ap)

/-- Ranking: `w` on `S` rows, `2 Qb - w` off `S`. -/
def krhoT (k d r : ℕ) (w : ℕ) (c : ℤ) : ℕ :=
  if kSRowT k d r w c then w else 2 * kQb k d r - w

/-- Closed-form `want`: `1` on `A` cells with `c = eps(q)`, on `B` cells with `c = +1` iff `q`
even, and `0` elsewhere. -/
def kwantT (k d r : ℕ) (w : ℕ) (c : ℤ) : ℤ :=
  if 1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
      kbcc k d r w + r < d ∧ c = keps (kbq k d r w) then 1
  else if kbZ k ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧
      kbq k d r w ≤ kbs k d r w + kbZ k ∧ kbs k d r w + 2 ≤ kbZ k ∧
      kbcc k d r w + r < d ∧
      ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1)) then 1
  else 0

/-- Tightness hypothesis of `kflow_bound_of_rank_tail` for `(kmvT, kwantT)`. -/
def kTabTight (k d r : ℕ) : Prop :=
  ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
    kwt k d r c (kmvT k d r w c) w +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r (kmvT k d r w c) w) ≤ kwantT k d r w c


/-! ## Block coordinate facts and far formulas -/

theorem kbu_eq_decomp (k d r w : ℕ) :
    kbu k d r w = kbs k d r w * d + kbcc k d r w := by
  unfold kbu kbs kbcc
  have h := Nat.div_add_mod (w % kba k d r) d
  rw [Nat.mul_comm] at h
  exact h.symm

theorem kbcc_lt_d (k d r w : ℕ) (hd : 0 < d) : kbcc k d r w < d :=
  Nat.mod_lt _ hd

theorem kbu_lt_kba {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) : kbu k d r w < kba k d r :=
  Nat.mod_lt _ (kba_pos hk hd)

/-- `w - b = (q-1)a + ((s-1)d + cc)` for `q ≥ 1`, `s ≥ 1`. -/
theorem kfar_Am_ge {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hq : 1 ≤ kbq k d r w) (hs : 1 ≤ kbs k d r w) :
    w - kbb k d r =
      (kbq k d r w - 1) * kba k d r + ((kbs k d r w - 1) * d + kbcc k d r w) := by
  have hw := kblock_repr k d r w
  have hqa : kbq k d r w * kba k d r =
      (kbq k d r w - 1) * kba k d r + kba k d r := by
    have h : kbq k d r w = (kbq k d r w - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul, Nat.one_mul]
  have hsd : kbs k d r w * d = (kbs k d r w - 1) * d + d := by
    have h : kbs k d r w = (kbs k d r w - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul, Nat.one_mul]
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  omega

/-- `w - b = (q-2)a + (a - d + cc)` for `q ≥ 2`, `s = 0`. -/
theorem kfar_Am_s0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hq : 2 ≤ kbq k d r w) (hs : kbs k d r w = 0) :
    w - kbb k d r = (kbq k d r w - 2) * kba k d r + (kba k d r - d + kbcc k d r w) := by
  have hbc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have ha_d : d ≤ kba k d r := by
    unfold kba
    have h : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * k - 1)
    omega
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  have hw : w = kbq k d r w * kba k d r + kbcc k d r w := by
    have h := kblock_repr k d r w
    rw [hs, Nat.zero_mul, Nat.zero_add] at h
    exact h
  have hqd : kbq k d r w * kba k d r =
      (kbq k d r w - 2) * kba k d r + kba k d r + kba k d r := by
    have h : kbq k d r w = (kbq k d r w - 2) + 2 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul, two_mul, Nat.add_assoc]
  set P := (kbq k d r w - 2) * kba k d r with hP
  have hsub : w - kbb k d r =
      P + kba k d r + kba k d r + kbcc k d r w - (kba k d r + d) := by
    conv_lhs => rw [hw, hqd, hb]
  rw [hsub, hP]
  omega

/-- `w - a = (q-1)a + (s d + cc)` for `q ≥ 1`. -/
theorem kfar_Bm {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hq : 1 ≤ kbq k d r w) :
    w - kba k d r =
      (kbq k d r w - 1) * kba k d r + (kbs k d r w * d + kbcc k d r w) := by
  have hw := kblock_repr k d r w
  have hqa : kbq k d r w * kba k d r =
      (kbq k d r w - 1) * kba k d r + kba k d r := by
    have h : kbq k d r w = (kbq k d r w - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ## Legality -/

/-- `Qb + b < n`. -/
theorem kQb_add_b_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kQb k d r + kbb k d r < 4 * k * (2 * k * d + r) - d := by
  have h := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha := k_cell_a_pos (k := k) (d := d) (r := r) hk hd
  unfold kbb
  omega

/-- `Qb + a < n`. -/
theorem kQb_add_a_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kQb k d r + kba k d r < 4 * k * (2 * k * d + r) - d := by
  have h := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb := k_cell_b_pos (k := k) (d := d) (r := r) hk hd
  unfold kba
  omega

/-- Legality of every move chosen by `kmvT` at `w < Qb`. -/
theorem kT_leg {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      KLegal k d r w (kmvT k d r w c) := by
  have hk1 : 1 ≤ k := by omega
  intro w hw c hc
  have hb := kQb_add_b_lt_n (k := k) (d := d) (r := r) hk1 hd
  have ha := kQb_add_a_lt_n (k := k) (d := d) (r := r) hk1 hd
  have e1 : kbb k d r = 2 * k * d + r := rfl
  have e2 : kba k d r = (2 * k - 1) * d + r := rfl
  unfold kmvT
  split_ifs <;> simp only [KLegal] <;> omega

/-- Checking a legality statement for a move. -/
theorem kLegal_iff {k d r w : ℕ} {m : KMove} :
    KLegal k d r w m ↔
      (m = KMove.Am ∨
        (m = KMove.Ap ∧ w + kbb k d r < 4 * k * (2 * k * d + r) - d) ∨
        m = KMove.Bm ∨
        (m = KMove.Bp ∧ w + kba k d r < 4 * k * (2 * k * d + r) - d)) := by
  cases m <;> unfold kbb kba <;> simp +decide [KLegal]

/-! ## Block coordinates of successors of `S` states -/

/-- `(Z-2)d + (cc+r) = (Z-2 + (cc+r)/d) d + (cc+r)%d` and it equals `a - d + cc`. -/
theorem ksplit_Am_s0 {k d r cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    (kbZ k - 2 + (cc + r) / d) * d + (cc + r) % d = kba k d r - d + cc := by
  have hdm := Nat.div_add_mod (cc + r) d
  have h1 : (kbZ k - 2 + (cc + r) / d) * d = (kbZ k - 2) * d + d * ((cc + r) / d) := by
    rw [Nat.add_mul, Nat.mul_comm ((cc + r) / d) d]
  have hard : kba k d r - d = (kbZ k - 2) * d + r := by
    unfold kba kbZ
    have h : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    have h' : (2 * k - 2) * d + d + r - d = (2 * k - 2) * d + r := by omega
    rw [h, Nat.add_mul, Nat.one_mul]
    exact h'
  have h2 : (kbZ k - 2) * d + d * ((cc + r) / d) + (cc + r) % d =
      (kbZ k - 2) * d + (d * ((cc + r) / d) + (cc + r) % d) := by
    rw [Nat.add_assoc]
  rw [h1, h2, hdm, hard]
  omega

/-- `a - d + cc < a` for `cc < d`. -/
theorem kAm_s0_lt {k d r cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hcc : cc < d) :
    kba k d r - d + cc < kba k d r := by
  unfold kba
  have h1 : d ≤ (2 * k - 1) * d := by
    have h : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * k - 1)
    omega
  omega

/-- Blocks of a value in block form. -/
theorem kblocks_repr {k d r q' s' cc' : ℕ} (hcc : cc' < d) (hsd : s' * d + cc' < kba k d r) :
    kbq k d r (q' * kba k d r + (s' * d + cc')) = q' ∧
      kbs k d r (q' * kba k d r + (s' * d + cc')) = s' ∧
      kbcc k d r (q' * kba k d r + (s' * d + cc')) = cc' ∧
      kbu k d r (q' * kba k d r + (s' * d + cc')) = s' * d + cc' :=
  ⟨kbq_of_repr hsd, kbs_of_repr hcc hsd, kbcc_of_repr hcc hsd, kbu_of_repr hsd⟩

/-- Blocks of `w - a` (Bm step) for `q ≥ 1`. -/
theorem kblocks_Bm {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hq : 1 ≤ kbq k d r w) :
    kbq k d r (w - kba k d r) = kbq k d r w - 1 ∧
      kbs k d r (w - kba k d r) = kbs k d r w ∧
      kbcc k d r (w - kba k d r) = kbcc k d r w ∧
      kbu k d r (w - kba k d r) = kbs k d r w * d + kbcc k d r w := by
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk hd
  have hfar := kfar_Bm (k := k) (d := d) (r := r) (w := w) hk hd hq
  rw [hfar]
  exact kblocks_repr hcc hsd

/-- Blocks of `w - b` (Am step, no wrap: `s ≥ 1`). -/
theorem kblocks_Am_ge {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hq : 1 ≤ kbq k d r w) (hs : 1 ≤ kbs k d r w) :
    kbq k d r (w - kbb k d r) = kbq k d r w - 1 ∧
      kbs k d r (w - kbb k d r) = kbs k d r w - 1 ∧
      kbcc k d r (w - kbb k d r) = kbcc k d r w ∧
      kbu k d r (w - kbb k d r) = (kbs k d r w - 1) * d + kbcc k d r w := by
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd0 : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk hd
  have hsd : (kbs k d r w - 1) * d + kbcc k d r w < kba k d r := by
    have h : kbs k d r w * d = (kbs k d r w - 1) * d + d := by
      have h' : kbs k d r w = (kbs k d r w - 1) + 1 := by omega
      conv_lhs => rw [h']
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hfar := kfar_Am_ge (k := k) (d := d) (r := r) (w := w) hk hd hq hs
  rw [hfar]
  exact kblocks_repr hcc hsd

/-- Blocks of `w - b` (Am step, wrap: `s = 0`, `q ≥ 2`). -/
theorem kblocks_Am_s0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hq : 2 ≤ kbq k d r w) (hs : kbs k d r w = 0) :
    kbq k d r (w - kbb k d r) = kbq k d r w - 2 ∧
      kbs k d r (w - kbb k d r) = kbZ k - 2 + (kbcc k d r w + r) / d ∧
      kbcc k d r (w - kbb k d r) = (kbcc k d r w + r) % d ∧
      kbu k d r (w - kbb k d r) =
        (kbZ k - 2 + (kbcc k d r w + r) / d) * d + (kbcc k d r w + r) % d := by
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hfar := kfar_Am_s0 (k := k) (d := d) (r := r) (w := w) hk hd hr hq hs
  set fs := kbZ k - 2 + (kbcc k d r w + r) / d with hfs
  set fcc := (kbcc k d r w + r) % d with hfcc
  have hsum : fs * d + fcc = kba k d r - d + kbcc k d r w := by
    rw [hfs, hfcc]
    exact ksplit_Am_s0 hk hd hr (cc := kbcc k d r w)
  have hsd : fs * d + fcc < kba k d r := by
    rw [hsum]; exact kAm_s0_lt hk hd hr hcc
  have hfcc : fcc < d := by rw [hfcc]; exact Nat.mod_lt _ hd
  have hfar' : w - kbb k d r = (kbq k d r w - 2) * kba k d r + (fs * d + fcc) := by
    rw [hfar, hsum]
  rw [hfar']
  exact kblocks_repr hfcc hsd

/-! ## Block coordinates of `A` and `B` cells -/

theorem kcast_Z4k_sub1 {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (ht : t ≤ 2 * k - 1) :
    (((2 * kbZ k - 1 - t : ℕ)) : ℤ) = 4 * (k : ℤ) - 1 - (t : ℤ) := by
  have h4 : 2 * kbZ k = 4 * k := by unfold kbZ; ring
  have hle : t + 1 ≤ 4 * k := by omega
  have hsp : 2 * kbZ k - 1 - t = 4 * k - (t + 1) := by rw [h4, Nat.sub_sub, Nat.add_comm]
  rw [hsp, Nat.cast_sub hle]
  push_cast
  ring

theorem kcast_Z_sub2 {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ 2 * k - 2) :
    (((kbZ k - 2 - j : ℕ)) : ℤ) = 2 * (k : ℤ) - 2 - (j : ℤ) := by
  have h2 : kbZ k = 2 * k := rfl
  have hle : j + 2 ≤ 2 * k := by omega
  have hsp : kbZ k - 2 - j = 2 * k - (j + 2) := by rw [h2, Nat.sub_sub, Nat.add_comm]
  rw [hsp, Nat.cast_sub hle]
  push_cast
  ring

/-- Block coordinates of an `A` cell. -/
theorem kcellA_blocks {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kbq k d r (kcellA k d r t j l) = t ∧
      kbs k d r (kcellA k d r t j l) = j ∧
      kbcc k d r (kcellA k d r t j l) = l ∧
      kbu k d r (kcellA k d r t j l) = j * d + l := by
  have hld : l < d := by omega
  have hsd : j * d + l < kba k d r := by
    unfold kba; exact kcell_u_lt_a hd hr ht2 hj hl
  have hA : kcellA k d r t j l = t * kba k d r + (j * d + l) := kcellA_eq k d r t j l
  rw [hA]
  exact kblocks_repr hld hsd

/-- `B` cell identity: `B(t,j,l) = (2Z-1-t) a + (Z-2-j) d + (m-1-l)`. -/
theorem kcellB_eq_blocks {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kcellB k d r t j l =
      (2 * kbZ k - 1 - t) * kba k d r + ((kbZ k - 2 - j) * d + (d - r - 1 - l)) := by
  have hX : (((2 * kbZ k - 1 - t) * kba k d r +
      ((kbZ k - 2 - j) * d + (d - r - 1 - l)) + kcellA k d r t j l + 1 : ℕ) : ℤ) =
      (((4 * k - 2) * (2 * k * d + r) : ℕ) : ℤ) := by
    push_cast
    rw [kcast_Z4k_sub1 hk t ht2, kcast_Z_sub2 hk j (by omega), k_cast_drl d r l hl]
    unfold kba kcellA
    push_cast
    rw [k_cast_n2a hk]
    have hsub4 : (((4 * k - 2 : ℕ)) : ℤ) = 4 * (k : ℤ) - 2 := k_cast_4k2 hk
    rw [hsub4]
    ring
  have hsum : (2 * kbZ k - 1 - t) * kba k d r +
      ((kbZ k - 2 - j) * d + (d - r - 1 - l)) + kcellA k d r t j l + 1 =
      (4 * k - 2) * (2 * k * d + r) := by exact_mod_cast hX
  have hle : kcellA k d r t j l + 1 ≤ (4 * k - 2) * (2 * k * d + r) := by
    have hlt := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
      hk hd hr ht ht2 hj hl
    have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
    omega
  exact kcellB_of_sum (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
    (X := (2 * kbZ k - 1 - t) * kba k d r + ((kbZ k - 2 - j) * d + (d - r - 1 - l))) hle
    (by omega)

/-- Block coordinates of a `B` cell. -/
theorem kcellB_blocks {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kbq k d r (kcellB k d r t j l) = 2 * kbZ k - 1 - t ∧
      kbs k d r (kcellB k d r t j l) = kbZ k - 2 - j ∧
      kbcc k d r (kcellB k d r t j l) = d - r - 1 - l ∧
      kbu k d r (kcellB k d r t j l) =
        (kbZ k - 2 - j) * d + (d - r - 1 - l) := by
  have hcc_m : d - r - 1 - l < d := by omega
  have hsd : (kbZ k - 2 - j) * d + (d - r - 1 - l) < kba k d r := by
    unfold kba kbZ
    have h1 : (2 * k - 2 - j) * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
      have h : (2 * k - 2) + 1 = 2 * k - 1 := by omega
      rw [← h, Nat.add_mul, Nat.one_mul]
    omega
  rw [kcellB_eq_blocks hk hd hr ht ht2 hj hl]
  exact kblocks_repr hcc_m hsd

/-! ## `S`-closure: destinations of the down moves -/

theorem kmul_pred_d {n d : ℕ} (hn : 1 ≤ n) : n * d = (n - 1) * d + d := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [Nat.add_mul, Nat.one_mul]

theorem kmul_succ_d (n d : ℕ) : (n + 1) * d = n * d + d := by
  rw [Nat.add_mul, Nat.one_mul]

/-- If `q = 0` then `w < a`. -/
theorem kw_lt_kba_of_q0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hq : kbq k d r w = 0) :
    w < kba k d r := by
  have hmod : kbu k d r w < kba k d r := kbu_lt_kba hk hd
  have hu : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have hw := kblock_repr k d r w
  rw [hq, Nat.zero_mul, Nat.zero_add] at hw
  omega

theorem kSRowT_of_S1 {k d r w : ℕ} {c' : ℤ} (h : kS1T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inl h
theorem kSRowT_of_S2a {k d r w : ℕ} {c' : ℤ} (h : kS2aT k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inl h)
theorem kSRowT_of_S2b {k d r w : ℕ} {c' : ℤ} (h : kS2bT k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inl h))
theorem kSRowT_of_S3 {k d r w : ℕ} {c' : ℤ} (h : kS3T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem kSRowT_of_S4 {k d r w : ℕ} {c' : ℤ} (h : kS4T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem kSRowT_of_S5 {k d r w : ℕ} {c' : ℤ} (h : kS5T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem kSRowT_of_S6 {k d r w : ℕ} {c' : ℤ} (h : kS6T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem kSRowT_of_S7 {k d r w : ℕ} {c' : ℤ} (h : kS7T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem kSRowT_of_S8 {k d r w : ℕ} {c' : ℤ} (h : kS8T k d r w c') : kSRowT k d r w c' := by
  unfold kSRowT; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- `S1`: `Am` lands below `b` (exit) or in `S2a`/`S3`. -/
theorem kS1_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS1T k d r w c) :
    w < kbb k d r ∨ (kSRowT k d r (w - kbb k d r) (-c) ∧ kbb k d r ≤ w) := by
  unfold kS1T at h
  obtain ⟨hq, hpar, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have hccm := kbcc_lt_d k d r w hd
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have hpos_a : 0 < kba k d r := kba_pos hk1 hd
  have hpos_b : 0 < kbb k d r := kbb_pos hk1 hd
  have ha_d : d ≤ kba k d r := by
    unfold kba
    have h : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * k - 1)
    omega
  have hw := kblock_repr k d r w
  -- w >= q a + d whenever q >= 1 and s >= 1; w >= q a + d when s = 0 and q >= 1? only s*d+cc
  by_cases hq0 : kbq k d r w = 0
  · left
    have hwlt := kw_lt_kba_of_q0 hk1 hd hq0
    omega
  · have hq1 : 1 ≤ kbq k d r w := by omega
    by_cases hs0 : kbs k d r w = 0
    · by_cases hq1' : kbq k d r w = 1
      · left
        rw [hq1', hs0, Nat.zero_mul, Nat.zero_add] at hw
        have hcc : kbcc k d r w < d := hccm
        omega
      · right
        have hq2 : 2 ≤ kbq k d r w := by omega
        obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
          hk1 hd hr hq2 hs0
        refine ⟨kSRowT_of_S2a ?_, ?_⟩
        · unfold kS2aT
          rw [bq, bu]
          refine ⟨by omega, by omega, by omega, ?_⟩
          have hsp := ksplit_Am_s0 (k := k) (d := d) (r := r) (cc := kbcc k d r w) hk1 hd hr
          omega
        · -- w >= b
          have h1 : 2 * kba k d r ≤ kbq k d r w * kba k d r := by
            have := Nat.mul_le_mul_right (kba k d r) hq2
            omega
          rw [hb]
          omega
    · have hs1 : 1 ≤ kbs k d r w := by omega
      right
      obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
        hk1 hd hq1 hs1
      refine ⟨kSRowT_of_S3 ?_, ?_⟩
      · unfold kS3T
        rw [bq, bu]
        have hlt : (kbs k d r w - 1) * d + kbcc k d r w < (kbq k d r w - 1) * d + d := by
          have h1 := kmul_pred_d (d := d) hq1
          have h2 := kmul_pred_d (d := d) hs1
          omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        exact hlt
      · -- w >= b
        have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
        have h2 : d ≤ kbs k d r w * d + kbcc k d r w := by
          have h3 : 1 * d ≤ kbs k d r w * d := Nat.mul_le_mul_right d hs1
          omega
        rw [hb]
        omega

/-- `S2a`: `Bm` lands below `a` (exit) or in `S5`. -/
theorem kS2a_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS2aT k d r w c) :
    w < kba k d r ∨ (kSRowT k d r (w - kba k d r) (-c) ∧ kba k d r ≤ w) := by
  unfold kS2aT at h
  obtain ⟨hq, hpar, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  by_cases hq0 : kbq k d r w = 0
  · left
    exact kw_lt_kba_of_q0 hk1 hd hq0
  · have hq1 : 1 ≤ kbq k d r w := by omega
    right
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Bm (k := k) (d := d) (r := r) (w := w) hk1 hd hq1
    refine ⟨kSRowT_of_S5 ?_, ?_⟩
    · unfold kS5T
      rw [bq, bu]
      refine ⟨by omega, by omega, by omega, ?_⟩
      omega
    · have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
      have hw := kblock_repr k d r w
      omega

/-- `S2b`: `Bm` lands in `S5`. -/
theorem kS2b_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS2bT k d r w c) :
    w < kba k d r ∨ (kSRowT k d r (w - kba k d r) (-c) ∧ kba k d r ≤ w) := by
  unfold kS2bT at h
  obtain ⟨hq, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have hq' : kbq k d r w + 2 = 2 * k := by unfold kbZ at hq; exact hq
  have hq1 : 1 ≤ kbq k d r w := by omega
  right
  obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Bm (k := k) (d := d) (r := r) (w := w) hk1 hd hq1
  refine ⟨kSRowT_of_S5 ?_, ?_⟩
  · unfold kS5T
    rw [bq, bu]
    refine ⟨by unfold kbZ; omega, by omega, by omega, ?_⟩
    omega
  · have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
    have hw := kblock_repr k d r w
    omega

/-- `S3`: `Am` lands below `b` (exit) or in `S1`/`S5`. -/
theorem kS3_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS3T k d r w c) :
    w < kbb k d r ∨ (kSRowT k d r (w - kbb k d r) (-c) ∧ kbb k d r ≤ w) := by
  unfold kS3T at h
  obtain ⟨hq, hpar, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have hccm := kbcc_lt_d k d r w hd
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have ha_d : d ≤ kba k d r := by
    unfold kba
    have h : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * k - 1)
    omega
  by_cases hq0 : kbq k d r w = 0
  · left
    have hwlt := kw_lt_kba_of_q0 hk1 hd hq0
    have hpos_b : 0 < kbb k d r := kbb_pos hk1 hd
    omega
  · have hq1 : 1 ≤ kbq k d r w := by omega
    by_cases hs0 : kbs k d r w = 0
    · by_cases hq1' : kbq k d r w = 1
      · left
        have hw := kblock_repr k d r w
        rw [hq1', hs0, Nat.zero_mul, Nat.zero_add] at hw
        omega
      · right
        have hq2 : 2 ≤ kbq k d r w := by omega
        obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
          hk1 hd hr hq2 hs0
        refine ⟨kSRowT_of_S5 ?_, ?_⟩
        · unfold kS5T
          rw [bq, bu]
          refine ⟨by omega, by omega, by omega, ?_⟩
          have hsp := ksplit_Am_s0 (k := k) (d := d) (r := r) (cc := kbcc k d r w) hk1 hd hr
          omega
        · have hw := kblock_repr k d r w
          have h1 : 2 * kba k d r ≤ kbq k d r w * kba k d r := by
            have := Nat.mul_le_mul_right (kba k d r) hq2
            omega
          rw [hb]
          omega
    · have hs1 : 1 ≤ kbs k d r w := by omega
      right
      obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
        hk1 hd hq1 hs1
      refine ⟨kSRowT_of_S1 (c' := -(c : ℤ)) ?_, ?_⟩
      · unfold kS1T
        rw [bq, bu]
        have hlt : (kbs k d r w - 1) * d + kbcc k d r w < (kbq k d r w - 1) * d + d := by
          have h1 := kmul_pred_d (d := d) hq1
          have h2 := kmul_pred_d (d := d) hs1
          omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        exact hlt
      · have hw := kblock_repr k d r w
        have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
        have h2 : d ≤ kbs k d r w * d + kbcc k d r w := by
          have h3 : 1 * d ≤ kbs k d r w * d := Nat.mul_le_mul_right d hs1
          omega
        rw [hb]
        omega

/-- `S4`: `Am` lands in `S1`/`S5`. -/
theorem kS4_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS4T k d r w c) :
    w < kbb k d r ∨ (kSRowT k d r (w - kbb k d r) (-c) ∧ kbb k d r ≤ w) := by
  unfold kS4T at h
  obtain ⟨hq, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hq' : kbq k d r w + 1 = 2 * k := by unfold kbZ at hq; exact hq
  have hq1 : 1 ≤ kbq k d r w := by omega
  have hccm := kbcc_lt_d k d r w hd
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  right
  by_cases hs0 : kbs k d r w = 0
  · obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
      hk1 hd hr (by omega) hs0
    refine ⟨kSRowT_of_S5 ?_, ?_⟩
    · unfold kS5T
      rw [bq, bu]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hsp := ksplit_Am_s0 (k := k) (d := d) (r := r) (cc := kbcc k d r w) hk1 hd hr
      omega
    · have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
      have hqa : kbq k d r w * kba k d r = (kbq k d r w - 1) * kba k d r + kba k d r :=
        kmul_pred_d (d := kba k d r) hq1
      have hq2 : 1 ≤ kbq k d r w - 1 := by omega
      have hge : kba k d r ≤ (kbq k d r w - 1) * kba k d r := by
        have h := Nat.mul_le_mul_right (kba k d r) hq2
        have hpos_a : 0 < kba k d r := kba_pos hk1 hd
        omega
      have hw := kblock_repr k d r w
      have hd_le_a : d ≤ kba k d r := by
        unfold kba
        have h : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * k - 1)
        omega
      have hq2b : 2 ≤ kbq k d r w := by omega
      have hqa2 : 2 * kba k d r ≤ kbq k d r w * kba k d r := Nat.mul_le_mul_right (kba k d r) hq2b
      have hw' : w = kbq k d r w * kba k d r + kbcc k d r w := by
        calc w = kbq k d r w * kba k d r + (kbs k d r w * d + kbcc k d r w) := hw
          _ = kbq k d r w * kba k d r + (0 * d + kbcc k d r w) := by rw [hs0]
          _ = kbq k d r w * kba k d r + kbcc k d r w := by rw [Nat.zero_mul, Nat.zero_add]
      omega
  · have hs1 : 1 ≤ kbs k d r w := by omega
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
      hk1 hd hq1 hs1
    refine ⟨kSRowT_of_S1 (c' := -(c : ℤ)) ?_, ?_⟩
    · unfold kS1T
      rw [bq, bu]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have h1 := kmul_pred_d (d := d) hq1
      have h2 := kmul_pred_d (d := d) hs1
      -- u = s d + cc < q d + d, and kbZ k = q + 1
      have h3 : kbq k d r w * d = (kbq k d r w - 1) * d + d := h1
      have h4 : kbs k d r w * d = (kbs k d r w - 1) * d + d := h2
      have h5 : (kbq k d r w + 1) * d = kbq k d r w * d + d := kmul_succ_d _ _
      have hZ : kbZ k * d = (kbq k d r w + 1) * d := by rw [hq]
      have huq : kbs k d r w * d + kbcc k d r w < kbq k d r w * d + d := by
        have h := hu
        rw [hu', hZ, h5] at h
        omega
      omega
    · have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
      have h2 : d ≤ kbs k d r w * d + kbcc k d r w := by
        have h3 : 1 * d ≤ kbs k d r w * d := Nat.mul_le_mul_right d hs1
        omega
      have hw := kblock_repr k d r w
      rw [hb]
      omega

/-- `S5`: `Bm` lands in `S2a`. -/
theorem kS5_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS5T k d r w c) :
    w < kba k d r ∨ (kSRowT k d r (w - kba k d r) (-c) ∧ kba k d r ≤ w) := by
  unfold kS5T at h
  obtain ⟨hq, hpar, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hq1 : 1 ≤ kbq k d r w := by omega
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  right
  obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Bm (k := k) (d := d) (r := r) (w := w) hk1 hd hq1
  refine ⟨kSRowT_of_S2a ?_, ?_⟩
  · unfold kS2aT
    rw [bq, bu]
    refine ⟨by omega, by omega, by omega, ?_⟩
    omega
  · have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
    have hw := kblock_repr k d r w
    omega

/-- `S6`: `Bm` lands in `S2b`. -/
theorem kS6_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS6T k d r w c) :
    w < kba k d r ∨ (kSRowT k d r (w - kba k d r) (-c) ∧ kba k d r ≤ w) := by
  unfold kS6T at h
  obtain ⟨hq, hc, hu⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hq' : kbq k d r w + 1 = 2 * k := by unfold kbZ at hq; exact hq
  have hq1 : 1 ≤ kbq k d r w := by omega
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  right
  obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Bm (k := k) (d := d) (r := r) (w := w) hk1 hd hq1
  refine ⟨kSRowT_of_S2b ?_, ?_⟩
  · unfold kS2bT
    rw [bq, bu]
    refine ⟨by unfold kbZ; omega, by omega, ?_⟩
    omega
  · have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
    have hw := kblock_repr k d r w
    omega

/-- Helper: `d ≤ a`. -/
theorem kd_le_kba {k d r : ℕ} (hk : 1 ≤ k) : d ≤ kba k d r := by
  unfold kba
  have h : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * k - 1)
  omega

/-- Helper: for `0 ≤ c0 < 2d`, `d ≤ c0`, `(c0 + (d - c0)) = ...` division facts. -/
theorem kdiv_one {d x : ℕ} (hd : 0 < d) (h1 : d ≤ x) (h2 : x < 2 * d) : x / d = 1 := by
  have h : 1 * d ≤ x := by omega
  have h' : x < (1 + 1) * d := by omega
  exact Nat.div_eq_of_lt_le h h'

theorem kmod_one {d x : ℕ} (hd : 0 < d) (h1 : d ≤ x) (h2 : x < 2 * d) :
    x % d = x - d := by
  have h := Nat.div_add_mod x d
  rw [kdiv_one hd h1 h2] at h
  omega

/-- `S7`: `Am` lands in `S2b`/`S4`. -/
theorem kS7_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS7T k d r w c) :
    w < kbb k d r ∨ (kSRowT k d r (w - kbb k d r) (-c) ∧ kbb k d r ≤ w) := by
  unfold kS7T at h
  obtain ⟨hq, hc, hu1, hu2⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hq2 : 2 ≤ kbq k d r w := by unfold kbZ at hq; omega
  have hq1 : 1 ≤ kbq k d r w := by omega
  have hccm : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have ha_d : d ≤ kba k d r := kd_le_kba hk1
  have hwb : kbb k d r ≤ w := by
    have h1 : 2 * kba k d r ≤ kbq k d r w * kba k d r := Nat.mul_le_mul_right (kba k d r) hq2
    have hw := kblock_repr k d r w
    rw [hb]
    have h2 : d ≤ kba k d r := ha_d
    omega
  right
  refine ⟨?_, hwb⟩
  by_cases hs0 : kbs k d r w = 0
  · -- u = cc ≥ m: wrap, land in S2b
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
      hk1 hd hr hq2 hs0
    have hcc_ge : d ≤ kbcc k d r w + r := by
      have h' := hu1
      rw [hu', hs0, Nat.zero_mul, Nat.zero_add] at h'
      exact h'
    have hlt2 : kbcc k d r w + r < 2 * d := by omega
    have hdiv := kdiv_one hd hcc_ge hlt2
    have hmod := kmod_one hd hcc_ge hlt2
    have hsp := ksplit_Am_s0 (k := k) (d := d) (r := r) (cc := kbcc k d r w) hk1 hd hr
    have hsp' := hsp
    rw [hdiv, hmod] at hsp'
    refine kSRowT_of_S2b ?_
    unfold kS2bT
    rw [bq, bu, hdiv, hmod]
    have heq : (kbZ k - 2 + 1) * d + (kbcc k d r w + r - d) = kba k d r - d + kbcc k d r w := hsp'
    refine ⟨by omega, by omega, ?_⟩
    rw [heq]
    omega
  · have hs1 : 1 ≤ kbs k d r w := by omega
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
      hk1 hd hq1 hs1
    refine kSRowT_of_S4 ?_
    unfold kS4T
    rw [bq, bu]
    refine ⟨by omega, by omega, ?_⟩
    have h1 := kmul_pred_d (d := d) hq1
    have h2 := kmul_pred_d (d := d) hs1
    have hdec : kbu k d r w = kbs k d r w * d + kbcc k d r w := hu'
    omega

/-- Helper: `(q + 1) % 2 = 0 ↔ q % 2 = 1`. -/
theorem kmod2_succ {q : ℕ} : (q + 1) % 2 = 0 ↔ q % 2 = 1 := by omega

/-- `S8`: `Am` lands in `S6`, `S7` or `S8`. -/
theorem kS8_dest {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} {c : ℤ} (h : kS8T k d r w c) :
    w < kbb k d r ∨ (kSRowT k d r (w - kbb k d r) (-c) ∧ kbb k d r ≤ w) := by
  unfold kS8T at h
  obtain ⟨hqlo, hqhi, hc, hu, hcond⟩ := h
  have hk1 : 1 ≤ k := by omega
  have hq1 : 1 ≤ kbq k d r w := by omega
  have hq2 : 2 ≤ kbq k d r w := by
    have hZk : kbZ k = 2 * k := rfl
    omega
  have hccm : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hu' : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have hwb : kbb k d r ≤ w := by
    have h1 : 2 * kba k d r ≤ kbq k d r w * kba k d r := Nat.mul_le_mul_right (kba k d r) hq2
    have hw := kblock_repr k d r w
    have h2 : d ≤ kba k d r := kd_le_kba hk1
    rw [hb]; omega
  right
  refine ⟨?_, hwb⟩
  by_cases hs0 : kbs k d r w = 0
  · -- q = Z+1, cc ≥ m: wrap, land in S6
    have hqZ1 : kbq k d r w = kbZ k + 1 := by
      rcases hcond with ⟨_, h2⟩ | h2
      · omega
      · omega
    have hcc_ge : d ≤ kbcc k d r w + r := by
      rcases hcond with ⟨h2, _⟩ | h2
      · exact h2
      · omega
    have hlt2 : kbcc k d r w + r < 2 * d := by omega
    have hdiv := kdiv_one hd hcc_ge hlt2
    have hmod := kmod_one hd hcc_ge hlt2
    have hsp := ksplit_Am_s0 (k := k) (d := d) (r := r) (cc := kbcc k d r w) hk1 hd hr
    have hsp' := hsp
    rw [hdiv, hmod] at hsp'
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
      hk1 hd hr hq2 hs0
    have hpar : kbq k d r w % 2 = 1 := by
      rw [hqZ1]
      have hZk : kbZ k = 2 * k := rfl
      omega
    have hcneg : c = -1 := by
      rw [hc, if_neg (by omega : ¬ kbq k d r w % 2 = 0)]
    refine kSRowT_of_S6 ?_
    unfold kS6T
    rw [bq, bu, hdiv, hmod, hqZ1]
    have heq : (kbZ k - 2 + 1) * d + (kbcc k d r w + r - d) = kba k d r - d + kbcc k d r w := hsp'
    refine ⟨by omega, by omega, ?_⟩
    rw [heq]
    omega
  · have hs1 : 1 ≤ kbs k d r w := by omega
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
      hk1 hd hq1 hs1
    have hcneg : -c = (if kbq k d r w % 2 = 0 then (-1 : ℤ) else 1) := by
      rw [hc]
      by_cases hpe : kbq k d r w % 2 = 0 <;> simp [hpe]
    have hcneg' : -c = (if (kbq k d r w - 1) % 2 = 0 then (1 : ℤ) else -1) := by
      rw [hc]
      by_cases hpe : kbq k d r w % 2 = 0
      · have hp : (kbq k d r w - 1) % 2 = 1 := by omega
        simp [hpe, hp]
      · have hpp : kbq k d r w % 2 = 1 := by omega
        have hp : (kbq k d r w - 1) % 2 = 0 := by omega
        simp [hpe, hp]
    by_cases hqZ1 : kbq k d r w = kbZ k + 1
    · -- q = Z+1: land in S7
      have hpar1 : (kbq k d r w - 1) % 2 = 0 := by
        rw [hqZ1]; unfold kbZ; omega
      have hq1' : kbq k d r w - 1 = kbZ k := by omega
      have hcS : -c = 1 := by rw [hcneg', hpar1]; rfl
      have hbu : kbu k d r (w - kbb k d r) + r = (kbs k d r w - 1) * d + kbcc k d r w + r := by
        rw [bu]
      refine kSRowT_of_S7 ?_
      unfold kS7T
      rw [bq, bu, hcS, hq1']
      refine ⟨rfl, rfl, ?_, ?_⟩
      · -- d ≤ (s-1)d + cc + r
        rcases hcond with ⟨hccg, _⟩ | hsge
        · by_cases hs1' : kbs k d r w = 1
          · rw [hs1', Nat.sub_self, Nat.zero_mul, Nat.zero_add]
            omega
          · have h2 : 2 ≤ kbs k d r w := by omega
            have h2' : 1 ≤ kbs k d r w - 1 := by omega
            have hle : 1 * d ≤ (kbs k d r w - 1) * d := Nat.mul_le_mul_right d h2'
            omega
        · rw [hqZ1] at hsge
          have h2' : 1 ≤ kbs k d r w - 1 := by omega
          have hle : 1 * d ≤ (kbs k d r w - 1) * d := Nat.mul_le_mul_right d h2'
          omega
      · -- (s-1)d + cc + 2d < Z d
        have hsd : kbs k d r w * d = (kbs k d r w - 1) * d + d := kmul_pred_d (d := d) hs1
        have h := hu
        rw [hu'] at h
        omega
    · have hq2b : kbZ k + 2 ≤ kbq k d r w := by
        by_contra hlt
        push Not at hlt
        omega
      refine kSRowT_of_S8 ?_
      unfold kS8T
      rw [bq, bu, bcc, hcneg']
      refine ⟨by omega, by omega, rfl, ?_, ?_⟩
      · -- (s-1)d + cc + 2d < Z d
        have hsd : kbs k d r w * d = (kbs k d r w - 1) * d + d := kmul_pred_d (d := d) hs1
        omega
      · rcases hcond with ⟨hccg, hsge⟩ | hsge
        · left
          exact ⟨hccg, by omega⟩
        · right
          omega

/-! ## Chosen moves on `S` rows are the down move of the row -/

theorem kS1_move {k d r w : ℕ} {c : ℤ} (h : kS1T k d r w c) :
    kmvT k d r w c = KMove.Am := by
  have hS : kSRowT k d r w c := kSRowT_of_S1 h
  have hnot : ¬ kSBmT k d r w c := by
    intro hb
    unfold kSBmT at hb
    unfold kS1T at h
    obtain ⟨hq, hp, hc, hu⟩ := h
    rcases hb with h2a | h2b | h5 | h6
    · unfold kS2aT at h2a; obtain ⟨_, _, h2c, _⟩ := h2a; omega
    · unfold kS2bT at h2b; obtain ⟨_, h2c, _⟩ := h2b; omega
    · unfold kS5T at h5; obtain ⟨_, h5p, _, _⟩ := h5; omega
    · unfold kS6T at h6; obtain ⟨h6q, _, _⟩ := h6
      unfold kbZ at h6q; omega
  unfold kmvT
  rw [if_pos hS, if_neg hnot]

theorem kS2a_move {k d r w : ℕ} {c : ℤ} (h : kS2aT k d r w c) :
    kmvT k d r w c = KMove.Bm := by
  have hS : kSRowT k d r w c := kSRowT_of_S2a h
  have hb : kSBmT k d r w c := by unfold kSBmT; exact Or.inl h
  unfold kmvT
  rw [if_pos hS, if_pos hb]

theorem kS2b_move {k d r w : ℕ} {c : ℤ} (h : kS2bT k d r w c) :
    kmvT k d r w c = KMove.Bm := by
  have hS : kSRowT k d r w c := kSRowT_of_S2b h
  have hb : kSBmT k d r w c := by unfold kSBmT; exact Or.inr (Or.inl h)
  unfold kmvT
  rw [if_pos hS, if_pos hb]

theorem kS3_move {k d r w : ℕ} {c : ℤ} (h : kS3T k d r w c) :
    kmvT k d r w c = KMove.Am := by
  have hS : kSRowT k d r w c := kSRowT_of_S3 h
  have hnot : ¬ kSBmT k d r w c := by
    intro hb
    unfold kSBmT at hb
    unfold kS3T at h
    obtain ⟨hq, hp, hc, hu⟩ := h
    rcases hb with h2a | h2b | h5 | h6
    · unfold kS2aT at h2a; obtain ⟨_, h2p, _, _⟩ := h2a; omega
    · unfold kS2bT at h2b; obtain ⟨h2q, _, _⟩ := h2b
      unfold kbZ at h2q; omega
    · unfold kS5T at h5; obtain ⟨_, _, h5c, _⟩ := h5; omega
    · unfold kS6T at h6; obtain ⟨_, h6c, _⟩ := h6; omega
  unfold kmvT
  rw [if_pos hS, if_neg hnot]

theorem kS4_move {k d r w : ℕ} {c : ℤ} (h : kS4T k d r w c) :
    kmvT k d r w c = KMove.Am := by
  have hS : kSRowT k d r w c := kSRowT_of_S4 h
  have hnot : ¬ kSBmT k d r w c := by
    intro hb
    unfold kSBmT at hb
    unfold kS4T at h
    obtain ⟨hq, hc, hu⟩ := h
    have hq' : kbq k d r w + 1 = 2 * k := by unfold kbZ at hq; exact hq
    rcases hb with h2a | h2b | h5 | h6
    · unfold kS2aT at h2a; obtain ⟨h2q, _, _, _⟩ := h2a; omega
    · unfold kS2bT at h2b; obtain ⟨h2q, _, _⟩ := h2b; unfold kbZ at h2q; omega
    · unfold kS5T at h5; obtain ⟨_, _, h5c, _⟩ := h5; omega
    · unfold kS6T at h6; obtain ⟨_, h6c, _⟩ := h6; omega
  unfold kmvT
  rw [if_pos hS, if_neg hnot]

theorem kS5_move {k d r w : ℕ} {c : ℤ} (h : kS5T k d r w c) :
    kmvT k d r w c = KMove.Bm := by
  have hS : kSRowT k d r w c := kSRowT_of_S5 h
  have hb : kSBmT k d r w c := by unfold kSBmT; exact Or.inr (Or.inr (Or.inl h))
  unfold kmvT
  rw [if_pos hS, if_pos hb]

theorem kS6_move {k d r w : ℕ} {c : ℤ} (h : kS6T k d r w c) :
    kmvT k d r w c = KMove.Bm := by
  have hS : kSRowT k d r w c := kSRowT_of_S6 h
  have hb : kSBmT k d r w c := by unfold kSBmT; exact Or.inr (Or.inr (Or.inr h))
  unfold kmvT
  rw [if_pos hS, if_pos hb]

theorem kS7_move {k d r w : ℕ} {c : ℤ} (h : kS7T k d r w c) :
    kmvT k d r w c = KMove.Am := by
  have hS : kSRowT k d r w c := kSRowT_of_S7 h
  have hnot : ¬ kSBmT k d r w c := by
    intro hb
    unfold kSBmT at hb
    unfold kS7T at h
    obtain ⟨hq, hc, hu1, hu2⟩ := h
    rcases hb with h2a | h2b | h5 | h6
    · unfold kS2aT at h2a; obtain ⟨h2q, _, _, _⟩ := h2a; unfold kbZ at hq h2q; omega
    · unfold kS2bT at h2b; obtain ⟨_, h2c, _⟩ := h2b; omega
    · unfold kS5T at h5; obtain ⟨_, h5p, _, _⟩ := h5; unfold kbZ at hq; omega
    · unfold kS6T at h6; obtain ⟨h6q, _, _⟩ := h6; unfold kbZ at hq h6q; omega
  unfold kmvT
  rw [if_pos hS, if_neg hnot]

theorem kS8_move {k d r w : ℕ} {c : ℤ} (h : kS8T k d r w c) :
    kmvT k d r w c = KMove.Am := by
  have hS : kSRowT k d r w c := kSRowT_of_S8 h
  have hnot : ¬ kSBmT k d r w c := by
    intro hb
    unfold kSBmT at hb
    unfold kS8T at h
    obtain ⟨hqlo, hqhi, hc, hu, hcond⟩ := h
    rcases hb with h2a | h2b | h5 | h6
    · unfold kS2aT at h2a; obtain ⟨h2q, _, _, _⟩ := h2a; unfold kbZ at hqlo h2q; omega
    · unfold kS2bT at h2b; obtain ⟨h2q, _, _⟩ := h2b; unfold kbZ at hqlo h2q; omega
    · unfold kS5T at h5; obtain ⟨h2q, _, _, _⟩ := h5; unfold kbZ at hqlo h2q; omega
    · unfold kS6T at h6; obtain ⟨h2q, _, _⟩ := h6; unfold kbZ at hqlo h2q; omega
  unfold kmvT
  rw [if_pos hS, if_neg hnot]

/-- `knext` at `Am` when `b ≤ w`. -/
theorem knext_Am_eq {k d r w : ℕ} (hge : kbb k d r ≤ w) :
    knext k d r KMove.Am w = ((w - kbb k d r : ℕ) : ℤ) := by
  have h : ((kbb k d r : ℕ) : ℤ) = 2 * (k : ℤ) * (d : ℤ) + (r : ℤ) := by
    unfold kbb; push_cast; ring
  simp only [knext]
  have h' : (w : ℤ) - (2 * (k : ℤ) * (d : ℤ) + (r : ℤ)) =
      (w : ℤ) - ((kbb k d r : ℕ) : ℤ) := by rw [h]
  rw [h']
  rw [Nat.cast_sub hge]

/-- `knext` at `Bm` when `a ≤ w`. -/
theorem knext_Bm_eq {k d r w : ℕ} (hk : 1 ≤ k) (hge : kba k d r ≤ w) :
    knext k d r KMove.Bm w = ((w - kba k d r : ℕ) : ℤ) := by
  have hkba : ((kba k d r : ℕ) : ℤ) = (2 * (k : ℤ) - 1) * (d : ℤ) + (r : ℤ) := by
    unfold kba
    rw [Nat.cast_add, Nat.cast_mul, k_cast_n2a hk]
  simp only [knext]
  rw [← hkba]
  rw [Nat.cast_sub hge]

/-- `knext` at `Am` is `< 0` when `w < b`. -/

theorem knext_Am_neg {k d r w : ℕ} (hlt : w < kbb k d r) :
    knext k d r KMove.Am w < 0 := by
  have h : ((kbb k d r : ℕ) : ℤ) = 2 * (k : ℤ) * (d : ℤ) + (r : ℤ) := by
    unfold kbb; push_cast; ring
  simp only [knext]
  have hw : (w : ℤ) < ((kbb k d r : ℕ) : ℤ) := by exact_mod_cast hlt
  rw [h] at hw
  omega

/-- `knext` at `Bm` is `< 0` when `w < a`. -/
theorem knext_Bm_neg {k d r w : ℕ} (hk : 1 ≤ k) (hlt : w < kba k d r) :
    knext k d r KMove.Bm w < 0 := by
  have hkba : ((kba k d r : ℕ) : ℤ) = (2 * (k : ℤ) - 1) * (d : ℤ) + (r : ℤ) := by
    unfold kba
    rw [Nat.cast_add, Nat.cast_mul, k_cast_n2a hk]
  simp only [knext]
  rw [← hkba]
  have hw : (w : ℤ) < ((kba k d r : ℕ) : ℤ) := by exact_mod_cast hlt
  omega

theorem kS_closed_Am {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    {c : ℤ} (h : w < kbb k d r ∨ (kSRowT k d r (w - kbb k d r) (-c) ∧ kbb k d r ≤ w)) :
    knext k d r KMove.Am w < 0 ∨
      (kSRowT k d r (knext k d r KMove.Am w).toNat (-c) ∧
        0 ≤ knext k d r KMove.Am w ∧ knext k d r KMove.Am w < (kQb k d r : ℤ)) := by
  rcases h with hlt | ⟨hS, hge⟩
  · exact Or.inl (knext_Am_neg hlt)
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [knext_Am_eq hge, Int.toNat_natCast]; exact hS
    · rw [knext_Am_eq hge]; exact Int.natCast_nonneg _
    · rw [knext_Am_eq hge]
      have : w - kbb k d r < kQb k d r := by
        have hb0 : 0 < kbb k d r := kbb_pos (by omega) hd
        omega
      exact_mod_cast this

theorem kS_closed_Bm {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    {c : ℤ} (h : w < kba k d r ∨ (kSRowT k d r (w - kba k d r) (-c) ∧ kba k d r ≤ w)) :
    knext k d r KMove.Bm w < 0 ∨
      (kSRowT k d r (knext k d r KMove.Bm w).toNat (-c) ∧
        0 ≤ knext k d r KMove.Bm w ∧ knext k d r KMove.Bm w < (kQb k d r : ℤ)) := by
  have hk1 : 1 ≤ k := by omega
  rcases h with hlt | ⟨hS, hge⟩
  · exact Or.inl (knext_Bm_neg hk1 hlt)
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [knext_Bm_eq hk1 hge, Int.toNat_natCast]; exact hS
    · rw [knext_Bm_eq hk1 hge]; exact Int.natCast_nonneg _
    · rw [knext_Bm_eq hk1 hge]
      have : w - kba k d r < kQb k d r := by
        have ha0 : 0 < kba k d r := kba_pos hk1 hd
        omega
      exact_mod_cast this

/-- `S`-closure for the chosen move. -/
theorem kS_closed {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (hS : kSRowT k d r w c) :
    knext k d r (kmvT k d r w c) w < 0 ∨
      (kSRowT k d r (knext k d r (kmvT k d r w c) w).toNat (-c) ∧
        0 ≤ knext k d r (kmvT k d r w c) w ∧
          knext k d r (kmvT k d r w c) w < (kQb k d r : ℤ)) := by
  rcases hS with h | h | h | h | h | h | h | h | h
  · rw [kS1_move h]; exact kS_closed_Am hk hd hwQ (kS1_dest hk hd hr h)
  · rw [kS2a_move h]; exact kS_closed_Bm hk hd hwQ (kS2a_dest hk hd hr h)
  · rw [kS2b_move h]; exact kS_closed_Bm hk hd hwQ (kS2b_dest hk hd hr h)
  · rw [kS3_move h]; exact kS_closed_Am hk hd hwQ (kS3_dest hk hd hr h)
  · rw [kS4_move h]; exact kS_closed_Am hk hd hwQ (kS4_dest hk hd hr h)
  · rw [kS5_move h]; exact kS_closed_Bm hk hd hwQ (kS5_dest hk hd hr h)
  · rw [kS6_move h]; exact kS_closed_Bm hk hd hwQ (kS6_dest hk hd hr h)
  · rw [kS7_move h]; exact kS_closed_Am hk hd hwQ (kS7_dest hk hd hr h)
  · rw [kS8_move h]; exact kS_closed_Am hk hd hwQ (kS8_dest hk hd hr h)

/-! ## `knext` at `Ap` and `Bp` -/

theorem knext_Ap_eq' (k d r w : ℕ) :
    knext k d r KMove.Ap w = ((w + kbb k d r : ℕ) : ℤ) := by
  unfold kbb; simp only [knext]; push_cast; ring

theorem knext_Bp_eq' {k d r w : ℕ} (hk : 1 ≤ k) :
    knext k d r KMove.Bp w = ((w + kba k d r : ℕ) : ℤ) := by
  have hkba : ((kba k d r : ℕ) : ℤ) = (2 * (k : ℤ) - 1) * (d : ℤ) + (r : ℤ) := by
    unfold kba
    rw [Nat.cast_add, Nat.cast_mul, k_cast_n2a hk]
  simp only [knext]
  rw [← hkba]
  push_cast
  ring

theorem kmvT_Am {k d r w : ℕ} {c : ℤ} (h : kSRowT k d r w c) (hn : ¬ kSBmT k d r w c) :
    kmvT k d r w c = KMove.Am := by
  unfold kmvT; rw [if_pos h, if_neg hn]

theorem kmvT_Bm {k d r w : ℕ} {c : ℤ} (h : kSRowT k d r w c) (hb : kSBmT k d r w c) :
    kmvT k d r w c = KMove.Bm := by
  unfold kmvT; rw [if_pos h, if_pos hb]

theorem kmvT_Bp {k d r w : ℕ} {c : ℤ} (h : ¬ kSRowT k d r w c) (hb : kPBpT k d r w c) :
    kmvT k d r w c = KMove.Bp := by
  unfold kmvT; rw [if_neg h, if_pos hb]

theorem kmvT_Ap {k d r w : ℕ} {c : ℤ} (h : ¬ kSRowT k d r w c) (hb : ¬ kPBpT k d r w c) :
    kmvT k d r w c = KMove.Ap := by
  unfold kmvT; rw [if_neg h, if_neg hb]

/-- Rank decrease for P states: the chosen move is up, `far > w`, `far < n`; if `far >= Qb` it
is a tail exit, else the rank strictly decreases. -/
theorem kT_rho_P {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hP : ¬ kSRowT k d r w c) :
    knext k d r (kmvT k d r w c) w < 0 ∨
      ((kQb k d r : ℤ) ≤ knext k d r (kmvT k d r w c) w ∧
        knext k d r (kmvT k d r w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ)) ∨
      (knext k d r (kmvT k d r w c) w < (kQb k d r : ℤ) ∧
        krhoT k d r (knext k d r (kmvT k d r w c) w).toNat (-c) < krhoT k d r w c) := by
  have hk1 : 1 ≤ k := by omega
  have hrho : krhoT k d r w c = 2 * kQb k d r - w := by
    unfold krhoT; rw [if_neg hP]
  have hbpos : 0 < kbb k d r := kbb_pos hk1 hd
  have hapos : 0 < kba k d r := kba_pos hk1 hd
  have hQb_lt_n : kQb k d r < 4 * k * (2 * k * d + r) - d := kQb_lt_n hk1 hd
  have hQb2 : kQb k d r ≤ 2 * kQb k d r := by omega
  by_cases hBp : kPBpT k d r w c
  · rw [kmvT_Bp hP hBp]
    have hfar : knext k d r KMove.Bp w = ((w + kba k d r : ℕ) : ℤ) := knext_Bp_eq' hk1
    rw [hfar]
    have hleg : w + kba k d r < 4 * k * (2 * k * d + r) - d := by
      have := kQb_add_a_lt_n (k := k) (d := d) (r := r) hk1 hd; omega
    have hgt : w < w + kba k d r := by omega
    by_cases hge : (kQb k d r : ℤ) ≤ ((w + kba k d r : ℕ) : ℤ)
    · exact Or.inr (Or.inl ⟨hge, by exact_mod_cast hleg⟩)
    · right; right
      have hltQ : ((w + kba k d r : ℕ) : ℤ) < (kQb k d r : ℤ) := by omega
      have hltQn : w + kba k d r < kQb k d r := by exact_mod_cast hltQ
      refine ⟨hltQ, ?_⟩
      have hto : (((w + kba k d r : ℕ) : ℤ)).toNat = w + kba k d r := Int.toNat_natCast _
      rw [hto]
      unfold krhoT
      rw [if_neg hP]
      by_cases hS' : kSRowT k d r (w + kba k d r) (-c)
      · rw [if_pos hS']
        omega
      · rw [if_neg hS']
        omega
  · rw [kmvT_Ap hP hBp]
    have hfar : knext k d r KMove.Ap w = ((w + kbb k d r : ℕ) : ℤ) := knext_Ap_eq' k d r w
    rw [hfar]
    have hleg : w + kbb k d r < 4 * k * (2 * k * d + r) - d := by
      have := kQb_add_b_lt_n (k := k) (d := d) (r := r) hk1 hd; omega
    have hgt : w < w + kbb k d r := by omega
    by_cases hge : (kQb k d r : ℤ) ≤ ((w + kbb k d r : ℕ) : ℤ)
    · exact Or.inr (Or.inl ⟨hge, by exact_mod_cast hleg⟩)
    · right; right
      have hltQ : ((w + kbb k d r : ℕ) : ℤ) < (kQb k d r : ℤ) := by omega
      have hltQn : w + kbb k d r < kQb k d r := by exact_mod_cast hltQ
      refine ⟨hltQ, ?_⟩
      have hto : (((w + kbb k d r : ℕ) : ℤ)).toNat = w + kbb k d r := Int.toNat_natCast _
      rw [hto]
      unfold krhoT
      rw [if_neg hP]
      by_cases hS' : kSRowT k d r (w + kbb k d r) (-c)
      · rw [if_pos hS']
        omega
      · rw [if_neg hS']
        omega

/-- Rank decrease for `S` states: down move exits or lands in `S` with smaller row `w`. -/
theorem kT_rho_S {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hS : kSRowT k d r w c) :
    knext k d r (kmvT k d r w c) w < 0 ∨
      ((kQb k d r : ℤ) ≤ knext k d r (kmvT k d r w c) w ∧
        knext k d r (kmvT k d r w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ)) ∨
      (knext k d r (kmvT k d r w c) w < (kQb k d r : ℤ) ∧
        krhoT k d r (knext k d r (kmvT k d r w c) w).toNat (-c) < krhoT k d r w c) := by
  have hk1 : 1 ≤ k := by omega
  have ha0 : 0 < kba k d r := kba_pos hk1 hd
  have hb0 : 0 < kbb k d r := kbb_pos hk1 hd
  have hrho : krhoT k d r w c = w := by unfold krhoT; rw [if_pos hS]
  have hmv : kmvT k d r w c = KMove.Am ∨ kmvT k d r w c = KMove.Bm := by
    unfold kmvT; rw [if_pos hS]; split_ifs <;> simp
  have hcl := kS_closed hk hd hr hwQ hS
  rcases hcl with hneg | ⟨hS', h0, hlt⟩
  · exact Or.inl hneg
  · right; right
    refine ⟨hlt, ?_⟩
    have hto : (knext k d r (kmvT k d r w c) w).toNat < w := by
      rcases hmv with hm | hm
      · rw [hm] at h0 hlt
        have hge : kbb k d r ≤ w := by
          have hcast : ((kbb k d r : ℕ) : ℤ) = 2 * (k : ℤ) * (d : ℤ) + (r : ℤ) := by
            unfold kbb; push_cast; ring
          have hwZ : ((w : ℕ) : ℤ) ≤ ((w : ℕ) : ℤ) := le_refl _
          simp only [knext] at h0
          have h0' : (2 * (k : ℤ) * (d : ℤ) + (r : ℤ)) ≤ (w : ℤ) := by omega
          have h0'' : ((2 * (k : ℤ) * (d : ℤ) + (r : ℤ)) : ℤ) ≤ ((w : ℕ) : ℤ) := h0'
          rw [← hcast] at h0''
          exact_mod_cast h0''
        rw [hm, knext_Am_eq hge, Int.toNat_natCast]
        omega
      · rw [hm] at h0 hlt
        have hge : kba k d r ≤ w := by
          have hcast : ((kba k d r : ℕ) : ℤ) = (2 * (k : ℤ) - 1) * (d : ℤ) + (r : ℤ) := by
            unfold kba
            rw [Nat.cast_add, Nat.cast_mul, k_cast_n2a hk1]
          simp only [knext] at h0
          have h0' : ((2 * (k : ℤ) - 1) * (d : ℤ) + (r : ℤ)) ≤ (w : ℤ) := by omega
          have h0'' : ((kba k d r : ℕ) : ℤ) ≤ ((w : ℕ) : ℤ) := by rw [hcast]; exact h0'
          exact_mod_cast h0''
        rw [hm, knext_Bm_eq hk1 hge, Int.toNat_natCast]
        omega
    unfold krhoT
    rw [if_pos hS', if_pos hS]
    exact hto

/-- Ranking condition of `kflow_bound_of_rank_tail` for `(kmvT, krhoT)`. -/
theorem kT_rho {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    ∀ w, w < kQb k d r → ∀ c, c = 1 ∨ c = -1 →
      knext k d r (kmvT k d r w c) w < 0 ∨
        ((kQb k d r : ℤ) ≤ knext k d r (kmvT k d r w c) w ∧
          knext k d r (kmvT k d r w c) w < ((4 * k * (2 * k * d + r) - d : ℕ) : ℤ)) ∨
        (knext k d r (kmvT k d r w c) w < (kQb k d r : ℤ) ∧
          krhoT k d r (knext k d r (kmvT k d r w c) w).toNat (-c) < krhoT k d r w c) := by
  intro w hwQ c hc
  by_cases hS : kSRowT k d r w c
  · exact kT_rho_S hk hd hr hwQ hc hS
  · exact kT_rho_P hk hd hwQ hc hS

/-! ## Closed form of `kwantT`: off cells and at cells -/

theorem kwantT_A_cond {k d r w : ℕ} {c : ℤ}
    (h : 1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
      kbcc k d r w + r < d ∧ c = keps (kbq k d r w)) :
    kwantT k d r w c = 1 := by
  unfold kwantT; rw [if_pos h]

/-- A-condition implies the state is an `A` cell. -/
theorem kcellA_of_want {k d r w : ℕ} {c : ℤ}
    (h : 1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
      kbcc k d r w + r < d ∧ c = keps (kbq k d r w)) :
    KIsCellA k d r w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hZk : kbZ k = 2 * k := rfl
  refine ⟨kbq k d r w, kbs k d r w, kbcc k d r w, h1, by omega,
    h3, by omega, ?_⟩
  have hw := kblock_repr k d r w
  have hA : kcellA k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) =
      kbq k d r w * kba k d r + (kbs k d r w * d + kbcc k d r w) := kcellA_eq _ _ _ _ _ _
  rw [hA, ← hw]

/-- B-condition implies the state is a `B` cell. -/
theorem kcellB_of_want {k d r w : ℕ} {c : ℤ}
    (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (h : kbZ k ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧
      kbq k d r w ≤ kbs k d r w + kbZ k ∧ kbs k d r w + 2 ≤ kbZ k ∧
      kbcc k d r w + r < d ∧
      ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1))) :
    KIsCellB k d r w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hqhi : kbq k d r w ≤ 2 * kbZ k - 2 := by omega
  have hslo : kbq k d r w - kbZ k ≤ kbs k d r w := by omega
  have hshi : kbs k d r w ≤ kbZ k - 2 := by omega
  have hcc : kbcc k d r w < d - r := by omega
  set t := 2 * kbZ k - 1 - kbq k d r w
  set j := kbZ k - 2 - kbs k d r w
  set l := d - r - 1 - kbcc k d r w
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 2 * k - 1 := by have hZk : kbZ k = 2 * k := rfl; omega
  have hj : j < t := by omega
  have hl : l < d - r := by omega
  refine ⟨t, j, l, ht1, ht2, hj, hl, ?_⟩
  have hB := kcellB_eq_blocks (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
    hk hd hr ht1 ht2 hj hl
  have hw := kblock_repr k d r w
  have heq : (2 * kbZ k - 1 - t) * kba k d r + ((kbZ k - 2 - j) * d + (d - r - 1 - l)) =
      kbq k d r w * kba k d r + (kbs k d r w * d + kbcc k d r w) := by
    have h2k : 2 * kbZ k - 1 - t = kbq k d r w := by omega
    have hj2 : kbZ k - 2 - j = kbs k d r w := by omega
    have hl2 : d - r - 1 - l = kbcc k d r w := by omega
    rw [h2k, hj2, hl2]
  rw [hB, heq]
  exact hw

theorem kpar_sub_add {a b : ℕ} (hb : b ≤ a) : (a - b) % 2 = (a + b) % 2 := by
  have h : a - b + b = a := Nat.sub_add_cancel hb
  have h1 : a + b = (a - b) + 2 * b := by omega
  rw [h1, Nat.add_mul_mod_self_left]

theorem kpar_add_mul {c m : ℕ} {x : ℕ} : (x + m * (2 * c)) % 2 = x % 2 := by
  have h : m * (2 * c) = 2 * (m * c) := by ring
  rw [h, Nat.add_mul_mod_self_left]

theorem keps_neg_one_iff {t : ℕ} : keps t = -1 ↔ t % 2 = 0 := by
  unfold keps
  by_cases h : t % 2 = 0 <;> simp [h]

theorem keps_one_iff {t : ℕ} : keps t = 1 ↔ t % 2 = 1 := by
  unfold keps
  by_cases h : t % 2 = 0
  · simp [h]
  · have h1 : t % 2 = 1 := by omega
    simp [h, h1]

theorem kpar_compl {k q : ℕ} (hk : 1 ≤ k) (hq : q ≤ 2 * kbZ k - 1) :
    (2 * kbZ k - 1 - q) % 2 = (q + 1) % 2 := by
  rw [kpar_sub_add hq]
  have he : 2 * kbZ k - 1 + q = (q + 1) + 2 * (kbZ k - 1) := by
    have hZ : kbZ k = 2 * k := rfl
    omega
  rw [he]
  exact Nat.add_mul_mod_self_left (q + 1) 2 (kbZ k - 1)

/-- `eps(2Z-1-q) = +1 ↔ q even`. -/
theorem keps_B_parity {k q : ℕ} (hk : 1 ≤ k) (hq : q ≤ 2 * kbZ k - 1) :
    keps (2 * kbZ k - 1 - q) = if q % 2 = 0 then (1 : ℤ) else -1 := by
  have hmod := kpar_compl (k := k) (hk := hk) (q := q) hq
  have hq2 : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
  rcases hq2 with hp | hp
  · rw [if_pos hp]
    have h1 : (q + 1) % 2 = 1 := by
      have : (q + 1) % 2 = (q % 2 + 1) % 2 := Nat.add_mod q 1 2
      omega
    exact keps_odd (by rw [hmod]; exact h1)
  · rw [if_neg (by omega)]
    have h0 : (q + 1) % 2 = 0 := by
      have : (q + 1) % 2 = (q % 2 + 1) % 2 := Nat.add_mod q 1 2
      omega
    exact keps_even (by rw [hmod]; exact h0)

/-- `eps(2Z-1-t)`: the `B`-cell sign in terms of `q`. -/
theorem kwantT_cellA_pos {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kwantT k d r (kcellA k d r t j l) (keps t) = 1 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kcellA_blocks hk hd hr ht2 hj hl
  apply kwantT_A_cond
  rw [bq, bs, bcc]
  have hZ : kbZ k = 2 * k := rfl
  refine ⟨ht, by omega, hj, by omega, rfl⟩

theorem kwantT_cellA_neg {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kwantT k d r (kcellA k d r t j l) (-(keps t)) = 0 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kcellA_blocks hk hd hr ht2 hj hl
  unfold kwantT
  rw [if_neg, if_neg]
  · intro h
    have hqZ : 2 * k ≤ t := by
      have hZ : kbZ k = 2 * k := rfl
      have h1 := h.1
      rw [bq] at h1; omega
    omega
  · intro h
    have hc := h.2.2.2.2
    rw [bq] at hc
    have hne : -(keps t) ≠ keps t := by
      have := keps_one_or_neg_one t
      rcases this with h1 | h1 <;> rw [h1] <;> norm_num
    exact hne hc

theorem kwantT_cellB_pos {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kwantT k d r (kcellB k d r t j l) (keps t) = 1 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kcellB_blocks hk hd hr ht ht2 hj hl
  have hZk : kbZ k = 2 * k := rfl
  unfold kwantT
  have hA : ¬ (1 ≤ kbq k d r (kcellB k d r t j l) ∧
      kbq k d r (kcellB k d r t j l) + 1 ≤ kbZ k ∧
      kbs k d r (kcellB k d r t j l) < kbq k d r (kcellB k d r t j l) ∧
      kbcc k d r (kcellB k d r t j l) + r < d ∧
      keps t = keps (kbq k d r (kcellB k d r t j l))) := by
    intro h
    have hq := h.2.1
    rw [bq] at hq
    omega
  rw [if_neg hA]
  rw [if_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bq]; omega
  · rw [bq]; omega
  · rw [bq, bs]; omega
  · rw [bs]; unfold kbZ; omega
  · rw [bcc]; omega
  · rw [bq]
    have hqle : 2 * kbZ k - 1 - t ≤ 2 * kbZ k - 1 := by omega
    have hpar := keps_B_parity (k := k) (hk := hk) (q := 2 * kbZ k - 1 - t) hqle
    have hqpar : (2 * kbZ k - 1 - t) % 2 = (t + 1) % 2 := by
      rw [kpar_sub_add (a := 2 * kbZ k - 1) (b := t) (by omega : t ≤ 2 * kbZ k - 1)]
      have he : 2 * kbZ k - 1 + t = (t + 1) + 2 * (kbZ k - 1) := by
        have hZ : 1 ≤ kbZ k := by unfold kbZ; omega
        have hsub : 2 * kbZ k = 2 * (kbZ k - 1) + 2 := by
          have : kbZ k = (kbZ k - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      rw [he, Nat.add_mul_mod_self_left]
    have hpt : ((t + 1) % 2 = 0) ↔ (t % 2 = 1) := by omega
    have hkp : keps t = if (2 * kbZ k - 1 - t) % 2 = 0 then (1 : ℤ) else -1 := by
      have hsub : 2 * kbZ k - 1 - (2 * kbZ k - 1 - t) = t := by omega
      rw [hsub] at hpar
      exact hpar
    rw [hkp]
    by_cases hp : (2 * kbZ k - 1 - t) % 2 = 0
    · rw [if_pos hp]
      exact Or.inl ⟨hp, rfl⟩
    · rw [if_neg hp]
      exact Or.inr ⟨by omega, rfl⟩

theorem kwantT_cellB_neg {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kwantT k d r (kcellB k d r t j l) (-(keps t)) = 0 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kcellB_blocks hk hd hr ht ht2 hj hl
  unfold kwantT
  have hA : ¬ (1 ≤ kbq k d r (kcellB k d r t j l) ∧
      kbq k d r (kcellB k d r t j l) + 1 ≤ kbZ k ∧
      kbs k d r (kcellB k d r t j l) < kbq k d r (kcellB k d r t j l) ∧
      kbcc k d r (kcellB k d r t j l) + r < d ∧
      -(keps t) = keps (kbq k d r (kcellB k d r t j l))) := by
    intro h
    have hq := h.2.1
    rw [bq] at hq
    have hZk : kbZ k = 2 * k := rfl
    omega
  have hB : ¬ (kbZ k ≤ kbq k d r (kcellB k d r t j l) ∧
      kbq k d r (kcellB k d r t j l) + 2 ≤ 2 * kbZ k ∧
      kbq k d r (kcellB k d r t j l) ≤ kbs k d r (kcellB k d r t j l) + kbZ k ∧
      kbs k d r (kcellB k d r t j l) + 2 ≤ kbZ k ∧
      kbcc k d r (kcellB k d r t j l) + r < d ∧
      ((kbq k d r (kcellB k d r t j l) % 2 = 0 ∧ -(keps t) = 1) ∨
        (kbq k d r (kcellB k d r t j l) % 2 = 1 ∧ -(keps t) = -1))) := by
    intro h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [bq] at h6
    have hqle : t ≤ 2 * kbZ k - 1 := by
      have hZk : kbZ k = 2 * k := rfl
      omega
    have hqpar := kpar_compl (k := k) (hk := hk) (q := t) hqle
    rcases h6 with ⟨hp, hc1⟩ | ⟨hp, hcn⟩
    · have hkt : keps t = -1 := by omega
      have ht0 : t % 2 = 0 := keps_neg_one_iff.mp hkt
      rw [hqpar] at hp
      omega
    · have hkt : keps t = 1 := by omega
      have ht1 : t % 2 = 1 := keps_one_iff.mp hkt
      rw [hqpar] at hp
      omega
  rw [if_neg hA, if_neg hB]

/-- `B` vanishes off cells: `kT_B_off`. -/
theorem kT_B_off {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    ∀ w, w < kQb k d r → ¬ KIsCellA k d r w → ¬ KIsCellB k d r w →
      kwantT k d r w 1 = 0 ∧ kwantT k d r w (-1) = 0 := by
  intro w hw hA hB
  have hk1 : 1 ≤ k := by omega
  have hzero : ∀ c : ℤ, kwantT k d r w c = 0 := by
    intro c
    unfold kwantT
    rw [if_neg, if_neg]
    · intro h; exact hB (kcellB_of_want hk1 hd hr h)
    · intro h; exact hA (kcellA_of_want h)
  exact ⟨hzero 1, hzero (-1)⟩

/-- At an `A` cell: `kT_B_A`. -/
theorem kT_B_A {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    ∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      kwantT k d r (kcellA k d r t j l) (keps t) ≤ 1 ∧
        kwantT k d r (kcellA k d r t j l) (-(keps t)) ≤ 0 := by
  intro t j l ht ht2 hj hl
  have hk1 : 1 ≤ k := by omega
  rw [kwantT_cellA_pos hk1 hd hr ht ht2 hj hl, kwantT_cellA_neg hk1 hd hr ht ht2 hj hl]
  norm_num

/-- At a `B` cell: `kT_B_B`. -/
theorem kT_B_B {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    ∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      kwantT k d r (kcellB k d r t j l) (keps t) ≤ 1 ∧
        kwantT k d r (kcellB k d r t j l) (-(keps t)) ≤ 0 := by
  intro t j l ht ht2 hj hl
  have hk1 : 1 ≤ k := by omega
  rw [kwantT_cellB_pos hk1 hd hr ht ht2 hj hl, kwantT_cellB_neg hk1 hd hr ht ht2 hj hl]
  norm_num

/-- G5 from the table: assuming only the tightness hypothesis `kTabTight`, every `IsKBits`
solution gets G5. -/
theorem kG5_of_tab {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) (htight : kTabTight k d r) :
    (∀ w, w < 4 * k * (2 * k * d + r) - d → ¬ KIsCellA k d r w →
        ¬ KIsCellB k d r w → kk w = 0) ∧
      (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
        kk (kcellA k d r t j l) = 0 ∨ kk (kcellA k d r t j l) = keps t) ∧
      (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
        kk (kcellB k d r t j l) = 0 ∨ kk (kcellB k d r t j l) = keps t) :=
  kG5_of_flow_tail hk hd hr hmr hcop hbits (kmvT k d r) (krhoT k d r) (kwantT k d r)
    (kT_leg hk hd) (kT_rho hk hd hr) htight
    (kT_B_off hk hd hr) (kT_B_A hk hd hr) (kT_B_B hk hd hr)


/-! The per-row tightness `kTabTight` is proved in `Conj3UK_TightAll` (`kTabTight_all`) from the
five branch modules `Conj3UK_TightSBm`, `Conj3UK_TightSAm`, `Conj3UK_TightPBp`,
`Conj3UK_TightApLo` and `Conj3UK_TightApHi`. -/

end Leaper

