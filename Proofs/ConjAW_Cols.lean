import Proofs.ConjAW_DefsG

namespace ConjAW

/-!
Column coordinates and first return for arbitrary `A`. With the short
step `aA = (A-1)*d + r`, the long step `bA = A*d + r`, and the period
`H = hgtA = (2*A-1)*d + 2*r`, the column walk, column heights, segment
specifications, and first-return statement below are the general forms
of the `A = 5` constants `4*d + r`, `5*d + r`, `9*d + 2*r`, and
`10*(5*d + r) - d`.
-/

/-- The short step `a = (A-1)*d + r`. -/
def aA (A d r : ℕ) : ℕ := (A - 1) * d + r

/-- The long step `b = A*d + r`. -/
def bA (A d r : ℕ) : ℕ := A * d + r

/-- The column period `H = a + b = (2*A-1)*d + 2*r`. -/
def hgtA (A d r : ℕ) : ℕ := (2 * A - 1) * d + 2 * r

theorem hgtA_eq_add (hA : 1 ≤ A) (d r : ℕ) : hgtA A d r = aA A d r + bA A d r := by
  unfold hgtA aA bA
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : 2 * (A' + 1) - 1 = 2 * A' + 1 := by omega
  rw [e]
  ring

/-- The number of vertices, `n = 2*A*b - d = A*H + (A-1)*d`. -/
def nVert (A d r : ℕ) : ℕ := 2 * A * bA A d r - d

theorem nVert_eq (hA : 1 ≤ A) (d r : ℕ) :
    nVert A d r = A * hgtA A d r + (A - 1) * d := by
  have h1 : 2 * A * bA A d r = A * hgtA A d r + (A - 1) * d + d := by
    unfold hgtA bA
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e : 2 * (A' + 1) - 1 = 2 * A' + 1 := by omega
    rw [e]
    ring
  unfold nVert
  omega

/-- Column coordinates `(v % H, v / H)`. -/
def coordW (H v : ℕ) : ℕ × ℕ := (v % H, v / H)

theorem coordW_eq {H u i : ℕ} (hu : u < H) : coordW H (u + H * i) = (u, i) := by
  simp [coordW, Nat.add_mul_div_left _ _ (show 0 < H by omega),
    Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]

/-- Explicit one-step column map: `(u + a) % (a + b)` equals `u - b` when
`b <= u`, and `u + a` otherwise. -/
theorem nextW {a b u : ℕ} (hu : u < a + b) :
    (u + a) % (a + b) = if b ≤ u then u - b else u + a := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

/-- Coordinate formula for a step of `+a`. -/
theorem addW {a b v : ℕ} (hp : 0 < a + b) :
    let H := a + b
    let u := v % H
    coordW H (v + a) = ((u + a) % H, v / H + if b ≤ u then 1 else 0) := by
  intro H u
  have hu : u < H := Nat.mod_lt _ hp
  have e : u + H * (v / H) = v := Nat.mod_add_div _ _
  have hn : (u + a) % H = if b ≤ u then u - b else u + a := nextW hu
  have hm := Nat.mod_lt (u + a) hp
  convert coordW_eq (i := v / H + if b ≤ u then 1 else 0) hm using 2
  dsimp [H] at *
  rw [Nat.mul_add, hn]
  split <;> simp <;> omega

/-- Coordinate formula for a step of `-b`. -/
theorem subW {a b v : ℕ} (hp : 0 < a + b) (hv : b ≤ v) :
    let H := a + b
    let u := v % H
    coordW H (v - b) = ((u + a) % H, v / H - if b ≤ u then 0 else 1) := by
  intro H u
  have h := addW (v := v) hp
  change coordW H (v + a) = ((u + a) % H, v / H + if b ≤ u then 1 else 0) at h
  have e : v + a = v - b + H := by dsimp [H]; omega
  rw [e] at h
  have hp' : 0 < H := hp
  simp only [coordW, Nat.add_mod_right, Nat.add_div_right _ hp', Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  change (v - b) / H = v / H - if b ≤ u then 0 else 1
  have hh := h.2
  by_cases c : b ≤ u
  · rw [if_pos c] at hh ⊢
    exact Nat.add_right_cancel hh
  · rw [if_neg c] at hh ⊢
    rw [← Nat.add_zero (v / H), ← hh, Nat.add_sub_cancel]

/-- Column height `w(u)`: `A + 1` for wide columns (`u < (A-1)*d`) and `A`
for narrow columns. -/
def heightW (A d r u : ℕ) : ℕ := if u < (A - 1) * d then A + 1 else A

theorem heightW_eq (A d r u : ℕ) : heightW A d r u = A ∨ heightW A d r u = A + 1 := by
  unfold heightW
  split <;> simp

/-- Height count: `u + H*i < nVert` if and only if `i < w(u)`, using
`nVert = A*H + (A-1)*d` and comparing `i` with `A`. -/
theorem heightW_count {A d r u i : ℕ} (hA : 2 ≤ A) (hu : u < hgtA A d r) :
    u + hgtA A d r * i < nVert A d r ↔ i < heightW A d r u := by
  have hn := nVert_eq (A := A) (by omega) d r
  have hHd : (A - 1) * d < hgtA A d r := by
    by_cases hd : d = 0
    · subst hd
      simp only [Nat.mul_zero] at *
      have hu2 : u < 2 * r := by
        have := hu
        simp [hgtA] at this ⊢
        omega
      simp [hgtA]
      omega
    · have hd1 : 0 < d := by omega
      have h1 : (2 * A - 1) * d = (A - 1) * d + A * d := by
        conv_lhs => rw [show (2 * A - 1) = (A - 1) + A by omega]
        rw [Nat.add_mul]
      have h2 : 0 < A * d := Nat.mul_pos (by omega) hd1
      unfold hgtA
      omega
  have hw : heightW A d r u = if u < (A - 1) * d then A + 1 else A := rfl
  rw [hw]
  by_cases h : u < (A - 1) * d
  · rw [if_pos h]
    constructor
    · intro hlt
      by_contra hi
      push_neg at hi
      have h1 : hgtA A d r * (A + 1) ≤ hgtA A d r * i := Nat.mul_le_mul_left _ hi
      have h2 : hgtA A d r * (A + 1) = A * hgtA A d r + hgtA A d r := by ring
      rw [hn] at hlt
      omega
    · intro hi
      have h1 : hgtA A d r * i ≤ hgtA A d r * A := Nat.mul_le_mul_left _ (by omega)
      have h2 : hgtA A d r * A = A * hgtA A d r := Nat.mul_comm _ _
      rw [hn]
      omega
  · rw [if_neg h]
    constructor
    · intro hlt
      by_contra hi
      push_neg at hi
      have h1 : hgtA A d r * A ≤ hgtA A d r * i := Nat.mul_le_mul_left _ hi
      have h2 : hgtA A d r * A = A * hgtA A d r := Nat.mul_comm _ _
      have h3 : (A - 1) * d ≤ u := by omega
      rw [hn] at hlt
      omega
    · intro hi
      have h1 : hgtA A d r * (i + 1) ≤ hgtA A d r * A := Nat.mul_le_mul_left _ hi
      have h2 : hgtA A d r * (i + 1) = hgtA A d r * i + hgtA A d r := by ring
      have h3 : hgtA A d r * A = A * hgtA A d r := Nat.mul_comm _ _
      rw [hn]
      omega

/-- Column walk: iterate `T(u) = (u + a) % H` starting from `x`. -/
def walkCol (A d r x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => (walkCol A d r x k + aA A d r) % hgtA A d r

theorem walkCol_zero (A d r x : ℕ) : walkCol A d r x 0 = x := rfl

theorem walkCol_succ (A d r x k : ℕ) :
    walkCol A d r x (k + 1) = (walkCol A d r x k + aA A d r) % hgtA A d r := rfl

/-- Closed form for the column walk: `u_k = (x + k*a) % H`. -/
theorem walkCol_mod {A d r x : ℕ} (hx : x < hgtA A d r) (k : ℕ) :
    walkCol A d r x k = (x + k * aA A d r) % hgtA A d r := by
  induction k with
  | zero =>
    simp only [walkCol, Nat.zero_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hx).symm
  | succ k ih =>
    rw [walkCol_succ, ih]
    have e : x + (k + 1) * aA A d r = (x + k * aA A d r) + aA A d r := by ring
    rw [e]
    have h1 := Nat.add_mod (x + k * aA A d r) (aA A d r) (hgtA A d r)
    simpa [Nat.mod_mod] using h1.symm

theorem walkCol_lt {A d r x k : ℕ} (hA : 2 ≤ A) (hd : 0 < d) (hx : x < d) :
    ∀ k, 0 < k → walkCol A d r x k < hgtA A d r := by
  intro k hk
  have hx' : x < hgtA A d r := by
    unfold hgtA
    have h1 : 1 ≤ 2 * A - 1 := by omega
    have h2 : (2 * A - 1) * d ≥ 1 * d := Nat.mul_le_mul_right d h1
    omega
  rw [walkCol_mod hx']
  apply Nat.mod_lt
  unfold hgtA
  have h1 : 1 ≤ 2 * A - 1 := by omega
  have h2 : (2 * A - 1) * d ≥ 1 * d := Nat.mul_le_mul_right d h1
  omega

/-- Segment length `L = 2*A - 1 + 2*beta`, where `beta = 1` if `d <= x + r`
and `0` otherwise: length `2*A - 1` for S segments and `2*A + 1` for
B segments. -/
def segLen (A d r x : ℕ) : ℕ := 2 * A - 1 + 2 * (if d ≤ x + r then 1 else 0)

/-- Column specification `spec(u) = (w(u), w(Tu), c(u))`, where `c(u) = 1`
if `b <= u` and `0` otherwise. -/
def specAtW (A d r u : ℕ) : ℕ × ℕ × ℕ :=
  (heightW A d r u, heightW A d r ((u + aA A d r) % hgtA A d r),
    if bA A d r ≤ u then 1 else 0)

/-- The four segment specifications
`D = (A+1, A, 0)`, `E = (A, A+1, 1)`, `U = (A, A, 0)`, and `V = (A, A, 1)`. -/
def specD (A : ℕ) : ℕ × ℕ × ℕ := (A + 1, A, 0)
def specE (A : ℕ) : ℕ × ℕ × ℕ := (A, A + 1, 1)
def specU (A : ℕ) : ℕ × ℕ × ℕ := (A, A, 0)
def specV (A : ℕ) : ℕ × ℕ × ℕ := (A, A, 1)

/-- `n` repetitions of `(E, D)`, the common suffix of segment words. -/
def edPairs (A n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.replicate n [specE A, specD A]).flatten

theorem edPairs_length (A n : ℕ) : (edPairs A n).length = 2 * n := by
  unfold edPairs
  rw [List.length_flatten]
  simp [Nat.mul_comm]

/-- Segment specification word: `D U (VU)^beta (ED)^(A-2) E`, where
`beta = 1` for B segments and `0` for S segments. -/
def segSpecs (A : ℕ) (big : Bool) : List (ℕ × ℕ × ℕ) :=
  specD A :: specU A :: (if big then [specV A, specU A] else []) ++ edPairs A (A - 2) ++ [specE A]

theorem segSpecs_length (A : ℕ) (hA : 2 ≤ A) (big : Bool) :
    (segSpecs A big).length = 2 * A - 1 + 2 * (if big then 1 else 0) := by
  unfold segSpecs
  rw [List.length_append, List.length_append, edPairs_length]
  cases big <;> simp <;> omega

/-- One step of the column walk: subtract `b` when `b <= u_k`, and add `a`
otherwise. -/
theorem walkCol_stepF {A d r x k : ℕ} (hA : 2 ≤ A) (hx : x < hgtA A d r) :
    walkCol A d r x (k + 1) =
      if bA A d r ≤ walkCol A d r x k then walkCol A d r x k - bA A d r
      else walkCol A d r x k + aA A d r := by
  have hH : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
  have hmod : walkCol A d r x k = (x + k * aA A d r) % hgtA A d r := walkCol_mod hx k
  have hlt : walkCol A d r x k < hgtA A d r := by
    rw [hmod]; exact Nat.mod_lt _ (by omega)
  have hlt2 : walkCol A d r x k < aA A d r + bA A d r := by omega
  rw [walkCol_succ, hH, nextW hlt2]


theorem aux_bounds {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d) :
    x < hgtA A d r ∧ (A - 1) * d ≤ hgtA A d r ∧
    A * d = (A - 1) * d + d ∧ 0 < d ∧
    (∀ j : ℕ, j ≤ A - 1 + (if d ≤ x + r then 1 else 0) →
      j * d ≤ (A - 1) * d + (x + r)) := by
  have hHd : 0 < d := by omega
  have hAd : A * d = (A - 1) * d + d := by
    conv_lhs => rw [show A = (A - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have hxH : x < hgtA A d r := by
    unfold hgtA
    have h1 : (2 * A - 1) * d ≥ d := by
      have := Nat.mul_le_mul_right d (show 1 ≤ 2 * A - 1 by omega)
      simpa using this
    omega
  have hle : (A - 1) * d ≤ hgtA A d r := by
    have h1 : (A - 1) * d ≤ (2 * A - 1) * d :=
      Nat.mul_le_mul_right d (show A - 1 ≤ 2 * A - 1 by omega)
    unfold hgtA
    omega
  refine ⟨hxH, hle, hAd, hHd, ?_⟩
  intro j hj
  by_cases hβ : d ≤ x + r
  · rw [if_pos hβ] at hj
    have h1 : j * d ≤ (A - 1 + 1) * d := Nat.mul_le_mul_right d hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · rw [if_neg hβ] at hj
    have h1 : j * d ≤ (A - 1) * d := Nat.mul_le_mul_right d hj
    omega


theorem walkCol_even_odd {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d) :
    (∀ j, 1 ≤ j → j ≤ A - 1 + (if d ≤ x + r then 1 else 0) →
      walkCol A d r x (2 * j) = hgtA A d r + x - j * d) ∧
    (∀ j, 2 * j + 1 ≤ segLen A d r x →
      walkCol A d r x (2 * j + 1) = x + aA A d r - j * d) := by
  obtain ⟨hxH, hleH, hAd, hd0, hbound⟩ := aux_bounds hA hx hr
  have hH : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  -- key numeric facts at level j
  have hodd_lt : ∀ j, x + aA A d r - j * d < bA A d r := by
    intro j
    rw [ha, hb]
    by_cases hj : j * d ≥ d
    · omega
    · have hjd : j * d < d := by omega
      have hx2 : x + ((A - 1) * d + r) - j * d < A * d + r := by omega
      exact hx2
  have heven_ge : ∀ j, j ≤ A - 1 + (if d ≤ x + r then 1 else 0) →
      bA A d r ≤ hgtA A d r + x - j * d := by
    intro j hj
    have hb2 := hbound j hj
    rw [hH, ha, hb]
    omega
  have hstep := fun k => walkCol_stepF (A := A) (d := d) (r := r) (x := x) (k := k) hA hxH
  -- induction package
  have hP : ∀ j, (1 ≤ j → j ≤ A - 1 + (if d ≤ x + r then 1 else 0) →
        walkCol A d r x (2 * j) = hgtA A d r + x - j * d) ∧
      (2 * j + 1 ≤ segLen A d r x →
        walkCol A d r x (2 * j + 1) = x + aA A d r - j * d) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun h1 => by omega, ?_⟩
      intro _
      have e := hstep 0
      rw [show walkCol A d r x 0 = x from rfl] at e
      rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by omega]
      rw [e, if_neg (by rw [hb]; omega : ¬ bA A d r ≤ x)]
      simp
    | succ j ih =>
      obtain ⟨ihE, ihO⟩ := ih
      constructor
      · intro hj1 hjb
        have hoddj : walkCol A d r x (2 * j + 1) = x + aA A d r - j * d := by
          apply ihO
          unfold segLen at *
          omega
        have h2 : (2 * (j + 1) : ℕ) = (2 * j + 1) + 1 := by ring
        rw [h2, hstep (2 * j + 1), hoddj, if_neg (by have h := hodd_lt j; omega)]
        have e1 : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
        have hb2 : (j + 1) * d ≤ (A - 1) * d + (x + r) := hbound (j + 1) hjb
        rw [hH, ha, e1]
        omega
      · intro hjL
        have hoddj : walkCol A d r x (2 * j + 1) = x + aA A d r - j * d := by
          apply ihO
          omega
        have h2 : (2 * (j + 1) + 1 : ℕ) = (2 * j + 1) + 1 + 1 := by ring
        rw [h2, hstep (2 * j + 1 + 1)]
        have hev : walkCol A d r x (2 * j + 1 + 1) = hgtA A d r + x - (j + 1) * d := by
          have e1 : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
          have hjb0 : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
            have hc1 : (if d ≤ x + r then 1 else 0) ≤ 1 := by split <;> omega
            have hjL2 := hjL
            unfold segLen at hjL2
            omega
          have hb2 : j * d ≤ (A - 1) * d + (x + r) := hbound j hjb0
          rw [hstep (2 * j + 1), hoddj, if_neg (by have h := hodd_lt j; omega)]
          rw [e1]
          have h2a : 2 * aA A d r = hgtA A d r - d := by
            rw [hH, ha, hb]
            have hAd2 : A * d = (A - 1) * d + d := hAd
            omega
          omega
        have hjb2 : j + 1 ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
          have hc1 : (if d ≤ x + r then 1 else 0) ≤ 1 := by split <;> omega
          have hjL2 := hjL
          unfold segLen at hjL2
          omega
        rw [hev]
        have hcond : bA A d r ≤ hgtA A d r + x - (j + 1) * d := heven_ge (j + 1) hjb2
        rw [if_pos hcond]
        have e1 : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
        have hb2 : bA A d r = A * d + r := rfl
        rw [e1, hb2, hH, ha]
        omega
  exact ⟨fun j hj1 hjb => (hP j).1 hj1 hjb, fun j hj => (hP j).2 hj⟩

/-- First return: for `0 < k < L`, the column `u_k` lies outside `[0, d)`,
and `u_L = (x + r) % d`. -/
theorem first_return {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d) :
    (∀ k, 0 < k → k < segLen A d r x → d ≤ walkCol A d r x k) ∧
    walkCol A d r x (segLen A d r x) = (x + r) % d := by
  obtain ⟨hxH, hleH, hAd, hd0, hbound⟩ := aux_bounds hA hx hr
  obtain ⟨hE, hO⟩ := walkCol_even_odd hA hx hr
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hL : segLen A d r x = 2 * A - 1 + 2 * (if d ≤ x + r then 1 else 0) := rfl
  constructor
  · intro k hk0 hkL
    by_cases hke : Even k
    · obtain ⟨j, hjk⟩ := hke
      have hkj : k = 2 * j := by omega
      subst hkj
      have hj1 : 1 ≤ j := by omega
      have hjb : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
        rw [hL] at hkL; omega
      rw [hE j hj1 hjb]
      have hb2 := hbound j hjb
      have hH2 : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
      have h2Am1 : (2 * A - 1) * d = A * d + (A - 1) * d := by
        conv_lhs => rw [show (2 * A - 1) = A + (A - 1) by omega]
        rw [Nat.add_mul, hAd]
      have hjd : j * d ≤ (A - 1) * d + x + r := by omega
      have hAm1 : (A - 1) * d ≤ A * d := by
        have := Nat.mul_le_mul_right d (show A - 1 ≤ A by omega)
        omega
      omega
    · obtain ⟨j, hjk⟩ : ∃ j, k = 2 * j + 1 := by
        obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
        exact ⟨j, by omega⟩
      subst hjk
      rw [hO j (by omega)]
      have hjb : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
        rw [hL] at hkL; omega
      have hb2 := hbound j hjb
      rw [ha]
      have hc1 : (if d ≤ x + r then 1 else 0) ≤ 1 := by split <;> omega
      by_cases hβ : d ≤ x + r
      · have hjA : j ≤ A - 1 := by
          have hkL2 := hkL
          rw [hL] at hkL2
          omega
        have h1 : j * d ≤ (A - 1) * d := Nat.mul_le_mul_right d hjA
        omega
      · have hjA2 : j ≤ A - 2 := by
          have hkL2 := hkL
          rw [hL, if_neg hβ] at hkL2
          omega
        have h1 : j * d ≤ (A - 2) * d := Nat.mul_le_mul_right d hjA2
        have e : (A - 2) * d + d = (A - 1) * d := by
          conv_rhs => rw [show (A - 1) = (A - 2) + 1 by omega]
          rw [Nat.add_mul, Nat.one_mul]
        omega
  · -- final column: L odd
    have hLodd : segLen A d r x = 2 * (A - 1 + (if d ≤ x + r then 1 else 0)) + 1 := by
      rw [hL]; omega
    rw [hLodd, hO _ (by omega)]
    by_cases hβ : d ≤ x + r
    · rw [if_pos hβ] at *
      have e1 : (A - 1 + 1) * d = (A - 1) * d + d := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : x + aA A d r - (A - 1 + 1) * d = x + r - d := by
        rw [ha, e1]; omega
      have e3 : (x + r) % d = x + r - d := by
        rw [Nat.mod_eq_sub_mod hβ, Nat.mod_eq_of_lt (by omega)]
      rw [e2, e3]
    · rw [if_neg hβ] at *
      have e2 : x + aA A d r - (A - 1 + 0) * d = x + r := by
        have e : (A - 1 + 0) * d = (A - 1) * d := by rw [Nat.add_zero]
        rw [ha, e]; omega
      have e3 : (x + r) % d = x + r := Nat.mod_eq_of_lt (by omega)
      rw [e2, e3]


/-- One more `(E, D)` pair at the front:
`edPairs A (n + 1) = [specE A, specD A] ++ edPairs A n`. -/
theorem edPairs_succ (A n : ℕ) :
    edPairs A (n + 1) = [specE A, specD A] ++ edPairs A n := by
  simp [edPairs, List.replicate_succ]

theorem edPairs_get (A n i : ℕ) (hi : i < 2 * n) :
    (edPairs A n)[i]? = some (if Even i then specE A else specD A) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [edPairs_succ]
    rcases i with _ | _ | i
    · simp
    · simp
    · have h := ih (i := i) (by omega)
      rw [List.getElem?_append_right (by simp : ([specE A, specD A] : List _).length ≤ i + 2)]
      simp only [List.length_cons, List.length_nil]
      rw [show i + 2 - 2 = i by omega, h]
      by_cases he : Even i
      · have hev : Even i := he
        obtain ⟨m, hm⟩ := he
        have he2 : Even (i + 2) := ⟨m + 1, by omega⟩
        simp [hev, he2]
      · have he2 : ¬ Even (i + 2) := by
          intro hh
          obtain ⟨m, hm⟩ := hh
          apply he
          exact ⟨m - 1, by omega⟩
        simp [he, he2]

theorem segSpecs_get {A : ℕ} {big : Bool} {k : ℕ} (hA : 2 ≤ A)
    (hk : k < 2 * A - 1 + 2 * (if big then 1 else 0)) :
    (segSpecs A big)[k]? = some (if k = 0 then specD A
      else if k = 1 then specU A
      else if (big ∧ k = 2) then specV A
      else if (big ∧ k = 3) then specU A
      else if k = (2 * A - 1 + 2 * (if big then 1 else 0)) - 1 then specE A
      else if Even (k - (2 + 2 * (if big then 1 else 0))) then specE A else specD A) := by
  have hA : 2 ≤ A ∨ A < 2 := by omega
  cases big with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hk ⊢
    by_cases hk0 : k = 0
    · subst hk0; simp [segSpecs]
    by_cases hk1 : k = 1
    · subst hk1; simp [segSpecs]
    have happ : (segSpecs A false)[k]? = (edPairs A (A - 2) ++ [specE A])[k - 2]? := by
      have h2 : k - 1 - 1 = k - 2 := by omega
      have hk1' : ¬ k - 1 = 0 := by omega
      simp [segSpecs, List.getElem?_cons, hk0, hk1, hk1', h2]
    rw [happ]
    by_cases hke : k - 2 < (edPairs A (A - 2)).length
    · rw [edPairs_length] at hke
      rw [List.getElem?_append_left (by rw [edPairs_length]; omega), edPairs_get A (A - 2) _ (by omega)]
      have hne : ¬ (k = 2 * A - 1 - 1) := by omega
      simp only [hk0, hk1, ↓reduceIte, hne, Bool.false_eq_true, false_and, ↓reduceIte]
      split <;> simp_all
    · rw [edPairs_length] at hke
      have heq : k - 2 = (edPairs A (A - 2)).length := by
        rw [edPairs_length]; omega
      rw [List.getElem?_append_right (by omega : (edPairs A (A - 2)).length ≤ k - 2), heq]
      have hlast : k = 2 * A - 1 - 1 := by omega
      have hA2 : 2 ≤ A := by omega
      simp [hk0, hk1, hlast, show ¬ (2 * A - 1 - 1 : ℕ) = 0 by omega, show ¬ (2 * A - 1 - 1 : ℕ) = 1 by omega]
  | true =>
    simp only [↓reduceIte] at hk ⊢
    by_cases hk0 : k = 0
    · subst hk0; simp [segSpecs]
    by_cases hk1 : k = 1
    · subst hk1; simp [segSpecs]
    by_cases hk2 : k = 2
    · subst hk2; simp [segSpecs]
    by_cases hk3 : k = 3
    · subst hk3; simp [segSpecs]
    have happ : (segSpecs A true)[k]? = (edPairs A (A - 2) ++ [specE A])[k - 4]? := by
      have h4 : 4 ≤ k := by omega
      have hpre : ([specD A, specU A, specV A, specU A] : List _).length = 4 := by simp
      simp only [segSpecs, ↓reduceIte]
      rw [List.append_assoc]
      rw [List.getElem?_append_right (l₁ := [specD A, specU A, specV A, specU A]) (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
    rw [happ]
    by_cases hke : k - 4 < (edPairs A (A - 2)).length
    · rw [edPairs_length] at hke
      rw [List.getElem?_append_left (by rw [edPairs_length]; omega), edPairs_get A (A - 2) _ (by omega)]
      have hne : ¬ (k = 2 * A - 1 + 2 * 1 - 1) := by omega
      have hm : 2 + 2 * (1 : ℕ) = 4 := by norm_num
      simp only [hk0, hk1, hk2, hk3, ↓reduceIte, hne, hm]
      split <;> simp_all
    · rw [edPairs_length] at hke
      have heq : k - 4 = (edPairs A (A - 2)).length := by
        rw [edPairs_length]; omega
      rw [List.getElem?_append_right (by omega : (edPairs A (A - 2)).length ≤ k - 4), heq]
      have hlast : k = 2 * A - 1 + 2 * 1 - 1 := by omega
      simp [hk0, hk1, hk2, hk3, hlast, show ¬ (2 * A - 1 + 2 * 1 - 1 : ℕ) = 0 by omega, show ¬ (2 * A - 1 + 2 * 1 - 1 : ℕ) = 1 by omega, show ¬ (2 * A - 1 + 2 * 1 - 1 : ℕ) = 2 by omega, show ¬ (2 * A - 1 + 2 * 1 - 1 : ℕ) = 3 by omega, show ¬ (2 * A - 1 = 0) by omega, show ¬ (A = 1) by omega, show ¬ (2 * A = 3) by omega]

theorem hbound' {A d r x j : ℕ} (hj : j ≤ A - 1 + (if d ≤ x + r then 1 else 0)) :
    j * d ≤ (A - 1) * d + (x + r) := by
  by_cases hβ : d ≤ x + r
  · rw [if_pos hβ] at hj
    have h1 : j * d ≤ (A - 1 + 1) * d := Nat.mul_le_mul_right d hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · rw [if_neg hβ] at hj
    have h1 : j * d ≤ (A - 1) * d := Nat.mul_le_mul_right d hj
    omega

theorem hxH' {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) : x < hgtA A d r := by
  unfold hgtA
  have h1 : d ≤ (2 * A - 1) * d := by
    have := Nat.mul_le_mul_right d (show 1 ≤ 2 * A - 1 by omega)
    simpa using this
  omega

theorem heven_h {A d r x j : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hj : j ≤ A - 1 + (if d ≤ x + r then 1 else 0)) :
    heightW A d r (hgtA A d r + x - j * d) = A := by
  have hb2 := hbound' hj
  have hnc : ¬ hgtA A d r + x - j * d < (A - 1) * d := by
    have hHeq : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
    have hsplit : (2 * A - 1) * d = A * d + (A - 1) * d := by
      conv_lhs => rw [show (2 * A - 1) = A + (A - 1) by omega]
      rw [Nat.add_mul]
    have hAd : (A - 1) * d ≤ A * d := Nat.mul_le_mul_right d (by omega)
    omega
  unfold heightW
  rw [if_neg hnc]

theorem hodd_h {A d r x j : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hj : 1 + (if d ≤ x + r then 1 else 0) ≤ j) :
    heightW A d r (x + aA A d r - j * d) = A + 1 := by
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hdpos : 0 < d := by omega
  have hge1 : d ≤ (A - 1) * d := by
    have h1 := Nat.mul_le_mul_right d (show 1 ≤ A - 1 by omega)
    simpa using h1
  have hpc : x + aA A d r - j * d < (A - 1) * d := by
    by_cases hβ : d ≤ x + r
    · rw [if_pos hβ] at hj
      have h1 : 2 * d ≤ j * d := by
        have h2 := Nat.mul_le_mul_right d hj
        have e : (1 + 1) * d = 2 * d := by ring
        rw [e] at h2; exact h2
      rw [ha]
      have hxr : x + r < 2 * d := by omega
      have esum : x + ((A - 1) * d + r) = (A - 1) * d + (x + r) := by ring
      rw [esum]
      have hjd : x + r < j * d := Nat.lt_of_lt_of_le hxr h1
      omega
    · rw [if_neg hβ] at hj
      have h1 : d ≤ j * d := by
        have := Nat.mul_le_mul_right d hj
        simpa using this
      rw [ha]
      have hxr : x + r < d := by omega
      have esum : x + ((A - 1) * d + r) = (A - 1) * d + (x + r) := by ring
      rw [esum]
      have hjd : x + r < j * d := Nat.lt_of_lt_of_le hxr h1
      omega
  unfold heightW
  rw [if_pos hpc]

theorem hodd_h1 {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hβ : d ≤ x + r) :
    heightW A d r (x + aA A d r - 1 * d) = A := by
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hnc : ¬ x + aA A d r - 1 * d < (A - 1) * d := by
    rw [ha]; omega
  unfold heightW
  rw [if_neg hnc]

theorem T_even {A d r x j : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hj : j ≤ A - 1 + (if d ≤ x + r then 1 else 0)) :
    (hgtA A d r + x - j * d + aA A d r) % hgtA A d r = x + aA A d r - j * d := by
  have hb2 := hbound' hj
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hHeq : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
  have hsplit : (2 * A - 1) * d = A * d + (A - 1) * d := by
    conv_lhs => rw [show (2 * A - 1) = A + (A - 1) by omega]
    rw [Nat.add_mul]
  have hAd : A * d = (A - 1) * d + d := by
    conv_lhs => rw [show A = (A - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have hjd_le : j * d ≤ x + aA A d r := by rw [ha]; omega
  have hsum : hgtA A d r + x - j * d + aA A d r = (x + aA A d r - j * d) + hgtA A d r := by
    rw [ha] at hjd_le ⊢; omega
  rw [hsum, Nat.add_mod_right]
  apply Nat.mod_eq_of_lt
  rw [ha, hHeq]; omega

theorem T_odd {A d r x j : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hj : j ≤ A - 1 + (if d ≤ x + r then 1 else 0)) :
    (x + aA A d r - j * d + aA A d r) % hgtA A d r = hgtA A d r + x - (j + 1) * d := by
  have hb2 := hbound' hj
  have hAd0 : A * d = (A - 1) * d + d := by
    conv_lhs => rw [show A = (A - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have hH : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  have hltb : x + aA A d r - j * d < bA A d r := by
    rw [ha, hb]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.zero_mul, Nat.sub_zero]; omega
    · have h1 : d ≤ j * d := by
        have := Nat.mul_le_mul_right d (show 1 ≤ j by omega)
        simpa using this
      omega
  have hltH : x + aA A d r - j * d < aA A d r + bA A d r := by omega
  rw [hH, nextW hltH, if_neg (by omega : ¬ bA A d r ≤ x + aA A d r - j * d)]
  have e1 : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
  rw [e1, ha, hb]
  have hAd : A * d = (A - 1) * d + d := by
    conv_lhs => rw [show A = (A - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem specAtW_zero {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d) :
    specAtW A d r x = (A + 1, A, 0) := by
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  have hHeq : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
  have hxH : x < hgtA A d r := hxH' (r := r) hA hx
  have h1 : heightW A d r x = A + 1 := by
    have hle : d ≤ (A - 1) * d := by
      have := Nat.mul_le_mul_right d (show 1 ≤ A - 1 by omega)
      simpa using this
    unfold heightW
    rw [if_pos (by omega : x < (A - 1) * d)]
  have h2 : (x + aA A d r) % hgtA A d r = x + aA A d r := by
    apply Nat.mod_eq_of_lt
    have hH2 : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
    have hle : x + aA A d r < d + aA A d r := by omega
    have hle2 : d + aA A d r ≤ aA A d r + bA A d r := by
      rw [ha, hb]
      have hAd : (A - 1) * d + d ≤ A * d := by
        conv_rhs => rw [show A = (A - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have h3 : heightW A d r (x + aA A d r) = A := by
    have hnc : ¬ x + aA A d r < (A - 1) * d := by
      rw [ha]
      have esum : x + ((A - 1) * d + r) = (A - 1) * d + (x + r) := by ring
      rw [esum]; omega
    unfold heightW
    rw [if_neg hnc]
  have h4 : ¬ bA A d r ≤ x := by
    rw [hb]
    have hge : d ≤ A * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  simp [specAtW, h1, h2, h3, h4]

theorem specAtW_one {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d) :
    specAtW A d r (walkCol A d r x 1) = (A, A, 0) := by
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  have hHeq : hgtA A d r = (2 * A - 1) * d + 2 * r := rfl
  have hw1 : walkCol A d r x 1 = x + aA A d r := by
    have h := specAtW_zero hA hx hr
    rw [walkCol_succ]
    show (walkCol A d r x 0 + aA A d r) % hgtA A d r = x + aA A d r
    rw [show walkCol A d r x 0 = x from rfl]
    apply Nat.mod_eq_of_lt
    have hsplit : (2 * A - 1) * d = A * d + (A - 1) * d := by
      conv_lhs => rw [show (2 * A - 1) = A + (A - 1) by omega]
      rw [Nat.add_mul]
    have hH2 : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
    rw [hH2]
    have hle : x + aA A d r < d + aA A d r := by omega
    have hle2 : d + aA A d r ≤ aA A d r + bA A d r := by
      rw [ha, hb]
      have hAd : (A - 1) * d + d ≤ A * d := by
        conv_rhs => rw [show A = (A - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  rw [hw1]
  have h3 : heightW A d r (x + aA A d r) = A := by
    have hnc : ¬ x + aA A d r < (A - 1) * d := by
      rw [ha]
      have esum : x + ((A - 1) * d + r) = (A - 1) * d + (x + r) := by ring
      rw [esum]; omega
    unfold heightW
    rw [if_neg hnc]
  have h2 : (x + aA A d r + aA A d r) % hgtA A d r = x + 2 * aA A d r := by
    rw [show x + aA A d r + aA A d r = x + 2 * aA A d r by ring]
    apply Nat.mod_eq_of_lt
    have hH2 : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
    have hAd : A * d = (A - 1) * d + d := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    rw [hH2, ha, hb]
    omega
  have h5 : heightW A d r (x + 2 * aA A d r) = A := by
    have hnc : ¬ x + 2 * aA A d r < (A - 1) * d := by
      rw [ha]
      have esum : x + 2 * ((A - 1) * d + r) = (A - 1) * d + (x + (A - 1) * d + 2 * r) := by ring
      rw [esum]; omega
    unfold heightW
    rw [if_neg hnc]
  have h4 : ¬ bA A d r ≤ x + aA A d r := by
    rw [ha, hb]
    have hAd : A * d = (A - 1) * d + d := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  simp [specAtW, h2, h3, h5, h4]

theorem specAtW_even {A d r x j : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hj1 : 1 ≤ j) (hj : j ≤ A - 1 + (if d ≤ x + r then 1 else 0)) :
    specAtW A d r (walkCol A d r x (2 * j)) =
      (A, heightW A d r (x + aA A d r - j * d), 1) := by
  obtain ⟨hE, hO⟩ := walkCol_even_odd hA hx hr
  rw [hE j hj1 hj]
  have h1 : heightW A d r (hgtA A d r + x - j * d) = A := heven_h hA hx hr hj
  have h2 := T_even hA hx hr hj
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  have hH : hgtA A d r = aA A d r + bA A d r := hgtA_eq_add (by omega) d r
  have hb2 := hbound' hj
  have hge : bA A d r ≤ hgtA A d r + x - j * d := by
    rw [hH, ha, hb]; omega
  simp [specAtW, h1, h2, hge]

theorem specAtW_odd {A d r x j : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hj : 2 * j + 1 < segLen A d r x) :
    specAtW A d r (walkCol A d r x (2 * j + 1)) =
      (heightW A d r (x + aA A d r - j * d), A, 0) := by
  obtain ⟨hE, hO⟩ := walkCol_even_odd hA hx hr
  have hL : segLen A d r x = 2 * A - 1 + 2 * (if d ≤ x + r then 1 else 0) := rfl
  have hjb1 : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
    rw [hL] at hj; omega
  have hjb2 : j + 1 ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by
    rw [hL] at hj; omega
  rw [hO j (by omega : 2 * j + 1 ≤ segLen A d r x)]
  have h2 := T_odd hA hx hr hjb1
  have h1 : heightW A d r (hgtA A d r + x - (j + 1) * d) = A := heven_h hA hx hr hjb2
  have ha : aA A d r = (A - 1) * d + r := rfl
  have hb : bA A d r = A * d + r := rfl
  have hltb : x + aA A d r - j * d < bA A d r := by
    have hAd : A * d = (A - 1) * d + d := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    rw [ha, hb]
    by_cases hj0 : j = 0
    · subst hj0; simp; omega
    · have h1d : d ≤ j * d := by
        have := Nat.mul_le_mul_right d (show 1 ≤ j by omega)
        simpa using this
      omega
  simp [specAtW, h1, h2, show ¬ bA A d r ≤ x + aA A d r - j * d by omega]

theorem segSpecs_apply {A d r x k : ℕ} (hA : 2 ≤ A) (hx : x < d) (hr : r < d)
    (hk : k < segLen A d r x) :
    (segSpecs A (decide (d ≤ x + r)))[k]? = some (specAtW A d r (walkCol A d r x k)) := by
  have hL : segLen A d r x = 2 * A - 1 + 2 * (if d ≤ x + r then 1 else 0) := rfl
  have hdec : (if decide (d ≤ x + r) then 1 else 0) = (if d ≤ x + r then 1 else 0) := by
    by_cases h : d ≤ x + r <;> simp [h]
  rw [hL] at hk
  have hk' : k < 2 * A - 1 + 2 * (if decide (d ≤ x + r) then 1 else 0) := by
    rwa [hdec]
  rw [segSpecs_get hA hk']
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    rw [show walkCol A d r x 0 = x from rfl, specAtW_zero hA hx hr]
    rfl
  by_cases hk1 : k = 1
  · subst hk1
    simp only [hk0, ↓reduceIte]
    exact (congrArg some (specAtW_one hA hx hr)).symm
  by_cases hke : Even k
  · obtain ⟨j, hjk⟩ := hke
    have hkj : k = 2 * j := by omega
    subst hkj
    have hj1 : 1 ≤ j := by omega
    have hjb : j ≤ A - 1 + (if d ≤ x + r then 1 else 0) := by omega
    rw [specAtW_even hA hx hr hj1 hjb]
    by_cases hβ : d ≤ x + r
    · by_cases hj1' : j = 1
      · subst hj1'
        simp only [show ¬ (2 * 1 : ℕ) = 0 by omega, show ¬ (2 * 1 : ℕ) = 1 by omega,
          ↓reduceIte, hβ, decide_eq_true hβ]
        rw [hodd_h1 hA hx hr hβ]
        rfl
      · have hjge : 1 + (if d ≤ x + r then 1 else 0) ≤ j := by
          rw [if_pos hβ]; omega
        rw [hodd_h hA hx hr hjge]
        have hne2 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j = 2) := by
          rintro ⟨-, hh⟩; omega
        have hne3 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j = 3) := by
          rintro ⟨-, hh⟩; omega
        by_cases hlast : 2 * j = (2 * A - 1 + 2 * (if decide (d ≤ x + r) then 1 else 0)) - 1
        · simp_all [specE, hdec]
        · have hev : Even (2 * j - (2 + 2 * (if decide (d ≤ x + r) then 1 else 0))) := by
            rw [hdec, if_pos hβ]
            exact ⟨j - 2, by omega⟩
          simp_all [specE, hdec]
    · have hjge : 1 + (if d ≤ x + r then 1 else 0) ≤ j := by
        rw [if_neg hβ]; omega
      rw [hodd_h hA hx hr hjge]
      have hne2 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j = 2) := by rw [decide_eq_false hβ]; exact fun hh => absurd hh.1 (by simp)
      have hne3 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j = 3) := by rw [decide_eq_false hβ]; exact fun hh => absurd hh.1 (by simp)
      by_cases hlast : 2 * j = (2 * A - 1 + 2 * (if decide (d ≤ x + r) then 1 else 0)) - 1
      · simp_all [specE, hdec, show ¬ ((2 * A - 1 + (if d ≤ x + r then 2 else 0) : ℕ) - 1 = 0) by omega, show ¬ ((2 * A - 1 + (if d ≤ x + r then 2 else 0) : ℕ) = 2) by omega, show ¬ (d ≤ x + r ∧ (2 * A - 1 + (if d ≤ x + r then 2 else 0) : ℕ) = 3) by omega, show ¬ (d ≤ x + r ∧ (2 * A - 1 + (if d ≤ x + r then 2 else 0) : ℕ) = 4) by omega]
      · simp only [show ¬ (2 * j : ℕ) = 0 by omega, show ¬ (2 * j : ℕ) = 1 by omega,
          hne2, hne3, hlast, ↓reduceIte]
        have hev : Even (2 * j - (2 + 2 * (if d ≤ x + r then 1 else 0))) := by
          rw [if_neg hβ]
          exact ⟨j - 1, by omega⟩
        simp only [hev, specE, hdec, ↓reduceIte]
  · obtain ⟨j, hjk⟩ : ∃ j, k = 2 * j + 1 := by
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
      exact ⟨j, by omega⟩
    subst hjk
    have hjkL : 2 * j + 1 < segLen A d r x := by rw [hL]; exact hk
    rw [specAtW_odd hA hx hr hjkL]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [show ¬ (2 * (0:ℕ) + 1 : ℕ) = 0 by omega, ↓reduceIte]
      have h1 : heightW A d r (x + aA A d r - 0 * d) = A := by
        have ha : aA A d r = (A - 1) * d + r := rfl
        unfold heightW
        rw [if_neg (by rw [ha]; simp; omega : ¬ x + aA A d r - 0 * d < (A - 1) * d)]
      rw [h1]
      rfl
    by_cases hβ : d ≤ x + r
    · by_cases hj1' : j = 1
      · subst hj1'
        have hh1 : heightW A d r (x + aA A d r - 1 * d) = A := hodd_h1 hA hx hr hβ
        rw [hh1]
        simp [specU, show ¬ (2 * 1 + 1 : ℕ) = 0 by omega, show ¬ (2 * 1 + 1 : ℕ) = 1 by omega, show ¬ (2 * 1 + 1 : ℕ) = 2 by omega]
        split_ifs <;> simp_all [specU]
      · have hjge : 1 + (if d ≤ x + r then 1 else 0) ≤ j := by
          rw [if_pos hβ]; omega
        rw [hodd_h hA hx hr hjge]
        have hne2 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j + 1 = 2) := by
          rintro ⟨-, hh⟩; omega
        have hne3 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j + 1 = 3) := by
          rintro ⟨-, hh⟩; omega
        have hne0 : ¬ (2 * j + 1 : ℕ) = 0 := by omega
        have hne1 : ¬ (2 * j + 1 : ℕ) = 1 := by omega
        have hnelast : ¬ (2 * j + 1 = (2 * A - 1 + 2 * (if decide (d ≤ x + r) then 1 else 0)) - 1) := by
          rw [hL] at hjkL
          omega
        have hnev : ¬ Even (2 * j + 1 - (2 + 2 * (if decide (d ≤ x + r) then 1 else 0))) := by
          intro hh
          obtain ⟨m, hm⟩ := hh
          omega
        have hnev2 : ¬ Even (2 * j - 3) := by
          intro hh; obtain ⟨m, hm⟩ := hh; omega
        have hnev3 : ¬ Even (2 * j + 1 - (2 + (if d ≤ x + r then 2 else 0))) := by
          intro hh; obtain ⟨m, hm⟩ := hh
          rw [if_pos hβ] at hm; omega
        have hj1n : ¬ (d ≤ x + r ∧ j = 1) := by omega
        rw [if_neg hne0, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hnelast, if_neg hnev]
        rfl
    · have hjge : 1 + (if d ≤ x + r then 1 else 0) ≤ j := by
        rw [if_neg hβ]; omega
      rw [hodd_h hA hx hr hjge]
      have hne2 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j + 1 = 2) := by
        rw [decide_eq_false hβ]; exact fun hh => absurd hh.1 (by simp)
      have hne3 : ¬ ((decide (d ≤ x + r)) ∧ 2 * j + 1 = 3) := by
        rw [decide_eq_false hβ]; exact fun hh => absurd hh.1 (by simp)
      have hne0 : ¬ (2 * j + 1 : ℕ) = 0 := by omega
      have hne1 : ¬ (2 * j + 1 : ℕ) = 1 := by omega
      have hnelast : ¬ (2 * j + 1 = (2 * A - 1 + 2 * (if decide (d ≤ x + r) then 1 else 0)) - 1) := by
        rw [hL] at hjkL
        omega
      have hnev : ¬ Even (2 * j + 1 - (2 + 2 * (if decide (d ≤ x + r) then 1 else 0))) := by
        intro hh
        obtain ⟨m, hm⟩ := hh
        rw [hdec, if_neg hβ] at hm
        omega
      have hj1n2 : ¬ (d ≤ x + r ∧ j = 1) := by omega
      have hnev4 : ¬ Even (2 * j + 1 - (2 + (if d ≤ x + r then 2 else 0))) := by
        intro hh; obtain ⟨m, hm⟩ := hh
        rw [if_neg hβ] at hm; omega
      rw [if_neg hne0, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hnelast, if_neg hnev]
      rfl


/-- Predecessor under the return map `R(x) = (x + r) % d`. -/
def predRet (d r x : ℕ) : ℕ := (x + d - r) % d

theorem predRet_ret {d r x : ℕ} (hx : x < d) (hr : r < d) :
    (predRet d r x + r) % d = x := by
  unfold predRet
  by_cases h : r ≤ x
  · have e1 : (x + d - r) % d = x - r := by
      have e2 : x + d - r = (x - r) + d := by omega
      rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    have e3 : x - r + r = x := by omega
    rw [e3, Nat.mod_eq_of_lt hx]
  · have e1 : (x + d - r) % d = x + d - r := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    have e2 : (x + d - r + r) % d = (x + d) % d := by
      congr 1
      omega
    rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- Shifted segment column: the first `A - 2` columns are taken from the
end of the predecessor segment, followed by the first `L - (A - 2)`
columns of this segment. For `A = 2` the shift length is `0`. -/
def shiftCol (A d r x k : ℕ) : ℕ :=
  if k < A - 2 then
    walkCol A d r (predRet d r x) (segLen A d r (predRet d r x) - (A - 2) + k)
  else
    walkCol A d r x (k - (A - 2))

theorem shiftCol_tail {A d r x k : ℕ} (hk : A - 2 ≤ k) :
    shiftCol A d r x k = walkCol A d r x (k - (A - 2)) := by
  unfold shiftCol
  rw [if_neg (by omega)]

theorem shiftCol_head {A d r x k : ℕ} (hk : k < A - 2) :
    shiftCol A d r x k =
      walkCol A d r (predRet d r x) (segLen A d r (predRet d r x) - (A - 2) + k) := by
  unfold shiftCol
  rw [if_pos hk]

/-- Shifted segment specification word: the cyclic shift of `segSpecs`
moving its last `A - 2` entries to the front. -/
def shiftSpecs (A : ℕ) (big : Bool) : List (ℕ × ℕ × ℕ) :=
  (segSpecs A big).drop ((segSpecs A big).length - (A - 2)) ++
    (segSpecs A big).take ((segSpecs A big).length - (A - 2))

theorem shiftSpecs_length {A : ℕ} (hA : 2 ≤ A) (big : Bool) :
    (shiftSpecs A big).length = 2 * A - 1 + 2 * (if big then 1 else 0) := by
  have h1 : (segSpecs A big).length = 2 * A - 1 + 2 * (if big then 1 else 0) :=
    segSpecs_length A hA big
  unfold shiftSpecs
  rw [List.length_append, List.length_drop, List.length_take, h1]
  omega

#print axioms coordW_eq
#print axioms nextW
#print axioms addW
#print axioms subW
#print axioms heightW_count
#print axioms walkCol_mod
#print axioms first_return
#print axioms segSpecs_length
end ConjAW
