/-!
Pure `Nat` / `Int` / `List` computational mirror of the Lehmer-code rotation
witness data for `r221-lehmer-homomesy` (Elder et al. 2024, Problem 4.36).

This module needs no Mathlib imports: every numeric witness below is a
concrete `List Nat` computation closed by `decide`, and the `k = 4`
no-root statements use only the uniform congruence `P(t) = 4 (mod 8)`.
The data was generated and cross-checked by
`.scratch/r221-lehmer-homomesy/gen_witnesses.py`.
-/

namespace LehmerHomomesy.WitnessData

/-! ## Lehmer code decoder and rotation on `List Nat`

Permutations are 0-indexed lists of values in `{0, ..., n - 1}`.
A Lehmer code `c` of length `n` satisfies `c[i] < n - i`; `decode` picks
the `c[i]`-th smallest still-unused value at each position. -/

/-- Remove the `i`-th element of a list; an out-of-range index is a no-op. -/
def eraseIdx : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseIdx xs i

/-- Auxiliary decoder: `decodeAux avail c` repeatedly takes (and removes)
the `c[i]`-th element of the remaining-values list `avail`. -/
def decodeAux : List Nat → List Nat → List Nat
  | _, [] => []
  | [], _ => []
  | avail, d :: ds => (avail.getD d 0) :: decodeAux (eraseIdx avail d) ds

/-- Decode a Lehmer code of length `n` into a 0-indexed permutation. -/
def decode (n : Nat) (c : List Nat) : List Nat :=
  decodeAux (List.range n) c

/-- Digitwise `+1 mod (n - i)` rotation of a Lehmer code (Def. 4.4). -/
def rotCodeAux : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, m => (d + 1) % m :: rotCodeAux ds (m - 1)

/-- Rotate a length-`n` Lehmer code by one step. -/
def rotCode (n : Nat) (c : List Nat) : List Nat :=
  rotCodeAux c n

/-- The first `period` codes in the rotation orbit of `c`, starting at `c`. -/
def orbitCodesAux : Nat → List Nat → Nat → List (List Nat)
  | _, _, 0 => []
  | n, c, k + 1 => c :: orbitCodesAux n (rotCode n c) k

/-- The rotation orbit of a Lehmer code as a list of codes. -/
def orbitCodes (n period : Nat) (c : List Nat) : List (List Nat) :=
  orbitCodesAux n c period

/-- The rotation orbit of a Lehmer code as a list of permutations. -/
def orbitPerms (n period : Nat) (c : List Nat) : List (List Nat) :=
  (orbitCodes n period c).map (decode n)

/-! ## Pattern index for triples

`patIdx3 a b c` classifies the relative order of three distinct values:
`0` for `123`, `1` for `132`, `2` for `213`, `3` for `231`, `4` for `312`,
`5` for `321` (the `pat3` order of the frozen specification). -/

/-- Relative-order index of a triple of distinct values. -/
def patIdx3 (a b c : Nat) : Nat :=
  if a < b ∧ b < c then 0
  else if a < c ∧ c < b then 1
  else if b < a ∧ a < c then 2
  else if c < a ∧ a < b then 3
  else if b < c ∧ c < a then 4
  else 5

/-- One-hot increment at index `i` of a count vector. -/
def bumpAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, i + 1 => x :: bumpAt xs i

/-- Add one-hot at `patIdx3 a b c` to a 6-vector of counts. -/
def bump3 (v : List Nat) (a b c : Nat) : List Nat :=
  bumpAt v (patIdx3 a b c)

/-- Entry at index `i`, with default `0` for out-of-range indices. -/
def getAt (p : List Nat) (i : Nat) : Nat :=
  p.getD i 0

/-- Classical `k = 3` counts over triples `i < j < k` (triple loop). -/
def countClassical3 (p : List Nat) : List Nat :=
  (List.range p.length).foldl
    (fun v j =>
      (List.range p.length).foldl
        (fun w k => if j < k then
          (List.range p.length).foldl
            (fun u l => if k < l then bump3 u (getAt p j) (getAt p k) (getAt p l) else u)
            w
          else w) v)
    [0, 0, 0, 0, 0, 0]

/-- Vincular `a-bc` counts: `a` anywhere before an adjacent pair `(j, j+1)`. -/
def countVincA_BC3From (p : List Nat) (v : List Nat) (j : Nat) : List Nat :=
  (List.range p.length).foldl
    (fun w i => if i < j then bump3 w (getAt p i) (getAt p j) (getAt p (j + 1)) else w) v

/-- Vincular `a-bc` (`occVincA_BC`) `k = 3` counts. -/
def countVincA_BC3 (p : List Nat) : List Nat :=
  (List.range p.length).foldl
    (fun v j => if j + 1 < p.length then countVincA_BC3From p v j else v)
    [0, 0, 0, 0, 0, 0]

/-- Start-anchored classical counts: first entry fixed at index `0`. -/
def countStartClassical3 (p : List Nat) : List Nat :=
  (List.range p.length).foldl
    (fun v j =>
      if 0 < j then
        (List.range p.length).foldl
          (fun w k => if j < k then bump3 w (getAt p 0) (getAt p j) (getAt p k) else w) v
      else v)
    [0, 0, 0, 0, 0, 0]

/-- Start-anchored literal `|a-bc` counts: index `0`, then an adjacent pair. -/
def countStartConsec23 (p : List Nat) : List Nat :=
  (List.range p.length).foldl
    (fun v j => if j + 1 < p.length ∧ 0 < j then
      bump3 v (getAt p 0) (getAt p j) (getAt p (j + 1)) else v)
    [0, 0, 0, 0, 0, 0]

/-- Last entry, 1-indexed (`lastEntry` of the frozen spec). -/
def lastVal1 (p : List Nat) : Nat :=
  p.getLastD 0 + 1

/-- Indicator of `first < last` (`occFirstLtLast` of the frozen spec). -/
def firstLtLast (p : List Nat) : Nat :=
  if getAt p 0 < p.getLastD 0 then 1 else 0

/-- Pointwise addition of equal-length count vectors. -/
def zipAdd : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

/-- Sum a `List Nat` statistic over an orbit of permutations. -/
def sumOverOrbit (f : List Nat → List Nat) (perms : List (List Nat)) : List Nat :=
  perms.foldl (fun acc p => zipAdd acc (f p)) [0, 0, 0, 0, 0, 0]

/-- Sum a scalar statistic over an orbit of permutations. -/
def sumScalarOverOrbit (f : List Nat → Nat) (perms : List (List Nat)) : Nat :=
  perms.foldl (fun acc p => acc + f p) 0

/-! ### `S_6` witness orbits (period `60`, codes `c0` to `c3`) -/

/-- Orbit of `c0 = [0,0,0,0,0,0]` in `S_6` as permutations. -/
def orb6c0 : List (List Nat) := orbitPerms 6 60 [0, 0, 0, 0, 0, 0]

/-- Orbit of `c1 = [0,0,0,0,1,0]` in `S_6` as permutations. -/
def orb6c1 : List (List Nat) := orbitPerms 6 60 [0, 0, 0, 0, 1, 0]

/-- Orbit of `c2 = [0,0,0,1,0,0]` in `S_6` as permutations. -/
def orb6c2 : List (List Nat) := orbitPerms 6 60 [0, 0, 0, 1, 0, 0]

/-- Orbit of `c3 = [0,0,0,1,1,0]` in `S_6` as permutations. -/
def orb6c3 : List (List Nat) := orbitPerms 6 60 [0, 0, 0, 1, 1, 0]

/-- Classical `k = 3` orbit sums on `O_0` (cross-checked in Python). -/
theorem classical3_O0 : sumOverOrbit countClassical3 orb6c0 = [223, 177, 200, 200, 177, 223] := by decide +kernel

/-- Classical `k = 3` orbit sums on `O_1`. -/
theorem classical3_O1 : sumOverOrbit countClassical3 orb6c1 = [204, 196, 200, 200, 196, 204] := by decide +kernel

/-- Classical `k = 3` orbit sums on `O_2`. -/
theorem classical3_O2 : sumOverOrbit countClassical3 orb6c2 = [215, 185, 189, 211, 196, 204] := by decide +kernel

/-- Classical `k = 3` orbit sums on `O_3`. -/
theorem classical3_O3 : sumOverOrbit countClassical3 orb6c3 = [188, 212, 202, 198, 210, 190] := by decide +kernel

/-- Vincular `a-bc` orbit sums on `O_0`. -/
theorem vincA_BC3_O0 : sumOverOrbit countVincA_BC3 orb6c0 = [123, 90, 87, 87, 90, 123] := by decide +kernel

/-- Vincular `a-bc` orbit sums on `O_1`. -/
theorem vincA_BC3_O1 : sumOverOrbit countVincA_BC3 orb6c1 = [94, 104, 102, 102, 104, 94] := by decide +kernel

/-- Vincular `a-bc` orbit sums on `O_2`. -/
theorem vincA_BC3_O2 : sumOverOrbit countVincA_BC3 orb6c2 = [108, 105, 87, 95, 105, 100] := by decide +kernel

/-- Vincular `a-bc` orbit sums on `O_3`. -/
theorem vincA_BC3_O3 : sumOverOrbit countVincA_BC3 orb6c3 = [88, 102, 110, 105, 102, 93] := by decide +kernel

/-- Start-anchored classical orbit sums on `O_0`. -/
theorem startClassical3_O0 : sumOverOrbit countStartClassical3 orb6c0 = [117, 83, 100, 100, 83, 117] := by decide +kernel

/-- Start-anchored classical orbit sums on `O_1`. -/
theorem startClassical3_O1 : sumOverOrbit countStartClassical3 orb6c1 = [110, 90, 100, 100, 90, 110] := by decide +kernel

/-- Start-anchored classical orbit sums on `O_2`. -/
theorem startClassical3_O2 : sumOverOrbit countStartClassical3 orb6c2 = [109, 91, 89, 111, 102, 98] := by decide +kernel

/-- Start-anchored classical orbit sums on `O_3`. -/
theorem startClassical3_O3 : sumOverOrbit countStartClassical3 orb6c3 = [94, 106, 102, 98, 104, 96] := by decide +kernel

/-- Start-anchored `|a-bc` orbit sums on `O_0`. -/
theorem startConsec23_O0 : sumOverOrbit countStartConsec23 orb6c0 = [57, 30, 33, 33, 30, 57] := by decide +kernel

/-- Start-anchored `|a-bc` orbit sums on `O_1`. -/
theorem startConsec23_O1 : sumOverOrbit countStartConsec23 orb6c1 = [40, 44, 36, 36, 44, 40] := by decide +kernel

/-- Start-anchored `|a-bc` orbit sums on `O_2`. -/
theorem startConsec23_O2 : sumOverOrbit countStartConsec23 orb6c2 = [42, 45, 33, 41, 45, 34] := by decide +kernel

/-- Start-anchored `|a-bc` orbit sums on `O_3`. -/
theorem startConsec23_O3 : sumOverOrbit countStartConsec23 orb6c3 = [34, 42, 44, 39, 42, 39] := by decide +kernel

/-- Last-entry orbit sums on `O_0` through `O_3`: `210, 210, 202, 215`. -/
theorem lastVal1_O : sumScalarOverOrbit lastVal1 orb6c0 = 210 ∧ sumScalarOverOrbit lastVal1 orb6c1 = 210 ∧ sumScalarOverOrbit lastVal1 orb6c2 = 202 ∧ sumScalarOverOrbit lastVal1 orb6c3 = 215 := by decide +kernel

/-- First-less-than-last orbit sums on `O_0` through `O_3`: `30, 30, 22, 35`. -/
theorem firstLtLast_O : sumScalarOverOrbit firstLtLast orb6c0 = 30 ∧ sumScalarOverOrbit firstLtLast orb6c1 = 30 ∧ sumScalarOverOrbit firstLtLast orb6c2 = 22 ∧ sumScalarOverOrbit firstLtLast orb6c3 = 35 := by decide +kernel

/-- The four `S_6` witness orbits each have `60` distinct-code terms. -/
theorem orb6_lengths : orb6c0.length = 60 ∧ orb6c1.length = 60 ∧ orb6c2.length = 60 ∧ orb6c3.length = 60 := by decide +kernel

/-! ## `S_4` two-orbit data and the `k = 4` fiber `Delta`

Patterns of length `4` are indexed `0..23` in lexicographic order of
permutations of `[0, 1, 2, 3]` (pattern `0` is `0123`, pattern `23` is
`3210`). For the suffix projection `S_n -> S_4` (`n >= 4`), write

`Delta_classical(q, n) = (fiber-average over codes in O_0) - (over O_1)`

where `O_0`, `O_1` are the two `S_4` Lehmer-rotation orbits (codes
`[0,0,0,0]` and `[0,0,1,0]`, `12` permutations each). Then
`720 * Delta_classical(q, n) = a*n^2 + b*n + c` with `(a, b, c)` one of
the 10 shapes below, and every shape satisfies `P(t) = 4 (mod 8)` for all
integers `t`, so it has no integer (hence no natural) root.

For consecutive patterns, `Delta_consecutive(q, 4) = ±1/12` and
`Delta_consecutive(q, n) = v(q)` for all `n >= 5`, with `30 * v(q)` given
by `consecDelta30` below; every entry is non-zero. -/

/-- Relative-order index of 4 distinct values, `0..23` lexicographic.
The decision tree below was generated by `gen_patidx4.py` (balanced
comparison splits) and verified against `itertools.permutations` order. -/
def patIdx4 (a b c d : Nat) : Nat :=
  if a < b then
    if c < d then
      if a < c then
        if b < c then 0
        else if b < d then 2
        else 4
      else if a < d then
        if b < d then 8
        else 10
      else 16
    else if a < d then
      if b < c then
        if b < d then 1
        else 3
      else 5
    else if a < c then
      if b < c then 9
      else 11
    else 17
  else if c < d then
    if a < d then
      if a < c then 6
      else if b < c then 12
      else 14
    else if b < c then 18
    else if b < d then 20
    else 22
  else if a < c then
    if a < d then 7
    else if b < d then 13
    else 15
  else if b < c then
    if b < d then 19
    else 21
  else 23

/-- Add one-hot at `patIdx4 a b c d` to a 24-vector of counts. -/
def bump4 (v : List Nat) (a b c d : Nat) : List Nat :=
  bumpAt v (patIdx4 a b c d)

/-- Classical `k = 4` counts over quadruples `i < j < k < l`. -/
def countClassical4 (p : List Nat) : List Nat :=
  (List.range p.length).foldl
    (fun v i =>
      (List.range p.length).foldl
        (fun w j => if i < j then
          (List.range p.length).foldl
            (fun u k => if j < k then
              (List.range p.length).foldl
                (fun s l => if k < l then bump4 s (getAt p i) (getAt p j) (getAt p k) (getAt p l) else s)
                u
              else u) w
          else w) v)
    (List.replicate 24 0)

/-- Consecutive `k = 4` counts over windows `(i, i+1, i+2, i+3)`. -/
def countConsec4 (p : List Nat) : List Nat :=
  (List.range p.length).foldl
    (fun v i => if i + 3 < p.length then bump4 v (getAt p i) (getAt p (i + 1)) (getAt p (i + 2)) (getAt p (i + 3)) else v)
    (List.replicate 24 0)

/-- Orbit of `s4_c0 = [0,0,0,0]` in `S_4` as permutations (`12` terms). -/
def orb4c0 : List (List Nat) := orbitPerms 4 12 [0, 0, 0, 0]

/-- Orbit of `s4_c1 = [0,0,1,0]` in `S_4` as permutations (`12` terms). -/
def orb4c1 : List (List Nat) := orbitPerms 4 12 [0, 0, 1, 0]

/-- Sum a `24`-vector statistic over an orbit of permutations. -/
def sumOverOrbit24 (f : List Nat → List Nat) (perms : List (List Nat)) : List Nat :=
  perms.foldl (fun acc p => zipAdd acc (f p)) (List.replicate 24 0)

/-- Classical `k = 4` sums over the first `S_4` orbit. -/
theorem classical4_O0 : sumOverOrbit24 countClassical4 orb4c0 = [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] := by decide +kernel

/-- Classical `k = 4` sums over the second `S_4` orbit. -/
theorem classical4_O1 : sumOverOrbit24 countClassical4 orb4c1 = [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel

/-- Consecutive `k = 4` sums over the first `S_4` orbit (same list). -/
theorem consec4_O0 : sumOverOrbit24 countConsec4 orb4c0 = [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] := by decide +kernel

/-- Consecutive `k = 4` sums over the second `S_4` orbit (same list). -/
theorem consec4_O1 : sumOverOrbit24 countConsec4 orb4c1 = [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel

/-- The two `S_4` orbits have `12` terms each. -/
theorem orb4_lengths : orb4c0.length = 12 ∧ orb4c1.length = 12 := by decide +kernel

/-- The 10 classical `k = 4` quadratic shapes `(a, b, c)` in variable `n`,
in the order used by `classicalShapeIndex`: `(4,-12,44)`, `(-4,12,-44)`,
`(0,-24,156)`, `(0,24,-156)`, `(4,-12,-76)`, `(-4,12,76)`, `(0,0,-60)`,
`(0,0,60)`, `(-4,-12,52)`, `(4,12,-52)`. -/
def classicalShapes : List (Int × Int × Int) :=
  [(4, -12, 44), (-4, 12, -44), (0, -24, 156), (0, 24, -156),
   (4, -12, -76), (-4, 12, 76), (0, 0, -60), (0, 0, 60),
   (-4, -12, 52), (4, 12, -52)]

/-- Shape index of classical pattern `q` (`0..23`): patterns
`[0,2,21,23]` share shape `0`, `[1,3,20,22]` shape `1`,
`[4,19]` shape `2`, `[5,18]` shape `3`, `[6,17]` shape `4`, `[7,16]` shape `5`,
`[8,15]` shape `6`, `[9,14]` shape `7`, `[10,13]` shape `8`, `[11,12]` shape `9`. -/
def classicalShapeIndex : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5
  | 8 => 6 | 9 => 7 | 10 => 8 | 11 => 9 | 12 => 9 | 13 => 8 | 14 => 7 | 15 => 6
  | 16 => 5 | 17 => 4 | 18 => 3 | 19 => 2 | 20 => 1 | 21 => 0 | 22 => 1 | 23 => 0
  | _ => 0

/-- Coefficients `(a, b, c)` of `720 * Delta_classical(q, n) = a*n^2+b*n+c`. -/
def classicalCoeffs (q : Nat) : Int × Int × Int :=
  (classicalShapes.getD (classicalShapeIndex q) (0, 0, 0))

/-- Cleared-denominator classical difference `720 * Delta_classical(q, n)`. The
argument named `t` is the full length `n` (not `n - 4`). -/
def deltaClassical720 (q : Nat) (t : Int) : Int :=
  let (a, b, c) := classicalCoeffs q
  a * (t * t) + b * t + c

/-- Every integer satisfies `t * t = 2 * k - t` for some integer `k`, because
`t * (t + 1)` is always even. -/
theorem exists_sq_eq_two_mul_sub (t : Int) : ∃ k : Int, t * t = 2 * k - t := by
  have h2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
  cases h2 with
  | inl hr =>
    refine ⟨(t / 2) * (t + 1), ?_⟩
    have ht : t = 2 * (t / 2) := by omega
    have h1 : t * (t + 1) = 2 * ((t / 2) * (t + 1)) :=
      (congrArg (· * (t + 1)) ht).trans (Int.mul_assoc 2 (t / 2) (t + 1))
    have h2' : t * (t + 1) = t * t + t := by rw [Int.mul_add, Int.mul_one]
    omega
  | inr hr =>
    refine ⟨t * (t / 2 + 1), ?_⟩
    have ht1 : t + 1 = 2 * (t / 2 + 1) := by omega
    have h1 : t * (t + 1) = 2 * (t * (t / 2 + 1)) := by
      rw [ht1, ← Int.mul_assoc, Int.mul_comm t 2, Int.mul_assoc]
    have h2' : t * (t + 1) = t * t + t := by rw [Int.mul_add, Int.mul_one]
    omega

/-- Every shape polynomial is `4 (mod 8)` for every integer `t`. Using
`t * t = 2 * k - t`, all 10 shapes reduce to linear congruences in `(k, t)`
discharged directly by `omega` with zero Mathlib imports. -/
theorem shape_mod8 (idx : Nat) (hidx : idx < 10) (t : Int) :
    (let (a, b, c) := classicalShapes.getD idx (0, 0, 0); a * (t * t) + b * t + c) % 8 = 4 := by
  cases exists_sq_eq_two_mul_sub t with
  | intro k hsq =>
    match idx with
    | 0 => change (4 * (t * t) + (-12) * t + 44) % 8 = 4; rw [hsq]; omega
    | 1 => change ((-4) * (t * t) + 12 * t + (-44)) % 8 = 4; rw [hsq]; omega
    | 2 => change (0 * (t * t) + (-24) * t + 156) % 8 = 4; rw [hsq]; omega
    | 3 => change (0 * (t * t) + 24 * t + (-156)) % 8 = 4; rw [hsq]; omega
    | 4 => change (4 * (t * t) + (-12) * t + (-76)) % 8 = 4; rw [hsq]; omega
    | 5 => change ((-4) * (t * t) + 12 * t + 76) % 8 = 4; rw [hsq]; omega
    | 6 => change (0 * (t * t) + 0 * t + (-60)) % 8 = 4; rw [hsq]; omega
    | 7 => change (0 * (t * t) + 0 * t + 60) % 8 = 4; rw [hsq]; omega
    | 8 => change ((-4) * (t * t) + (-12) * t + 52) % 8 = 4; rw [hsq]; omega
    | 9 => change (4 * (t * t) + 12 * t + (-52)) % 8 = 4; rw [hsq]; omega
    | _ + 10 => omega

/-- No classical `k = 4` shape has an integer root: if `P(t) = 0` then
`P(t) % 8 = 0`, contradicting `shape_mod8`. -/
theorem shape_no_root (idx : Nat) (hidx : idx < 10) (t : Int) :
    (let (a, b, c) := classicalShapes.getD idx (0, 0, 0); a * (t * t) + b * t + c) ≠ 0 := by
  intro h0
  have h := shape_mod8 idx hidx t
  rw [h0] at h
  omega

/-- For every classical pattern `q < 24` and every natural `t`,
`720 * Delta_classical(q, n) ≠ 0` for every natural `n` (via `shape_no_root`). -/
theorem deltaClassical720_ne_zero (q : Nat) (hq : q < 24) (t : Nat) :
    deltaClassical720 q (t : Int) ≠ 0 := by
  have hle : classicalShapeIndex q < 10 := by
    match q with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
    | _ + 24 => omega
  have h := shape_no_root (classicalShapeIndex q) hle (t : Int)
  unfold deltaClassical720 classicalCoeffs
  exact h

/-- `30 * Delta_consecutive(q, n)` for `n >= 5` (independent of `n`). -/
def consecDelta30 : List Int :=
  [3, -1, 1, -4, 4, -2, -3, 3, -4, 2, -1, 2,
   2, -1, 2, -4, 3, -3, -2, 4, -4, 1, -1, 3]

/-- `Delta_consecutive(q, 4) = sign(q)/12`, recorded as `12 * Delta`. -/
def consecDelta4x12 : List Int :=
  [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1,
   1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1]

/-- Consecutive fiber differences are non-zero: `30 * v(q) ≠ 0` for `q < 24`. -/
theorem consecDelta30_ne_zero (q : Nat) (hq : q < 24) :
    consecDelta30.getD q 0 ≠ 0 := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | _ + 24 => omega

/-- At `n = 4`, `12 * Delta_consecutive(q, 4) ≠ 0` for `q < 24`. -/
theorem consecDelta4_ne_zero (q : Nat) (hq : q < 24) :
    consecDelta4x12.getD q 0 ≠ 0 := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | _ + 24 => omega

/-! ## Non-vacuity witnesses

Small explicit permutations showing every pattern family below is
non-vacuous (counts are not all zero) and that vincular counts differ
from classical counts where the families differ. -/

/-- Identity permutation of length `5`: every classical triple is `123`. -/
theorem witness_classical3_id : countClassical3 [0, 1, 2, 3, 4] = [10, 0, 0, 0, 0, 0] := by decide

/-- Reverse permutation of length `5`: every classical triple is `321`. -/
theorem witness_classical3_rev : countClassical3 [4, 3, 2, 1, 0] = [0, 0, 0, 0, 0, 10] := by decide

/-- Vincular `a-bc` on the identity: all `6` triples (choose `a`, adjacent pair) are `123`. -/
theorem witness_vinc_id : countVincA_BC3 [0, 1, 2, 3, 4] = [6, 0, 0, 0, 0, 0] := by decide

/-- Vincular differs from classical on `[2, 0, 1, 3, 4]` (classical has a `213`
triple from positions `(0,1,3)`; vincular `a-bc` has none). -/
theorem witness_vinc_ne_classical :
    countVincA_BC3 [2, 0, 1, 3, 4] ≠ countClassical3 [2, 0, 1, 3, 4] := by decide

/-- Start-anchored classical on the identity: `C(4,2) = 6` triples, all `123`. -/
theorem witness_startClassical_id : countStartClassical3 [0, 1, 2, 3, 4] = [6, 0, 0, 0, 0, 0] := by decide

/-- Start-anchored `|a-bc` on the identity: `3` adjacent pairs after position `0`. -/
theorem witness_startConsec23_id : countStartConsec23 [0, 1, 2, 3, 4] = [3, 0, 0, 0, 0, 0] := by decide

/-- Classical `k = 4` on the identity of length `5`: `C(5,4) = 5` quadruples, all `0123`. -/
theorem witness_classical4_id :
    countClassical4 [0, 1, 2, 3, 4] =
      [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

/-- Consecutive `k = 4` on the identity of length `5`: `2` windows, both `0123`. -/
theorem witness_consec4_id :
    countConsec4 [0, 1, 2, 3, 4] =
      [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

/-- `lastVal1` and `firstLtLast` on small permutations. -/
theorem witness_last_first :
    lastVal1 [2, 0, 1] = 2 ∧ firstLtLast [2, 0, 1] = 0 ∧
    lastVal1 [0, 2, 1] = 2 ∧ firstLtLast [0, 2, 1] = 1 := by decide

/-- Decoder/rotation sanity: `decode` of the zero code is the identity. -/
theorem witness_decode_rot :
    decode 4 [0, 0, 0, 0] = [0, 1, 2, 3] ∧ rotCode 4 [0, 0, 1, 0] = [1, 1, 0, 0] ∧
    decode 4 [3, 2, 1, 0] = [3, 2, 1, 0] := by decide

end LehmerHomomesy.WitnessData
