import Proofs.FindStat494_Glue

/-!
Pure-Nat arithmetic mirror of the 12-step peel state, polynomial collapse,
linear combination, and cut-at-3 bucketed simplex contraction in `ZMod 31`.
-/

namespace FindStat494

/-- Pure-`ℕ` reciprocal table mod 31. -/
def invTabN : ℕ → ℕ
  | 1 => 1 | 2 => 16 | 3 => 21 | 4 => 8 | 5 => 25
  | 6 => 26 | 7 => 9 | 8 => 4 | 9 => 7 | 10 => 28
  | 11 => 17 | 12 => 13 | 13 => 12 | 14 => 20 | 15 => 29
  | 16 => 2 | 17 => 11 | 18 => 19 | 19 => 18 | 20 => 14
  | 21 => 3 | 22 => 24 | 23 => 27 | 24 => 22 | 25 => 5
  | 26 => 6 | 27 => 23 | 28 => 10 | 29 => 15 | 30 => 30
  | _ => 0

theorem natCast_mod31 (n : ℕ) : ((n % 31 : ℕ) : ZMod 31) = (n : ZMod 31) := by
  have h := Nat.div_add_mod n 31
  have hc := congrArg (Nat.cast (R := ZMod 31)) h
  push_cast at hc
  have h31 : (31 : ZMod 31) = 0 := by decide
  simpa [h31] using hc

theorem natCast_eq_zero_iff_mod31 (n : ℕ) : ((n : ZMod 31) = 0) ↔ n % 31 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem invTabN_cast (s : ℕ) : (invTabN s : ZMod 31) = invTab s := by
  by_cases hs : s ≤ 30
  · interval_cases s <;> decide
  · obtain ⟨k, hk⟩ : ∃ k, s = k + 31 := ⟨s - 31, by omega⟩
    subst hk
    rfl

/-- Pure-`ℕ` mirror of `StateTerm`. -/
abbrev StateTermN := Pat × (ℕ × ℕ × ℕ) × ℕ

def toStateTerm (t : StateTermN) : StateTerm := (t.1, t.2.1, (t.2.2 : ZMod 31))
def toState (S : List StateTermN) : List StateTerm := S.map toStateTerm

def boundarySignN (p : Pat) (j : Fin 3) : ℕ :=
  ((if edge0Bit p 0 ∧ (0 : ℕ) < j.val then 30 else 1)
    * (if edge0Bit p 1 ∧ (1 : ℕ) < j.val then 30 else 1)) % 31

theorem boundarySignN_cast (p : Pat) (j : Fin 3) :
    (boundarySignN p j : ZMod 31) = boundarySign p j := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> fin_cases j <;> decide

def activeCardSignN (p : Pat) : ℕ :=
  ((if p.1 then 30 else 1) * (if p.2.1 then 30 else 1) * 30) % 31

theorem activeCardSignN_cast (p : Pat) :
    (activeCardSignN p : ZMod 31) = activeCardSign p := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

def mergeTermsNAux (x : StateTermN) (xs : List StateTermN)
    (recXs : List StateTermN → List StateTermN) : List StateTermN → List StateTermN
  | [] => x :: xs
  | y :: ys =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      let c := (x.2.2 + y.2.2) % 31
      if c = 0 then recXs ys else (x.1, x.2.1, c) :: recXs ys
    else if keyOf x.1 x.2.1 ≤ keyOf y.1 y.2.1 then
      x :: recXs (y :: ys)
    else
      y :: mergeTermsNAux x xs recXs ys

def mergeTermsN : List StateTermN → List StateTermN → List StateTermN
  | [], ys => ys
  | x :: xs, ys => mergeTermsNAux x xs (mergeTermsN xs) ys

theorem toState_mergeTermsN (xs ys : List StateTermN) :
    toState (mergeTermsN xs ys) = mergeTerms (toState xs) (toState ys) := by
  induction xs generalizing ys with
  | nil => simp [toState, mergeTermsN, mergeTerms]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [toState, mergeTermsN, mergeTermsNAux, mergeTerms]
    | cons y ys ihy =>
      unfold toState mergeTermsN mergeTermsNAux mergeTerms
      simp only [List.map_cons, toStateTerm]
      by_cases hkey : x.1 = y.1 ∧ x.2.1 = y.2.1
      · rw [if_pos hkey, if_pos hkey]
        have hzero : ((x.2.2 + y.2.2) % 31 = 0) ↔ ((x.2.2 : ZMod 31) + (y.2.2 : ZMod 31) = 0) := by
          rw [← Nat.cast_add, natCast_eq_zero_iff_mod31]
        by_cases hc : (x.2.2 + y.2.2) % 31 = 0
        · rw [if_pos hc, if_pos (hzero.mp hc)]
          exact ihx ys
        · rw [if_neg hc, if_neg (fun h => hc (hzero.mpr h))]
          simp only [List.map_cons, toStateTerm, natCast_mod31, Nat.cast_add]
          exact congrArg _ (ihx ys)
      · rw [if_neg hkey, if_neg hkey]
        by_cases hle : keyOf x.1 x.2.1 ≤ keyOf y.1 y.2.1
        · rw [if_pos hle, if_pos hle]
          simp only [List.map_cons, toStateTerm]
          exact congrArg _ (ihx (y :: ys))
        · rw [if_neg hle, if_neg hle]
          simp only [List.map_cons, toStateTerm]
          exact congrArg _ ihy

def mergePassN : List (List StateTermN) → List (List StateTermN)
  | a :: b :: rest => mergeTermsN a b :: mergePassN rest
  | xs => xs

theorem map_toState_mergePassN (xss : List (List StateTermN)) :
    (mergePassN xss).map toState = mergePass (xss.map toState) := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [mergePassN, mergePass, List.map_cons, toState_mergeTermsN,
      map_toState_mergePassN rest]

def mergeAllFuelN : ℕ → List (List StateTermN) → List StateTermN
  | 0, xss => xss.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | k + 1, xss => mergeAllFuelN k (mergePassN xss)

theorem toState_mergeAllFuelN (k : ℕ) (xss : List (List StateTermN)) :
    toState (mergeAllFuelN k xss) = mergeAllFuel k (xss.map toState) := by
  induction k generalizing xss with
  | zero =>
    simp only [mergeAllFuelN, mergeAllFuel, toState, List.map_flatten]
    rfl
  | succ k ih =>
    match xss with
    | [] => rfl
    | [xs] => rfl
    | a :: b :: rest =>
      simpa [mergeAllFuelN, mergeAllFuel, map_toState_mergePassN] using
        ih (mergePassN (a :: b :: rest))

def canonTermsN (L : List StateTermN) : List StateTermN :=
  mergeAllFuelN 14 (L.map fun t => if t.2.2 % 31 = 0 then [] else [(t.1, t.2.1, t.2.2 % 31)])

theorem toState_canonTermsN (L : List StateTermN) :
    toState (canonTermsN L) = canonTerms (toState L) := by
  unfold canonTermsN canonTerms
  rw [toState_mergeAllFuelN, List.map_map, toState, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_apply]
  by_cases h0 : t.2.2 % 31 = 0
  · have h1 : (toStateTerm t).2.2 = 0 := (natCast_eq_zero_iff_mod31 t.2.2).mpr h0
    simp [toState, h0, h1]
  · have h1 : (toStateTerm t).2.2 ≠ 0 := fun h => h0 ((natCast_eq_zero_iff_mod31 t.2.2).mp h)
    simp only [h0, h1, ite_false]
    simp [toState, toStateTerm]

def expandTermN (t : StateTermN) : List StateTermN :=
  let pat := t.1
  let a := t.2.1.1
  let b := t.2.1.2.1
  let c := t.2.1.2.2
  let coef := t.2.2
  let iv := invTabN (a + 1)
  let termW : StateTermN := (basePat pat, (b, c, 0), (coef * activeCardSignN pat * iv) % 31)
  let t0 : List StateTermN :=
    if pat.1 then [(boundaryPat pat 0, (b + (a + 1), c, 0), (coef * ((2 * boundarySignN pat 0 * iv) % 31)) % 31)]
    else []
  let t1 : List StateTermN :=
    if pat.2.1 then [(boundaryPat pat 1, (b, c + (a + 1), 0), (coef * ((2 * boundarySignN pat 1 * iv) % 31)) % 31)]
    else []
  let t2 : StateTermN :=
    (boundaryPat pat 2, (b, c, a + 1), (coef * ((2 * boundarySignN pat 2 * iv) % 31)) % 31)
  termW :: (t0 ++ t1 ++ [t2])

theorem toState_expandTermN (t : StateTermN) :
    toState (expandTermN t) = expandTerm (toStateTerm t) := by
  rcases t with ⟨⟨b0, b1, b2⟩, ⟨a, b, c⟩, coef⟩
  cases b0 <;> cases b1 <;>
    simp [expandTermN, expandTerm, toState, toStateTerm,
      natCast_mod31, activeCardSignN_cast, boundarySignN_cast, invTabN_cast]

def stepStateN (S : List StateTermN) : List StateTermN :=
  canonTermsN (S.flatMap expandTermN)

theorem toState_stepStateN (S : List StateTermN) :
    toState (stepStateN S) = stepState (toState S) := by
  unfold stepStateN stepState
  rw [toState_canonTermsN]
  congr 1
  unfold toState
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro t _
  exact toState_expandTermN t

def initStateN : List StateTermN := [(allPat, (0, 0, 0), 1)]

def stateAfterN : ℕ → List StateTermN
  | 0 => initStateN
  | k + 1 => stepStateN (stateAfterN k)

theorem toState_stateAfterN : ∀ k : ℕ, toState (stateAfterN k) = stateAfter k
  | 0 => rfl
  | k + 1 => by
    simp only [stateAfterN, stateAfter, toState_stepStateN, toState_stateAfterN k]

/-- Pure-`ℕ` mirror of `PolyTerm`. -/
abbrev PolyTermN := (ℕ × ℕ × ℕ) × ℕ

def toPolyTerm (t : PolyTermN) : PolyTerm := (t.1, (t.2 : ZMod 31))
def toPoly (P : List PolyTermN) : List PolyTerm := P.map toPolyTerm

def spineSignN (p : Fin 6) (pat : Pat) : ℕ :=
  ((if pat.1 ∧ (perm3 p).symm 1 < (perm3 p).symm 0 then 30 else 1)
    * (if pat.2.1 ∧ (perm3 p).symm 2 < (perm3 p).symm 0 then 30 else 1)
    * (if pat.2.2 ∧ (perm3 p).symm 2 < (perm3 p).symm 1 then 30 else 1)) % 31

theorem spineSignN_cast (p : Fin 6) (pat : Pat) :
    (spineSignN p pat : ZMod 31) = spineSign p pat := by
  rcases pat with ⟨a, b, c⟩
  fin_cases p <;> cases a <;> cases b <;> cases c <;> decide

def mergePolyNAux (x : PolyTermN) (xs : List PolyTermN)
    (recXs : List PolyTermN → List PolyTermN) : List PolyTermN → List PolyTermN
  | [] => x :: xs
  | y :: ys =>
    if x.1 = y.1 then
      let c := (x.2 + y.2) % 31
      if c = 0 then recXs ys else (x.1, c) :: recXs ys
    else if polyKey x.1 ≤ polyKey y.1 then
      x :: recXs (y :: ys)
    else
      y :: mergePolyNAux x xs recXs ys

def mergePolyN : List PolyTermN → List PolyTermN → List PolyTermN
  | [], ys => ys
  | x :: xs, ys => mergePolyNAux x xs (mergePolyN xs) ys

theorem toPoly_mergePolyN (xs ys : List PolyTermN) :
    toPoly (mergePolyN xs ys) = mergePoly (toPoly xs) (toPoly ys) := by
  induction xs generalizing ys with
  | nil => simp [toPoly, mergePolyN, mergePoly]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [toPoly, mergePolyN, mergePolyNAux, mergePoly]
    | cons y ys ihy =>
      unfold toPoly mergePolyN mergePolyNAux mergePoly
      simp only [List.map_cons, toPolyTerm]
      by_cases hkey : x.1 = y.1
      · rw [if_pos hkey, if_pos hkey]
        have hzero : ((x.2 + y.2) % 31 = 0) ↔ ((x.2 : ZMod 31) + (y.2 : ZMod 31) = 0) := by
          rw [← Nat.cast_add, natCast_eq_zero_iff_mod31]
        by_cases hc : (x.2 + y.2) % 31 = 0
        · rw [if_pos hc, if_pos (hzero.mp hc)]
          exact ihx ys
        · rw [if_neg hc, if_neg (fun h => hc (hzero.mpr h))]
          simp only [List.map_cons, toPolyTerm, natCast_mod31, Nat.cast_add]
          exact congrArg _ (ihx ys)
      · rw [if_neg hkey, if_neg hkey]
        by_cases hle : polyKey x.1 ≤ polyKey y.1
        · rw [if_pos hle, if_pos hle]
          simp only [List.map_cons, toPolyTerm]
          exact congrArg _ (ihx (y :: ys))
        · rw [if_neg hle, if_neg hle]
          simp only [List.map_cons, toPolyTerm]
          exact congrArg _ ihy

def mergePolyPassN : List (List PolyTermN) → List (List PolyTermN)
  | a :: b :: rest => mergePolyN a b :: mergePolyPassN rest
  | xs => xs

theorem map_toPoly_mergePolyPassN (xss : List (List PolyTermN)) :
    (mergePolyPassN xss).map toPoly = mergePolyPass (xss.map toPoly) := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [mergePolyPassN, mergePolyPass, List.map_cons, toPoly_mergePolyN,
      map_toPoly_mergePolyPassN rest]

def mergePolyFuelN : ℕ → List (List PolyTermN) → List PolyTermN
  | 0, xss => xss.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | k + 1, xss => mergePolyFuelN k (mergePolyPassN xss)

theorem toPoly_mergePolyFuelN (k : ℕ) (xss : List (List PolyTermN)) :
    toPoly (mergePolyFuelN k xss) = mergePolyFuel k (xss.map toPoly) := by
  induction k generalizing xss with
  | zero =>
    simp only [mergePolyFuelN, mergePolyFuel, toPoly, List.map_flatten]
    rfl
  | succ k ih =>
    match xss with
    | [] => rfl
    | [xs] => rfl
    | a :: b :: rest =>
      simpa [mergePolyFuelN, mergePolyFuel, map_toPoly_mergePolyPassN] using
        ih (mergePolyPassN (a :: b :: rest))

def canonPolyN (L : List PolyTermN) : List PolyTermN :=
  mergePolyFuelN 10 (L.map fun t => if t.2 % 31 = 0 then [] else [(t.1, t.2 % 31)])

theorem toPoly_canonPolyN (L : List PolyTermN) :
    toPoly (canonPolyN L) = canonPoly (toPoly L) := by
  unfold canonPolyN canonPoly
  rw [toPoly_mergePolyFuelN, List.map_map, toPoly, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_apply]
  by_cases h0 : t.2 % 31 = 0
  · have h1 : (toPolyTerm t).2 = 0 := (natCast_eq_zero_iff_mod31 t.2).mpr h0
    simp [toPoly, h0, h1]
  · have h1 : (toPolyTerm t).2 ≠ 0 := fun h => h0 ((natCast_eq_zero_iff_mod31 t.2).mp h)
    simp only [h0, h1, ite_false]
    simp [toPoly, toPolyTerm]

def collapsePolyN (p : Fin 6) (S : List StateTermN) : List PolyTermN :=
  canonPolyN (S.map fun t => (permExp p t.2.1, (t.2.2 * spineSignN p t.1) % 31))

theorem toPoly_collapsePolyN (p : Fin 6) (S : List StateTermN) :
    toPoly (collapsePolyN p S) = collapsePoly p (toState S) := by
  unfold collapsePolyN collapsePoly
  rw [toPoly_canonPolyN, toPoly, toState, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [toPolyTerm, toStateTerm, natCast_mod31, spineSignN_cast]

def linCombPolyN (c : Fin 6 → ℕ) (P : Fin 6 → List PolyTermN) : List PolyTermN :=
  canonPolyN ((List.finRange 6).flatMap fun p =>
    if c p % 31 = 0 then [] else (P p).map fun t => (t.1, (c p * t.2) % 31))

theorem toPoly_linCombPolyN (c : Fin 6 → ℕ) (P : Fin 6 → List PolyTermN) :
    toPoly (linCombPolyN c P)
      = linCombPoly (fun p => (c p : ZMod 31)) (fun p => toPoly (P p)) := by
  unfold linCombPolyN linCombPoly
  rw [toPoly_canonPolyN]
  congr 1
  unfold toPoly
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  by_cases h0 : c p % 31 = 0
  · rw [if_pos h0, if_pos ((natCast_eq_zero_iff_mod31 (c p)).mpr h0)]; rfl
  · rw [if_neg h0, if_neg (fun h => h0 ((natCast_eq_zero_iff_mod31 (c p)).mp h))]
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro t _
    simp [toPolyTerm, natCast_mod31]

/-- Specialized 3-element simplex weight in `ℕ` mod 31. -/
def s3FromN (acc x y z : ℕ) : ℕ :=
  let a1 := acc + x + 1
  let a2 := a1 + y + 1
  let a3 := a2 + z + 1
  ((invTabN a1 * invTabN a2) % 31 * invTabN a3) % 31

theorem s3FromN_cast (acc x y z : ℕ) :
    (s3FromN acc x y z : ZMod 31) = simplexValFrom acc [x, y, z] := by
  simp only [s3FromN, simplexValFrom, natCast_mod31, Nat.cast_mul, invTabN_cast]
  ring

/-- Generic bucket grouping by key, unconditionally sound for sums. -/
def insertBucket {α K : Type} [DecidableEq K] (k : K) (x : α) :
    List (K × List α) → List (K × List α)
  | [] => [(k, [x])]
  | (k', xs) :: rest =>
    if k = k' then (k', x :: xs) :: rest
    else (k', xs) :: insertBucket k x rest

def groupByKey {α K : Type} [DecidableEq K] (key : α → K) :
    List α → List (K × List α)
  | [] => []
  | x :: xs => insertBucket (key x) x (groupByKey key xs)

theorem sum_insertBucket {α K : Type} [DecidableEq K]
    (f : K → α → ZMod 31) (k : K) (x : α) (B : List (K × List α)) :
    ((insertBucket k x B).map fun kv => (kv.2.map (f kv.1)).sum).sum
      = f k x + (B.map fun kv => (kv.2.map (f kv.1)).sum).sum := by
  induction B with
  | nil => simp [insertBucket]
  | cons kv rest ih =>
    rcases kv with ⟨k', xs⟩
    unfold insertBucket
    split_ifs with hk
    · subst hk; simp only [List.map_cons, List.sum_cons]; ring
    · simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_groupByKey {α K : Type} [DecidableEq K] (key : α → K)
    (f : K → α → ZMod 31) (L : List α) :
    ((groupByKey key L).map fun kv => (kv.2.map (f kv.1)).sum).sum
      = (L.map fun x => f (key x) x).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [groupByKey, sum_insertBucket, ih, List.map_cons, List.sum_cons]

theorem foldl_add_mod31 {α : Type} (f : α → ℕ) (L : List α) (acc : ℕ) :
    ((L.foldl (fun a x => (a + f x) % 31) acc : ℕ) : ZMod 31)
      = (acc : ZMod 31) + (L.map fun x => (f x : ZMod 31)).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, natCast_mod31, Nat.cast_add]
    ring

theorem foldl_step_mod31 {α : Type} (g : ℕ → α → ℕ) (h : α → ZMod 31)
    (hstep : ∀ a x, ((g a x : ℕ) : ZMod 31) = (a : ZMod 31) + h x)
    (L : List α) (acc : ℕ) :
    ((L.foldl g acc : ℕ) : ZMod 31)
      = (acc : ZMod 31) + (L.map h).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hstep]
    ring

theorem list_sum_map_mul_left {α : Type} (c : ZMod 31) (f : α → ZMod 31) (L : List α) :
    c * (L.map f).sum = (L.map fun x => c * f x).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem list_sum_map_mul_right {α : Type} (c : ZMod 31) (f : α → ZMod 31) (L : List α) :
    (L.map f).sum * c = (L.map fun x => f x * c).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

theorem list_sum_map_swap {α β : Type} (f : α → β → ZMod 31) (xs : List α) (ys : List β) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum
      = (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y rest ih => rw [List.map_cons, List.sum_cons, zero_add, ← ih]
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y resty ihy =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihy]
      ring

theorem evalPoly_toPoly (w : ℕ × ℕ × ℕ → ZMod 31) (P : List PolyTermN) :
    evalPoly w (toPoly P) = (P.map fun t => (t.2 : ZMod 31) * w t.1).sum := by
  induction P with
  | nil => rfl
  | cons t rest ih =>
    simp only [toPoly, List.map_cons, evalPoly, List.foldr_cons, toPolyTerm, List.sum_cons] at ih ⊢
    rw [ih]

/-- Cut-at-3 bucketed contraction for `I = 0` (`LLL|RRR`). -/
def pairEval0N (PL PR : List PolyTermN) : ℕ :=
  let gL := groupByKey (fun t : PolyTermN => t.1.1 + t.1.2.1 + t.1.2.2) PL
  gL.foldl (fun acc kvL =>
    let sL := kvL.1
    let A := kvL.2
    let lv := A.foldl (fun a tA => (a + tA.2 * s3FromN 0 tA.1.1 tA.1.2.1 tA.1.2.2) % 31) 0
    if lv = 0 then acc
    else
      let rv := PR.foldl (fun a tB => (a + tB.2 * s3FromN (sL + 3) tB.1.1 tB.1.2.1 tB.1.2.2) % 31) 0
      (acc + lv * rv) % 31) 0

theorem pairEval0N_cast (PL PR : List PolyTermN) :
    (pairEval0N PL PR : ZMod 31) = pairEval 0 (toPoly PL) (toPoly PR) := by
  unfold pairEval0N
  rw [foldl_step_mod31 _ (fun kvL =>
      (kvL.2.map fun tA =>
          (tA.2 : ZMod 31) * simplexValFrom 0 [tA.1.1, tA.1.2.1, tA.1.2.2]
            * (PR.map fun tB => (tB.2 : ZMod 31) * simplexValFrom (kvL.1 + 3) [tB.1.1, tB.1.2.1, tB.1.2.2]).sum).sum)]
  · rw [Nat.cast_zero, zero_add]
    rw [sum_groupByKey (fun t : PolyTermN => t.1.1 + t.1.2.1 + t.1.2.2)
      (fun sL tA =>
        (tA.2 : ZMod 31) * simplexValFrom 0 [tA.1.1, tA.1.2.1, tA.1.2.2]
          * (PR.map fun tB => (tB.2 : ZMod 31) * simplexValFrom (sL + 3) [tB.1.1, tB.1.2.1, tB.1.2.2]).sum)]
    unfold pairEval
    rw [evalPoly_toPoly]
    congr 1
    apply List.map_congr_left
    intro tA _
    rw [evalPoly_toPoly, mul_assoc, list_sum_map_mul_left]
    congr 2
    apply List.map_congr_left
    intro tB _
    have hsplit : mergeExpList 0 tA.1 tB.1 = [tA.1.1, tA.1.2.1, tA.1.2.2] ++ [tB.1.1, tB.1.2.1, tB.1.2.2] := rfl
    rw [hsplit, simplexVal_append]
    have hw : weights [tA.1.1, tA.1.2.1, tA.1.2.2] = tA.1.1 + tA.1.2.1 + tA.1.2.2 + 3 := by
      simp [weights]; omega
    rw [hw]; unfold simplexVal; ring
  · intro a kvL
    set lv := kvL.2.foldl (fun a tA => (a + tA.2 * s3FromN 0 tA.1.1 tA.1.2.1 tA.1.2.2) % 31) 0
    have hlv : (lv : ZMod 31) = (kvL.2.map fun tA => (tA.2 : ZMod 31) * simplexValFrom 0 [tA.1.1, tA.1.2.1, tA.1.2.2]).sum := by
      simpa [lv, Nat.cast_mul, s3FromN_cast] using
        foldl_add_mod31 (fun tA : PolyTermN => tA.2 * s3FromN 0 tA.1.1 tA.1.2.1 tA.1.2.2) kvL.2 0
    set rv := PR.foldl (fun a tB => (a + tB.2 * s3FromN (kvL.1 + 3) tB.1.1 tB.1.2.1 tB.1.2.2) % 31) 0
    have hrv : (rv : ZMod 31) = (PR.map fun tB => (tB.2 : ZMod 31) * simplexValFrom (kvL.1 + 3) [tB.1.1, tB.1.2.1, tB.1.2.2]).sum := by
      simpa [rv, Nat.cast_mul, s3FromN_cast] using
        foldl_add_mod31 (fun tB : PolyTermN => tB.2 * s3FromN (kvL.1 + 3) tB.1.1 tB.1.2.1 tB.1.2.2) PR 0
    have hprod : (lv : ZMod 31) * (rv : ZMod 31)
        = (kvL.2.map fun tA => (tA.2 : ZMod 31) * simplexValFrom 0 [tA.1.1, tA.1.2.1, tA.1.2.2]
            * (PR.map fun tB => (tB.2 : ZMod 31) * simplexValFrom (kvL.1 + 3) [tB.1.1, tB.1.2.1, tB.1.2.2]).sum).sum := by
      rw [hlv, hrv, list_sum_map_mul_right]
    change ((if lv = 0 then a else (a + lv * rv) % 31 : ℕ) : ZMod 31) = _
    split_ifs with h0
    · rw [← hprod, h0]; simp
    · rw [natCast_mod31, Nat.cast_add, Nat.cast_mul, hprod]

/-- Prefix and suffix 3-lists for interleavings with `kL = 2` (`J ∈ {1..6, 10..12}`). -/
def isK2 (J : Fin 20) : Bool :=
  (1 ≤ J.val && J.val ≤ 6) || (10 ≤ J.val && J.val ≤ 12)

def pref3List (J : Fin 20) (a0 a1 b0 : ℕ) : List ℕ :=
  if J.val ≤ 3 then [a0, a1, b0]
  else if J.val ≤ 6 then [a0, b0, a1]
  else [b0, a0, a1]

def suff3List (J : Fin 20) (a2 b1 b2 : ℕ) : List ℕ :=
  if J.val = 1 ∨ J.val = 4 ∨ J.val = 10 then [a2, b1, b2]
  else if J.val = 2 ∨ J.val = 5 ∨ J.val = 11 then [b1, a2, b2]
  else [b1, b2, a2]

def pref3N (J : Fin 20) (a0 a1 b0 : ℕ) : ℕ :=
  if J.val ≤ 3 then s3FromN 0 a0 a1 b0
  else if J.val ≤ 6 then s3FromN 0 a0 b0 a1
  else s3FromN 0 b0 a0 a1

def suff3N (J : Fin 20) (acc a2 b1 b2 : ℕ) : ℕ :=
  if J.val = 1 ∨ J.val = 4 ∨ J.val = 10 then s3FromN acc a2 b1 b2
  else if J.val = 2 ∨ J.val = 5 ∨ J.val = 11 then s3FromN acc b1 a2 b2
  else s3FromN acc b1 b2 a2

theorem pref3N_cast (J : Fin 20) (a0 a1 b0 : ℕ) :
    (pref3N J a0 a1 b0 : ZMod 31) = simplexValFrom 0 (pref3List J a0 a1 b0) := by
  unfold pref3N pref3List
  split_ifs <;> exact s3FromN_cast ..

theorem suff3N_cast (J : Fin 20) (acc a2 b1 b2 : ℕ) :
    (suff3N J acc a2 b1 b2 : ZMod 31) = simplexValFrom acc (suff3List J a2 b1 b2) := by
  unfold suff3N suff3List
  split_ifs <;> exact s3FromN_cast ..

theorem weights_pref3List (J : Fin 20) (a0 a1 b0 : ℕ) :
    weights (pref3List J a0 a1 b0) = a0 + a1 + b0 + 3 := by
  unfold pref3List weights
  split_ifs <;> simp <;> omega

theorem mergeExpList_split_k2 (J : Fin 20) (hJ : isK2 J = true) (a b : ℕ × ℕ × ℕ) :
    mergeExpList J a b = pref3List J a.1 a.2.1 b.1 ++ suff3List J a.2.2 b.2.1 b.2.2 := by
  fin_cases J <;> first
    | (exfalso; revert hJ; decide)
    | rfl

/-- Cut-at-3 bucketed contraction for interleavings with `kL = 2`. -/
def pairEval2N (J : Fin 20) (PL PR : List PolyTermN) : ℕ :=
  let gL := groupByKey (fun t : PolyTermN => (t.1.1 + t.1.2.1, t.1.2.2)) PL
  let gR := groupByKey (fun t : PolyTermN => t.1.1) PR
  gR.foldl (fun accR kvR =>
    let b0 := kvR.1
    let B := kvR.2
    gL.foldl (fun accL kvL =>
      let sL := kvL.1.1
      let a2 := kvL.1.2
      let A := kvL.2
      let lv := A.foldl (fun a tA => (a + tA.2 * pref3N J tA.1.1 tA.1.2.1 b0) % 31) 0
      if lv = 0 then accL
      else
        let rv := B.foldl (fun a tB => (a + tB.2 * suff3N J (sL + b0 + 3) a2 tB.1.2.1 tB.1.2.2) % 31) 0
        (accL + lv * rv) % 31) accR) 0

private def w2Term (J : Fin 20) (b0 : ℕ) (kL : ℕ × ℕ) (tA tB : PolyTermN) : ZMod 31 :=
  (tA.2 : ZMod 31) * simplexValFrom 0 (pref3List J tA.1.1 tA.1.2.1 b0)
    * ((tB.2 : ZMod 31) * simplexValFrom (kL.1 + b0 + 3) (suff3List J kL.2 tB.1.2.1 tB.1.2.2))

private theorem pairEval2N_inner (J : Fin 20) (PL : List PolyTermN) (accR : ℕ)
    (kvR : ℕ × List PolyTermN) :
    let gL := groupByKey (fun t : PolyTermN => (t.1.1 + t.1.2.1, t.1.2.2)) PL
    ((gL.foldl (fun accL kvL =>
        let sL := kvL.1.1
        let a2 := kvL.1.2
        let A := kvL.2
        let lv := A.foldl (fun a tA => (a + tA.2 * pref3N J tA.1.1 tA.1.2.1 kvR.1) % 31) 0
        if lv = 0 then accL
        else
          let rv := kvR.2.foldl (fun a tB => (a + tB.2 * suff3N J (sL + kvR.1 + 3) a2 tB.1.2.1 tB.1.2.2) % 31) 0
          (accL + lv * rv) % 31) accR : ℕ) : ZMod 31)
    = (accR : ZMod 31)
      + (PL.map fun tA =>
          (kvR.2.map fun tB => w2Term J kvR.1 (tA.1.1 + tA.1.2.1, tA.1.2.2) tA tB).sum).sum := by
  dsimp only
  rw [foldl_step_mod31 _ (fun kvL =>
      (kvL.2.map fun tA => (kvR.2.map fun tB => w2Term J kvR.1 kvL.1 tA tB).sum).sum)]
  · congr 1
    exact sum_groupByKey (fun t : PolyTermN => (t.1.1 + t.1.2.1, t.1.2.2))
      (fun kL tA => (kvR.2.map fun tB => w2Term J kvR.1 kL tA tB).sum) PL
  · intro a kvL
    set lv := kvL.2.foldl (fun a tA => (a + tA.2 * pref3N J tA.1.1 tA.1.2.1 kvR.1) % 31) 0
    have hlv : (lv : ZMod 31) = (kvL.2.map fun tA => (tA.2 : ZMod 31) * simplexValFrom 0 (pref3List J tA.1.1 tA.1.2.1 kvR.1)).sum := by
      simpa [lv, Nat.cast_mul, pref3N_cast] using
        foldl_add_mod31 (fun tA : PolyTermN => tA.2 * pref3N J tA.1.1 tA.1.2.1 kvR.1) kvL.2 0
    set rv := kvR.2.foldl (fun a tB => (a + tB.2 * suff3N J (kvL.1.1 + kvR.1 + 3) kvL.1.2 tB.1.2.1 tB.1.2.2) % 31) 0
    have hrv : (rv : ZMod 31) = (kvR.2.map fun tB => (tB.2 : ZMod 31) * simplexValFrom (kvL.1.1 + kvR.1 + 3) (suff3List J kvL.1.2 tB.1.2.1 tB.1.2.2)).sum := by
      simpa [rv, Nat.cast_mul, suff3N_cast] using
        foldl_add_mod31 (fun tB : PolyTermN => tB.2 * suff3N J (kvL.1.1 + kvR.1 + 3) kvL.1.2 tB.1.2.1 tB.1.2.2) kvR.2 0
    have hprod : (lv : ZMod 31) * (rv : ZMod 31)
        = (kvL.2.map fun tA => (kvR.2.map fun tB => w2Term J kvR.1 kvL.1 tA tB).sum).sum := by
      rw [hlv, hrv, list_sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro tA _
      exact list_sum_map_mul_left _ _ _
    change ((if lv = 0 then a else (a + lv * rv) % 31 : ℕ) : ZMod 31) = _
    split_ifs with h0
    · rw [← hprod, h0]; simp
    · rw [natCast_mod31, Nat.cast_add, Nat.cast_mul, hprod]

theorem pairEval2N_cast (J : Fin 20) (hJ : isK2 J = true) (PL PR : List PolyTermN) :
    (pairEval2N J PL PR : ZMod 31) = pairEval J (toPoly PL) (toPoly PR) := by
  unfold pairEval2N
  dsimp only
  rw [foldl_step_mod31 _ (fun kvR =>
      (PL.map fun tA =>
        (kvR.2.map fun tB => w2Term J kvR.1 (tA.1.1 + tA.1.2.1, tA.1.2.2) tA tB).sum).sum)
      (pairEval2N_inner J PL)]
  rw [Nat.cast_zero, zero_add, list_sum_map_swap]
  unfold pairEval
  rw [evalPoly_toPoly]
  congr 1
  apply List.map_congr_left
  intro tA _
  rw [sum_groupByKey (fun t : PolyTermN => t.1.1)
    (fun b0 tB => w2Term J b0 (tA.1.1 + tA.1.2.1, tA.1.2.2) tA tB) PR]
  rw [evalPoly_toPoly, list_sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro tB _
  rw [mergeExpList_split_k2 J hJ tA.1 tB.1, simplexVal_append, weights_pref3List]
  unfold w2Term simplexVal
  ring

end FindStat494
