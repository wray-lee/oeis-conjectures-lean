import Proofs.FindStat494_Peel

/-!
Symbolic 8-pattern state transition, merge-sort canonicalization, and the
12-step peeling soundness theorem for both `30 → 18` and `18 → 6`.
-/

namespace FindStat494

/-- A symbolic term `(pat, (a, b, c), coef)` in the front peel state. -/
abbrev StateTerm := Pat × (ℕ × ℕ × ℕ) × ZMod 31

/-- Sum of the three front exponents. -/
def expSum (e : ℕ × ℕ × ℕ) : ℕ := e.1 + e.2.1 + e.2.2

/-- 3-bit integer code for a pattern, used purely as a merge-sort key. -/
def patCode (p : Pat) : ℕ :=
  (if p.1 then 4 else 0) + (if p.2.1 then 2 else 0) + (if p.2.2 then 1 else 0)

/-- Integer sort key for a `(pat, exp)` pair. -/
def keyOf (p : Pat) (e : ℕ × ℕ × ℕ) : ℕ :=
  (((patCode p * 32 + e.1) * 32) + e.2.1) * 32 + e.2.2

/-- Two-sided exponent function on `Fin M`: front `(eL.1, eL.2.1, eL.2.2)` on
`0, 1, 2` and tail `(eR.1, eR.2.1, eR.2.2)` on `M - 1, M - 2, M - 3`. -/
def bothExp (M : ℕ) (eL eR : ℕ × ℕ × ℕ) : Fin M → ℕ :=
  fun v =>
    if v.val = 0 then eL.1
    else if v.val = 1 then eL.2.1
    else if v.val = 2 then eL.2.2
    else if v.val + 1 = M then eR.1
    else if v.val + 2 = M then eR.2.1
    else if v.val + 3 = M then eR.2.2
    else 0

theorem bothExp_zero (M : ℕ) :
    bothExp M (0, 0, 0) (0, 0, 0) = fun _ => 0 := by
  funext v
  unfold bothExp
  split_ifs <;> rfl

theorem bothExp_rev_18 (eL : ℕ × ℕ × ℕ) :
    (fun v : Fin 18 => bothExp 18 eL (0, 0, 0) v.rev) = bothExp 18 (0, 0, 0) eL := by
  funext v
  unfold bothExp
  simp only [Fin.val_rev]
  have hv := v.2
  split_ifs <;> first | rfl | omega

theorem sum_bothExp (N : ℕ) (eL eR : ℕ × ℕ × ℕ) :
    ∑ v : Fin (N + 6), bothExp (N + 6) eL eR v = expSum eL + expSum eR := by
  have hpt : ∀ v : Fin (N + 6),
      bothExp (N + 6) eL eR v
        = (if v = ⟨0, by omega⟩ then eL.1 else 0)
          + (if v = ⟨1, by omega⟩ then eL.2.1 else 0)
          + (if v = ⟨2, by omega⟩ then eL.2.2 else 0)
          + (if v = ⟨N + 5, by omega⟩ then eR.1 else 0)
          + (if v = ⟨N + 4, by omega⟩ then eR.2.1 else 0)
          + (if v = ⟨N + 3, by omega⟩ then eR.2.2 else 0) := by
    intro v
    unfold bothExp
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold expSum
  omega

theorem restExp_bothExp (N : ℕ) (eL eR : ℕ × ℕ × ℕ) :
    restExp (bothExp (N + 7) eL eR) = bothExp (N + 6) (eL.2.1, eL.2.2, 0) eR := by
  funext ⟨k, hk⟩
  unfold restExp bothExp
  dsimp only [Fin.val_succ]
  have h0 : ¬ (k + 1 = 0) := by omega
  have h1 : (k + 1 = 1) ↔ (k = 0) := by omega
  have h2 : (k + 1 = 2) ↔ (k = 1) := by omega
  have h3 : (k + 1 + 1 = N + 7) ↔ (k + 1 = N + 6) := by omega
  have h4 : (k + 1 + 2 = N + 7) ↔ (k + 2 = N + 6) := by omega
  have h5 : (k + 1 + 3 = N + 7) ↔ (k + 3 = N + 6) := by omega
  simp only [h0, ite_false, h1, h2, h3, h4, h5]
  by_cases hk2 : k = 2
  · subst hk2
    have a1 : ¬ (2 + 1 = N + 6) := by omega
    have a2 : ¬ (2 + 2 = N + 6) := by omega
    have a3 : ¬ (2 + 3 = N + 6) := by omega
    simp [a1, a2, a3]
  · simp [hk2]

theorem modExp_bothExp (N : ℕ) (b c d : ℕ) (eR : ℕ × ℕ × ℕ) (j : Fin 3) :
    modExp (bothExp (N + 6) (b, c, 0) eR) ⟨j.val, by have := j.2; omega⟩ d
      = bothExp (N + 6)
          (match j with
            | ⟨0, _⟩ => (b + d, c, 0)
            | ⟨1, _⟩ => (b, c + d, 0)
            | ⟨2, _⟩ => (b, c, d)) eR := by
  funext ⟨k, hk⟩
  fin_cases j
  · by_cases h : (⟨k, hk⟩ : Fin (N + 6)) = ⟨0, by omega⟩
    · have hk0 : k = 0 := congrArg Fin.val h
      subst hk0
      simp [modExp, bothExp]
    · have hk0 : k ≠ 0 := fun he => h (Fin.ext he)
      simp only [modExp, Function.update_of_ne h]
      unfold bothExp; dsimp only; simp only [hk0, ite_false]
  · by_cases h : (⟨k, hk⟩ : Fin (N + 6)) = ⟨1, by omega⟩
    · have hk1 : k = 1 := congrArg Fin.val h
      subst hk1
      simp [modExp, bothExp]
    · have hk1 : k ≠ 1 := fun he => h (Fin.ext he)
      simp only [modExp, Function.update_of_ne h]
      unfold bothExp; dsimp only; simp only [hk1, ite_false]
  · by_cases h : (⟨k, hk⟩ : Fin (N + 6)) = ⟨2, by omega⟩
    · have hk2 : k = 2 := congrArg Fin.val h
      subst hk2
      simp [modExp, bothExp]
    · have hk2 : k ≠ 2 := fun he => h (Fin.ext he)
      simp only [modExp, Function.update_of_ne h]
      unfold bothExp; dsimp only; simp only [hk2, ite_false]

/-- Evaluate a list of front state terms at size `M` with fixed tail `(eR, tailPat)`. -/
def evalState2 (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat) (S : List StateTerm) : ZMod 31 :=
  S.foldr (fun t acc => t.2.2 * weightedSum2 (bothExp M t.2.1 eR) t.1 tailPat + acc) 0

theorem evalState2_nil (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat) :
    evalState2 M eR tailPat [] = 0 := rfl

theorem evalState2_cons (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (t : StateTerm) (S : List StateTerm) :
    evalState2 M eR tailPat (t :: S)
      = t.2.2 * weightedSum2 (bothExp M t.2.1 eR) t.1 tailPat
        + evalState2 M eR tailPat S := rfl

theorem evalState2_append (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (S₁ S₂ : List StateTerm) :
    evalState2 M eR tailPat (S₁ ++ S₂)
      = evalState2 M eR tailPat S₁ + evalState2 M eR tailPat S₂ := by
  induction S₁ with
  | nil => simp [evalState2]
  | cons t S ih =>
    rw [List.cons_append, evalState2_cons, evalState2_cons, ih]
    ring

/-- Merge two term lists by `keyOf`, combining coefficients of equal `(pat, exp)` keys.
Soundness holds unconditionally without requiring sortedness. -/
def mergeTerms : List StateTerm → List StateTerm → List StateTerm
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      let c := x.2.2 + y.2.2
      if c = 0 then mergeTerms xs ys else (x.1, x.2.1, c) :: mergeTerms xs ys
    else if keyOf x.1 x.2.1 ≤ keyOf y.1 y.2.1 then
      x :: mergeTerms xs (y :: ys)
    else
      y :: mergeTerms (x :: xs) ys

theorem evalState2_mergeTerms (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (xs ys : List StateTerm) :
    evalState2 M eR tailPat (mergeTerms xs ys)
      = evalState2 M eR tailPat xs + evalState2 M eR tailPat ys := by
  induction xs generalizing ys with
  | nil => simp [mergeTerms, evalState2_nil]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeTerms, evalState2_nil]
    | cons y ys ihy =>
      unfold mergeTerms
      by_cases hkey : x.1 = y.1 ∧ x.2.1 = y.2.1
      · rw [if_pos hkey]
        dsimp only
        by_cases hc : x.2.2 + y.2.2 = 0
        · rw [if_pos hc]
          obtain ⟨hp, he⟩ := hkey
          rw [ihx ys, evalState2_cons, evalState2_cons, hp, he]
          calc evalState2 M eR tailPat xs + evalState2 M eR tailPat ys
              = (x.2.2 + y.2.2) * weightedSum2 (bothExp M y.2.1 eR) y.1 tailPat
                + evalState2 M eR tailPat xs + evalState2 M eR tailPat ys := by rw [hc]; ring
            _ = _ := by ring
        · rw [if_neg hc]
          obtain ⟨hp, he⟩ := hkey
          rw [evalState2_cons, ihx ys, evalState2_cons, evalState2_cons, hp, he]
          ring
      · rw [if_neg hkey]
        by_cases hle : keyOf x.1 x.2.1 ≤ keyOf y.1 y.2.1
        · rw [if_pos hle, evalState2_cons, ihx (y :: ys)]
          simp only [evalState2_cons]
          ring
        · rw [if_neg hle, evalState2_cons, ihy]
          simp only [evalState2_cons]
          ring

theorem mem_mergeTerms_key {xs ys : List StateTerm} {u : StateTerm}
    (hu : u ∈ mergeTerms xs ys) :
    (∃ x ∈ xs, u.1 = x.1 ∧ u.2.1 = x.2.1) ∨ (∃ y ∈ ys, u.1 = y.1 ∧ u.2.1 = y.2.1) := by
  induction xs generalizing ys with
  | nil =>
    simp only [mergeTerms] at hu
    exact Or.inr ⟨u, hu, rfl, rfl⟩
  | cons x xs ihx =>
    induction ys with
    | nil =>
      simp only [mergeTerms] at hu
      exact Or.inl ⟨u, hu, rfl, rfl⟩
    | cons y ys ihy =>
      unfold mergeTerms at hu
      by_cases hkey : x.1 = y.1 ∧ x.2.1 = y.2.1
      · rw [if_pos hkey] at hu
        dsimp only at hu
        by_cases hc : x.2.2 + y.2.2 = 0
        · rw [if_pos hc] at hu
          rcases ihx hu with ⟨x', hx', h1, h2⟩ | ⟨y', hy', h1, h2⟩
          · exact Or.inl ⟨x', List.mem_cons_of_mem _ hx', h1, h2⟩
          · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', h1, h2⟩
        · rw [if_neg hc, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact Or.inl ⟨x, List.mem_cons_self, rfl, rfl⟩
          · rcases ihx hu' with ⟨x', hx', h1, h2⟩ | ⟨y', hy', h1, h2⟩
            · exact Or.inl ⟨x', List.mem_cons_of_mem _ hx', h1, h2⟩
            · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', h1, h2⟩
      · rw [if_neg hkey] at hu
        by_cases hle : keyOf x.1 x.2.1 ≤ keyOf y.1 y.2.1
        · rw [if_pos hle, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact Or.inl ⟨u, List.mem_cons_self, rfl, rfl⟩
          · rcases ihx hu' with ⟨x', hx', h1, h2⟩ | ⟨y', hy', h1, h2⟩
            · exact Or.inl ⟨x', List.mem_cons_of_mem _ hx', h1, h2⟩
            · exact Or.inr ⟨y', hy', h1, h2⟩
        · rw [if_neg hle, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact Or.inr ⟨u, List.mem_cons_self, rfl, rfl⟩
          · rcases ihy hu' with ⟨x', hx', h1, h2⟩ | ⟨y', hy', h1, h2⟩
            · exact Or.inl ⟨x', hx', h1, h2⟩
            · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', h1, h2⟩

/-- One pairwise merge pass over a list of term lists. -/
def mergePass : List (List StateTerm) → List (List StateTerm)
  | a :: b :: rest => mergeTerms a b :: mergePass rest
  | xs => xs

theorem evalState2_mergePass (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (xss : List (List StateTerm)) :
    ((mergePass xss).map (evalState2 M eR tailPat)).sum
      = (xss.map (evalState2 M eR tailPat)).sum := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [mergePass, List.map_cons, List.sum_cons,
      evalState2_mergeTerms, evalState2_mergePass M eR tailPat rest]
    ring

theorem mem_mergePass_key {xss : List (List StateTerm)} {ys : List StateTerm} {u : StateTerm}
    (hys : ys ∈ mergePass xss) (hu : u ∈ ys) :
    ∃ xs ∈ xss, ∃ x ∈ xs, u.1 = x.1 ∧ u.2.1 = x.2.1 := by
  match xss with
  | [] => simp [mergePass] at hys
  | [a] =>
    simp only [mergePass, List.mem_singleton] at hys
    subst hys
    exact ⟨ys, List.mem_singleton_self _, u, hu, rfl, rfl⟩
  | a :: b :: rest =>
    simp only [mergePass, List.mem_cons] at hys
    rcases hys with rfl | hys'
    · rcases mem_mergeTerms_key hu with ⟨x, hx, h1, h2⟩ | ⟨y, hy, h1, h2⟩
      · exact ⟨a, List.mem_cons_self, x, hx, h1, h2⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, y, hy, h1, h2⟩
    · obtain ⟨xs, hxs, x, hx, h1, h2⟩ := mem_mergePass_key hys' hu
      exact ⟨xs, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxs), x, hx, h1, h2⟩

/-- Fueled bottom-up merge sort (fuel 14 suffices for up to `2^14 = 16384` terms). -/
def mergeAllFuel : ℕ → List (List StateTerm) → List StateTerm
  | 0, xss => xss.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | k + 1, xss => mergeAllFuel k (mergePass xss)

theorem evalState2_flatten (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (xss : List (List StateTerm)) :
    evalState2 M eR tailPat xss.flatten = (xss.map (evalState2 M eR tailPat)).sum := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.flatten_cons, evalState2_append, ih, List.map_cons, List.sum_cons]

theorem evalState2_mergeAllFuel (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (k : ℕ) (xss : List (List StateTerm)) :
    evalState2 M eR tailPat (mergeAllFuel k xss)
      = (xss.map (evalState2 M eR tailPat)).sum := by
  induction k generalizing xss with
  | zero => exact evalState2_flatten M eR tailPat xss
  | succ k ih =>
    match xss with
    | [] => rfl
    | [xs] => simp [mergeAllFuel]
    | a :: b :: rest =>
      simpa [mergeAllFuel, evalState2_mergePass] using ih (mergePass (a :: b :: rest))

theorem mem_mergeAllFuel_key {k : ℕ} {xss : List (List StateTerm)} {u : StateTerm}
    (hu : u ∈ mergeAllFuel k xss) :
    ∃ xs ∈ xss, ∃ x ∈ xs, u.1 = x.1 ∧ u.2.1 = x.2.1 := by
  induction k generalizing xss with
  | zero =>
    simp only [mergeAllFuel, List.mem_flatten] at hu
    obtain ⟨xs, hxs, hux⟩ := hu
    exact ⟨xs, hxs, u, hux, rfl, rfl⟩
  | succ k ih =>
    match xss with
    | [] => simp [mergeAllFuel] at hu
    | [xs] =>
      simp only [mergeAllFuel] at hu
      exact ⟨xs, List.mem_singleton_self _, u, hu, rfl, rfl⟩
    | a :: b :: rest =>
      simp only [mergeAllFuel] at hu
      obtain ⟨ys, hys, y, hy, h1, h2⟩ := ih hu
      obtain ⟨xs, hxs, x, hx, h3, h4⟩ := mem_mergePass_key hys hy
      exact ⟨xs, hxs, x, hx, h1.trans h3, h2.trans h4⟩

/-- Canonicalize a list of terms by bottom-up merge sort. -/
def canonTerms (L : List StateTerm) : List StateTerm :=
  mergeAllFuel 14 (L.map fun t => if t.2.2 = 0 then [] else [t])

theorem evalState2_canonTerms (M : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat)
    (L : List StateTerm) :
    evalState2 M eR tailPat (canonTerms L) = evalState2 M eR tailPat L := by
  unfold canonTerms
  rw [evalState2_mergeAllFuel]
  induction L with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons, evalState2_cons]
    rw [ih]
    split_ifs with h0
    · simp [evalState2_nil, h0]
    · simp [evalState2_cons, evalState2_nil]

theorem mem_canonTerms_key {L : List StateTerm} {u : StateTerm}
    (hu : u ∈ canonTerms L) : ∃ t ∈ L, u.1 = t.1 ∧ u.2.1 = t.2.1 := by
  unfold canonTerms at hu
  obtain ⟨xs, hxs, x, hx, h1, h2⟩ := mem_mergeAllFuel_key hu
  simp only [List.mem_map] at hxs
  obtain ⟨t, ht, rfl⟩ := hxs
  split_ifs at hx with h0
  · simp at hx
  · simp only [List.mem_singleton] at hx
    rw [hx] at h1 h2
    exact ⟨t, ht, h1, h2⟩

/-- Sign `(-1)^{|activeSet pat|}` computed directly from `pat`. -/
def activeCardSign (pat : Pat) : ZMod 31 :=
  (if pat.1 then -1 else 1) * (if pat.2.1 then -1 else 1) * (-1)

theorem activeCardSign_eq (pat : Pat) :
    activeCardSign pat = (-1 : ZMod 31) ^ (activeSet pat).card := by
  rcases pat with ⟨p01, p02, p12⟩
  cases p01 <;> cases p02 <;> cases p12 <;> decide

/-- Expand one symbolic term according to `peel_step2`. -/
def expandTerm (t : StateTerm) : List StateTerm :=
  let pat := t.1
  let a := t.2.1.1
  let b := t.2.1.2.1
  let c := t.2.1.2.2
  let coef := t.2.2
  let inv := invTab (a + 1)
  let termW : StateTerm := (basePat pat, (b, c, 0), coef * activeCardSign pat * inv)
  let t0 : List StateTerm :=
    if pat.1 then [(boundaryPat pat 0, (b + (a + 1), c, 0), coef * (2 * boundarySign pat 0 * inv))]
    else []
  let t1 : List StateTerm :=
    if pat.2.1 then [(boundaryPat pat 1, (b, c + (a + 1), 0), coef * (2 * boundarySign pat 1 * inv))]
    else []
  let t2 : StateTerm := (boundaryPat pat 2, (b, c, a + 1), coef * (2 * boundarySign pat 2 * inv))
  termW :: (t0 ++ t1 ++ [t2])

theorem expSum_expandTerm {t u : StateTerm} (hu : u ∈ expandTerm t) :
    expSum u.2.1 ≤ expSum t.2.1 + 1 := by
  unfold expandTerm at hu
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | ((h0 | h1) | rfl)
  · unfold expSum; dsimp; omega
  · split_ifs at h0 with hp
    · simp only [List.mem_singleton] at h0; subst h0; unfold expSum; dsimp; omega
    · simp at h0
  · split_ifs at h1 with hp
    · simp only [List.mem_singleton] at h1; subst h1; unfold expSum; dsimp; omega
    · simp at h1
  · unfold expSum; dsimp; omega

theorem evalState2_expandTerm (N : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat) (t : StateTerm)
    (hbound : expSum t.2.1 + expSum eR + (N + 7) ≤ 30) :
    evalState2 (N + 6) eR tailPat (expandTerm t)
      = t.2.2 * weightedSum2 (bothExp (N + 7) t.2.1 eR) t.1 tailPat := by
  have hsum : (∑ v, bothExp (N + 7) t.2.1 eR v) + (N + 7) ≤ 30 := by
    have hs : ∑ v : Fin (N + 7), bothExp (N + 7) t.2.1 eR v = expSum t.2.1 + expSum eR := by
      simpa only [Nat.add_assoc] using sum_bothExp (N + 1) t.2.1 eR
    omega
  rw [peel_step2 N (bothExp (N + 7) t.2.1 eR) t.1 tailPat hsum]
  have he0 : bothExp (N + 7) t.2.1 eR 0 = t.2.1.1 := rfl
  rw [he0, restExp_bothExp N t.2.1 eR]
  have hact_sum : (∑ j ∈ activeSet t.1,
        (2 : ZMod 31) * boundarySign t.1 j
          * weightedSum2 (modExp (bothExp (N + 6) (t.2.1.2.1, t.2.1.2.2, 0) eR)
              ⟨j.val, by have := j.2; omega⟩ (t.2.1.1 + 1))
              (boundaryPat t.1 j) tailPat)
      = (if t.1.1 then (2 : ZMod 31) * boundarySign t.1 0
            * weightedSum2 (bothExp (N + 6) (t.2.1.2.1 + (t.2.1.1 + 1), t.2.1.2.2, 0) eR)
                (boundaryPat t.1 0) tailPat else 0)
        + (if t.1.2.1 then (2 : ZMod 31) * boundarySign t.1 1
            * weightedSum2 (bothExp (N + 6) (t.2.1.2.1, t.2.1.2.2 + (t.2.1.1 + 1), 0) eR)
                (boundaryPat t.1 1) tailPat else 0)
        + (2 : ZMod 31) * boundarySign t.1 2
            * weightedSum2 (bothExp (N + 6) (t.2.1.2.1, t.2.1.2.2, t.2.1.1 + 1) eR)
                (boundaryPat t.1 2) tailPat := by
    unfold activeSet
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp only [edge0Bit, ite_true, modExp_bothExp]
  rw [hact_sum, ← activeCardSign_eq]
  unfold expandTerm
  rw [evalState2_cons, evalState2_append, evalState2_append]
  have ht0 : evalState2 (N + 6) eR tailPat
        (if t.1.1 then [(boundaryPat t.1 0, (t.2.1.2.1 + (t.2.1.1 + 1), t.2.1.2.2, 0),
            t.2.2 * (2 * boundarySign t.1 0 * invTab (t.2.1.1 + 1)))] else [])
      = if t.1.1 then t.2.2 * (2 * boundarySign t.1 0 * invTab (t.2.1.1 + 1))
            * weightedSum2 (bothExp (N + 6) (t.2.1.2.1 + (t.2.1.1 + 1), t.2.1.2.2, 0) eR)
                (boundaryPat t.1 0) tailPat else 0 := by
    split_ifs <;> simp [evalState2_cons, evalState2_nil]
  have ht1 : evalState2 (N + 6) eR tailPat
        (if t.1.2.1 then [(boundaryPat t.1 1, (t.2.1.2.1, t.2.1.2.2 + (t.2.1.1 + 1), 0),
            t.2.2 * (2 * boundarySign t.1 1 * invTab (t.2.1.1 + 1)))] else [])
      = if t.1.2.1 then t.2.2 * (2 * boundarySign t.1 1 * invTab (t.2.1.1 + 1))
            * weightedSum2 (bothExp (N + 6) (t.2.1.2.1, t.2.1.2.2 + (t.2.1.1 + 1), 0) eR)
                (boundaryPat t.1 1) tailPat else 0 := by
    split_ifs <;> simp [evalState2_cons, evalState2_nil]
  rw [ht0, ht1, evalState2_cons, evalState2_nil]
  cases t.1.1 <;> cases t.1.2.1 <;> simp <;> ring

/-- One canonicalized symbolic peel step. -/
def stepState (S : List StateTerm) : List StateTerm :=
  canonTerms (S.flatMap expandTerm)

theorem stepState_bound {S : List StateTerm} {B : ℕ}
    (hB : ∀ t ∈ S, expSum t.2.1 ≤ B) :
    ∀ u ∈ stepState S, expSum u.2.1 ≤ B + 1 := by
  intro u hu
  obtain ⟨v, hv, _, he⟩ := mem_canonTerms_key hu
  simp only [List.mem_flatMap] at hv
  obtain ⟨t, ht, hvt⟩ := hv
  have h1 := expSum_expandTerm hvt
  have h2 := hB t ht
  rw [he]
  omega

theorem evalState2_stepState (N : ℕ) (eR : ℕ × ℕ × ℕ) (tailPat : Pat) (S : List StateTerm)
    (hbound : ∀ t ∈ S, expSum t.2.1 + expSum eR + (N + 7) ≤ 30) :
    evalState2 (N + 6) eR tailPat (stepState S)
      = evalState2 (N + 7) eR tailPat S := by
  unfold stepState
  rw [evalState2_canonTerms]
  induction S with
  | nil => rfl
  | cons t rest ih =>
    rw [List.flatMap_cons, evalState2_append, evalState2_cons,
      evalState2_expandTerm N eR tailPat t (hbound t List.mem_cons_self),
      ih (fun s hs => hbound s (List.mem_cons_of_mem _ hs))]

/-- Initial symbolic state at `M = 30` (or `M = 18` after reversal). -/
def initState : List StateTerm := [(allPat, (0, 0, 0), 1)]

/-- Iterated symbolic state after `k` peel steps. -/
def stateAfter : ℕ → List StateTerm
  | 0 => initState
  | k + 1 => stepState (stateAfter k)

theorem stateAfter_bound : ∀ k : ℕ, ∀ t ∈ stateAfter k, expSum t.2.1 ≤ k
  | 0 => by
    intro t ht
    simp only [stateAfter, initState, List.mem_singleton] at ht
    subst ht
    rfl
  | k + 1 => stepState_bound (stateAfter_bound k)

/-- General `k`-step peeling soundness (`k ≤ 12`): starting from `M0 + k` with
`expSum eR + M0 + k ≤ 30` and `6 ≤ M0`, `k` peels reduce `weightedSum2` to
`evalState2 M0 eR tailPat (stateAfter k)`. -/
theorem peel_iter (M0 : ℕ) (hM0 : 6 ≤ M0) (eR : ℕ × ℕ × ℕ) (tailPat : Pat) :
    ∀ k : ℕ, expSum eR + M0 + k ≤ 30 →
      weightedSum2 (bothExp (M0 + k) (0, 0, 0) eR) allPat tailPat
        = evalState2 M0 eR tailPat (stateAfter k)
  | 0, _ => by
    simp [stateAfter, initState, evalState2_cons, evalState2_nil]
  | k + 1, hk => by
    have hprev := peel_iter (M0 + 1) (by omega) eR tailPat k (by omega)
    have hM0_eq : M0 = (M0 - 6) + 6 := by omega
    have hstep := evalState2_stepState (M0 - 6) eR tailPat (stateAfter k) (fun t ht => by
      have hb := stateAfter_bound k t ht
      omega)
    have h1 : M0 + (k + 1) = (M0 + 1) + k := by omega
    have h2 : (M0 - 6) + 7 = M0 + 1 := by omega
    have h3 : (M0 - 6) + 6 = M0 := by omega
    rw [h1, hprev]
    rw [h2, h3] at hstep
    exact hstep.symm

/-- Double-peel reduction from `Fin 30` to `Fin 6`: 12 peels (`30 → 18`), vertex
reversal at `M = 18`, and 12 peels (`18 → 6`). -/
theorem double_peel_30 :
    weightedSum2 (M := 30) (fun _ => 0) allPat allPat
      = (stateAfter 12).foldr (fun tR accR =>
          tR.2.2 * revSign18 tR.1
            * evalState2 6 tR.2.1 tR.1 (stateAfter 12) + accR) 0 := by
  rw [← bothExp_zero 30]
  have h1 := peel_iter 18 (by omega) (0, 0, 0) allPat 12 (by decide)
  rw [h1]
  have hfold : ∀ (S S2 : List StateTerm),
      (∀ tR ∈ S, weightedSum2 (bothExp 18 (0, 0, 0) tR.2.1) allPat tR.1 = evalState2 6 tR.2.1 tR.1 S2) →
      evalState2 18 (0, 0, 0) allPat S
        = S.foldr (fun tR accR =>
            tR.2.2 * revSign18 tR.1
              * evalState2 6 tR.2.1 tR.1 S2 + accR) 0 := by
    intro S S2 hS
    induction S with
    | nil => simp only [evalState2_nil, List.foldr_nil]
    | cons tR rest ih =>
      rw [evalState2_cons, List.foldr_cons,
        ih (fun s hs => hS s (List.mem_cons_of_mem _ hs))]
      have hterm : tR.2.2 * weightedSum2 (bothExp 18 tR.2.1 (0, 0, 0)) tR.1 allPat
          = tR.2.2 * revSign18 tR.1 * evalState2 6 tR.2.1 tR.1 S2 := by
        rw [rev_weightedSum2_18, bothExp_rev_18, hS tR List.mem_cons_self]
        ring
      rw [hterm]
  exact hfold (stateAfter 12) (stateAfter 12) (fun tR htR =>
    peel_iter 6 (by omega) tR.2.1 tR.1 12 (by have := stateAfter_bound 12 tR htR; omega))

end FindStat494
