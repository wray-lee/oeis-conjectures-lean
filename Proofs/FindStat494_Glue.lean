import Proofs.FindStat494_State

/-!
Fin 6 gluing reduction: decomposes `Equiv.Perm (Fin 6)` into 20 interleavings
times `S_3 × S_3`, proves the exact sign factorization, collapses `stateAfter 12`
into 6 sparse 3-variable polynomials, applies vertex-reversal symmetry to cut the
20 interleavings to 10, and proves the rank-1 row-grouping and slot-3 factored
contraction soundness lemmas.
-/

namespace FindStat494

/-- A monomial term `((a0, a1, a2), coef)` in a 3-variable sparse polynomial. -/
abbrev PolyTerm := (ℕ × ℕ × ℕ) × ZMod 31

/-- The 6 permutations of `Fin 3` in lexicographic order. -/
def perm3Fun (p : Fin 6) (r : Fin 3) : Fin 3 :=
  match p.val, r.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

def perm3InvFun (p : Fin 6) (v : Fin 3) : Fin 3 :=
  match p.val, v.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, _ => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, _ => 0
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

def perm3 (p : Fin 6) : Fin 3 ≃ Fin 3 where
  toFun := perm3Fun p
  invFun := perm3InvFun p
  left_inv := by intro r; fin_cases p <;> fin_cases r <;> rfl
  right_inv := by intro v; fin_cases p <;> fin_cases v <;> rfl

theorem perm3_injective : Function.Injective perm3 := by
  intro p1 p2 h
  have h0 := Equiv.congr_fun h 0
  have h1 := Equiv.congr_fun h 1
  fin_cases p1 <;> fin_cases p2 <;> simp [perm3, perm3Fun] at h0 h1 ⊢

/-- The 20 strictly increasing 3-element subsets of `Fin 6`, ordered so that
`compInter I = 19 - I` is the complementary 3-subset. -/
def interPos (I : Fin 20) (r : Fin 3) : Fin 6 :=
  match I.val, r.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 4
  | 3, 0 => 0 | 3, 1 => 1 | 3, _ => 5
  | 4, 0 => 0 | 4, 1 => 2 | 4, _ => 3
  | 5, 0 => 0 | 5, 1 => 2 | 5, _ => 4
  | 6, 0 => 0 | 6, 1 => 2 | 6, _ => 5
  | 7, 0 => 0 | 7, 1 => 3 | 7, _ => 4
  | 8, 0 => 0 | 8, 1 => 3 | 8, _ => 5
  | 9, 0 => 0 | 9, 1 => 4 | 9, _ => 5
  | 10, 0 => 1 | 10, 1 => 2 | 10, _ => 3
  | 11, 0 => 1 | 11, 1 => 2 | 11, _ => 4
  | 12, 0 => 1 | 12, 1 => 2 | 12, _ => 5
  | 13, 0 => 1 | 13, 1 => 3 | 13, _ => 4
  | 14, 0 => 1 | 14, 1 => 3 | 14, _ => 5
  | 15, 0 => 1 | 15, 1 => 4 | 15, _ => 5
  | 16, 0 => 2 | 16, 1 => 3 | 16, _ => 4
  | 17, 0 => 2 | 17, 1 => 3 | 17, _ => 5
  | 18, 0 => 2 | 18, 1 => 4 | 18, _ => 5
  | _, 0 => 3 | _, 1 => 4 | _, _ => 5

def compInter (I : Fin 20) : Fin 20 := ⟨19 - I.val, by omega⟩

def interToFun (I : Fin 20) : Fin 3 ⊕ Fin 3 → Fin 6
  | Sum.inl r => interPos I r
  | Sum.inr r => interPos (compInter I) r

def interInvFun (I : Fin 20) (k : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if k = interPos I 0 then Sum.inl 0
  else if k = interPos I 1 then Sum.inl 1
  else if k = interPos I 2 then Sum.inl 2
  else if k = interPos (compInter I) 0 then Sum.inr 0
  else if k = interPos (compInter I) 1 then Sum.inr 1
  else Sum.inr 2

theorem inter_left_inv : ∀ (I : Fin 20) (x : Fin 3 ⊕ Fin 3),
    interInvFun I (interToFun I x) = x := by
  decide

theorem inter_right_inv : ∀ (I : Fin 20) (k : Fin 6),
    interToFun I (interInvFun I k) = k := by
  decide

def interEquiv (I : Fin 20) : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := interToFun I
  invFun := interInvFun I
  left_inv := inter_left_inv I
  right_inv := inter_right_inv I

def fin3SumEquiv6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | Sum.inl r => ⟨r.val, by omega⟩
    | Sum.inr r => ⟨5 - r.val, by omega⟩
  invFun v :=
    if h : v.val < 3 then Sum.inl ⟨v.val, h⟩
    else Sum.inr ⟨5 - v.val, by omega⟩
  left_inv := by intro x; rcases x with r | r <;> fin_cases r <;> rfl
  right_inv := by intro v; fin_cases v <;> rfl

/-- Explicit permutation of `Fin 6` built from `(I, pL, pR)`. -/
def mkPerm6 (I : Fin 20) (pL pR : Fin 6) : Equiv.Perm (Fin 6) :=
  (interEquiv I).symm.trans ((Equiv.sumCongr (perm3 pL) (perm3 pR)).trans fin3SumEquiv6)

theorem mkPerm6_apply_left (I : Fin 20) (pL pR : Fin 6) (r : Fin 3) :
    mkPerm6 I pL pR (interPos I r) = ⟨(perm3 pL r).val, by omega⟩ := by
  unfold mkPerm6
  have h : (interEquiv I).symm (interPos I r) = Sum.inl r :=
    (interEquiv I).symm_apply_apply (Sum.inl r)
  simp [Equiv.trans_apply, h, fin3SumEquiv6]

theorem mkPerm6_apply_right (I : Fin 20) (pL pR : Fin 6) (r : Fin 3) :
    mkPerm6 I pL pR (interPos (compInter I) r) = ⟨5 - (perm3 pR r).val, by omega⟩ := by
  unfold mkPerm6
  have h : (interEquiv I).symm (interPos (compInter I) r) = Sum.inr r :=
    (interEquiv I).symm_apply_apply (Sum.inr r)
  simp [Equiv.trans_apply, h, fin3SumEquiv6]

theorem mkPerm6_symm_lt3 (I : Fin 20) (pL pR : Fin 6) (r : Fin 3) :
    (mkPerm6 I pL pR).symm ⟨r.val, by omega⟩ = interPos I ((perm3 pL).symm r) := by
  apply (mkPerm6 I pL pR).injective
  rw [Equiv.apply_symm_apply, mkPerm6_apply_left]
  exact Fin.ext (by simp [Equiv.apply_symm_apply])

theorem mkPerm6_symm_ge3 (I : Fin 20) (pL pR : Fin 6) (r : Fin 3) :
    (mkPerm6 I pL pR).symm ⟨5 - r.val, by omega⟩ = interPos (compInter I) ((perm3 pR).symm r) := by
  apply (mkPerm6 I pL pR).injective
  rw [Equiv.apply_symm_apply, mkPerm6_apply_right]
  exact Fin.ext (by simp [Equiv.apply_symm_apply])

theorem interPos_ext : ∀ (I1 I2 : Fin 20),
    (∀ r : Fin 3, ∃ s : Fin 3, interPos I1 r = interPos I2 s) → I1 = I2 := by
  decide

theorem mkPerm6_injective :
    Function.Injective (fun x : Fin 20 × Fin 6 × Fin 6 => mkPerm6 x.1 x.2.1 x.2.2) := by
  rintro ⟨I1, pL1, pR1⟩ ⟨I2, pL2, pR2⟩ h
  have hI : I1 = I2 := by
    apply interPos_ext
    intro r
    have hv := Equiv.congr_fun h (interPos I1 r)
    rw [mkPerm6_apply_left] at hv
    cases hinv : interInvFun I2 (interPos I1 r) with
    | inl s =>
      have hpos : interPos I1 r = interPos I2 s := by
        have hr := inter_right_inv I2 (interPos I1 r)
        rw [hinv] at hr
        exact hr.symm
      exact ⟨s, hpos⟩
    | inr s =>
      have hpos : interPos I1 r = interPos (compInter I2) s := by
        have hr := inter_right_inv I2 (interPos I1 r)
        rw [hinv] at hr
        exact hr.symm
      rw [hpos, mkPerm6_apply_right] at hv
      have hv' := congrArg Fin.val hv
      simp only at hv'
      have h1 := (perm3 pL1 r).2
      have h2 := (perm3 pR2 s).2
      omega
  subst hI
  have hpL : pL1 = pL2 := by
    apply perm3_injective
    apply Equiv.ext
    intro r
    have hv := Equiv.congr_fun h (interPos I1 r)
    rw [mkPerm6_apply_left, mkPerm6_apply_left] at hv
    have hv' := congrArg Fin.val hv
    exact Fin.ext hv'
  have hpR : pR1 = pR2 := by
    apply perm3_injective
    apply Equiv.ext
    intro r
    have hv := Equiv.congr_fun h (interPos (compInter I1) r)
    rw [mkPerm6_apply_right, mkPerm6_apply_right] at hv
    have hv' := congrArg Fin.val hv
    simp only at hv'
    have h1 := (perm3 pR1 r).2
    have h2 := (perm3 pR2 r).2
    exact Fin.ext (by omega)
  simp [hpL, hpR]

/-- Bijection between `Fin 20 × Fin 6 × Fin 6` and `Equiv.Perm (Fin 6)`. -/
noncomputable def fin6Equiv : (Fin 20 × Fin 6 × Fin 6) ≃ Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (fun x => mkPerm6 x.1 x.2.1 x.2.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨mkPerm6_injective, ?_⟩
    simp [Fintype.card_perm]
    decide)

/-- Sign contribution of the 3 spine edges for `(p, pat)`. -/
def spineSign (p : Fin 6) (pat : Pat) : ZMod 31 :=
  (if pat.1 ∧ (perm3 p).symm 1 < (perm3 p).symm 0 then -1 else 1)
    * (if pat.2.1 ∧ (perm3 p).symm 2 < (perm3 p).symm 0 then -1 else 1)
    * (if pat.2.2 ∧ (perm3 p).symm 2 < (perm3 p).symm 1 then -1 else 1)

/-- Sign contribution of the 6 cross edges `(0,3),(1,3),(2,3),(1,4),(2,4),(2,5)`. -/
def crossSign (I : Fin 20) (pL pR : Fin 6) : ZMod 31 :=
  let posL0 := interPos I ((perm3 pL).symm 0)
  let posL1 := interPos I ((perm3 pL).symm 1)
  let posL2 := interPos I ((perm3 pL).symm 2)
  let posR0 := interPos (compInter I) ((perm3 pR).symm 2)
  let posR1 := interPos (compInter I) ((perm3 pR).symm 1)
  let posR2 := interPos (compInter I) ((perm3 pR).symm 0)
  (if posR0 < posL0 then -1 else 1)
    * (if posR0 < posL1 then -1 else 1)
    * (if posR0 < posL2 then -1 else 1)
    * (if posR1 < posL1 then -1 else 1)
    * (if posR1 < posL2 then -1 else 1)
    * (if posR2 < posL2 then -1 else 1)

theorem crossSign_compInter : ∀ (I : Fin 20) (pL pR : Fin 6),
    crossSign (compInter I) pR pL = crossSign I pL pR := by
  decide

theorem interPos_strictMono : ∀ (I : Fin 20) (a b : Fin 3),
    interPos I a < interPos I b ↔ a < b := by
  decide

/-- Exact sign factorization on `Fin 6`. -/
theorem revSign18_mul_signP2_fin6 (I : Fin 20) (pL pR : Fin 6) (patL patR : Pat) :
    revSign18 patR * signP2 (mkPerm6 I pL pR) patL patR
      = (-1 : ZMod 31) * crossSign I pL pR * spineSign pL patL * spineSign pR patR := by
  have hedges : graphEdges 6 =
      {((0 : Fin 6), 1), (0, 2), (1, 2),
       (4, 5), (3, 5), (3, 4),
       (0, 3), (1, 3), (2, 3), (1, 4), (2, 4), (2, 5)} := by decide
  unfold signP2
  rw [hedges,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  have hpres : ∀ a b : Fin 6,
      edgePresent 6 patL patR a.1 b.1 =
        if a = 0 ∧ b = 1 then patL.1
        else if a = 0 ∧ b = 2 then patL.2.1
        else if a = 1 ∧ b = 2 then patL.2.2
        else if a = 4 ∧ b = 5 then patR.1
        else if a = 3 ∧ b = 5 then patR.2.1
        else if a = 3 ∧ b = 4 then patR.2.2
        else true := by
    intro a b
    unfold edgePresent
    fin_cases a <;> fin_cases b <;> rfl
  simp only [hpres, ↓reduceIte, eq_self, true_and, and_true, and_self, and_false, false_and, Fin.reduceEq]
  unfold edgeSign
  have hs0 : (mkPerm6 I pL pR).symm 0 = interPos I ((perm3 pL).symm 0) :=
    mkPerm6_symm_lt3 I pL pR 0
  have hs1 : (mkPerm6 I pL pR).symm 1 = interPos I ((perm3 pL).symm 1) :=
    mkPerm6_symm_lt3 I pL pR 1
  have hs2 : (mkPerm6 I pL pR).symm 2 = interPos I ((perm3 pL).symm 2) :=
    mkPerm6_symm_lt3 I pL pR 2
  have hs5 : (mkPerm6 I pL pR).symm 5 = interPos (compInter I) ((perm3 pR).symm 0) :=
    mkPerm6_symm_ge3 I pL pR 0
  have hs4 : (mkPerm6 I pL pR).symm 4 = interPos (compInter I) ((perm3 pR).symm 1) :=
    mkPerm6_symm_ge3 I pL pR 1
  have hs3 : (mkPerm6 I pL pR).symm 3 = interPos (compInter I) ((perm3 pR).symm 2) :=
    mkPerm6_symm_ge3 I pL pR 2
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  have hltL : ∀ a b : Fin 3,
      (interPos I ((perm3 pL).symm a) < interPos I ((perm3 pL).symm b))
        ↔ ((perm3 pL).symm a < (perm3 pL).symm b) :=
    fun a b => interPos_strictMono I _ _
  have hltR : ∀ a b : Fin 3,
      (interPos (compInter I) ((perm3 pR).symm a) < interPos (compInter I) ((perm3 pR).symm b))
        ↔ ((perm3 pR).symm a < (perm3 pR).symm b) :=
    fun a b => interPos_strictMono (compInter I) _ _
  simp only [hltL, hltR]
  have hflipR : ∀ (a b : Fin 3) (bit : Bool), a ≠ b →
      (if bit then (1 : ZMod 31) else -1)
        * (if bit = true then (if (perm3 pR).symm a < (perm3 pR).symm b then (-1 : ZMod 31) else 1) else 1)
      = (-1 : ZMod 31) * (if bit ∧ (perm3 pR).symm b < (perm3 pR).symm a then -1 else 1) := by
    intro a b bit hab
    have hne : (perm3 pR).symm a ≠ (perm3 pR).symm b := fun h => hab ((perm3 pR).symm.injective h)
    cases bit
    · simp
    · by_cases hlt : (perm3 pR).symm a < (perm3 pR).symm b
      · rw [if_pos rfl, if_pos rfl, if_pos hlt, if_neg (by intro h; exact not_lt_of_gt hlt h.2)]; norm_num
      · have hgt : (perm3 pR).symm b < (perm3 pR).symm a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        rw [if_pos rfl, if_pos rfl, if_neg hlt, if_pos ⟨rfl, hgt⟩]; norm_num
  have hfL : ∀ (a b : Fin 3) (bit : Bool),
      (if bit = true then (if (perm3 pL).symm a < (perm3 pL).symm b then (-1 : ZMod 31) else 1) else 1)
        = if bit ∧ (perm3 pL).symm a < (perm3 pL).symm b then -1 else 1 := by
    intro a b bit; cases bit <;> simp
  rw [hfL 1 0 patL.1, hfL 2 0 patL.2.1, hfL 2 1 patL.2.2]
  have hR1 := hflipR 0 1 patR.1 (by decide)
  have hR2 := hflipR 0 2 patR.2.1 (by decide)
  have hR3 := hflipR 1 2 patR.2.2 (by decide)
  unfold revSign18 crossSign spineSign
  calc _ = ((if patR.1 then (1 : ZMod 31) else -1)
              * (if patR.1 = true then (if (perm3 pR).symm 0 < (perm3 pR).symm 1 then -1 else 1) else 1))
            * ((if patR.2.1 then (1 : ZMod 31) else -1)
              * (if patR.2.1 = true then (if (perm3 pR).symm 0 < (perm3 pR).symm 2 then -1 else 1) else 1))
            * ((if patR.2.2 then (1 : ZMod 31) else -1)
              * (if patR.2.2 = true then (if (perm3 pR).symm 1 < (perm3 pR).symm 2 then -1 else 1) else 1))
            * ((if patL.1 ∧ (perm3 pL).symm 1 < (perm3 pL).symm 0 then -1 else 1)
              * (if patL.2.1 ∧ (perm3 pL).symm 2 < (perm3 pL).symm 0 then -1 else 1)
              * (if patL.2.2 ∧ (perm3 pL).symm 2 < (perm3 pL).symm 1 then -1 else 1))
            * ((if interPos (compInter I) ((perm3 pR).symm 2) < interPos I ((perm3 pL).symm 0) then -1 else 1)
              * (if interPos (compInter I) ((perm3 pR).symm 2) < interPos I ((perm3 pL).symm 1) then -1 else 1)
              * (if interPos (compInter I) ((perm3 pR).symm 2) < interPos I ((perm3 pL).symm 2) then -1 else 1)
              * (if interPos (compInter I) ((perm3 pR).symm 1) < interPos I ((perm3 pL).symm 1) then -1 else 1)
              * (if interPos (compInter I) ((perm3 pR).symm 1) < interPos I ((perm3 pL).symm 2) then -1 else 1)
              * (if interPos (compInter I) ((perm3 pR).symm 0) < interPos I ((perm3 pL).symm 2) then -1 else 1)) := by ring
    _ = _ := by rw [hR1, hR2, hR3]; ring

/-- Select coordinate `r : Fin 3` of a triple `e`. -/
def get3 (e : ℕ × ℕ × ℕ) (r : Fin 3) : ℕ :=
  match r with
  | ⟨0, _⟩ => e.1
  | ⟨1, _⟩ => e.2.1
  | ⟨2, _⟩ => e.2.2

/-- Permute a triple of exponents according to `p : Fin 6`. -/
def permExp (p : Fin 6) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (get3 e (perm3 p 0), get3 e (perm3 p 1), get3 e (perm3 p 2))

/-- Merge two exponent triples into a length-6 list according to interleaving `I`. -/
def mergeExpList (I : Fin 20) (a b : ℕ × ℕ × ℕ) : List ℕ :=
  List.ofFn fun k : Fin 6 =>
    match interInvFun I k with
    | Sum.inl r => get3 a r
    | Sum.inr r => get3 b r

theorem bothExp_lt3 (eL eR : ℕ × ℕ × ℕ) (v : Fin 3) :
    bothExp 6 eL eR ⟨v.val, by omega⟩ = get3 eL v := by
  fin_cases v <;> rfl

theorem bothExp_ge3 (eL eR : ℕ × ℕ × ℕ) (v : Fin 3) :
    bothExp 6 eL eR ⟨5 - v.val, by omega⟩ = get3 eR v := by
  fin_cases v <;> rfl

theorem get3_permExp (p : Fin 6) (e : ℕ × ℕ × ℕ) (r : Fin 3) :
    get3 (permExp p e) r = get3 e (perm3 p r) := by
  fin_cases r <;> rfl

theorem ofFn_bothExp_mkPerm6 (I : Fin 20) (pL pR : Fin 6) (eL eR : ℕ × ℕ × ℕ) :
    List.ofFn (fun k : Fin 6 => bothExp 6 eL eR (mkPerm6 I pL pR k))
      = mergeExpList I (permExp pL eL) (permExp pR eR) := by
  unfold mergeExpList
  congr 1
  funext k
  cases hinv : interInvFun I k with
  | inl r =>
    have hk : k = interPos I r := by
      have hr := inter_right_inv I k
      rw [hinv] at hr
      exact hr.symm
    rw [hk, mkPerm6_apply_left, bothExp_lt3]
    dsimp only
    rw [get3_permExp]
  | inr r =>
    have hk : k = interPos (compInter I) r := by
      have hr := inter_right_inv I k
      rw [hinv] at hr
      exact hr.symm
    rw [hk, mkPerm6_apply_right, bothExp_ge3]
    dsimp only
    rw [get3_permExp]

theorem mergeExpList_compInter (I : Fin 20) (a b : ℕ × ℕ × ℕ) :
    mergeExpList (compInter I) b a = mergeExpList I a b := by
  unfold mergeExpList
  congr 1
  funext k
  have hinv : ∀ (I : Fin 20) (k : Fin 6),
      interInvFun (compInter I) k = (interInvFun I k).swap := by decide
  rw [hinv I k]
  cases interInvFun I k <;> rfl

/-- Merge two sparse 3-variable polynomials by key, summing coefficients. -/
def polyKey (m : ℕ × ℕ × ℕ) : ℕ := (m.1 * 32 + m.2.1) * 32 + m.2.2

def mergePoly : List PolyTerm → List PolyTerm → List PolyTerm
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.1 = y.1 then
      let c := x.2 + y.2
      if c = 0 then mergePoly xs ys else (x.1, c) :: mergePoly xs ys
    else if polyKey x.1 ≤ polyKey y.1 then
      x :: mergePoly xs (y :: ys)
    else
      y :: mergePoly (x :: xs) ys

def mergePolyPass : List (List PolyTerm) → List (List PolyTerm)
  | a :: b :: rest => mergePoly a b :: mergePolyPass rest
  | xs => xs

def mergePolyFuel : ℕ → List (List PolyTerm) → List PolyTerm
  | 0, xss => xss.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | k + 1, xss => mergePolyFuel k (mergePolyPass xss)

def canonPoly (L : List PolyTerm) : List PolyTerm :=
  mergePolyFuel 10 (L.map fun t => if t.2 = 0 then [] else [t])

/-- Collapse a front peel state `S` into its sparse 3-variable polynomial for `p : Fin 6`. -/
def collapsePoly (p : Fin 6) (S : List StateTerm) : List PolyTerm :=
  canonPoly (S.map fun t => (permExp p t.2.1, t.2.2 * spineSign p t.1))

/-- Linear combination of a polynomial list against a weight function `w : ℕ × ℕ × ℕ → ZMod 31`. -/
def evalPoly (w : ℕ × ℕ × ℕ → ZMod 31) (P : List PolyTerm) : ZMod 31 :=
  P.foldr (fun t acc => t.2 * w t.1 + acc) 0

theorem evalPoly_nil (w : ℕ × ℕ × ℕ → ZMod 31) : evalPoly w [] = 0 := rfl

theorem evalPoly_cons (w : ℕ × ℕ × ℕ → ZMod 31) (t : PolyTerm) (P : List PolyTerm) :
    evalPoly w (t :: P) = t.2 * w t.1 + evalPoly w P := rfl

theorem evalPoly_append (w : ℕ × ℕ × ℕ → ZMod 31) (P₁ P₂ : List PolyTerm) :
    evalPoly w (P₁ ++ P₂) = evalPoly w P₁ + evalPoly w P₂ := by
  induction P₁ with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    simp only [List.cons_append, evalPoly_cons, ih]
    ring

theorem evalPoly_mergePoly (w : ℕ × ℕ × ℕ → ZMod 31) (xs ys : List PolyTerm) :
    evalPoly w (mergePoly xs ys) = evalPoly w xs + evalPoly w ys := by
  induction xs generalizing ys with
  | nil => simp [mergePoly, evalPoly]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergePoly, evalPoly]
    | cons y ys ihy =>
      unfold mergePoly
      by_cases hk : x.1 = y.1
      · simp only [hk, ite_true]
        by_cases hc : x.2 + y.2 = 0
        · simp only [hc, ite_true, ihx ys, evalPoly_cons, hk]
          calc evalPoly w xs + evalPoly w ys
              = (x.2 + y.2) * w y.1 + evalPoly w xs + evalPoly w ys := by rw [hc]; ring
            _ = _ := by ring
        · simp only [hc, ite_false, evalPoly_cons, ihx ys, hk]
          ring
      · simp only [hk, ite_false]
        by_cases hle : polyKey x.1 ≤ polyKey y.1
        · simp only [hle, ite_true, evalPoly_cons, ihx (y :: ys)]
          ring
        · simp only [hle, ite_false, evalPoly_cons, ihy]
          ring

theorem evalPoly_mergePolyPass (w : ℕ × ℕ × ℕ → ZMod 31) (xss : List (List PolyTerm)) :
    ((mergePolyPass xss).map (evalPoly w)).sum = (xss.map (evalPoly w)).sum := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [mergePolyPass, List.map_cons, List.sum_cons,
      evalPoly_mergePoly, evalPoly_mergePolyPass w rest]
    ring

theorem evalPoly_flatten (w : ℕ × ℕ × ℕ → ZMod 31) (xss : List (List PolyTerm)) :
    evalPoly w xss.flatten = (xss.map (evalPoly w)).sum := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.flatten_cons, evalPoly_append, ih, List.map_cons, List.sum_cons]

theorem evalPoly_mergePolyFuel (w : ℕ × ℕ × ℕ → ZMod 31) (k : ℕ) (xss : List (List PolyTerm)) :
    evalPoly w (mergePolyFuel k xss) = (xss.map (evalPoly w)).sum := by
  induction k generalizing xss with
  | zero => exact evalPoly_flatten w xss
  | succ k ih =>
    match xss with
    | [] => rfl
    | [xs] => simp [mergePolyFuel]
    | a :: b :: rest =>
      simpa [mergePolyFuel, evalPoly_mergePolyPass] using ih (mergePolyPass (a :: b :: rest))

theorem evalPoly_canonPoly (w : ℕ × ℕ × ℕ → ZMod 31) (L : List PolyTerm) :
    evalPoly w (canonPoly L) = evalPoly w L := by
  unfold canonPoly
  rw [evalPoly_mergePolyFuel]
  induction L with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    split_ifs with h0
    · simp [evalPoly, h0]
    · simp [evalPoly]

theorem evalPoly_collapsePoly (w : ℕ × ℕ × ℕ → ZMod 31) (p : Fin 6) (S : List StateTerm) :
    evalPoly w (collapsePoly p S)
      = S.foldr (fun t acc => t.2.2 * spineSign p t.1 * w (permExp p t.2.1) + acc) 0 := by
  unfold collapsePoly
  rw [evalPoly_canonPoly]
  induction S with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, evalPoly, List.foldr_cons] at ih ⊢
    rw [ih]

/-- Pairwise simplex pairing of two sparse 3-variable polynomials at interleaving `I`. -/
def pairEval (I : Fin 20) (PL PR : List PolyTerm) : ZMod 31 :=
  evalPoly (fun a => evalPoly (fun b => simplexVal (mergeExpList I a b)) PR) PL

theorem pairEval_compInter (I : Fin 20) (PL PR : List PolyTerm) :
    pairEval (compInter I) PR PL = pairEval I PL PR := by
  unfold pairEval
  induction PL with
  | nil =>
    simp only [evalPoly, List.foldr_nil]
    induction PR with
    | nil => rfl
    | cons tR restR ihR =>
      simp only [List.foldr_cons] at ihR ⊢
      rw [ihR]; ring
  | cons tL restL ihL =>
    simp only [evalPoly, List.foldr_cons] at ihL ⊢
    rw [← ihL]
    clear ihL
    induction PR with
    | nil => simp
    | cons tR restR ihR =>
      simp only [List.foldr_cons] at ihR ⊢
      rw [mergeExpList_compInter, ihR]
      ring

/-- Contribution of a single interleaving `I` from polynomial family `P : Fin 6 → List PolyTerm`. -/
def interSum (I : Fin 20) (P : Fin 6 → List PolyTerm) : ZMod 31 :=
  ∑ pL : Fin 6, ∑ pR : Fin 6, crossSign I pL pR * pairEval I (P pL) (P pR)

theorem interSum_compInter (I : Fin 20) (P : Fin 6 → List PolyTerm) :
    interSum (compInter I) P = interSum I P := by
  unfold interSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro pL _
  apply Finset.sum_congr rfl
  intro pR _
  rw [crossSign_compInter, pairEval_compInter]

private theorem glue_comm (SR SL : List StateTerm) :
    SR.foldr (fun tR accR =>
        tR.2.2 * revSign18 tR.1 * evalState2 6 tR.2.1 tR.1 SL + accR) 0
    = (-1 : ZMod 31) * ∑ I : Fin 20, ∑ pL : Fin 6, ∑ pR : Fin 6,
        crossSign I pL pR * pairEval I (collapsePoly pL SL) (collapsePoly pR SR) := by
  have hinner : ∀ (tR : StateTerm),
      tR.2.2 * revSign18 tR.1 * evalState2 6 tR.2.1 tR.1 SL
      = ∑ I : Fin 20, ∑ pL : Fin 6, ∑ pR : Fin 6,
          (-1 : ZMod 31) * crossSign I pL pR
            * (tR.2.2 * spineSign pR tR.1)
            * evalPoly (fun a => simplexVal (mergeExpList I a (permExp pR tR.2.1)))
                (collapsePoly pL SL) := by
    intro tR
    simp_rw [evalPoly_collapsePoly]
    have hfoldL : ∀ L : List StateTerm,
        tR.2.2 * revSign18 tR.1 * evalState2 6 tR.2.1 tR.1 L
        = ∑ I : Fin 20, ∑ pL : Fin 6, ∑ pR : Fin 6,
            (-1 : ZMod 31) * crossSign I pL pR
              * (tR.2.2 * spineSign pR tR.1)
              * L.foldr (fun tL acc =>
                  tL.2.2 * spineSign pL tL.1
                    * simplexVal (mergeExpList I (permExp pL tL.2.1) (permExp pR tR.2.1)) + acc) 0 := by
      intro L
      induction L with
      | nil => simp [evalState2_nil]
      | cons tL restL ihL =>
        rw [evalState2_cons, mul_add, ihL]
        simp only [List.foldr_cons, mul_add, Finset.sum_add_distrib]
        have htermL :
            tR.2.2 * revSign18 tR.1 * (tL.2.2 * weightedSum2 (bothExp 6 tL.2.1 tR.2.1) tL.1 tR.1)
            = ∑ I : Fin 20, ∑ pL : Fin 6, ∑ pR : Fin 6,
                (-1 : ZMod 31) * crossSign I pL pR
                  * (tR.2.2 * spineSign pR tR.1)
                  * (tL.2.2 * spineSign pL tL.1
                      * simplexVal (mergeExpList I (permExp pL tL.2.1) (permExp pR tR.2.1))) := by
          unfold weightedSum2
          rw [← mul_assoc, ← Equiv.sum_comp fin6Equiv, Fintype.sum_prod_type, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro I _
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro pL _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro pR _
          change tR.2.2 * revSign18 tR.1 * tL.2.2 * (signP2 (mkPerm6 I pL pR) tL.1 tR.1
              * simplexVal (List.ofFn fun k => bothExp 6 tL.2.1 tR.2.1 (mkPerm6 I pL pR k))) = _
          rw [ofFn_bothExp_mkPerm6]
          have hsf := revSign18_mul_signP2_fin6 I pL pR tL.1 tR.1
          calc tR.2.2 * revSign18 tR.1 * tL.2.2 * (signP2 (mkPerm6 I pL pR) tL.1 tR.1
                * simplexVal (mergeExpList I (permExp pL tL.2.1) (permExp pR tR.2.1)))
              = tR.2.2 * tL.2.2 * (revSign18 tR.1 * signP2 (mkPerm6 I pL pR) tL.1 tR.1)
                * simplexVal (mergeExpList I (permExp pL tL.2.1) (permExp pR tR.2.1)) := by ring
            _ = tR.2.2 * tL.2.2 * ((-1 : ZMod 31) * crossSign I pL pR * spineSign pL tL.1 * spineSign pR tR.1)
                * simplexVal (mergeExpList I (permExp pL tL.2.1) (permExp pR tR.2.1)) := by rw [hsf]
            _ = _ := by ring
        rw [htermL]
    exact hfoldL SL
  induction SR with
  | nil =>
    simp [List.foldr_nil, pairEval, collapsePoly, canonPoly, mergePolyFuel, evalPoly]
  | cons tR restR ihR =>
    rw [List.foldr_cons, ihR, hinner tR]
    have hstepR : ∀ (I : Fin 20) (pL pR : Fin 6),
        pairEval I (collapsePoly pL SL) (collapsePoly pR (tR :: restR))
        = tR.2.2 * spineSign pR tR.1
            * evalPoly (fun a => simplexVal (mergeExpList I a (permExp pR tR.2.1)))
                (collapsePoly pL SL)
          + pairEval I (collapsePoly pL SL) (collapsePoly pR restR) := by
      intro I pL pR
      unfold pairEval
      have hfoldR : ∀ (PL : List PolyTerm),
          evalPoly (fun a => evalPoly (fun b => simplexVal (mergeExpList I a b))
              (collapsePoly pR (tR :: restR))) PL
          = tR.2.2 * spineSign pR tR.1
              * evalPoly (fun a => simplexVal (mergeExpList I a (permExp pR tR.2.1))) PL
            + evalPoly (fun a => evalPoly (fun b => simplexVal (mergeExpList I a b))
                (collapsePoly pR restR)) PL := by
        intro PL
        induction PL with
        | nil => simp only [evalPoly_nil, mul_zero, add_zero]
        | cons tL restL ihL =>
          simp only [evalPoly_cons]
          rw [evalPoly_collapsePoly, evalPoly_collapsePoly, List.foldr_cons, ihL]
          ring
      exact hfoldR (collapsePoly pL SL)
    simp_rw [hstepR, mul_add, Finset.sum_add_distrib, mul_add]
    have htermR :
        (∑ I : Fin 20, ∑ pL : Fin 6, ∑ pR : Fin 6,
            (-1 : ZMod 31) * crossSign I pL pR
              * (tR.2.2 * spineSign pR tR.1)
              * evalPoly (fun a => simplexVal (mergeExpList I a (permExp pR tR.2.1)))
                  (collapsePoly pL SL))
        = (-1 : ZMod 31) * ∑ I : Fin 20, ∑ pL : Fin 6, ∑ pR : Fin 6,
            crossSign I pL pR
              * (tR.2.2 * spineSign pR tR.1
                * evalPoly (fun a => simplexVal (mergeExpList I a (permExp pR tR.2.1)))
                    (collapsePoly pL SL)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro I _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pL _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pR _
      ring
    rw [htermR]

/-- Main Fin 6 gluing reduction: expresses `weightedSum2` at `M = 30` as `(-2)` times
the sum over the first 10 interleavings of `interSum`. -/
theorem glue_fin6_ten :
    weightedSum2 (M := 30) (fun _ => 0) allPat allPat
      = (-2 : ZMod 31) * ∑ I : Fin 10,
          interSum ⟨I.val, by omega⟩ (fun p => collapsePoly p (stateAfter 12)) := by
  rw [double_peel_30]
  generalize stateAfter 12 = S
  rw [glue_comm S S]
  have hpair : (∑ I : Fin 20, interSum I (fun p => collapsePoly p S))
      = (2 : ZMod 31) * ∑ I : Fin 10,
          interSum ⟨I.val, by omega⟩ (fun p => collapsePoly p S) := by
    have hsplit : (Finset.univ : Finset (Fin 20))
        = Finset.univ.image (fun I : Fin 10 => (⟨I.val, by omega⟩ : Fin 20))
          ∪ Finset.univ.image (fun I : Fin 10 => compInter ⟨I.val, by omega⟩) := by
      ext I
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases h : I.val < 10
      · exact Or.inl ⟨⟨I.val, h⟩, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨19 - I.val, by omega⟩, Fin.ext ?_⟩
        simp [compInter]; omega
    have hdisj : Disjoint
        (Finset.univ.image (fun I : Fin 10 => (⟨I.val, by omega⟩ : Fin 20)))
        (Finset.univ.image (fun I : Fin 10 => compInter ⟨I.val, by omega⟩)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨a, rfl⟩ := hx1
      obtain ⟨b, hb⟩ := hx2
      have := congrArg Fin.val hb
      simp only [compInter] at this
      omega
    have hf1 : Set.InjOn (fun I : Fin 10 => (⟨I.val, by omega⟩ : Fin 20))
        ↑(Finset.univ : Finset (Fin 10)) := by
      intro a _ b _ h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    have hf2 : Set.InjOn (fun I : Fin 10 => compInter ⟨I.val, by omega⟩)
        ↑(Finset.univ : Finset (Fin 10)) := by
      intro a _ b _ h
      have hv := congrArg Fin.val h
      have ha := a.2
      have hb := b.2
      simp only [compInter] at hv
      exact Fin.ext (by omega)
    conv_lhs => rw [hsplit, Finset.sum_union hdisj]
    rw [Finset.sum_image hf1, Finset.sum_image hf2]
    have hcomp_eq : (∑ I : Fin 10, interSum (compInter ⟨I.val, by omega⟩) (fun p => collapsePoly p S))
        = ∑ I : Fin 10, interSum ⟨I.val, by omega⟩ (fun p => collapsePoly p S) := by
      apply Finset.sum_congr rfl
      intro I _
      exact interSum_compInter _ _
    rw [hcomp_eq]
    ring
  change (-1 : ZMod 31) * ∑ I : Fin 20, interSum I (fun p => collapsePoly p S) = _
  rw [hpair]
  ring

/-- Linear combination of 6 sparse polynomials with coefficients `c : Fin 6 → ZMod 31`. -/
def linCombPoly (c : Fin 6 → ZMod 31) (P : Fin 6 → List PolyTerm) : List PolyTerm :=
  canonPoly ((List.finRange 6).flatMap fun p =>
    if c p = 0 then [] else (P p).map fun t => (t.1, c p * t.2))

theorem evalPoly_linCombPoly (w : ℕ × ℕ × ℕ → ZMod 31)
    (c : Fin 6 → ZMod 31) (P : Fin 6 → List PolyTerm) :
    evalPoly w (linCombPoly c P) = ∑ p : Fin 6, c p * evalPoly w (P p) := by
  unfold linCombPoly
  rw [evalPoly_canonPoly]
  have hmap : ∀ (s : ZMod 31) (L : List PolyTerm),
      evalPoly w (L.map fun t => (t.1, s * t.2)) = s * evalPoly w L := by
    intro s L
    induction L with
    | nil => simp [evalPoly]
    | cons t rest ih =>
      simp only [List.map_cons, evalPoly, List.foldr_cons] at ih ⊢
      rw [ih]; ring
  have hflat : ∀ (ps : List (Fin 6)),
      evalPoly w (ps.flatMap fun p =>
          if c p = 0 then [] else (P p).map fun t => (t.1, c p * t.2))
      = (ps.map fun p => c p * evalPoly w (P p)).sum := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      rw [List.flatMap_cons, evalPoly_append, ih, List.map_cons, List.sum_cons]
      split_ifs with h0
      · simp [evalPoly, h0]
      · rw [hmap]
  rw [hflat, ← Fin.sum_univ_def]

theorem pairEval_linCombPoly (I : Fin 20) (cL cR : Fin 6 → ZMod 31) (P : Fin 6 → List PolyTerm) :
    pairEval I (linCombPoly cL P) (linCombPoly cR P)
      = ∑ pL : Fin 6, ∑ pR : Fin 6, (cL pL * cR pR) * pairEval I (P pL) (P pR) := by
  unfold pairEval
  rw [evalPoly_linCombPoly]
  apply Finset.sum_congr rfl
  intro pL _
  have hR : ∀ PL : List PolyTerm,
      evalPoly (fun a => evalPoly (fun b => simplexVal (mergeExpList I a b)) (linCombPoly cR P)) PL
      = ∑ pR : Fin 6, cR pR * evalPoly (fun a => evalPoly (fun b => simplexVal (mergeExpList I a b)) (P pR)) PL := by
    intro PL
    induction PL with
    | nil => simp only [evalPoly_nil, mul_zero, Finset.sum_const_zero]
    | cons tL restL ihL =>
      simp only [evalPoly_cons]
      rw [evalPoly_linCombPoly, ihL, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro pR _
      ring
  rw [hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pR _
  ring

/-- Rank-1 factorization soundness for `interSum I P`. -/
theorem interSum_eq_groups (I : Fin 20) (P : Fin 6 → List PolyTerm)
    (groups : List ((Fin 6 → ZMod 31) × (Fin 6 → ZMod 31)))
    (hfac : ∀ pL pR : Fin 6,
      crossSign I pL pR = (groups.map fun g => g.1 pL * g.2 pR).sum) :
    interSum I P
      = (groups.map fun g => pairEval I (linCombPoly g.1 P) (linCombPoly g.2 P)).sum := by
  unfold interSum
  simp_rw [hfac]
  clear hfac
  induction groups with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [← ih, pairEval_linCombPoly]

end FindStat494
