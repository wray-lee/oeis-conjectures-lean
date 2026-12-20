import Proofs.ConjAW_PairRule

/-! Reflection of the two letter graphs. -/
set_option Elab.async false
namespace ConjAW
variable {A k S i j : ℕ} {b : Bool} {x : Bits}

theorem Lvec_mirror (hA : 2 ≤ A) (hk : k ≤ 2*A-1) : Lvec A (2*A-1-k) = Lvec A k := by
  unfold Lvec
  split_ifs <;> omega

theorem nK_mirror (hA : 2 ≤ A) (hk : k ≤ 2*A-1) : nK A (2*A-1-k) = nK A k := by
  unfold nK; omega

theorem loK_mirror (hA : 2 ≤ A) (hk : k ≤ 2*A-1) : loK A (2*A-1-k) = loK A k := by
  unfold loK; rw [Lvec_mirror hA hk, nK_mirror hA hk]

theorem hiK_mirror (hA : 2 ≤ A) (hk : k ≤ 2*A-1) : hiK A (2*A-1-k) = hiK A k := by
  unfold hiK; rw [loK_mirror hA hk, nK_mirror hA hk]

set_option maxHeartbeats 3000000 in
theorem stepForm (hi : i < Lvec A k) : ruleStep A k S b i j ↔
    ((j = i + tK A k ∧ ((i < loK A k ∧ tK A k = 0) ∨ (hiK A k ≤ i ∧ tK A k = 1) ∨
      (loK A k ≤ i ∧ i < hiK A k ∧ ((i = loK A k + (min k (A-1)-S) ∧
        ((vK A k = 0 ∧ b.toNat = 1) ∨ (vK A k = 2 ∧ b.toNat = 0))) ∨
        (i ≠ loK A k + (min k (A-1)-S) ∧ vK A k = 0))))) ∨
    (j = i + tK A k - 1 ∧ ((i < loK A k ∧ tK A k = 1) ∨ (hiK A k ≤ i ∧ tK A k = 0) ∨
      (loK A k ≤ i ∧ i < hiK A k ∧ ((i = loK A k + (min k (A-1)-S) ∧
        ((vK A k = 0 ∧ b.toNat = 0) ∨ (vK A k = 2 ∧ b.toNat = 1))) ∨
        (i ≠ loK A k + (min k (A-1)-S) ∧ vK A k = 0)))))) := by
  have ht : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split <;> simp
  have hh : loK A k ≤ hiK A k := by unfold hiK; omega
  have hv := vK_cases A k
  unfold ruleStep ruleEdge
  simp only [sigma, ruleUBit, bit, exists_prop, and_iff_right hi]
  rcases ht with ht | ht <;> rcases hv with hv | hv <;> cases b <;>
    simp [ht, hv] <;> split_ifs <;> simp <;> omega

set_option maxHeartbeats 1000000 in
theorem ruleStep_mirror (hA : 2 ≤ A) (hk : k < 2*A-1)
    (hs : S ≤ min k (A-1)) (hn : min k (A-1)-S < nK A k)
    (hs' : S+b.toNat ≤ min (k+1) (A-1)) (hn' : min (k+1) (A-1)-(S+b.toNat) < nK A (k+1))
    (hi : i < Lvec A k) (hj : j < Lvec A (k+1)) :
    ruleStep A k S b i j ↔ ruleStep A (2*A-2-k) (A-1-(S+b.toNat)) b
      (Lvec A (k+1)-1-j) (Lvec A k-1-i) := by
  have hc : k+1 ≤ 2*A-1 := by omega
  have he : 2*A-2-k = 2*A-1-(k+1) := by omega
  have hw : Lvec A (2*A-2-k) = Lvec A (k+1) := he ▸ Lvec_mirror hA hc
  have hw' : Lvec A (2*A-2-k+1) = Lvec A k := by
    rw [show 2*A-2-k+1 = 2*A-1-k by omega, Lvec_mirror hA hk.le]
  have hv : vK A (2*A-2-k) = vK A k := by unfold vK; split_ifs <;> omega
  have ht : tK A (2*A-2-k) = if Lvec A k = Lvec A (k+1)+1 then 1 else 0 := by
    unfold tK; rw [hw, hw']
  have ha : loK A (k+1) + (min (2*A-2-k) (A-1)-(A-1-(S+b.toNat))) +
      (loK A (k+1) + (min (k+1) (A-1)-(S+b.toNat))) + 1 = Lvec A (k+1) := by
    have h := two_loK_add_nK (by omega : 1 ≤ A) hc
    unfold nK at h hn'; omega
  have h0 := two_loK_add_nK (by omega : 1 ≤ A) hk.le
  have h1 := two_loK_add_nK (by omega : 1 ≤ A) hc
  have d0 : hiK A k = loK A k + nK A k := rfl
  have d1 : hiK A (k+1) = loK A (k+1) + nK A (k+1) := rfl
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  rw [stepForm hi, stepForm (by omega : Lvec A (k+1)-1-j < Lvec A (2*A-2-k)), hv, ht,
    show loK A (2*A-2-k) = loK A (k+1) by rw [he, loK_mirror hA hc],
    show hiK A (2*A-2-k) = hiK A (k+1) by rw [he, hiK_mirror hA hc]]
  obtain ⟨htc, g0, g1, hp, _⟩ := step_geom hA hk
  have hshift : loK A (k+1) + (min (k+1) (A-1)-(S+b.toNat)) + b.toNat = loK A k + (min k (A-1)-S) + tK A k := by
    clear * - hp hs hs'
    omega
  have hpos : loK A (k+1) + (min (2*A-2-k) (A-1)-(A-1-(S+b.toNat))) +
      (loK A k + (min k (A-1)-S)) + tK A k + 1 = Lvec A (k+1) + b.toNat := by
    rw [← ha, Nat.add_assoc _ (loK A k + _) (tK A k), ← hshift]
    ac_rfl
  clear hshift
  have pb : loK A k ≤ loK A k + (min k (A-1)-S) ∧ loK A k + (min k (A-1)-S) < hiK A k := by omega
  generalize loK A k + (min k (A-1)-S) = p at pb hpos ⊢
  generalize loK A (k+1) + (min (2*A-2-k) (A-1)-(A-1-(S+b.toNat))) = q at ha hpos ⊢
  have qb : loK A (k+1) ≤ q ∧ q < hiK A (k+1) := by
    clear * - ha hn' d1 h1
    omega
  clear ha ht he hw hw' hv hs hn hs' hn' hp
  rcases htc with t | t
  · specialize g0 t
    rcases vK_cases A k with v | v
    · obtain ⟨e, l, ll, hh, _⟩ := g0.1 v
      cases b <;> simp [t, v, e] at hpos ⊢ <;> omega
    · obtain ⟨e, ll, hh, _, eq, ne⟩ := g0.2 v
      rcases e with e | e
      · obtain ⟨l, h⟩ := eq e
        cases b <;> simp [t, v, e] at hpos ⊢ <;> omega
      · rw [if_neg (by omega : Lvec A (k+1) ≠ Lvec A k)] at hh
        obtain ⟨l, h⟩ := ne (by omega)
        cases b <;> simp [t, v, e] at hpos ⊢ <;> omega
  · obtain ⟨e, g, g'⟩ := g1 t
    rw [if_neg (by omega : Lvec A k ≠ Lvec A (k+1)+1)]
    rcases vK_cases A k with v | v
    · obtain ⟨l, h⟩ := g v
      cases b <;> simp [t, v, e] at hpos ⊢ <;> omega
    · obtain ⟨l, h, _, _⟩ := g' v
      cases b <;> simp [t, v, e] at hpos ⊢ <;> omega

def mirrorS (A : ℕ) (p : ℕ × ℕ) := (2*A-1-p.1, Lvec A p.1-1-p.2)

theorem prefix_next (hA : 2 ≤ A) (hx : isS A x) (hk : k < 2*A-1) :
    (x.take (k+1)).count true = (x.take k).count true + (x[k]?.getD false).toNat := by
  have hl : k < x.length := by rw [isS_length hx]; omega
  rw [List.take_succ_eq_append_getElem hl, List.count_append, List.getElem?_eq_getElem hl]
  cases x[k] <;> simp

theorem arcW_S_mirror (hA : 2 ≤ A) (hx : isS A x) (hk : k < 2*A-1)
    (hi : i < Lvec A k) (hj : j < Lvec A (k+1)) :
    arcW (shiftSpecsW A false) (masksW A x) (k,i) (k+1,j) = true ↔
    arcW (shiftSpecsW A false) (masksW A x.reverse) (2*A-2-k,Lvec A (k+1)-1-j)
      (2*A-1-k,Lvec A k-1-i) = true := by
  have hl := isS_length hx
  have he := prefix_next hA hx hk
  have hc := List.count_append (a := true) (l₁ := x.take (k+1)) (l₂ := x.drop (k+1))
  rw [List.take_append_drop, isS_count hx] at hc
  obtain ⟨s,n⟩ := prefix_count_legal hA hx k hk.le
  obtain ⟨s',n'⟩ := prefix_count_legal hA hx (k+1) (by omega)
  rw [he] at s' n'
  rw [arcW_S_iff hA hx, arcW_S_iff hA (isS_reverse hx), List.take_reverse,
    List.count_reverse, List.getElem?_reverse (by omega : 2*A-2-k < x.length),
    show x.length-(2*A-2-k) = k+1 by omega, show x.length-1-(2*A-2-k) = k by omega,
    show (x.drop (k+1)).count true = A-1-(x.take (k+1)).count true by omega, he]
  simpa [hk, show 2*A-2-k < 2*A-1 by omega, show 2*A-2-k+1 = 2*A-1-k by omega] using
    ruleStep_mirror hA hk s n s' n' hi hj

theorem tbHeight_eq (hA : 2 ≤ A) (hk : k ≤ 2*A+1) : tbHeight A k = HB A k := by
  unfold tbHeight HB
  split_ifs <;> try rfl
  subst k; unfold Lvec; split_ifs <;> omega
def mirrorB (A : ℕ) (p : ℕ × ℕ) := (2*A+1-p.1, tbHeight A p.1-1-p.2)

theorem tbHeight_specs (hA : 2 ≤ A) (hk : k ≤ 2*A+1) : tbHeight A k = ((shiftSpecsW A true)[k]?.map Prod.fst).getD (cutWidthW A) := by
  rw [tbHeight_eq hA hk]; symm
  by_cases h : k < 2*A+1
  · rw [shiftSpecsW_true_get hA k h]; rfl
  rw [List.getElem?_eq_none (by rw [shiftSpecsW_true_length hA]; omega)]
  change cutWidthW A = HB A k
  unfold cutWidthW HB Lvec; split_ifs <;> omega

theorem tbHeight_mirror (hA : 2 ≤ A) (hk : k ≤ 2*A+1) : tbHeight A (2*A+1-k) = tbHeight A k := by
  rw [tbHeight_eq hA (by omega), tbHeight_eq hA hk]
  unfold HB
  by_cases h : k ≤ A
  · rw [if_neg (by omega : ¬2*A+1-k ≤ A), if_pos h, show 2*A+1-k-2 = 2*A-1-k by omega, Lvec_mirror hA (by omega)]
  rw [if_pos (by omega : 2*A+1-k ≤ A), if_neg h, show 2*A+1-k = 2*A-1-(k-2) by omega, Lvec_mirror hA (by omega)]

theorem tbHeight_left (hA : 2 ≤ A) (hk : k ≤ A) : tbHeight A k = Lvec A k := by
  rw [tbHeight_eq hA (by omega), HB, if_pos hk]

theorem tbHeight_right (hA : 2 ≤ A) (hl : A+1 ≤ k) (hk : k ≤ 2*A+1) : tbHeight A k = Lvec A (k-2) := by
  rw [tbHeight_eq hA hk, HB, if_neg (by omega)]

theorem tbHeight_mid (hA : 2 ≤ A) : tbHeight A (A+1) = A := by
  rw [tbHeight_right hA le_rfl (by omega)]; unfold Lvec; split_ifs <;> omega

theorem B_single_iff (hA : 2 ≤ A) (hi : i < A) :
    ruleEdge (BLetter.mid (A := A)) BLetter.single 0 i j ↔ i = 0 ∧ j = 0 := by
  simp only [ruleEdge, BLetter.mid, BLetter.single, bit, exists_prop, and_iff_right hi]
  split_ifs <;> simp_all <;> omega

theorem B_chain_iff (hi : i < A) (hj : j < A) :
    ruleEdge (BLetter.top (A := A)) BLetter.chain 1 i j ↔ j = i ∨ j = i+1 := by
  simp only [ruleEdge, BLetter.top, BLetter.chain, bit, exists_prop, and_iff_right hi]
  split_ifs <;> simp_all <;> omega

theorem B_last_iff (hA : 2 ≤ A) (hi : i < Lvec A (A-1)) :
    ruleStep A (A-1) 0 false i j ↔ i = A-1 ∧ j = A-1 := by
  have e : Lvec A (A-1) = A := by unfold Lvec; split_ifs <;> omega
  have t : tK A (A-1) = 0 := by unfold tK; rw [e, show A-1+1=A by omega]; simp [Lvec]
  have v : vK A (A-1) = 2 := by unfold vK; split <;> omega
  have l : loK A (A-1) = 0 := by unfold loK nK; rw [e]; omega
  have h : hiK A (A-1) = A := by unfold hiK nK; rw [l]; omega
  rw [stepForm hi]; simp [t,v,l,h]; omega

theorem arcW_B_left (hA : 2 ≤ A) (hk : k ≤ A) (hi : i < tbHeight A k) (hj : j < tbHeight A (k+1)) :
    arcW (shiftSpecsW A true) (masksW A (letterB A)) (k,i) (k+1,j) = true ↔
    arcW (shiftSpecsW A true) (masksW A (letterB A)) (2*A-k,tbHeight A (k+1)-1-j)
      (2*A+1-k,tbHeight A k-1-i) = true := by
  rw [arcW_B_iff hA, arcW_B_iff hA, and_iff_right (by omega : k < 2*A+1), and_iff_right rfl,
    and_iff_right (by omega : 2*A-k < 2*A+1), and_iff_right (by omega : 2*A+1-k = 2*A-k+1)]
  rw [tbHeight_left hA hk] at hi ⊢
  by_cases h : k < A-1
  · rw [tbHeight_left hA (by omega : k+1 ≤ A)] at hj ⊢
    rw [if_pos (by omega : k < A), if_neg (by omega : ¬2*A-k < A), if_neg (by omega : 2*A-k ≠ A),
      if_neg (by omega : 2*A-k ≠ A+1), show 2*A-k-2 = 2*A-2-k by omega]
    simpa using ruleStep_mirror (S := 0) (b := false) hA (by omega : k < 2*A-1)
      (by omega) (by unfold nK; omega) (by simp) (by simp only [Bool.toNat_false]; unfold nK; omega) hi hj
  have e : Lvec A A = A := by simp [Lvec]
  rcases (show k = A-1 ∨ k = A by omega) with ha | ha <;> subst k
  · rw [show A-1+1=A by omega, tbHeight_left hA le_rfl, e] at hj ⊢
    rw [if_pos (by omega : A-1 < A), show 2*A-(A-1)=A+1 by omega, if_neg (by omega : ¬A+1 < A),
      if_neg (by omega : A+1 ≠ A), if_pos rfl, B_last_iff hA hi, B_single_iff hA (by omega)]
    have w : Lvec A (A-1) = A := by unfold Lvec; split_ifs <;> omega
    omega
  · rw [tbHeight_mid hA] at hj ⊢
    rw [e] at hi ⊢
    rw [show 2*A-A=A by omega, if_neg (lt_irrefl A), if_pos rfl, if_neg (lt_irrefl A), if_pos rfl,
      B_chain_iff hi hj, B_chain_iff (by omega) (by omega)]
    omega

theorem arcW_B_mirror (hA : 2 ≤ A) (hk : k < 2*A+1) (hi : i < tbHeight A k) (hj : j < tbHeight A (k+1)) :
    arcW (shiftSpecsW A true) (masksW A (letterB A)) (k,i) (k+1,j) = true ↔
    arcW (shiftSpecsW A true) (masksW A (letterB A)) (2*A-k,tbHeight A (k+1)-1-j)
      (2*A+1-k,tbHeight A k-1-i) = true := by
  by_cases h : k ≤ A
  · exact arcW_B_left hA h hi hj
  have e : tbHeight A (2*A-k) = tbHeight A (k+1) := by
    rw [show 2*A-k=2*A+1-(k+1) by omega, tbHeight_mirror hA (by omega)]
  have f : tbHeight A (2*A-k+1) = tbHeight A k := by
    rw [show 2*A-k+1=2*A+1-k by omega, tbHeight_mirror hA hk.le]
  have hh := arcW_B_left hA (by omega : 2*A-k ≤ A)
    (by omega : tbHeight A (k+1)-1-j < tbHeight A (2*A-k))
    (by omega : tbHeight A k-1-i < tbHeight A (2*A-k+1))
  rw [e,f,show 2*A-(2*A-k)=k by omega, show 2*A+1-(2*A-k)=k+1 by omega,
    show tbHeight A k-1-(tbHeight A k-1-i)=i by omega,
    show tbHeight A (k+1)-1-(tbHeight A (k+1)-1-j)=j by omega,
    show 2*A-k+1=2*A+1-k by omega] at hh
  exact hh.symm

theorem step_bounds (hA : 2 ≤ A) (hk : k < 2*A-1) (h : ruleStep A k S b i j) :
    i < Lvec A k ∧ j < Lvec A (k+1) := by
  have hi := h.choose
  refine ⟨hi, ?_⟩
  rw [stepForm hi] at h
  have hl : loK A k ≤ hiK A k := by unfold hiK; omega
  obtain ⟨tc, g, g', _⟩ := step_geom hA hk
  rcases tc with t | t
  · rcases vK_cases A k with v | v
    · obtain ⟨e, _, _, _, a⟩ := (g t).1 v
      rcases h with ⟨r,s⟩ | ⟨r,_⟩ <;> omega
    · obtain ⟨e, _, _, a, _⟩ := (g t).2 v
      rcases h with ⟨r,s⟩ | ⟨r,_⟩ <;> omega
  · have e := (g' t).1
    rcases h with ⟨r,_⟩ | ⟨r,_⟩ <;> omega

variable {ps : List specAW} {ms ns : List ℕ} {u v : ℕ × ℕ} {ws : List (ℕ × ℕ)}

def adjW (ps : List specAW) (ms : List ℕ) (u v : ℕ × ℕ) := arcW ps ms u v || arcW ps ms v u

theorem walkW_map_arc {f : ℕ × ℕ → ℕ × ℕ}
    (g : ∀ a b, arcW ps ms a b = true → arcW ps ns (f b) (f a) = true)
    (h : walkW ps ms u v ws = true) : walkW ps ns (f u) (f v) (ws.map f) = true := by
  induction ws generalizing v with
  | nil => simp [walkW] at h ⊢; rw [h]
  | cons w ws ih =>
    simp only [walkW, List.map_cons, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.elim (fun a => Or.inr (g _ _ a)) (fun a => Or.inl (g _ _ a)), ih h.2⟩

theorem S_flip (hA : 2 ≤ A) (hx : isS A x) (a b : ℕ × ℕ)
    (h : arcW (shiftSpecsW A false) (masksW A x) a b = true) :
    arcW (shiftSpecsW A false) (masksW A x.reverse) (mirrorS A b) (mirrorS A a) = true := by
  obtain ⟨k,i⟩ := a
  obtain ⟨l,j⟩ := b
  obtain ⟨hk,rfl,s⟩ := (arcW_S_iff hA hx k l i j).mp h
  obtain ⟨hi,hj⟩ := step_bounds hA hk s
  simpa only [mirrorS, show 2*A-1-(k+1)=2*A-2-k by omega] using (arcW_S_mirror hA hx hk hi hj).mp h

theorem walkW_S_mirror (hA : 2 ≤ A) (hx : isS A x)
    (h : walkW (shiftSpecsW A false) (masksW A x.reverse) u v ws = true) :
    walkW (shiftSpecsW A false) (masksW A x) (mirrorS A u) (mirrorS A v) (ws.map (mirrorS A)) = true := by
  simpa using walkW_map_arc (S_flip hA (isS_reverse hx)) h

theorem adjW_S_mirror (hA : 2 ≤ A) (hx : isS A x)
    (h : adjW (shiftSpecsW A false) (masksW A x.reverse) u v = true) :
    adjW (shiftSpecsW A false) (masksW A x) (mirrorS A u) (mirrorS A v) = true := by
  have g := S_flip hA (isS_reverse hx)
  rw [List.reverse_reverse] at g
  simp only [adjW, Bool.or_eq_true] at h ⊢
  exact h.elim (fun a => Or.inr (g _ _ a)) (fun a => Or.inl (g _ _ a))

theorem B_bounds (hA : 2 ≤ A) (hk : k < 2*A+1)
    (h : arcW (shiftSpecsW A true) (masksW A (letterB A)) (k,i) (k+1,j) = true) :
    i < tbHeight A k ∧ j < tbHeight A (k+1) := by
  have s := ((arcW_B_iff hA _ _ _ _).mp h).2.2
  split_ifs at s with h0 h1 h2
  · rw [tbHeight_left hA h0.le, tbHeight_left hA (by omega)]
    exact step_bounds hA (by omega) s
  · subst k
    rw [tbHeight_left hA le_rfl, tbHeight_mid hA, show Lvec A A=A by simp [Lvec]]
    obtain ⟨hi,r⟩ := s
    simp only [BLetter.chain] at r
    split at r <;> simp only [Bool.false_eq_true, false_and, false_or] at r <;> exact ⟨hi, by omega⟩
  · subst k
    rw [tbHeight_mid hA, tbHeight_right hA (by omega) (by omega), show A+1+1-2=A by omega,
      show Lvec A A=A by simp [Lvec]]
    have hi := s.choose
    rw [B_single_iff hA hi] at s; omega
  · rw [tbHeight_right hA (by omega) hk.le, tbHeight_right hA (by omega) (by omega),
      show k+1-2=k-2+1 by omega]
    exact step_bounds hA (by omega) s

theorem B_flip (hA : 2 ≤ A) (a b : ℕ × ℕ)
    (h : arcW (shiftSpecsW A true) (masksW A (letterB A)) a b = true) :
    arcW (shiftSpecsW A true) (masksW A (letterB A)) (mirrorB A b) (mirrorB A a) = true := by
  obtain ⟨k,i⟩ := a
  obtain ⟨l,j⟩ := b
  obtain ⟨hk,rfl,_⟩ := (arcW_B_iff hA k l i j).mp h
  obtain ⟨hi,hj⟩ := B_bounds hA hk h
  simpa only [mirrorB, show 2*A+1-(k+1)=2*A-k by omega] using (arcW_B_mirror hA hk hi hj).mp h

theorem walkW_B_mirror (hA : 2 ≤ A)
    (h : walkW (shiftSpecsW A true) (masksW A (letterB A)) u v ws = true) :
    walkW (shiftSpecsW A true) (masksW A (letterB A)) (mirrorB A u) (mirrorB A v) (ws.map (mirrorB A)) = true :=
  walkW_map_arc (B_flip hA) h

theorem adjW_B_mirror (hA : 2 ≤ A)
    (h : adjW (shiftSpecsW A true) (masksW A (letterB A)) u v = true) :
    adjW (shiftSpecsW A true) (masksW A (letterB A)) (mirrorB A u) (mirrorB A v) = true := by
  simp only [adjW, Bool.or_eq_true] at h ⊢
  exact h.elim (fun a => Or.inr (B_flip hA _ _ a)) (fun a => Or.inl (B_flip hA _ _ a))

theorem walkW_vertices {height : ℕ → ℕ}
    (edges : ∀ a b, arcW ps ms a b = true →
      (a.1 ≤ ps.length ∧ a.2 < height a.1) ∧ (b.1 ≤ ps.length ∧ b.2 < height b.1))
    (hv : v.1 ≤ ps.length ∧ v.2 < height v.1) (h : walkW ps ms u v ws = true) :
    ∀ p ∈ v :: ws, p.1 ≤ ps.length ∧ p.2 < height p.1 := by
  induction ws generalizing v with
  | nil => simpa using hv
  | cons w ws ih =>
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at h
    have hw := h.1.elim (fun e => (edges _ _ e).2) (fun e => (edges _ _ e).1)
    exact List.forall_mem_cons.mpr ⟨hv, ih hw h.2⟩

#print axioms arcW_S_mirror
#print axioms walkW_S_mirror
#print axioms arcW_B_mirror
#print axioms walkW_B_mirror
end ConjAW
