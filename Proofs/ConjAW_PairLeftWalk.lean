import Proofs.ConjAW_PairLeft

namespace ConjAW
variable {A k m : ℕ} {x : Bits} {ps : List specAW} {ms : List ℕ} {u v : ℕ × ℕ}

theorem arcW_take_le (hk : k ≤ m) (h : arcW (ps.take k) (ms.take k) u v = true) :
    arcW (ps.take m) (ms.take m) u v = true := by
  by_cases hu : u.1 < k
  · rwa [arcW_take (hu.trans_le hk), ← arcW_take hu]
  · simp [arcW, List.getElem?_take, hu] at h

theorem LeftReach.mono_take (hk : k ≤ m) (h : LeftReach (ps.take k) (ms.take k) u v) :
    LeftReach (ps.take m) (ms.take m) u v := by
  obtain ⟨ws,h⟩ := h
  induction ws generalizing u with
  | nil => simp [walkW] at h; subst u; exact .refl _
  | cons z ws ih =>
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at h
    exact LeftReach.trans ⟨[z], by simp [walkW, h.1.imp (arcW_take_le hk) (arcW_take_le hk)]⟩ (ih h.2)

theorem arcW_take_step (hp : ps[k]? = some (spec A k)) {S : ℕ} {b : Bool}
    (hm : ms[k]? = some (ruleMask A k S b)) (i j : ℕ) :
    arcW (ps.take (k+1)) (ms.take (k+1)) (k,i) (k+1,j) = true ↔ ruleStep A k S b i j := by
  rw [arcW_take (show (k,i).1 < k+1 by simp)]
  exact (arcW_maskOf (s := sigma (A := A) k S) (u := fun r => ruleUBit A k S b r.val)
    (v := Lvec A (k+1)) (t := tK A k) hp hm).trans (and_iff_right rfl)

private def an (A : ℕ) (x : Bits) (k : ℕ) := loK A k + (k - (x.take k).count true)
private def root (A : ℕ) (x : Bits) (k : ℕ) := (stage A x (rk A k)).1 + sh A k
private abbrev R (ps : List specAW) (ms : List ℕ) (k : ℕ) := LeftReach (ps.take k) (ms.take k)
private def Touch (A : ℕ) (ps : List specAW) (ms : List ℕ) (k c i : ℕ) :=
  ∃ j < cutWidthW A, R ps ms k (0,j) (c,i)

private structure Front (A : ℕ) (x : Bits) (ps : List specAW) (ms : List ℕ) (k : ℕ) : Prop where
  pair : ∀ u v, (u,v) ∈ shLinks A x k → R ps ms k (0,u) (0,v)
  low : ∀ i, i < loK A k → R ps ms k (0,i) (k,i)
  high : ∀ i, hiK A k ≤ i → i < Lvec A k → R ps ms k (0,i + cutWidthW A - Lvec A k) (k,i)
  mid : R ps ms k (0,root A x k) (k,an A x k)
  touch : ∀ c ≤ k, ∀ i < Lvec A c, (c < k ∨ vK A k = 2) → Touch A ps ms k c i

private theorem geom (ha : 2 ≤ A) (hk : k ≤ A-1) :
    loK A k = sh A k ∧ hiK A k = loK A k + k + 1 ∧ Lvec A k = hiK A k + loK A k := by
  unfold hiK loK nK sh rk
  rw [Lvec_lt (by omega : k < A)]
  split <;> omega

set_option maxHeartbeats 2000000 in
private theorem frontWalk (ha : 2 ≤ A)
    (hp : ∀ k < A-1, ps[k]? = some (spec A k))
    (hm : ∀ k < A-1, ms[k]? = some (ruleMask A k ((x.take k).count true) (x[k]?.getD false)))
    (hk : k ≤ A-1) : Front A x ps ms k := by
  induction k with
  | zero =>
    have hr : rk A 0 = 0 := by unfold rk; omega
    have hw : Lvec A 0 = cutWidthW A := by
      rw [Lvec_lt (by omega : 0 < A)]; unfold cutWidthW; split <;> omega
    refine ⟨by simp [shLinks, hr, stage], fun i _ => .refl _, ?_, ?_, ?_⟩
    · intro i _ _; rw [hw, Nat.add_sub_cancel]; exact .refl _
    · simp [root, an, hr, stage, (geom ha (by omega : 0 ≤ A-1)).1, LeftReach.refl]
    · intro c hc i hi _; have : c = 0 := by omega
      subst c; exact ⟨i, hw ▸ hi, .refl _⟩
  | succ k ih =>
    specialize ih (by omega)
    have h : k < A-1 := by omega
    obtain ⟨hl,hh,hw⟩ := geom ha h.le
    obtain ⟨hl',hh',hw'⟩ := geom ha hk
    have hc : (x.take k).count true ≤ k := List.count_le_length.trans (by simp)
    have hs : (x.take (k+1)).count true = (x.take k).count true + (x[k]?.getD false).toNat := by
      rw [List.take_add_one, List.count_append]
      cases x[k]? with
      | none => simp
      | some b => cases b <;> rfl
    have ha1 : loK A k ≤ an A x k := by unfold an; omega
    have ha2 : an A x k < hiK A k := by unfold an; omega
    have lift : ∀ {u v}, R ps ms k u v → R ps ms (k+1) u v := LeftReach.mono_take (Nat.le_succ k)
    have old : ∀ c ≤ k, ∀ i < Lvec A c, (c < k ∨ vK A k = 2) → Touch A ps ms (k+1) c i := by
      intro c hc i hi hv
      obtain ⟨j,hj,r⟩ := ih.touch c hc i hi hv
      exact ⟨j,hj,lift r⟩
    have e := arcW_take_step (hp k h) (hm k h)
    have mn : min k (A-1) = k := by omega
    by_cases p : (k+A)%2 = 1
    · have hv := vK_eq_two p
      have hr : rk A (k+1) = rk A k := by unfold rk; omega
      have el : loK A (k+1) = loK A k := by rw [hl',hl]; unfold sh; rw [hr]
      have ht : tK A k = 1 := by unfold tK; rw [if_pos (by omega)]
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [shLinks_same hv]; exact fun u v m => lift (ih.pair u v m)
      · intro i hi
        refine (lift (ih.low i (by omega))).trans (.edge ((e i i).mpr ⟨by omega, Or.inr ?_⟩))
        simp [sigma_apply,ruleUBit,ht,show i < loK A k by omega,bit]
      · intro i hi hi'
        rw [show i + cutWidthW A - Lvec A (k+1) = i-1 + cutWidthW A - Lvec A k by omega]
        refine (lift (ih.high (i-1) (by omega) (by omega))).trans (.edge ((e _ _).mpr ⟨by omega, Or.inl ?_⟩))
        simp [ruleUBit,ht,show ¬i-1 < loK A k by omega,show ¬i-1 < hiK A k by omega]; omega
      · unfold root sh; rw [hr]
        refine (lift ih.mid).trans (.edge ((e _ _).mpr ⟨by omega, ?_⟩))
        have he : an A x k = loK A k + (k - (x.take k).count true) := rfl
        simp only [ruleUBit,sigma_apply,if_neg (not_lt.mpr ha1),if_pos ha2,mn,if_pos he,hv,ht]
        unfold an; rw [hs]; cases x[k]?.getD false <;> simp [bit] <;> omega
      · intro c hc i hi hq
        rw [vK_succ,hv] at hq
        exact old c (by omega) i hi (.inr hv)
    · have hv := vK_eq_zero p
      have hr : rk A (k+1) = rk A k + 1 := by unfold rk; omega
      have he : 2 * rk A k + A%2 = k := by unfold rk; omega
      have el : loK A (k+1) = loK A k - 1 ∧ 1 ≤ loK A k := by rw [hl',hl]; unfold sh rk; omega
      have ht : tK A k = 0 := by unfold tK; rw [if_neg (by omega)]
      let d := an A x (k+1)
      have hd : d = an A x k - (x[k]?.getD false).toNat := by
        unfold d an; rw [hs]; cases x[k]?.getD false <;> simp <;> omega
      have db : loK A k - 1 ≤ d ∧ d < hiK A k := by cases hb : x[k]?.getD false <;> simp [hb] at hd <;> omega
      have up : ∀ i, i < hiK A k → (i ≠ an A x k ∨ x[k]?.getD false = true) →
          arcW (ps.take (k+1)) (ms.take (k+1)) (k,i) (k+1,i) = true := by
        intro i hi hi'
        refine (e _ _).mpr ⟨by omega, Or.inl ⟨?_,by omega⟩⟩
        simp only [ruleUBit,ht,hi,ite_true,mn,hv,decide_true]
        unfold an at hi'; split_ifs <;> simp_all only [or_false,not_true_eq_false] <;> grind
      have dn : ∀ i, loK A k ≤ i → i < Lvec A k → (i ≠ an A x k ∨ x[k]?.getD false = false) →
          arcW (ps.take (k+1)) (ms.take (k+1)) (k,i) (k+1,i-1) = true := by
        intro i hi hi' hq
        refine (e _ _).mpr ⟨hi', Or.inr ⟨?_,by omega⟩⟩
        simp only [ruleUBit,sigma_apply,if_neg (not_lt.mpr hi),mn,hv,ht]
        unfold an at hq
        split_ifs with h1 h2
        · rw [hq.resolve_left (not_not.mpr h2)]; rfl
        · rfl
        · rfl
      have edge2 : ∀ i, loK A k - 1 ≤ i → i < Lvec A k - 1 → (i+1 ≠ an A x k ∨ x[k]?.getD false = false) →
          arcW (ps.take (k+1)) (ms.take (k+1)) (k,i+1) (k+1,i) = true := by
        intro i h1 h2 h3; exact dn (i+1) (by omega) (by omega) h3
      have zig : ∀ i, loK A k - 1 ≤ i → i < hiK A k → i ≠ d →
          arcW (ps.take (k+1)) (ms.take (k+1)) (k,i) (k+1,i) = true ∧
          arcW (ps.take (k+1)) (ms.take (k+1)) (k,i+1) (k+1,i) = true := by
        intro i h1 h2 h3
        refine ⟨up i h2 ?_,edge2 i h1 (by omega) ?_⟩ <;> cases hb : x[k]?.getD false <;> simp [hb] at hd ⊢ <;> omega
      have l := lift (ih.low (loK A k-1) (by omega))
      have r := lift (ih.high (hiK A k) le_rfl (by omega))
      have er : hiK A k + cutWidthW A - Lvec A k = A/2 + rk A (k+1) := by
        unfold cutWidthW; unfold sh rk at hl hl'; unfold rk; omega
      rw [er] at r
      have left : ∀ i, loK A k-1 ≤ i → i ≤ d → R ps ms (k+1) (0,sh A (k+1)) (k,i) := by
        intro i h1 h2; rw [← hl',el.1]
        exact l.trans (LeftReach.zigzag (r := d) (fun j a b => zig j a (by omega) (by omega)) h1 h2)
      have right : ∀ i, d+1 ≤ i → i ≤ hiK A k → R ps ms (k+1) (0,A/2 + rk A (k+1)) (k,i) := by
        intro i h1 h2
        have z : ∀ j, d+1 ≤ j → j ≤ hiK A k → R ps ms (k+1) (k,d+1) (k,j) := by
          intro j a b; exact LeftReach.zigzag (fun t t1 t2 => zig t (by omega) t2 (by omega)) a b
        exact (r.trans (z _ (by omega) le_rfl).symm).trans (z i h1 h2)
      have mid : R ps ms (k+1) (0,root A x (k+1)) (k+1,d) := by
        unfold root; simp only [hr,stage,he]
        cases hb : x[k]?.getD false <;> simp [hb] at hd ⊢
        · rw [show 2*(rk A k+1)+sh A (k+1) = A/2+rk A (k+1) by unfold sh rk; omega]
          exact (right (d+1) le_rfl (by omega)).trans (.edge (edge2 d db.1 (by omega) (.inr hb)))
        · exact (left d db.1 le_rfl).trans (.edge (up d db.2 (.inr hb)))
      refine ⟨?_,?_,?_,mid,?_⟩
      · intro u v hm'
        rw [shLinks_add h hv,List.mem_cons] at hm'
        rcases hm' with eq|mem
        · cases eq
          apply (lift ih.mid).trans
          apply LeftReach.symm
          cases hb : x[k]?.getD false <;> simp [hb] at hd ⊢
          · exact left _ (by omega) (by omega)
          · exact right _ (by omega) (by omega)
        · exact lift (ih.pair u v mem)
      · intro i hi; exact (lift (ih.low i (by omega))).trans (.edge (up i (by omega) (.inl (by omega))))
      · intro i hi hi'
        rw [show i + cutWidthW A - Lvec A (k+1) = i+1 + cutWidthW A - Lvec A k by omega]
        exact (lift (ih.high (i+1) (by omega) (by omega))).trans (.edge (edge2 i (by omega) (by omega) (.inl (by omega))))
      · have all : ∀ i < Lvec A k, Touch A ps ms (k+1) k i := by
          intro i hi
          unfold Touch cutWidthW
          by_cases a : i < loK A k
          · exact ⟨i,by unfold sh rk at hl; omega,lift (ih.low i a)⟩
          by_cases b : hiK A k ≤ i
          · exact ⟨_,by unfold cutWidthW; omega,lift (ih.high i b hi)⟩
          by_cases c : i ≤ d
          · exact ⟨_,by unfold sh rk; omega,left i (by omega) c⟩
          · exact ⟨_,by unfold rk; omega,right i (by omega) (by omega)⟩
        intro c hc i hi _
        rcases lt_trichotomy c k with a|a|a
        · exact old c a.le i hi (.inl a)
        · subst c; exact all i hi
        have eq : c = k+1 := by omega
        subst c
        by_cases b : i < hiK A k ∧ (i ≠ an A x k ∨ x[k]?.getD false = true)
        · obtain ⟨j,hj,t⟩ := all i (by omega); exact ⟨j,hj,t.trans (.edge (up i b.1 b.2))⟩
        · obtain ⟨j,hj,t⟩ := all (i+1) (by omega)
          push Not at b
          exact ⟨j,hj,t.trans (.edge (edge2 i (by by_contra h'; have := b (by omega); omega) (by omega)
            (.inl (by intro e'; have := b (by omega); omega))))⟩

theorem left_half_walks (hA : 2 ≤ A) (bits : Bits)
    (hspec : ∀ k < A-1, ps[k]? = some (spec A k))
    (hmask : ∀ k < A-1, ms[k]? = some (ruleMask A k ((bits.take k).count true) (bits[k]?.getD false))) :
    (∀ u v, (u,v) ∈ leftLinks A bits → ∃ ws, walkW (ps.take (A-1)) (ms.take (A-1)) (0,v) (0,u) ws = true) ∧
    (∃ ws, walkW (ps.take (A-1)) (ms.take (A-1)) (0,freeOf (leftLinks A bits) (cutWidthW A))
      (A-1,A-1-(bits.take (A-1)).count true) ws = true) ∧
    (∀ c ≤ A-1, ∀ i < Lvec A c, ∃ j < cutWidthW A, ∃ ws,
      walkW (ps.take (A-1)) (ms.take (A-1)) (c,i) (0,j) ws = true) := by
  have f := frontWalk (x := bits) hA hspec hmask (le_refl (A-1))
  refine ⟨?_,?_,?_⟩
  · rw [← shLinks_end hA]; exact f.pair
  · have hr : rk A (A-1) = A/2 := by unfold rk; omega
    have r := f.mid.symm
    unfold root an at r
    rw [(geom hA (le_refl (A-1))).1] at r
    simp only [sh,hr,Nat.sub_self,Nat.add_zero,Nat.zero_add] at r
    unfold leftLinks cutWidthW
    rw [stage_freeOf]
    exact r
  · intro c hc i hi
    exact f.touch c hc i hi (.inr (vK_eq_two (by omega)))

#print axioms left_half_walks
end ConjAW
