import Proofs.ConjAW_PairMirror
import Proofs.ConjAW_PairLeftWalk
import Proofs.ConjAW_PairLeftCol

namespace ConjAW
namespace Assembly
variable {A : ℕ} {x : Bits}
private abbrev P (A : ℕ) (x : Bits) := shiftSpecsW A (decide (x = letterB A))
private abbrev M := masksW
private abbrev N (A : ℕ) (x : Bits) := (P A x).length
private abbrev H (A : ℕ) (x : Bits) (k : ℕ) := (((P A x)[k]?).map Prod.fst).getD (cutWidthW A)
private abbrev F (A : ℕ) (x : Bits) := freeOf (leftLinks A x) (cutWidthW A)
private abbrev G (A : ℕ) (x : Bits) := freeOf (rightLinks A x) (cutWidthW A)
private abbrev D (A : ℕ) (x : Bits) := A-1-(x.take (A-1)).count true
private abbrev E (A : ℕ) (x : Bits) := N A x - (A-1)
private abbrev R (A : ℕ) (x : Bits) := A-1-D A x.reverse
private def mir (A : ℕ) (x : Bits) (p : ℕ × ℕ) := (N A x-p.1,H A x p.1-1-p.2)
private abbrev Valid (A : ℕ) (x : Bits) := isS A x ∨ x = letterB A
private theorem revB (A : ℕ) : (letterB A).reverse = letterB A := by simp [letterB,boundary]
private theorem rev (hx : Valid A x) : Valid A x.reverse := by
  rcases hx with h|rfl
  · exact .inl (isS_reverse h)
  · exact .inr (revB A)
private theorem pr (A : ℕ) (x : Bits) : P A x.reverse = P A x := by
  have h : x.reverse = letterB A ↔ x = letterB A := ⟨fun e => by simpa only [List.reverse_reverse,revB] using congrArg List.reverse e, fun e => by rw [e,revB]⟩
  simp [P,h]
private theorem db (A : ℕ) : D A (letterB A) = A-1 := by simp [D,letterB,boundary,List.take_replicate,List.count_replicate]
private theorem la (hA : 2 ≤ A) : Lvec A (A-1) = A := by unfold Lvec; split_ifs <;> omega
private theorem lz (hA : 2 ≤ A) : Lvec A 0 = cutWidthW A := by unfold Lvec cutWidthW; split_ifs <;> omega
private theorem hs (hA : 2 ≤ A) (hx : isS A x) (k : ℕ) (hk : k ≤ 2*A-1) : H A x k = Lvec A k := by
  unfold H P; rw [decide_eq_false (not_letterB_of_isS hA hx)]
  rcases hk.eq_or_lt with rfl|h
  · rw [List.getElem?_eq_none (by rw [shiftSpecsW_false_length hA]), ← lz hA, ← Lvec_mirror hA (le_refl (2*A-1)),Nat.sub_self]; rfl
  · rw [shiftSpecsW_false_get hA k h]; rfl
private theorem hb (hA : 2 ≤ A) {k : ℕ} (hk : k ≤ 2*A+1) : H A (letterB A) k = tbHeight A k := by
  unfold H P; rw [decide_eq_true rfl, ← tbHeight_specs hA hk]
private theorem geom (hA : 2 ≤ A) (hx : Valid A x) :
    2*A-1 ≤ N A x ∧ (∀ k ≤ A-1, H A x k = Lvec A k) ∧
    (∀ k ≤ N A x, H A x (N A x-k) = H A x k) := by
  rcases hx with h|rfl
  · have n : N A x = 2*A-1 := by unfold N P; rw [decide_eq_false (not_letterB_of_isS hA h),shiftSpecsW_false_length hA]
    rw [n]; refine ⟨le_rfl,fun k hk => hs hA h k (by omega),?_⟩
    intro k hk; rw [hs hA h _ (by omega),hs hA h _ hk,Lvec_mirror hA hk]
  · have n : N A (letterB A) = 2*A+1 := by simp [N,P,shiftSpecsW_true_length hA]
    rw [n]; refine ⟨by omega,?_,?_⟩
    · intro k hk; rw [hb hA (by omega),tbHeight_left hA (by omega)]
    · intro k hk; rw [hb hA (by omega),hb hA hk,tbHeight_mirror hA hk]
private theorem flip (hA : 2 ≤ A) (hx : Valid A x) (a b : ℕ × ℕ)
    (h : arcW (P A x) (M A x) a b = true) :
    arcW (P A x) (M A x.reverse) (mir A x b) (mir A x a) = true := by
  obtain ⟨k,i⟩ := a; obtain ⟨l,j⟩ := b
  rcases hx with s|rfl
  · have p : P A x = shiftSpecsW A false := by unfold P; rw [decide_eq_false (not_letterB_of_isS hA s)]
    rw [p] at h
    obtain ⟨hk,rfl,_⟩ := (arcW_S_iff hA s _ _ _ _).mp h
    simp only [mir,N,p,shiftSpecsW_false_length hA,hs hA s k hk.le,hs hA s (k+1) hk]
    exact S_flip hA s _ _ h
  · have p : P A (letterB A) = shiftSpecsW A true := by simp [P]
    rw [p] at h
    obtain ⟨hk,rfl,_⟩ := (arcW_B_iff hA _ _ _ _).mp h
    simp only [mir,N,p,revB,shiftSpecsW_true_length hA,hb hA hk.le,hb hA hk]
    exact B_flip hA _ _ h
private theorem initial (hA : 2 ≤ A) (hx : Valid A x) :
    (∀ k < A-1, (P A x)[k]? = some (spec A k)) ∧
    (∀ k < A-1, (M A x)[k]? = some (ruleMask A k ((x.take k).count true) (x[k]?.getD false))) := by
  rcases hx with h|rfl
  · unfold P; rw [decide_eq_false (not_letterB_of_isS hA h)]
    exact ⟨fun k hk => shiftSpecsW_false_get hA k (by omega),fun k hk => masksW_get_S hA h k (by omega)⟩
  · constructor <;> intro k hk
    · simp [P,shiftSpecsW_true_get hA k (by omega),TBspec_lt (show k < A by omega)]
    · unfold M; rw [masksW_get_B hA k (by omega),if_pos (by omega : k < A)]
      simp [letterB,boundary,List.take_replicate,List.count_replicate,List.getElem?_replicate,show k < 2*A-1 by omega]
private theorem liftR {ps : List specAW} {ms : List ℕ} {k : ℕ} {u v : ℕ × ℕ}
    (h : LeftReach (ps.take k) (ms.take k) u v) : LeftReach ps ms u v := by
  have a := LeftReach.mono_take (m := max k (max ps.length ms.length)) (by omega) h
  rwa [List.take_of_length_le (by omega : ps.length ≤ max k (max ps.length ms.length)),List.take_of_length_le (by omega : ms.length ≤ max k (max ps.length ms.length))] at a
private theorem half (hA : 2 ≤ A) (hx : Valid A x) :
    (∀ i < cutWidthW A, LeftReach (P A x) (M A x) (0,i) (0,mateOf (leftLinks A x) i)) ∧
    LeftReach (P A x) (M A x) (A-1,D A x) (0,F A x) ∧
    ∀ c ≤ A-1, ∀ i < Lvec A c, ∃ j < cutWidthW A, LeftReach (P A x) (M A x) (0,j) (c,i) := by
  obtain ⟨p,m⟩ := initial hA hx
  obtain ⟨a,b,c⟩ := left_half_walks hA x p m
  refine ⟨?_,liftR b,?_⟩
  · intro i _
    by_cases h : mateOf (leftLinks A x) i = i
    · rw [h]; exact .refl _
    obtain ⟨u,v,e,r⟩ := mateOf_mem_edge (links := leftLinks A x) (stage_count_le_one x (A/2)) h
    have t := liftR (a u v e)
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t
    · exact t.symm
  · intro k hk i hi; obtain ⟨j,hj,t⟩ := c k hk i hi; exact ⟨j,hj,liftR t⟩
private theorem back (hA : 2 ≤ A) (hx : Valid A x) {k i j : ℕ} (hk : k ≤ A-1)
    (h : LeftReach (P A x.reverse) (M A x.reverse) (0,j) (k,i)) :
    LeftReach (P A x) (M A x) (N A x,2*(A/2)-j) (N A x-k,Lvec A k-1-i) := by
  obtain ⟨ws,t⟩ := h
  have f := flip hA (rev hx)
  simp only [List.reverse_reverse,mir,N,H,pr] at f
  rw [pr] at t
  have r := walkW_map_arc (f := mir A x) f t
  refine ⟨ws.map (mir A x),?_⟩
  simpa only [mir,(geom hA hx).2.1 k hk,(geom hA hx).2.1 0 (Nat.zero_le _),lz hA,cutWidthW,Nat.add_sub_cancel,Nat.sub_zero] using r
private theorem gf (A : ℕ) (x : Bits) : Assembly.G A x = 2*(A/2)-F A x.reverse := by
  unfold G F leftLinks cutWidthW; rw [stage_freeOf]
  have e := mirror_free_filter (stage_bound (A := A) x.reverse (A/2)).2 (stage_free_filter x.reverse (A/2))
  unfold freeOf rightLinks leftLinks; dsimp only; rw [e]; rfl
private theorem gm (A : ℕ) (x : Bits) {j : ℕ} (hj : j < cutWidthW A) :
    mateOf (rightLinks A x) j = 2*(A/2)-mateOf (leftLinks A x.reverse) (2*(A/2)-j) :=
  mateOf_map_mirror (stage_bound (A := A) x.reverse (A/2)).2 (Nat.le_of_lt_succ hj)
private theorem middle (hA : 2 ≤ A) (hx : Valid A x) :
    LeftReach (P A x) (M A x) (A-1,D A x) (E A x,R A x) ∧
    (∀ k i, A-1 < k → k < E A x → i < H A x k →
      LeftReach (P A x) (M A x) (A-1,D A x) (k,i)) ∧
    (∀ k i j, A-1 ≤ k → k < E A x → arcW (P A x) (M A x) (k,i) (k+1,j) = true →
      (k = A-1 → i = D A x) ∧ (k+1 = E A x → j = R A x)) := by
  rcases hx with s|rfl
  · have e : E A x = A := by unfold E N P; rw [decide_eq_false (not_letterB_of_isS hA s),shiftSpecsW_false_length hA]; omega
    have a (i j : ℕ) : arcW (P A x) (M A x) (A-1,i) (A,j) = true ↔ i = D A x ∧ j = R A x := by
      unfold P M; rw [decide_eq_false (not_letterB_of_isS hA s),arcW_S_iff hA s,and_iff_right (by omega : A-1 < 2*A-1),and_iff_right (by omega : A = A-1+1)]
      by_cases hi : i < Lvec A (A-1)
      · have hl := isS_length s
        have hc := List.count_append (a := true) (l₁ := x.take A) (l₂ := x.drop A)
        rw [List.take_append_drop,isS_count s] at hc
        have hn := prefix_next hA s (k := A-1) (by omega)
        rw [show A-1+1=A by omega] at hn
        have t : tK A (A-1) = 0 := by unfold tK; rw [la hA, show A-1+1=A by omega]; simp [Lvec]
        have v : vK A (A-1) = 2 := by unfold vK; split <;> omega
        have l : loK A (A-1) = 0 := by unfold loK nK; rw [la hA]; omega
        have h : hiK A (A-1) = A := by unfold hiK nK; rw [l]; omega
        rw [stepForm hi]; rw [la hA] at hi
        unfold R D; rw [List.take_reverse,List.count_reverse,show x.length-(A-1)=A by omega]
        cases b : x[A-1]?.getD false <;> simp [b,t,v,l,h] at hn ⊢ <;> omega
      · constructor
        · intro a; exact False.elim (hi (step_bounds hA (by omega) a).1)
        · rw [la hA] at hi; unfold D; omega
    rw [e]; refine ⟨.edge ((a _ _).mpr ⟨rfl,rfl⟩),by intros; omega,?_⟩
    intro k i j h k' u; obtain rfl : k = A-1 := by omega
    rw [show A-1+1=A by omega,a] at u; exact ⟨fun _ => u.1,fun _ => u.2⟩
  · have e : E A (letterB A) = A+2 := by unfold E N P; rw [decide_eq_true rfl,shiftSpecsW_true_length hA]; omega
    have p : P A (letterB A) = shiftSpecsW A true := by simp [P]
    rw [e,p,db]; unfold R; rw [revB,db,Nat.sub_self]
    have f : arcW (shiftSpecsW A true) (M A (letterB A)) (A-1,A-1) (A,A-1) = true := by
      rw [arcW_B_iff hA,if_pos (by omega : A-1 < A),B_last_iff hA (by rw [la hA]; omega)]; omega
    have z (i j : ℕ) (hi : i < A) (hj : j < A) (r : j = i ∨ j = i+1) :
        arcW (shiftSpecsW A true) (M A (letterB A)) (A,i) (A+1,j) = true := by
      rw [arcW_B_iff hA,if_neg (lt_irrefl A),if_pos rfl,B_chain_iff hi hj]; omega
    have g (i : ℕ) (hi : i < A) : LeftReach (shiftSpecsW A true) (M A (letterB A)) (A,0) (A,i) := by
      induction i with
      | zero => exact .refl _
      | succ i ih => exact (ih (by omega)).trans ((LeftReach.edge (z i (i+1) (by omega) hi (.inr rfl))).trans (LeftReach.edge (z _ _ hi hi (.inl rfl))).symm)
    have start := (LeftReach.edge f).trans (g (A-1) (by omega)).symm
    refine ⟨(start.trans (.edge (z 0 0 (by omega) (by omega) (.inl rfl)))).trans (.edge ?_),?_,?_⟩
    · rw [arcW_B_iff hA,if_neg (by omega : ¬ A+1 < A),if_neg (by omega : A+1 ≠ A),if_pos rfl,B_single_iff hA (by omega)]; omega
    · intro k i hk hk' hi; rw [hb hA (by omega)] at hi
      rcases (show k=A ∨ k=A+1 by omega) with ek|ek <;> subst k
      · rw [tbHeight_left hA le_rfl,show Lvec A A=A by simp [Lvec]] at hi; exact start.trans (g i hi)
      · rw [tbHeight_mid hA] at hi; exact (start.trans (g i hi)).trans (.edge (z i i hi hi (.inl rfl)))
    · intro k i j hk hk' u
      obtain ⟨lt,_,a⟩ := (arcW_B_iff hA _ _ _ _).mp u
      have hi := (B_bounds hA lt u).1
      constructor
      · intro r; subst k; rw [tbHeight_left hA (by omega)] at hi
        rw [if_pos (by omega : A-1 < A),B_last_iff hA hi] at a; exact a.1
      · intro r; obtain rfl : k = A+1 := by omega
        rw [tbHeight_mid hA] at hi
        rw [if_neg (by omega : ¬ A+1 < A),if_neg (by omega : A+1 ≠ A),if_pos rfl,B_single_iff hA hi] at a; exact a.2
end Assembly
open Assembly

theorem letter_touch {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    let w := cutWidthW A
    ∀ (t : ℕ × ℕ), t.1 ≤ ps.length →
      t.2 < ((ps[t.1]?).map Prod.fst).getD w →
      (∃ j < w, ∃ ws, walkW ps ms t (0, j) ws = true) ∨
      (∃ j < w, ∃ ws, walkW ps ms t (ps.length, j) ws = true) := by
  intro ps ms w t; obtain ⟨k,i⟩ := t
  intro (hk : k ≤ N A x) (hi : i < H A x k)
  obtain ⟨n,l,r⟩ := geom hA hx
  obtain ⟨_,f,c⟩ := half hA hx
  by_cases h : k ≤ A-1
  · rw [l k h] at hi; exact .inl (c k h i hi)
  by_cases a : k < E A x
  · left; refine ⟨F A x,?_,f.symm.trans ((middle hA hx).2.1 k i (by omega) a hi)⟩
    unfold F leftLinks cutWidthW; rw [stage_freeOf]; exact Nat.lt_succ_of_le (stage_bound x _).1
  unfold E at a
  have b : N A x-k ≤ A-1 := by omega
  have eq := (l _ b).symm.trans (r k hk)
  obtain ⟨j,hj,t⟩ := (half hA (rev hx)).2.2 _ b (H A x k-1-i) (by omega)
  have u := back hA hx b t
  rw [eq,show N A x-(N A x-k)=k by omega,show H A x k-1-(H A x k-1-i)=i by omega] at u
  exact .inr ⟨2*(A/2)-j,by unfold w cutWidthW; omega,u⟩

theorem letter_walks {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    let w := cutWidthW A
    (∀ i < w, ∃ ws, walkW ps ms (0, mateOf (leftLinks A x) i) (0, i) ws = true) ∧
    (∀ i < w, ∃ ws, walkW ps ms (ps.length, mateOf (rightLinks A x) i) (ps.length, i) ws = true) ∧
    (∃ ws, walkW ps ms (ps.length, freeOf (rightLinks A x) w) (0, freeOf (leftLinks A x) w) ws = true) := by
  intro ps ms w
  obtain ⟨a,b,_⟩ := half hA hx
  obtain ⟨c,d,_⟩ := half hA (rev hx)
  refine ⟨a,?_,?_⟩
  · intro i hi; unfold w cutWidthW at hi
    have t := back hA hx (Nat.zero_le _) (c (2*(A/2)-i) (by unfold cutWidthW; omega))
    rw [Nat.sub_zero,lz hA,cutWidthW,Nat.add_sub_cancel,show 2*(A/2)-(2*(A/2)-i)=i by omega,← gm A x hi] at t
    exact t
  · have t := back hA hx le_rfl d.symm
    rw [la hA,← gf] at t
    exact (b.symm.trans (middle hA hx).1).trans t.symm

namespace Assembly
private theorem tagEnd (hA : 2 ≤ A) (x : Bits) (j : ℕ) (hj : j < cutWidthW A) :
    let tag := fun i => if i = Assembly.G A x then (0,F A x) else (1,i)
    tag (repOf (rightLinks A x) (2*(A/2)-repOf (leftLinks A x.reverse) (2*(A/2)-j))) =
      if j = Assembly.G A x then (0,F A x) else (1,repOf (rightLinks A x) j) := by
  intro tag
  obtain ⟨_,_,inv,fix⟩ := pairOfLinks_isPairing hA x
  have h := gm A x hj
  have le := Nat.le_of_lt_succ hj
  have r : repOf (rightLinks A x) (2*(A/2)-repOf (leftLinks A x.reverse) (2*(A/2)-j)) = repOf (rightLinks A x) j := by
    unfold repOf
    rcases le_total (2*(A/2)-j) (mateOf (leftLinks A x.reverse) (2*(A/2)-j)) with a|a
    · rw [min_eq_left a,show 2*(A/2)-(2*(A/2)-j)=j by unfold cutWidthW at hj; omega]
    · rw [min_eq_right a,← h,inv j hj,min_comm]
  have eq : repOf (rightLinks A x) j = Assembly.G A x ↔ j = Assembly.G A x := by
    have fg : Assembly.G A x < cutWidthW A := by rw [gf]; unfold cutWidthW; omega
    have fg' := (fix _ fg).mpr rfl
    unfold repOf
    constructor
    · intro a
      rcases le_total j (mateOf (rightLinks A x) j) with b|b
      · rwa [min_eq_left b] at a
      · rw [min_eq_right b] at a
        have u := inv j hj; rw [a,fg'] at u; exact u.symm
    · intro a; rw [a,fg',min_self]
  rw [r]; simp only [tag,eq]
end Assembly

theorem letter_color {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    let w := cutWidthW A
    ∃ col : ℕ × ℕ → ℕ × ℕ,
      (∀ u v, arcW ps ms u v = true → col u = col v) ∧
      (∀ j < w, col (0, j) = (0, repOf (leftLinks A x) j)) ∧
      (∀ j < w, col (ps.length, j) =
        if j = freeOf (rightLinks A x) w then (0, freeOf (leftLinks A x) w)
        else (1, repOf (rightLinks A x) j)) := by
  intro ps ms w
  obtain ⟨p,m⟩ := initial hA hx
  obtain ⟨q,n⟩ := initial hA (rev hx)
  obtain ⟨f,fa,fb,fc⟩ := left_half_color hA (bits := x) p m
  obtain ⟨g,ga,gb,gc⟩ := left_half_color hA (bits := x.reverse) q n
  rw [pr] at ga
  obtain ⟨len,l,r⟩ := geom hA hx
  have en : A ≤ E A x := by unfold E; omega
  have ne : E A x ≤ N A x := Nat.sub_le _ _
  let tag := fun i : ℕ => if i = Assembly.G A x then (0,F A x) else (1,i)
  let right := fun u => tag (repOf (rightLinks A x) (2*(A/2)-g (mir A x u)))
  have center : right (E A x,R A x) = (0,F A x) := by
    have he : H A x (E A x) = A := (r _ (show A-1 ≤ N A x by omega)).trans ((l _ le_rfl).trans (la hA))
    have d : D A x.reverse ≤ A-1 := Nat.sub_le _ _
    have mg : mir A x (E A x,R A x) = (A-1,D A x.reverse) := by
      unfold mir; dsimp only; rw [he]; unfold E R; congr 1 <;> omega
    have fg : Assembly.G A x < cutWidthW A := by rw [gf]; unfold cutWidthW; omega
    have fix := ((pairOfLinks_isPairing hA x).2.2.2 _ fg).mpr rfl
    unfold right; rw [mg,gc,← gf,repOf,fix,min_self]; simp [tag]
  let col := fun u : ℕ × ℕ => if u.1 ≤ A-1 then (0,f u) else if u.1 < E A x then (0,F A x) else right u
  refine ⟨col,?_,?_,?_⟩
  · rintro ⟨k,i⟩ ⟨s,j⟩ a
    have e : s = k+1 := (arcW_col_succ a).1; subst s
    by_cases h : k < A-1
    · have t := fa (k,i) (k+1,j) (by rw [arcW_take (show (k,i).1 < A-1 from h)]; exact a)
      simp only [col,if_pos h.le,if_pos (show k+1 ≤ A-1 by omega),t]
    by_cases b : k < E A x
    · obtain ⟨u,v⟩ := (middle hA hx).2.2 k i j (by omega) b a
      apply Eq.trans (b := (0,F A x))
      · by_cases y : k = A-1
        · rw [u y,y]; simp [col,D,fc,F]
        · simp [col,show ¬ k ≤ A-1 by omega,b]
      · by_cases y : k+1 = E A x
        · rw [v y,y]; simp [col,show ¬ E A x ≤ A-1 by omega,center]
        · simp [col,show ¬ k+1 ≤ A-1 by omega,show k+1 < E A x by omega]
    · have t := flip hA hx (k,i) (k+1,j) a
      have lt : (mir A x (k+1,j)).1 < A-1 := by change N A x-(k+1) < A-1; unfold E at b; omega
      rw [← arcW_take lt] at t
      have eq := ga _ _ t
      simp only [col,if_neg (show ¬ k ≤ A-1 by omega),if_neg (show ¬ k+1 ≤ A-1 by omega),if_neg b,if_neg (show ¬ k+1 < E A x by omega),right,eq]
  · intro j hj; simp [col,fb j hj]
  · intro j hj
    have hn : H A x (N A x) = cutWidthW A := by simpa only [Nat.sub_zero,l 0 (Nat.zero_le _),lz hA] using r 0 (Nat.zero_le _)
    have hl : 2*(A/2)-j < cutWidthW A := by unfold cutWidthW; omega
    change col (N A x,j) = _
    simp only [col,if_neg (show ¬ N A x ≤ A-1 by omega),if_neg (not_lt.mpr ne),right,mir,hn,Nat.sub_self]
    rw [show cutWidthW A-1 = 2*(A/2) by rfl,gb _ hl]
    exact tagEnd hA x j hj

#print axioms letter_touch
#print axioms letter_walks
#print axioms letter_color
end ConjAW
