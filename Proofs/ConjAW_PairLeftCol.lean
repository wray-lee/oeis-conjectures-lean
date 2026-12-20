import Proofs.ConjAW_PairLeft

namespace ConjAW
namespace Flat
variable {A k i j : ℕ} {x : Bits}

private def fresh (p : Links) (t : ℕ) := ∀ a b, (a,b) ∈ p → t ≠ a ∧ t ≠ b

private theorem avoid {p : Links} {t : ℕ} (h : fresh p t) (hi : i ≠ t) : mateOf p i ≠ t := by
  induction p with
  | nil => exact hi
  | cons e p ih =>
    obtain ⟨a,b⟩ := e
    have hab := h a b (by simp)
    by_cases ha : i = a
    · rw [mateOf_cons_left ha]; exact hab.2.symm
    by_cases hb : i = b
    · rw [mateOf_cons_right hb ha]; exact hab.1.symm
    rw [mateOf_cons_new ha hb]
    exact ih fun c d hcd => h c d (by simp [hcd])

private def merge (u v c : ℕ) := if c = u ∨ c = v then min u v else c

private theorem merged {p : Links} {u v : ℕ} (hu : fresh p u) (hv : fresh p v) (t : ℕ) :
    merge u v (repOf p t) = repOf ((u,v)::p) t := by
  unfold repOf merge
  by_cases a : t = u
  · subst t; rw [mateOf_of_forall_ne hu, mateOf_cons_left rfl]; simp
  by_cases b : t = v
  · subst t; rw [mateOf_of_forall_ne hv, mateOf_cons_right rfl a]; simp [min_comm]
  have := avoid hu a
  have := avoid hv b
  rw [mateOf_cons_new a b, if_neg (by omega)]

private def F (A : ℕ) (x : Bits) (k : ℕ) := (stage A x (rk A k)).1 + sh A k
private def V (A : ℕ) (x : Bits) (k : ℕ) :=
  if x[k]?.getD false then A/2 + rk A (k+1) else sh A (k+1)
private def D (A : ℕ) (x : Bits) (k : ℕ) := loK A k + (k - (x.take k).count true)
private def active (A : ℕ) (x : Bits) (k i : ℕ) := i < loK A k ∨ hiK A k ≤ i ∨ i = D A x k

private theorem bounds (hk : k < A) : loK A k ≤ D A x k ∧ D A x k < hiK A k := by
  unfold D hiK nK; omega

private theorem delta (x : Bits) (k : ℕ) : (x.take (k+1)).count true =
    (x.take k).count true + (x[k]?.getD false).toNat := by
  rw [List.take_add_one, List.count_append]
  cases x[k]? with
  | none => simp
  | some b => cases b <;> rfl

private theorem geom (hk : k < A-1) (hv : vK A k = 0) :
    tK A k = 0 ∧ loK A k = sh A k ∧ loK A (k+1) + 1 = loK A k ∧
    hiK A (k+1) = hiK A k ∧ Lvec A k = Lvec A (k+1)+1 ∧
    hiK A k + cutWidthW A = Lvec A k + (A/2 + rk A (k+1)) ∧
    rk A (k+1) = rk A k + 1 ∧ 2*rk A k + A%2 = k ∧ sh A (k+1)+1 = sh A k := by
  have hp : (k+A)%2 ≠ 1 := by intro h; have := vK_eq_two h; omega
  simp only [tK, hiK, loK, nK, Lvec, if_pos (show k < A by omega),
    if_pos (show k+1 < A by omega), if_pos (show k%2 = A%2 by omega),
    if_neg (show (k+1)%2 ≠ A%2 by omega), sh, rk, cutWidthW]
  have he : k%2 = A%2 := by omega
  split_ifs <;> repeat' apply And.intro
  all_goals first | trivial | omega

private theorem freshPair (hk : k < A-1) (hv : vK A k = 0) :
    fresh (shLinks A x k) (F A x k) ∧ fresh (shLinks A x k) (V A x k) := by
  obtain ⟨_,_,_,_,_,_,hr,_,hs⟩ := geom hk hv
  obtain ⟨hf,hb⟩ := stage_bound (A := A) x (rk A k)
  have hc := stage_count_family (A := A) x (rk A k) (t := (stage A x (rk A k)).1) hf
  rw [if_pos rfl, List.count_eq_zero, flatten_mem_iff] at hc
  push Not at hc
  constructor <;> intro a b hab <;> obtain ⟨⟨c,d⟩,h,e⟩ := List.mem_map.mp hab <;>
    simp only [Prod.mk.injEq] at e
  · have := hc c d h; unfold F; omega
  · have := hb c d h
    have : sh A k + rk A k = A/2 := by unfold sh rk; omega
    unfold V; split <;> omega

private theorem steps (h : ruleStep A k ((x.take k).count true) (x[k]?.getD false) i j)
    (hk : k < A-1) :
    (bit (ruleUBit A k ((x.take k).count true) (x[k]?.getD false) i) = 1 ∧ j = i+tK A k) ∨
    (∃ hi : i < Lvec A k, (2 - sigma (A := A) k ((x.take k).count true) ⟨i,hi⟩) -
      bit (ruleUBit A k ((x.take k).count true) (x[k]?.getD false) i) = 1 ∧ j = i+tK A k-1) := by
  obtain ⟨hi,⟨a,b⟩|⟨a,b⟩⟩ := h
  · dsimp only at a
    exact .inl ⟨by rw [a]; rfl,b⟩
  · dsimp only at a
    exact .inr ⟨hi,by omega,b⟩

set_option maxHeartbeats 1500000 in
private theorem step2 (hk : k < A-1) (hv : vK A k = 2)
    (h : ruleStep A k ((x.take k).count true) (x[k]?.getD false) i j) :
    active A x k i ∧ active A x (k+1) j ∧ pk A x k i = pk A x (k+1) j := by
  have hp : (k+A)%2 = 1 := by by_contra q; have := vK_eq_zero q; omega
  have hl : Lvec A (k+1) = Lvec A k + 1 := by
    simp [Lvec, show k < A by omega, show k+1 < A by omega, show k%2 ≠ A%2 by omega,
      show (k+1)%2 = A%2 by omega]
  have ht : tK A k = 1 := if_pos hl
  have hlo : loK A (k+1) = loK A k := by unfold loK nK; omega
  have hhi : hiK A (k+1) = hiK A k + 1 := by unfold hiK nK; omega
  have hr : rk A (k+1) = rk A k := by unfold rk; omega
  have hc := List.count_le_length (a := true) (l := x.take k)
  rw [List.length_take] at hc
  have hd : D A x (k+1) = D A x k + 1 - (x[k]?.getD false).toNat := by
    unfold D; rw [delta, hlo]; cases x[k]?.getD false <;> simp <;> omega
  have bd := bounds (x := x) (show k < A by omega)
  have bd' := bounds (x := x) (show k+1 < A by omega)
  unfold D at hd bd bd'
  rcases steps h hk with ⟨a,b⟩|⟨hi,a,b⟩
  · rw [ruleUBit_val_v2 hv, min_eq_left (by omega : k ≤ A-1)] at a
    simp only [ht, one_ne_zero, ite_false, ite_true, D] at a
    simp only [active, pk, D, sh, hr]
    split_ifs at a ⊢ <;> omega
  · rw [loBit_val_v2 hv, min_eq_left (by omega : k ≤ A-1)] at a
    simp only [ht, one_ne_zero, ite_false, ite_true, D] at a
    simp only [active, pk, D, sh, hr]
    split_ifs at a ⊢ <;> omega

private def M (A : ℕ) (x : Bits) (k : ℕ) := merge (F A x k) (V A x k)
private def side (A : ℕ) (x : Bits) (k i : ℕ) :=
  if (i < D A x k ↔ x[k]?.getD false = true) then F A x (k+1) else min (F A x k) (V A x k)
private def next (A : ℕ) (x : Bits) (k j : ℕ) :=
  if j < loK A (k+1) then j else if hiK A (k+1) ≤ j then j + cutWidthW A - Lvec A (k+1)
  else side A x k j

private theorem nextActive (hk : k < A-1) (hv : vK A k = 0) (ha : active A x (k+1) j) :
    next A x k j = pk A x (k+1) j := by
  have hlo := (geom hk hv).2.2.1
  have hc := List.count_le_length (a := true) (l := x.take k)
  rw [List.length_take] at hc
  have bd := bounds (x := x) (show k+1 < A by omega)
  unfold active D at ha
  unfold D at bd
  simp only [next, pk, side, F, D, delta] at *
  cases e : x[k]?.getD false <;> rw [e] at ha bd <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, iff_false, iff_true] at * <;>
    split_ifs <;> omega

set_option maxHeartbeats 2500000 in
private theorem edge0 (hk : k < A-1) (hv : vK A k = 0)
    (h : ruleStep A k ((x.take k).count true) (x[k]?.getD false) i j) :
    (if i < loK A k ∨ hiK A k ≤ i ∨ i = D A x k then M A x k (pk A x k i)
      else side A x k i) = next A x k j := by
  obtain ⟨ht,hs,hl,hh,hw,he,hr,_,hs'⟩ := geom hk hv
  have bd := bounds (x := x) (show k < A by omega)
  have hf : sh A k ≤ F A x k ∧ F A x k < A/2 + rk A (k+1) := by
    have := (stage_bound (A := A) x (rk A k)).1
    unfold F sh; unfold rk at *; omega
  have ed : loK A k + (k - (x.take k).count true) = D A x k := rfl
  have ef : (stage A x (rk A k)).1 + sh A k = F A x k := rfl
  have hp : 0 < loK A k := by omega
  have hj : (i < loK A k ∧ j = i) ∨ (hiK A k ≤ i ∧ j+1 = i) ∨
      (loK A k ≤ i ∧ i < hiK A k ∧ (j = i ∨ j+1 = i) ∧
      (i = D A x k → j+1 = i + (x[k]?.getD false).toNat)) := by
    rcases steps h hk with ⟨a,b⟩|⟨hi,a,b⟩
    · rw [ruleUBit_val_v0 hv, min_eq_left (by omega : k ≤ A-1), ed] at a
      split_ifs at a <;> omega
    · rw [loBit_val_v0 hv, min_eq_left (by omega : k ≤ A-1), ed] at a
      dsimp only at a
      split_ifs at a <;> omega
  have fn : F A x (k+1) = (if x[k]?.getD false then sh A (k+1) else A/2 + rk A (k+1)) := by
    have eq := (geom hk hv).2.2.2.2.2.2.2.1
    have et : 2*(rk A k+1)+sh A (k+1) = A/2 + (rk A k+1) := by unfold sh rk; omega
    unfold F
    rw [hr, stage, eq]
    dsimp only
    split <;> omega
  simp only [pk, ed, ef, next, M, merge, side, V, fn]
  cases e : x[k]?.getD false <;> rw [e] at hj <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, iff_false, iff_true,
      Bool.false_eq_true, ite_false, ite_true] at hj ⊢ <;>
    split_ifs <;> omega

private abbrev E (A : ℕ) (x : Bits) (k i j : ℕ) :=
  ruleStep A k ((x.take k).count true) (x[k]?.getD false) i j

private theorem coloring (hA : 2 ≤ A) (x : Bits) (hk : k ≤ A-1) :
    ∃ f : ℕ × ℕ → ℕ, (∀ r < k, ∀ i j, E A x r i j → f (r,i) = f (r+1,j)) ∧
      (∀ j, f (0,j) = repOf (shLinks A x k) j) ∧
      ∀ i, active A x k i → f (k,i) = pk A x k i := by
  classical
  induction k with
  | zero =>
    have hr : rk A 0 = 0 := by unfold rk; omega
    have hl : Lvec A 0 = cutWidthW A := by
      simp only [Lvec, if_pos (show 0 < A by omega), cutWidthW]; split <;> omega
    have ho : loK A 0 = A/2 := by unfold loK nK; rw [hl]; unfold cutWidthW; omega
    refine ⟨Prod.snd, by simp, ?_, ?_⟩
    · simp [repOf, shLinks, hr, stage, mateOf]
    · intro i _
      simp only [pk, sh, hr, stage, ho, hl]; split_ifs <;> omega
  | succ k ih =>
    obtain ⟨f,old,col,front⟩ := ih (by omega)
    rcases vK_cases A k with hv | hv
    · let g : ℕ × ℕ → ℕ := fun p => if p.1 ≤ k then
        if p.1 = k ∧ ¬active A x k p.2 then side A x k p.2 else M A x k (f p)
        else next A x k p.2
      have keep (r i : ℕ) (hr : r ≤ k) (ha : r = k → active A x k i) :
          g (r,i) = M A x k (f (r,i)) := by
        simp only [g, if_pos hr, if_neg (show ¬(r = k ∧ ¬active A x k i) from fun h => h.2 (ha h.1))]
      refine ⟨g, ?_, ?_, ?_⟩
      · intro r hr i j h
        by_cases e : r = k
        · subst r
          have he := edge0 (by omega) hv h
          by_cases a : active A x k i
          · rw [keep k i le_rfl (fun _ => a), front i a]
            rw [if_pos (show i < loK A k ∨ hiK A k ≤ i ∨ i = D A x k from a)] at he
            simpa [g] using he
          · rw [if_neg (show ¬(i < loK A k ∨ hiK A k ≤ i ∨ i = D A x k) from a)] at he
            simpa [g, a] using he
        have incoming : r+1 = k → active A x k j := by
          intro he; subst k
          rw [vK_succ] at hv
          have hv2 : vK A r = 2 := by rcases vK_cases A r with q | q <;> omega
          exact (step2 (by omega) hv2 h).2.1
        rw [keep r i (by omega) (fun q => (e q).elim), keep (r+1) j (by omega) incoming,
          old r (by omega) i j h]
      · intro j
        have a : 0 = k → active A x k j := by
          intro e; subst k; unfold active hiK nK D; omega
        obtain ⟨hu,hv'⟩ := freshPair (x := x) (by omega) hv
        rw [keep 0 j (by omega) a, col, shLinks_add (by omega) hv]
        exact merged hu hv' j
      · intro i ha
        simpa [g] using nextActive (by omega) hv ha
    · refine ⟨fun p => if p.1 ≤ k then f p else pk A x (k+1) p.2, ?_, ?_, ?_⟩
      · intro r hr i j h
        by_cases e : r = k
        · subst r
          obtain ⟨ha,_,he⟩ := step2 (by omega) hv h
          simp [front i ha, he]
        · simp [show r ≤ k by omega, show r+1 ≤ k by omega, old r (by omega) i j h]
      · simp [shLinks_same hv, col]
      · simp

end Flat
open Flat

theorem left_half_color {A : ℕ} (hA : 2 ≤ A) {ps : List specAW} {ms : List ℕ} {bits : Bits}
    (hspec : ∀ k < A - 1, ps[k]? = some (spec A k))
    (hmask : ∀ k < A - 1, ms[k]? = some (ruleMask A k ((bits.take k).count true) (bits[k]?.getD false))) :
    ∃ phi : ℕ × ℕ → ℕ,
      (∀ u v, arcW (ps.take (A - 1)) (ms.take (A - 1)) u v = true → phi u = phi v) ∧
      (∀ j < cutWidthW A, phi (0,j) = repOf (leftLinks A bits) j) ∧
      phi (A-1, A-1-(bits.take (A-1)).count true) = freeOf (leftLinks A bits) (cutWidthW A) := by
  obtain ⟨f,edges,col,front⟩ := coloring hA bits (k := A-1) le_rfl
  refine ⟨f, ?_, fun j _ => by rw [col, shLinks_end hA], ?_⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩ h
    by_cases hk : k < A-1
    · have hp := hspec k hk
      have hm := hmask k hk
      rw [← List.getElem?_take_of_lt hk] at hp hm
      obtain ⟨rfl,he⟩ := (arcW_maskOf (s := sigma (A := A) k ((bits.take k).count true))
        (u := fun r => ruleUBit A k ((bits.take k).count true) (bits[k]?.getD false) r.val)
        (v := Lvec A (k+1)) (t := tK A k) (k1 := l) (i := i) (j := j) hp hm).mp h
      exact edges k hk i j he
    · have hp : (ps.take (A-1))[k]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
      simp [arcW, hp] at h
  · have hr : rk A (A-1) = A/2 := by unfold rk; omega
    have hl : loK A (A-1) = 0 := by
      unfold loK nK Lvec; split_ifs <;> omega
    rw [front _ (by simp [active, D, hl])]
    simp [pk, hl, sh, hr, leftLinks, cutWidthW, stage_freeOf]

#print axioms left_half_color
end ConjAW
