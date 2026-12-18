import Proofs.Conj3V_Unpaired
import Proofs.Conj3_Main

namespace Leaper
open Finset SimpleGraph
variable {d r : ℕ}
local notation "A" => (d+r)
local notation "B" => (2*d+r)
local notation "N" => (7*d+4*r)
abbrev SwInput (d r : ℕ) := ↥(indepSets (d-2*r) r)
local notation "I" => SwInput d r

def swJ (d r k : ℕ) := k*r%d
def swOn (S : I) := S.val.image (· + r)
def swB (S : I) (j : ℕ) :=
  (if j ∈ swOn S then [A+2*B+j,2*A+2*B+j,2*A+B+j,A+B+j,B+j,j,A+j]
   else [B+j,j,A+j,A+B+j,A+2*B+j,2*A+2*B+j,2*A+B+j]) ++
  (if d ≤ j+r then [3*A+B+j,3*A+j,2*A+j,r+j] else [])
def swP (S : I) (m : ℕ) := (List.range m).flatMap fun k => swB S (swJ d r k)
def swL (S : I) := swP S d

private theorem sw_spec (S : I) : S.val ⊆ range (d-2*r) ∧ ∀ s ∈ S.val, s+r ∉ S.val := by
  simpa only [indepSets, mem_filter, mem_powerset] using S.property

private theorem sw_on (S : I) (s : ℕ) : s+r ∈ swOn S ↔ s ∈ S.val := by simp [swOn]

private theorem sw_bounds (S : I) {j : ℕ} (h : j ∈ swOn S) :
    r ≤ j ∧ j+r < d ∧ j+r ∉ swOn S := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  have ht := mem_range.mp ((sw_spec S).1 hs)
  exact ⟨by omega, by omega, fun h => (sw_spec S).2 s hs ((sw_on S _).mp h)⟩

private theorem sw_step (hd : 2*r < d) (k : ℕ) :
    swJ d r (k+1) = if swJ d r k+r < d then swJ d r k+r else swJ d r k+r-d := by
  unfold swJ
  rw [Nat.succ_mul, Nat.add_mod, Nat.mod_eq_of_lt (show r<d by omega)]
  have := Nat.mod_lt (k*r) (show 0<d by omega)
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem sw_ne (S : I) (j : ℕ) : swB S j ≠ [] := by
  unfold swB; split <;> simp

private theorem sw_chain (S : I) (j : ℕ) : (swB S j).IsChain (valRel2 A B) := by
  unfold swB
  split
  · next h => rw [if_neg (Nat.not_le.mpr (sw_bounds S h).2.1)]; simp [List.isChain_cons_cons,valRel2] <;> omega
  · split <;> simp [List.isChain_cons_cons,valRel2] <;> omega

private theorem sw_join (S : I) {j : ℕ} (hj : j<d) :
    ∀ x ∈ (swB S j).getLast?, ∀ y ∈ (swB S (if j+r<d then j+r else j+r-d)).head?,
      valRel2 A B x y := by
  by_cases h : j+r<d
  · rw [if_pos h]
    by_cases p : j ∈ swOn S
    · simp [swB, p, (sw_bounds S p).2.2, Nat.not_le.mpr h, valRel2] <;> omega
    · by_cases q : j+r ∈ swOn S <;> simp [swB,p,q,Nat.not_le.mpr h,valRel2] <;> omega
  · have p : j ∉ swOn S := fun hp => h (sw_bounds S hp).2.1
    have q : j+r-d ∉ swOn S := by intro hq; have := (sw_bounds S hq).1; omega
    simp [swB,h,p,q,le_of_not_gt h,valRel2] <;> omega

private theorem sw_prefix (S : I) (hd : 2*r<d) (k : ℕ) :
    (swP S (k+1)).IsChain (valRel2 A B) ∧ (swP S (k+1)).head? = (swB S 0).head? ∧
    (swP S (k+1)).getLast? = (swB S (swJ d r k)).getLast? := by
  induction k with
  | zero => simp [swP,swJ,sw_chain]
  | succ k ih =>
    have hn : swP S (k+1) ≠ [] := by
      intro h
      have e := ih.2.1
      rw [h] at e
      exact sw_ne S 0 (List.head?_eq_none_iff.mp e.symm)
    have eq : swP S (k+1+1) = swP S (k+1) ++ swB S (swJ d r (k+1)) := by
      simp only [swP,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [eq,List.head?_append_of_ne_nil _ hn,List.getLast?_append_of_ne_nil _ (sw_ne _ _)]
    refine ⟨List.IsChain.append ih.1 (sw_chain _ _) ?_, ih.2.1,rfl⟩
    rw [ih.2.2, sw_step hd]
    exact sw_join S (Nat.mod_lt _ (by omega))

private theorem sw_cycle (S : I) (hd : 2*r<d) :
    (swL S).IsChain (valRel2 A B) ∧ ∀ x ∈ (swL S).getLast?, ∀ y ∈ (swL S).head?, valRel2 A B x y := by
  have h := sw_prefix S hd (d-1)
  have e := sw_step hd (d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h e
  unfold swL
  rw [h.2.2,h.2.1,show swB S 0 = swB S (swJ d r d) by simp [swJ,Nat.mul_mod],e]
  exact ⟨h.1,sw_join S (Nat.mod_lt _ (by omega))⟩

private theorem sw_index (hd : 2*r<d) (hc : Nat.Coprime r d) {j : ℕ} (hj : j<d) :
    ∃ k<d, swJ d r k = j := by
  have h := mem_range.mpr hj
  rw [← image_affine (by omega : 0<d) hc 0] at h
  simpa [swJ] using h

private theorem sw_mem (S : I) (j v : ℕ) : v ∈ swB S j ↔
    (∃ c ∈ [B,0,A,A+B,A+2*B,2*A+2*B,2*A+B], v=c+j) ∨
    (d≤j+r ∧ ∃ c ∈ [3*A+B,3*A,2*A,r], v=c+j) := by
  unfold swB
  split <;> split <;> simp_all <;> omega

private theorem sw_cover (S : I) (hd : 2*r<d) (hc : Nat.Coprime r d) (v : ℕ) :
    v ∈ swL S ↔ v<N := by
  constructor
  · intro h
    obtain ⟨k,_,hv⟩ := List.mem_flatMap.mp h
    have hj : swJ d r k < d := Nat.mod_lt _ (by omega)
    rcases (sw_mem S _ _).mp hv with ⟨c,hc',e⟩ | ⟨_,c,hc',e⟩ <;> simp at hc' <;> omega
  intro hv
  have add (j : ℕ) (hj : j<d) (hm : v ∈ swB S j) : v ∈ swL S := by
    obtain ⟨k,hk,rfl⟩ := sw_index hd hc hj
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,hm⟩
  by_contra h
  have main (c : ℕ) (hm : c ∈ [B,0,A,A+B,A+2*B,2*A+2*B,2*A+B]) : v<c ∨ c+d≤v := by
    by_contra hh
    exact h (add (v-c) (by omega) ((sw_mem S _ _).mpr (.inl ⟨c,hm,by omega⟩)))
  have extra (c : ℕ) (hm : c ∈ [3*A+B,3*A,2*A,r]) : v+r<c+d ∨ c+d≤v := by
    by_contra hh
    exact h (add (v-c) (by omega) ((sw_mem S _ _).mpr (.inr ⟨by omega,c,hm,by omega⟩)))
  have := main 0 (by simp)
  have := extra r (by simp)
  have := main A (by simp)
  have := main B (by simp)
  have := extra (2*A) (by simp)
  have := main (A+B) (by simp)
  have := extra (3*A) (by simp)
  have := main (2*A+B) (by simp)
  have := main (A+2*B) (by simp)
  have := extra (3*A+B) (by simp)
  have := main (2*A+2*B) (by simp)
  omega

private theorem sw_lenB (S : I) (j : ℕ) : (swB S j).length = 7 + if d≤j+r then 4 else 0 := by
  unfold swB; split <;> split <;> rfl

private theorem sw_len (S : I) (hd : 2*r<d) (hc : Nat.Coprime r d) : (swL S).length = N := by
  have hf : (range d).filter (fun j => d≤j+r) = Ico (d-r) d := by
    ext j; simp; omega
  unfold swL swP
  rw [List.length_flatMap, list_sum_range]
  simp only [Function.comp_apply,sw_lenB,swJ]
  have e := sum_affine (by omega : 0<d) hc 0 (fun j => 7 + if d≤j+r then 4 else 0)
  simp only [Nat.add_zero] at e
  rw [e, sum_add_distrib, ← sum_filter,hf]
  simp [Nat.card_Ico]; omega

private theorem sw_pair (S : I) (hd : 2*r<d) (hc : Nat.Coprime r d) {j u v : ℕ}
    (hj : j<d) (h : [u,v] <:+: swB S j) : [u,v] <:+: swL S := by
  obtain ⟨k,hk,rfl⟩ := sw_index hd hc hj
  obtain ⟨l,t,he⟩ := List.append_of_mem (List.mem_range.mpr hk)
  apply h.trans
  unfold swL swP
  rw [he,List.flatMap_append,List.flatMap_cons]
  exact ⟨_,_,by rw [List.append_assoc]⟩

private theorem sw_lift {n u v : ℕ} {l : List (Fin n)} (h : [u,v] <:+: l.map Fin.val) :
    ∃ x y : Fin n, x.val=u ∧ y.val=v ∧ [x,y] <:+: l := by
  obtain ⟨p,t,h⟩ := h
  rw [List.append_assoc] at h
  obtain ⟨a,b,rfl,_,hb⟩ := List.map_eq_append_iff.mp h.symm
  obtain ⟨x,b',rfl,hx,ht⟩ := List.map_eq_cons_iff.mp hb
  obtain ⟨y,c,rfl,hy,_⟩ := List.map_eq_cons_iff.mp ht
  exact ⟨x,y,hx,hy,a,c,by simp⟩

def swMarks (S : I) (E : Finset (Sym2 (Fin N))) :=
  ∀ u v : ℕ, [u,v] <:+: swL S → ∃ x y : Fin N, x.val=u ∧ y.val=v ∧ s(x,y) ∈ E

variable (hr : 0 < r) (hd : 2*r < d) (hc : Nat.Coprime r d)
include hd hc in
private theorem sw_exists (S : I) : ∃ E : T2Tours d r, swMarks S E.val := by
  have hl := sw_len S hd hc
  have hb : ∀ v ∈ swL S, v < N := fun v => (sw_cover S hd hc v).mp
  have hn := nodup_of_length_surj hl (fun v => (sw_cover S hd hc v).mpr)
  have hne : swL S ≠ [] := by intro h; rw [h,List.length_nil] at hl; omega
  set l : List (Fin N) := (swL S).pmap (fun v hv => (⟨v,hv⟩ : Fin N)) hb with el
  have hlen : l.length = N := by rw [el,List.length_pmap,hl]
  have he : l ≠ [] := by intro h; rw [h,List.length_nil] at hlen; omega
  have hch : l.IsChain (piGraph A B N).Adj :=
    chain_pmap_fin_gen2 (by omega) (by omega) (sw_cycle S hd).1 hb
  have hv := (sw_cycle S hd).2 _ (List.getLast?_eq_some_getLast hne) _ (List.head?_eq_some_head hne)
  have hcl : (piGraph A B N).Adj (l.getLast he) (l.head he) := by
    refine adj_of_valRel2_gen ?_ ?_ <;>
      rw [getLast_pmap_fin_val_gen (swL S) hb hne he,head_pmap_fin_val_gen (swL S) hb hne he]
    · exact hv
    · unfold valRel2 at hv; omega
  refine ⟨⟨_,isTour_of_listCycle he hch hcl (nodup_pmap_fin_gen hn hb) hlen (by omega)⟩,?_⟩
  intro u v hp
  have em : l.map Fin.val = swL S := by simp [el,List.map_pmap]
  rw [← em] at hp
  obtain ⟨x,y,hx,hy,hxy⟩ := sw_lift hp
  exact ⟨x,y,hx,hy,mem_cycleEdges_of_chain he hch hcl (.inl hxy)⟩

noncomputable def swTour (hd : 2*r<d) (hc : Nat.Coprime r d) (S : I) : T2Tours d r :=
  Classical.choose (sw_exists hd hc S)

private theorem sw_three (E : T2Tours d r) (c x y z : Fin N)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : s(c,x) ∈ E.val) (hb : s(c,y) ∈ E.val) (hz : s(c,z) ∈ E.val) : False := by
  have eq : ({s(c,x),s(c,y)} : Finset _) = E.val.filter (fun e => c ∈ e) := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ha,hb]
    · have deg := degEqTwo_of_tour E.property c
      unfold degIn at deg
      have ne : s(c,x) ≠ s(c,y) := by simp; grind
      rw [deg,Finset.card_pair ne]
  have p : s(c,z) ∈ E.val.filter (fun e => c ∈ e) := by simp [hz]
  rw [← eq] at p
  simp at p
  grind

include hd hc in
private theorem sw_sep {S U : I} {s : ℕ} (hs : s ∈ S.val) (ht : s ∉ U.val) :
    swTour hd hc S ≠ swTour hd hc U := by
  let j := s+r
  have hp : j ∈ swOn S := (sw_on S s).mpr hs
  have hq : j ∉ swOn U := mt (sw_on U s).mp ht
  have hj : j < d := by have := (sw_bounds S hp).2.1; omega
  have hS : swMarks S (swTour hd hc S).val := Classical.choose_spec (sw_exists hd hc S)
  have hU : swMarks U (swTour hd hc U).val := Classical.choose_spec (sw_exists hd hc U)
  obtain ⟨c,x,hc',hx,ha⟩ := hS (A+B+j) (B+j) (sw_pair S hd hc hj (by
    unfold swB; rw [if_pos hp]; exact ⟨[A+2*B+j,2*A+2*B+j,2*A+B+j],j::(A+j)::(if d≤j+r then [3*A+B+j,3*A+j,2*A+j,r+j] else []),rfl⟩))
  obtain ⟨y,c',hy,he,hb⟩ := hU (A+j) (A+B+j) (sw_pair U hd hc hj (by
    unfold swB; rw [if_neg hq]; exact ⟨[B+j,j],(A+2*B+j)::(2*A+2*B+j)::(2*A+B+j)::(if d≤j+r then [3*A+B+j,3*A+j,2*A+j,r+j] else []),rfl⟩))
  obtain ⟨c'',z,hf,hz,hg⟩ := hU (A+B+j) (A+2*B+j) (sw_pair U hd hc hj (by
    unfold swB; rw [if_neg hq]; exact ⟨[B+j,j,A+j],(2*A+2*B+j)::(2*A+B+j)::(if d≤j+r then [3*A+B+j,3*A+j,2*A+j,r+j] else []),rfl⟩))
  have e : c' = c := Fin.ext (he.trans hc'.symm)
  have f : c'' = c := Fin.ext (hf.trans hc'.symm)
  intro h
  rw [h] at ha
  rw [e,Sym2.eq_swap] at hb
  rw [f] at hg
  exact sw_three _ c x y z (by omega) (by omega) (by omega) ha hb hg

include hd hc in
theorem sw_injective : Function.Injective (swTour hd hc) := by
  intro S U h
  apply Subtype.ext
  ext s
  exact ⟨fun hs => by_contra fun ht => sw_sep hd hc hs ht h,
    fun ht => by_contra fun hs => sw_sep hd hc ht hs h.symm⟩

include hr hd hc in
theorem tour_count_k1_ge : (indepSets (d-2*r) r).card ≤ (T2Tours d r).ncard := by
  classical
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (sw_injective hd hc)

end Leaper
