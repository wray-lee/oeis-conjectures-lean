import Proofs.Leaper_Bridge

namespace Leaper.LowRing
open Finset SimpleGraph
variable {a b n : ℕ} {u v : Fin n} {x y : Fin (a+b)}
  {E : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}

def R (x : Fin (a+b)) : Fin (a+b) :=
  ⟨(x.val+a) % (a+b), Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def P (x : Fin (a+b)) : Fin (a+b) :=
  ⟨(x.val+b) % (a+b), Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem R_cases (x : Fin (a+b)) : (R x).val = x.val+a ∨ (R x).val+b = x.val := by
  unfold R
  by_cases h : x.val+a < a+b
  · exact .inl (Nat.mod_eq_of_lt h)
  · right
    dsimp
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem P_cases (x : Fin (a+b)) : (P x).val = x.val+b ∨ (P x).val+a = x.val := by
  unfold P
  by_cases h : x.val+b < a+b
  · exact .inl (Nat.mod_eq_of_lt h)
  · right
    dsimp
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

@[simp] theorem RP (x : Fin (a+b)) : R (P x) = x := by
  have := R_cases (P x)
  have := P_cases x
  apply Fin.ext; omega

@[simp] theorem PR (x : Fin (a+b)) : P (R x) = x := by
  have := P_cases (R x)
  have := R_cases x
  apply Fin.ext; omega

theorem R_ne_P (ha : 0 < a) (hb : a < b) (x : Fin (a+b)) : R x ≠ P x := by
  have := R_cases x
  have := P_cases x
  omega

theorem R_ne (ha : 0 < a) (hb : a < b) (x : Fin (a+b)) : R x ≠ x := by
  have := R_cases x
  omega

def W (n : ℕ) (x : Fin (a+b)) : Finset (Fin n) :=
  univ.filter fun v => v.val % (a+b) = x.val

theorem mem_W : v ∈ W n x ↔ v.val % (a+b) = x.val := by simp [W]

theorem mem_W_iff (hn : n < 2*(a+b)) : v ∈ W n x ↔ v.val = x.val ∨ v.val = x.val+(a+b) := by
  rw [mem_W]
  by_cases h : v.val < a+b
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem card_W (hl : a+b ≤ n) (hn : n < 2*(a+b)) (x : Fin (a+b)) :
    (W n x).card = if x.val < n-(a+b) then 2 else 1 := by
  let l : Fin n := ⟨x.val, by omega⟩
  split
  · rename_i h
    let t : Fin n := ⟨x.val+(a+b), by omega⟩
    have eq : W n x = {l,t} := by
      ext w
      simp [mem_W_iff hn, Fin.ext_iff, l, t]
    have ne : l ≠ t := by simp [l,t]; omega
    simp [eq,ne]
  · have eq : W n x = {l} := by
      ext w
      simp [mem_W_iff hn, Fin.ext_iff, l]; omega
    simp [eq]

noncomputable def B (n : ℕ) (x : Fin (a+b)) : Finset (Sym2 (Fin n)) := by
  classical
  exact (piGraph a b n).edgeFinset.filter fun e =>
    ∃ u ∈ W n x, ∃ v ∈ W n (R x), e = s(u,v)

noncomputable def c (E : Finset (Sym2 (Fin n))) (x : Fin (a+b)) := (E ∩ B n x).card

theorem mem_B : e ∈ B n x ↔ e ∈ (piGraph a b n).edgeFinset ∧
    ∃ u ∈ W n x, ∃ v ∈ W n (R x), e = s(u,v) := by
  classical
  exact mem_filter

theorem pair_B : s(u,v) ∈ B n x ↔ (piGraph a b n).Adj u v ∧
    ((u ∈ W n x ∧ v ∈ W n (R x)) ∨ (v ∈ W n x ∧ u ∈ W n (R x))) := by
  rw [mem_B, mem_edgeFinset, mem_edgeSet]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨p,hp,q,hq,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · rintro (⟨hu,hv⟩ | ⟨hv,hu⟩)
    · exact ⟨u,hu,v,hv,rfl⟩
    · exact ⟨v,hv,u,hu,Sym2.eq_swap⟩

theorem step_a (hu : u ∈ W n x) (h : u.val+a = v.val) : v ∈ W n (R x) := by
  rw [mem_W, ← h, ← Nat.mod_add_mod, mem_W.mp hu]
  rfl

theorem step_b (hu : u ∈ W n x) (h : u.val+b = v.val) : v ∈ W n (P x) := by
  rw [mem_W, ← h, ← Nat.mod_add_mod, mem_W.mp hu]
  rfl

theorem up_a (ha : 0 < a) (hu : u ∈ W n x) (h : u.val+a = v.val) : s(u,v) ∈ B n x :=
  pair_B.mpr ⟨piGraph_adj.mpr ⟨by omega,.inl h⟩,.inl ⟨hu,step_a hu h⟩⟩

theorem up_b (hb : 0 < b) (hu : u ∈ W n x) (h : u.val+b = v.val) : s(u,v) ∈ B n (P x) :=
  pair_B.mpr ⟨piGraph_adj.mpr ⟨by omega,.inr (.inr (.inl h))⟩,.inr ⟨step_b hu h,by simpa⟩⟩

theorem W_unique (hx : v ∈ W n x) (hy : v ∈ W n y) : x = y :=
  Fin.ext ((mem_W.mp hx).symm.trans (mem_W.mp hy))

theorem W_exists (hs : 0 < a+b) (v : Fin n) : ∃ x : Fin (a+b), v ∈ W n x :=
  ⟨⟨_,Nat.mod_lt v.val hs⟩,mem_W.mpr rfl⟩

theorem B_unique (ha : 0 < a) (hb : a < b) (hx : e ∈ B n x) (hy : e ∈ B n y) : x = y := by
  obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_B.mp hx
  rcases (pair_B.mp hy).2 with ⟨h,_⟩ | ⟨h,k⟩
  · exact W_unique hu h
  · have he := W_unique hv h
    subst y
    have hh := congrArg P (W_unique hu k)
    simp only [PR] at hh
    exact (R_ne_P ha hb x hh.symm).elim

theorem B_partition (ha : 0 < a) (hb : a < b) (he : e ∈ (piGraph a b n).edgeFinset) :
    ∃! x : Fin (a+b), e ∈ B n x := by
  suffices ∃ x : Fin (a+b), e ∈ B n x by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,hz,fun _ h => B_unique ha hb h hz⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨x,hx⟩ := W_exists (a := a) (b := b) (by omega) u
    obtain ⟨y,hy⟩ := W_exists (a := a) (b := b) (by omega) v
    rw [mem_edgeFinset, mem_edgeSet, piGraph_adj] at he
    rcases he.2 with h|h|h|h
    · exact ⟨_,up_a ha hx h⟩
    · rw [Sym2.eq_swap]; exact ⟨_,up_a ha hy h⟩
    · exact ⟨_,up_b (by omega) hx h⟩
    · rw [Sym2.eq_swap]; exact ⟨_,up_b (by omega) hy h⟩

theorem card_B (hn : n < 2*(a+b)) (x : Fin (a+b)) : (B n x).card ≤ 3 := by
  by_cases h : n = 0
  · subst n
    have hz : B 0 x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨_,u,_⟩ := mem_B.mp he
      exact Fin.elim0 u
    simp [hz]
  let f : ℕ → Fin n := fun i => ⟨i%n,Nat.mod_lt _ (by omega)⟩
  have hf (w : Fin n) (i : ℕ) (hi : w.val = i) : w = f i := by
    subst i; exact Fin.ext (Nat.mod_eq_of_lt w.isLt).symm
  let l := x.val
  let r := (R x).val
  let d := a+b
  let cross := if l < r then s(f (l+d),f r) else s(f l,f (r+d))
  have sub : B n x ⊆ {s(f l,f r),s(f (l+d),f (r+d)),cross} := by
    intro e he
    obtain ⟨had,u,hu,v,hv,rfl⟩ := mem_B.mp he
    rw [mem_edgeFinset,mem_edgeSet,piGraph_adj] at had
    simp only [mem_insert,mem_singleton]
    have hr := R_cases x
    rcases (mem_W_iff hn).mp hu with h1|h1 <;> rcases (mem_W_iff hn).mp hv with h2|h2
    · exact .inl (congrArg₂ Sym2.mk (hf u _ h1) (hf v _ h2))
    · right; right
      have lt : ¬ l < r := by unfold l r; omega
      unfold cross; rw [if_neg lt,hf u _ h1,hf v _ h2]
    · right; right
      by_cases lt : l < r
      · unfold cross; rw [if_pos lt,hf u _ h1,hf v _ h2]
      · have eq : l = r := by unfold l r at *; omega
        unfold cross; rw [if_neg lt,hf u _ h1,hf v _ h2,Sym2.eq_swap]
        change s(f r,f (l+d)) = s(f l,f (r+d))
        rw [eq]
    · exact .inr (.inl (congrArg₂ Sym2.mk (hf u _ h1) (hf v _ h2)))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))

theorem c_le (hn : n < 2*(a+b)) (E : Finset (Sym2 (Fin n))) (x : Fin (a+b)) : c E x ≤ 3 :=
  (card_le_card inter_subset_right).trans (card_B hn x)

theorem saturated (hn : n < 2*(a+b)) (h : c E x = 3) : B n x ⊆ E := by
  have eq : E ∩ B n x = B n x := eq_of_subset_of_card_le inter_subset_right
    ((card_B hn x).trans (le_of_eq h.symm))
  exact eq ▸ (inter_subset_left : E ∩ B n x ⊆ E)

theorem occupied {f : Sym2 (Fin n)} (h : c E x = 1) (he : e ∈ E) (hb : e ∈ B n x)
    (hf : f ∈ E) (hg : f ∈ B n x) : e = f := by
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have i := mem_inter.mpr ⟨he,hb⟩
  have j := mem_inter.mpr ⟨hf,hg⟩
  rw [hz,mem_singleton] at i j
  exact i.trans j.symm

theorem incident (ha : 0 < a) (hb : a < b) (he : e ∈ (piGraph a b n).edgeFinset)
    (hv : v ∈ W n x) (h : v ∈ e) : e ∈ B n (P x) ∨ e ∈ B n x := by
  obtain ⟨y,hy,_⟩ := B_partition ha hb he
  obtain ⟨_,p,hp,q,hq,rfl⟩ := mem_B.mp hy
  rcases Sym2.mem_iff.mp h with rfl|rfl
  · rw [W_unique hv hp]; exact .inr hy
  · rw [W_unique hv hq,PR]; exact .inl hy

private theorem incidence (ha : 0 < a) (hb : a < b) (he : e ∈ (piGraph a b n).edgeFinset)
    (x : Fin (a+b)) :
    (if e ∈ B n (P x) then 1 else 0) + (if e ∈ B n x then 1 else 0) =
    ∑ v ∈ W n x, if v ∈ e then 1 else 0 := by
  obtain ⟨y,hy,uniq⟩ := B_partition ha hb he
  have iffB (z : Fin (a+b)) : e ∈ B n z ↔ z = y := ⟨uniq z,fun h => h.symm ▸ hy⟩
  have iffP : P x = y ↔ x = R y := by
    constructor
    · intro h; rw [← h,RP]
    · intro h; rw [h,PR]
  simp only [iffB,iffP]
  rw [← sum_filter]
  obtain ⟨_,p,hp,q,hq,rfl⟩ := mem_B.mp hy
  by_cases h : x = R y
  · have h' : x ≠ y := h.symm ▸ R_ne ha hb y
    have eq : (W n x).filter (fun v => v ∈ s(p,q)) = {q} := by
      ext w
      rw [mem_filter,Sym2.mem_iff,mem_singleton]
      constructor
      · rintro ⟨hw,rfl|rfl⟩
        · exact (h' (W_unique hw hp)).elim
        · rfl
      · rintro rfl; exact ⟨h.symm ▸ hq,.inr rfl⟩
    rw [if_pos h,if_neg h',eq]; simp
  · by_cases k : x = y
    · have eq : (W n x).filter (fun v => v ∈ s(p,q)) = {p} := by
        ext w
        rw [mem_filter,Sym2.mem_iff,mem_singleton]
        constructor
        · rintro ⟨hw,rfl|rfl⟩
          · rfl
          · exact (h (W_unique hw hq)).elim
        · rintro rfl; exact ⟨k.symm ▸ hp,.inl rfl⟩
      rw [if_neg h,if_pos k,eq]; simp
    · have eq : (W n x).filter (fun v => v ∈ s(p,q)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        rw [mem_filter,Sym2.mem_iff] at hw
        rcases hw with ⟨hw,rfl|rfl⟩
        · exact k (W_unique hw hp)
        · exact h (W_unique hw hq)
      rw [if_neg h,if_neg k,eq]; simp

theorem degree_sum (ha : 0 < a) (hb : a < b) (ht : IsTour (piGraph a b n) E)
    (x : Fin (a+b)) : c E (P x) + c E x = 2 * (W n x).card := by
  have count (z : Fin (a+b)) : c E z = ∑ e ∈ E, if e ∈ B n z then 1 else 0 := by
    rw [← sum_filter]
    simp [c,filter_mem_eq_inter]
  rw [count,count,← sum_add_distrib]
  calc
    _ = ∑ e ∈ E, ∑ v ∈ W n x, if v ∈ e then 1 else 0 :=
      sum_congr rfl fun _ he => incidence ha hb (tour_subset_edgeFinset ht he) x
    _ = ∑ _v ∈ W n x, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]
      simpa [degIn] using degEqTwo_of_tour ht v
    _ = _ := by simp [Nat.mul_comm]

#print axioms B_partition
#print axioms card_B
#print axioms degree_sum
#print axioms saturated
#print axioms occupied
end Leaper.LowRing
