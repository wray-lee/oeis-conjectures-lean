import Proofs.Conj3V_Ghost
import Proofs.Conj3V_Count
import Proofs.Conj3UK_G12
import Mathlib.Data.Set.Card

namespace Leaper
open Finset SimpleGraph
variable {d r : ℕ} {F : Finset (Sym2 (Fin (7*d+4*r)))} {K : ℕ → ℤ}

private theorem fullTwo {n : ℕ} {E : Finset (Sym2 (Fin n))} {S : Finset (Fin n)}
    {u a b : Fin n} (deg : degIn E u = 2) (ha : inE E u a) (hb : inE E u b)
    (ne : a ≠ b) (ma : a ∈ S) (mb : b ∈ S) : ∀ v, s(u,v) ∈ E → v ∈ S := by
  have eq : ({s(u,a),s(u,b)} : Finset _) = E.filter (fun e => u ∈ e) := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, inE] at ha hb ⊢
      exact ⟨ha,hb⟩
    · unfold degIn at deg
      rw [deg]
      have hn : s(u,a) ≠ s(u,b) := by simp; grind
      rw [Finset.card_pair hn]
  intro v hv
  have p : s(u,v) ∈ E.filter (fun e => u ∈ e) := by simp [hv]
  rw [← eq] at p
  simp at p
  grind

private theorem noSquare {n a b x : ℕ} {E : Finset (Sym2 (Fin n))}
    (t : IsTour (piGraph a b n) E) (ha : 0 < a) (hab : a < b) (hx : 0 < x)
    (hn : x+a+b < n) (p : indA E a x = 1) (q : indB E b x = 1)
    (u : indA E a (x+b) = 1) (v : indB E b (x+a) = 1) : False := by
  let i : Fin n := ⟨x, by omega⟩
  let j : Fin n := ⟨x+a, by omega⟩
  let k : Fin n := ⟨x+b, by omega⟩
  let l : Fin n := ⟨x+a+b, hn⟩
  have ij : inE E i j := (indA_eq_one_iff (by omega)).mp p
  have ik : inE E i k := (indB_eq_one_iff (by omega)).mp q
  have jl : inE E j l := (indB_eq_one_iff hn).mp v
  have kl : inE E k l := by
    have w := (indA_eq_one_iff (E := E) (i := x+b) (a := a) (by omega)).mp u
    unfold inE
    convert w using 2
    all_goals first | rfl | exact Fin.ext (by dsimp [l]; omega)
  let S : Finset (Fin n) := {i,j,k,l}
  apply not_closed_of_tour t (S := S) ⟨i, by simp [S]⟩
  · refine ⟨⟨0,by omega⟩,?_⟩
    simp only [S,mem_insert,mem_singleton,Fin.ext_iff,i,j,k,l]; omega
  have jk : j ≠ k := by intro eq; have p' : x+a = x+b := congrArg Fin.val eq; omega
  have il : i ≠ l := by intro eq; have p' : x = x+a+b := congrArg Fin.val eq; omega
  intro z hz
  simp only [S,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact fullTwo (degEqTwo_of_tour t _) ij ik jk (by simp [S]) (by simp [S])
  · exact fullTwo (degEqTwo_of_tour t _) (inE_comm.mp ij) jl il (by simp [S]) (by simp [S])
  · exact fullTwo (degEqTwo_of_tour t _) (inE_comm.mp ik) kl il (by simp [S]) (by simp [S])
  · exact fullTwo (degEqTwo_of_tour t _) (inE_comm.mp jl) (inE_comm.mp kl) jk (by simp [S]) (by simp [S])

def T2Word (d r : ℕ) (K : ℕ → ℤ) (j : Fin (d-r)) : ℕ :=
  if K (d+r+j.val) = 1 then 1 else if K (2*d+2*r+j.val) = 1 then 2 else 0

-- j 是 A 的坐标，B 的坐标为 j-r；两端缺失的字母由 clean 补零。
def T2Paired (d r : ℕ) (K : ℕ → ℤ) := ∀ j < d, K (d+r+j) = K (2*d+r+j)

set_option maxHeartbeats 1000000 in
theorem tour_paired (hr : 0 < r) (hd : 2*r < d)
    (t : IsTour (piGraph (d+r) (2*d+r) (7*d+4*r)) F)
    (h : IsK1Bits d r F K) (c : T2Clean d r K) : T2Paired d r K := by
  intro j hj
  have A : K (d+r+j) = 0 ∨ K (d+r+j) = 1 := by
    by_cases e : j < d-r
    · exact (c.2 j e).1
    · exact .inl (c.1 _ (by omega) (by omega) (by omega))
  have B : K (2*d+r+j) = 0 ∨ K (2*d+r+j) = 1 := by
    by_cases e : j < r
    · exact .inl (c.1 _ (by omega) (by omega) (by omega))
    · rw [show 2*d+r+j = 2*d+2*r+(j-r) by omega]
      exact (c.2 _ (by omega)).2.1
  by_contra ne
  by_cases e : K (d+r+j) = 1
  · have z : K (2*d+r+j) = 0 := by omega
    have m : j < d-r := by
      by_contra f
      have := c.1 (d+r+j) (by omega) (by omega) (by omega)
      omega
    let x := d+r+j+(2*d+r)
    have zx := c.1 x (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
    have za := c.1 (x+(d+r)) (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
    have zb := c.1 (x+(2*d+r)) (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
    apply noSquare (x := x) t (by omega) (by omega) (by unfold x; omega) (by unfold x; omega)
    · have p := (h x (by unfold x; omega)).1
      rw [lagZ,if_pos (by unfold x; omega),show x-(2*d+r) = d+r+j by unfold x; omega,e,zx] at p
      unfold k1xE at p; unfold x at *; split_ifs at p <;> omega
    · have p := (h x (by unfold x; omega)).2
      rw [lagZ,if_pos (by unfold x; omega),show x-(d+r) = 2*d+r+j by unfold x; omega,z,zx] at p
      unfold k1yE at p; unfold x at *; split_ifs at p <;> omega
    · have p := (h (x+(2*d+r)) (by unfold x; omega)).1
      rw [lagZ,if_pos (by omega),Nat.add_sub_cancel,zx,zb] at p
      unfold k1xE at p; unfold x at *; split_ifs at p <;> omega
    · have p := (h (x+(d+r)) (by unfold x; omega)).2
      rw [lagZ,if_pos (by omega),Nat.add_sub_cancel,zx,za] at p
      unfold k1yE at p; unfold x at *; split_ifs at p <;> omega
  · have z : K (d+r+j) = 0 := by omega
    have o : K (2*d+r+j) = 1 := by omega
    have jr : r ≤ j := by
      by_contra f
      have := c.1 (2*d+r+j) (by omega) (by omega) (by omega)
      omega
    have w := c.1 j (by omega) (by omega) (by omega)
    apply noSquare (x := j) t (by omega) (by omega) (by omega) (by omega)
    · have p := (h j (by omega)).1
      rw [lagZ,if_neg (by omega),w] at p
      unfold k1xE at p; split_ifs at p <;> omega
    · have p := (h j (by omega)).2
      rw [lagZ,if_neg (by omega),w] at p
      unfold k1yE at p; split_ifs at p <;> omega
    · rw [Nat.add_comm j]
      have p := (h (2*d+r+j) (by omega)).1
      rw [lagZ,if_pos (by omega),Nat.add_sub_cancel_left,w,o] at p
      unfold k1xE at p; split_ifs at p <;> omega
    · rw [Nat.add_comm j]
      have p := (h (d+r+j) (by omega)).2
      rw [lagZ,if_pos (by omega),Nat.add_sub_cancel_left,w,z] at p
      unfold k1yE at p; split_ifs at p <;> omega

def T2Starts (d r : ℕ) (K : ℕ → ℤ) :=
  (range (d-r)).filter fun s => K (2*d+2*r+s) = 1

theorem T2Starts_mem (c : T2Clean d r K) (p : T2Paired d r K) :
    T2Starts d r K ∈ indepSets (d-2*r) r := by
  have aux (s : ℕ) (hs : s ∈ T2Starts d r K) : s+r < d-r ∧ K (d+r+(s+r)) = 1 := by
    simp only [T2Starts,mem_filter,mem_range] at hs
    have eq := p (s+r) (by omega)
    rw [show 2*d+r+(s+r) = 2*d+2*r+s by omega,hs.2] at eq
    refine ⟨?_,eq⟩
    by_contra hn
    have := c.1 (d+r+(s+r)) (by omega) (by omega) (by omega)
    omega
  apply mem_indepSets.mpr
  constructor
  · intro s hs; have := (aux s hs).1; omega
  · intro s hs h'
    obtain ⟨q,e⟩ := aux s hs
    exact (c.2 _ q).2.2 ⟨e,(mem_filter.mp h').2⟩

private theorem recover {G : Finset (Sym2 (Fin (7*d+4*r)))} {J : ℕ → ℤ}
    (t : IsTour (piGraph (d+r) (2*d+r) (7*d+4*r)) F)
    (u : IsTour (piGraph (d+r) (2*d+r) (7*d+4*r)) G)
    (h : IsK1Bits d r F K) (c : T2Clean d r K) (p : T2Paired d r K)
    (g : IsK1Bits d r G J) (b : T2Clean d r J) (q : T2Paired d r J)
    (eq : T2Starts d r K = T2Starts d r J) : F = G := by
  have right (v : ℕ) (lo : 2*d ≤ v) (hi : v < 7*d+4*r) : K v = J v := by
    by_cases e : v < 2*d+2*r ∨ 3*d+r ≤ v
    · exact (c.1 v hi (.inr lo) e).trans (b.1 v hi (.inr lo) e).symm
    let s := v-(2*d+2*r)
    have hs : s < d-r := by unfold s; omega
    have m : s ∈ T2Starts d r K ↔ s ∈ T2Starts d r J := by rw [eq]
    simp only [T2Starts,mem_filter,mem_range,hs,true_and] at m
    have a1 := (c.2 s hs).2.1
    have a2 := (b.2 s hs).2.1
    rw [← show 2*d+2*r+s = v by unfold s; omega]
    omega
  have same (v : ℕ) (hi : v < 7*d+4*r) : K v = J v := by
    by_cases lo : 2*d ≤ v
    · exact right _ lo hi
    by_cases e : v < d+r
    · rw [c.1 v hi (by omega) (by omega),b.1 v hi (by omega) (by omega)]
    let j := v-(d+r)
    have hj : j < d := by unfold j; omega
    rw [← show d+r+j = v by unfold j; omega,p j hj,q j hj]
    exact right _ (by omega) (by omega)
  have ind (v : ℕ) : indA F (d+r) v = indA G (d+r) v ∧ indB F (2*d+r) v = indB G (2*d+r) v := by
    by_cases hi : v < 7*d+4*r
    · have lag (a : ℕ) : lagZ K a v = lagZ J a v := by
        unfold lagZ; rw [same (v-a) (by omega)]
      have x := h v hi
      rw [same v hi,lag,lag] at x
      have y := g v hi
      omega
    · simp [indA,indB,show ¬v+(d+r) < 7*d+4*r by omega,show ¬v+(2*d+r) < 7*d+4*r by omega]
  exact Finset.Subset.antisymm
    (ksub_of_ind (tour_subset_edgeFinset t) (fun v => (ind v).1) (fun v => (ind v).2))
    (ksub_of_ind (tour_subset_edgeFinset u) (fun v => (ind v).1.symm) (fun v => (ind v).2.symm))

abbrev T2Tours (d r : ℕ) := {E : Finset (Sym2 (Fin (7*d+4*r))) |
  IsTour (piGraph (d+r) (2*d+r) (7*d+4*r)) E}

variable (hr : 0 < r) (hd : 2*r < d) (hc : Nat.Coprime r d)

noncomputable def tourStarts (E : ↥(T2Tours d r)) : ↥(indepSets (d-2*r) r) :=
  let h := tour_clean hr hd hc E.property
  ⟨T2Starts d r h.choose,T2Starts_mem h.choose_spec.2
    (tour_paired hr hd E.property h.choose_spec.1 h.choose_spec.2)⟩

include hr hd hc in
theorem tourStarts_injective : Function.Injective (tourStarts hr hd hc) := by
  intro E G eq
  have x := (tour_clean hr hd hc E.property).choose_spec
  have y := (tour_clean hr hd hc G.property).choose_spec
  exact Subtype.ext (recover E.property G.property x.1 x.2 (tour_paired hr hd E.property x.1 x.2)
    y.1 y.2 (tour_paired hr hd G.property y.1 y.2) (congrArg Subtype.val eq))

include hr hd hc in
theorem tour_count_k1_le : (T2Tours d r).ncard ≤ (indepSets (d-2*r) r).card := by
  classical
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (tourStarts_injective hr hd hc)

end Leaper
