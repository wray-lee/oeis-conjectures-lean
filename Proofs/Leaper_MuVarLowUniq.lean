import Proofs.Leaper_MuVarLowRing

namespace Leaper
open Finset SimpleGraph LowRing
namespace LowUniq
variable {a b n : ℕ} {E F : Finset (Sym2 (Fin n))}

-- 圈的连通性直接给出沿非空边组的不变量传播，无需另证互素轨道公式。
theorem spread (ha : 0 < a) (hb : a < b) (hl : a+b ≤ n) (hn : n < 2*(a+b))
    (ht : IsTour (piGraph a b n) E) (Q : Fin (a+b) → Prop)
    (step : ∀ x, c E x ≠ 0 → (Q x ↔ Q (R x))) {z : Fin (a+b)} (hz : Q z)
    (y : Fin (a+b)) : Q y := by
  classical
  by_contra hy
  let S := univ.filter fun v : Fin n => ∃ x : Fin (a+b), v ∈ W n x ∧ Q x
  have mem (v : Fin n) (x : Fin (a+b)) (hv : v ∈ W n x) : v ∈ S ↔ Q x := by
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w,hw,hq⟩
      rwa [← W_unique hw hv]
    · exact fun h => ⟨x,hv,h⟩
  have base (x : Fin (a+b)) : (⟨x.val,by omega⟩ : Fin n) ∈ W n x :=
    (mem_W_iff hn).mpr (.inl rfl)
  apply not_closed_of_tour ht (S := S) ⟨_,(mem _ z (base z)).mpr hz⟩
    ⟨_,fun h => hy ((mem _ y (base y)).mp h)⟩
  intro u hu v he
  obtain ⟨x,hx,_⟩ := B_partition ha hb (tour_subset_edgeFinset ht he)
  have pos : 0 < c E x := card_pos.mpr ⟨_,mem_inter.mpr ⟨he,hx⟩⟩
  rcases (pair_B.mp hx).2 with ⟨h,k⟩ | ⟨h,k⟩
  · exact (mem _ _ k).mpr ((step x pos.ne').mp ((mem _ _ h).mp hu))
  · exact (mem _ _ h).mpr ((step x pos.ne').mpr ((mem _ _ k).mp hu))

theorem zero_unique (ha : 0 < a) (hb : a < b) (hl : a+b ≤ n) (hn : n < 2*(a+b))
    (ht : IsTour (piGraph a b n) E) {z y : Fin (a+b)} (hz : c E z = 0)
    (hy : c E y = 0) : y = z := by
  let Q := fun x : Fin (a+b) => ∀ T : Fin (a+b) → Prop, T (R z) →
    (∀ w, c E w ≠ 0 → T w → T (R w)) → T x
  have seed : Q (R z) := fun _ h _ => h
  have fwd (x) (h : c E x ≠ 0) (q : Q x) : Q (R x) :=
    fun T t s => s x h (q T t s)
  have back (x) (h : c E x ≠ 0) (q : Q (R x)) : Q x := by
    have k := q (fun w => Q w ∧ (c E (P w) ≠ 0 → Q (P w)))
      ⟨seed,by simp [hz]⟩ (fun w hw t => ⟨fwd w hw t.1, by simpa using fun _ : c E w ≠ 0 => t.1⟩)
    simpa using k.2 (by simpa)
  have q := spread ha hb hl hn ht Q (fun x h => ⟨fwd x h,back x h⟩) seed (R y)
  by_contra ne
  refine q (fun w => P w ≠ y) (by simpa using Ne.symm ne) ?_ (PR y)
  intro w hw _
  rw [PR]
  exact fun eq => hw (eq ▸ hy)

theorem counts (ha : 2 ≤ a) (hb : a+2 ≤ b) (hl : a+b ≤ n) (hn : n < 2*(a+b))
    (ht : IsTour (piGraph a b n) E) (x : Fin (a+b)) : c E x = 1 ∨ c E x = 3 := by
  have pa : 0 < a := by omega
  have ab : a < b := by omega
  have ds (w : Fin (a+b)) := degree_sum pa ab ht w
  have pos (z : Fin (a+b)) : c E z ≠ 0 := by
    intro hz
    have single (w : Fin (a+b)) : n-(a+b) ≤ w.val ↔ w = z ∨ w = R z := by
      have d := ds w
      rw [card_W hl hn] at d
      have := c_le hn E w
      have := c_le hn E (P w)
      constructor
      · intro h
        rw [if_neg (by omega)] at d
        have ev := spread pa ab hl hn ht (fun t => c E t % 2 = 0)
          (by intro t _; have k := ds (R t); rw [PR] at k; omega) (z := z) (by omega) w
        rcases show c E w = 0 ∨ c E (P w) = 0 by omega with h0|h0
        · exact .inl (zero_unique pa ab hl hn ht hz h0)
        · exact .inr (by rw [← zero_unique pa ab hl hn ht hz h0, RP])
      · rintro (rfl|rfl)
        · split at d <;> omega
        · rw [PR] at d
          have := c_le hn E z
          split at d <;> omega
    have l := (single z).mpr (.inl rfl)
    have r := (single (R z)).mpr (.inr rfl)
    have := R_cases z
    have p := (single ⟨a+b-1,by omega⟩).mp (by dsimp; omega)
    have q := (single ⟨a+b-2,by omega⟩).mp (by dsimp; omega)
    simp only [Fin.ext_iff] at p q
    omega
  let z : Fin (a+b) := ⟨a+b-1,by omega⟩
  have seed : c E z = 1 := by
    have d := ds z
    rw [card_W hl hn, if_neg (by dsimp [z]; omega)] at d
    have := pos z
    have := pos (P z)
    omega
  apply spread pa ab hl hn ht (fun t => c E t = 1 ∨ c E t = 3) _ (z := z) (.inl seed) x
  intro t _
  have d := ds (R t)
  rw [PR] at d
  have := c_le hn E t
  have := c_le hn E (R t)
  omega

theorem same (ha : 2 ≤ a) (hb : a+2 ≤ b) (hl : a+b ≤ n) (hn : n < 2*(a+b))
    (ht : IsTour (piGraph a b n) E) (hf : IsTour (piGraph a b n) F)
    (x : Fin (a+b)) : c E x = c F x := by
  have pa : 0 < a := by omega
  have ab : a < b := by omega
  let z : Fin (a+b) := ⟨a+b-1,by omega⟩
  apply spread pa ab hl hn ht (fun t => c E t = c F t) _ (z := z) _ x
  swap
  · have d := degree_sum pa ab ht z
    have e := degree_sum pa ab hf z
    rw [card_W hl hn, if_neg (by dsimp [z]; omega)] at d e
    have := counts ha hb hl hn ht z
    have := counts ha hb hl hn hf z
    omega
  · intro t _
    have d := degree_sum pa ab ht (R t)
    have e := degree_sum pa ab hf (R t)
    rw [PR] at d e
    omega

theorem sweep (ha : 2 ≤ a) (hb : a+2 ≤ b) (hn : n < 2*(a+b))
    (ht : IsTour (piGraph a b n) E) (hf : IsTour (piGraph a b n) F)
    (i : ℕ) (hi : i < n) : indA E a i = indA F a i ∧ indB E b i = indB F b i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have pa : 0 < a := by omega
    have pb : 0 < b := by omega
    have d := sweep_four (p := a) (q := b) (by omega) pa pb (degEqTwo_of_tour ht)
      (tour_subset_edgeFinset ht) i hi
    have f := sweep_four (p := a) (q := b) (by omega) pa pb (degEqTwo_of_tour hf)
      (tour_subset_edgeFinset hf) i hi
    have pastA : (if a ≤ i then indA E a (i-a) else 0) =
        (if a ≤ i then indA F a (i-a) else 0) := by
      split
      · exact (ih _ (by omega) (by omega)).1
      · rfl
    have pastB : (if b ≤ i then indB E b (i-b) else 0) =
        (if b ≤ i then indB F b (i-b) else 0) := by
      split
      · exact (ih _ (by omega) (by omega)).2
      · rfl
    rw [← pastA, ← pastB] at f
    by_cases ib : i+b < n
    · have := indA_le_one (E := E) a i
      have := indA_le_one (E := F) a i
      have := indB_le_one (E := E) b i
      have := indB_le_one (E := F) b i
      by_cases ia : a ≤ i
      · have hl : a+b ≤ n := by omega
        let v : Fin n := ⟨i,hi⟩
        let u : Fin n := ⟨i+a,by omega⟩
        let w : Fin n := ⟨i+b,ib⟩
        obtain ⟨x,hx⟩ := W_exists (a := a) (b := b) (by omega) v
        have ba := up_a (v := u) pa hx rfl
        have bb := up_b (v := w) pb hx rfl
        have ma (G : Finset (Sym2 (Fin n))) : indA G a i = 1 ↔ s(v,u) ∈ G :=
          indA_eq_one_iff (by omega)
        have mb (G : Finset (Sym2 (Fin n))) : indB G b i = 1 ↔ s(v,w) ∈ G :=
          indB_eq_one_iff ib
        have eq := same ha hb hl hn ht hf
        rcases counts ha hb hl hn ht x with ca|ca
        · rcases counts ha hb hl hn ht (P x) with cb|cb
          · by_contra bad
            have down : ∃ t : Fin n, t.val < i ∧ s(t,v) ∈ E ∧ s(t,v) ∈ F := by
              have sum : indA E a i + indB E b i = 1 := by omega
              simp only [if_pos ia] at d pastA
              by_cases h : indA E a (i-a) = 1
              · have k := pastA.symm.trans h
                rw [indA_past_eq hi ia] at h k
                exact ⟨⟨i-a,by omega⟩,by dsimp; omega,by simpa [v] using h,by simpa [v] using k⟩
              · have l := indA_le_one (E := E) a (i-a)
                split at d
                · rename_i bi
                  simp only [if_pos bi] at pastB
                  have j : indB E b (i-b) = 1 := by omega
                  have k := pastB.symm.trans j
                  rw [indB_past_eq hi bi] at j k
                  exact ⟨⟨i-b,by omega⟩,by dsimp; omega,by simpa [v] using j,by simpa [v] using k⟩
                · omega
            obtain ⟨t,lt,te,tf⟩ := down
            rcases incident pa (by omega : a < b) (tour_subset_edgeFinset ht te) hx
                (by simp) with bt|bt
            · have ne : s(t,v) ≠ s(v,w) := by simp [Sym2.eq_iff,Fin.ext_iff,v,w]; omega
              have j : indB E b i ≠ 1 := fun h => ne (occupied cb te bt ((mb E).mp h) bb)
              have k : indB F b i ≠ 1 := fun h => ne (occupied ((eq _).symm.trans cb) tf bt ((mb F).mp h) bb)
              omega
            · have ne : s(t,v) ≠ s(v,u) := by simp [Sym2.eq_iff,Fin.ext_iff,v,u]; omega
              have j : indA E a i ≠ 1 := fun h => ne (occupied ca te bt ((ma E).mp h) ba)
              have k : indA F a i ≠ 1 := fun h => ne (occupied ((eq _).symm.trans ca) tf bt ((ma F).mp h) ba)
              omega
          · have := (mb E).mpr (saturated hn cb bb)
            have := (mb F).mpr (saturated hn ((eq _).symm.trans cb) bb)
            omega
        · have := (ma E).mpr (saturated hn ca ba)
          have := (ma F).mpr (saturated hn ((eq _).symm.trans ca) ba)
          omega
      · rw [if_neg ia, if_neg (by omega : ¬ b ≤ i)] at d f
        omega
    · have z (G : Finset (Sym2 (Fin n))) : indB G b i = 0 := by simp [indB,ib]
      rw [z] at d f
      rw [z,z]
      omega

end LowUniq
theorem conj2_unique_below (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (n : ℕ) (hn : n < 2 * (a + b)) (E₁ E₂ : Finset (Sym2 (Fin n)))
    (h₁ : IsTour (piGraph a b n) E₁) (h₂ : IsTour (piGraph a b n) E₂) : E₁ = E₂ := by
  have eq := LowUniq.sweep ha hab hn h₁ h₂
  have ma (u v : Fin n) (h : u.val+a = v.val) : s(u,v) ∈ E₁ ↔ s(u,v) ∈ E₂ := by
    have hv : u.val+a < n := by omega
    have ev : v = ⟨u.val+a,hv⟩ := Fin.ext h.symm
    rw [ev]
    exact (indA_eq_one_iff hv).symm.trans (by rw [(eq _ u.isLt).1]; exact indA_eq_one_iff hv)
  have mb (u v : Fin n) (h : u.val+b = v.val) : s(u,v) ∈ E₁ ↔ s(u,v) ∈ E₂ := by
    have hv : u.val+b < n := by omega
    have ev : v = ⟨u.val+b,hv⟩ := Fin.ext h.symm
    rw [ev]
    exact (indB_eq_one_iff hv).symm.trans (by rw [(eq _ u.isLt).2]; exact indB_eq_one_iff hv)
  ext e
  by_cases he : e ∈ (piGraph a b n).edgeFinset
  · obtain ⟨u,v,rfl,hadj⟩ := adj_of_mem_edgeFinset_piGraph he
    rcases (piGraph_adj.mp hadj).2 with h|h|h|h
    · exact ma u v h
    · rw [Sym2.eq_swap]; exact ma v u h
    · exact mb u v h
    · rw [Sym2.eq_swap]; exact mb v u h
  · exact iff_of_false (fun h => he (tour_subset_edgeFinset h₁ h))
      (fun h => he (tour_subset_edgeFinset h₂ h))

end Leaper
#print axioms Leaper.conj2_unique_below
