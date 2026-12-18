import Proofs.Conj3V_Class
namespace Leaper
open SimpleGraph
variable {d : ℕ} {F : Finset (Sym2 (Fin (7*d+4*1)))} {K : ℕ → ℤ}

def T2G (d v : ℕ) : ℤ :=
  if v < d+1 then 0 else if v < 3*d+1 then (if v%2 = 0 then 1 else 0)
  else if v%2 = 0 then 1 else -1

set_option maxHeartbeats 1200000 in
theorem T2_force_ghost (hd : 2 < d) (h : IsK1Bits d 1 F K) (e : Even d)
    (c : K (4*d+2*1) = 1) : ∀ v < 7*d+4*1, K v = T2G d v := by
  obtain ⟨m,hm⟩ := e
  have tail (v : ℕ) (l : 4*d+2 ≤ v) (u : v < 7*d+4) :
      K v = if v%2 = 0 then 1 else -1 := by
    rcases T2_tail_mode hd h (by simp) with z|⟨_,t⟩
    · have := z (4*d+2*1) (by omega) (by omega); omega
    have p := t (v-(4*d+2)) (by omega)
    rw [show 4*d+2*1+(v-(4*d+2)) = v by omega,c,mul_one] at p
    rw [p]
    split
    · exact Even.neg_one_pow (show Even (v-(4*d+2)) from ⟨(v-(4*d+2))/2, by omega⟩)
    · exact Odd.neg_one_pow (show Odd (v-(4*d+2)) from ⟨(v-(4*d+2))/2, by omega⟩)
  have mid (v : ℕ) (l : 3*d+1 ≤ v) (u : v < 7*d+4) :
      K v = if v%2 = 0 then 1 else -1 := by
    by_cases w : 4*d+2 ≤ v
    · exact tail v w u
    have x := (h (v+(2*d+1)) (by omega)).1
    have y := (h (v+(d+1)) (by omega)).2
    have a := indA_le_one (E := F) (d+1) (v+(2*d+1))
    have b := indB_le_one (E := F) (2*d+1) (v+(d+1))
    have X : k1xE d 1 (v+(2*d+1)) = 1 := by unfold k1xE; split_ifs <;> omega
    have Y : k1yE d 1 (v+(d+1)) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [X,lagZ,if_pos (by omega),Nat.add_sub_cancel,tail (v+(2*d+1)) (by omega) (by omega)] at x
    rw [Y,lagZ,if_pos (by omega),Nat.add_sub_cancel,tail (v+(d+1)) (by omega) (by omega)] at y
    split_ifs at x y ⊢ <;> omega
  intro v u
  have z := (T2_R1_R3_zero hd h).1
  unfold T2G
  split
  · exact z v (by omega)
  split
  · have x := (h v u).1
    have y := (h (v+(2*d+1)) (by omega)).1
    have a := indA_le_one (E := F) (d+1) v
    have b := indA_le_one (E := F) (d+1) (v+(2*d+1))
    have X : k1xE d 1 v = 0 := by unfold k1xE; split_ifs <;> omega
    have Y : k1xE d 1 (v+(2*d+1)) = 0 := by unfold k1xE; split_ifs <;> omega
    have Z : lagZ K (2*d+1) v = 0 := by unfold lagZ; split; exact z _ (by omega); rfl
    rw [X,Z] at x
    rw [Y,lagZ,if_pos (by omega),Nat.add_sub_cancel,mid (v+(2*d+1)) (by omega) (by omega)] at y
    split_ifs at y ⊢ <;> omega
  · exact mid v (by omega) u

private theorem saturated {n : ℕ} {E : Finset (Sym2 (Fin n))} {S : Finset (Fin n)}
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


private theorem stepA {u v : Fin (7*d+4*1)} (p : u.val+(d+1) = v.val)
    (h : indA F (d+1) u.val = 1) : inE F u v := by
  have q := (indA_eq_one_iff (E := F) (i := u.val) (a := d+1) (by omega)).mp h
  unfold inE
  convert q using 2
  all_goals first | rfl | exact Fin.ext p.symm | simp [p]

private theorem stepB {u v : Fin (7*d+4*1)} (p : u.val+(2*d+1) = v.val)
    (h : indB F (2*d+1) u.val = 1) : inE F u v := by
  have q := (indB_eq_one_iff (E := F) (i := u.val) (b := 2*d+1) (by omega)).mp h
  unfold inE
  convert q using 2
  all_goals first | rfl | exact Fin.ext p.symm | simp [p]

set_option maxHeartbeats 4000000 in
theorem T2_ghost_not_tour (hd : 2 < d) (h : IsK1Bits d 1 F K) (e : Even d)
    (c : K (4*d+2*1) = 1) : ¬IsTour (piGraph (d+1) (2*d+1) (7*d+4*1)) F := by
  intro tour
  have g := T2_force_ghost hd h e c
  obtain ⟨m,hm⟩ := e
  have bits (v : ℕ) (hv : v < 7*d+4*1) :
      (indA F (d+1) v : ℤ) = (k1xE d 1 v : ℤ) + T2G d (v-(2*d+1)) + T2G d v ∧
      (indB F (2*d+1) v : ℤ) = (k1yE d 1 v : ℤ) - T2G d (v-(d+1)) - T2G d v := by
    have lag (a : ℕ) : lagZ K a v = T2G d (v-a) := by
      unfold lagZ
      split
      · exact g _ (by omega)
      · unfold T2G; rw [if_pos (by omega)]
    simpa only [lag,g v hv] using h v hv
  let z0 : Fin (7*d+4*1) := ⟨1, by omega⟩
  let z1 : Fin (7*d+4*1) := ⟨d+2, by omega⟩
  let z2 : Fin (7*d+4*1) := ⟨2*d+3, by omega⟩
  let z3 : Fin (7*d+4*1) := ⟨2, by omega⟩
  let z4 : Fin (7*d+4*1) := ⟨d+3, by omega⟩
  let z5 : Fin (7*d+4*1) := ⟨3*d+4, by omega⟩
  let z6 : Fin (7*d+4*1) := ⟨4*d+5, by omega⟩
  let z7 : Fin (7*d+4*1) := ⟨6*d+6, by omega⟩
  let z8 : Fin (7*d+4*1) := ⟨5*d+5, by omega⟩
  let z9 : Fin (7*d+4*1) := ⟨4*d+4, by omega⟩
  let z10 : Fin (7*d+4*1) := ⟨6*d+5, by omega⟩
  let z11 : Fin (7*d+4*1) := ⟨5*d+4, by omega⟩
  let z12 : Fin (7*d+4*1) := ⟨3*d+3, by omega⟩
  let z13 : Fin (7*d+4*1) := ⟨2*d+2, by omega⟩
  have h0 : inE F z0 z1 := by
    apply stepA (by change 1+(d+1) = d+2; omega)
    change indA F (d+1) 1 = 1
    have p := (bits (1) (by omega)).1
    have t : k1xE d 1 (1) = 1 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h1 : inE F z1 z2 := by
    apply stepA (by dsimp [z1,z2]; omega)
    dsimp [z1]
    have p := (bits (d+2) (by omega)).1
    have t : k1xE d 1 (d+2) = 0 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h2 : inE F z3 z2 := by
    apply stepB (by dsimp [z3,z2]; omega)
    dsimp [z3]
    have p := (bits (2) (by omega)).2
    have t : k1yE d 1 (2) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h3 : inE F z3 z4 := by
    apply stepA (by dsimp [z3,z4]; omega)
    dsimp [z3]
    have p := (bits (2) (by omega)).1
    have t : k1xE d 1 (2) = 1 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h4 : inE F z4 z5 := by
    apply stepB (by dsimp [z4,z5]; omega)
    dsimp [z4]
    have p := (bits (d+3) (by omega)).2
    have t : k1yE d 1 (d+3) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h5 : inE F z5 z6 := by
    apply stepA (by dsimp [z5,z6]; omega)
    dsimp [z5]
    have p := (bits (3*d+4) (by omega)).1
    have t : k1xE d 1 (3*d+4) = 0 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h6 : inE F z6 z7 := by
    apply stepB (by dsimp [z6,z7]; omega)
    dsimp [z6]
    have p := (bits (4*d+5) (by omega)).2
    have t : k1yE d 1 (4*d+5) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h7 : inE F z8 z7 := by
    apply stepA (by dsimp [z8,z7]; omega)
    dsimp [z8]
    have p := (bits (5*d+5) (by omega)).1
    have t : k1xE d 1 (5*d+5) = 1 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h8 : inE F z9 z8 := by
    apply stepA (by dsimp [z9,z8]; omega)
    dsimp [z9]
    have p := (bits (4*d+4) (by omega)).1
    have t : k1xE d 1 (4*d+4) = 0 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h9 : inE F z9 z10 := by
    apply stepB (by dsimp [z9,z10]; omega)
    dsimp [z9]
    have p := (bits (4*d+4) (by omega)).2
    have t : k1yE d 1 (4*d+4) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h10 : inE F z11 z10 := by
    apply stepA (by dsimp [z11,z10]; omega)
    dsimp [z11]
    have p := (bits (5*d+4) (by omega)).1
    have t : k1xE d 1 (5*d+4) = 1 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h11 : inE F z12 z11 := by
    apply stepB (by dsimp [z12,z11]; omega)
    dsimp [z12]
    have p := (bits (3*d+3) (by omega)).2
    have t : k1yE d 1 (3*d+3) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h12 : inE F z13 z12 := by
    apply stepA (by dsimp [z13,z12]; omega)
    dsimp [z13]
    have p := (bits (2*d+2) (by omega)).1
    have t : k1xE d 1 (2*d+2) = 0 := by unfold k1xE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  have h13 : inE F z0 z13 := by
    apply stepB (by change 1+(2*d+1) = 2*d+2; omega)
    change indB F (2*d+1) 1 = 1
    have p := (bits (1) (by omega)).2
    have t : k1yE d 1 (1) = 1 := by unfold k1yE; split_ifs <;> omega
    rw [t] at p
    unfold T2G at p
    split_ifs at p <;> omega
  let S : Finset (Fin (7*d+4*1)) := {z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13}
  apply not_closed_of_tour tour (S := S) ⟨z0, by simp [S]⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    omega
  have m0 : z0 ∈ S := by simp [S]
  have m1 : z1 ∈ S := by simp [S]
  have m2 : z2 ∈ S := by simp [S]
  have m3 : z3 ∈ S := by simp [S]
  have m4 : z4 ∈ S := by simp [S]
  have m5 : z5 ∈ S := by simp [S]
  have m6 : z6 ∈ S := by simp [S]
  have m7 : z7 ∈ S := by simp [S]
  have m8 : z8 ∈ S := by simp [S]
  have m9 : z9 ∈ S := by simp [S]
  have m10 : z10 ∈ S := by simp [S]
  have m11 : z11 ∈ S := by simp [S]
  have m12 : z12 ∈ S := by simp [S]
  have m13 : z13 ∈ S := by simp [S]
  intro u hu
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact saturated (degEqTwo_of_tour tour _) h13 h0 (by intro he; have hh := congrArg Fin.val he; dsimp only [z13,z1] at hh; omega) m13 m1
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h0) h1 (by intro he; have hh := congrArg Fin.val he; dsimp only [z0,z2] at hh; omega) m0 m2
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h1) (inE_comm.mp h2) (by intro he; have hh := congrArg Fin.val he; dsimp only [z1,z3] at hh; omega) m1 m3
  · exact saturated (degEqTwo_of_tour tour _) h2 h3 (by intro he; have hh := congrArg Fin.val he; dsimp only [z2,z4] at hh; omega) m2 m4
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h3) h4 (by intro he; have hh := congrArg Fin.val he; dsimp only [z3,z5] at hh; omega) m3 m5
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h4) h5 (by intro he; have hh := congrArg Fin.val he; dsimp only [z4,z6] at hh; omega) m4 m6
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h5) h6 (by intro he; have hh := congrArg Fin.val he; dsimp only [z5,z7] at hh; omega) m5 m7
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h6) (inE_comm.mp h7) (by intro he; have hh := congrArg Fin.val he; dsimp only [z6,z8] at hh; omega) m6 m8
  · exact saturated (degEqTwo_of_tour tour _) h7 (inE_comm.mp h8) (by intro he; have hh := congrArg Fin.val he; dsimp only [z7,z9] at hh; omega) m7 m9
  · exact saturated (degEqTwo_of_tour tour _) h8 h9 (by intro he; have hh := congrArg Fin.val he; dsimp only [z8,z10] at hh; omega) m8 m10
  · exact saturated (degEqTwo_of_tour tour _) (inE_comm.mp h9) (inE_comm.mp h10) (by intro he; have hh := congrArg Fin.val he; dsimp only [z9,z11] at hh; omega) m9 m11
  · exact saturated (degEqTwo_of_tour tour _) h10 (inE_comm.mp h11) (by intro he; have hh := congrArg Fin.val he; dsimp only [z10,z12] at hh; omega) m10 m12
  · exact saturated (degEqTwo_of_tour tour _) h11 (inE_comm.mp h12) (by intro he; have hh := congrArg Fin.val he; dsimp only [z11,z13] at hh; omega) m11 m13
  · exact saturated (degEqTwo_of_tour tour _) h12 (inE_comm.mp h13) (by intro he; have hh := congrArg Fin.val he; dsimp only [z12,z0] at hh; omega) m12 m0

theorem tour_clean {r : ℕ} {E : Finset (Sym2 (Fin (7*d+4*r)))} (hr : 0 < r)
    (hd : 2*r < d) (hc : Nat.Coprime r d)
    (tour : IsTour (piGraph (d+r) (2*d+r) (7*d+4*r)) E) :
    ∃ k, IsK1Bits d r E k ∧ T2Clean d r k := by
  obtain ⟨k,hk⟩ := kk_exists (d := d) (r := r) E
  have h := bits_of_kk' hk (defect_eq' (by omega) (by omega) (degEqTwo_of_tour tour) (tour_subset_edgeFinset tour))
  refine ⟨k,h,?_⟩
  rcases T2_class hd h hr hc with z|⟨rfl,e,c⟩
  · exact z
  · exact (T2_ghost_not_tour hd h e c tour).elim
end Leaper
