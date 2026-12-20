import Proofs.KrullPudwell_UnivScore

/-!
# Adjacent boundary swap gain for layered permutations

Proves the exact adjacent boundary swap identity: swapping the last entry of
block `a` and the first entry of block `b` in `compPerm 1 (c₁ ++ [a, b] ++ c₂)`
produces a permutation `p` satisfying
`occ1423 (rdl p) + (b - 1) * (b - 2) = occ1423 (rdl q) + 2 * c₁.sum * (b - 1 + c₂.sum)`.
-/

namespace KrullPudwell

private def blockA (s a : ℕ) : List ℕ := (List.range' (s + 1) (a - 1)).reverse

private def blockB (s a b : ℕ) : List ℕ := (List.range' (s + a) (b - 1)).reverse

private def twoBlock (s a b : ℕ) : List ℕ :=
  blockA s a ++ [s, s + a + b - 1] ++ blockB s a b

private def twoBlockSwap (s a b : ℕ) : List ℕ :=
  blockA s a ++ [s + a + b - 1, s] ++ blockB s a b

private theorem twoBlock_eq (s a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    compPerm s [a, b] = twoBlock s a b := by
  simp only [compPerm, List.append_nil, twoBlock, blockA, blockB]
  have hA : (List.range' s a).reverse = (List.range' (s + 1) (a - 1)).reverse ++ [s] := by
    cases a with
    | zero => omega
    | succ k => simp [List.range'_succ]
  have hB : (List.range' (s + a) b).reverse =
      (s + a + b - 1) :: (List.range' (s + a) (b - 1)).reverse := by
    cases b with
    | zero => omega
    | succ k =>
      rw [List.range'_concat, List.reverse_append, one_mul, List.reverse_singleton,
        List.singleton_append, show s + a + (k + 1) - 1 = s + a + k by omega]
      rfl
  rw [hA, hB]
  simp [List.append_assoc]

private theorem twoBlockSwap_perm (s a b : ℕ) :
    (twoBlockSwap s a b).Perm (twoBlock s a b) :=
  ((List.Perm.swap s (s + a + b - 1) []).append_left (blockA s a)).append_right (blockB s a b)

private theorem mem_blockA {s a z : ℕ} (hz : z ∈ blockA s a) : s < z ∧ z < s + a := by
  have := List.mem_range'_1.mp (List.mem_reverse.mp hz)
  omega

private theorem mem_blockB {s a b z : ℕ} (hz : z ∈ blockB s a b) :
    s + a ≤ z ∧ z < s + a + b - 1 := by
  have := List.mem_range'_1.mp (List.mem_reverse.mp hz)
  omega

private theorem twoBlock_c12_rev (s a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    c12 (twoBlockSwap s a b).reverse = c12 (twoBlock s a b).reverse + 1 := by
  have hxy : s < s + a + b - 1 := by omega
  have h1 : (twoBlock s a b).reverse =
      (blockB s a b).reverse ++ [s + a + b - 1, s] ++ (blockA s a).reverse := by
    simp [twoBlock, List.reverse_append, List.append_assoc]
  have h2 : (twoBlockSwap s a b).reverse =
      (blockB s a b).reverse ++ [s, s + a + b - 1] ++ (blockA s a).reverse := by
    simp [twoBlockSwap, List.reverse_append, List.append_assoc]
  rw [h1, h2]
  exact c12_swap hxy

private theorem twoBlock_c12W (s a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    c12W (twoBlockSwap s a b) (twoBlockSwap s a b).reverse =
      c12W (twoBlock s a b) (twoBlock s a b).reverse := by
  rw [c12W_perm_left (twoBlockSwap_perm s a b)]
  have hxy : s < s + a + b - 1 := by omega
  have h1 : (twoBlock s a b).reverse =
      (blockB s a b).reverse ++ [s + a + b - 1, s] ++ (blockA s a).reverse := by
    simp [twoBlock, List.reverse_append, List.append_assoc]
  have h2 : (twoBlockSwap s a b).reverse =
      (blockB s a b).reverse ++ [s, s + a + b - 1] ++ (blockA s a).reverse := by
    simp [twoBlockSwap, List.reverse_append, List.append_assoc]
  have hge : ∀ v ∈ twoBlock s a b, s ≤ v := by
    intro v hv
    rw [← twoBlock_eq s a b ha hb] at hv
    exact (mem_compPerm hv).1
  rw [h1, h2]
  generalize twoBlock s a b = U at hge ⊢
  induction U with
  | nil => rfl
  | cons v vs ih =>
    have hv : s ≤ v := hge v List.mem_cons_self
    have hvs : ∀ w ∈ vs, s ≤ w := fun w hw => hge w (List.mem_cons_of_mem _ hw)
    simp only [c12W, c12Gt_swap hxy hv, ih hvs]

private theorem twoBlock_c312_and_c1423 (s a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    c312 (rdl (twoBlockSwap s a b)) = c312 (rdl (twoBlock s a b)) + 2 * (b - 1) ∧
    c1423 (rdl (twoBlockSwap s a b)) + (b - 1) * (b - 2) = c1423 (rdl (twoBlock s a b)) := by
  set x := s
  set y := s + a + b - 1
  have hxy : x < y := by omega
  set A := blockA s a
  set B := blockB s a b
  set wMid := A ++ [y, x] ++ (B ++ B.reverse) ++ [y, x] ++ A.reverse
  have hA_in : ∀ z ∈ A, x < z ∧ z < y := fun z hz => by
    have := mem_blockA hz; omega
  have hAr_in : ∀ z ∈ A.reverse, x < z ∧ z < y := fun z hz =>
    hA_in z (List.mem_reverse.mp hz)
  have hB_in : ∀ z ∈ B, x < z ∧ z < y := fun z hz => by
    have := mem_blockB hz; omega
  have hBr_in : ∀ z ∈ B.reverse, x < z ∧ z < y := fun z hz =>
    hB_in z (List.mem_reverse.mp hz)
  have hU : rdl (twoBlock s a b) =
      A ++ [x, y] ++ (B ++ B.reverse ++ [y, x] ++ A.reverse) := by
    simp [rdl, twoBlock, A, B, x, y, List.reverse_append, List.append_assoc]
  have hMid1 : wMid =
      A ++ [y, x] ++ (B ++ B.reverse ++ [y, x] ++ A.reverse) := by
    simp [wMid, List.append_assoc]
  have hMid2 : wMid =
      (A ++ [y, x] ++ B ++ B.reverse) ++ [y, x] ++ A.reverse := by
    simp [wMid, List.append_assoc]
  have hU' : rdl (twoBlockSwap s a b) =
      (A ++ [y, x] ++ B ++ B.reverse) ++ [x, y] ++ A.reverse := by
    simp [rdl, twoBlockSwap, A, B, x, y, List.reverse_append, List.append_assoc]
  have hR1_ge : ∀ z ∈ B ++ B.reverse ++ [y, x] ++ A.reverse, x ≤ z := by
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | hz) | (rfl | rfl)) | hz
    · exact Nat.le_of_lt (hB_in z hz).1
    · exact Nat.le_of_lt (hBr_in z hz).1
    · omega
    · omega
    · exact Nat.le_of_lt (hAr_in z hz).1
  have hR1_le : ∀ z ∈ B ++ B.reverse ++ [y, x] ++ A.reverse, z ≤ y := by
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | hz) | (rfl | rfl)) | hz
    · exact Nat.le_of_lt (hB_in z hz).2
    · exact Nat.le_of_lt (hBr_in z hz).2
    · omega
    · omega
    · exact Nat.le_of_lt (hAr_in z hz).2
  have hL2_bounds : ∀ z ∈ A ++ [y, x] ++ B ++ B.reverse, x ≤ z ∧ z ≤ y := by
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | (rfl | rfl)) | hz) | hz
    · have := hA_in z hz; omega
    · omega
    · omega
    · have := hB_in z hz; omega
    · have := hBr_in z hz; omega
  have h312_1 : c312 wMid = c312 (rdl (twoBlock s a b)) +
      cBtwn x y (B ++ B.reverse ++ [y, x] ++ A.reverse) := by
    rw [hMid1, hU]
    exact c312_swap hxy (fun z hz => Nat.le_of_lt (hA_in z hz).2) hR1_ge
  have h312_2 : c312 wMid = c312 (rdl (twoBlockSwap s a b)) + cBtwn x y A.reverse := by
    rw [hMid2, hU']
    exact c312_swap hxy (fun z hz => (hL2_bounds z hz).2)
      (fun z hz => Nat.le_of_lt (hAr_in z hz).1)
  have hcBtwn_R1 : cBtwn x y (B ++ B.reverse ++ [y, x] ++ A.reverse) =
      2 * (b - 1) + cBtwn x y A.reverse := by
    rw [cBtwn_append, cBtwn_append, cBtwn_append,
      cBtwn_eq_length hB_in, cBtwn_eq_length hBr_in]
    have hyx : cBtwn x y [y, x] = 0 := by simp [cBtwn]
    rw [hyx, Nat.add_zero]
    simp [B, blockB]
    omega
  have h1423_1 : c1423 (rdl (twoBlock s a b)) = c1423 wMid +
      c12Btwn x y (B ++ B.reverse ++ [y, x] ++ A.reverse) := by
    rw [hU, hMid1]
    exact c1423_swap hxy (fun z hz => ⟨Nat.le_of_lt (hA_in z hz).1, Nat.le_of_lt (hA_in z hz).2⟩)
      hR1_le
  have h1423_2 : c1423 (rdl (twoBlockSwap s a b)) = c1423 wMid + c12Btwn x y A.reverse := by
    rw [hU', hMid2]
    exact c1423_swap hxy hL2_bounds (fun z hz => Nat.le_of_lt (hAr_in z hz).2)
  have hc12Btwn_R1 : c12Btwn x y (B ++ B.reverse ++ [y, x] ++ A.reverse) =
      (b - 1) * (b - 2) + c12Btwn x y A.reverse := by
    have hout : ∀ w ∈ ([y, x] : List ℕ), w ≤ x ∨ y ≤ w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> [exact Or.inr le_rfl; exact Or.inl le_rfl]
    rw [c12Btwn_skip_mid_out hout]
    have hBA_in : ∀ z ∈ (B ++ B.reverse) ++ A.reverse, x < z ∧ z < y := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact hB_in z hz
        · exact hBr_in z hz
      · exact hAr_in z hz
    rw [c12Btwn_eq_c12 hBA_in, c12Btwn_eq_c12 hAr_in]
    have hAll : AllLt A.reverse (B ++ B.reverse) := by
      intro u hu v hv
      have hu' := mem_blockA (List.mem_reverse.mp hu)
      rcases List.mem_append.mp hv with hv | hv
      · have hv' := mem_blockB hv; omega
      · have hv' := mem_blockB (List.mem_reverse.mp hv); omega
    rw [c12_append_gt hAll]
    have hB_rdl : c12 (B ++ B.reverse) = (b - 1) * (b - 2) := by
      have : B ++ B.reverse = (List.range' (s + a) (b - 1)).reverse ++
          List.range' (s + a) (b - 1) := by
        simp [B, blockB]
      rw [this, c12_rdl_range', show b - 1 - 1 = b - 2 by omega]
    rw [hB_rdl]
  rw [hcBtwn_R1] at h312_1
  rw [hc12Btwn_R1] at h1423_1
  dsimp only [x]
  constructor <;> omega

/-- Swapping the boundary between adjacent blocks `a` and `b` in `c₁ ++ [a, b] ++ c₂`
changes `occ1423 (rdl ·)` by `2 * c₁.sum * (b - 1 + c₂.sum) - (b - 1) * (b - 2)`. -/
theorem swap_boundary_gain (c₁ c₂ : List ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ p : List ℕ, p.Perm (List.range' 1 (c₁ ++ [a, b] ++ c₂).sum) ∧
      occ1423 (rdl p) + (b - 1) * (b - 2) =
        occ1423 (rdl (compPerm 1 (c₁ ++ [a, b] ++ c₂))) + 2 * c₁.sum * (b - 1 + c₂.sum) := by
  set l := c₁.sum
  set r := c₂.sum
  set P := compPerm 1 c₁
  set U := twoBlock (1 + l) a b
  set U' := twoBlockSwap (1 + l) a b
  set R := compPerm (1 + l + a + b) c₂
  have hU_eq : U = compPerm (1 + l) [a, b] := (twoBlock_eq (1 + l) a b ha hb).symm
  have hq_eq : compPerm 1 (c₁ ++ [a, b] ++ c₂) = P ++ (U ++ R) := by
    rw [List.append_assoc, compPerm_append, compPerm_append, hU_eq]
    simp [P, R, l, Nat.add_assoc]
  set p := P ++ (U' ++ R)
  have hUperm : U'.Perm U := twoBlockSwap_perm (1 + l) a b
  have hp_perm : p.Perm (List.range' 1 (c₁ ++ [a, b] ++ c₂).sum) := by
    have h1 : p.Perm (P ++ (U ++ R)) := (hUperm.append_right R).append_left P
    rw [← hq_eq] at h1
    exact h1.trans (compPerm_perm 1 (c₁ ++ [a, b] ++ c₂))
  have hUR : AllLt U (rdl R) := by
    intro u hu v hv
    rw [hU_eq] at hu
    have hu' := mem_compPerm hu
    have hv' := mem_compPerm (mem_rdl.mp hv)
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hu'
    omega
  have hU'R : AllLt U' (rdl R) := hUR.perm_left hUperm.symm
  have hPU : AllLt P (rdl (U ++ R)) := by
    intro u hu v hv
    have hu' := mem_compPerm hu
    rcases List.mem_append.mp (mem_rdl.mp hv) with hv | hv
    · rw [hU_eq] at hv; have hv' := mem_compPerm hv; omega
    · have hv' := mem_compPerm hv; omega
  have hPU' : AllLt P (rdl (U' ++ R)) := by
    refine hPU.perm_right ?_
    have h1 : (U' ++ R).Perm (U ++ R) := hUperm.append_right R
    have h1r : (U' ++ R).reverse.Perm (U ++ R).reverse :=
      (List.reverse_perm _).trans (h1.trans (List.reverse_perm _).symm)
    exact (h1.append h1r).symm
  have htwo1 : c312 (rdl U') = c312 (rdl U) + 2 * (b - 1) :=
    (twoBlock_c312_and_c1423 (1 + l) a b ha hb).1
  have htwo2 : c1423 (rdl U') + (b - 1) * (b - 2) = c1423 (rdl U) :=
    (twoBlock_c312_and_c1423 (1 + l) a b ha hb).2
  have hc12r : c12 U'.reverse = c12 U.reverse + 1 := twoBlock_c12_rev (1 + l) a b ha hb
  have hc12w : c12W U' U'.reverse = c12W U U.reverse := twoBlock_c12W (1 + l) a b ha hb
  have hRlen : (rdl R).length = 2 * r := by simp [R, rdl_length, compPerm_length, r]
  have hUlen : U'.length = U.length := hUperm.length_eq
  have hPlen : P.length = l := compPerm_length 1 c₁
  have hUR_c312 : c312 (rdl (U' ++ R)) = c312 (rdl (U ++ R)) + 2 * (b - 1 + r) := by
    rw [rdl_append U' R, rdl_append U R,
      c312_sandwich hU'R hU'R.reverse_left, c312_sandwich hUR hUR.reverse_left,
      hRlen, hc12r]
    change c312 (rdl R) + 2 * r * (c12 U.reverse + 1) + c312 (rdl U') =
      c312 (rdl R) + 2 * r * c12 U.reverse + c312 (rdl U) + 2 * (b - 1 + r)
    rw [htwo1]
    ring
  have hUR_c1423 : c1423 (rdl (U' ++ R)) + (b - 1) * (b - 2) = c1423 (rdl (U ++ R)) := by
    rw [rdl_append U' R, rdl_append U R,
      c1423_sandwich hU'R hU'R.reverse_left, c1423_sandwich hUR hUR.reverse_left,
      hUlen, hc12w]
    change c1423 (rdl R) + U.length * c312 (rdl R) + (rdl R).length * c12W U U.reverse +
        c1423 (rdl U') + (b - 1) * (b - 2) =
      c1423 (rdl R) + U.length * c312 (rdl R) + (rdl R).length * c12W U U.reverse +
        c1423 (rdl U)
    omega
  have hUR_len : (rdl (U' ++ R)).length = (rdl (U ++ R)).length := by
    simp [rdl_length, hUlen]
  refine ⟨p, hp_perm, ?_⟩
  rw [occ1423_eq_c1423, occ1423_eq_c1423, hq_eq]
  change c1423 (rdl (P ++ (U' ++ R))) + (b - 1) * (b - 2) =
    c1423 (rdl (P ++ (U ++ R))) + 2 * l * (b - 1 + r)
  rw [rdl_append P (U' ++ R), rdl_append P (U ++ R),
    c1423_sandwich hPU' hPU'.reverse_left, c1423_sandwich hPU hPU.reverse_left,
    hPlen, hUR_len, hUR_c312]
  have hmul : l * (c312 (rdl (U ++ R)) + 2 * (b - 1 + r)) =
      l * c312 (rdl (U ++ R)) + 2 * l * (b - 1 + r) := by ring
  omega

theorem swap_exists_better (c₁ c₂ : List ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hgain : (b - 1) * (b - 2) < 2 * c₁.sum * (b - 1 + c₂.sum)) :
    ∃ p : List ℕ, p.Perm (List.range' 1 (c₁ ++ [a, b] ++ c₂).sum) ∧
      occ1423 (rdl (compPerm 1 (c₁ ++ [a, b] ++ c₂))) < occ1423 (rdl p) := by
  obtain ⟨p, hp, heq⟩ := swap_boundary_gain c₁ c₂ a b ha hb
  exact ⟨p, hp, by omega⟩

end KrullPudwell
