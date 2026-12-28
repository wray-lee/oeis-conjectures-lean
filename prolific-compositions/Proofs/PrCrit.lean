import Mathlib.Tactic
import Papers.arxiv_1904_05533.FamilyM
import Proofs.PrDefs

/-!
# The gap criterion and the binary criterion for `M_k`

This file derives the gap criterion for `IsProlific` from the public
automaton theorem `automatonRun_append_snd_eq_zero_iff`, defines the
position criterion `Crit` and proves it is equivalent to `IsProlific (familyM k)`.
-/

namespace Prol

open Papers.arxiv_1904_05533 Combinatorics

/-! ### The gap criterion -/

/-- The gap criterion: `v` is `u`-prolific (when `u` starts with `1`) iff `compLe u v` and
for every gap `h` the residual suffix of `u` is dominated by the suffix of `v`
starting at that gap. -/
theorem isProlific_iff_gap (u : Comp) (hu : u.first = 1) (v : Comp) :
    IsProlific u v ↔ compLe u v ∧
      ∀ h : Fin (v.length + 1),
        Order.DominatedSubword (· ≤ ·)
          (u.blocks.drop (u.length - localSuffixLen u hu (maxPrefixLen u (v.blocks.take h.1))))
          (v.blocks.drop h.1) := by
  have hnil : suffixReqLen u hu [] = u.length := rfl
  have hmain : IsProlific u v ↔ (automatonRun u hu v.blocks).2 = 0 := by
    rw [isProlific_iff_suffixReqBlocks_nil hu v, suffixReqBlocks_eq_nil_iff hu v.blocks,
      suffixReqLen_def]
  rw [hmain]
  have hrun := automatonRun_append_snd_eq_zero_iff u hu [] v.blocks
  rw [List.nil_append] at hrun
  rw [hrun, hnil, Nat.sub_self, List.drop_zero]
  constructor
  · rintro ⟨hdom, hall⟩
    refine ⟨hdom, fun h => ?_⟩
    have := hall (v.blocks.take h.1) (v.blocks.drop h.1) (List.take_append_drop h.1 v.blocks).symm
    simpa using this
  · rintro ⟨hdom, hgap⟩
    refine ⟨hdom, fun z₁ z₂ hsplit => ?_⟩
    have hz : z₁.length ≤ v.length := by
      rw [PosComposition.length_def, hsplit, List.length_append]; omega
    let h : Fin (v.length + 1) := ⟨z₁.length, Nat.lt_succ_of_le hz⟩
    have htake : v.blocks.take h.1 = z₁ := by rw [hsplit]; exact List.take_append_length
    have hdrop : v.blocks.drop h.1 = z₂ := by rw [hsplit]; exact List.drop_append_length
    have := hgap h
    rw [htake, hdrop] at this
    simpa using this

/-! ### The position list `U` and the criterion `Crit` -/

/-- `uAt v i` is the `i`-th element of `U v`, or `0` if out of range. -/
def uAt (v : Comp) (i : ℕ) : ℕ := (U v).getD i 0

lemma uAt_eq_getElem {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    uAt v i = (U v)[i] := by
  simp [uAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The binary criterion `Crit k v`: with `U(v) = (u_1 < ... < u_L)` (0-indexed),
there exist `2 ≤ b < c ≤ L-3` with `u_c ≥ u_b + k + 1`, and
`L ≥ 5`, `u_{L-3} ≥ u_1 + k + 1`. -/
def Crit (k : ℕ) (v : Comp) : Prop :=
  (∃ b c : ℕ, 2 ≤ b ∧ b < c ∧ c + 2 ≤ (U v).length ∧ uAt v b + k + 1 ≤ uAt v c) ∧
    5 ≤ (U v).length ∧ uAt v 1 + k + 1 ≤ uAt v ((U v).length - 3)

/-! ### Order embeddings on `Fin` and gaps -/

lemma strictMono_fin_add {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {i j : Fin m} (hij : i ≤ j) : (f i).1 + (j.1 - i.1) ≤ (f j).1 := by
  have hi : i.1 < m := i.isLt
  have hj : j.1 < m := j.isLt
  have aux : ∀ d : ℕ, ∀ hd : i.1 + d < m, (f i).1 + d ≤ (f ⟨i.1 + d, hd⟩).1 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hlt : (⟨i.1 + d, by omega⟩ : Fin m) < ⟨i.1 + d + 1, hd⟩ := by
        simp [Fin.lt_def]
      have h2 := hf hlt
      simp only [Fin.lt_def] at h2
      exact le_trans (Nat.succ_le_succ h1) (Nat.succ_le_of_lt h2)
  have hd : i.1 + (j.1 - i.1) < m := by have := j.isLt; omega
  have h := aux (j.1 - i.1) hd
  have hjeq : (⟨i.1 + (j.1 - i.1), hd⟩ : Fin m) = j := by
    apply Fin.ext; simp; omega
  rw [hjeq] at h
  omega

/-! ### Conversions between `ℕ+` parts and `ℕ` values -/

lemma two_le_iff_val (x : ℕ+) : (2 : ℕ+) ≤ x ↔ 2 ≤ (x : ℕ) := by
  simpa using (PNat.coe_le_coe (2 : ℕ+) x).symm

lemma val_eq_one_of_not_mem_U {v : Comp} {i : ℕ} (hi : i < v.blocks.length)
    (h1 : 1 ≤ i) (h2 : i + 2 ≤ v.length) (hnot : i ∉ U v) : (v.blocks[i] : ℕ) = 1 := by
  have hpos : 1 ≤ (v.blocks[i] : ℕ) := (v.blocks[i]).pos
  have hlt : ¬ 2 ≤ (v.blocks[i] : ℕ) := by
    intro h
    exact hnot (mem_U_of_two (by rw [PosComposition.length_def]; exact hi) h1 h2 h)
  omega

lemma not_two_le_of_not_mem_U {v : Comp} {i : ℕ} (hi : i < v.blocks.length)
    (h1 : 1 ≤ i) (h2 : i + 2 ≤ v.length) (hnot : i ∉ U v) :
    ¬ (2 : ℕ+) ≤ v.blocks[i] := by
  rw [two_le_iff_val]
  have := val_eq_one_of_not_mem_U hi h1 h2 hnot
  omega

lemma two_le_of_mem_U {v : Comp} {i : ℕ} (hi : i ∈ U v) :
    2 ≤ (v.blocks[i]'(by
      have h := (mem_Uset.mp (mem_U.mp hi)).2.1
      rw [PosComposition.length_def] at h; omega) : ℕ) := by
  have hlt : i < v.blocks.length := by
    have h := (mem_Uset.mp (mem_U.mp hi)).2.1
    rw [PosComposition.length_def] at h; omega
  have h := (mem_Uset.mp (mem_U.mp hi)).2.2
  rw [isTwoAt_iff hlt] at h
  exact h

/-! ### Non-membership in `U` on the intervals used in the prefix formula -/

lemma not_mem_U_lt_first {v : Comp} {i : ℕ} (hL : 0 < (U v).length) (h : i < uAt v 0) :
    i ∉ U v := by
  intro hmem
  have h0 : uAt v 0 = (U v)[0] := uAt_eq_getElem hL
  have hr := U_idxOf_lt_length hmem
  have hre := U_getElem_idxOf hmem
  by_cases hr0 : (U v).idxOf i = 0
  · have hopt : (U v)[(U v).idxOf i]? = some i := by
      rw [List.getElem?_eq_getElem hr, hre]
    rw [hr0, List.getElem?_eq_getElem hL] at hopt
    have h0' : (U v)[0] = i := Option.some.inj hopt
    rw [h0] at h; omega
  · have hpos : 0 < (U v).idxOf i := Nat.pos_of_ne_zero hr0
    have hlt := U_getElem_lt hpos hr
    rw [h0] at h
    omega

lemma not_mem_U_between_adjacent {v : Comp} {q i : ℕ} (hq : q + 1 < (U v).length)
    (hlo : (U v)[q] < i) (hhi : i < (U v)[q + 1]) : i ∉ U v := by
  have hq_lt : q < (U v).length := by omega
  intro hmem
  have hr := U_idxOf_lt_length hmem
  have hre := U_getElem_idxOf hmem
  rcases le_or_gt ((U v).idxOf i) q with hle | hgt
  · have hle' := U_getElem_le hle hq_lt
    omega
  · have hge : q + 1 ≤ (U v).idxOf i := by omega
    have hge' := U_getElem_le hge hr
    omega

lemma not_mem_U_between_threshold {v : Comp} {q i t : ℕ} (hq : q < (U v).length)
    (hleast : ∀ r < q, uAt v r < t)
    (hi1 : t ≤ i) (hi2 : i < uAt v q) : i ∉ U v := by
  intro hmem
  have hr := U_idxOf_lt_length hmem
  have hre := U_getElem_idxOf hmem
  have hqeq : uAt v q = (U v)[q] := uAt_eq_getElem hq
  rcases lt_or_ge ((U v).idxOf i) q with hlt | hge
  · have h1 := hleast _ hlt
    have h2 : uAt v ((U v).idxOf i) = i := by
      rw [uAt_eq_getElem hr, hre]
    omega
  · have hle' := U_getElem_le hge hr
    omega

/-- The prefix-length formula for `M_k` on `v.blocks.take h`. -/
def pfun (k a b d e h : ℕ) : ℕ :=
  if h = 0 then 0
  else if h ≤ a then 1
  else if h ≤ b then 2
  else if h ≤ b + k + 1 then h - b + 2
  else if h ≤ d then k + 3
  else if h ≤ e then k + 4
  else if h = e + 1 then k + 5
  else k + 6


lemma two_le_of_eq_index {v : Comp} {i j : ℕ} (hi : i < v.blocks.length) (hj : j < v.blocks.length)
    (hij : i = j) (h2 : 2 ≤ (v.blocks[j]'hj : ℕ)) : 2 ≤ (v.blocks[i]'hi : ℕ) := by
  have h1 : v.blocks[i]? = some (v.blocks[i]'hi) := List.getElem?_eq_getElem hi
  have h2o : v.blocks[j]? = some (v.blocks[j]'hj) := List.getElem?_eq_getElem hj
  have h12 : v.blocks[i]? = v.blocks[j]? := by rw [hij]
  rw [h1, h2o] at h12
  have heq := Option.some.inj h12
  rw [heq]; exact h2

lemma maxPrefixLen_take_le_b (k : ℕ) (v : Comp) (hL : 2 ≤ (U v).length) :
    ∀ h : ℕ, h ≤ v.length → h ≤ uAt v 1 + k + 1 →
      maxPrefixLen (familyM k) (v.blocks.take h) =
        pfun k (uAt v 0) (uAt v 1) 0 0 h := by
  have hL0 : 0 < (U v).length := by omega
  have hL1 : 1 < (U v).length := by omega
  have ha0 : uAt v 0 = (U v)[0] := uAt_eq_getElem hL0
  have hb1 : uAt v 1 = (U v)[1] := uAt_eq_getElem hL1
  have hab : uAt v 0 < uAt v 1 := by
    rw [ha0, hb1]; exact U_getElem_lt (by omega) hL1
  have ha1 : 1 ≤ uAt v 0 := by rw [ha0]; exact U_getElem_one_le hL0
  intro h
  induction h with
  | zero =>
      intro _ _
      simp [pfun, maxPrefixLen_nil]
  | succ h ih =>
      intro hh hhb
      have hh' : h + 1 ≤ v.blocks.length := by rw [← PosComposition.length_def]; exact hh
      have hlt : h < v.blocks.length := by omega
      have htake : v.blocks.take (h + 1) = v.blocks.take h ++ [v.blocks[h]] :=
        List.take_succ_eq_append_getElem hlt
      rw [htake, maxPrefixLen_snoc]
      have ih' := ih (by omega) (by omega)
      by_cases hca : h + 1 ≤ uAt v 0
      · rw [ih']
        have hp1 : pfun k (uAt v 0) (uAt v 1) 0 0 (h + 1) = 1 := by
          simp [pfun, Nat.succ_ne_zero, hca]
        rw [hp1]
        rcases Nat.eq_zero_or_pos h with rfl | hpos
        · simp [pfun, prefixStep_familyM_zero]
        · have hph : pfun k (uAt v 0) (uAt v 1) 0 0 h = 1 := by
            simp [pfun, Nat.pos_iff_ne_zero.mp hpos, show h ≤ uAt v 0 by omega]
          rw [hph]
          have hnot : h ∉ U v := not_mem_U_lt_first hL0 (by omega)
          have h2 : h + 2 ≤ v.length := by
            have h3 := U_getElem_add_two_le hL0
            rw [← ha0] at h3
            omega
          have hx : ¬ (2 : ℕ+) ≤ v.blocks[h] := not_two_le_of_not_mem_U hlt hpos h2 hnot
          rw [prefixStep_familyM_one, if_neg hx]
      · push_neg at hca
        have ha_le_h : uAt v 0 ≤ h := by omega
        by_cases hcb : h + 1 ≤ uAt v 1
        · have hp1 : pfun k (uAt v 0) (uAt v 1) 0 0 (h + 1) = 2 := by
            simp [pfun, Nat.succ_ne_zero, show ¬ h + 1 ≤ uAt v 0 by omega, hcb]
          rw [ih', hp1]
          rcases eq_or_lt_of_le ha_le_h with heq | hgt
          · have hph : pfun k (uAt v 0) (uAt v 1) 0 0 h = 1 := by
              simp [pfun, show h ≠ 0 by omega, show h ≤ uAt v 0 by omega]
            rw [hph]
            have hx2 : 2 ≤ (v.blocks[h] : ℕ) :=
              two_le_of_eq_index hlt (U_getElem_lt_length hL0) (by rw [← heq]; exact ha0)
                (U_getElem_two hL0)
            have hle : (2 : ℕ+) ≤ v.blocks[h] := (two_le_iff_val _).mpr hx2
            rw [prefixStep_familyM_one, if_pos hle]
          · have hph : pfun k (uAt v 0) (uAt v 1) 0 0 h = 2 := by
              simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ uAt v 0 by omega,
                show h ≤ uAt v 1 by omega]
            rw [hph]
            have hnot : h ∉ U v := by
              apply not_mem_U_between_adjacent (q := 0) hL1
              · rw [← ha0]; omega
              · change h < (U v)[1]
                rw [← hb1]; omega
            have h2 : h + 2 ≤ v.length := by
              have h3 := U_getElem_add_two_le hL1
              rw [← hb1] at h3
              omega
            have hx : ¬ (2 : ℕ+) ≤ v.blocks[h] :=
              not_two_le_of_not_mem_U hlt (by omega) h2 hnot
            rw [prefixStep_familyM_two, if_neg hx]
        · push_neg at hcb
          have hp1 : pfun k (uAt v 0) (uAt v 1) 0 0 (h + 1) = h + 1 - uAt v 1 + 2 := by
            simp [pfun, Nat.succ_ne_zero, show ¬ h + 1 ≤ uAt v 0 by omega,
              show ¬ h + 1 ≤ uAt v 1 by omega, hhb]
          rw [ih', hp1]
          have hb_le_h : uAt v 1 ≤ h := by omega
          rcases eq_or_lt_of_le hb_le_h with heq | hgt
          · have hph : pfun k (uAt v 0) (uAt v 1) 0 0 h = 2 := by
              simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ uAt v 0 by omega,
                show h ≤ uAt v 1 by omega]
            rw [hph]
            have hx2 : 2 ≤ (v.blocks[h] : ℕ) :=
              two_le_of_eq_index hlt (U_getElem_lt_length hL1) (by rw [← heq]; exact hb1)
                (U_getElem_two hL1)
            have hle : (2 : ℕ+) ≤ v.blocks[h] := (two_le_iff_val _).mpr hx2
            rw [prefixStep_familyM_two, if_pos hle]
            omega
          · have hph : pfun k (uAt v 0) (uAt v 1) 0 0 h = h - uAt v 1 + 2 := by
              simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ uAt v 0 by omega,
                show ¬ h ≤ uAt v 1 by omega, show h ≤ uAt v 1 + k + 1 by omega]
            rw [hph]
            rw [prefixStep_familyM_mid k (by omega) (by omega)]
            omega

lemma maxPrefixLen_take_pfun (k : ℕ) (v : Comp)
    (hL : 2 ≤ (U v).length) {q : ℕ} (hqL : q < (U v).length) (hq1 : q + 1 < (U v).length)
    (a b d e : ℕ)
    (ha : uAt v 0 = a) (hb : uAt v 1 = b) (hd : uAt v q = d) (he : uAt v (q + 1) = e)
    (hleast : ∀ r < q, uAt v r < b + k + 1)
    (hge : b + k + 1 ≤ d) :
    ∀ h : ℕ, h ≤ v.length →
      maxPrefixLen (familyM k) (v.blocks.take h) = pfun k a b d e h := by
  have hL0 : 0 < (U v).length := by omega
  have hL1 : 1 < (U v).length := by omega
  have ha0 : a = (U v)[0] := by rw [← ha]; exact uAt_eq_getElem hL0
  have hb1 : b = (U v)[1] := by rw [← hb]; exact uAt_eq_getElem hL1
  have hd0 : d = (U v)[q] := by rw [← hd]; exact uAt_eq_getElem hqL
  have he0 : e = (U v)[q + 1] := by rw [← he]; exact uAt_eq_getElem hq1
  have hab : a < b := by rw [ha0, hb1]; exact U_getElem_lt (by omega) hL1
  have hde : d < e := by rw [hd0, he0]; exact U_getElem_lt (by omega) hq1
  have hd_len : d < v.blocks.length := by rw [hd0]; exact U_getElem_lt_length hqL
  have he_len : e < v.blocks.length := by rw [he0]; exact U_getElem_lt_length hq1
  have hd_add2 : d + 2 ≤ v.length := by rw [hd0]; exact U_getElem_add_two_le hqL
  have he_add2 : e + 2 ≤ v.length := by rw [he0]; exact U_getElem_add_two_le hq1
  intro h
  induction h with
  | zero =>
      intro _
      simp [pfun, maxPrefixLen_nil]
  | succ h ih =>
      intro hh
      have hh' : h + 1 ≤ v.blocks.length := by rw [← PosComposition.length_def]; exact hh
      have hlt : h < v.blocks.length := by omega
      by_cases hhb : h + 1 ≤ b + k + 1
      · have hbase := maxPrefixLen_take_le_b k v hL (h + 1) hh (by rw [hb]; exact hhb)
        rw [hbase, ha, hb]
        simp [pfun, hhb]
      · push_neg at hhb
        have ih' := ih (by omega)
        have hge_h : b + k + 1 ≤ h := by omega
        have htake : v.blocks.take (h + 1) = v.blocks.take h ++ [v.blocks[h]] :=
          List.take_succ_eq_append_getElem hlt
        rw [htake, maxPrefixLen_snoc]
        by_cases hld : h < d
        · -- b+k+1 ≤ h < d
          have hph : pfun k a b d e h = k + 3 := by
            by_cases hb1 : h ≤ b + k + 1
            · have heq : h = b + k + 1 := by omega
              rw [heq]
              have harith : b + k + 1 - b + 2 = k + 3 := by
                change b + (k + 1) - b + 2 = k + 3
                rw [Nat.add_sub_cancel_left]
              simp [pfun, harith, show b + k + 1 ≠ 0 by omega,
                show ¬ b + k + 1 ≤ a by omega, show ¬ b + k + 1 ≤ b by omega]
            · simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ a by omega, show ¬ h ≤ b by omega,
                hb1, show h ≤ d by omega]
          have hnot : h ∉ U v := by
            apply not_mem_U_between_threshold hqL hleast
            · omega
            · rw [hd]; exact hld
          have h2 : h + 2 ≤ v.length := by omega
          have hx : ¬ (2 : ℕ+) ≤ v.blocks[h] :=
            not_two_le_of_not_mem_U hlt (by omega) h2 hnot
          rw [ih', hph, prefixStep_familyM_k3, if_neg hx]
          have hnext : pfun k a b d e (h + 1) = k + 3 := by
            simp [pfun, show h + 1 ≠ 0 by omega, show ¬ h + 1 ≤ a by omega,
              show ¬ h + 1 ≤ b by omega, show ¬ h + 1 ≤ b + k + 1 by omega,
              show h + 1 ≤ d by omega]
          rw [hnext]
        · have hd_le_h : d ≤ h := by omega
          rcases eq_or_lt_of_le hd_le_h with h_eq_d | h_gt_d
          · -- h = d
            have hph : pfun k a b d e h = k + 3 := by
              by_cases hb1 : h ≤ b + k + 1
              · have heq : h = b + k + 1 := by omega
                rw [heq]
                have harith : b + k + 1 - b + 2 = k + 3 := by
                  change b + (k + 1) - b + 2 = k + 3
                  rw [Nat.add_sub_cancel_left]
                simp [pfun, harith, show b + k + 1 ≠ 0 by omega,
                  show ¬ b + k + 1 ≤ a by omega, show ¬ b + k + 1 ≤ b by omega]
              · simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ a by omega, show ¬ h ≤ b by omega,
                  hb1, show h ≤ d by omega]
            have hx2 : 2 ≤ (v.blocks[h] : ℕ) := by
              apply two_le_of_eq_index hlt (U_getElem_lt_length hqL)
              · rw [← h_eq_d, hd0]
              · exact U_getElem_two hqL
            have hle : (2 : ℕ+) ≤ v.blocks[h] := (two_le_iff_val _).mpr hx2
            rw [ih', hph, prefixStep_familyM_k3, if_pos hle]
            have hnext : pfun k a b d e (h + 1) = k + 4 := by
              simp [pfun, show h + 1 ≠ 0 by omega, show ¬ h + 1 ≤ a by omega,
                show ¬ h + 1 ≤ b by omega, show ¬ h + 1 ≤ b + k + 1 by omega,
                show ¬ h + 1 ≤ d by omega, show h + 1 ≤ e by omega]
            rw [hnext]
          · by_cases hlt_e' : h < e
            · -- d < h < e
              have hph : pfun k a b d e h = k + 4 := by
                simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ a by omega, show ¬ h ≤ b by omega,
                  show ¬ h ≤ b + k + 1 by omega, show ¬ h ≤ d by omega, show h ≤ e by omega]
              have hnot : h ∉ U v := by
                apply not_mem_U_between_adjacent (q := q) hq1
                · rw [← hd0]; omega
                · rw [← he0]; omega
              have h2 : h + 2 ≤ v.length := by omega
              have hx : ¬ (2 : ℕ+) ≤ v.blocks[h] :=
                not_two_le_of_not_mem_U hlt (by omega) h2 hnot
              rw [ih', hph, prefixStep_familyM_k4, if_neg hx]
              have hnext : pfun k a b d e (h + 1) = k + 4 := by
                simp [pfun, show h + 1 ≠ 0 by omega, show ¬ h + 1 ≤ a by omega,
                  show ¬ h + 1 ≤ b by omega, show ¬ h + 1 ≤ b + k + 1 by omega,
                  show ¬ h + 1 ≤ d by omega, show h + 1 ≤ e by omega]
              rw [hnext]
            · have he_le_h : e ≤ h := by omega
              rcases eq_or_lt_of_le he_le_h with h_eq_e | h_gt_e
              · -- h = e
                have hph : pfun k a b d e h = k + 4 := by
                  simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ a by omega,
                    show ¬ h ≤ b by omega, show ¬ h ≤ b + k + 1 by omega,
                    show ¬ h ≤ d by omega, show h ≤ e by omega]
                have hx2 : 2 ≤ (v.blocks[h] : ℕ) := by
                  apply two_le_of_eq_index hlt (U_getElem_lt_length hq1)
                  · rw [← h_eq_e, he0]
                  · exact U_getElem_two hq1
                have hle : (2 : ℕ+) ≤ v.blocks[h] := (two_le_iff_val _).mpr hx2
                rw [ih', hph, prefixStep_familyM_k4, if_pos hle]
                have hnext : pfun k a b d e (h + 1) = k + 5 := by
                  simp [pfun, show h + 1 = e + 1 by omega, show ¬ e < a by omega,
                    show ¬ e < b by omega, show ¬ e ≤ b + k by omega, show ¬ e < d by omega]
                rw [hnext]
              · by_cases h_eq_e1 : h = e + 1
                · -- h = e + 1
                  have hph : pfun k a b d e h = k + 5 := by
                    simp [pfun, h_eq_e1, show e + 1 ≠ 0 by omega, show ¬ e + 1 ≤ a by omega,
                      show ¬ e + 1 ≤ b by omega, show ¬ e + 1 ≤ b + k + 1 by omega,
                      show ¬ e + 1 ≤ d by omega, show ¬ e + 1 ≤ e by omega]
                  rw [ih', hph, prefixStep_familyM_k5]
                  have hnext : pfun k a b d e (h + 1) = k + 6 := by
                    simp [pfun, show h + 1 = e + 2 by omega, show ¬ e + 2 ≤ a by omega,
                      show ¬ e + 2 ≤ b by omega, show ¬ e + 2 ≤ b + k + 1 by omega,
                      show ¬ e + 2 ≤ d by omega, show ¬ e + 2 ≤ e by omega,
                      show e + 2 ≠ e + 1 by omega]
                  rw [hnext]
                · have h_gt_e1 : e + 1 < h := by omega
                  have hph : pfun k a b d e h = k + 6 := by
                    simp [pfun, show h ≠ 0 by omega, show ¬ h ≤ a by omega,
                      show ¬ h ≤ b by omega, show ¬ h ≤ b + k + 1 by omega,
                      show ¬ h ≤ d by omega, show ¬ h ≤ e by omega, show h ≠ e + 1 by omega]
                  rw [ih', hph, prefixStep_familyM_ge k (p := k + 6) (le_refl _)]
                  have hnext : pfun k a b d e (h + 1) = k + 6 := by
                    simp [pfun, show h + 1 ≠ 0 by omega, show ¬ h + 1 ≤ a by omega,
                      show ¬ h + 1 ≤ b by omega, show ¬ h + 1 ≤ b + k + 1 by omega,
                      show ¬ h + 1 ≤ d by omega, show ¬ h + 1 ≤ e by omega,
                      show h + 1 ≠ e + 1 by omega, show h ≠ e by omega]
                  rw [hnext]

/-! ### Last one positions and residuals of `M_k` -/

lemma lastOneIdx_familyM_le2 (k p : ℕ) (hp : p ≤ 2) :
    (lastOneIdx (familyM k) (first_familyM k) p).1 = 0 := by
  have hle := lastOneIdx_val_le (familyM k) (first_familyM k) p
  have hpart := part_lastOneIdx (familyM k) (first_familyM k) p
  have hlen : (familyM k).length = k + 6 := length_familyM k
  by_contra hne
  have hval : (lastOneIdx (familyM k) (first_familyM k) p).1 = 1 ∨
      (lastOneIdx (familyM k) (first_familyM k) p).1 = 2 := by omega
  rcases hval with h1 | h2
  · have heq : lastOneIdx (familyM k) (first_familyM k) p = ⟨1, by omega⟩ := Fin.ext h1
    rw [heq, part_familyM_one k (by omega)] at hpart
    exact absurd hpart (by decide)
  · have heq : lastOneIdx (familyM k) (first_familyM k) p = ⟨2, by omega⟩ := Fin.ext h2
    rw [heq, part_familyM_two k (by omega)] at hpart
    exact absurd hpart (by decide)

lemma lastOneIdx_familyM_mid (k : ℕ) (hk : 1 ≤ k) {p : ℕ} (hp1 : 3 ≤ p) (hp2 : p ≤ k + 2) :
    (lastOneIdx (familyM k) (first_familyM k) p).1 = p := by
  have hle := lastOneIdx_val_le (familyM k) (first_familyM k) p
  have hlen : (familyM k).length = k + 6 := length_familyM k
  have hpart : (familyM k).part ⟨p, by omega⟩ = 1 :=
    part_familyM_mid k hp1 hp2 (by omega)
  have hge := le_lastOneIdx (first_familyM k) (j := ⟨p, by omega⟩) (le_refl p) hpart
  have hge' : p ≤ (lastOneIdx (familyM k) (first_familyM k) p).1 := hge
  omega

lemma lastOneIdx_familyM_k3 (k : ℕ) (hk : 1 ≤ k) :
    (lastOneIdx (familyM k) (first_familyM k) (k + 3)).1 = k + 2 := by
  have hle := lastOneIdx_val_le (familyM k) (first_familyM k) (k + 3)
  have hpart := part_lastOneIdx (familyM k) (first_familyM k) (k + 3)
  have hlen : (familyM k).length = k + 6 := length_familyM k
  have hpartj : (familyM k).part ⟨k + 2, by omega⟩ = 1 :=
    part_familyM_mid k (by omega) (le_refl _) (by omega)
  have hge := le_lastOneIdx (first_familyM k) (j := ⟨k + 2, by omega⟩) (by change k + 2 ≤ k + 3; omega) hpartj
  have hge' : k + 2 ≤ (lastOneIdx (familyM k) (first_familyM k) (k + 3)).1 := hge
  by_contra hne
  have hval : (lastOneIdx (familyM k) (first_familyM k) (k + 3)).1 = k + 3 := by omega
  have heq : lastOneIdx (familyM k) (first_familyM k) (k + 3) = ⟨k + 3, by omega⟩ := Fin.ext hval
  rw [heq, part_familyM_k3 k (by omega)] at hpart
  exact absurd hpart (by decide)

lemma lastOneIdx_familyM_k4 (k : ℕ) (hk : 1 ≤ k) :
    (lastOneIdx (familyM k) (first_familyM k) (k + 4)).1 = k + 2 := by
  have hle := lastOneIdx_val_le (familyM k) (first_familyM k) (k + 4)
  have hpart := part_lastOneIdx (familyM k) (first_familyM k) (k + 4)
  have hlen : (familyM k).length = k + 6 := length_familyM k
  have hpartj : (familyM k).part ⟨k + 2, by omega⟩ = 1 :=
    part_familyM_mid k (by omega) (le_refl _) (by omega)
  have hge := le_lastOneIdx (first_familyM k) (j := ⟨k + 2, by omega⟩) (by change k + 2 ≤ k + 4; omega) hpartj
  have hge' : k + 2 ≤ (lastOneIdx (familyM k) (first_familyM k) (k + 4)).1 := hge
  by_contra hne
  have hval : (lastOneIdx (familyM k) (first_familyM k) (k + 4)).1 = k + 3 ∨
      (lastOneIdx (familyM k) (first_familyM k) (k + 4)).1 = k + 4 := by omega
  rcases hval with h3 | h4
  · have heq : lastOneIdx (familyM k) (first_familyM k) (k + 4) = ⟨k + 3, by omega⟩ := Fin.ext h3
    rw [heq, part_familyM_k3 k (by omega)] at hpart
    exact absurd hpart (by decide)
  · have heq : lastOneIdx (familyM k) (first_familyM k) (k + 4) = ⟨k + 4, by omega⟩ := Fin.ext h4
    rw [heq, part_familyM_k4 k (by omega)] at hpart
    exact absurd hpart (by decide)

lemma lastOneIdx_familyM_ge (k : ℕ) {p : ℕ} (hp : k + 5 ≤ p) :
    (lastOneIdx (familyM k) (first_familyM k) p).1 = k + 5 := by
  have hle := lastOneIdx_val_le (familyM k) (first_familyM k) p
  have hlt := (lastOneIdx (familyM k) (first_familyM k) p).isLt
  have hlen : (familyM k).length = k + 6 := length_familyM k
  have hpartj : (familyM k).part ⟨k + 5, by omega⟩ = 1 :=
    part_familyM_k5 k (by omega)
  have hge := le_lastOneIdx (first_familyM k) (j := ⟨k + 5, by omega⟩) (by change k + 5 ≤ p; omega) hpartj
  have hge' : k + 5 ≤ (lastOneIdx (familyM k) (first_familyM k) p).1 := hge
  omega

/-- `R0 k = 2 2 1^k 2 2 1`, the residual for prefix lengths `≤ 2`. -/
abbrev R0 (k : ℕ) : List ℕ+ := [2, 2] ++ (List.replicate k 1 ++ [2, 2, 1])

/-- `R1 k p = 1^{k+2-p} 2 2 1`, the residual for prefix lengths `3 ≤ p ≤ k+2`. -/
abbrev R1 (k p : ℕ) : List ℕ+ := List.replicate (k + 2 - p) 1 ++ [2, 2, 1]

/-- `R2 = 2 2 1`, the residual for prefix lengths `k+3 ≤ p ≤ k+4`. -/
abbrev R2 : List ℕ+ := [2, 2, 1]

lemma residual_le2 (k p : ℕ) (hp : p ≤ 2) :
    (familyM k).blocks.drop
        ((familyM k).length - localSuffixLen (familyM k) (first_familyM k) p) = R0 k := by
  rw [sub_localSuffixLen_eq, lastOneIdx_familyM_le2 k p hp]
  simp [R0, blocks_familyM]

lemma residual_mid (k : ℕ) (hk : 1 ≤ k) {p : ℕ} (hp1 : 3 ≤ p) (hp2 : p ≤ k + 2) :
    (familyM k).blocks.drop
        ((familyM k).length - localSuffixLen (familyM k) (first_familyM k) p) = R1 k p := by
  rw [sub_localSuffixLen_eq, lastOneIdx_familyM_mid k hk hp1 hp2]
  rw [blocks_familyM, List.append_assoc]
  rw [show p + 1 = List.length ([1, 2, 2] : List ℕ+) + (p - 2) from by
    simp only [List.length_cons, List.length_nil]; omega]
  rw [List.drop_length_add_append]
  rw [List.drop_append_of_le_length (by simp only [List.length_replicate]; omega),
    List.drop_replicate]
  have hnum : k - (p - 2) = k + 2 - p := by omega
  rw [hnum]

lemma residual_k3k4 (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (hp1 : k + 3 ≤ p) (hp2 : p ≤ k + 4) :
    (familyM k).blocks.drop
        ((familyM k).length - localSuffixLen (familyM k) (first_familyM k) p) = R2 := by
  have hzero : (lastOneIdx (familyM k) (first_familyM k) p).1 = k + 2 := by
    rcases eq_or_lt_of_le hp1 with h3 | h3'
    · rw [← h3]; exact lastOneIdx_familyM_k3 k hk
    · have : p = k + 4 := by omega
      rw [this]; exact lastOneIdx_familyM_k4 k hk
  rw [sub_localSuffixLen_eq, hzero, blocks_familyM, List.append_assoc]
  rw [show k + 3 = List.length ([1, 2, 2] : List ℕ+) + k from by
    simp only [List.length_cons, List.length_nil]; omega]
  rw [List.drop_length_add_append]
  rw [List.drop_append_of_le_length (by simp only [List.length_replicate]; omega),
    List.drop_replicate]
  simp [R2]

lemma residual_ge (k : ℕ) {p : ℕ} (hp : k + 5 ≤ p) :
    (familyM k).blocks.drop
        ((familyM k).length - localSuffixLen (familyM k) (first_familyM k) p) = [] := by
  rw [sub_localSuffixLen_eq, lastOneIdx_familyM_ge k hp]
  rw [show k + 5 + 1 = (familyM k).length from by rw [length_familyM]]
  exact List.drop_eq_nil_of_le (le_refl _)

/-! ### Building dominated subwords from positions -/

lemma getD_eq_getElem_of_lt {l : List ℕ+} {i : ℕ} {d : ℕ+} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma domSub_of_positions {l : List ℕ+} {v : Comp} {h : ℕ}
    (p : Fin l.length → ℕ)
    (hp1 : ∀ i, h ≤ p i)
    (hp2 : ∀ i, p i < v.blocks.length)
    (hpmono : ∀ i j, i < j → p i < p j)
    (hple : ∀ i, (l.get i : ℕ) ≤ (v.blocks.getD (p i) 1 : ℕ)) :
    Order.DominatedSubword (· ≤ ·) l (v.blocks.drop h) := by
  rw [Order.dominatedSubword_iff_exists_strictMono]
  have hlen : (v.blocks.drop h).length = v.blocks.length - h := List.length_drop
  refine ⟨fun i => ⟨p i - h, by rw [hlen]; have h1 := hp1 i; have h2 := hp2 i; omega⟩, ?_, ?_⟩
  · intro i j hij
    have hlt := hpmono i j hij
    have h1 := hp1 i
    have h2 := hp1 j
    simp only [Fin.lt_def]
    omega
  · intro i
    have hget : (v.blocks.drop h)[p i - h]'(by rw [hlen]; have h1 := hp1 i; have h2 := hp2 i; omega) =
        v.blocks.getD (p i) 1 := by
      rw [getD_eq_getElem_of_lt (hp2 i), List.getElem_drop]
      congr 1
      have h1 := hp1 i
      omega
    rw [List.get_eq_getElem, List.get_eq_getElem, hget]
    exact (PNat.coe_le_coe (l.get i) (v.blocks.getD (p i) 1)).mpr (hple i)

lemma length_R0 (k : ℕ) : (R0 k).length = k + 5 := by
  simp only [R0, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Positions of the residual `R0 k` when `M_k` embeds into `v`. -/
lemma R0_getElem_zero (k : ℕ) : (R0 k)[0]'(by rw [length_R0]; omega) = 2 := by
  simp [R0]

lemma R0_getElem_one (k : ℕ) : (R0 k)[1]'(by rw [length_R0]; omega) = 2 := by
  simp [R0]

lemma R0_getElem_mid (k i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ k + 1) :
    (R0 k)[i]'(by rw [length_R0]; omega) = 1 := by
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil, List.length_replicate]; omega)]
  rw [List.getElem_replicate]

lemma R0_getElem_k2 (k : ℕ) : (R0 k)[k + 2]'(by rw [length_R0]; omega) = 2 := by
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil, List.length_replicate]; omega)]
  have hidx : k + 2 - [2, 2].length - (List.replicate k 1).length = 0 := by
    simp only [List.length_cons, List.length_nil, List.length_replicate]; omega
  simp [hidx]

lemma R0_getElem_k3 (k : ℕ) : (R0 k)[k + 3]'(by rw [length_R0]; omega) = 2 := by
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil, List.length_replicate]; omega)]
  have hidx : k + 3 - [2, 2].length - (List.replicate k 1).length = 1 := by
    simp only [List.length_cons, List.length_nil, List.length_replicate]; omega
  simp [hidx]

lemma R0_getElem_k4 (k : ℕ) : (R0 k)[k + 4]'(by rw [length_R0]; omega) = 1 := by
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil, List.length_replicate]; omega)]
  have hidx : k + 4 - [2, 2].length - (List.replicate k 1).length = 2 := by
    simp only [List.length_cons, List.length_nil, List.length_replicate]; omega
  simp [hidx]

lemma length_R2 : R2.length = 3 := rfl

lemma R2_getElem_zero : R2[0]'(by rw [length_R2]; omega) = 2 := by simp [R2]
lemma R2_getElem_one : R2[1]'(by rw [length_R2]; omega) = 2 := by simp [R2]
lemma R2_getElem_two : R2[2]'(by rw [length_R2]; omega) = 1 := by simp [R2]

lemma length_R1 (k p : ℕ) : (R1 k p).length = k + 2 - p + 3 := by
  simp [R1, List.length_append]

lemma R1_getElem_left {k p i : ℕ} (hi : i < k + 2 - p) :
    (R1 k p)[i]'(by rw [length_R1]; omega) = 1 := by
  simp only [R1]
  rw [List.getElem_append_left (by simpa only [List.length_replicate] using hi)]
  rw [List.getElem_replicate]

lemma R1_getElem_r {k p : ℕ} :
    (R1 k p)[k + 2 - p]'(by rw [length_R1]; omega) = 2 := by
  simp only [R1]
  rw [List.getElem_append_right (by simp only [List.length_replicate]; exact le_rfl)]
  simp

lemma R1_getElem_r1 {k p : ℕ} :
    (R1 k p)[k + 2 - p + 1]'(by rw [length_R1]; omega) = 2 := by
  simp only [R1]
  rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
  simp

lemma R1_getElem_r2 {k p : ℕ} :
    (R1 k p)[k + 2 - p + 2]'(by rw [length_R1]; omega) = 1 := by
  simp only [R1]
  rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
  simp

lemma uAt_mem_U {v : Comp} {i : ℕ} (hi : i < (U v).length) : uAt v i ∈ U v := by
  rw [uAt_eq_getElem hi]; exact List.getElem_mem hi

lemma uAt_add_two_le {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    uAt v i + 2 ≤ v.length := by
  rw [uAt_eq_getElem hi]; exact U_getElem_add_two_le hi

lemma uAt_one_le {v : Comp} {i : ℕ} (hi : i < (U v).length) : 1 ≤ uAt v i := by
  rw [uAt_eq_getElem hi]; exact U_getElem_one_le hi

lemma uAt_two_le_val {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    2 ≤ (v.blocks[uAt v i]'(by
      have h := uAt_add_two_le hi
      rw [PosComposition.length_def] at h; omega) : ℕ) :=
  two_le_of_mem_U (uAt_mem_U hi)

lemma uAt_lt_of_lt {v : Comp} {i j : ℕ} (hij : i < j) (hj : j < (U v).length) :
    uAt v i < uAt v j := by
  have hi : i < (U v).length := by omega
  rw [uAt_eq_getElem hi, uAt_eq_getElem hj]
  exact U_getElem_lt hij hj

lemma uAt_lt_length {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    uAt v i < v.blocks.length := by
  have h := uAt_add_two_le hi
  rw [PosComposition.length_def] at h; omega

/-- Positions for the residual `R0 k` in a suffix starting before `α`. -/
def posR0 (k α B C D : ℕ) (i : Fin (R0 k).length) : ℕ :=
  if i.1 = 0 then α
  else if i.1 = 1 then B
  else if i.1 ≤ k + 1 then B + (i.1 - 1)
  else if i.1 = k + 2 then C
  else if i.1 = k + 3 then D
  else D + 1

lemma posR0_mono (k α B C D : ℕ) (hαB : α < B) (hBC : B + k + 1 ≤ C) (hCD : C < D) :
    ∀ i j : Fin (R0 k).length, i < j → posR0 k α B C D i < posR0 k α B C D j := by
  intro i j hij
  have hi : i.1 < k + 5 := lt_of_lt_of_eq i.isLt (length_R0 k)
  have hj : j.1 < k + 5 := lt_of_lt_of_eq j.isLt (length_R0 k)
  have hij' : i.1 < j.1 := hij
  simp only [posR0]
  split_ifs <;> omega

lemma posR0_bounds (k α B C D n : ℕ) (hk : 1 ≤ k) (hαB : α < B) (hBC : B + k + 1 ≤ C)
    (hCD : C < D) (hαn : α + 2 ≤ n) (hBn : B + 2 ≤ n) (hCn : C + 2 ≤ n) (hDn : D + 2 ≤ n) :
    ∀ i : Fin (R0 k).length, α ≤ posR0 k α B C D i ∧ posR0 k α B C D i < n := by
  intro i
  have hi : i.1 < k + 5 := lt_of_lt_of_eq i.isLt (length_R0 k)
  simp only [posR0]
  split_ifs <;> omega

lemma getElem_value_of_eq {α : Type*} {l : List α} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i = j) (v : α) (hv : l[j]'hj = v) : l[i]'hi = v := by
  have h1 : l[i]? = some (l[i]'hi) := List.getElem?_eq_getElem hi
  have h2 : l[j]? = some (l[j]'hj) := List.getElem?_eq_getElem hj
  have h12 : l[i]? = l[j]? := by rw [hij]
  rw [h1, h2] at h12
  have heq := Option.some.inj h12
  rw [heq]; exact hv

lemma uAt_two_le_getD {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    2 ≤ (v.blocks.getD (uAt v i) 1 : ℕ) := by
  rw [getD_eq_getElem_of_lt (uAt_lt_length hi)]
  exact uAt_two_le_val hi

lemma blocks_getD_pos {v : Comp} {j : ℕ} (h : j < v.blocks.length) :
    1 ≤ (v.blocks.getD j 1 : ℕ) := by
  rw [getD_eq_getElem_of_lt h]
  exact (v.blocks[j]'h).pos

lemma domSub_R0_of_U (k : ℕ) (hk : 1 ≤ k) {v : Comp} {iB iC : ℕ}
    (hB : iB < (U v).length) (hC : iC + 1 < (U v).length)
    (h2 : 1 < iB) (hlt : iB < iC) (hgap : uAt v iB + k + 1 ≤ uAt v iC)
    {h : ℕ} (hh : h ≤ uAt v 1) :
    Order.DominatedSubword (· ≤ ·) (R0 k) (v.blocks.drop h) := by
  have hL1 : 1 < (U v).length := by omega
  have hLC : iC < (U v).length := by omega
  have hαB : uAt v 1 < uAt v iB := uAt_lt_of_lt h2 hB
  have hCD : uAt v iC < uAt v (iC + 1) := uAt_lt_of_lt (Nat.lt_succ_self iC) hC
  have hαn := uAt_add_two_le hL1
  have hBn := uAt_add_two_le hB
  have hCn := uAt_add_two_le hLC
  have hDn := uAt_add_two_le hC
  let p : Fin (R0 k).length → ℕ :=
    posR0 k (uAt v 1) (uAt v iB) (uAt v iC) (uAt v (iC + 1))
  have hb := posR0_bounds k (uAt v 1) (uAt v iB) (uAt v iC) (uAt v (iC + 1)) v.length
    hk hαB hgap hCD hαn hBn hCn hDn
  refine domSub_of_positions p (fun i => ?_) (fun i => ?_)
    (fun i j hij => posR0_mono k _ _ _ _ hαB hgap hCD i j hij) (fun i => ?_)
  · have hbi := (hb i).1
    simp only [p]
    omega
  · have hbi := (hb i).2
    simp only [p]
    exact hbi
  · have hlen : i.1 < (R0 k).length := i.isLt
    have hi5 : i.1 < k + 5 := by have h := i.isLt; have he := length_R0 k; omega
    simp only [List.get_eq_getElem]
    simp only [p, posR0]
    split_ifs with h0 h1 hmid hk2 hk3
    · have hget : ((R0 k)[i.1]'hlen : ℕ) = 2 := by
        have hP : (R0 k)[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R0]; omega) h0 2 (R0_getElem_zero k)
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hL1
    · have hget : ((R0 k)[i.1]'hlen : ℕ) = 2 := by
        have hP : (R0 k)[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R0]; omega) h1 2 (R0_getElem_one k)
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hB
    · have hget : ((R0 k)[i.1]'hlen : ℕ) = 1 := by
        have hP : (R0 k)[i.1]'hlen = (1 : ℕ+) :=
          getElem_value_of_eq hlen hlen rfl 1 (R0_getElem_mid k i.1 (by omega) hmid)
        rw [hP]; rfl
      rw [hget]
      exact blocks_getD_pos (by rw [← PosComposition.length_def]; omega)
    · have hik : i.1 = k + 2 := by omega
      have hget : ((R0 k)[i.1]'hlen : ℕ) = 2 := by
        have hP : (R0 k)[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R0]; omega) hik 2 (R0_getElem_k2 k)
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hLC
    · have hik : i.1 = k + 3 := by omega
      have hget : ((R0 k)[i.1]'hlen : ℕ) = 2 := by
        have hP : (R0 k)[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R0]; omega) hik 2 (R0_getElem_k3 k)
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hC
    · have hik : i.1 = k + 4 := by omega
      have hget : ((R0 k)[i.1]'hlen : ℕ) = 1 := by
        have hP : (R0 k)[i.1]'hlen = (1 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R0]; omega) hik 1 (R0_getElem_k4 k)
        rw [hP]; rfl
      rw [hget]
      exact blocks_getD_pos (by rw [← PosComposition.length_def]; omega)

def posR2 (Z W : ℕ) (i : Fin R2.length) : ℕ :=
  if i.1 = 0 then Z else if i.1 = 1 then W else W + 1

lemma posR2_mono (Z W : ℕ) (hZW : Z < W) :
    ∀ i j : Fin R2.length, i < j → posR2 Z W i < posR2 Z W j := by
  intro i j hij
  have hi : i.1 < 3 := i.isLt
  have hj : j.1 < 3 := j.isLt
  have hij' : i.1 < j.1 := hij
  simp only [posR2]
  split_ifs <;> omega

lemma posR2_bounds (Z W n : ℕ) (hZW : Z < W) (hZn : Z + 2 ≤ n) (hWn : W + 2 ≤ n) :
    ∀ i : Fin R2.length, Z ≤ posR2 Z W i ∧ posR2 Z W i < n := by
  intro i
  have hi : i.1 < 3 := i.isLt
  simp only [posR2]
  split_ifs <;> omega

lemma domSub_R2_of_U {v : Comp} {h : ℕ} (hL : 2 ≤ (U v).length)
    (hh : h ≤ uAt v ((U v).length - 2)) :
    Order.DominatedSubword (· ≤ ·) R2 (v.blocks.drop h) := by
  have hL0 : (U v).length - 2 < (U v).length := by omega
  have hL1 : (U v).length - 1 < (U v).length := by omega
  have hZW : uAt v ((U v).length - 2) < uAt v ((U v).length - 1) :=
    uAt_lt_of_lt (by omega) hL1
  have hZn := uAt_add_two_le hL0
  have hWn := uAt_add_two_le hL1
  let Z := uAt v ((U v).length - 2)
  let W := uAt v ((U v).length - 1)
  let p : Fin R2.length → ℕ := posR2 Z W
  have hb := posR2_bounds Z W v.length hZW hZn hWn
  refine domSub_of_positions p (fun i => ?_) (fun i => ?_)
    (fun i j hij => posR2_mono Z W hZW i j hij) (fun i => ?_)
  · have hbi := (hb i).1
    simp only [p]
    omega
  · have hbi := (hb i).2
    simp only [p]
    exact hbi
  · have hlen : i.1 < R2.length := i.isLt
    have hi3 : i.1 < 3 := i.isLt
    simp only [List.get_eq_getElem]
    simp only [p, posR2]
    split_ifs with h0 h1
    · have hget : (R2[i.1]'hlen : ℕ) = 2 := by
        have hP : R2[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by decide) h0 2 R2_getElem_zero
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hL0
    · have hget : (R2[i.1]'hlen : ℕ) = 2 := by
        have hP : R2[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by decide) h1 2 R2_getElem_one
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hL1
    · have h2 : i.1 = 2 := by omega
      have hget : (R2[i.1]'hlen : ℕ) = 1 := by
        have hP : R2[i.1]'hlen = (1 : ℕ+) :=
          getElem_value_of_eq hlen (by decide) h2 1 R2_getElem_two
        rw [hP]; rfl
      rw [hget]
      exact blocks_getD_pos (by rw [← PosComposition.length_def]; omega)

def posR1 (k p h C D : ℕ) (i : Fin (R1 k p).length) : ℕ :=
  if i.1 < k + 2 - p then h + i.1
  else if i.1 = k + 2 - p then C
  else if i.1 = k + 2 - p + 1 then D
  else D + 1

lemma posR1_mono (k p h C D : ℕ) (hrC : h + (k + 2 - p) ≤ C) (hCD : C < D) :
    ∀ i j : Fin (R1 k p).length, i < j → posR1 k p h C D i < posR1 k p h C D j := by
  intro i j hij
  have hi : i.1 < k + 2 - p + 3 := by
    have h := i.isLt; have e := length_R1 k p; omega
  have hj : j.1 < k + 2 - p + 3 := by
    have h := j.isLt; have e := length_R1 k p; omega
  have hij' : i.1 < j.1 := hij
  simp only [posR1]
  split_ifs <;> omega

lemma posR1_bounds (k p h C D n : ℕ) (hrC : h + (k + 2 - p) ≤ C) (hCD : C < D)
    (hCn : C + 2 ≤ n) (hDn : D + 2 ≤ n) :
    ∀ i : Fin (R1 k p).length, h ≤ posR1 k p h C D i ∧ posR1 k p h C D i < n := by
  intro i
  have hi : i.1 < k + 2 - p + 3 := by
    have h := i.isLt; have e := length_R1 k p; omega
  simp only [posR1]
  split_ifs <;> omega

lemma domSub_R1_of_U (k : ℕ) (hk : 1 ≤ k) {v : Comp} {iB iC : ℕ}
    (hB : iB < (U v).length) (hC : iC + 1 < (U v).length)
    (h2 : 1 < iB) (hlt : iB < iC) (hgap : uAt v iB + k + 1 ≤ uAt v iC)
    {h : ℕ} (hh1 : uAt v 1 < h) (hh2 : h ≤ uAt v 1 + k) :
    Order.DominatedSubword (· ≤ ·) (R1 k (h - uAt v 1 + 2)) (v.blocks.drop h) := by
  have hL1 : 1 < (U v).length := by omega
  have hLC : iC < (U v).length := by omega
  have hαB : uAt v 1 < uAt v iB := uAt_lt_of_lt h2 hB
  have hCD : uAt v iC < uAt v (iC + 1) := uAt_lt_of_lt (Nat.lt_succ_self iC) hC
  have hCn := uAt_add_two_le hLC
  have hDn := uAt_add_two_le hC
  let pp := h - uAt v 1 + 2
  have hrC : h + (k + 2 - pp) ≤ uAt v iC := by
    have hr : k + 2 - pp = uAt v 1 + k - h := by omega
    rw [hr]; omega
  let p : Fin (R1 k pp).length → ℕ := posR1 k pp h (uAt v iC) (uAt v (iC + 1))
  have hb := posR1_bounds k pp h (uAt v iC) (uAt v (iC + 1)) v.length hrC hCD hCn hDn
  refine domSub_of_positions p (fun i => ?_) (fun i => ?_)
    (fun i j hij => posR1_mono k pp h _ _ hrC hCD i j hij) (fun i => ?_)
  · have hbi := (hb i).1
    simp only [p]
    omega
  · have hbi := (hb i).2
    simp only [p]
    exact hbi
  · have hlen : i.1 < (R1 k pp).length := i.isLt
    have hiR : i.1 < k + 2 - pp + 3 := by
      have h := i.isLt; have e := length_R1 k pp; omega
    simp only [List.get_eq_getElem]
    simp only [p, posR1]
    split_ifs with hlt1 heq1 heq2
    · have hget : ((R1 k pp)[i.1]'hlen : ℕ) = 1 := by
        have hP : (R1 k pp)[i.1]'hlen = (1 : ℕ+) :=
          getElem_value_of_eq hlen hlen rfl 1 (R1_getElem_left hlt1)
        rw [hP]; rfl
      rw [hget]
      exact blocks_getD_pos (by rw [← PosComposition.length_def]; omega)
    · have hget : ((R1 k pp)[i.1]'hlen : ℕ) = 2 := by
        have hP : (R1 k pp)[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R1]; omega) heq1 2 (R1_getElem_r (k := k) (p := pp))
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hLC
    · have hget : ((R1 k pp)[i.1]'hlen : ℕ) = 2 := by
        have hP : (R1 k pp)[i.1]'hlen = (2 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R1]; omega) heq2 2
            (R1_getElem_r1 (k := k) (p := pp))
        rw [hP]; rfl
      rw [hget]
      exact uAt_two_le_getD hC
    · have h2' : i.1 = k + 2 - pp + 2 := by omega
      have hget : ((R1 k pp)[i.1]'hlen : ℕ) = 1 := by
        have hP : (R1 k pp)[i.1]'hlen = (1 : ℕ+) :=
          getElem_value_of_eq hlen (by rw [length_R1]; omega) h2' 1
            (R1_getElem_r2 (k := k) (p := pp))
        rw [hP]; rfl
      rw [hget]
      exact blocks_getD_pos (by rw [← PosComposition.length_def]; omega)

lemma blocks_familyM_eq_cons_R0 (k : ℕ) :
    (familyM k).blocks = (1 : ℕ+) :: R0 k := by
  rw [blocks_familyM]
  simp only [R0]
  rw [List.append_assoc]
  rfl

lemma compLe_familyM_of_crit (k : ℕ) (hk : 1 ≤ k) {v : Comp} (hc : Crit k v) :
    compLe (familyM k) v := by
  obtain ⟨⟨bIdx, cIdx, hb2, hbc, hc2, hgap⟩, hL5, hC2⟩ := hc
  have hL : 5 ≤ (U v).length := hL5
  have hB : bIdx < (U v).length := by omega
  have hC : cIdx + 1 < (U v).length := by omega
  have h2 : 1 < bIdx := by omega
  have hh : 1 ≤ uAt v 1 := uAt_one_le (by omega)
  have hdom : Order.DominatedSubword (· ≤ ·) (R0 k) (v.blocks.drop 1) :=
    domSub_R0_of_U k hk hB hC h2 hbc hgap hh
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil v.nonempty
  have hdom' : Order.DominatedSubword (· ≤ ·) (R0 k) t := by
    simpa [ht] using hdom
  have h1a : (1 : ℕ+) ≤ a := PNat.one_le a
  have hcons : Order.DominatedSubword (· ≤ ·) ((1 : ℕ+) :: R0 k) (a :: t) :=
    Order.DominatedSubword.cons₂ h1a hdom'
  change Order.DominatedSubword (· ≤ ·) (familyM k).blocks v.blocks
  rw [blocks_familyM_eq_cons_R0 k, ht]
  exact hcons

lemma add_sub_arith (b k : ℕ) : b + k + 1 - b + 2 = k + 3 := by
  change b + (k + 1) - b + 2 = k + 3
  rw [Nat.add_sub_cancel_left]

lemma uAt_le_of_le {v : Comp} {i j : ℕ} (hij : i ≤ j) (hj : j < (U v).length) :
    uAt v i ≤ uAt v j := by
  have hi : i < (U v).length := by omega
  rw [uAt_eq_getElem hi, uAt_eq_getElem hj]
  exact U_getElem_le hij hj

lemma isProlific_of_crit (k : ℕ) (hk : 1 ≤ k) {v : Comp} (hc : Crit k v) :
    IsProlific (familyM k) v := by
  obtain ⟨⟨bIdx, cIdx, hb2, hbc, hc2, hgap⟩, hL5, hC2⟩ := hc
  have hL : 5 ≤ (U v).length := hL5
  have hL1 : 1 < (U v).length := by omega
  have hab : uAt v 0 < uAt v 1 := uAt_lt_of_lt (show 0 < 1 by omega) hL1
  have hB : bIdx < (U v).length := by omega
  have hC : cIdx + 1 < (U v).length := by omega
  have h2 : 1 < bIdx := by omega
  let P : ℕ → Prop := fun i => i < (U v).length ∧ uAt v 1 + k + 1 ≤ uAt v i
  have hex : ∃ i, P i := by
    refine ⟨(U v).length - 3, by omega, ?_⟩
    exact hC2
  let q := Nat.find hex
  have hqP : P q := Nat.find_spec hex
  have hqL : q < (U v).length := hqP.1
  have hq_ge : uAt v 1 + k + 1 ≤ uAt v q := hqP.2
  have hq_least : ∀ r < q, uAt v r < uAt v 1 + k + 1 := by
    intro r hr
    have hnot : ¬ P r := Nat.find_min hex hr
    have hrL : r < (U v).length := by omega
    have hnr : ¬ (uAt v 1 + k + 1 ≤ uAt v r) := fun h => hnot ⟨hrL, h⟩
    omega
  have hq_le : q ≤ (U v).length - 3 := Nat.find_min' hex ⟨by omega, hC2⟩
  have hq1 : q + 1 < (U v).length := by omega
  have hmax := maxPrefixLen_take_pfun k v (by omega) hqL hq1 (uAt v 0) (uAt v 1) (uAt v q)
    (uAt v (q + 1)) rfl rfl rfl rfl hq_least hq_ge
  rw [isProlific_iff_gap (familyM k) (first_familyM k) v]
  refine ⟨compLe_familyM_of_crit k hk ⟨⟨bIdx, cIdx, hb2, hbc, hc2, hgap⟩, hL5, hC2⟩, fun h => ?_⟩
  have hhle : h.1 ≤ v.length := by omega
  have hp := hmax h.1 hhle
  by_cases hb_le : h.1 ≤ uAt v 1
  · have hp2 : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 ≤ 2 := by
      by_cases h0 : h.1 = 0
      · simp only [pfun, if_pos h0]; omega
      · by_cases ha : h.1 ≤ uAt v 0
        · simp only [pfun, if_neg h0, if_pos ha]; omega
        · simp only [pfun, if_neg h0, if_neg ha, if_pos hb_le]; omega
    have hp2' : maxPrefixLen (familyM k) (v.blocks.take h.1) ≤ 2 := by
      rw [hp]; exact hp2
    rw [residual_le2 k _ hp2']
    exact domSub_R0_of_U k hk hB hC h2 hbc hgap hb_le
  · have hb_lt : uAt v 1 < h.1 := lt_of_not_ge hb_le
    by_cases hbk : h.1 ≤ uAt v 1 + k
    · have h0 : h.1 ≠ 0 := by omega
      have hnota : ¬ h.1 ≤ uAt v 0 := by omega
      have hle : h.1 ≤ uAt v 1 + k + 1 := by omega
      have hp_eq : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 =
          h.1 - uAt v 1 + 2 := by
        simp only [pfun, if_neg h0, if_neg hnota, if_neg hb_le, if_pos hle]
      have hpm : maxPrefixLen (familyM k) (v.blocks.take h.1) = h.1 - uAt v 1 + 2 := by
        rw [hp]; exact hp_eq
      rw [hpm]
      rw [residual_mid k hk (by omega) (by omega)]
      exact domSub_R1_of_U k hk hB hC h2 hbc hgap hb_lt hbk
    · have hthr_lt : uAt v 1 + k < h.1 := lt_of_not_ge hbk
      have hthr_le : uAt v 1 + k + 1 ≤ h.1 := by omega
      by_cases hthr_eq : h.1 = uAt v 1 + k + 1
      · have h0 : h.1 ≠ 0 := by omega
        have hnota : ¬ h.1 ≤ uAt v 0 := by omega
        have hle : h.1 ≤ uAt v 1 + k + 1 := by omega
        have hp_eq : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 = k + 3 := by
          simp only [pfun, if_neg h0, if_neg hnota, if_neg hb_le, if_pos hle]
          rw [hthr_eq]
          exact add_sub_arith (uAt v 1) k
        have hpm : maxPrefixLen (familyM k) (v.blocks.take h.1) = k + 3 := by
          rw [hp]; exact hp_eq
        rw [hpm]
        rw [residual_k3k4 k hk (k + 3) (by omega) (by omega)]
        apply domSub_R2_of_U (h := h.1) (hL := by omega)
        have hleL3 : h.1 ≤ uAt v ((U v).length - 3) := by
          rw [hthr_eq]; exact hC2
        have hlt : uAt v ((U v).length - 3) < uAt v ((U v).length - 2) :=
          uAt_lt_of_lt (by omega) (by omega)
        omega
      · have hthr_gt : uAt v 1 + k + 1 < h.1 := lt_of_le_of_ne hthr_le (Ne.symm hthr_eq)
        have hnot_le : ¬ h.1 ≤ uAt v 1 + k + 1 := by omega
        by_cases hd : h.1 ≤ uAt v q
        · have h0 : h.1 ≠ 0 := by omega
          have hnota : ¬ h.1 ≤ uAt v 0 := by omega
          have hp_eq : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 = k + 3 := by
            simp only [pfun, if_neg h0, if_neg hnota, if_neg hb_le, if_neg hnot_le, if_pos hd]
          have hpm : maxPrefixLen (familyM k) (v.blocks.take h.1) = k + 3 := by
            rw [hp]; exact hp_eq
          rw [hpm]
          rw [residual_k3k4 k hk (k + 3) (by omega) (by omega)]
          apply domSub_R2_of_U (h := h.1) (hL := by omega)
          have hqd : uAt v q ≤ uAt v ((U v).length - 3) :=
            uAt_le_of_le hq_le (by omega)
          have hlt : uAt v ((U v).length - 3) < uAt v ((U v).length - 2) :=
            uAt_lt_of_lt (by omega) (by omega)
          omega
        · have hd_lt : uAt v q < h.1 := lt_of_not_ge hd
          by_cases he : h.1 ≤ uAt v (q + 1)
          · have h0 : h.1 ≠ 0 := by omega
            have hnota : ¬ h.1 ≤ uAt v 0 := by omega
            have hp_eq : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 = k + 4 := by
              simp only [pfun, if_neg h0, if_neg hnota, if_neg hb_le, if_neg hnot_le, if_neg hd, if_pos he]
            have hpm : maxPrefixLen (familyM k) (v.blocks.take h.1) = k + 4 := by
              rw [hp]; exact hp_eq
            rw [hpm]
            rw [residual_k3k4 k hk (k + 4) (by omega) (by omega)]
            apply domSub_R2_of_U (h := h.1) (hL := by omega)
            have heq2 : uAt v (q + 1) ≤ uAt v ((U v).length - 2) :=
              uAt_le_of_le (by omega) (by omega)
            omega
          · have he_lt : uAt v (q + 1) < h.1 := lt_of_not_ge he
            have hne : ¬ h.1 ≤ uAt v (q + 1) := he
            have hp_ge : k + 5 ≤ pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 := by
              by_cases heq : h.1 = uAt v (q + 1) + 1
              · have hval : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 = k + 5 := by
                  have h0 : h.1 ≠ 0 := by omega
                  have hnota : ¬ h.1 ≤ uAt v 0 := by omega
                  simp only [pfun, if_neg h0, if_neg hnota, if_neg hb_le, if_neg hnot_le,
                    if_neg hd, if_neg hne, if_pos heq]
                omega
              · have hval : pfun k (uAt v 0) (uAt v 1) (uAt v q) (uAt v (q + 1)) h.1 = k + 6 := by
                  have h0 : h.1 ≠ 0 := by omega
                  have hnota : ¬ h.1 ≤ uAt v 0 := by omega
                  simp only [pfun, if_neg h0, if_neg hnota, if_neg hb_le, if_neg hnot_le,
                    if_neg hd, if_neg hne, if_neg heq]
                omega
            have hpmge : k + 5 ≤ maxPrefixLen (familyM k) (v.blocks.take h.1) := by
              rw [hp]; exact hp_ge
            rw [residual_ge k hpmge]
            exact Order.dominatedSubword_nil_left (· ≤ ·) (v.blocks.drop h.1)

lemma strictMono_nat_add {m : ℕ} {f : Fin m → ℕ} (hf : ∀ i j, i < j → f i < f j)
    {i j : Fin m} (hij : i ≤ j) : f i + (j.1 - i.1) ≤ f j := by
  have hi : i.1 < m := i.isLt
  have hj : j.1 < m := j.isLt
  have aux : ∀ d : ℕ, ∀ hd : i.1 + d < m,
      f i + d ≤ f ⟨i.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hlt : (⟨i.1 + d, by omega⟩ : Fin m) < ⟨i.1 + d + 1, hd⟩ := by
        simp [Fin.lt_def]
      have h2 := hf _ _ hlt
      exact le_trans (Nat.succ_le_succ h1) (Nat.succ_le_of_lt h2)
  have hd : i.1 + (j.1 - i.1) < m := by omega
  have h := aux (j.1 - i.1) hd
  have hjeq : (⟨i.1 + (j.1 - i.1), hd⟩ : Fin m) = j := by
    apply Fin.ext; simp; omega
  rw [hjeq] at h
  omega

lemma positions_of_domSub {l : List ℕ+} {v : Comp} {h : ℕ}
    (hdom : Order.DominatedSubword (· ≤ ·) l (v.blocks.drop h)) :
    ∃ p : Fin l.length → ℕ,
      (∀ i, h ≤ p i) ∧ (∀ i, p i < v.blocks.length) ∧
      (∀ i j, i < j → p i < p j) ∧
      (∀ i, (l.get i : ℕ) ≤ (v.blocks.getD (p i) 1 : ℕ)) := by
  rw [Order.dominatedSubword_iff_exists_strictMono] at hdom
  obtain ⟨f, hfmono, hfrel⟩ := hdom
  refine ⟨fun i => h + (f i).1, ?_, ?_, ?_, ?_⟩
  · intro i
    change h ≤ h + (f i).1
    omega
  · intro i
    have hf := (f i).isLt
    have hlen : (v.blocks.drop h).length = v.blocks.length - h := List.length_drop
    change h + (f i).1 < v.blocks.length
    omega
  · intro i j hij
    have hf := hfmono hij
    simp only [Fin.lt_def] at hf
    change h + (f i).1 < h + (f j).1
    omega
  · intro i
    have hr := hfrel i
    simp only [List.get_eq_getElem, List.getElem_drop] at hr
    have hp : h + (f i).1 < v.blocks.length := by
      have hf := (f i).isLt
      have hlen : (v.blocks.drop h).length = v.blocks.length - h := List.length_drop
      omega
    rw [getD_eq_getElem_of_lt hp]
    exact (PNat.coe_le_coe _ _).mp hr

lemma gap_of_isProlific {u : Comp} {hu : u.first = 1} {v : Comp} (hv : IsProlific u v)
    {h : ℕ} (hh : h ≤ v.length) :
    Order.DominatedSubword (· ≤ ·)
      (u.blocks.drop (u.length - localSuffixLen u hu (maxPrefixLen u (v.blocks.take h))))
      (v.blocks.drop h) := by
  have hall := (isProlific_iff_gap u hu v).mp hv
  exact hall.2 ⟨h, by omega⟩

lemma two_of_getD {v : Comp} {i : ℕ} (hi : i < v.blocks.length)
    (h : 2 ≤ (v.blocks.getD i 1 : ℕ)) : 2 ≤ (v.blocks[i]'hi : ℕ) := by
  rw [← getD_eq_getElem_of_lt hi]
  exact h

lemma crit_of_isProlific (k : ℕ) (hk : 1 ≤ k) {v : Comp}
    (hP : IsProlific (familyM k) v) : Crit k v := by
  have hcomp : compLe (familyM k) v := compLe_of_isProlific hP
  have hcomp' : Order.DominatedSubword (· ≤ ·) (familyM k).blocks (v.blocks.drop 0) := by
    rw [List.drop_zero]; exact hcomp
  obtain ⟨p0, hp0le, hp0lt, hp0mono, hp0ple⟩ := positions_of_domSub hcomp'
  have hlenb : (familyM k).blocks.length = k + 6 := by
    rw [← PosComposition.length_def]; exact length_familyM k
  let i1 : Fin (familyM k).blocks.length := ⟨1, by rw [hlenb]; omega⟩
  let i2 : Fin (familyM k).blocks.length := ⟨2, by rw [hlenb]; omega⟩
  let i3 : Fin (familyM k).blocks.length := ⟨k + 3, by rw [hlenb]; omega⟩
  let i5 : Fin (familyM k).blocks.length := ⟨k + 5, by rw [hlenb]; omega⟩
  have h12f : i1 < i2 := Fin.mk_lt_mk.mpr (by omega)
  have h23f : i2 < i3 := Fin.mk_lt_mk.mpr (by omega)
  have h35f : i3 < i5 := Fin.mk_lt_mk.mpr (by omega)
  have hp1lt2 : p0 i1 < p0 i2 := hp0mono i1 i2 h12f
  have hp2lt3 : p0 i2 < p0 i3 := hp0mono i2 i3 h23f
  have hp3lt5 : p0 i3 < p0 i5 := hp0mono i3 i5 h35f
  have hi1le : 1 ≤ p0 i1 := by
    have h0lt : (⟨0, by rw [hlenb]; omega⟩ : Fin (familyM k).blocks.length) < i1 := by
      change (0 : ℕ) < 1
      omega
    have h0 := hp0mono ⟨0, by rw [hlenb]; omega⟩ i1 h0lt
    have := hp0le ⟨0, by rw [hlenb]; omega⟩
    omega
  have hp2n : p0 i2 + 2 ≤ v.length := by
    have h5 := hp0lt i5
    have h5' : p0 i5 < v.length := h5
    omega
  have hp1n : p0 i1 + 2 ≤ v.length := by omega
  have hval1 : ((familyM k).blocks.get i1 : ℕ) = 2 := by
    rw [List.get_eq_getElem]
    change ((([1, 2, 2] ++ List.replicate k 1 ++ [2, 2, 1])[i1.1]'i1.isLt : ℕ+) : ℕ) = 2
    simp [i1]
  have hval2 : ((familyM k).blocks.get i2 : ℕ) = 2 := by
    rw [List.get_eq_getElem]
    change ((([1, 2, 2] ++ List.replicate k 1 ++ [2, 2, 1])[i2.1]'i2.isLt : ℕ+) : ℕ) = 2
    simp [i2]
  have ht1 : 2 ≤ (v.blocks.getD (p0 i1) 1 : ℕ) := by
    have := hp0ple i1
    rw [hval1] at this
    exact this
  have ht2 : 2 ≤ (v.blocks.getD (p0 i2) 1 : ℕ) := by
    have := hp0ple i2
    rw [hval2] at this
    exact this
  have ht1' : 2 ≤ (v.blocks[p0 i1]'(hp0lt i1) : ℕ) := by
    rw [← getD_eq_getElem_of_lt (hp0lt i1)]
    exact ht1
  have ht2' : 2 ≤ (v.blocks[p0 i2]'(hp0lt i2) : ℕ) := by
    rw [← getD_eq_getElem_of_lt (hp0lt i2)]
    exact ht2
  have hm1 : p0 i1 ∈ U v :=
    mem_U_of_two (hp0lt i1) hi1le hp1n ht1'
  have hm2 : p0 i2 ∈ U v :=
    mem_U_of_two (hp0lt i2) (by omega) hp2n ht2'
  have hidx12 : (U v).idxOf (p0 i1) < (U v).idxOf (p0 i2) :=
    U_idxOf_lt_idxOf hp1lt2 hm1 hm2
  have hidx1L := U_idxOf_lt_length hm1
  have hidx2L := U_idxOf_lt_length hm2
  have hL : 2 ≤ (U v).length := by omega
  have hL0 : 0 < (U v).length := by omega
  have hL1 : 1 < (U v).length := by omega
  have hab : uAt v 0 < uAt v 1 := uAt_lt_of_lt (by omega) hL1
  have ha_le_p1 : uAt v 0 ≤ p0 i1 := by
    rw [uAt_eq_getElem hL0]
    have := U_getElem_le (Nat.zero_le ((U v).idxOf (p0 i1))) hidx1L
    rwa [U_getElem_idxOf hm1] at this
  have hb_le_p2 : uAt v 1 ≤ p0 i2 := by
    rw [uAt_eq_getElem hL1]
    have hge : 1 ≤ (U v).idxOf (p0 i2) := by omega
    have := U_getElem_le hge hidx2L
    rwa [U_getElem_idxOf hm2] at this
  have hb_bound : uAt v 1 + k + 1 ≤ v.length := by
    have hle23 : i2 ≤ i3 := le_of_lt h23f
    have hsg := strictMono_nat_add hp0mono hle23
    have hdiff : i3.1 - i2.1 = k + 1 := by
      change k + 3 - 2 = k + 1
      omega
    have h3 : p0 i3 < v.length := hp0lt i3
    omega
  -- gap at h = uAt v 1
  have hb_lt_v : uAt v 1 < v.length := by omega
  have hp_b : maxPrefixLen (familyM k) (v.blocks.take (uAt v 1)) = 2 := by
    rw [maxPrefixLen_take_le_b k v hL (uAt v 1) (by omega) (by omega)]
    have h0 : uAt v 1 ≠ 0 := by omega
    have hn : ¬ uAt v 1 ≤ uAt v 0 := by omega
    have hy : uAt v 1 ≤ uAt v 1 := le_rfl
    simp only [pfun, if_neg h0, if_neg hn, if_pos hy]
  have hgap_b := gap_of_isProlific (hu := first_familyM k) hP (h := uAt v 1) (by omega)
  rw [hp_b, residual_le2 k 2 (by omega)] at hgap_b
  obtain ⟨pR, hpRle, hpRlt, hpRmono, hpRple⟩ := positions_of_domSub hgap_b
  let j0 : Fin (R0 k).length := ⟨0, by rw [length_R0]; omega⟩
  let j1 : Fin (R0 k).length := ⟨1, by rw [length_R0]; omega⟩
  let j2 : Fin (R0 k).length := ⟨k + 2, by rw [length_R0]; omega⟩
  let j3 : Fin (R0 k).length := ⟨k + 3, by rw [length_R0]; omega⟩
  let j4 : Fin (R0 k).length := ⟨k + 4, by rw [length_R0]; omega⟩
  let c1 := pR j0
  let d1 := pR j1
  let c2 := pR j2
  let d2 := pR j3
  have hj01 : j0 < j1 := by simp [j0, j1, Fin.lt_def]
  have hj12 : j1 < j2 := by simp [j1, j2, Fin.lt_def]
  have hj23 : j2 < j3 := by simp [j2, j3, Fin.lt_def]
  have hj34 : j3 < j4 := by simp [j3, j4, Fin.lt_def]
  have hc1d1 : c1 < d1 := hpRmono j0 j1 hj01
  have hd1c2 : d1 < c2 := hpRmono j1 j2 hj12
  have hc2d2 : c2 < d2 := hpRmono j2 j3 hj23
  have hd2j4 : d2 < pR j4 := hpRmono j3 j4 hj34
  have hc1_2n : pR j0 + 2 ≤ v.length := by
    have h4 : pR j4 < v.length := hpRlt j4
    omega
  have hd1_2n : pR j1 + 2 ≤ v.length := by
    have h4 : pR j4 < v.length := hpRlt j4
    omega
  have hc2_2n : pR j2 + 2 ≤ v.length := by
    have h4 : pR j4 < v.length := hpRlt j4
    omega
  have hd2_2n : d2 + 2 ≤ v.length := by
    have h4 : pR j4 < v.length := hpRlt j4
    omega
  have hRget0 : ((R0 k).get j0 : ℕ) = 2 := by
    rw [List.get_eq_getElem]
    exact congrArg PNat.val (R0_getElem_zero k)
  have hRget1 : ((R0 k).get j1 : ℕ) = 2 := by
    rw [List.get_eq_getElem]
    exact congrArg PNat.val (R0_getElem_one k)
  have hRget2 : ((R0 k).get j2 : ℕ) = 2 := by
    rw [List.get_eq_getElem]
    exact congrArg PNat.val (R0_getElem_k2 k)
  have hRget3 : ((R0 k).get j3 : ℕ) = 2 := by
    rw [List.get_eq_getElem]
    exact congrArg PNat.val (R0_getElem_k3 k)
  have hc1two : 2 ≤ (v.blocks.getD c1 1 : ℕ) := by
    have := hpRple j0; rw [hRget0] at this; exact this
  have hd1two : 2 ≤ (v.blocks.getD d1 1 : ℕ) := by
    have := hpRple j1; rw [hRget1] at this; exact this
  have hc2two : 2 ≤ (v.blocks.getD c2 1 : ℕ) := by
    have := hpRple j2; rw [hRget2] at this; exact this
  have hd2two : 2 ≤ (v.blocks.getD d2 1 : ℕ) := by
    have := hpRple j3; rw [hRget3] at this; exact this
  have hb_le_c1 : uAt v 1 ≤ c1 := hpRle j0
  have hmc1 : c1 ∈ U v :=
    mem_U_of_two (hpRlt j0) (by have := uAt_one_le hL1; omega) hc1_2n (two_of_getD (hpRlt j0) hc1two)
  have hmd1 : d1 ∈ U v :=
    mem_U_of_two (hpRlt j1) (by omega) hd1_2n (two_of_getD (hpRlt j1) hd1two)
  have hmc2 : c2 ∈ U v :=
    mem_U_of_two (hpRlt j2) (by omega) hc2_2n (two_of_getD (hpRlt j2) hc2two)
  have hmd2 : d2 ∈ U v :=
    mem_U_of_two (hpRlt j3) (by omega) hd2_2n (two_of_getD (hpRlt j3) hd2two)
  have hbU1 : (U v)[1] ∈ U v := List.getElem_mem hL1
  have hb1_eq : uAt v 1 = (U v)[1] := uAt_eq_getElem hL1
  have hb1_lt_d1 : (U v)[1] < d1 := by rw [← hb1_eq]; omega
  have hidx_d1 : (U v).idxOf ((U v)[1]) < (U v).idxOf d1 :=
    U_idxOf_lt_idxOf hb1_lt_d1 hbU1 hmd1
  have hidx_of_one : (U v).idxOf ((U v)[1]) = 1 :=
    List.Nodup.idxOf_getElem (U_nodup v) 1 hL1
  have h2_id1 : 2 ≤ (U v).idxOf d1 := by omega
  have hd1_c2_idx : (U v).idxOf d1 < (U v).idxOf c2 :=
    U_idxOf_lt_idxOf hd1c2 hmd1 hmc2
  have hd2_idx_gt : (U v).idxOf c2 < (U v).idxOf d2 :=
    U_idxOf_lt_idxOf hc2d2 hmc2 hmd2
  have hidx_d2L := U_idxOf_lt_length hmd2
  have hic2_2L : (U v).idxOf c2 + 2 ≤ (U v).length := by omega
  have hgap_emb : d1 + k + 1 ≤ c2 := by
    have hle12 : j1 ≤ j2 := le_of_lt hj12
    have hsg := strictMono_nat_add hpRmono hle12
    have : (j2.1 : ℕ) - j1.1 = k + 1 := by simp [j1, j2]
    omega
  have hgap_idx : uAt v ((U v).idxOf d1) + k + 1 ≤ uAt v ((U v).idxOf c2) := by
    have h1 : uAt v ((U v).idxOf d1) = d1 := by
      rw [uAt_eq_getElem (U_idxOf_lt_length hmd1), U_getElem_idxOf hmd1]
    have h2 : uAt v ((U v).idxOf c2) = c2 := by
      rw [uAt_eq_getElem (U_idxOf_lt_length hmc2), U_getElem_idxOf hmc2]
    rw [h1, h2]
    exact hgap_emb
  have hC1 : ∃ b c : ℕ, 2 ≤ b ∧ b < c ∧ c + 2 ≤ (U v).length ∧
      uAt v b + k + 1 ≤ uAt v c :=
    ⟨(U v).idxOf d1, (U v).idxOf c2, h2_id1, hd1_c2_idx, hic2_2L, hgap_idx⟩
  -- gap at the threshold
  have hp_thr : maxPrefixLen (familyM k) (v.blocks.take (uAt v 1 + k + 1)) = k + 3 := by
    rw [maxPrefixLen_take_le_b k v hL (uAt v 1 + k + 1) (by omega) (le_rfl)]
    have h0 : uAt v 1 + k + 1 ≠ 0 := by omega
    have hn : ¬ uAt v 1 + k + 1 ≤ uAt v 0 := by omega
    have hnb : ¬ uAt v 1 + k + 1 ≤ uAt v 1 := by omega
    have hyp : uAt v 1 + k + 1 ≤ uAt v 1 + k + 1 := le_rfl
    simp only [pfun, if_neg h0, if_neg hn, if_neg hnb, if_pos hyp]
    exact add_sub_arith (uAt v 1) k
  have hgap_thr := gap_of_isProlific (hu := first_familyM k) hP (h := uAt v 1 + k + 1) (by omega)
  rw [hp_thr, residual_k3k4 k hk (k + 3) (by omega) (by omega)] at hgap_thr
  obtain ⟨p2, hp2le, hp2lt, hp2mono, hp2ple⟩ := positions_of_domSub hgap_thr
  let t0 : Fin R2.length := ⟨0, by rw [length_R2]; omega⟩
  let t1 : Fin R2.length := ⟨1, by rw [length_R2]; omega⟩
  let t2 : Fin R2.length := ⟨2, by rw [length_R2]; omega⟩
  let C2pos := p2 t0
  let D2pos := p2 t1
  have ht01 : t0 < t1 := by simp [t0, t1, Fin.lt_def]
  have ht12 : t1 < t2 := by simp [t1, t2, Fin.lt_def]
  have hC2D2 : C2pos < D2pos := hp2mono t0 t1 ht01
  have hD2t2 : D2pos < p2 t2 := hp2mono t1 t2 ht12
  have hC2_two : 2 ≤ (v.blocks.getD C2pos 1 : ℕ) := by
    have hg : ((R2).get t0 : ℕ) = 2 := by
      rw [List.get_eq_getElem]
      exact congrArg PNat.val R2_getElem_zero
    have := hp2ple t0; rw [hg] at this; exact this
  have hD2_two : 2 ≤ (v.blocks.getD D2pos 1 : ℕ) := by
    have hg : ((R2).get t1 : ℕ) = 2 := by
      rw [List.get_eq_getElem]
      exact congrArg PNat.val R2_getElem_one
    have := hp2ple t1; rw [hg] at this; exact this
  have hD2_2n : D2pos + 2 ≤ v.length := by
    have h2 : p2 t2 < v.length := hp2lt t2
    omega
  have hC2_2n : C2pos + 2 ≤ v.length := by omega
  have hC2_ge_thr : uAt v 1 + k + 1 ≤ C2pos := hp2le t0
  have hC2mem : C2pos ∈ U v :=
    mem_U_of_two (hp2lt t0) (by omega) hC2_2n (two_of_getD (hp2lt t0) hC2_two)
  have hD2mem : D2pos ∈ U v :=
    mem_U_of_two (hp2lt t1) (by omega) hD2_2n (two_of_getD (hp2lt t1) hD2_two)
  -- the least index reaching the threshold
  let P : ℕ → Prop := fun i => i < (U v).length ∧ uAt v 1 + k + 1 ≤ uAt v i
  have hP_C2 : P ((U v).idxOf C2pos) := by
    refine ⟨U_idxOf_lt_length hC2mem, ?_⟩
    rw [uAt_eq_getElem (U_idxOf_lt_length hC2mem), U_getElem_idxOf hC2mem]
    exact hC2_ge_thr
  have hex : ∃ i, P i := ⟨_, hP_C2⟩
  let q := Nat.find hex
  have hqP : P q := Nat.find_spec hex
  have hqL : q < (U v).length := hqP.1
  have hq_ge : uAt v 1 + k + 1 ≤ uAt v q := hqP.2
  have hq_least : ∀ r < q, uAt v r < uAt v 1 + k + 1 := by
    intro r hr
    have hnot : ¬ P r := Nat.find_min hex hr
    have hrL : r < (U v).length := by omega
    have hnr : ¬ (uAt v 1 + k + 1 ≤ uAt v r) := fun h => hnot ⟨hrL, h⟩
    omega
  have hq_le_C2 : q ≤ (U v).idxOf C2pos := Nat.find_min' hex hP_C2
  have hD2_gt_C2_idx : (U v).idxOf C2pos < (U v).idxOf D2pos :=
    U_idxOf_lt_idxOf hC2D2 hC2mem hD2mem
  have hidxD2L := U_idxOf_lt_length hD2mem
  have hq1 : q + 1 < (U v).length := by omega
  have hmax := maxPrefixLen_take_pfun k v hL hqL hq1 (uAt v 0) (uAt v 1) (uAt v q)
    (uAt v (q + 1)) rfl rfl rfl rfl hq_least hq_ge
  have hd_lt_e : uAt v q < uAt v (q + 1) := uAt_lt_of_lt (by omega) hq1
  have he_le_D2 : uAt v (q + 1) ≤ D2pos := by
    have h : uAt v (q + 1) ≤ uAt v ((U v).idxOf D2pos) := uAt_le_of_le (by omega) hidxD2L
    rwa [uAt_eq_getElem hidxD2L, U_getElem_idxOf hD2mem] at h
  have he_lt_v : uAt v (q + 1) < v.length := by
    have hD2v : D2pos < v.length := hp2lt t1
    omega
  have he_eq : maxPrefixLen (familyM k) (v.blocks.take (uAt v (q + 1))) = k + 4 := by
    rw [hmax (uAt v (q + 1)) (by omega)]
    have h0 : uAt v (q + 1) ≠ 0 := by
      have := uAt_one_le hq1; omega
    have hna : ¬ uAt v (q + 1) ≤ uAt v 0 := by omega
    have hnb : ¬ uAt v (q + 1) ≤ uAt v 1 := by omega
    have hnthr : ¬ uAt v (q + 1) ≤ uAt v 1 + k + 1 := by omega
    have hnd : ¬ uAt v (q + 1) ≤ uAt v q := by omega
    have hpos : uAt v (q + 1) ≤ uAt v (q + 1) := le_rfl
    simp only [pfun, if_neg h0, if_neg hna, if_neg hnb, if_neg hnthr, if_neg hnd, if_pos hpos]
  have hgap_e := gap_of_isProlific (hu := first_familyM k) hP (h := uAt v (q + 1)) (by omega)
  rw [he_eq, residual_k3k4 k hk (k + 4) (by omega) (by omega)] at hgap_e
  obtain ⟨pe, hpele, hpelt, hpemono, hpeple⟩ := positions_of_domSub hgap_e
  let u0 : Fin R2.length := ⟨0, by rw [length_R2]; omega⟩
  let u1 : Fin R2.length := ⟨1, by rw [length_R2]; omega⟩
  let u2 : Fin R2.length := ⟨2, by rw [length_R2]; omega⟩
  let Ce := pe u0
  let De := pe u1
  have hu01 : u0 < u1 := by simp [u0, u1, Fin.lt_def]
  have hu12 : u1 < u2 := by simp [u1, u2, Fin.lt_def]
  have hCeDe : Ce < De := hpemono u0 u1 hu01
  have hDe_2n : De + 2 ≤ v.length := by
    have h1 : De < pe u2 := hpemono u1 u2 hu12
    have h2 : pe u2 < v.length := hpelt u2
    omega
  have hCe_two : 2 ≤ (v.blocks.getD Ce 1 : ℕ) := by
    have hg : ((R2).get u0 : ℕ) = 2 := by
      rw [List.get_eq_getElem]
      exact congrArg PNat.val R2_getElem_zero
    have := hpeple u0; rw [hg] at this; exact this
  have hDe_two : 2 ≤ (v.blocks.getD De 1 : ℕ) := by
    have hg : ((R2).get u1 : ℕ) = 2 := by
      rw [List.get_eq_getElem]
      exact congrArg PNat.val R2_getElem_one
    have := hpeple u1; rw [hg] at this; exact this
  have hCe_ge_e : uAt v (q + 1) ≤ Ce := hpele u0
  have hCe_2n : Ce + 2 ≤ v.length := by omega
  have hCemem : Ce ∈ U v :=
    mem_U_of_two (hpelt u0) (by have := uAt_one_le hq1; omega) hCe_2n (two_of_getD (hpelt u0) hCe_two)
  have hDemem : De ∈ U v :=
    mem_U_of_two (hpelt u1) (by omega) hDe_2n (two_of_getD (hpelt u1) hDe_two)
  have hDe_gt_e : uAt v (q + 1) < De := by omega
  have hq_le_L3 : q ≤ (U v).length - 3 := by
    have h := U_idxOf_lt_idxOf hDe_gt_e (uAt_mem_U hq1) hDemem
    have hqidx : (U v).idxOf (uAt v (q + 1)) = q + 1 := by
      rw [uAt_eq_getElem hq1, List.Nodup.idxOf_getElem (U_nodup v) (q + 1) hq1]
    rw [hqidx] at h
    have hDL := U_idxOf_lt_length hDemem
    omega
  have hq2 : 2 ≤ q := by
    by_contra hqlt
    have hqle1 : q ≤ 1 := by omega
    have hle : uAt v q ≤ uAt v 1 := by
      rcases lt_or_eq_of_le hqle1 with hlt | heq
      · have hq0 : q = 0 := by omega
        rw [hq0]; omega
      · rw [heq]
    omega
  have hL5 : 5 ≤ (U v).length := by omega
  have hC2 : uAt v 1 + k + 1 ≤ uAt v ((U v).length - 3) := by
    have hord : uAt v q ≤ uAt v ((U v).length - 3) :=
      uAt_le_of_le hq_le_L3 (by omega)
    omega
  exact ⟨hC1, hL5, hC2⟩

/-- The main criterion: for `k ≥ 1`, `v` is `M_k`-prolific iff it satisfies `Crit k v`. -/
theorem isProlific_familyM_iff_crit (k : ℕ) (hk : 1 ≤ k) (v : Comp) :
    IsProlific (familyM k) v ↔ Crit k v :=
  ⟨crit_of_isProlific k hk, isProlific_of_crit k hk⟩

end Prol
