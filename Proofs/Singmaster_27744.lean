import Proofs.Singmaster_Sol
import Mathlib.Tactic
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Singmaster N(27744) = 2: the set of solutions.
Completeness direction (every solution is one of the two explicit lists),
split into its own module to keep elaboration within the memory cap. -/

namespace Singmaster

open List

theorem sol_eq_pair : Sol 27744 = {solA, solB} := by
  ext l
  simp only [Sol, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hl
    obtain ⟨hlen, hsorted, hpos, hsumprod⟩ := hl
    -- core = entries != 1
    set core := l.filter (fun a => a != 1) with hcore_def
    have hcore_sorted : core.Pairwise (· ≤ ·) :=
      hsorted.sublist List.filter_sublist
    have hcore_ge2 : ∀ a ∈ core, 2 ≤ a := by
      intro a ha
      have ha_mem : a ∈ l.filter (fun x => x != 1) := by
        have htmp : core = l.filter (fun x => x != 1) := hcore_def
        rw [htmp] at ha
        exact ha
      rw [List.mem_filter] at ha_mem
      have h1 : 1 ≤ a := hpos a ha_mem.1
      have h2 : (a != 1) = true := ha_mem.2
      have h3 : a ≠ 1 := by
        have htmp : ((a != 1) = true) := h2
        simp only [bne_iff_ne, decide_eq_true_eq] at htmp
        exact htmp
      omega
    have hprod_eq : core.prod = l.prod := by
      have htmp : core = l.filter (fun a => a != 1) := hcore_def
      rw [htmp]
      exact List.prod_filter_bne_one l
    have hones_sum : (l.filter (fun a => a == 1)).sum =
        (l.filter (fun a => a == 1)).length := by
      have htmp : ∀ x ∈ l.filter (fun a => a == 1), x = 1 := by
        intro x hx
        rw [List.mem_filter] at hx
        have htmp2 : (x == 1) = true := hx.2
        simp only [beq_iff_eq] at htmp2
        exact htmp2
      have hgen : ∀ (t : List ℕ), (∀ x ∈ t, x = 1) → t.sum = t.length := by
        intro t ht
        induction t with
        | nil => simp
        | cons b t' ih =>
          have hb : b = 1 := ht b (by simp)
          have ht' : ∀ x ∈ t', x = 1 := fun x hx => ht x (by simp [hx])
          rw [List.sum_cons, List.length_cons, ih ht', hb]
          omega
      exact hgen (l.filter (fun a => a == 1)) htmp
    have hsum_eq : l.sum = core.sum + (l.filter (fun a => a == 1)).length := by
      have htmp := sum_filter_ne_one_add l
      have htmp2 : core = l.filter (fun a => a != 1) := hcore_def
      have htmp3 : core.sum = (l.filter (fun a => a != 1)).sum := by rw [htmp2]
      omega
    have hlen_core : core.length + (l.filter (fun a => a == 1)).length =
        l.length := by
      have htmp := length_filter_ne_one_add l
      have htmp2 : core.length = (l.filter (fun a => a != 1)).length := by
        rw [hcore_def]
      omega
    have hcore_len_ge2 : 2 ≤ core.length := by
      by_contra hlt
      have hlen01 : core.length = 0 ∨ core.length = 1 := by omega
      have hprod_eq2 : core.prod + core.length = 27744 + core.sum := by
        have htmp1 : l.sum = l.prod := hsumprod
        rw [hsum_eq, ← hprod_eq] at htmp1
        have htmp2 : (l.filter (fun a => a == 1)).length = 27744 - core.length := by omega
        omega
      rcases hlen01 with h0 | h1
      · have hcore0 : core = [] := List.eq_nil_of_length_eq_zero h0
        rw [hcore0] at hprod_eq2
        simp at hprod_eq2
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
        rw [ha] at hprod_eq2 hcore_ge2
        have ha2 : 2 ≤ a := hcore_ge2 a (by simp)
        simp at hprod_eq2
        omega
    have hcore_eq : core.prod + core.length = 27744 + core.sum := by
      have htmp1 : l.sum = l.prod := hsumprod
      rw [hsum_eq, ← hprod_eq] at htmp1
      have htmp2 : (l.filter (fun a => a == 1)).length = 27744 - core.length := by
        omega
      omega
    have hcoreSol : IsCoreSolution 27744 core :=
      ⟨hcore_len_ge2, hcore_eq, hcore_sorted, hcore_ge2⟩
    have hlen31 : core.length ≤ 31 :=
      core_length_le_31_of_eq hcore_ge2 hcore_eq hcore_len_ge2
    have hmem : core ∈ coresOf 27744 := coresOf_complete (by norm_num) hcoreSol hlen31
    rw [coresOf_27744] at hmem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with hcoreA | hcoreB
    · rw [hcoreA] at hcore_def
      -- reconstruction for [2, 27744]
      left
      have hrec : l ~ List.replicate (27744 - 2) 1 ++ [2, 27744] := by
        have hperm := filter_ne_one_perm l
        have hcore_eq2 : l.filter (fun a => a != 1) = [2, 27744] := hcore_def.symm
        have hones_eq : l.filter (fun a => a == 1) =
            List.replicate 27742 1 := by
          have htmp : ∀ x ∈ l.filter (fun a => a == 1), x = 1 := by
            intro x hx
            rw [List.mem_filter] at hx
            have htmp2 : (x == 1) = true := hx.2
            simp only [beq_iff_eq] at htmp2
            exact htmp2
          have hlen2 : (l.filter (fun a => a == 1)).length = 27742 := by
            have htmp3 : ([2, 27744] : List ℕ).length = 2 := by norm_num
            have htmp4 : [2, 27744].length +
                (l.filter (fun a => a == 1)).length = 27744 := by
              have htmp5 := length_filter_ne_one_add l
              rw [hlen] at htmp5
              have htmp6 : (l.filter (fun a => a != 1)) = [2, 27744] := hcore_eq2
              rw [htmp6] at htmp5
              omega
            omega
          exact List.eq_replicate_of_mem htmp |>.trans (by rw [hlen2])
        have htmp : (l.filter (fun a => a != 1)) ++
            (l.filter (fun a => a == 1)) = [2, 27744] ++ List.replicate 27742 1 := by
          rw [hcore_eq2, hones_eq]
        have htmp2 : l ~ [2, 27744] ++ List.replicate 27742 1 :=
          hperm.symm.trans (by rw [htmp])
        have htmp3 : [2, 27744] ++ List.replicate 27742 1 ~
            List.replicate 27742 1 ++ [2, 27744] := List.perm_append_comm
        exact htmp2.trans htmp3
      have hsorted2 : (List.replicate 27742 1 ++ [2, 27744]).Pairwise (· ≤ ·) :=
        solA_pairwise
      have hpermeq : l = List.replicate 27742 1 ++ [2, 27744] := by
        have h1 : l.SortedLE := List.sortedLE_iff_pairwise.mpr hsorted
        have h2 : (List.replicate 27742 1 ++ [2, 27744]).SortedLE :=
          List.sortedLE_iff_pairwise.mpr hsorted2
        exact List.Perm.eq_of_sortedLE h1 h2 hrec
      rw [hpermeq]
      rfl
    · rw [hcoreB] at hcore_def
      right
      have hrec : l ~ List.replicate 27736 1 ++ [2, 2, 2, 2, 2, 2, 5, 87] := by
        have hperm := filter_ne_one_perm l
        have hcore_eq2 : l.filter (fun a => a != 1) =
            [2, 2, 2, 2, 2, 2, 5, 87] := hcore_def.symm
        have hones_eq : l.filter (fun a => a == 1) =
            List.replicate 27736 1 := by
          have htmp : ∀ x ∈ l.filter (fun a => a == 1), x = 1 := by
            intro x hx
            rw [List.mem_filter] at hx
            have htmp2 : (x == 1) = true := hx.2
            simp only [beq_iff_eq] at htmp2
            exact htmp2
          have hlen2 : (l.filter (fun a => a == 1)).length = 27736 := by
            have htmp4 : ([2, 2, 2, 2, 2, 2, 5, 87] : List ℕ).length = 8 := by
              norm_num
            have htmp5 := length_filter_ne_one_add l
            rw [hlen] at htmp5
            have htmp6 : (l.filter (fun a => a != 1)) =
                [2, 2, 2, 2, 2, 2, 5, 87] := hcore_eq2
            rw [htmp6] at htmp5
            omega
          exact List.eq_replicate_of_mem htmp |>.trans (by rw [hlen2])
        have htmp : (l.filter (fun a => a != 1)) ++
            (l.filter (fun a => a == 1)) =
            [2, 2, 2, 2, 2, 2, 5, 87] ++ List.replicate 27736 1 := by
          rw [hcore_eq2, hones_eq]
        have htmp2 : l ~ [2, 2, 2, 2, 2, 2, 5, 87] ++ List.replicate 27736 1 :=
          hperm.symm.trans (by rw [htmp])
        have htmp3 : [2, 2, 2, 2, 2, 2, 5, 87] ++ List.replicate 27736 1 ~
            List.replicate 27736 1 ++ [2, 2, 2, 2, 2, 2, 5, 87] :=
          List.perm_append_comm
        exact htmp2.trans htmp3
      have hsorted2 : (List.replicate 27736 1 ++
          [2, 2, 2, 2, 2, 2, 5, 87]).Pairwise (· ≤ ·) := solB_pairwise
      have hpermeq : l = List.replicate 27736 1 ++
          [2, 2, 2, 2, 2, 2, 5, 87] := by
        have h1 : l.SortedLE := List.sortedLE_iff_pairwise.mpr hsorted
        have h2 : (List.replicate 27736 1 ++
            [2, 2, 2, 2, 2, 2, 5, 87]).SortedLE :=
          List.sortedLE_iff_pairwise.mpr hsorted2
        exact List.Perm.eq_of_sortedLE h1 h2 hrec
      rw [hpermeq]
      rfl
  · intro hl
    rcases hl with rfl | rfl
    · exact ⟨solA_length, solA_pairwise, solA_pos, solA_sum_prod⟩
    · exact ⟨solB_length, solB_pairwise, solB_pos, solB_sum_prod⟩

theorem solA_ne_solB : solA ≠ solB := by
  intro heq
  have hprodA : solA.prod = 55488 := by
    unfold solA
    rw [List.prod_append, List.prod_replicate]
    norm_num
  have hprodB : solB.prod = 27840 := by
    have hstep : solB.prod = (List.replicate 27736 1).prod *
        ([2, 2, 2, 2, 2, 2, 5, 87] : List ℕ).prod := by
      unfold solB
      rw [List.prod_append]
    have hrep : (List.replicate 27736 (1 : ℕ)).prod = 1 := by
      rw [List.prod_replicate]
      simp
    have htail : ([2, 2, 2, 2, 2, 2, 5, 87] : List ℕ).prod = 27840 := by
      norm_num [List.prod_cons, List.prod_nil]
    rw [hstep, hrep, htail]
  have hcontra : solB.prod = 55488 := heq ▸ hprodA
  omega

theorem ncard_sol_27744 : (Sol 27744).ncard = 2 := by
  rw [sol_eq_pair]
  exact Set.ncard_pair solA_ne_solB

end Singmaster
