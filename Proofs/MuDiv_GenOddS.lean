import Proofs.MuDiv_GenOddA
import Mathlib.Tactic.Ring

/-!
# α 奇覆盖续：long spiral 点覆盖与 excursion 路由（GenOddS）
-/

set_option maxHeartbeats 800000

namespace Leaper

variable {a b : ℕ} (P : GenParams a b)

theorem mem_bottomOddO_long_of_point (hda : P.d < a) (hq : 1 ≤ P.q)
    (hq2 : 2 ≤ P.q) (hqcop : Nat.Coprime P.e P.d) (hd2 : 2 ≤ P.d)
    {K0 r k s : ℕ} (hk : k < P.d) (hss : (K0 + P.e) % P.d = 0)
    (hr01 : r = 0 ∨ r = 1) (hs : s < LkOf P.q P.d P.e k)
    (hsc_le : r = 1 → s ≤ cOf P.d P.e k 1) :
    valOf P r k s ∈ bottomOddO P K0 := by
  have h3 : 3 ≤ LkOf P.q P.d P.e k := by
    rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := k) with h | h <;> omega
  have hmem_spiral : valOf P r k s ∈ spiralSectorO P k := by
    rcases hr01 with rfl | rfl
    · by_cases hs0 : s = 0
      · subst hs0
        exact (mem_spiralSectorO_singletons P).2.2.1
      · by_cases hs1 : s = 1
        · subst hs1
          exact (mem_spiralSectorO_singletons P).2.1
        · exact mem_spiralSectorO_D0 P (by omega) (by omega)
    · by_cases hs0 : s = 0
      · subst hs0
        exact (mem_spiralSectorO_singletons P).1
      · by_cases hsc : s = cOf P.d P.e k 1
        · subst hsc
          exact mem_spiralSectorO_mid P
        · exact mem_spiralSectorO_Urev_tail P hda hq hk (by omega) (hsc_le rfl) hsc
  by_cases hk0 : k = 0
  · subst hk0
    unfold bottomOddO
    rw [if_pos hss]
    simp only [List.append_assoc, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    have hsp0 := mem_spiralSector0O_singletons (P := P) (K0 := K0)
    rcases hr01 with rfl | rfl
    · by_cases hs0 : s = 0
      · subst hs0
        exact Or.inl (Or.inr (Or.inr rfl))
      · by_cases hs1 : s = 1
        · subst hs1
          exact Or.inl (Or.inr (Or.inl rfl))
        · by_cases hsend : s = LkOf P.q P.d P.e 0 - 1
          · subst hsend
            have hpred : (JGs P.d P.e (P.d - 2) + P.d - P.e) % P.d = 0 := by
              have h1 : JGs P.d P.e (P.d - 2 + 1) = (JGs P.d P.e (P.d - 2) + (P.d - P.e)) % P.d :=
                JGs_succ P.hdpos P.he1
              have h2 : P.d - 2 + 1 = P.d - 1 := by omega
              rw [h2, JGs_last P.hdpos P.he1 P.hed] at h1
              have e : JGs P.d P.e (P.d - 2) + P.d - P.e = JGs P.d P.e (P.d - 2) + (P.d - P.e) := by have hed : P.e < P.d := P.hed; omega
              rw [e]
              exact h1.symm
            have hsing := (mem_spiralSectorO_singletons (P := P) (k := JGs P.d P.e (P.d - 2))).2.2.2
            rw [hpred] at hsing
            by_cases hd2' : P.d - 2 = 0
            · have hJ0 : JGs P.d P.e (P.d - 2) = JGs P.d P.e 0 := by rw [hd2']
              rw [hJ0] at hsing
              exact Or.inr (Or.inl hsing)
            · obtain ⟨i', hi'eq⟩ : ∃ i', P.d - 2 = i' + 1 := ⟨P.d - 3, by omega⟩
              rw [hi'eq] at hsing hpred ⊢
              refine Or.inr (Or.inr (Or.inl ⟨i', by omega, ?_⟩))
              have hpos : 0 < LkOf P.q P.d P.e (JGs P.d P.e (i' + 1)) - 2 := by
                have h3' : 3 ≤ LkOf P.q P.d P.e (JGs P.d P.e (i' + 1)) := by
                  rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := JGs P.d P.e (i' + 1)) with h | h <;> omega
                omega
              have hhead := spiralSectorO_head P (JGs_lt P.hdpos) hpos
              have hnex : valOf P 0 0 (LkOf P.q P.d P.e 0 - 1) ≠
                  valOf P 0 (JGs P.d P.e (i' + 1)) (LkOf P.q P.d P.e (JGs P.d P.e (i' + 1)) - 1) := by
                intro h
                have hinj := valOf_inj P hda P.hdpos (JGs_lt P.hdpos) (by omega) (by omega) h
                have hk_eq : (0 : ℕ) = JGs P.d P.e (i' + 1) := hinj.2.1
                have hne0 : JGs P.d P.e (i' + 1) ≠ 0 :=
                  JGs_ne_zero_of_lt P.hdpos hqcop P.he1 P.hed (by omega)
                exact hne0 hk_eq.symm
              exact mem_valOf_ne_head_tail P hda hhead hnex hsing
          · have hmem2 : valOf P 0 0 s ∈ spiralSector0O P K0 :=
              mem_spiralSector0O_D0_tail P hda hq (by omega) (by omega) hsend
            exact Or.inr (Or.inr (Or.inr hmem2))
    · by_cases hs0 : s = 0
      · subst hs0
        exact Or.inl (Or.inl rfl)
      · by_cases hsc : s = cOf P.d P.e 0 1
        · subst hsc
          exact Or.inr (Or.inr (Or.inr hsp0.1))
        · have hmem2 : valOf P 1 0 s ∈ spiralSector0O P K0 :=
            mem_spiralSector0O_tail_pieces P hda hq (by omega)
              (by
                have hle : cOf P.d P.e 0 1 ≤ LkOf P.q P.d P.e 0 - 2 :=
                  cOf_le_LkOf_sub_two (by omega) (by omega)
                omega) hsc
          exact Or.inr (Or.inr (Or.inr hmem2))
  · obtain ⟨i, hi, hieq⟩ := JGs_surj P.hdpos hqcop (le_of_lt P.hed) hk
    have hi_ne_last : i ≠ P.d - 1 := by
      intro hi'
      subst hi'
      rw [JGs_last P.hdpos P.he1 P.hed] at hieq
      exact hk0 hieq.symm
    by_cases hi1 : i = 0
    · unfold bottomOddO
      rw [if_pos hss]
      simp only [List.append_assoc, List.mem_append]
      refine Or.inr (Or.inl ?_)
      have hJ0 : JGs P.d P.e 0 = k := by rw [← hi1]; exact hieq
      rw [hJ0]
      exact hmem_spiral
    · have hilt : i < P.d - 1 := by omega
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hpos : 0 < LkOf P.q P.d P.e k - 2 := by omega
      have hhead := spiralSectorO_head P hk hpos
      have hpred : (JGs P.d P.e i' + P.d - P.e) % P.d = k := by
        have h1 : JGs P.d P.e (i' + 1) = (JGs P.d P.e i' + (P.d - P.e)) % P.d :=
          JGs_succ P.hdpos P.he1
        rw [hieq] at h1
        have e1 : JGs P.d P.e i' + (P.d - P.e) = JGs P.d P.e i' + P.d - P.e := by
          have hed : P.e < P.d := P.hed; omega
        rw [e1] at h1
        exact h1.symm
      by_cases hpoint : valOf P r k s = valOf P 0 k (LkOf P.q P.d P.e k - 1)
      · have hinj := valOf_inj P hda hk hk hs (by omega) hpoint
        have hr0 : r = 0 := hinj.1
        have hs_eq : s = LkOf P.q P.d P.e k - 1 := hinj.2.2
        subst hr0
        subst hs_eq
        have hsing := (mem_spiralSectorO_singletons (P := P) (k := JGs P.d P.e i')).2.2.2
        rw [hpred] at hsing
        by_cases hd0 : i' = 0
        · subst hd0
          unfold bottomOddO
          rw [if_pos hss]
          simp only [List.append_assoc, List.mem_append]
          exact Or.inr (Or.inl hsing)
        · obtain ⟨i'', hi''eq⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
          subst hi''eq
          unfold bottomOddO
          rw [if_pos hss]
          simp only [List.append_assoc, List.mem_append, List.mem_flatMap, List.mem_range]
          refine Or.inr (Or.inr (Or.inl ⟨i'', by omega, ?_⟩))
          have hpos2 : 0 < LkOf P.q P.d P.e (JGs P.d P.e (i'' + 1)) - 2 := by
            have h3' : 3 ≤ LkOf P.q P.d P.e (JGs P.d P.e (i'' + 1)) := by
              rcases LkOf_cases (q := P.q) (d := P.d) (e := P.e) (k := JGs P.d P.e (i'' + 1)) with h | h <;> omega
            omega
          have hhead2 := spiralSectorO_head P (JGs_lt P.hdpos) hpos2
          have hnex : valOf P 0 k (LkOf P.q P.d P.e k - 1) ≠
              valOf P 0 (JGs P.d P.e (i'' + 1)) (LkOf P.q P.d P.e (JGs P.d P.e (i'' + 1)) - 1) := by
            intro h
            have hinj := valOf_inj P hda hk (JGs_lt P.hdpos) (by omega) (by omega) h
            have hk_eq : k = JGs P.d P.e (i'' + 1) := hinj.2.1
            have hstep := JGs_succ P.hdpos P.he1 (d := P.d) (e := P.e) (i := i'' + 1)
            have e1 : JGs P.d P.e (i'' + 1) + (P.d - P.e) = JGs P.d P.e (i'' + 1) + P.d - P.e := by
              have hed : P.e < P.d := P.hed; omega
            have hchain : JGs P.d P.e (i'' + 1 + 1) = JGs P.d P.e (i'' + 1) := by
              rw [hstep, e1, hpred, hk_eq]
            have hinj2 := JGs_inj P.hdpos hqcop (le_of_lt P.hed) (d := P.d) (e := P.e)
              (i₁ := i'' + 1 + 1) (i₂ := i'' + 1) (by omega) (by omega) hchain
            omega
          exact mem_valOf_ne_head_tail P hda hhead2 hnex hsing
      · have htail : valOf P r k s ∈ (spiralSectorO P k).tail :=
          mem_valOf_ne_head_tail P hda hhead hpoint hmem_spiral
        unfold bottomOddO
        rw [if_pos hss]
        simp only [List.append_assoc, List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inr (Or.inr (Or.inl ⟨i', by omega, ?_⟩))
        rw [hieq]
        exact htail

/-- excursionO 点覆盖（存在性）：每个 α 行点属于某个 excursion。 -/
theorem mem_excursionO_of_point (hda : P.d < a) (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hqcop : Nat.Coprime P.e P.d) (hd2 : 2 ≤ P.d) (hαpos : 3 ≤ P.α)
    (hαodd : (P.α - 3) % 2 = 0) {r k s : ℕ}
    (hr : r < P.α) (hk : k < P.d)
    (hs : s < LkOf P.q P.d P.e k) :
    ∃ j, j < P.d ∧ valOf P r k s ∈ excursionO P j := by
  set m := (P.α - 3) / 2 with hmdef
  have hαeq : P.α = 2 * m + 3 := by
    have hmod : (P.α - 3) % 2 = 0 := hαodd
    omega
  have hmodadd : ∀ x t : ℕ, ((x + t * P.e) % P.d + P.e) % P.d
      = (x + (t + 1) * P.e) % P.d := by
    intro x t
    rw [show (((x + t * P.e) % P.d + P.e) % P.d) = ((x + t * P.e) + P.e) % P.d by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
    congr 1
    ring
  have hchoose : ∀ u : ℕ, u < P.d → ∃ j, j < P.d ∧ (j + m * P.e) % P.d = u := by
    intro u hu
    set m0 := m % P.d with hm0def
    have hm0lt : m0 < P.d := Nat.mod_lt _ P.hdpos
    refine ⟨(u + P.d * P.e - m0 * P.e) % P.d, Nat.mod_lt _ P.hdpos, ?_⟩
    have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
      intro x y; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hX]
    have hcong_m : m * P.e ≡ m0 * P.e [MOD P.d] := by
      have h1 : m ≡ m0 [MOD P.d] := by
        rw [Nat.ModEq, hm0def, Nat.mod_mod]
      exact h1.mul_right P.e
    have hle : m0 * P.e ≤ u + P.d * P.e := by
      have h1 : m0 * P.e ≤ P.d * P.e := Nat.mul_le_mul_right P.e hm0lt.le
      omega
    have h2 : (u + P.d * P.e - m0 * P.e) + m0 * P.e = u + P.d * P.e := by omega
    have hgoal0 : ((u + P.d * P.e - m0 * P.e) + m0 * P.e) % P.d = u := by
      rw [h2, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hu]
    have hcong : ((u + P.d * P.e - m0 * P.e) + m * P.e) ≡ u [MOD P.d] := by
      have h3 : ((u + P.d * P.e - m0 * P.e) + m * P.e)
          ≡ ((u + P.d * P.e - m0 * P.e) + m0 * P.e) [MOD P.d] :=
        Nat.ModEq.add_left _ hcong_m
      rw [Nat.ModEq] at h3 ⊢
      rw [Nat.mod_eq_of_lt hu]
      rw [hgoal0] at h3
      exact h3
    rw [Nat.ModEq] at hcong
    rw [Nat.mod_eq_of_lt hu] at hcong
    exact hcong
  have hlong_for_k : ∃ j, j < P.d ∧ ((j + m * P.e) % P.d + P.e) % P.d = 0 := by
    obtain ⟨j, hj, hK0⟩ := hchoose ((P.d - P.e) % P.d) (Nat.mod_lt _ P.hdpos)
    refine ⟨j, hj, ?_⟩
    rw [hK0]
    have hed : P.e < P.d := P.hed
    have h1 : ((P.d - P.e) % P.d + P.e) % P.d = 0 := by
      have h2 : ((P.d - P.e) % P.d + P.e) % P.d = ((P.d - P.e) + P.e) % P.d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2]
      have h3 : (P.d - P.e) + P.e = P.d := by omega
      rw [h3, Nat.mod_self]
    exact h1
  by_cases hr01 : r = 0 ∨ r = 1
  · rcases hr01 with rfl | rfl
    · obtain ⟨j, hj, hlong⟩ := hlong_for_k
      refine ⟨j, hj, ?_⟩
      have hmem := mem_bottomOddO_long_of_point P hda hq hq2 hqcop hd2 hk
        (K0 := (j + m * P.e) % P.d) hlong (Or.inl rfl) hs (fun h => by simp at h)
      unfold excursionO
      simp only [List.append_assoc, List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
    · by_cases hsc : s ≤ cOf P.d P.e k 1
      · obtain ⟨j, hj, hlong⟩ := hlong_for_k
        refine ⟨j, hj, ?_⟩
        have hmem := mem_bottomOddO_long_of_point P hda hq hq2 hqcop hd2 hk
          (K0 := (j + m * P.e) % P.d) hlong (Or.inr rfl) hs (fun _ => hsc)
        unfold excursionO
        simp only [List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
      · obtain ⟨j, hj, hK0⟩ := hchoose k hk
        refine ⟨j, hj, ?_⟩
        have hmem : valOf P 1 k s ∈ segD P 1 k := mem_segD_of P (by omega) (by omega)
        unfold excursionO
        simp only [List.append_assoc, List.mem_append]
        refine Or.inr (Or.inr (Or.inl ?_))
        rw [hmdef] at hK0
        rw [hK0]
        exact hmem
  · by_cases hr2 : r = 2
    · subst hr2
      by_cases hs0 : s = 0
      · subst hs0
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨j, hj, hlong⟩ := hlong_for_k
          refine ⟨j, hj, ?_⟩
          have hmem : valOf P 2 0 0 ∈ bottomOddO P ((j + m * P.e) % P.d) := by
            unfold bottomOddO
            rw [if_pos hlong]
            simp only [List.append_assoc, List.mem_append]
            refine Or.inr (Or.inr (Or.inr ?_))
            exact (mem_spiralSector0O_singletons (P := P) (K0 := (j + m * P.e) % P.d)).2.1
          unfold excursionO
          simp only [List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
        · obtain ⟨j, hj, hK0⟩ := hchoose ((k + P.d - P.e) % P.d) (Nat.mod_lt _ P.hdpos)
          refine ⟨j, hj, ?_⟩
          have hss : ((j + m * P.e) % P.d + P.e) % P.d = k := by
            rw [hK0]
            have hed : P.e < P.d := P.hed
            have h2 : (((k + P.d - P.e) % P.d + P.e) % P.d) = ((k + P.d) % P.d) := by
              have h3 : (((k + P.d - P.e) % P.d + P.e) % P.d)
                  = ((k + P.d - P.e) + P.e) % P.d := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [h3]
              have h4 : (k + P.d - P.e) + P.e = k + P.d := by omega
              rw [h4]
            rw [h2, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]
          have hmem : valOf P 2 k 0 ∈ bottomOddO P ((j + m * P.e) % P.d) := by
            unfold bottomOddO
            rw [if_neg (by rw [hss]; exact hk0)]
            unfold bottomOddShort
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact Or.inl (by rw [hss])
          unfold excursionO
          simp only [List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
      · obtain ⟨j, hj, hK0⟩ := hchoose k hk
        refine ⟨j, hj, ?_⟩
        by_cases hs1 : s ≤ cOf P.d P.e k 2
        · have hmem : valOf P 2 k s ∈ segU P 2 k := mem_segU_of P (by omega) hs1
          unfold excursionO
          simp only [List.append_assoc, List.mem_append]
          refine Or.inr (Or.inl ?_)
          rw [hmdef] at hK0
          rw [hK0]
          exact hmem
        · by_cases hsend : s = LkOf P.q P.d P.e k - 1
          · subst hsend
            by_cases hss : ((j + m * P.e) % P.d + P.e) % P.d = 0
            · have hmem : valOf P 2 k (LkOf P.q P.d P.e k - 1) ∈
                  bottomOddO P ((j + m * P.e) % P.d) := by
                rw [hK0]
                unfold bottomOddO
                rw [if_pos (by rw [← hK0]; exact hss)]
                simp only [List.append_assoc, List.mem_append]
                refine Or.inr (Or.inr (Or.inr ?_))
                exact (mem_spiralSector0O_singletons (P := P) (K0 := k)).2.2
              unfold excursionO
              simp only [List.append_assoc, List.mem_append]
              exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
            · have hmem : valOf P 2 k (LkOf P.q P.d P.e k - 1) ∈
                  bottomOddO P ((j + m * P.e) % P.d) := by
                rw [hK0]
                unfold bottomOddO
                rw [if_neg (by rw [← hK0]; exact hss)]
                unfold bottomOddShort
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                exact Or.inr trivial
              unfold excursionO
              simp only [List.append_assoc, List.mem_append]
              exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
          · by_cases hm0 : m = 0
            · exfalso
              have hα3 : P.α = 3 := by omega
              have hqeq : P.q = 2 := by have := P.hα; omega
              have hc2 : cOf P.d P.e k 2 = LkOf P.q P.d P.e k - 2 := by
                by_cases hL : P.d ≤ k + P.e
                · rw [cOf_L hL, LkOf_L hL]; have hq2' : P.q = 2 := hqeq; omega
                · rw [cOf_S hL, LkOf_S hL]; have hq2' : P.q = 2 := hqeq; omega
              omega
            · have ht0 : (0 : ℕ) < m := by omega
              have hcs : cOf P.d P.e k (3 - 1) + 1 ≤ s := by
                have h1 : cOf P.d P.e k 2 + 1 ≤ s := by omega
                simpa using h1
              have hmem_up : valOf P 2 k s ∈ upGroupO P 3 k :=
                mem_upGroupO_Drev_tail P hda hq hk hcs (by omega) hsend
              have hK0eq : (j + (((P.α - 3) / 2) - 0) * P.e) % P.d = k := by
                show (j + m * P.e) % P.d = k
                exact hK0
              unfold excursionO
              simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨0, List.mem_range.mpr ht0, ?_⟩)))
              rw [show ((P.α - 3) / 2) = m from rfl]
              simp only [Nat.sub_zero]
              rw [hK0]
              exact hmem_up
    · -- r≥3：α=2m+3。down 支 t=(α-1-r)/2（r=α-1-2t），up 支 t=(r-3)/2（r=3+2t）。
      have hsect_or : ∀ (j x t n : ℕ), x < P.d → (j + t * P.e) % P.d < P.d → t + n = m →
          (j + m * P.e) % P.d = (x + n * P.e) % P.d → (j + t * P.e) % P.d = x := by
        intro j x t n hx hjt htn hjk
        have h1 : ((j + t * P.e) % P.d + n * P.e) % P.d = (x + n * P.e) % P.d := by
          have h2 : ((j + t * P.e) % P.d + n * P.e) % P.d = (j + m * P.e) % P.d := by
            have heq : (j + t * P.e) + n * P.e = j + m * P.e := by
              rw [← htn]; ring
            calc ((j + t * P.e) % P.d + n * P.e) % P.d
                = ((j + t * P.e) + n * P.e) % P.d := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (j + m * P.e) % P.d := by rw [heq]
          rw [h2, hjk]
        have hcong : ((j + t * P.e) % P.d : ZMod P.d) + (n * P.e : ZMod P.d)
            = (x : ZMod P.d) + (n * P.e : ZMod P.d) := by
          have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
          simpa [Nat.cast_add, Nat.cast_mul] using hc
        have hbase : ((j + t * P.e) % P.d : ZMod P.d) = (x : ZMod P.d) :=
          add_right_cancel hcong
        have hmodeq : (j + t * P.e) % P.d ≡ x [MOD P.d] :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mp hbase
        rw [Nat.ModEq, Nat.mod_eq_of_lt hjt, Nat.mod_eq_of_lt hx] at hmodeq
        exact hmodeq
      have hsec_down : ∀ (j k t : ℕ), t < m → (j + m * P.e) % P.d = (k + (m - t) * P.e) % P.d →
          k < P.d → (j + t * P.e) % P.d = k := by
        intro j k t ht hjk hk
        exact hsect_or j k t (m - t) hk (Nat.mod_lt _ P.hdpos) (by omega) hjk
      have hsec_up : ∀ (j k t : ℕ), t < m → (j + m * P.e) % P.d = (k + t * P.e) % P.d →
          k < P.d → (j + (m - t) * P.e) % P.d = k := by
        intro j k t ht hjk hk
        have htn : (m - t) + t = m := by omega
        exact hsect_or j k (m - t) t hk (Nat.mod_lt _ P.hdpos) (by omega) hjk
      by_cases hdown : (P.α - 1 - r) % 2 = 0
      · set t := (P.α - 1 - r) / 2 with htdef
        have ht : t < m := by omega
        have htr : r = P.α - 1 - 2 * t := by omega
        by_cases hs0 : s = 0
        · subst hs0
          -- (r,k,0)（r=3+2t，r<α-1）：up 组 R=r-1 的 mid 点（组索引 t-1），需 t≥1；
          -- r=3（t=0）时走 down 组末组的 end 点，下同。
          -- (r,k,0)（r=α-1-2t，偶数≥4）：up 组 R=r-1 的 mid，组索引 tup=m-1-t。
          obtain ⟨j2, hj2, hjk2⟩ := hchoose ((k + (m - 1 - t) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
          have htup : m - 1 - t < m := by omega
          have hsec2 : (j2 + (m - (m - 1 - t)) * P.e) % P.d = k :=
            hsec_up j2 k (m - 1 - t) htup hjk2 hk
          refine ⟨j2, hj2, ?_⟩
          have hmem : valOf P r k 0 ∈ upGroupO P (3 + 2 * (m - 1 - t)) k := by
            have h1 := mem_upGroupO_mid P (r := 3 + 2 * (m - 1 - t)) (k := k)
            have hαm : P.α = 2 * m + 3 := hαeq
            have htr' : r = P.α - 1 - 2 * t := htr
            have hroweq : 3 + 2 * (m - 1 - t) + 1 = r := by omega
            rw [hroweq] at h1
            exact h1
          unfold excursionO
          simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m - 1 - t, List.mem_range.mpr htup, ?_⟩)))
          have hm2 : ((P.α - 3) / 2) = m := by rw [← hmdef]
          rw [hm2, hsec2]
          exact hmem
        · by_cases hsc : s ≤ cOf P.d P.e k r
          · obtain ⟨j, hj, hjk⟩ := hchoose ((k + (m - t) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
            refine ⟨j, hj, ?_⟩
            have hsec : (j + t * P.e) % P.d = k := hsec_down j k t ht hjk hk
            have hmem : valOf P r k s ∈ downPairO P r k := mem_downPairO_U P (by omega) hsc
            rw [htr] at hmem ⊢
            exact mem_excursionO_down_U P ht hsec hmem
          · -- s>c(k,r) (even r): up group R=r+1 (index tup=m-t) Drev tail/end.
            by_cases hsend : s = LkOf P.q P.d P.e k - 1
            · subst hsend
              by_cases hrq : r = P.α - 1
              · -- top row: last up group (idx m-1) end; κ=(k+e)%d.
                subst hrq
                obtain ⟨j2, hj2, hjk2⟩ := hchoose ((((k + P.e) % P.d) + (m - 1) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
                have htup : m - 1 < m := by omega
                have hκ : ((k + P.e) % P.d) < P.d := Nat.mod_lt _ P.hdpos
                have hsec2 : (j2 + (m - (m - 1)) * P.e) % P.d = (k + P.e) % P.d :=
                  hsec_up j2 _ _ htup hjk2 hκ
                have hmem : valOf P (P.α - 1) k (LkOf P.q P.d P.e k - 1) ∈
                    upGroupO P (3 + 2 * (m - 1)) ((j2 + (m - (m - 1)) * P.e) % P.d) := by
                  have h1 := mem_upGroupO_end P (r := 3 + 2 * (m - 1)) (k := (j2 + (m - (m - 1)) * P.e) % P.d)
                  have hstep : (((k + P.e) % P.d) + P.d - P.e) =
                      ((k + P.e) % P.d) + (P.d - P.e) := by have hed := P.hed; omega
                  have hend : (((j2 + (m - (m - 1)) * P.e) % P.d) + P.d - P.e) % P.d = k := by
                    rw [hsec2]
                    rw [hstep]
                    have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
                      intro x y; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    rw [hX]
                    have heq2 : ((k + P.e) + (P.d - P.e)) = k + P.d := by have hed := P.hed; omega
                    have hmodk : (k + P.d) % P.d = k := by
                      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]
                    rw [heq2, hmodk]
                  rw [hend] at h1
                  have hαm : P.α = 2 * m + 3 := hαeq
                  have hrow_eq : 3 + 2 * (m - 1) + 1 = P.α - 1 := by omega
                  rw [hrow_eq] at h1
                  exact h1
                refine ⟨j2, hj2, ?_⟩
                unfold excursionO
                simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m - 1, List.mem_range.mpr htup, ?_⟩)))
                have hm2 : ((P.α - 3) / 2) = m := by rw [← hmdef]
                rw [hm2]
                exact hmem
              · -- end point in up group R=r-1 (idx m-1-t); κ with (κ+d-e)%d=k.
                obtain ⟨j2, hj2, hjk2⟩ := hchoose ((((k + P.e) % P.d) + (m - 1 - t) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
                have htup : m - 1 - t < m := by omega
                have hκ : ((k + P.e) % P.d) < P.d := Nat.mod_lt _ P.hdpos
                have hsec2 : (j2 + (m - (m - 1 - t)) * P.e) % P.d = (k + P.e) % P.d :=
                  hsec_up j2 _ _ htup hjk2 hκ
                refine ⟨j2, hj2, ?_⟩
                have hend : (((j2 + (m - (m - 1 - t)) * P.e) % P.d) + P.d - P.e) % P.d = k := by
                  rw [hsec2]
                  have hstep : (((k + P.e) % P.d) + P.d - P.e) =
                      ((k + P.e) % P.d) + (P.d - P.e) := by have hed := P.hed; omega
                  rw [hstep]
                  have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
                    intro x y; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  rw [hX]
                  have heq2 : ((k + P.e) + (P.d - P.e)) = k + P.d := by have hed := P.hed; omega
                  have hmodk : (k + P.d) % P.d = k := by
                    rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]
                  rw [heq2, hmodk]
                have hmem : valOf P r k (LkOf P.q P.d P.e k - 1) ∈
                    upGroupO P (3 + 2 * (m - 1 - t)) ((j2 + (m - (m - 1 - t)) * P.e) % P.d) := by
                  have h1 := mem_upGroupO_end P (r := 3 + 2 * (m - 1 - t)) (k := (j2 + (m - (m - 1 - t)) * P.e) % P.d)
                  rw [hend] at h1
                  have hαm : P.α = 2 * m + 3 := hαeq
                  have htr' : r = P.α - 1 - 2 * t := htr
                  have hrow_eq : 3 + 2 * (m - 1 - t) + 1 = r := by omega
                  rw [hrow_eq] at h1
                  exact h1
                unfold excursionO
                simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m - 1 - t, List.mem_range.mpr htup, ?_⟩)))
                have hm2 : ((P.α - 3) / 2) = m := by rw [← hmdef]
                rw [hm2]
                exact hmem
            · -- s<Lk-1, s>c(k,r): up group R=r+1 (idx m-t) Drev tail, row r.
              have htge : 1 ≤ t := by
                have hαm : P.α = 2 * m + 3 := hαeq
                have htr' : r = P.α - 1 - 2 * t := htr
                by_cases ht0 : t = 0
                · exfalso
                  have hrq : r = P.q := by have hα2 := P.hα; omega
                  have hct : cOf P.d P.e k r = LkOf P.q P.d P.e k - 2 := by
                    rw [hrq]; exact cOf_top hq
                  omega
                · omega
              obtain ⟨j2, hj2, hjk2⟩ := hchoose ((k + (m - t) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
              have htup : m - t < m := by omega
              have hsec2 : (j2 + (m - (m - t)) * P.e) % P.d = k :=
                hsec_up j2 k (m - t) htup hjk2 hk
              refine ⟨j2, hj2, ?_⟩
              have hmem : valOf P r k s ∈ upGroupO P (3 + 2 * (m - t)) k := by
                have heq : 3 + 2 * (m - t) - 1 = r := by
                  have hαm : P.α = 2 * m + 3 := hαeq
                  have htr' : r = P.α - 1 - 2 * t := htr
                  omega
                have h1 := mem_upGroupO_Drev_tail P hda hq hk (r := 3 + 2 * (m - t)) (k := k) (s := s)
                  (by
                    rw [heq]; omega)
                  (by omega) hsend
                rw [heq] at h1
                exact h1
              unfold excursionO
              simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m - t, List.mem_range.mpr htup, ?_⟩)))
              have hm2 : ((P.α - 3) / 2) = m := by rw [← hmdef]
              rw [hm2, hsec2]
              exact hmem
      · -- up 支：r=3+2t，t=(r-3)/2 < m。
        set t := (r - 3) / 2 with htdef
        have ht : t < m := by omega
        have htr : r = 3 + 2 * t := by omega
        by_cases hs0 : s = 0
        · subst hs0
          -- (r,k,0)（r 奇 ≥3）在 down 组 R=r+1 的 end 点：组扇区 κ=(k+d-e)%d 使 (κ+e)%d=k。
          obtain ⟨j2, hj2, hjk2⟩ := hchoose ((((k + P.d - P.e) % P.d) + (m - ((P.α - r - 2) / 2)) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
          have htd : (P.α - r - 2) / 2 < m := by have hαm : P.α = 2 * m + 3 := hαeq; omega
          have hκ : ((k + P.d - P.e) % P.d) < P.d := Nat.mod_lt _ P.hdpos
          have hsecκ : (j2 + ((P.α - r - 2) / 2) * P.e) % P.d = (k + P.d - P.e) % P.d :=
            hsec_down j2 _ _ htd hjk2 hκ
          refine ⟨j2, hj2, ?_⟩
          have hend : (((j2 + ((P.α - r - 2) / 2) * P.e) % P.d) + P.e) % P.d = k := by
            rw [hsecκ]
            have hX : ∀ x y : ℕ, ((x % P.d) + y) % P.d = (x + y) % P.d := by
              intro x y; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hX]
            have heq : (k + P.d - P.e) + P.e = k + P.d := by have hed : P.e < P.d := P.hed; omega
            have hmodk : (k + P.d) % P.d = k := by
              rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]
            rw [heq, hmodk]
          have hmem : valOf P r k 0 ∈ downPairO P (r + 1) ((j2 + ((P.α - r - 2) / 2) * P.e) % P.d) := by
            have h1 := mem_downPairO_end P (r := r + 1) (k := (j2 + ((P.α - r - 2) / 2) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
            rw [hend] at h1
            have hroweq : r + 1 - 1 = r := by omega
            rw [hroweq] at h1
            exact h1
          unfold excursionO
          simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
          refine Or.inl ⟨(P.α - r - 2) / 2, List.mem_range.mpr htd, ?_⟩
          have hrow_eq : r + 1 = P.α - 1 - 2 * ((P.α - r - 2) / 2) := by have hαm : P.α = 2 * m + 3 := hαeq; omega
          rw [← hrow_eq]
          exact hmem
        · by_cases hsc : s ≤ cOf P.d P.e k r
          · obtain ⟨j, hj, hjk⟩ := hchoose ((k + t * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
            refine ⟨j, hj, ?_⟩
            have hsec : (j + (m - t) * P.e) % P.d = k :=
              hsec_up j k t ht hjk hk
            have hmem : valOf P r k s ∈ upGroupO P r k := mem_upGroupO_Urev P (by omega) hsc
            rw [htr] at hmem ⊢
            unfold excursionO
            simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨t, List.mem_range.mpr ht, ?_⟩)))
            rw [← hmdef]
            have hsec2 : (j + (m - t) * P.e) % P.d = k := hsec
            rw [hsec2]
            exact hmem
          · -- s>c(k,r) (odd r): down group R=r+1 D segment (row r), all s incl. L-1.
            obtain ⟨j2, hj2, hjk2⟩ := hchoose ((k + (m - ((P.α - r - 2) / 2)) * P.e) % P.d) (Nat.mod_lt _ P.hdpos)
            have htd : (P.α - r - 2) / 2 < m := by have hαm : P.α = 2 * m + 3 := hαeq; omega
            have hsec2 : (j2 + ((P.α - r - 2) / 2) * P.e) % P.d = k :=
              hsec_down j2 k ((P.α - r - 2) / 2) htd hjk2 hk
            refine ⟨j2, hj2, ?_⟩
            have htd_eq : (P.α - r - 2) / 2 = m - 1 - t := by have hαm : P.α = 2 * m + 3 := hαeq; omega
            have hmem : valOf P r k s ∈ downPairO P (r + 1) k :=
              mem_downPairO_D P (by omega) (by omega)
            unfold excursionO
            simp only [List.append_assoc, List.mem_append, List.mem_flatMap]
            refine Or.inl ⟨(P.α - r - 2) / 2, List.mem_range.mpr htd, ?_⟩
            rw [hsec2, htd_eq]
            have hrow_eq : r + 1 = P.α - 1 - 2 * (m - 1 - t) := by
              have hαm : P.α = 2 * m + 3 := hαeq
              have htr' : r = 3 + 2 * t := htr
              omega
            rw [hrow_eq] at hmem
            exact hmem

theorem tourListO_lt (hq2 : 2 ≤ P.q) : ∀ v ∈ tourListO P, v < P.α * P.S + P.d := by
  have hα3 : 3 ≤ P.α := by have := P.hα; omega
  have hseg_lt : ∀ (r k start len : ℕ), r < P.α →
      ∀ v ∈ posSeg P.S a r start len, v < P.α * P.S + P.d := by
    intro r k start len hr v hv
    rw [posSeg_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have h1 : omegaOf P.S a (start + i) < P.S := omegaOf_lt P.hSpos
    have h2 : r * P.S + omegaOf P.S a (start + i) < (r + 1) * P.S := by
      rw [Nat.add_mul, one_mul]; omega
    have h3 : (r + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
    omega
  have hsegB_lt : ∀ (r k start len : ℕ), r < P.α →
      ∀ v ∈ posSegB P.S a r start len, v < P.α * P.S + P.d := by
    intro r k start len hr v hv
    rw [posSegB_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have h1 : omegaOf P.S a (start + P.S - i) < P.S := omegaOf_lt P.hSpos
    have h2 : r * P.S + omegaOf P.S a (start + P.S - i) < (r + 1) * P.S := by
      rw [Nat.add_mul, one_mul]; omega
    have h3 : (r + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
    omega
  have hsegU_lt : ∀ r k, r < P.α → ∀ v ∈ segU P r k, v < P.α * P.S + P.d := by
    intro r k hr v hv
    exact hseg_lt r k _ _ hr v hv
  have hsegD_lt : ∀ r k, r < P.α → ∀ v ∈ segD P r k, v < P.α * P.S + P.d := by
    intro r k hr v hv
    exact hseg_lt r k _ _ hr v hv
  have hsegUrev_lt : ∀ r k, r < P.α → ∀ v ∈ segUrev P r k, v < P.α * P.S + P.d := by
    intro r k hr v hv
    exact hsegB_lt r k _ _ hr v hv
  have hsegDrev_lt : ∀ r k, r < P.α → ∀ v ∈ segDrev P r k, v < P.α * P.S + P.d := by
    intro r k hr v hv
    exact hsegB_lt r k _ _ hr v hv
  have hsegD0rev_lt : ∀ k, ∀ v ∈ segD0rev P k, v < P.α * P.S + P.d := by
    intro k v hv
    have hα1 : 1 ≤ P.α := by have := P.hα; omega
    exact hsegB_lt 0 k _ _ (by omega) v hv
  have hdown_lt : ∀ r k, r ≤ P.q → ∀ v ∈ downPairO P r k, v < P.α * P.S + P.d := by
    intro r k hr v hv
    unfold downPairO at hv
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hv
    rcases hv with h | h | h
    · have hrα : r < P.α := by have := P.hα; omega
      exact hsegU_lt r k hrα v h
    · have hrα : r - 1 < P.α := by have := P.hα; omega
      exact hsegD_lt (r - 1) k hrα v h
    · have hrα : r - 1 < P.α := by have := P.hα; omega
      rw [h]
      have h1 : omegaOf P.S a (((k + P.e) % P.d) * P.u + 0) < P.S := omegaOf_lt P.hSpos
      have h2 : (r - 1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (r - 1) * P.S + P.S = (r - 1 + 1) * P.S := by ring
      omega
  have hup_lt : ∀ r k, r + 1 < P.α → ∀ v ∈ upGroupO P r k, v < P.α * P.S + P.d := by
    intro r k hr v hv
    unfold upGroupO at hv
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with h | h | h | h
    · have htail : v ∈ segDrev P (r - 1) k := List.mem_of_mem_tail h
      have hrα : r - 1 < P.α := by omega
      exact hsegDrev_lt (r - 1) k hrα v htail
    · exact hsegUrev_lt r k (by omega) v h
    · rw [h]
      have h1 : omegaOf P.S a (k * P.u + 0) < P.S := omegaOf_lt P.hSpos
      have h2 : (r + 1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (r + 1) * P.S + P.S = (r + 1 + 1) * P.S := by ring
      omega
    · rw [h]
      have h1 : omegaOf P.S a (((k + P.d - P.e) % P.d) * P.u +
          (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) < P.S := omegaOf_lt P.hSpos
      have h2 : (r + 1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (r + 1) * P.S + P.S = (r + 1 + 1) * P.S := by ring
      omega
  have hspiral_lt : ∀ k, k < P.d → ∀ v ∈ spiralSectorO P k, v < P.α * P.S + P.d := by
    intro k hk v hv
    have hα1 : 1 ≤ P.α := by have := P.hα; omega
    unfold spiralSectorO at hv
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with h | h | h | h | h | h | h
    · exact hsegD0rev_lt k v h
    · rw [h]
      have h1 : omegaOf P.S a (k * P.u + cOf P.d P.e k 1) < P.S := omegaOf_lt P.hSpos
      have h2 : (1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (1) * P.S + P.S = (1 + 1) * P.S := by ring
      omega
    · have htail : v ∈ segUrev P 1 k := List.mem_of_mem_tail h
      exact hsegUrev_lt 1 k (by have hα' := P.hα; omega) v htail
    · rw [h]
      have h1 : omegaOf P.S a (k * P.u + 0) < P.S := omegaOf_lt P.hSpos
      have h2 : (1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (1) * P.S + P.S = (1 + 1) * P.S := by ring
      omega
    · rw [h]
      have h1 : omegaOf P.S a (k * P.u + 1) < P.S := omegaOf_lt P.hSpos
      have h2 : (0 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (0) * P.S + P.S = (0 + 1) * P.S := by ring
      omega
    · rw [h]
      have h1 : omegaOf P.S a (k * P.u + 0) < P.S := omegaOf_lt P.hSpos
      have h2 : (0 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (0) * P.S + P.S = (0 + 1) * P.S := by ring
      omega
    · rw [h]
      have h1 : omegaOf P.S a (((k + P.d - P.e) % P.d) * P.u +
          (LkOf P.q P.d P.e ((k + P.d - P.e) % P.d) - 1)) < P.S := omegaOf_lt P.hSpos
      have h2 : (0 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (0) * P.S + P.S = (0 + 1) * P.S := by ring
      omega
  have hspiral0_lt : ∀ K0, ∀ v ∈ spiralSector0O P K0, v < P.α * P.S + P.d := by
    intro K0 v hv
    unfold spiralSector0O at hv
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    have hα1 : 1 ≤ P.α := by have := P.hα; omega
    rcases hv with h | h | h | h | h
    · exact hsegD0rev_lt 0 v (List.mem_of_mem_tail h)
    · rw [h]
      have h1 : omegaOf P.S a (0 * P.u + cOf P.d P.e 0 1) < P.S := omegaOf_lt P.hSpos
      have h2 : (1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (1) * P.S + P.S = (1 + 1) * P.S := by ring
      omega
    · exact hsegUrev_lt 1 0 (by have hα' := P.hα; omega) v (List.mem_of_mem_tail h)
    · rw [h]
      have h1 : omegaOf P.S a (0 * P.u + 0) < P.S := omegaOf_lt P.hSpos
      have h2 : (2 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (2) * P.S + P.S = (2 + 1) * P.S := by ring
      omega
    · rw [h]
      have h1 : omegaOf P.S a (K0 * P.u + (LkOf P.q P.d P.e K0 - 1)) < P.S :=
        omegaOf_lt P.hSpos
      have h2 : (2 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
      unfold valOf
      have hexp : (2) * P.S + P.S = (2 + 1) * P.S := by ring
      omega
  have hbottom_lt : ∀ K0, K0 < P.d → ∀ v ∈ bottomOddO P K0, v < P.α * P.S + P.d := by
    intro K0 hK0 v hv
    unfold bottomOddO at hv
    by_cases hlong : (K0 + P.e) % P.d = 0
    · rw [if_pos hlong] at hv
      obtain h | h := List.mem_append.mp hv
      · obtain h | h := List.mem_append.mp h
        · obtain h | h := List.mem_append.mp h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            obtain h | h := h
            · rw [h]
              have h1 : omegaOf P.S a (0 * P.u + 0) < P.S := omegaOf_lt P.hSpos
              have h2 : (1 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
              unfold valOf
              have hexp : (1) * P.S + P.S = (1 + 1) * P.S := by ring
              omega
            · obtain h | h := h
              · rw [h]
                have h1 : omegaOf P.S a (0 * P.u + 1) < P.S := omegaOf_lt P.hSpos
                have h2 : (0 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
                unfold valOf
                have hexp : (0) * P.S + P.S = (0 + 1) * P.S := by ring
                omega
              · rw [h]
                have h1 : omegaOf P.S a (0 * P.u + 0) < P.S := omegaOf_lt P.hSpos
                have h2 : (0 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
                unfold valOf
                have hexp : (0) * P.S + P.S = (0 + 1) * P.S := by ring
                omega
          · exact hspiral_lt _ (JGs_lt P.hdpos) v h
        · simp only [List.mem_flatMap, List.mem_range] at h
          obtain ⟨i, hi, hmem⟩ := h
          have htail : v ∈ spiralSectorO P (JGs P.d P.e (i + 1)) := List.mem_of_mem_tail hmem
          exact hspiral_lt _ (JGs_lt P.hdpos) v htail
      · exact hspiral0_lt K0 v h
    · rw [if_neg hlong] at hv
      unfold bottomOddShort at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h
      · rw [h]
        have h1 : omegaOf P.S a (((K0 + P.e) % P.d) * P.u + 0) < P.S := omegaOf_lt P.hSpos
        have h2 : (2 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
        unfold valOf
        have hexp : (2) * P.S + P.S = (2 + 1) * P.S := by ring
        omega
      · rw [h]
        have h1 : omegaOf P.S a (K0 * P.u + (LkOf P.q P.d P.e K0 - 1)) < P.S :=
          omegaOf_lt P.hSpos
        have h2 : (2 + 1) * P.S ≤ P.α * P.S := Nat.mul_le_mul_right P.S (by have hα' := P.hα; omega)
        unfold valOf
        have hexp : (2) * P.S + P.S = (2 + 1) * P.S := by ring
        omega
  have hexc_lt : ∀ j, j < P.d → ∀ v ∈ excursionO P j, v < P.α * P.S + P.d := by
    intro j hj v hv
    have hαm : P.α = P.q + 1 := P.hα
    unfold excursionO at hv
    simp only [List.append_assoc, List.mem_append, List.mem_flatMap, List.mem_range] at hv
    rcases hv with h | h | h | h | h
    · obtain ⟨t, ht, hmem⟩ := h
      have hrow_le : P.α - 1 - 2 * t ≤ P.q := by
        have ht' : t < (P.α - 3) / 2 := ht
        omega
      exact hdown_lt _ _ hrow_le v hmem
    · exact hsegU_lt 2 _ (by omega) v h
    · exact hsegD_lt 1 _ (by omega) v h
    · exact hbottom_lt _ (Nat.mod_lt _ P.hdpos) v h
    · obtain ⟨t, ht, hmem⟩ := h
      have hrow_lt : (3 + 2 * t) + 1 < P.α := by omega
      exact hup_lt _ _ hrow_lt v hmem
  intro v hv
  unfold tourListO at hv
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton] at hv
  obtain ⟨s, hs, hmem⟩ := hv
  rcases hmem with h | h
  · have hj : JFp P.d P.e s < P.d := Nat.mod_lt _ P.hdpos
    exact hexc_lt _ hj v h
  · rw [h]
    have h1 : ((JFp P.d P.e s + P.e) % P.d) < P.d := Nat.mod_lt _ P.hdpos
    omega

theorem tourListO_surj (hda : P.d < a) (hq : 1 ≤ P.q) (hq2 : 2 ≤ P.q)
    (hqcop : Nat.Coprime P.e P.d) (hd2 : 2 ≤ P.d) (hαpos : 3 ≤ P.α)
    (hαodd : (P.α - 3) % 2 = 0) :
    ∀ v, v < P.α * P.S + P.d → v ∈ tourListO P := by
  intro v hv
  by_cases hv1 : v < P.α * P.S
  · obtain ⟨r, k, sv, hr, hk, hs, hval⟩ := valOf_surj P hda hv1
    obtain ⟨j, hj, hmem⟩ := mem_excursionO_of_point P hda hq hq2 hqcop hd2 hαpos hαodd hr hk hs
    obtain ⟨s, hsd, hjs⟩ := JFp_surj P.hdpos hqcop hj
    unfold tourListO
    simp only [List.mem_flatMap, List.mem_range, List.mem_append]
    refine ⟨s, hsd, Or.inl ?_⟩
    rw [hjs]
    rw [← hval]
    exact hmem
  · have hv2 : P.α * P.S ≤ v := by omega
    set w := v - P.α * P.S with hwdef
    have hwlt : w < P.d := by omega
    obtain ⟨s, hsd, hs⟩ := JFp_surj P.hdpos hqcop (J := (w + P.d - P.e) % P.d) (Nat.mod_lt _ P.hdpos)
    unfold tourListO
    simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton]
    refine ⟨s, hsd, Or.inr ?_⟩
    have hcomp : (JFp P.d P.e s + P.e) % P.d = w := by
      rw [hs]
      rw [mod_step P P.hdpos]
      have hstep : (((w + P.d - P.e) % P.d) + P.e) % P.d = ((w + P.d - P.e) + P.e) % P.d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : (w + P.d - P.e) + P.e = w + P.d := by have hed := P.hed; omega
      rw [h1]
      have hwlt' : w < P.d := hwlt
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hwlt'
    rw [hcomp]
    omega

end Leaper
