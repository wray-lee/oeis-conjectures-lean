import Proofs.MuDiv_GenOddS
import Mathlib.Tactic.Ring

/-!
# α 奇情形：`exists_tour_gen_odd`

α 奇时 q 偶 ≥2，tourListO 由 d 个 excursion 块（JFp 序）与尾点 p 拼成。
链走 valRel2（GenOddA 的 tourListO_chain），nodup 走长度+覆盖
（tourListO_length + tourListO_surj），闭合接缝为末 p 点到首点（rel_p_to_A 运输）。
-/

namespace Leaper

theorem exists_tour_gen_odd (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hod : b / (b - a) % 2 = 1) :
    ∃ E : Finset (Sym2 (Fin (b / (b - a) * (a + b) + (b - a)))),
      IsTour (piGraph a b (b / (b - a) * (a + b) + (b - a))) E := by
  obtain ⟨P⟩ := gen_facts hab hb2 hcop hd
  have hαodd' : P.α % 2 = 1 := by
    have h1 : P.α = b / (b - a) := P.hα_eq_div
    rw [h1]; exact hod
  have hq2 : 2 ≤ P.q := by
    have hα : P.α = P.q + 1 := P.hα
    have hα2 : P.α ≥ 2 := by
      have h1 : P.α = b / (b - a) := P.hα_eq_div
      have hdiv : 2 ≤ b / (b - a) := by
        have hd1 : P.d = b - a := P.hd
        have hpos : 0 < b - a := by omega
        rw [Nat.le_div_iff_mul_le hpos]
        omega
      omega
    omega
  have hq1 : 1 ≤ P.q := by omega
  have hαpos : 3 ≤ P.α := by
    have hα : P.α = P.q + 1 := P.hα
    omega
  have hαodd : (P.α - 3) % 2 = 0 := by omega
  have hda : P.d < a := odd_d_lt_a P hq1
  have hd2 : 2 ≤ P.d := by
    have h1 : P.d = b - a := P.hd
    omega
  have hbound : ∀ v ∈ tourListO P, v < P.α * P.S + P.d := tourListO_lt P hq2
  have hlen : (tourListO P).length = P.α * P.S + P.d :=
    tourListO_length P hq1 hq2 hαodd P.hcop_ed hd2
  have hne : tourListO P ≠ [] := by
    intro hempty
    rw [hempty] at hlen
    simp at hlen
    have hSpos : 0 < P.S := P.hSpos
    have hdpos : 0 < P.d := P.hdpos
    omega
  have hnodup : (tourListO P).Nodup :=
    nodup_of_length_surj hlen
      (tourListO_surj P hda hq1 hq2 P.hcop_ed hd2 hαpos hαodd)
  set tourList : List (Fin (P.α * P.S + P.d)) :=
    (tourListO P).pmap (fun v hv => (⟨v, hv⟩ : Fin (P.α * P.S + P.d))) hbound with hlist
  have hne_list : tourList ≠ [] := by
    intro hempty
    have hln := congrArg List.length hempty
    simp only [hlist, List.length_pmap, List.length_nil] at hln
    rw [hlen] at hln
    have hSpos : 0 < P.S := P.hSpos
    have hdpos : 0 < P.d := P.hdpos
    omega
  have hchain_list : tourList.IsChain (piGraph a b (P.α * P.S + P.d)).Adj :=
    chain_pmap_fin_gen2 (by omega) hab (tourListO_chain P hq1 hq2 hαodd) hbound
  have hgl : (tourListO P).getLast hne = P.α * P.S + ((JFp P.d P.e (P.d - 1) + P.e) % P.d) := by
    have h1' := List.getLast?_eq_some_getLast hne
    have hgl2 : (tourListO P).getLast? =
        some (P.α * P.S + ((JFp P.d P.e (P.d - 1) + P.e) % P.d)) := by
      unfold tourListO
      rw [flatMap_getLast (n := P.d) P.hdpos
        (fun i hi => by
          intro hempty
          have hlen2 := congrArg List.length hempty
          simp only [List.length_append, List.length_singleton, List.length_nil] at hlen2
          have hpos : 0 < (excursionO P (JFp P.d P.e i)).length := by
            have hj : JFp P.d P.e i < P.d := Nat.mod_lt _ P.hdpos
            have hh := excursionO_head P hq1 hq2 hαodd hj
            cases hxe : excursionO P (JFp P.d P.e i) with
            | nil => rw [hxe] at hh; simp at hh
            | cons x xs => simp
          omega)]
      rw [List.getLast?_append_of_ne_nil _ (by simp : ([P.α * P.S + ((JFp P.d P.e (P.d - 1) + P.e) % P.d)] : List ℕ) ≠ [])]
      simp
    rw [hgl2] at h1'
    exact Option.some.inj h1'.symm
  have hhd : (tourListO P).head hne = valOf P (P.α - 1) 0 1 := by
    have h2' := List.head?_eq_some_head hne
    have hhd2 : (tourListO P).head? = some (valOf P (P.α - 1) 0 1) := by
      unfold tourListO
      rw [flatMap_head (n := P.d) P.hdpos
        (fun i hi => by
          intro hempty
          have hlen2 := congrArg List.length hempty
          simp only [List.length_append, List.length_singleton, List.length_nil] at hlen2
          have hpos : 0 < (excursionO P (JFp P.d P.e i)).length := by
            have hj : JFp P.d P.e i < P.d := Nat.mod_lt _ P.hdpos
            have hh := excursionO_head P hq1 hq2 hαodd hj
            cases hxe : excursionO P (JFp P.d P.e i) with
            | nil => rw [hxe] at hh; simp at hh
            | cons x xs => simp
          omega)]
      have hJ0 : JFp P.d P.e 0 = 0 := by simp [JFp]
      have hne_exc : excursionO P (JFp P.d P.e 0) ≠ [] := by
        intro hempty
        have hh := excursionO_head P hq1 hq2 hαodd (show JFp P.d P.e 0 < P.d from Nat.mod_lt _ P.hdpos)
        rw [hempty] at hh
        simp at hh
      rw [List.head?_append_of_ne_nil _ hne_exc, hJ0]
      exact excursionO_head P hq1 hq2 hαodd (j := 0) (by omega)
    rw [hhd2] at h2'
    exact Option.some.inj h2'.symm
  have hclose_val : valRel2 a b (P.α * P.S + ((JFp P.d P.e (P.d - 1) + P.e) % P.d))
      (valOf P (P.α - 1) 0 1) := by
    have hsec : ((JFp P.d P.e (P.d - 1) + P.e) % P.d) = 0 := by
      have h1 : JFp P.d P.e (P.d - 1) = ((P.d - 1) * P.e) % P.d := rfl
      rw [h1, mod_step P P.hdpos]
      have h2 : ((P.d - 1) * P.e + P.e) % P.d = (P.d * P.e) % P.d := by
        have h3 : (P.d - 1) * P.e + P.e = P.d * P.e := by
          have hd1 : 1 ≤ P.d := P.hdpos
          calc (P.d - 1) * P.e + P.e = (P.d - 1 + 1) * P.e := by ring
            _ = P.d * P.e := by rw [Nat.sub_add_cancel hd1]
        rw [h3]
      rw [h2, Nat.mul_mod_right]
    have hrel := rel_p_to_A P (j := JFp P.d P.e (P.d - 1)) (Nat.mod_lt _ P.hdpos)
    rw [hsec] at hrel ⊢
    exact hrel
  have hclose_list : (piGraph a b (P.α * P.S + P.d)).Adj
      (tourList.getLast hne_list) (tourList.head hne_list) := by
    refine adj_of_valRel2_gen ?_ ?_
    · have h1 := getLast_pmap_fin_val_gen (tourListO P) hbound hne hne_list
      have h2 := head_pmap_fin_val_gen (tourListO P) hbound hne hne_list
      rw [hgl] at h1
      rw [hhd] at h2
      rw [h1, h2]
      exact hclose_val
    · have h1 := getLast_pmap_fin_val_gen (tourListO P) hbound hne hne_list
      have h2 := head_pmap_fin_val_gen (tourListO P) hbound hne hne_list
      rw [hgl] at h1
      rw [hhd] at h2
      rw [h1, h2]
      intro heq
      have hlt : valOf P (P.α - 1) 0 1 < P.α * P.S := valOf_lt P (by omega)
      omega
  have hnodup_list : tourList.Nodup := nodup_pmap_fin_gen hnodup hbound
  have hlen_list : tourList.length = P.α * P.S + P.d := by
    rw [hlist, List.length_pmap]
    exact hlen
  have hn3 : 3 ≤ P.α * P.S + P.d := by
    have hSpos : 0 < P.S := P.hSpos
    have hprod : 3 * 1 ≤ P.α * P.S := Nat.mul_le_mul hαpos hSpos
    omega
  have htour : IsTour (piGraph a b (P.α * P.S + P.d))
      (cycleEdges tourList hne_list hchain_list hclose_list) :=
    isTour_of_listCycle hne_list hchain_list hclose_list hnodup_list hlen_list hn3
  rw [← P.nstar_eq]
  exact ⟨_, htour⟩

end Leaper
