import Proofs.ConjAW_ReturnF

namespace ConjAW

/-!
Long-segment return certificate interface for general A.
The A=5, big=true case is an 11-step certificate table. This file
states the return claim for long segments as `retLongW` (proved by
the same total-degree recursion as the short case; starting sum 2
is impossible by the V step), sharing the middle-segment offset
`L-(A-2)` with the short case.
-/

private theorem inBoxR_A_of_sum1 {A : ℕ} (hA : 2 ≤ A) {s : List ℕ}
    (hl : s.length = A) (hs : s.sum = 1) : InBoxR A A (boxVec (Lvec A A) s) := by
  rw [Lvec_self]
  have ht := (boxTotalW hl).trans hs
  refine ⟨ht.trans (Qk_R3 (by omega)).symm,?_⟩
  intro j hj
  have hm : kMir A A = A-1 := by unfold kMir; omega
  have hv : vK A (A-1) = 2 := vK_eq_two (by omega)
  have le : Lvec A (A-1) = A := by rw [Lvec_lt (by omega),if_neg (by omega)]
  have lo : loK A (A-1) = 0 := by unfold loK nK; rw [le]; omega
  simp only [Rlo,Rhi,lt_self_iff_false,if_false,hm,Lvec_self,CloHalf,ChiHalf,hv,
    if_true,lo,Qk_R2 hA,le]
  have hu := (pref_mono hj).trans ht.le
  by_cases h : j = 0
  · subst j; rw [pref_zero]; omega
  by_cases e : j = A
  · subst j; omega
  omega

/-- Long-segment return statement (conjunction form of
    `w5d1_*_ok`): total sum 6; starting sum 2 impossible (the V
    step exits only on one side at the top layer); starting sum 3
    gives an all-ones middle segment. -/
theorem retLongW {A : ℕ} (hA : 2 ≤ A) {z y ms : List ℕ}
    (hz : endsW A z) (hy : endsW A y)
    (h : runW (segSpecs A true) z ms y) :
    z.sum + y.sum = 6 ∧
    (z.sum = 2 → False) ∧
    (z.sum = 3 → runW ((segSpecs A true).take ((segSpecs A true).length - (A - 2)))
      z (ms.take ((segSpecs A true).length - (A - 2))) (onesW A)) := by
  obtain ⟨hlen, h0, hAe, hle⟩ := hz
  have hseg : segSpecs A true = specD A :: specU A :: specV A :: specU A ::
      (edPairs A (A - 2) ++ [specE A]) := by simp [segSpecs]
  refine ⟨segTotalW hA h, ?_, ?_⟩
  · intro hz2
    rw [hseg] at h
    match ms with
    | [] | [_] | [_, _] | [_, _, _] => simp [runW] at h
    | m₁ :: m₂ :: m₃ :: t =>
      simp only [runW] at h
      have hd := stepDU_sum2 hA h.1 h.2.1 hz2 hlen h0 hAe hle
      have hV := h.2.2.1
      rw [hd.2] at hV
      exact stepV_allzero_row0 hA hV
  · intro hz3
    have len : (segSpecs A true).length = 2*A+1 := by
      have e := segSpecs_length A hA true; simp at e; omega
    let c := (segSpecs A true).length - (A-2)
    have lc : c = A+3 := by unfold c; omega
    obtain ⟨w,f,b⟩ := runW_take (k := c) h
    obtain ⟨s,g,t⟩ := runW_take (k := 4) f
    have st : s.length = A ∧ s.sum = 1 := by
      rw [List.take_take, min_eq_left (show 4 ≤ c by omega),hseg] at g
      generalize (ms.take c).take 4 = q at g
      match q with
      | [a,b,d,e] =>
        simp only [List.take_succ_cons,List.take_zero,runW] at g
        have p := step_sum g.1 rfl
        have u := step_sum g.2.1 rfl
        have v := step_sum g.2.2.1 rfl
        have r := step_sum g.2.2.2.1 rfl
        simp only [specD,specU,specV] at p u v r g
        rw [← g.2.2.2.2,nxW_lengthW]; exact ⟨rfl,by omega⟩
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [runW] at g
    have ld : ((segSpecs A true).drop c).length = A-2 := by rw [List.length_drop]; omega
    have lt : ((segSpecs A true).take c).length = A+3 := by rw [List.length_take]; omega
    have ls : s.length = Lvec A A := by rw [Lvec_self,st.1]
    obtain ⟨lw,fw,-⟩ := boxRangeW (n := 2*A-1) hA t ls (by rw [List.length_drop]; omega) le_rfl (by
      intro i hi
      rw [List.length_drop] at hi
      have e := shiftSpecs_true_get_spec hA (A-2+(4+i)) (by omega)
      unfold shiftSpecs at e
      rw [List.getElem?_append_right (by exact ld.le.trans (by omega)),ld,Nat.add_sub_cancel_left,
        TBspec_ge (by omega),show A-2+(4+i)-2 = A+i by omega] at e
      rw [List.getElem?_drop]; exact e)
    have lw0 : w.length = Lvec A 0 := by rw [lw]; simpa using Lvec_symm A 0 (by omega)
    obtain ⟨-,-,bw⟩ := boxRangeW (n := A-2) hA b lw0 (by omega) (by omega) (by
      intro i hi
      have e := shiftSpecs_true_get_spec hA i (by omega)
      unfold shiftSpecs at e
      rw [List.getElem?_append_left (show i < ((segSpecs A true).drop c).length from hi),TBspec_lt (by omega)] at e
      rwa [Nat.zero_add])
    have sy := segTotalW hA h
    have ew := eq_onesW_of_inBoxR_end_inBoxC_zero hA lw0 (fw (inBoxR_A_of_sum1 hA st.1 st.2))
      (bw (inBoxC_of_endsW_sum3 hA hy (by omega)).2)
    subst w; exact f

#print axioms retLongW
end ConjAW
