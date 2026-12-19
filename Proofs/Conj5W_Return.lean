import Proofs.Conj5W_ReturnT
namespace Leaper
theorem w5_return {b : Bool} {z y ms : List ℕ} (hz : w5Ends z) (hy : w5Ends y)
    (h : w5Run (w5Steps b) z ms y) : z.sum + y.sum = 6 ∧
    (z.sum = 2 → b = false ∧ ms[1]? = some 0) ∧
    (z.sum = 3 → w5Run (w5Steps b).dropLast.dropLast.dropLast z ms.dropLast.dropLast.dropLast [1,1,1,1,1]) := by
  have hy' := w5Ends_mem.mp hy
  have hz' := w5Ends_mem.mp hz
  have bounds : 2 ≤ z.sum ∧ z.sum ≤ 10 := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hz
    simp only [List.sum_cons,List.sum_nil]
    omega
  have start : z ∈ w5Start z.sum := List.mem_filter.mpr ⟨hz', by simp⟩
  generalize z.sum = s at bounds start ⊢
  have casesum : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 := by omega
  cases b <;> rcases casesum with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w5d0_2_ok start hy' h
  · exact w5d0_3_ok start hy' h
  · exact w5d0_4_ok start hy' h
  · exact w5d0_5_ok start hy' h
  · exact w5d0_6_ok start hy' h
  · exact w5d0_7_ok start hy' h
  · exact w5d0_8_ok start hy' h
  · exact w5d0_9_ok start hy' h
  · exact w5d0_10_ok start hy' h
  · exact w5d1_2_ok start hy' h
  · exact w5d1_3_ok start hy' h
  · exact w5d1_4_ok start hy' h
  · exact w5d1_5_ok start hy' h
  · exact w5d1_6_ok start hy' h
  · exact w5d1_7_ok start hy' h
  · exact w5d1_8_ok start hy' h
  · exact w5d1_9_ok start hy' h
  · exact w5d1_10_ok start hy' h

#print axioms w5_return
end Leaper
