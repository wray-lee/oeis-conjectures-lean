import Proofs.FibClosedC_Occ
import Proofs.MBonacciClosedC

/-!
# Closedness and c-step framework (main-proof.md section 4)

* Lemma 4.1 in return form: closed_return (a closed factor of length L ≥ 2 has a
  border of length l whose first return inside f[p:] is exactly L - l) and its
  converse closed_of_return.
* Lemma 4.3 in packaged form: closedStep_of / closedStepNO_of build a c-step from
  "Earlier and closed at L", "not Earlier at M+1" and "not closed on (L, M]".
-/

namespace MBonacciCC

theorem fac_append (m p a b : Nat) : fac m p (a + b) = fac m p a ++ fac m (p + a) b := by
  apply List.ext_getElem
  · simp [fac]
  · intro t h1 h2
    simp only [fac, List.length_map, List.length_range] at h1
    by_cases ht : t < a
    · rw [List.getElem_append_left (by simp [fac]; omega)]
      simp [fac]
    · rw [List.getElem_append_right (by simp [fac]; omega)]
      simp only [fac, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1; omega

theorem fac_drop_take (m p L q l : Nat) (h : q + l ≤ L) :
    ((fac m p L).drop q).take l = fac m (p + q) l := by
  apply List.ext_getElem
  · simp [fac]; omega
  · intro t h1 h2
    simp only [fac, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    congr 1; omega

theorem occ_fac_iff {m p L l q : Nat} :
    Occ (fac m p l) (fac m p L) q ↔ (fac m (p + q) l = fac m p l ∧ q + l ≤ L) := by
  rw [← occ_cond_iff]
  simp only [fac_length]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← fac_drop_take m p L q l (by omega)]; exact h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [fac_drop_take m p L q l h2]; exact h1, by omega⟩

theorem occ_ge_of_mem {x w : List Nat} {S : List Nat} (hS : S.Nodup)
    (hmem : ∀ q ∈ S, Occ x w q) : S.length ≤ occ x w := by
  unfold occ
  apply List.Subperm.length_le
  apply hS.subperm
  intro q hq
  have h := hmem q hq
  rw [← occ_cond_iff] at h
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, h⟩

theorem occ_le_of_sub {x w : List Nat} {S : List Nat} (hS : ∀ q, Occ x w q → q ∈ S) :
    occ x w ≤ S.length := by
  unfold occ
  apply List.Subperm.length_le
  apply ((List.nodup_range).filter _).subperm
  intro q hq
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  exact hS q ((occ_cond_iff _ _ _).1 hq.2)

/-- Lemma 4.1 (⇐). -/
theorem closed_of_return {m p L l : Nat} (hl : 0 < l) (hlL : l < L)
    (hret : fac m (p + (L - l)) l = fac m p l)
    (hfirst : ∀ i, 0 < i → i < L - l → fac m (p + i) l ≠ fac m p l) :
    IsClosed (fac m p L) := by
  apply closed_of_border (x := fac m p l)
  · intro h
    have := congrArg List.length h
    simp [fac_length] at this
    omega
  · refine ⟨fac m (p + l) (L - l), ?_⟩
    rw [← fac_append]
    congr 1; omega
  · refine ⟨fac m p (L - l), ?_⟩
    rw [← hret, ← fac_append]
    congr 1; omega
  · simp only [fac_length]; exact hlL
  · intro q hq
    rw [occ_fac_iff] at hq
    obtain ⟨h1, h2⟩ := hq
    simp only [fac_length]
    by_contra hne
    exact hfirst q (by omega) (by omega) h1

/-- Lemma 4.1 (⇒): a closed factor of length L ≥ 2 has a border of length l
whose first return in f[p:] is L - l. -/
theorem closed_return {m p L : Nat} (hc : IsClosed (fac m p L)) (h2 : 2 ≤ L) :
    ∃ l, 0 < l ∧ l < L ∧ fac m (p + (L - l)) l = fac m p l ∧
      ∀ i, 0 < i → i < L - l → fac m (p + i) l ≠ fac m p l := by
  rcases hc with h1 | ⟨x, hx, hpre, hsuf, hocc⟩
  · rw [fac_length] at h1; omega
  have hlL : x.length ≤ L := by have := hpre.length_le; rwa [fac_length] at this
  have hxe : x = fac m p x.length := by
    have := List.prefix_iff_eq_take.1 hpre
    rw [fac_take hlL] at this
    exact this
  have hl0 : 0 < x.length := List.length_pos_of_ne_nil hx
  have hd : x = (fac m p L).drop (L - x.length) := by
    have := List.suffix_iff_eq_drop.1 hsuf
    rwa [fac_length] at this
  have hsufE : fac m (p + (L - x.length)) x.length = x := by
    rw [← fac_drop_take m p L _ _ (by omega), ← hd]
    simp
  have hoccq : ∀ q, Occ x (fac m p L) q ↔ (fac m (p + q) x.length = x ∧ q + x.length ≤ L) := by
    intro q
    constructor
    · intro h
      rw [hxe] at h
      rw [occ_fac_iff] at h
      exact ⟨h.1.trans hxe.symm, h.2⟩
    · rintro ⟨h1, h2⟩
      rw [hxe, occ_fac_iff]
      exact ⟨h1.trans hxe, h2⟩
  have hlt : x.length < L := by
    by_contra hge
    have hle1 : occ x (fac m p L) ≤ [0].length := occ_le_of_sub (fun q hq => by
      rw [hoccq] at hq
      simp only [List.mem_singleton]
      omega)
    simp only [List.length_singleton] at hle1
    omega
  refine ⟨x.length, hl0, hlt, hsufE.trans hxe, ?_⟩
  intro i hi0 hi hcontra
  have hge3 : [0, i, L - x.length].length ≤ occ x (fac m p L) := by
    apply occ_ge_of_mem
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
      · intro h; simp at h; omega
      · intro h; simp at h; omega
    · intro q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [hoccq]; exact ⟨by rw [Nat.add_zero]; exact hxe.symm, by omega⟩
      · rw [hoccq]; exact ⟨by rw [hcontra]; exact hxe.symm, by omega⟩
      · rw [hoccq]; exact ⟨hsufE, by omega⟩
  simp only [List.length_cons, List.length_nil] at hge3
  omega

/-- Lemma 4.3 packaged (overlap allowed). -/
theorem closedStep_of {p L M : Nat} (hL : 0 < L) (hLM : L ≤ M) (hE : Earlier 2 p L)
    (hc : IsClosed (fac 2 p L)) (hnE : ¬ Earlier 2 p (M + 1))
    (hnc : ∀ L', L < L' → L' ≤ M → ¬ IsClosed (fac 2 p L')) : ClosedCStep 2 p L := by
  refine ⟨hL, Or.inl ⟨hE, hc⟩, ?_⟩
  rintro L' hL' ⟨hE', hc'⟩
  by_cases h : L' ≤ M
  · exact hnc L' hL' h hc'
  · exact hnE (Earlier_mono (by omega) hE')

/-- Lemma 4.3 packaged (no overlap). -/
theorem closedStepNO_of {p L M : Nat} (hL : 0 < L) (hLM : L ≤ M) (hE : EarlierNO 2 p L)
    (hc : IsClosed (fac 2 p L)) (hnE : ¬ EarlierNO 2 p (M + 1))
    (hnc : ∀ L', L < L' → L' ≤ M → ¬ IsClosed (fac 2 p L')) : ClosedCStepNO 2 p L := by
  refine ⟨hL, Or.inl ⟨hE, hc⟩, ?_⟩
  rintro L' hL' ⟨hE', hc'⟩
  by_cases h : L' ≤ M
  · exact hnc L' hL' h hc'
  · exact hnE (earlierNO_mono (by omega) hE')

end MBonacciCC
