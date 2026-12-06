import Proofs.MBonacciClosedC_U

/-!
# Desubstitution (module C)

Formalizes the word-level facts used in proof-main.md sections 3 and 4:
unique zero positions of `subst m w ++ [0]`, block starts (`block_start`)
and cancellation of substitution at a block start (`desubst_at`).
-/

namespace MBonacciCC

/-- Start position of the image of `w.take i`. -/
def pos (m : ℕ) (w : List ℕ) (i : ℕ) : ℕ := (subst m (w.take i)).length

theorem pos_succ (m : ℕ) (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    pos m w (i + 1) = pos m w i + (phi m (w[i])).length := by
  have htake := List.take_succ_eq_append_getElem hi
  unfold pos
  rw [htake, subst_append]
  simp only [List.length_append]
  rw [show subst m [w[i]] = phi m (w[i]) by rw [subst_cons, subst_nil, List.append_nil]]

/-- Every zero in `subst m w ++ [0]` is at a block start (block uniqueness). -/
theorem zero_positions (m : ℕ) (w : List ℕ) {q : ℕ}
    (hq : q < (subst m w ++ [0]).length) (hz : (subst m w ++ [0])[q]? = some 0) :
    ∃ i ≤ w.length, q = pos m w i := by
  induction w generalizing q with
  | nil =>
      simp only [subst_nil, List.nil_append, List.length_cons, List.length_nil] at hq
      simp only [subst_nil, List.nil_append] at hz
      have hq0 : q = 0 := by omega
      subst q
      exact ⟨0, by simp, by rfl⟩
  | cons a w ih =>
      rw [subst_cons] at hz
      by_cases hqb : q < (phi m a).length
      · have hzero_b : (phi m a)[q]? = some 0 := by
          simpa [List.getElem?_append_left hqb] using hz
        obtain ⟨_, hv⟩ := List.getElem?_eq_some_iff.mp hzero_b
        have hq0 : q = 0 := by
          by_contra hnq
          have hcnt : (phi m a).count 0 ≥ 2 := by
            cases hphi : phi m a with
            | nil => simp [hphi] at hqb
            | cons c t =>
                have hc : c = 0 := by
                  have hh := phi_head_zero m a
                  simpa [hphi] using hh
                subst c
                rw [List.count_cons_self]
                have hmem : 0 ∈ t := by
                  rw [List.mem_iff_getElem?]
                  refine ⟨q - 1, ?_⟩
                  have hqpos : 0 < q := Nat.pos_of_ne_zero hnq
                  have hqi : q - 1 < t.length := by
                    have hlen : (phi m a).length = t.length + 1 := by simpa [hphi]
                    omega
                  have hget : t[q - 1]? = some 0 := by
                    rw [List.getElem?_eq_some_iff]
                    refine ⟨hqi, ?_⟩
                    have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.succ_le_of_lt hqpos)
                    have hvnext : (phi m a)[q - 1 + 1] = 0 := by simpa [hqeq] using hv
                    simpa [hphi] using hvnext
                  exact hget
                have htc : 0 < t.count 0 := List.count_pos_iff.2 hmem
                omega
          have hzcount := phi_count_zero m a
          omega
        subst q
        refine ⟨0, by simp, ?_⟩
        rfl
      · have hge : (phi m a).length ≤ q := by omega
        have hz_tail : (subst m w ++ [0])[q - (phi m a).length]? = some 0 := by
          simpa [List.getElem?_append_right hge] using hz
        have hlen_tail : q - (phi m a).length < (subst m w ++ [0]).length := by
          have hqtotal : q < (phi m a).length + (subst m w ++ [0]).length := by
            rw [subst_cons] at hq
            simpa [List.length_append, Nat.add_assoc] using hq
          exact Nat.sub_lt_left_of_lt_add hge hqtotal
        obtain ⟨i, hi, hpos⟩ := ih hlen_tail hz_tail
        refine ⟨i + 1, by simp [hi], ?_⟩
        unfold pos
        have htake : (a :: w).take (i + 1) = a :: w.take i := by simp
        rw [htake, subst_cons, List.length_append]
        have hposrev : (subst m (w.take i)).length = q - (phi m a).length := hpos.symm
        omega

/-- Blueprint C: a zero-headed factor starts at a block boundary. -/
theorem block_start (m : ℕ) (w y : List ℕ) (hw : ∀ a ∈ w, a < m) {q : ℕ}
    (hy0 : y.head? = some 0) (hy : y <+: (subst m w ++ [0]).drop q) :
    ∃ i ≤ w.length, q = pos m w i := by
  rcases hy with ⟨t, ht⟩
  have hz : (subst m w ++ [0])[q]? = some 0 := by
    have hd : (List.drop q (subst m w ++ [0])).head? = some 0 := by
      rw [← ht]
      simp [List.head?_append, hy0]
    have hdrop : ((subst m w ++ [0]).drop q)[0]? = some 0 := by
      simpa [List.head?_eq_getElem?] using hd
    simpa [List.getElem?_drop] using hdrop
  have hq_lt : q < (subst m w ++ [0]).length := (List.getElem?_eq_some_iff.mp hz).1
  exact zero_positions m w hq_lt hz


/-- In `subst m w ++ [0]`, the only zero in a φ-block is its first letter. -/
theorem phi_block_zero_unique (m a : ℕ) {q : ℕ} (hq : q < (phi m a).length)
    (hz : (phi m a)[q]? = some 0) : q = 0 := by
  by_contra hnq
  have hqpos : 0 < q := Nat.pos_of_ne_zero hnq
  have hcnt : (phi m a).count 0 ≥ 2 := by
    cases hphi : phi m a with
    | nil => simp [hphi] at hq
    | cons c t =>
        have hc : c = 0 := by
          have hh := phi_head_zero m a
          simpa [hphi] using hh
        subst c
        rw [List.count_cons_self]
        have hmem : 0 ∈ t := by
          rw [List.mem_iff_getElem?]
          refine ⟨q - 1, ?_⟩
          have hlen : (phi m a).length = t.length + 1 := by simpa [hphi]
          have hqi : q - 1 < t.length := by omega
          rw [List.getElem?_eq_some_iff]
          refine ⟨hqi, ?_⟩
          have hv := (List.getElem?_eq_some_iff.mp hz).2
          have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.succ_le_of_lt hqpos)
          have hv' : (phi m a)[q - 1 + 1] = 0 := by simpa [hqeq] using hv
          simpa [hphi] using hv'
        have htc : 0 < t.count 0 := List.count_pos_iff.2 hmem
        omega
  have hcount := phi_count_zero m a
  omega
end MBonacciCC










