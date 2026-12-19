import Proofs.KrullPudwell_Defs

namespace KrullPudwell

private theorem layered_tail {k : ℕ} {q : List ℕ} (h : Layered (k :: q)) : Layered q := by
  constructor
  · intro bad
    obtain ⟨i,j,l,a,b,c,d,e⟩ := contains231_iff.mp bad
    exact h.1 (contains231_iff.mpr ⟨i+1,j+1,l+1,by omega,by omega,by simp [c],d,e⟩)
  · intro bad
    obtain ⟨i,j,l,a,b,c,d,e⟩ := contains312_iff.mp bad
    exact h.2 (contains312_iff.mpr ⟨i+1,j+1,l+1,by omega,by omega,by simp [c],d,e⟩)

-- 首项 k 之后，任何小于 k 的值都不能排在更小的值或大于 k 的值之后。
private theorem peel {k s : ℕ} (d : ℕ) (r q : List ℕ)
    (hr : ∀ x ∈ r, k < x) (hk : s + d ≤ k)
    (hp : q.Perm ((List.range' s d).reverse ++ r)) (hl : Layered q)
    (ho : ∀ i j : ℕ, i < j → j < q.length → q.getD j 0 < k →
      q.getD j 0 < q.getD i 0 ∧ q.getD i 0 < k) :
    ∃ t, q = (List.range' s d).reverse ++ t ∧ t.Perm r ∧ Layered t := by
  induction d generalizing q with
  | zero => exact ⟨q, by simp, by simpa using hp, hl⟩
  | succ d ih =>
    rw [List.range'_concat, List.reverse_append] at hp ⊢
    simp only [one_mul, List.reverse_singleton, List.cons_append, List.nil_append] at hp ⊢
    have hm := hp.mem_iff.mpr List.mem_cons_self
    cases q with
    | nil => contradiction
    | cons x xs =>
      have he : x = s+d := by
        by_contra hn
        obtain ⟨j,hj,hx⟩ := List.mem_iff_getElem.mp ((List.mem_cons.mp hm).resolve_left (Ne.symm hn))
        have hj' : (x :: xs).getD (j+1) 0 = s+d := by
          rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hj, hx]
        have ha := ho 0 (j+1) (by omega) (by simp [hj]) (by omega)
        change (x :: xs).getD (j+1) 0 < x ∧ x < k at ha
        rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with h | h
        · contradiction
        rcases List.mem_append.mp h with h | h
        · have := List.mem_range'_1.mp (List.mem_reverse.mp h)
          omega
        · have := hr x h
          omega
      subst x
      obtain ⟨t,ht,pt,lt⟩ := ih xs (by omega) hp.cons_inv (layered_tail hl)
        (fun i j a b => ho (i+1) (j+1) (by omega) (by simp [b]))
      exact ⟨t, by rw [ht], pt, lt⟩

theorem layered_mem_layeredFrom (n s : ℕ) (q : List ℕ)
    (hp : q.Perm (List.range' s n)) (hl : Layered q) : q ∈ layeredFrom s n := by
  induction n using Nat.strong_induction_on generalizing s q with
  | _ n ih =>
    cases n with
    | zero =>
      have he : q = [] := hp.eq_nil
      simp [he, layeredFrom, wordsAux]
    | succ n =>
      cases q with
      | nil => have := hp.length_eq; simp at this
      | cons k xs =>
        have hk := List.mem_range'_1.mp (hp.mem_iff.mp List.mem_cons_self)
        let d := k - s
        let m := n + 1 - (d + 1)
        let r := List.range' (s + (d + 1)) m
        have he : s + d = k := by omega
        obtain ⟨hn,nx⟩ := List.nodup_cons.mp (hp.nodup_iff.mpr (List.nodup_range' 1))
        have split : List.range' s (d+1) ++ r = List.range' s (n+1) := by
          have h := List.range'_append (s := s) (m := d+1) (n := m) (step := 1)
          rw [one_mul, show d+1+m = n+1 by omega] at h
          exact h
        rw [← split] at hp
        have p := hp.trans ((List.reverse_perm _).append_right r).symm
        have eq : (List.range' s (d+1)).reverse = k :: (List.range' s d).reverse := by
          rw [List.range'_concat, List.reverse_append, one_mul, he]; simp
        rw [eq, List.cons_append] at p
        obtain ⟨t,ht,pt,lt⟩ := peel (k := k) d r xs
          (fun x h => by have := List.mem_range'_1.mp h; omega) (by omega) p.cons_inv
          (layered_tail hl) (by
            intro i j hij hj hjk
            have hi : i < xs.length := by omega
            have ne : xs.getD i 0 ≠ k := by
              rw [List.getD_eq_getElem _ _ hi]
              exact fun h => hn (h ▸ List.getElem_mem hi)
            have ne' : xs.getD i 0 ≠ xs.getD j 0 := by
              rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
              exact (List.pairwise_iff_getElem.mp nx) i j hi hj hij
            have a : ¬ k < xs.getD i 0 := fun h => hl.1 (contains231_iff.mpr
              ⟨0,i+1,j+1,by omega,by omega,by simp [hj],hjk,h⟩)
            have b : ¬ xs.getD i 0 < xs.getD j 0 := fun h => hl.2 (contains312_iff.mpr
              ⟨0,i+1,j+1,by omega,by omega,by simp [hj],h,hjk⟩)
            omega)
        rw [layeredFrom_succ]
        exact List.mem_flatMap.mpr ⟨d+1, List.mem_range'_1.mpr (by omega),
          List.mem_map.mpr ⟨t, ih m (by omega) _ t pt lt, by simp [eq, ht]⟩⟩

theorem layered_mem_layeredWords (q : List ℕ) (hp : q.Perm (List.range' 1 10))
    (hl : Layered q) : q ∈ layeredWords 10 := layered_mem_layeredFrom 10 1 q hp hl

#print axioms layered_mem_layeredFrom
#print axioms layered_mem_layeredWords
end KrullPudwell
