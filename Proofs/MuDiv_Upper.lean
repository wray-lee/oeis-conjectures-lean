import Proofs.MuDiv_UpperSeg
import Proofs.MuDiv_Defs

/-!
# Upper bound for `muDiv a (a+1)`: the Hamiltonian cycle at `n = a*(2a+1)+1`

Chain lemmas for the value segments of `MuDiv_UpperSeg`, the assembled
`valRel`-chain over `tourValsU a`, its bound and global nodup, and the two
main theorems: a tour at `n = a*(2a+1)+1` exists, giving
`muDiv a (a+1) ≤ a*(2a+1)+1`.
-/

namespace Leaper

/-! ## Segment chains -/

theorem headSegU_chain {a : ℕ} (ha : 2 ≤ a) :
    (headSegU a).IsChain (valRel a) := by
  unfold headSegU
  have hpairs : ((List.range (a - 1)).flatMap
      (fun k => [a * 1 + (k + 1), a * 0 + (k + 1)])).IsChain (valRel a) := by
    apply pairs_chain
    · intro k _
      right; left; omega
    · intro k hk
      right; right; left; omega
  refine chain_append (List.isChain_singleton _) hpairs ?_
  intro x hx y hy
  simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
  subst hx
  by_cases h1 : a - 1 = 0
  · omega
  · rw [pairs_head (a - 1) h1] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    right; right; left; omega

theorem getLast?_append_r {l₁ l₂ : List ℕ} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  rw [List.getLast?_append_of_ne_nil]
  simp [h]

theorem getLast?_pair_append {l : List ℕ} {x y : ℕ} :
    (l ++ [x, y]).getLast? = some y := by
  rw [getLast?_append_r (by simp)]
  simp

theorem head?_append_l {l₁ l₂ : List ℕ} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := List.head?_append_of_ne_nil l₁ h

theorem aSegU_chain {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (aSegU a m).IsChain (valRel a) := by
  have hp1 : ((List.range (2 * m + 1)).flatMap
      (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)])).IsChain
      (valRel a) := by
    apply pairs_chain
    · intro k _
      right; left
      have e : a * (4 * m + 4) = a * (4 * m + 3) + a := by ring
      omega
    · intro k hk
      right; right; left
      have e : a * (4 * m + 4) = a * (4 * m + 3) + a := by ring
      omega
  have hp2 : ((List.range (a - 1 - (2 * m + 1 + 1))).flatMap
      (fun k => [a * (4 * m + 5) + (2 * m + 1 + 1 + 1 + k),
                 a * (4 * m + 4) + (2 * m + 1 + 1 + 1 + k)])).IsChain (valRel a) := by
    apply pairs_chain
    · intro k _
      right; left
      have e : a * (4 * m + 5) = a * (4 * m + 4) + a := by ring
      omega
    · intro k _
      right; right; left
      have e : a * (4 * m + 5) = a * (4 * m + 4) + a := by ring
      omega
  unfold aSegU
  by_cases hmid : 2 * m + 1 + 1 ≤ a - 1
  · have hpre : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] : List ℕ).IsChain
        (valRel a) := by
      simp only [List.isChain_pair]
      left
      have e : a * (4 * m + 3) = a * (4 * m + 2) + a := by ring
      omega
    have hmidc : (if 2 * m + 1 + 1 ≤ a - 1 then
        [a * (4 * m + 4) + (2 * m + 1 + 1)] else ([] : List ℕ)).IsChain (valRel a) := by
      simp only [hmid, if_true]
      exact List.isChain_singleton _
    have step1 : (([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
        (List.range (2 * m + 1)).flatMap
          (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)])).IsChain
        (valRel a)) := by
      refine chain_append hpre hp1 ?_
      intro x hx y hy
      have hgl : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] : List ℕ).getLast? =
          some (a * (4 * m + 3) + 0) := rfl
      rw [hgl] at hx
      rw [pairs_head _ (by omega : (2 * m + 1) ≠ 0)] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      right; right; left
      have e : a * (4 * m + 4) = a * (4 * m + 3) + a := by ring
      omega
    have step2 : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
        (List.range (2 * m + 1)).flatMap
          (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)]) ++
        (if 2 * m + 1 + 1 ≤ a - 1 then [a * (4 * m + 4) + (2 * m + 1 + 1)]
         else ([] : List ℕ))).IsChain (valRel a) := by
      refine chain_append step1 hmidc ?_
      intro x hx y hy
      have hgl : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
          (List.range (2 * m + 1)).flatMap
            (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)])).getLast? =
          some (a * (4 * m + 3) + (2 * m + 1)) := by
        rw [getLast?_append_r (by
          simp [List.ne_nil_of_length_pos (by simp : 0 <
            ((List.range (2 * m + 1)).flatMap
              (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)])).length)])]
        have h := pairs_getLast (f := fun k => a * (4 * m + 4) + (k + 1))
          (g := fun k => a * (4 * m + 3) + (k + 1)) (2 * m + 1) (by omega)
        rw [h]
        congr 1
      rw [hgl] at hx
      simp only [hmid, if_true, List.head?_singleton, Option.mem_some_iff] at hy
      simp only [Option.mem_some_iff] at hx
      rw [← hx, ← hy]
      right; right; left
      have e : a * (4 * m + 4) = a * (4 * m + 3) + a := by ring
      omega
    refine chain_append step2 hp2 ?_
    intro x hx y hy
    have hgl : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
        (List.range (2 * m + 1)).flatMap
          (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)]) ++
        (if 2 * m + 1 + 1 ≤ a - 1 then [a * (4 * m + 4) + (2 * m + 1 + 1)]
         else ([] : List ℕ))).getLast? =
        some (a * (4 * m + 4) + (2 * m + 1 + 1)) := by
      rw [getLast?_append_r (by simp [hmid])]
      simp [hmid]
    rw [hgl] at hx
    by_cases h2 : a - 1 - (2 * m + 1 + 1) = 0
    · simp only [h2, List.range_zero, List.flatMap_nil, List.head?_nil] at hy
      simp at hy
    · rw [pairs_head _ h2] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      right; right; left
      have e : a * (4 * m + 5) = a * (4 * m + 4) + a := by ring
      omega
  · have hpre : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] : List ℕ).IsChain
        (valRel a) := by
      simp only [List.isChain_pair]
      left
      have e : a * (4 * m + 3) = a * (4 * m + 2) + a := by ring
      omega
    have hmidc : (if 2 * m + 1 + 1 ≤ a - 1 then
        [a * (4 * m + 4) + (2 * m + 1 + 1)] else ([] : List ℕ)).IsChain (valRel a) := by
      simp only [hmid, if_false]
      exact List.isChain_nil
    have step1 : (([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
        (List.range (2 * m + 1)).flatMap
          (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)])).IsChain
        (valRel a)) := by
      refine chain_append hpre hp1 ?_
      intro x hx y hy
      have hgl : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] : List ℕ).getLast? =
          some (a * (4 * m + 3) + 0) := rfl
      rw [hgl] at hx
      rw [pairs_head _ (by omega : (2 * m + 1) ≠ 0)] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      right; right; left
      have e : a * (4 * m + 4) = a * (4 * m + 3) + a := by ring
      omega
    have htail : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
        (List.range (2 * m + 1)).flatMap
          (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)]) ++
        (if 2 * m + 1 + 1 ≤ a - 1 then [a * (4 * m + 4) + (2 * m + 1 + 1)]
         else ([] : List ℕ))).IsChain (valRel a) := by
      refine chain_append step1 hmidc ?_
      intro x hx y hy
      simp only [hmid, if_false, List.head?_nil] at hy
      simp at hy
    have h2empty : a - 1 - (2 * m + 1 + 1) = 0 := by omega
    simp only [h2empty, List.range_zero, List.flatMap_nil, List.append_nil]
    exact htail

theorem dSegU_chain {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (dSegU a m).IsChain (valRel a) := by
  have hmain : ((List.range (a - 1 - (2 * m + 1))).flatMap
      (fun k => [a * (4 * m + 2) + (a - 1 - k), a * (4 * m + 3) + (a - 1 - k)])).IsChain
      (valRel a) := by
    apply pairs_chain
    · intro k _
      refine Or.inl ?_
      have e : a * (4 * m + 3) = a * (4 * m + 2) + a := by ring
      omega
    · intro k hk
      refine Or.inr (Or.inr (Or.inr ?_))
      have e : a * (4 * m + 3) = a * (4 * m + 2) + a := by ring
      omega
  have hsing : ([a * (4 * m + 2) + (2 * m + 1)] : List ℕ).IsChain (valRel a) :=
    List.isChain_singleton _
  have hmain' : ((List.range (a - 1 - (2 * m + 1))).flatMap
      (fun k => [a * (4 * m + 2) + (a - 1 - k), a * (4 * m + 3) + (a - 1 - k)]) ++
      [a * (4 * m + 2) + (2 * m + 1)]).IsChain (valRel a) := by
    refine chain_append hmain hsing ?_
    intro x hx y hy
    by_cases hmn : a - 1 - (2 * m + 1) = 0
    · simp only [hmn, List.range_zero, List.flatMap_nil, List.getLast?_nil] at hx
      simp at hx
    · rw [pairs_getLast _ hmn] at hx
      simp only [List.head?_singleton, Option.mem_some_iff] at hy
      simp only [Option.mem_some_iff] at hx
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      have e : a * (4 * m + 3) = a * (4 * m + 2) + a := by ring
      omega
  unfold dSegU
  by_cases hm0 : m = 0
  · subst hm0
    simp only [if_pos rfl]
    refine chain_append hmain' (List.isChain_singleton _) ?_
    intro x hx y hy
    have hgl : ((List.range (a - 1 - (2 * 0 + 1))).flatMap
        (fun k => [a * (4 * 0 + 2) + (a - 1 - k),
          a * (4 * 0 + 3) + (a - 1 - k)]) ++
        [a * (4 * 0 + 2) + (2 * 0 + 1)]).getLast? =
        some (a * (4 * 0 + 2) + (2 * 0 + 1)) := by
      rw [getLast?_append_r (by simp)]
      rfl
    rw [hgl] at hx
    simp only [Option.mem_some_iff] at hx
    simp only [if_true, List.head?_singleton, Option.mem_some_iff] at hy
    rw [← hx, ← hy]
    refine Or.inr (Or.inr (Or.inr ?_))
    omega
  · have htail : (((List.range (2 * m)).flatMap
        (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)]) ++
        [a * (4 * m + 1) + 0, a * (4 * m) + 0]).IsChain (valRel a)) := by
      have hpairs : ((List.range (2 * m)).flatMap
          (fun k => [a * (4 * m + 1) + (2 * m - k),
            a * (4 * m + 2) + (2 * m - k)])).IsChain (valRel a) := by
        apply pairs_chain
        · intro k _
          refine Or.inl ?_
          have e : a * (4 * m + 2) = a * (4 * m + 1) + a := by ring
          omega
        · intro k _
          refine Or.inr (Or.inr (Or.inr ?_))
          have e : a * (4 * m + 2) = a * (4 * m + 1) + a := by ring
          omega
      refine chain_append hpairs (by
        simp only [List.isChain_pair]
        refine Or.inr (Or.inl ?_)
        have e : a * (4 * m + 1) = a * (4 * m) + a := by ring
        omega) ?_
      intro x hx y hy
      rw [pairs_getLast _ (by omega : (2 * m) ≠ 0)] at hx
      simp only [List.head?_cons, List.head?_singleton, Option.mem_some_iff] at hy
      simp only [Option.mem_some_iff] at hx
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      have e : a * (4 * m + 2) = a * (4 * m + 1) + a := by ring
      omega
    simp only [hm0, if_false]
    refine chain_append hmain' htail ?_
    intro x hx y hy
    have hgl : ((List.range (a - 1 - (2 * m + 1))).flatMap
        (fun k => [a * (4 * m + 2) + (a - 1 - k),
          a * (4 * m + 3) + (a - 1 - k)]) ++
        [a * (4 * m + 2) + (2 * m + 1)]).getLast? =
        some (a * (4 * m + 2) + (2 * m + 1)) := by
      rw [getLast?_append_r (by simp)]
      rfl
    rw [hgl] at hx
    simp only [Option.mem_some_iff] at hx
    have hh2 : ((List.range (2 * m)).flatMap
        (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)]) ++
        [a * (4 * m + 1) + 0, a * (4 * m) + 0]).head? =
        ((List.range (2 * m)).flatMap
          (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)])).head? := by
      apply head?_append_l
      intro hempty
      have h0 : (0 : ℕ) < 2 * m := by omega
      have hmem : a * (4 * m + 1) + (2 * m - 0) ∈
          (List.range (2 * m)).flatMap
            (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)]) :=
        List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
      rw [hempty] at hmem
      simp at hmem
    rw [hh2] at hy
    rw [pairs_head _ (by omega : (2 * m) ≠ 0)] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    refine Or.inr (Or.inr (Or.inr ?_))
    have e : a * (4 * m + 2) = a * (4 * m + 1) + a := by ring
    omega

theorem cornerOddU_chain {a : ℕ} (ha : 2 ≤ a) :
    (cornerOddU a).IsChain (valRel a) := by
  have hpairs : ((List.range (a - 1)).flatMap
      (fun k => [a * (2 * a - 1) + (a - 1 - k), a * (2 * a) + (a - 1 - k)])).IsChain
      (valRel a) := by
    apply pairs_chain
    · intro k _
      refine Or.inl ?_
      have e : a * (2 * a) = a * (2 * a - 1) + a := by
        nth_rewrite 1 [show (2 * a : ℕ) = (2 * a - 1) + 1 from by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · intro k hk
      refine Or.inr (Or.inr (Or.inr ?_))
      have e : a * (2 * a) = a * (2 * a - 1) + a := by
        nth_rewrite 1 [show (2 * a : ℕ) = (2 * a - 1) + 1 from by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
  unfold cornerOddU
  have hpre : ([a * (2 * a) + 0, a * (2 * a + 1) + 0] : List ℕ).IsChain (valRel a) := by
    simp only [List.isChain_pair]
    refine Or.inl ?_
    have e : a * (2 * a + 1) = a * (2 * a) + a := by ring
    omega
  have step1 : (([a * (2 * a) + 0, a * (2 * a + 1) + 0] ++
      (List.range (a - 1)).flatMap
        (fun k => [a * (2 * a - 1) + (a - 1 - k), a * (2 * a) + (a - 1 - k)])).IsChain
      (valRel a)) := by
    refine chain_append hpre hpairs ?_
    intro x hx y hy
    have hgl : ([a * (2 * a) + 0, a * (2 * a + 1) + 0] : List ℕ).getLast? =
        some (a * (2 * a + 1) + 0) := rfl
    rw [hgl] at hx
    by_cases h1 : a - 1 = 0
    · omega
    · rw [pairs_head _ h1] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      have e : a * (2 * a + 1) = a * (2 * a) + a := by ring
      have e2 : a * (2 * a) = a * (2 * a - 1) + a := by
        nth_rewrite 1 [show (2 * a : ℕ) = (2 * a - 1) + 1 from by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
  refine chain_append step1 (by
    simp only [List.isChain_pair]
    refine Or.inr (Or.inl ?_)
    have e : a * (2 * a - 1) = a * (2 * a - 2) + a := by
      nth_rewrite 1 [show (2 * a - 1 : ℕ) = (2 * a - 2) + 1 from by omega]
      rw [Nat.mul_add, Nat.mul_one]
    omega) ?_
  intro x hx y hy
  have hgl : ([a * (2 * a) + 0, a * (2 * a + 1) + 0] ++
      (List.range (a - 1)).flatMap
        (fun k => [a * (2 * a - 1) + (a - 1 - k), a * (2 * a) + (a - 1 - k)])).getLast? =
      some (a * (2 * a) + 1) := by
    rw [getLast?_append_r (by
      intro hempty
      have h0 : (0 : ℕ) < a - 1 := by omega
      have hmem : a * (2 * a - 1) + (a - 1 - 0) ∈
          (List.range (a - 1)).flatMap
            (fun k => [a * (2 * a - 1) + (a - 1 - k), a * (2 * a) + (a - 1 - k)]) :=
        List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
      rw [hempty] at hmem
      simp at hmem)]
    rw [pairs_getLast _ (by omega : a - 1 ≠ 0)]
    congr 1
    omega
  rw [hgl] at hx
  simp only [List.head?_cons, List.head?_singleton, Option.mem_some_iff] at hx hy
  rw [← hx, ← hy]
  refine Or.inr (Or.inr (Or.inr ?_))
  have e : a * (2 * a) = a * (2 * a - 1) + a := by
        nth_rewrite 1 [show (2 * a : ℕ) = (2 * a - 1) + 1 from by omega]
        rw [Nat.mul_add, Nat.mul_one]
  omega

theorem cornerEvenU_chain {a : ℕ} :
    (cornerEvenU a).IsChain (valRel a) := by
  unfold cornerEvenU
  simp only [List.isChain_pair]
  refine Or.inr (Or.inl ?_)
  have e : a * (2 * a + 1) = a * (2 * a) + a := by ring
  omega

theorem cornerU_chain {a : ℕ} (ha : 2 ≤ a) :
    (cornerU a).IsChain (valRel a) := by
  unfold cornerU
  by_cases h : Odd a
  · simp only [h, if_true]
    exact cornerOddU_chain ha
  · simp only [h, if_false]
    exact cornerEvenU_chain

theorem aSegU_getLast?_eq {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (aSegU a m).getLast? =
      some (if 2 * m + 1 = a - 1 then a * (4 * m + 3) + (a - 1)
        else if a - 1 - (2 * m + 1 + 1) = 0 then a * (4 * m + 4) + (2 * m + 1 + 1)
        else a * (4 * m + 4) + (a - 1)) := by
  unfold aSegU
  by_cases htop : 2 * m + 1 = a - 1
  · rw [if_pos htop]
    have h2 : ¬ (2 * m + 1 + 1 ≤ a - 1) := by omega
    rw [if_neg h2]
    have h2e : a - 1 - (2 * m + 1 + 1) = 0 := by omega
    simp only [h2e, List.range_zero, List.flatMap_nil, List.append_nil]
    rw [getLast?_append_r (by
      intro hempty
      have h0 : (0 : ℕ) < 2 * m + 1 := by omega
      have hmem : a * (4 * m + 4) + (0 + 1) ∈
          (List.range (2 * m + 1)).flatMap
            (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)]) :=
        List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
      rw [hempty] at hmem
      simp at hmem)]
    rw [pairs_getLast _ (by omega : (2 * m + 1) ≠ 0)]
    congr 1
    omega
  · rw [if_neg htop]
    by_cases h2 : 2 * m + 1 + 1 ≤ a - 1
    · rw [if_pos h2]
      by_cases h2e : a - 1 - (2 * m + 1 + 1) = 0
      · rw [if_pos h2e]
        simp only [h2e, List.range_zero, List.flatMap_nil, List.append_nil]
        rw [getLast?_append_r (by simp)]
        simp
      · rw [if_neg h2e]
        rw [getLast?_append_r (by
          intro hempty
          have h0 : (0 : ℕ) < a - 1 - (2 * m + 1 + 1) := by omega
          have hmem : a * (4 * m + 5) + (2 * m + 1 + 1 + 1 + 0) ∈
              (List.range (a - 1 - (2 * m + 1 + 1))).flatMap
                (fun k => [a * (4 * m + 5) + (2 * m + 1 + 1 + 1 + k),
                  a * (4 * m + 4) + (2 * m + 1 + 1 + 1 + k)]) :=
            List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
          rw [hempty] at hmem
          simp at hmem)]
        rw [pairs_getLast _ h2e]
        congr 1
        omega
    · have h2e : a - 1 - (2 * m + 1 + 1) = 0 := by omega
      rw [if_pos h2e, if_neg h2]
      simp only [h2e, List.range_zero, List.flatMap_nil, List.append_nil]
      rw [getLast?_append_r (by
        intro hempty
        have h0 : (0 : ℕ) < 2 * m + 1 := by omega
        have hmem : a * (4 * m + 4) + (0 + 1) ∈
            (List.range (2 * m + 1)).flatMap
              (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)]) :=
          List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
        rw [hempty] at hmem
        simp at hmem)]
      rw [pairs_getLast _ (by omega : (2 * m + 1) ≠ 0)]
      congr 1
      omega

theorem headSegU_getLast?_eq {a : ℕ} (ha : 2 ≤ a) :
    (headSegU a).getLast? = some (a * 0 + (a - 1)) := by
  unfold headSegU
  rw [getLast?_append_r (by
    intro hempty
    have h0 : (0 : ℕ) < a - 1 := by omega
    have hmem : a * 1 + (0 + 1) ∈
        (List.range (a - 1)).flatMap (fun k => [a * 1 + (k + 1), a * 0 + (k + 1)]) :=
      List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
    rw [hempty] at hmem
    simp at hmem)]
  rw [pairs_getLast _ (by omega : a - 1 ≠ 0)]
  congr 1
  omega

theorem headSegU_head?_eq (a : ℕ) :
    (headSegU a).head? = some (a * 0 + 0) := rfl

theorem aSegU_head?_eq {a m : ℕ} :
    (aSegU a m).head? = some (a * (4 * m + 2) + 0) := rfl

theorem cornerOddU_head?_eq {a : ℕ} :
    (cornerOddU a).head? = some (a * (2 * a) + 0) := rfl

theorem cornerEvenU_head?_eq {a : ℕ} :
    (cornerEvenU a).head? = some (a * (2 * a + 1) + 0) := rfl

theorem cornerU_head?_eq {a : ℕ} :
    (cornerU a).head? = some (if Odd a then a * (2 * a) + 0 else a * (2 * a + 1) + 0) := by
  unfold cornerU
  by_cases h : Odd a
  · simp only [h, if_true]
    exact cornerOddU_head?_eq
  · simp only [h, if_false]
    exact cornerEvenU_head?_eq

theorem cornerOddU_getLast?_eq {a : ℕ} (ha : 2 ≤ a) :
    (cornerOddU a).getLast? = some (a * (2 * a - 2) + 0) := by
  unfold cornerOddU
  rw [getLast?_pair_append]

theorem cornerEvenU_getLast?_eq {a : ℕ} :
    (cornerEvenU a).getLast? = some (a * (2 * a) + 0) := rfl

theorem cornerU_getLast?_eq {a : ℕ} (ha : 2 ≤ a) :
    (cornerU a).getLast? =
      some (if Odd a then a * (2 * a - 2) + 0 else a * (2 * a) + 0) := by
  unfold cornerU
  by_cases h : Odd a
  · simp only [h, if_true]
    exact cornerOddU_getLast?_eq ha
  · simp only [h, if_false]
    exact cornerEvenU_getLast?_eq

theorem dSegU_getLast?_eq {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (dSegU a m).getLast? =
      some (if m = 0 then a * 1 + 0 else a * (4 * m) + 0) := by
  unfold dSegU
  by_cases hm0 : m = 0
  · subst hm0
    simp only [if_pos rfl, if_true]
    rw [getLast?_append_r (by simp)]
    simp
  · simp only [hm0, if_false]
    rw [getLast?_append_r (by
      intro hempty
      have h0 : (0 : ℕ) < 2 * m := by omega
      have hmem : a * (4 * m + 1) + (2 * m - 0) ∈
          (List.range (2 * m)).flatMap
            (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)]) ++
            [a * (4 * m + 1) + 0, a * (4 * m) + 0] :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩)
      rw [hempty] at hmem
      simp at hmem)]
    exact getLast?_pair_append

theorem dSegU_head?_eq {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (dSegU a m).head? =
      some (if a - 1 - (2 * m + 1) = 0 then a * (4 * m + 2) + (2 * m + 1)
        else a * (4 * m + 2) + (a - 1)) := by
  unfold dSegU
  by_cases hmn : a - 1 - (2 * m + 1) = 0
  · simp only [hmn, if_true, List.range_zero, List.flatMap_nil, List.nil_append]
    rw [head?_append_l (by simp)]
    rfl
  · simp only [hmn, if_false]
    have hne : ((List.range (a - 1 - (2 * m + 1))).flatMap
        (fun k => [a * (4 * m + 2) + (a - 1 - k), a * (4 * m + 3) + (a - 1 - k)])) ≠ [] := by
      intro hempty
      have h0 : (0 : ℕ) < a - 1 - (2 * m + 1) := by omega
      have hmem : a * (4 * m + 2) + (a - 1 - 0) ∈
          (List.range (a - 1 - (2 * m + 1))).flatMap
            (fun k => [a * (4 * m + 2) + (a - 1 - k), a * (4 * m + 3) + (a - 1 - k)]) :=
        List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, by simp⟩
      rw [hempty] at hmem
      simp at hmem
    have hne2 : (((List.range (a - 1 - (2 * m + 1))).flatMap
        (fun k => [a * (4 * m + 2) + (a - 1 - k), a * (4 * m + 3) + (a - 1 - k)]) ++
        [a * (4 * m + 2) + (2 * m + 1)]) ≠ []) := by
      simp [hne]
    rw [head?_append_l hne2, head?_append_l hne, pairs_head _ hmn]
    congr 1

theorem aSegs_chain {a : ℕ} (ha : 2 ≤ a) :
    ∀ Q : ℕ, Q ≤ a / 2 →
      ((List.range Q).flatMap (aSegU a)).IsChain (valRel a) := by
  intro Q
  induction Q with
  | zero => intro _; simp
  | succ Q ih =>
    intro hQle
    have hQle' : Q ≤ a / 2 := by omega
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    have hseg : (aSegU a Q).IsChain (valRel a) := by
      apply aSegU_chain ha
      omega
    by_cases hQ0 : Q = 0
    · subst hQ0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      exact hseg
    · refine chain_append (ih hQle') hseg ?_
      intro x hx y hy
      have hQpos : 0 < Q := by omega
      have hne : ((List.range Q).flatMap (aSegU a)) ≠ [] := by
        intro hempty
        have h0 : (0 : ℕ) < Q := hQpos
        have hmem : a * (4 * 0 + 2) + 0 ∈ (List.range Q).flatMap (aSegU a) := by
          rw [List.mem_flatMap]
          refine ⟨0, List.mem_range.mpr h0, ?_⟩
          rw [mem_aSegU]
          exact Or.inl rfl
        rw [hempty] at hmem
        simp at hmem
      have hgl : ((List.range Q).flatMap (aSegU a)).getLast? =
          (aSegU a (Q - 1)).getLast? := by
        have hQ1 : Q = (Q - 1) + 1 := by omega
        conv_lhs => rw [hQ1, List.range_succ, List.flatMap_append]
        simp only [List.flatMap_singleton]
        rw [getLast?_append_r (by simp [aSegU])]
      rw [hgl, aSegU_getLast?_eq ha (by omega)] at hx
      rw [aSegU_head?_eq] at hy
      simp only [Option.mem_some_iff] at hx hy
      have ht : 2 * (Q - 1) + 1 ≠ a - 1 := by omega
      rw [if_neg ht] at hx
      have e1 : a * (4 * Q + 4) = a * (4 * (Q - 1) + 4) + 4 * a := by
        nth_rewrite 1 [show (4 * Q : ℕ) = (4 * (Q - 1) + 4) from by omega]
        ring
      have e2 : a * (4 * Q + 2) = a * (4 * (Q - 1) + 4) + 2 * a := by
        nth_rewrite 1 [show (4 * Q : ℕ) = (4 * (Q - 1) + 4) from by omega]
        ring
      have e3 : a * (4 * (Q - 1) + 4) = a * (4 * Q) := by
        congr 1
        omega
      by_cases h2e : a - 1 - (2 * (Q - 1) + 1 + 1) = 0
      · rw [if_pos h2e] at hx
        rw [← hx, ← hy]
        refine Or.inr (Or.inr (Or.inl ?_))
        omega
      · rw [if_neg h2e] at hx
        rw [← hx, ← hy]
        refine Or.inr (Or.inr (Or.inl ?_))
        omega

theorem dSegs_chain {a : ℕ} (ha : 2 ≤ a) :
    ∀ Q : ℕ, Q ≤ a / 2 →
      ((List.range Q).flatMap (fun j => dSegU a (a / 2 - 1 - j))).IsChain (valRel a) := by
  intro Q
  induction Q with
  | zero => intro _; simp
  | succ Q ih =>
    intro hQle
    have hQle' : Q ≤ a / 2 := by omega
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    have hseg : (dSegU a (a / 2 - 1 - Q)).IsChain (valRel a) := by
      apply dSegU_chain ha
      omega
    by_cases hQ0 : Q = 0
    · subst hQ0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      exact hseg
    · refine chain_append (ih hQle') hseg ?_
      intro x hx y hy
      have hQpos : 0 < Q := by omega
      have hgl : ((List.range Q).flatMap (fun j => dSegU a (a / 2 - 1 - j))).getLast? =
          (dSegU a (a / 2 - 1 - (Q - 1))).getLast? := by
        have hQ1 : Q = (Q - 1) + 1 := by omega
        conv_lhs => rw [hQ1, List.range_succ, List.flatMap_append]
        simp only [List.flatMap_singleton]
        rw [getLast?_append_r (by simp [dSegU])]
      have hmQ : a / 2 - 1 - (Q - 1) = Q + 1 - 1 + (a / 2 - 1 - Q) ∨
          a / 2 - 1 - (Q - 1) = (a / 2 - 1 - Q) + 1 := by omega
      have hidx : a / 2 - 1 - (Q - 1) = (a / 2 - 1 - Q) + 1 := by omega
      have hmpos : a / 2 - 1 - (Q - 1) ≠ 0 := by omega
      rw [hgl, dSegU_getLast?_eq ha (by omega)] at hx
      rw [dSegU_head?_eq ha (by omega)] at hy
      simp only [hmpos, if_false] at hx
      by_cases hmn : a - 1 - (2 * (a / 2 - 1 - Q) + 1) = 0
      · simp only [hmn, if_true] at hy
        simp only [Option.mem_some_iff] at hx hy
        rw [← hx, ← hy]
        refine Or.inr (Or.inr (Or.inl ?_))
        have e1 : a * (4 * (a / 2 - 1 - (Q - 1))) = a * (4 * (a / 2 - 1 - Q) + 2) + 2 * a := by
          have h8 : a / 2 - 1 - (Q - 1) = (a / 2 - 1 - Q) + 1 := by omega
          rw [h8]
          ring
        omega
      · simp only [hmn, if_false] at hy
        simp only [Option.mem_some_iff] at hx hy
        rw [← hx, ← hy]
        refine Or.inr (Or.inr (Or.inr ?_))
        have e1 : a * (4 * (a / 2 - 1 - (Q - 1))) = a * (4 * (a / 2 - 1 - Q) + 2) + 2 * a := by
          have h8 : a / 2 - 1 - (Q - 1) = (a / 2 - 1 - Q) + 1 := by omega
          rw [h8]
          ring
        have e2 : a * (4 * (a / 2 - 1 - (Q - 1))) = a * (4 * (a / 2 - 1 - Q) + 4) := by
          congr 1
          omega
        omega

theorem flatMap_getLast?_eq {f : ℕ → List ℕ} {Q : ℕ} (hQ : 0 < Q) (hne : f (Q - 1) ≠ []) :
    ((List.range Q).flatMap f).getLast? = (f (Q - 1)).getLast? := by
  · have hQ1 : Q = (Q - 1) + 1 := by omega
    conv_lhs => rw [hQ1, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    exact getLast?_append_r hne

theorem flatMap_head?_eq {f : ℕ → List ℕ} {Q : ℕ} (hQ : 0 < Q) (hne : f 0 ≠ []) :
    ((List.range Q).flatMap f).head? = (f 0).head? := by
  induction Q with
  | zero => omega
  | succ Q ih =>
    by_cases hQ0 : Q = 0
    · subst hQ0
      simp
    · rw [List.range_succ, List.flatMap_append]
      have hne' : ((List.range Q).flatMap f) ≠ [] := by
        intro hempty
        obtain ⟨x, hx⟩ : ∃ x, x ∈ f 0 := by
          cases hf0 : f 0 with
          | nil => exact absurd hf0 hne
          | cons y ys => exact ⟨y, by simp [hf0]⟩
        have hmem : x ∈ (List.range Q).flatMap f :=
          List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), hx⟩
        rw [hempty] at hmem
        simp at hmem
      have ih' := ih (by omega)
      rw [head?_append_l hne', ih']

theorem tourValsU_chain {a : ℕ} (ha : 2 ≤ a) :
    (tourValsU a).IsChain (valRel a) := by
  have hA : ((List.range (a / 2)).flatMap (aSegU a)).IsChain (valRel a) :=
    aSegs_chain ha (a / 2) le_rfl
  have hD : ((List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j))).IsChain
      (valRel a) := dSegs_chain ha (a / 2) le_rfl
  have hC : (cornerU a).IsChain (valRel a) := cornerU_chain ha
  have hH : (headSegU a).IsChain (valRel a) := headSegU_chain ha
  have hpos : 0 < a / 2 := by omega
  unfold tourValsU
  have hstep1 : ((headSegU a ++ (List.range (a / 2)).flatMap (aSegU a)).IsChain
      (valRel a)) := by
    refine chain_append hH hA ?_
    intro x hx y hy
    rw [headSegU_getLast?_eq ha] at hx
    have hneA : ((List.range (a / 2)).flatMap (aSegU a)) ≠ [] := by
      intro hempty
      have hmem : a * (4 * 0 + 2) + 0 ∈ (List.range (a / 2)).flatMap (aSegU a) := by
        rw [List.mem_flatMap]
        refine ⟨0, List.mem_range.mpr hpos, ?_⟩
        rw [mem_aSegU]
        exact Or.inl rfl
      rw [hempty] at hmem
      simp at hmem
    have hhead : ((List.range (a / 2)).flatMap (aSegU a)).head? =
        some (a * (4 * 0 + 2) + 0) := by
      have h1 : ((List.range (a / 2)).flatMap (aSegU a)).head? =
          (aSegU a 0).head? :=
        flatMap_head?_eq hpos (by simp [aSegU])
      rw [h1, aSegU_head?_eq]
    rw [hhead] at hy
    simp only [Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    refine Or.inr (Or.inr (Or.inl ?_))
    omega
  have hstep2 : ((headSegU a ++ (List.range (a / 2)).flatMap (aSegU a) ++
      cornerU a).IsChain (valRel a)) := by
    refine chain_append hstep1 hC ?_
    intro x hx y hy
    have hgl : ((List.range (a / 2)).flatMap (aSegU a)).getLast? =
        (aSegU a (a / 2 - 1)).getLast? :=
      flatMap_getLast?_eq hpos (by simp [aSegU])
    have hgl2 : (headSegU a ++ (List.range (a / 2)).flatMap (aSegU a)).getLast? =
        ((List.range (a / 2)).flatMap (aSegU a)).getLast? :=
      getLast?_append_r (by
        intro hempty
        have hmem : a * (4 * 0 + 2) + 0 ∈ (List.range (a / 2)).flatMap (aSegU a) := by
          rw [List.mem_flatMap]
          refine ⟨0, List.mem_range.mpr hpos, ?_⟩
          rw [mem_aSegU]
          exact Or.inl rfl
        rw [hempty] at hmem
        simp at hmem)
    rw [hgl2, hgl, aSegU_getLast?_eq ha (by omega)] at hx
    rw [cornerU_head?_eq] at hy
    simp only [Option.mem_some_iff] at hx hy
    by_cases hodd : Odd a
    · simp only [hodd, if_true] at hx hy
      have ht : 2 * (a / 2 - 1) + 1 ≠ a - 1 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [if_neg ht] at hx
      by_cases h2e : a - 1 - (2 * (a / 2 - 1) + 1 + 1) = 0
      · rw [if_pos h2e] at hx
        rw [← hx, ← hy]
        refine Or.inr (Or.inr (Or.inl ?_))
        have e1 : a * (4 * (a / 2 - 1) + 4) = a * (2 * a - 2) := by
          have h8 : 4 * (a / 2 - 1) + 4 = 2 * a - 2 := by
            obtain ⟨k, hk⟩ := hodd
            have hd : a / 2 = k := by rw [hk]; omega
            omega
          rw [h8]
        have e2 : a * (2 * a) = a * (2 * a - 2) + 2 * a := by
          nth_rewrite 1 [show (2 * a : ℕ) = (2 * a - 2) + 2 from by omega]
          rw [Nat.mul_add]
          ring
        omega
      · rw [if_neg h2e] at hx
        rw [← hx, ← hy]
        refine Or.inr (Or.inr (Or.inl ?_))
        have e1 : a * (4 * (a / 2 - 1) + 4) = a * (2 * a - 2) := by
          have h8 : 4 * (a / 2 - 1) + 4 = 2 * a - 2 := by
            obtain ⟨k, hk⟩ := hodd
            have hd : a / 2 = k := by rw [hk]; omega
            omega
          rw [h8]
        have e2 : a * (2 * a) = a * (2 * a - 2) + 2 * a := by
          nth_rewrite 1 [show (2 * a : ℕ) = (2 * a - 2) + 2 from by omega]
          rw [Nat.mul_add]
          ring
        omega
    · simp only [hodd, if_false] at hx hy
      have ht : 2 * (a / 2 - 1) + 1 = a - 1 := by
        obtain ⟨k, hk⟩ := Nat.even_or_odd a |>.resolve_right hodd
        omega
      rw [if_pos ht] at hx
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inl ?_))
      have e1 : a * (4 * (a / 2 - 1) + 3) + a = a * (2 * a - 2) + 2 * a := by
        have h8 : 4 * (a / 2 - 1) + 3 = 2 * a - 1 := by
          obtain ⟨k, hk⟩ := Nat.even_or_odd a |>.resolve_right hodd
          have hd : a / 2 = k := by rw [hk]; omega
          omega
        rw [h8]
        have h10 : a * (2 * a - 1) = a * (2 * a - 2) + a := by
          nth_rewrite 1 [show (2 * a - 1 : ℕ) = (2 * a - 2) + 1 from by omega]
          rw [Nat.mul_add, Nat.mul_one]
        rw [h10]
        ring
      have e2 : a * (2 * a - 1) = a * (2 * a - 2) + a := by
        nth_rewrite 1 [show (2 * a - 1 : ℕ) = (2 * a - 2) + 1 from by omega]
        rw [Nat.mul_add, Nat.mul_one]
      have e3 : a * (2 * a + 1) = a * (2 * a - 1) + 2 * a := by
        nth_rewrite 1 [show (2 * a + 1 : ℕ) = (2 * a - 1) + 2 from by omega]
        rw [Nat.mul_add]
        ring
      omega
  refine chain_append hstep2 hD ?_
  intro x hx y hy
  have hgl2 : (headSegU a ++ (List.range (a / 2)).flatMap (aSegU a) ++
      cornerU a).getLast? = (cornerU a).getLast? :=
    getLast?_append_r (by
      by_cases hodd : Odd a <;> simp [cornerU, hodd, cornerOddU, cornerEvenU])
  rw [hgl2, cornerU_getLast?_eq ha] at hx
  have hhead : ((List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j))).head? =
      (dSegU a (a / 2 - 1)).head? := by
    have h3 := flatMap_head?_eq (f := fun j => dSegU a (a / 2 - 1 - j)) hpos (by
      intro hempty
      have h1 : (dSegU a (a / 2 - 1 - 0)).head? = none := by
        rw [hempty]; rfl
      rw [dSegU_head?_eq ha (by omega)] at h1
      simp at h1)
    simpa using h3
  rw [hhead, dSegU_head?_eq ha (by omega)] at hy
  by_cases hodd : Odd a
  · simp only [hodd, if_true] at hx
    have e1 : a * (2 * a - 2) = a * (4 * (a / 2 - 1) + 2) + 2 * a := by
      have h8 : 2 * a - 2 = 4 * (a / 2 - 1) + 2 + 2 := by
        obtain ⟨k, hk⟩ := hodd
        have hd : a / 2 = k := by rw [hk]; omega
        omega
      nth_rewrite 1 [h8]
      rw [Nat.mul_add]
      ring
    by_cases hmn : a - 1 - (2 * (a / 2 - 1) + 1) = 0
    · simp only [hmn, if_true] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      omega
    · simp only [hmn, if_false] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      omega
  · simp only [hodd, if_false] at hx
    have e1 : a * (2 * a) = a * (4 * (a / 2 - 1) + 2) + 2 * a := by
      have h8 : 2 * a = 4 * (a / 2 - 1) + 2 + 2 := by
        obtain ⟨k, hk⟩ := Nat.even_or_odd a |>.resolve_right hodd
        have hd : a / 2 = k := by rw [hk]; omega
        omega
      nth_rewrite 1 [h8]
      rw [Nat.mul_add]
      ring
    by_cases hmn : a - 1 - (2 * (a / 2 - 1) + 1) = 0
    · simp only [hmn, if_true] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      omega
    · simp only [hmn, if_false] at hy
      simp only [Option.mem_some_iff] at hx hy
      rw [← hx, ← hy]
      refine Or.inr (Or.inr (Or.inr ?_))
      omega

theorem val_lt_top {a col r : ℕ} (hcol : col ≤ 2 * a) (hr : r < a) :
    a * col + r < a * (2 * a + 1) + 1 := by
  have h1 : a * col ≤ a * (2 * a) := Nat.mul_le_mul_left a hcol
  have h2 : a * (2 * a + 1) = a * (2 * a) + a := by ring
  omega

theorem tourValsU_bound {a : ℕ} (ha : 2 ≤ a) :
    ∀ v ∈ tourValsU a, v < a * (2 * a + 1) + 1 := by
  intro v hv
  unfold tourValsU at hv
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · rw [mem_headSegU] at hv
    rcases hv with rfl | ⟨k, hk, hv | hv⟩
    · have h := val_lt_top (a := a) (col := 0) (r := 0) (by omega) (by omega)
      simpa using h
    · have h := val_lt_top (a := a) (col := 1) (r := k + 1) (by omega) (by omega)
      rw [hv]; exact h
    · have h := val_lt_top (a := a) (col := 0) (r := k + 1) (by omega) (by omega)
      rw [hv]; exact h
  · obtain ⟨m, hm, hv⟩ := hv
    rw [mem_aSegU] at hv
    have hm2 : 2 * m + 1 ≤ a - 1 := by omega
    rcases hv with rfl | rfl | ⟨k, hk, hv | hv⟩ | ⟨hcond, rfl⟩ | ⟨k, hk, hv | hv⟩
    · exact val_lt_top (by omega) (by omega)
    · exact val_lt_top (by omega) (by omega)
    · have h := val_lt_top (a := a) (col := 4 * m + 4) (r := k + 1) (by omega) (by omega)
      rw [hv]; exact h
    · have h := val_lt_top (a := a) (col := 4 * m + 3) (r := k + 1) (by omega) (by omega)
      rw [hv]; exact h
    · have h := val_lt_top (a := a) (col := 4 * m + 4) (r := 2 * m + 1 + 1) (by omega) (by omega)
      exact h
    · have hc1 : 4 * m + 5 ≤ 2 * a := by omega
      have hr1 : 2 * m + 1 + 1 + 1 + k < a := by omega
      have h := val_lt_top (a := a) (col := 4 * m + 5) (r := 2 * m + 1 + 1 + 1 + k) hc1 hr1
      rw [hv]; exact h
    · have h := val_lt_top (a := a) (col := 4 * m + 4) (r := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
      rw [hv]; exact h
  · unfold cornerU at hv
    by_cases hodd : Odd a
    · simp only [hodd, if_true] at hv
      rw [mem_cornerOddU] at hv
      rcases hv with rfl | rfl | ⟨k, hk, hv | hv⟩ | rfl | rfl
      · exact val_lt_top (by omega) (by omega)
      · omega
      · have h := val_lt_top (a := a) (col := 2 * a - 1) (r := a - 1 - k) (by omega) (by omega)
        rw [hv]; exact h
      · have h := val_lt_top (a := a) (col := 2 * a) (r := a - 1 - k) (by omega) (by omega)
        rw [hv]; exact h
      · exact val_lt_top (by omega) (by omega)
      · exact val_lt_top (by omega) (by omega)
    · simp only [hodd, if_false] at hv
      rw [mem_cornerEvenU] at hv
      rcases hv with rfl | rfl
      · omega
      · exact val_lt_top (by omega) (by omega)
  · obtain ⟨j, hj, hv⟩ := hv
    rw [mem_dSegU] at hv
    have hm2 : 2 * (a / 2 - 1 - j) + 1 ≤ a - 1 := by omega
    rcases hv with ⟨k, hk, hv | hv⟩ | rfl | ⟨-, rfl⟩ | ⟨-, hv⟩
    · have h := val_lt_top (a := a) (col := 4 * (a / 2 - 1 - j) + 2) (r := a - 1 - k) (by omega) (by omega)
      rw [hv]; exact h
    · have h := val_lt_top (a := a) (col := 4 * (a / 2 - 1 - j) + 3) (r := a - 1 - k) (by omega) (by omega)
      rw [hv]; exact h
    · exact val_lt_top (by omega) (by omega)
    · exact val_lt_top (by omega) (by omega)
    · rcases hv with ⟨k, hk, hv | hv⟩ | rfl | rfl
      · have h := val_lt_top (a := a) (col := 4 * (a / 2 - 1 - j) + 1) (r := 2 * (a / 2 - 1 - j) - k) (by omega) (by omega)
        rw [hv]; exact h
      · have h := val_lt_top (a := a) (col := 4 * (a / 2 - 1 - j) + 2) (r := 2 * (a / 2 - 1 - j) - k) (by omega) (by omega)
        rw [hv]; exact h
      · exact val_lt_top (by omega) (by omega)
      · exact val_lt_top (by omega) (by omega)


theorem not_mem_of_col_ne {a u v : ℕ} (ha : 1 ≤ a) {x : ℕ} (hx : x < a) :
    x = a * u + 0 → x = a * v + 0 → u = v := by
  intro h1 h2
  have hc := coord_inj_succ (a := a) (u₁ := u) (u₂ := v) (r₁ := 0) (r₂ := 0) ha
    (by omega) (by omega) (by rw [← h1, ← h2])
  exact hc.1

theorem headSegU_disjoint_aSegs {a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ headSegU a, ∀ y ∈ (List.range (a / 2)).flatMap (aSegU a), x ≠ y := by
  intro x hx y hy hxy
  rw [mem_headSegU] at hx
  simp only [List.mem_flatMap, List.mem_range] at hy
  obtain ⟨m, hm, hy⟩ := hy
  rw [mem_aSegU] at hy
  have hxm : ∃ col r, x = a * col + r ∧ r < a ∧ col ≤ 1 := by
    rcases hx with rfl | ⟨k, hk, rfl | rfl⟩
    · exact ⟨0, 0, rfl, by omega, by omega⟩
    · exact ⟨1, k + 1, rfl, by omega, by omega⟩
    · exact ⟨0, k + 1, rfl, by omega, by omega⟩
  obtain ⟨cx, rx, hxv, hrx, hcx⟩ := hxm
  have hym : ∃ col r, y = a * col + r ∧ r < a ∧ 2 ≤ col := by
    rcases hy with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | ⟨hcond, rfl⟩ | ⟨k₂, hk₂, rfl | rfl⟩
    · exact ⟨4 * m + 2, 0, rfl, by omega, by omega⟩
    · exact ⟨4 * m + 3, 0, rfl, by omega, by omega⟩
    · exact ⟨4 * m + 4, k + 1, rfl, by omega, by omega⟩
    · exact ⟨4 * m + 3, k + 1, rfl, by omega, by omega⟩
    · exact ⟨4 * m + 4, 2 * m + 1 + 1, rfl, by omega, by omega⟩
    · have hr1 : 2 * m + 1 + 1 + 1 + k₂ < a := by omega
      exact ⟨4 * m + 5, 2 * m + 1 + 1 + 1 + k₂, rfl, hr1, by have hm0 := Nat.zero_le m; omega⟩
    · exact ⟨4 * m + 4, 2 * m + 1 + 1 + 1 + k₂, rfl, by omega, by omega⟩
  obtain ⟨cy, ry, hyv, hry, hcy⟩ := hym
  have hc := coord_inj_succ (a := a) (u₁ := cx) (u₂ := cy) (r₁ := rx) (r₂ := ry)
    (by omega) hrx hry (by rw [← hxv, ← hyv, hxy])
  omega

theorem aSegU_col_range {a m v : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) (hv : v ∈ aSegU a m) :
    ∃ col r, v = a * col + r ∧ r < a ∧ 4 * m + 2 ≤ col ∧ col ≤ 4 * m + 5 := by
  rw [mem_aSegU] at hv
  rcases hv with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | ⟨hcond, rfl⟩ | ⟨k, hk, rfl | rfl⟩
  · exact ⟨4 * m + 2, 0, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 3, 0, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 4, k + 1, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 3, k + 1, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 4, 2 * m + 1 + 1, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 5, 2 * m + 1 + 1 + 1 + k, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 4, 2 * m + 1 + 1 + 1 + k, rfl, by omega, by omega, by omega⟩

theorem aSegs_nodup {a : ℕ} (ha : 2 ≤ a) :
    ((List.range (a / 2)).flatMap (aSegU a)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun m hm => aSegU_nodup ha (by simp only [List.mem_range] at hm; omega), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hm₁ : (List.range (a / 2))[i]'(by simpa using hi) ∈ List.range (a / 2) :=
    List.getElem_mem _
  have hm₂ : (List.range (a / 2))[j]'(by simpa using hj) ∈ List.range (a / 2) :=
    List.getElem_mem _
  simp only [Function.onFun, List.disjoint_left]
  intro x hx1 hx2
  have hmi : (List.range (a / 2))[i]'(by simpa using hi) = i := List.getElem_range _
  have hmj : (List.range (a / 2))[j]'(by simpa using hj) = j := List.getElem_range _
  obtain ⟨c1, r1, hv1, hr1, hc1l, hc1r⟩ := aSegU_col_range ha (by
    simp only [List.mem_range] at hm₁; omega) hx1
  obtain ⟨c2, r2, hv2, hr2, hc2l, hc2r⟩ := aSegU_col_range ha (by
    simp only [List.mem_range] at hm₂; omega) hx2
  have hc := coord_inj_succ (a := a) (u₁ := c1) (u₂ := c2) (r₁ := r1) (r₂ := r2)
    (by omega) hr1 hr2 (by rw [← hv1, ← hv2])
  omega

theorem dSegU_col_range {a m v : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) (hv : v ∈ dSegU a m) :
    ∃ col r, v = a * col + r ∧ r < a ∧ 4 * m ≤ col ∧ col ≤ 4 * m + 3 := by
  rw [mem_dSegU] at hv
  rcases hv with ⟨k, hk, rfl | rfl⟩ | rfl | ⟨hm0, rfl⟩ | ⟨-, hv⟩
  · exact ⟨4 * m + 2, a - 1 - k, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 3, a - 1 - k, rfl, by omega, by omega, by omega⟩
  · exact ⟨4 * m + 2, 2 * m + 1, rfl, by omega, by omega, by omega⟩
  · exact ⟨1, 0, rfl, by omega, by omega, by omega⟩
  · rcases hv with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
    · exact ⟨4 * m + 1, 2 * m - k, rfl, by omega, by omega, by omega⟩
    · exact ⟨4 * m + 2, 2 * m - k, rfl, by omega, by omega, by omega⟩
    · exact ⟨4 * m + 1, 0, rfl, by omega, by omega, by omega⟩
    · exact ⟨4 * m, 0, rfl, by omega, by omega, by omega⟩

theorem dSegs_nodup {a : ℕ} (ha : 2 ≤ a) :
    ((List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun m hm => dSegU_nodup ha (by simp only [List.mem_range] at hm; omega), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hm₁ : (List.range (a / 2))[i]'(by simpa using hi) ∈ List.range (a / 2) :=
    List.getElem_mem _
  have hm₂ : (List.range (a / 2))[j]'(by simpa using hj) ∈ List.range (a / 2) :=
    List.getElem_mem _
  have hi' : i < a / 2 := by simpa using hi
  have hj' : j < a / 2 := by simpa using hj
  simp only [Function.onFun, List.disjoint_left]
  intro x hx1 hx2
  simp only [List.getElem_range] at hx1 hx2
  obtain ⟨c1, r1, hv1, hr1, hc1l, hc1r⟩ := dSegU_col_range ha (by omega) hx1
  obtain ⟨c2, r2, hv2, hr2, hc2l, hc2r⟩ := dSegU_col_range ha (by omega) hx2
  have hc := coord_inj_succ (a := a) (u₁ := c1) (u₂ := c2) (r₁ := r1) (r₂ := r2)
    (by omega) hr1 hr2 (by rw [← hv1, ← hv2])
  omega

theorem cornerU_nodup {a : ℕ} (ha : 2 ≤ a) : (cornerU a).Nodup := by
  by_cases ho : Odd a
  · have h3 : 3 ≤ a := by
      obtain ⟨k, hk⟩ := ho
      omega
    unfold cornerU
    rw [if_pos ho]
    exact cornerOddU_nodup h3
  · unfold cornerU
    rw [if_neg ho]
    exact cornerEvenU_nodup ha

theorem headSegU_disjoint_cornerU {a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ headSegU a, ∀ y ∈ cornerU a, x ≠ y := by
  intro x hx y hy hxy
  rw [mem_headSegU] at hx
  have hx2 : ∃ r, (x = a * 0 + r ∧ r < a) ∨ (x = a * 1 + r ∧ r < a) := by
    rcases hx with rfl | ⟨k, hk, rfl | rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨k + 1, Or.inr ⟨rfl, by omega⟩⟩
    · exact ⟨k + 1, Or.inl ⟨rfl, by omega⟩⟩
  obtain ⟨rx, hrx | hrx⟩ := hx2
  · obtain ⟨hxe, hrx⟩ := hrx
    have hy2 : ∃ c r, y = a * c + r ∧ r < a ∧ 2 * a - 2 ≤ c := by
      by_cases ho : Odd a
      · rw [cornerU, if_pos ho, mem_cornerOddU] at hy
        rcases hy with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | rfl | rfl
        · exact ⟨2 * a, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a + 1, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a - 1, a - 1 - k, rfl, by omega, by omega⟩
        · exact ⟨2 * a, a - 1 - k, rfl, by omega, by omega⟩
        · exact ⟨2 * a - 1, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a - 2, 0, rfl, by omega, by omega⟩
      · rw [cornerU, if_neg ho, mem_cornerEvenU] at hy
        rcases hy with rfl | rfl
        · exact ⟨2 * a + 1, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a, 0, rfl, by omega, by omega⟩
    obtain ⟨c, r, hv, hr, hc⟩ := hy2
    have hci := coord_inj_succ (a := a) (u₁ := 0) (u₂ := c) (r₁ := rx) (r₂ := r)
      (by omega) hrx hr (by rw [← hxe, ← hv, hxy])
    omega
  · obtain ⟨hxe, hrx⟩ := hrx
    have hy2 : ∃ c r, y = a * c + r ∧ r < a ∧ 2 * a - 2 ≤ c := by
      by_cases ho : Odd a
      · rw [cornerU, if_pos ho, mem_cornerOddU] at hy
        rcases hy with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | rfl | rfl
        · exact ⟨2 * a, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a + 1, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a - 1, a - 1 - k, rfl, by omega, by omega⟩
        · exact ⟨2 * a, a - 1 - k, rfl, by omega, by omega⟩
        · exact ⟨2 * a - 1, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a - 2, 0, rfl, by omega, by omega⟩
      · rw [cornerU, if_neg ho, mem_cornerEvenU] at hy
        rcases hy with rfl | rfl
        · exact ⟨2 * a + 1, 0, rfl, by omega, by omega⟩
        · exact ⟨2 * a, 0, rfl, by omega, by omega⟩
    obtain ⟨c, r, hv, hr, hc⟩ := hy2
    have hci := coord_inj_succ (a := a) (u₁ := 1) (u₂ := c) (r₁ := rx) (r₂ := r)
      (by omega) hrx hr (by rw [← hxe, ← hv, hxy])
    omega

theorem headSegU_disjoint_dSegs {a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ headSegU a,
      ∀ y ∈ (List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j)), x ≠ y := by
  intro x hx y hy hxy
  simp only [List.mem_flatMap, List.mem_range] at hy
  obtain ⟨j, hj, hy⟩ := hy
  rw [mem_dSegU] at hy
  rw [mem_headSegU] at hx
  rcases hx with rfl | ⟨k, hk, rfl | rfl⟩ <;>
    rcases hy with ⟨k₂, hk₂, rfl | rfl⟩ | rfl | ⟨hm0, rfl⟩ |
      ⟨hmn, ⟨k₂, hk₂, rfl | rfl⟩ | rfl | rfl⟩ <;>
    (obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega)

theorem aSegs_disjoint_cornerU {a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ (List.range (a / 2)).flatMap (aSegU a), ∀ y ∈ cornerU a, x ≠ y := by
  intro x hx y hy hxy
  simp only [List.mem_flatMap, List.mem_range] at hx
  obtain ⟨m, hm, hx⟩ := hx
  rw [mem_aSegU] at hx
  by_cases ho : Odd a
  · rw [cornerU, if_pos ho, mem_cornerOddU] at hy
    obtain ⟨kq, hkq⟩ := ho
    have hQ : a / 2 = kq := by omega
    rcases hx with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | ⟨hcond, rfl⟩ | ⟨k, hk, rfl | rfl⟩ <;>
      rcases hy with rfl | rfl | ⟨k₂, hk₂, rfl | rfl⟩ | rfl | rfl
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
  · rw [cornerU, if_neg ho, mem_cornerEvenU] at hy
    rcases hx with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | ⟨hcond, rfl⟩ | ⟨k, hk, rfl | rfl⟩ <;>
      rcases hy with rfl | rfl
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega
    · obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega

theorem cornerU_disjoint_dSegs {a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ cornerU a,
      ∀ y ∈ (List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j)), x ≠ y := by
  intro x hx y hy hxy
  simp only [List.mem_flatMap, List.mem_range] at hy
  obtain ⟨j, hj, hy⟩ := hy
  rw [mem_dSegU] at hy
  by_cases ho : Odd a
  · rw [cornerU, if_pos ho, mem_cornerOddU] at hx
    rcases hx with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | rfl | rfl <;>
      rcases hy with ⟨k₂, hk₂, rfl | rfl⟩ | rfl | ⟨hm0, rfl⟩ |
        ⟨-, ⟨k₂, hk₂, rfl | rfl⟩ | rfl | rfl⟩ <;>
      (obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega)
  · rw [cornerU, if_neg ho, mem_cornerEvenU] at hx
    rcases hx with rfl | rfl <;>
      rcases hy with ⟨k₂, hk₂, rfl | rfl⟩ | rfl | ⟨hm0, rfl⟩ |
        ⟨-, ⟨k₂, hk₂, rfl | rfl⟩ | rfl | rfl⟩ <;>
      (obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega)

theorem aSegs_disjoint_dSegs {a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ (List.range (a / 2)).flatMap (aSegU a),
      ∀ y ∈ (List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j)), x ≠ y := by
  intro x hx y hy hxy
  simp only [List.mem_flatMap, List.mem_range] at hx hy
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨j, hj, hy⟩ := hy
  rw [mem_aSegU] at hx
  rw [mem_dSegU] at hy
  rcases hx with rfl | rfl | ⟨k, hk, rfl | rfl⟩ | ⟨hcond, rfl⟩ | ⟨k, hk, rfl | rfl⟩ <;>
    rcases hy with ⟨k₂, hk₂, rfl | rfl⟩ | rfl | ⟨hm0, rfl⟩ |
      ⟨-, ⟨k₂, hk₂, rfl | rfl⟩ | rfl | rfl⟩ <;>
    (obtain ⟨hcc, hrr⟩ := coord_inj_succ (a := a) (by omega) (by omega) (by omega) hxy; omega)

theorem tourValsU_nodup {a : ℕ} (ha : 2 ≤ a) : (tourValsU a).Nodup := by
  have hHA : (headSegU a ++ (List.range (a / 2)).flatMap (aSegU a)).Nodup := by
    rw [List.nodup_append]
    exact ⟨headSegU_nodup ha, aSegs_nodup ha, headSegU_disjoint_aSegs ha⟩
  have hHAC : ((headSegU a ++ (List.range (a / 2)).flatMap (aSegU a)) ++ cornerU a).Nodup := by
    rw [List.nodup_append]
    refine ⟨hHA, cornerU_nodup ha, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact headSegU_disjoint_cornerU ha x hx y hy hxy
    · exact aSegs_disjoint_cornerU ha x hx y hy hxy
  unfold tourValsU
  rw [List.nodup_append]
  refine ⟨hHAC, dSegs_nodup ha, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_append] at hx
  rcases hx with hx | hx
  · rcases hx with hx | hx
    · exact headSegU_disjoint_dSegs ha x hx y hy hxy
    · exact aSegs_disjoint_dSegs ha x hx y hy hxy
  · exact cornerU_disjoint_dSegs ha x hx y hy hxy

theorem tourValsU_ne_nil {a : ℕ} (ha : 2 ≤ a) : tourValsU a ≠ [] := by
  intro h
  have hlen := tourValsU_length ha
  rw [h] at hlen
  simp only [List.length_nil] at hlen
  omega

theorem tourValsU_getLast_val {a : ℕ} (ha : 2 ≤ a) :
    (tourValsU a).getLast (tourValsU_ne_nil ha) = a * 1 + 0 := by
  have hQ : 0 < a / 2 := by omega
  have hneD : (fun j => dSegU a (a / 2 - 1 - j)) (a / 2 - 1) ≠ [] := by
    have hz : a / 2 - 1 - (a / 2 - 1) = 0 := by omega
    simp only [hz]
    unfold dSegU
    simp
  have h1 : (tourValsU a).getLast? = some (a * 1 + 0) := by
    unfold tourValsU
    rw [getLast?_append_r (by
      intro hempty
      have hmem : a * 1 + 0 ∈ (List.range (a / 2)).flatMap
          (fun j => dSegU a (a / 2 - 1 - j)) := by
        apply List.mem_flatMap.mpr
        exact ⟨a / 2 - 1, List.mem_range.mpr (by omega), by
          have hz : a / 2 - 1 - (a / 2 - 1) = 0 := by omega
          rw [hz]
          unfold dSegU
          simp⟩
      rw [hempty] at hmem
      simp at hmem)]
    rw [flatMap_getLast?_eq hQ hneD]
    have hz : a / 2 - 1 - (a / 2 - 1) = 0 := by omega
    simp only [hz]
    rw [dSegU_getLast?_eq ha (by omega)]
    simp
  have h2 := List.getLast?_eq_getLast_of_ne_nil (l := tourValsU a) (tourValsU_ne_nil ha)
  rw [h1] at h2
  exact Option.some.inj h2.symm

theorem tourValsU_head_val {a : ℕ} (ha : 2 ≤ a) :
    (tourValsU a).head (tourValsU_ne_nil ha) = a * 0 + 0 := by
  have h1 : (tourValsU a).head? = some (a * 0 + 0) := by
    unfold tourValsU
    rw [head?_append_l (by
      intro hempty
      have hmem : a * 0 + 0 ∈ headSegU a ++ (List.range (a / 2)).flatMap (aSegU a) ++
          cornerU a := by
        apply List.mem_append_left
        apply List.mem_append_left
        unfold headSegU
        simp
      rw [hempty] at hmem
      simp at hmem)]
    exact headSegU_head?_eq a
  have h2 := List.head?_eq_some_head (l := tourValsU a) (tourValsU_ne_nil ha)
  rw [h1] at h2
  exact Option.some.inj h2.symm

def tourListU (a : ℕ) (ha : 2 ≤ a) : List (Fin (a * (2 * a + 1) + 1)) :=
  (tourValsU a).pmap (fun v hv => (⟨v, hv⟩ : Fin (a * (2 * a + 1) + 1)))
    (tourValsU_bound ha)

theorem exists_tour_top (a : ℕ) (ha : 2 ≤ a) :
    ∃ E : Finset (Sym2 (Fin (a * (2 * a + 1) + 1))),
      IsTour (piGraph a (a + 1) (a * (2 * a + 1) + 1)) E := by
  have hneV : tourValsU a ≠ [] := tourValsU_ne_nil ha
  have hne : tourListU a ha ≠ [] := by
    unfold tourListU
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_pmap, List.length_nil] at hlen
    exact hneV (List.length_eq_zero_iff.mp hlen)
  have hchain : (tourListU a ha).IsChain (piGraph a (a + 1) (a * (2 * a + 1) + 1)).Adj :=
    chain_pmap_fin_gen (by omega) (tourValsU_chain ha) (tourValsU_bound ha)
  have hclose : (piGraph a (a + 1) (a * (2 * a + 1) + 1)).Adj
      ((tourListU a ha).getLast hne) ((tourListU a ha).head hne) := by
    refine adj_of_valRel_gen ?_ ?_
    · have h1 := getLast_pmap_fin_val_gen (tourValsU a) (tourValsU_bound ha) hneV hne
      have h2 := head_pmap_fin_val_gen (tourValsU a) (tourValsU_bound ha) hneV hne
      rw [tourValsU_getLast_val ha] at h1
      rw [tourValsU_head_val ha] at h2
      -- goal: valRel a (a*1+0) (a*0+0), second disjunct
      show valRel a ((tourListU a ha).getLast hne).val ((tourListU a ha).head hne).val
      unfold tourListU
      rw [h1, h2]
      exact Or.inr (Or.inl (by ring))
    · have h1 := getLast_pmap_fin_val_gen (tourValsU a) (tourValsU_bound ha) hneV hne
      have h2 := head_pmap_fin_val_gen (tourValsU a) (tourValsU_bound ha) hneV hne
      rw [tourValsU_getLast_val ha] at h1
      rw [tourValsU_head_val ha] at h2
      unfold tourListU
      rw [h1, h2]
      intro heq
      have : a * 1 + 0 = a * 0 + 0 := heq
      omega
  have hnodup : (tourListU a ha).Nodup :=
    nodup_pmap_fin_gen (tourValsU_nodup ha) (tourValsU_bound ha)
  have hlen : (tourListU a ha).length = a * (2 * a + 1) + 1 := by
    unfold tourListU
    rw [List.length_pmap]
    exact tourValsU_length ha
  exact ⟨_, isTour_of_listCycle hne hchain hclose hnodup hlen (by
    have h1 : 2 * a + 1 ≥ 5 := by omega
    have h2 : a * (2 * a + 1) ≥ 2 * 5 := by
      have : a * (2 * a + 1) ≥ 2 * (2 * a + 1) := Nat.mul_le_mul_right _ ha
      omega
    omega)⟩

theorem muDiv_le_top (a : ℕ) (ha : 2 ≤ a) :
    muDiv a (a + 1) ≤ ((a * (2 * a + 1) + 1 : ℕ) : WithTop ℕ) := by
  obtain ⟨E, hE⟩ := exists_tour_top a ha
  refine muDiv_le_of_tour (n := a * (2 * a + 1) + 1) (E := E) (by omega) ?_ hE
  intro hdvd
  have h1 : (2 * a + 1) ∣ 1 := by
    have h2 : a + (a + 1) = 2 * a + 1 := by ring
    rw [h2] at hdvd
    have h3 : (2 * a + 1) ∣ a * (2 * a + 1) := Dvd.intro a (Nat.mul_comm (2 * a + 1) a)
    have h4 := Nat.dvd_sub hdvd h3
    have h5 : a * (2 * a + 1) + 1 - a * (2 * a + 1) = 1 := by
      rw [Nat.add_sub_cancel_left]
    rw [h5] at h4
    exact h4
  have hle := Nat.le_of_dvd (by norm_num) h1
  omega

end Leaper
