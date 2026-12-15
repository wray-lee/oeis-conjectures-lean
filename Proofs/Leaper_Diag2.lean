import Proofs.Leaper_Bridge
import Proofs.Leaper_ListCycle
import Proofs.Leaper_DiagEnds
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Family (c) at `a = 2`: the finite sweep

For `a = 2, b = 3` the threshold is `n = 15` and every `n < 15` is a finite
check. `sweepFactors` below is the computable Lemma R sweep: it enumerates
exactly the indicator rows `(x, y)` satisfying the degree equations, by
recursion on the vertex with the need-based branching of the sweep.
Completeness and soundness are proved by induction on the remaining count
(`sweep_go_complete` / `sweep_go_sound`). Uniqueness below threshold then
follows from completeness plus a kernel check (`diag2_check`, by `decide` on
the tiny emitted candidate lists) that at most one emitted row per `n < 15`
is connected in the BFS-reachability sense; tours reach every vertex
(`tour_reachRow`). The two tours at `n = 15` are built by `Leaper_ListCycle`
from the explicit vertex orders.

Tour counts for `n = 1..15` are then
`0,0,0,0,1,0,0,0,0,1,1,1,1,1,2`, with two tours at the threshold `n = 15`.
-/

namespace Leaper


/-- One sweep state helper: the past of the current vertex from the indicator
lists built so far (positions `< n - v`). -/
def sweepPast (a : ℕ) (xs ys : List ℕ) : ℕ :=
  (xs.getD a 0) + (ys.getD (a + 1) 0)

/-- The Lemma R sweep for `Pi(a, a+1, n)`: all closing indicator rows.
`go v xs ys` recurses on the remaining count `v`, the current vertex being
`n - v`; `xs`/`ys` hold the indicators of positions `< n - v` in increasing
order. The past at the current vertex reads positions `n - v - a` and
`n - v - (a + 1)` via `getD` (out of range reads `0`). -/
def sweepFactors (a n : ℕ) : List (List ℕ × List ℕ) :=
  go n [] []
where
  go : ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ)
    | 0, xs, ys => [(xs, ys)]
    | v + 1, xs, ys =>
      let past := (if a ≤ n - (v + 1) then xs.getD (n - (v + 1) - a) 0 else 0) +
        (if a + 1 ≤ n - (v + 1) then ys.getD (n - (v + 1) - (a + 1)) 0 else 0)
      let need := 2 - past
      let cands : List (ℕ × ℕ) :=
        if n - (v + 1) + a < n then
          if n - (v + 1) + (a + 1) < n then
            [(0, 0), (1, 0), (0, 1), (1, 1)].filter (fun p => p.1 + p.2 = need)
          else [(0, 0), (1, 0)].filter (fun p => p.1 + p.2 = need)
        else [(0, 0)].filter (fun _ => need = 0)
      cands.flatMap fun p => go v (xs ++ [p.1]) (ys ++ [p.2])

variable {a n : ℕ}

theorem getD_take (xs : List ℕ) {m : ℕ} (hm : m < xs.length) :
    xs.getD m 0 = (xs.take (m + 1)).getD m 0 := by
  have h1 : m < (xs.take (m + 1)).length := by
    rw [List.length_take]; omega
  unfold List.getD
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hm, List.getElem_take]

theorem getD_append_singleton (xs : List ℕ) (c k : ℕ) :
    (xs ++ [c]).getD k 0 = if k < xs.length then xs.getD k 0 else if k = xs.length then c else 0 := by
  unfold List.getD
  by_cases hk : k < xs.length
  · have h2 : k < (xs ++ [c]).length := by simp; omega
    rw [if_pos hk, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hk]
    have e : (xs ++ [c])[k] = xs[k] := List.getElem_append_left _
    rw [e]
  · rw [if_neg hk]
    by_cases hkeq : k = xs.length
    · have h2 : k < (xs ++ [c]).length := by simp [hkeq]
      rw [if_pos hkeq, List.getElem?_eq_getElem h2]
      have h3 : (xs ++ [c])[k] = c := by
        rw [List.getElem_append_right (by omega : xs.length ≤ k)]
        simp [hkeq]
      rw [h3]
      rfl
    · have h2 : (xs ++ [c]).length ≤ k := by simp; omega
      rw [if_neg hkeq, List.getElem?_eq_none h2]
      rfl

theorem getD_lt_length {xs : List ℕ} {k : ℕ} (h : k < xs.length) :
    xs.getD k 0 = xs[k] := by
  unfold List.getD
  rw [List.getElem?_eq_getElem h]
  rfl

theorem getD_of_ge_length {xs : List ℕ} {k : ℕ} (h : xs.length ≤ k) :
    xs.getD k 0 = 0 := by
  unfold List.getD
  rw [List.getElem?_eq_none h]
  rfl

/-- Candidate bounds: members of the three base lists have coordinate sum `≤ 2`. -/
theorem cand_sum_le_two {p : ℕ × ℕ}
    (h : p ∈ ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (ℕ × ℕ)) ∨
        p ∈ ([(0, 0), (1, 0)] : List (ℕ × ℕ)) ∨
        p ∈ ([(0, 0)] : List (ℕ × ℕ))) : p.1 + p.2 ≤ 2 := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · rcases h with rfl | rfl | rfl | rfl <;> decide
  · rcases h with rfl | rfl <;> decide
  · subst h
    decide

/-- Candidate coordinates are each `≤ 1`. -/
theorem cand_coord_le_one {a n w : ℕ} {xs ys : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (if w + a < n then
      if w + (a + 1) < n then
        [(0, 0), (1, 0), (0, 1), (1, 1)].filter (fun p => p.1 + p.2 =
          2 - (((if a ≤ w then xs.getD (w - a) 0 else 0) +
            (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0))))
      else [(0, 0), (1, 0)].filter (fun p => p.1 + p.2 =
          2 - (((if a ≤ w then xs.getD (w - a) 0 else 0) +
            (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0))))
    else [(0, 0)].filter (fun _ => 2 -
        (((if a ≤ w then xs.getD (w - a) 0 else 0) +
          (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0))) = 0))) :
    p.1 ≤ 1 ∧ p.2 ≤ 1 := by
  by_cases h1 : w + a < n
  · rw [if_pos h1] at hp
    by_cases h2 : w + (a + 1) < n
    · rw [if_pos h2, List.mem_filter] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp.1 with rfl | rfl | rfl | rfl <;> simp
    · rw [if_neg h2, List.mem_filter] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp.1 with rfl | rfl <;> simp
  · rw [if_neg h1, List.mem_filter] at hp
    have hp0 : p = (0, 0) := by simpa using hp.1
    subst hp0
    simp

theorem candMem_facts {a n w : ℕ} {xs ys : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (if w + a < n then
      if w + (a + 1) < n then
        [(0, 0), (1, 0), (0, 1), (1, 1)].filter (fun p => p.1 + p.2 =
          2 - (((if a ≤ w then xs.getD (w - a) 0 else 0) +
            (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0))))
      else [(0, 0), (1, 0)].filter (fun p => p.1 + p.2 =
          2 - (((if a ≤ w then xs.getD (w - a) 0 else 0) +
            (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0))))
    else [(0, 0)].filter (fun _ => 2 -
        (((if a ≤ w then xs.getD (w - a) 0 else 0) +
          (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0))) = 0))) :
    p.1 + p.2 ≤ 2 ∧
      (p.1 + p.2 = 2 - ((if a ≤ w then xs.getD (w - a) 0 else 0) +
        (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0)) ∨
       ((if a ≤ w then xs.getD (w - a) 0 else 0) +
        (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0)) ≥ 2 ∧ p.1 = 0 ∧ p.2 = 0) := by
  by_cases h1 : w + a < n
  · rw [if_pos h1] at hp
    by_cases h2 : w + (a + 1) < n
    · rw [if_pos h2, List.mem_filter] at hp
      have h2' : p.1 + p.2 = 2 - ((if a ≤ w then xs.getD (w - a) 0 else 0) +
          (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0)) :=
        of_decide_eq_true hp.2
      exact ⟨cand_sum_le_two (Or.inl hp.1), Or.inl h2'⟩
    · rw [if_neg h2, List.mem_filter] at hp
      have h2' : p.1 + p.2 = 2 - ((if a ≤ w then xs.getD (w - a) 0 else 0) +
          (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0)) :=
        of_decide_eq_true hp.2
      exact ⟨cand_sum_le_two (Or.inr (Or.inl hp.1)), Or.inl h2'⟩
  · rw [if_neg h1, List.mem_filter] at hp
    have hp0 : p = (0, 0) := by simpa using hp.1
    subst hp0
    have h2' : ((if a ≤ w then xs.getD (w - a) 0 else 0) +
        (if a + 1 ≤ w then ys.getD (w - (a + 1)) 0 else 0)) ≥ 2 := by
      have := of_decide_eq_true hp.2
      omega
    exact ⟨by simp, Or.inr ⟨h2', rfl, rfl⟩⟩

theorem eq_map_range_of_getD {xs : List ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hxl : xs.length = m) (h : ∀ i < m, xs.getD i 0 = f i) :
    xs = (List.range m).map f := by
  apply List.ext_getElem
  · simp [hxl]
  · intro i hi1 hi2
    have hi : i < m := by
      have := hi2
      simp only [List.length_map, List.length_range] at this
      exact this
    have hlt : i < xs.length := by rw [hxl]; exact hi
    have hfi := h i hi
    rw [getD_lt_length hlt] at hfi
    rw [hfi]
    simp

/-- Completeness step: the indicator pair at the current vertex lies in the
candidate list and extends the built prefix by one. -/
theorem sweep_pair_mem {a n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 1 ≤ a)
    {u : ℕ} (hu : u < n) {xs ys : List ℕ}
    (hxl : xs.length = u) (hyl : ys.length = u)
    (hxy : ∀ i < u, xs.getD i 0 = indA E a i ∧ ys.getD i 0 = indB E (a + 1) i) :
    (indA E a u, indB E (a + 1) u) ∈
      (if u + a < n then
        if u + (a + 1) < n then
          [(0, 0), (1, 0), (0, 1), (1, 1)].filter (fun p => p.1 + p.2 =
            2 - ((if a ≤ u then xs.getD (u - a) 0 else 0) +
              (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0)))
        else [(0, 0), (1, 0)].filter (fun p => p.1 + p.2 =
            2 - ((if a ≤ u then xs.getD (u - a) 0 else 0) +
              (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0)))
      else [(0, 0)].filter (fun _ => 2 -
          ((if a ≤ u then xs.getD (u - a) 0 else 0) +
            (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0)) = 0)) := by
  have hs := diag_sweep_eq ha hdeg hsub u hu
  have hpast : (if a ≤ u then xs.getD (u - a) 0 else 0) +
        (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0) =
      (if a ≤ u then indA E a (u - a) else 0) +
        (if a + 1 ≤ u then indB E (a + 1) (u - (a + 1)) else 0) := by
    congr 1
    · by_cases h : a ≤ u
      · rw [if_pos h, if_pos h]
        exact (hxy (u - a) (by omega)).1
      · rw [if_neg h, if_neg h]
    · by_cases h : a + 1 ≤ u
      · rw [if_pos h, if_pos h]
        exact (hxy (u - (a + 1)) (by omega)).2
      · rw [if_neg h, if_neg h]
  have hxle := indA_le_one (E := E) a u
  have hyle := indB_le_one (E := E) (a + 1) u
  by_cases h1 : u + a < n
  · rw [if_pos h1]
    by_cases h2 : u + (a + 1) < n
    · rw [if_pos h2]
      have hmem : (indA E a u, indB E (a + 1) u) ∈
          ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (ℕ × ℕ)) := by
        have h1 : indA E a u ≤ 1 := hxle
        have h2' : indB E (a + 1) u ≤ 1 := hyle
        interval_cases h : indA E a u <;> interval_cases h' : indB E (a + 1) u <;> simp_all
      rw [List.mem_filter]
      refine ⟨hmem, ?_⟩
      rw [decide_eq_true_eq]
      show (indA E a u, indB E (a + 1) u).1 + (indA E a u, indB E (a + 1) u).2 =
        2 - ((if a ≤ u then xs.getD (u - a) 0 else 0) +
          (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0))
      simp only [Prod.fst, Prod.snd]
      rw [hpast]
      omega
    · rw [if_neg h2]
      have hy0 : indB E (a + 1) u = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ u + (a + 1) < n)]
      have hmem : (indA E a u, indB E (a + 1) u) ∈
          ([(0, 0), (1, 0)] : List (ℕ × ℕ)) := by
        have h1 : indA E a u ≤ 1 := hxle
        rw [hy0]
        interval_cases h : indA E a u <;> simp_all
      rw [List.mem_filter]
      refine ⟨hmem, ?_⟩
      rw [decide_eq_true_eq]
      show (indA E a u, indB E (a + 1) u).1 + (indA E a u, indB E (a + 1) u).2 =
        2 - ((if a ≤ u then xs.getD (u - a) 0 else 0) +
          (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0))
      simp only [Prod.fst, Prod.snd]
      rw [hpast, hy0]
      omega
  · rw [if_neg h1]
    have hx0 : indA E a u = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ u + a < n)]
    have hy0 : indB E (a + 1) u = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ u + (a + 1) < n)]
    rw [List.mem_filter]
    refine ⟨by simp [hx0, hy0], ?_⟩
    rw [decide_eq_true_eq]
    rw [← hpast] at hs
    rw [hx0, hy0] at hs
    omega

/-- Completeness of the sweep by induction on the remaining count. -/
theorem sweep_go_complete {a n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 1 ≤ a) :
    ∀ (v : ℕ) (xs ys : List ℕ),
      v ≤ n → xs.length = n - v → ys.length = n - v →
      (∀ i < n - v, xs.getD i 0 = indA E a i ∧ ys.getD i 0 = indB E (a + 1) i) →
      ((List.range n).map (fun i => indA E a i),
        (List.range n).map (fun i => indB E (a + 1) i)) ∈
        sweepFactors.go a n v xs ys := by
  intro v
  induction v with
  | zero =>
    intro xs ys hv hxl hyl hxy
    have hn : n - 0 = n := by omega
    simp only [Nat.sub_zero] at hxl hyl
    have hxv : ∀ i < n, xs.getD i 0 = indA E a i := fun i hi => (hxy i hi).1
    have hyv : ∀ i < n, ys.getD i 0 = indB E (a + 1) i := fun i hi => (hxy i hi).2
    have hxe : xs = (List.range n).map (fun i => indA E a i) :=
      eq_map_range_of_getD hxl hxv
    have hye : ys = (List.range n).map (fun i => indB E (a + 1) i) :=
      eq_map_range_of_getD hyl hyv
    simp only [sweepFactors.go]
    rw [hxe, hye]
    exact List.mem_singleton_self _
  | succ v ih =>
    intro xs ys hv hxl hyl hxy
    have huv : n - (v + 1) < n := by omega
    have hstep : n - (v + 1) + 1 = n - v := by omega
    have hpair := sweep_pair_mem hdeg hsub ha huv hxl hyl hxy
    have hlenx : (xs ++ [indA E a (n - (v + 1))]).length = n - v := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hleny : (ys ++ [indB E (a + 1) (n - (v + 1))]).length = n - v := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hpre : ∀ i < n - v, (xs ++ [indA E a (n - (v + 1))]).getD i 0 = indA E a i ∧
        (ys ++ [indB E (a + 1) (n - (v + 1))]).getD i 0 = indB E (a + 1) i := by
      intro i hi
      rw [getD_append_singleton, getD_append_singleton]
      by_cases hiu : i < n - (v + 1)
      · rw [if_pos (by omega : i < xs.length), if_pos (by omega : i < ys.length)]
        exact hxy i hiu
      · have hiu2 : i = n - (v + 1) := by omega
        rw [if_neg (by omega : ¬ i < xs.length), if_neg (by omega : ¬ i < ys.length)]
        have e1 : i = xs.length := by omega
        have e2 : i = ys.length := by omega
        rw [if_pos e1, if_pos e2]
        exact ⟨by rw [hiu2], by rw [hiu2]⟩
    have hmem := ih (xs ++ [indA E a (n - (v + 1))]) (ys ++ [indB E (a + 1) (n - (v + 1))]) (by omega) hlenx hleny hpre
    simp only [sweepFactors.go]
    rw [List.mem_flatMap]
    refine ⟨(indA E a (n - (v + 1)), indB E (a + 1) (n - (v + 1))), ?_, ?_⟩
    · exact hpair
    · exact hmem

/-- Soundness: every pair emitted by the sweep satisfies the degree equation
at the current vertex, with the built prefix reading positions directly. -/
theorem sweep_go_sound {a n : ℕ} (ha : 1 ≤ a) :
    ∀ (v : ℕ) (xs ys : List ℕ),
      v ≤ n → xs.length = n - v → ys.length = n - v →
      (∀ i, xs.getD i 0 ≤ 1 ∧ ys.getD i 0 ≤ 1) →
      (∀ u < n - v, (if a ≤ u then xs.getD (u - a) 0 else 0) +
        (if a + 1 ≤ u then ys.getD (u - (a + 1)) 0 else 0) +
        xs.getD u 0 + ys.getD u 0 = 2) →
      ∀ zs ws : List ℕ, (zs, ws) ∈ sweepFactors.go a n v xs ys →
        ∀ u < n, (if a ≤ u then zs.getD (u - a) 0 else 0) +
          (if a + 1 ≤ u then ws.getD (u - (a + 1)) 0 else 0) +
          zs.getD u 0 + ws.getD u 0 = 2 := by
  intro v
  induction v with
  | zero =>
    intro xs ys hv hxl hyl hb hxy zs ws hmem u hu
    simp only [sweepFactors.go, List.mem_singleton] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hmem
    have hlt : u < n - 0 := by simp; exact hu
    exact hxy u hlt
  | succ v ih =>
    intro xs ys hv hxl hyl hb hxy zs ws hmem u hu
    have hwlt : n - (v + 1) < n := by omega
    have hstep : n - (v + 1) + 1 = n - v := by omega
    simp only [sweepFactors.go] at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨p, hp, hmem2⟩ := hmem
    have hpast : ∀ i < n - (v + 1), (xs ++ [p.1]).getD i 0 = xs.getD i 0 ∧ (ys ++ [p.2]).getD i 0 = ys.getD i 0 := by
      intro i hi
      rw [getD_append_singleton, getD_append_singleton,
        if_pos (by omega : i < xs.length), if_pos (by omega : i < ys.length)]
      exact ⟨rfl, rfl⟩
    have hpre : ∀ t < n - v, (if a ≤ t then (xs ++ [p.1]).getD (t - a) 0 else 0) +
        (if a + 1 ≤ t then (ys ++ [p.2]).getD (t - (a + 1)) 0 else 0) +
        (xs ++ [p.1]).getD t 0 + (ys ++ [p.2]).getD t 0 = 2 := by
      intro t ht
      by_cases ht2 : t < n - (v + 1)
      · have e1 : (if a ≤ t then (xs ++ [p.1]).getD (t - a) 0 else 0) =
            (if a ≤ t then xs.getD (t - a) 0 else 0) := by
          by_cases h : a ≤ t
          · rw [if_pos h, if_pos h]
            exact (hpast (t - a) (by omega)).1
          · rw [if_neg h, if_neg h]
        have e2 : (if a + 1 ≤ t then (ys ++ [p.2]).getD (t - (a + 1)) 0 else 0) =
            (if a + 1 ≤ t then ys.getD (t - (a + 1)) 0 else 0) := by
          by_cases h : a + 1 ≤ t
          · rw [if_pos h, if_pos h]
            exact (hpast (t - (a + 1)) (by omega)).2
          · rw [if_neg h, if_neg h]
        have e3 : (xs ++ [p.1]).getD t 0 = xs.getD t 0 := (hpast t ht2).1
        have e4 : (ys ++ [p.2]).getD t 0 = ys.getD t 0 := (hpast t ht2).2
        rw [e1, e2, e3, e4]
        exact hxy t ht2
      · have htw : t = n - (v + 1) := by omega
        subst htw
        have ecur : (xs ++ [p.1]).getD (n - (v + 1)) 0 = p.1 := by
          rw [getD_append_singleton, if_neg (by omega : ¬ n - (v + 1) < xs.length),
            if_pos (by omega : n - (v + 1) = xs.length)]
        have ecuy : (ys ++ [p.2]).getD (n - (v + 1)) 0 = p.2 := by
          rw [getD_append_singleton, if_neg (by omega : ¬ n - (v + 1) < ys.length),
            if_pos (by omega : n - (v + 1) = ys.length)]
        have ep1 : (if a ≤ n - (v + 1) then (xs ++ [p.1]).getD (n - (v + 1) - a) 0 else 0) =
            (if a ≤ n - (v + 1) then xs.getD (n - (v + 1) - a) 0 else 0) := by
          by_cases h : a ≤ n - (v + 1)
          · rw [if_pos h, if_pos h]
            exact (hpast (n - (v + 1) - a) (by omega)).1
          · rw [if_neg h, if_neg h]
        have ep2 : (if a + 1 ≤ n - (v + 1) then (ys ++ [p.2]).getD (n - (v + 1) - (a + 1)) 0 else 0) =
            (if a + 1 ≤ n - (v + 1) then ys.getD (n - (v + 1) - (a + 1)) 0 else 0) := by
          by_cases h : a + 1 ≤ n - (v + 1)
          · rw [if_pos h, if_pos h]
            exact (hpast (n - (v + 1) - (a + 1)) (by omega)).2
          · rw [if_neg h, if_neg h]
        rw [ep1, ep2, ecur, ecuy]
        obtain ⟨hpbound, hneed⟩ := candMem_facts hp
        have e1 := (hb (n - (v + 1) - a)).1
        have e2 := (hb (n - (v + 1) - (a + 1))).2
        have hpast2 : (if a ≤ n - (v + 1) then xs.getD (n - (v + 1) - a) 0 else 0) +
            (if a + 1 ≤ n - (v + 1) then ys.getD (n - (v + 1) - (a + 1)) 0 else 0) ≤ 2 := by
          by_cases hg1 : a ≤ n - (v + 1)
          · rw [if_pos hg1]
            by_cases hg2 : a + 1 ≤ n - (v + 1)
            · rw [if_pos hg2]
              omega
            · rw [if_neg hg2]
              omega
          · rw [if_neg hg1]
            by_cases hg2 : a + 1 ≤ n - (v + 1)
            · rw [if_pos hg2]
              omega
            · rw [if_neg hg2]
              omega
        rcases hneed with hneed | ⟨hneed, hp1z, hp2z⟩
        · omega
        · omega
    have hb' : ∀ i, (xs ++ [p.1]).getD i 0 ≤ 1 ∧ (ys ++ [p.2]).getD i 0 ≤ 1 := by
      intro i
      have hple1 := cand_coord_le_one hp
      rw [getD_append_singleton, getD_append_singleton]
      by_cases hi : i < xs.length
      · rw [if_pos hi, if_pos (by omega : i < ys.length)]
        exact hb i
      · rw [if_neg hi, if_neg (by omega : ¬ i < ys.length)]
        by_cases hie : i = xs.length
        · rw [if_pos hie, if_pos (by omega : i = ys.length)]
          exact hple1
        · rw [if_neg hie, if_neg (by omega : ¬ i = ys.length)]
          simp
    have hlenx : (xs ++ [p.1]).length = n - v := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hleny : (ys ++ [p.2]).length = n - v := by
      simp only [List.length_append, List.length_singleton]
      omega
    exact ih (xs ++ [p.1]) (ys ++ [p.2]) (by omega) hlenx hleny hb' hpre zs ws hmem2 u hu

/-- Completeness of the sweep (Lemma R): every indicator row of a
2-factor of `Pi(a,a+1,n)` is emitted. -/
theorem mem_sweepFactors_of_factor {a n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 1 ≤ a) :
    ((List.range n).map (fun i => indA E a i),
      (List.range n).map (fun i => indB E (a + 1) i)) ∈ sweepFactors a n :=
  sweep_go_complete hdeg hsub ha n [] [] le_rfl (by simp) (by simp)
    (by intro i hi; simp at hi)

/-- Soundness of the sweep: every emitted row satisfies the guarded Lemma R
equations. Together with completeness this gives the bijection between rows and factors.
(Signature note: the past terms are guarded as in `Leaper_Bridge.diag_sweep_eq`;
the unguarded truncated-subtraction form is false at `v < a`.) -/
theorem factor_of_mem_sweepFactors {a n : ℕ} (ha : 1 ≤ a) {xs ys : List ℕ}
    (h : (xs, ys) ∈ sweepFactors a n) :
    ∀ v < n, (if a ≤ v then xs.getD (v - a) 0 else 0) +
      (if a + 1 ≤ v then ys.getD (v - (a + 1)) 0 else 0) +
      xs.getD v 0 + ys.getD v 0 = 2 := by
  have hlen : xs.length = n ∧ ys.length = n := by
    have h1 : ∀ (v : ℕ) (xs ys : List ℕ), v ≤ n → xs.length = n - v → ys.length = n - v →
        ∀ zs ws : List ℕ, (zs, ws) ∈ sweepFactors.go a n v xs ys →
        zs.length = n ∧ ws.length = n := by
      intro v
      induction v with
      | zero => intro xs ys hv hxl hyl zs ws hmem; simp only [sweepFactors.go, List.mem_singleton] at hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hmem; exact ⟨hxl, hyl⟩
      | succ v ih =>
        intro xs ys hv hxl hyl zs ws hmem
        simp only [sweepFactors.go] at hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨p, hp, hmem2⟩ := hmem
        exact ih (xs ++ [p.1]) (ys ++ [p.2]) (by omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega) zs ws hmem2
    exact h1 n [] [] le_rfl (by simp) (by simp) xs ys h
  obtain ⟨hxl, hyl⟩ := hlen
  exact sweep_go_sound (a := a) (n := n) ha n [] [] le_rfl (by simp) (by simp)
    (by intro i; constructor <;> simp [show ([] : List ℕ).getD i 0 = 0 from by
      unfold List.getD; simp])
    (by intro u hu; simp at hu) xs ys h

/-- Leaf bound: the `a = 2` sweep tree is tiny, so kernel
`decide` over the emitted candidates is cheap. At `n = 14` there are 36 leaves
and exactly 2 closing factors; both tours at `n = 15` come from `ListCycle`. -/
theorem sweepFactors_two_length_le : (sweepFactors 2 14).length ≤ 36 := by
  decide

/-- The edge set of an indicator row `(xs, ys)` for `Pi(a, a+1, n)`. -/
def rowEdges (a n : ℕ) (xs ys : List ℕ) : Finset (Sym2 (Fin n)) :=
  (((List.finRange n).toFinset.filter (fun i => xs.getD i.val 0 = 1 ∧ i.val + a < n)).image
    (fun i => if h : i.val + a < n then
      (s(⟨i.val, i.isLt⟩, ⟨i.val + a, h⟩) : Sym2 (Fin n))
    else s(⟨i.val, i.isLt⟩, ⟨i.val, i.isLt⟩))) ∪
  (((List.finRange n).toFinset.filter (fun i => ys.getD i.val 0 = 1 ∧ i.val + (a + 1) < n)).image
    (fun i => if h : i.val + (a + 1) < n then
      (s(⟨i.val, i.isLt⟩, ⟨i.val + (a + 1), h⟩) : Sym2 (Fin n))
    else s(⟨i.val, i.isLt⟩, ⟨i.val, i.isLt⟩)))

theorem getD_map_range (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i 0 = f i := by
  have hlt : i < ((List.range m).map f).length := by simp [hi]
  rw [getD_lt_length hlt]
  simp

theorem indA_rowEdges {a n : ℕ} {xs ys : List ℕ} (hxle : ∀ i, xs.getD i 0 ≤ 1)
    {i : ℕ} (hi : i + a < n) :
    indA (rowEdges a n xs ys) a i = xs.getD i 0 := by
  by_cases hx : xs.getD i 0 = 1
  · rw [(indA_eq_one_iff hi).mpr ?_, hx]
    unfold rowEdges
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    refine ⟨(⟨i, by omega⟩ : Fin n), ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and]
      exact ⟨hx, hi⟩
    · simp only [hi, ↓reduceDIte]
  · have hne : indA (rowEdges a n xs ys) a i ≠ 1 := by
      intro h1
      have hm := (indA_eq_one_iff hi).mp h1
      unfold rowEdges at hm
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · rw [Finset.mem_image] at hm
        obtain ⟨j, hjmem, hj⟩ := hm
        rw [Finset.mem_filter] at hjmem
        rw [dif_pos hjmem.2.2] at hj
        have h2 : s((⟨i, by omega⟩ : Fin n), (⟨i + a, hi⟩ : Fin n)) =
            s((⟨j.val, j.isLt⟩ : Fin n), (⟨j.val + a, by omega⟩ : Fin n)) := hj.symm
        rw [Sym2.eq, Sym2.rel_iff'] at h2
        rcases h2 with h | h
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val = i := (congrArg Fin.val hh1).symm
          rw [e1] at hjmem
          exact hx hjmem.2.1
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val + a = i := (congrArg Fin.val hh1).symm
          have hh2 := congrArg Prod.snd h
          simp only [Prod.snd, Prod.snd_swap] at hh2
          have e2 : j.val = i + a := (congrArg Fin.val hh2).symm
          have e3 : j.val = i := by omega
          rw [e3] at hjmem
          exact hx hjmem.2.1
      · rw [Finset.mem_image] at hm
        obtain ⟨j, hjmem, hj⟩ := hm
        rw [Finset.mem_filter] at hjmem
        rw [dif_pos hjmem.2.2] at hj
        have h2 : s((⟨i, by omega⟩ : Fin n), (⟨i + a, hi⟩ : Fin n)) =
            s((⟨j.val, j.isLt⟩ : Fin n), (⟨j.val + (a + 1), by omega⟩ : Fin n)) := hj.symm
        rw [Sym2.eq, Sym2.rel_iff'] at h2
        rcases h2 with h | h
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val = i := (congrArg Fin.val hh1).symm
          have hh2 := congrArg Prod.snd h
          simp only [Prod.snd, Prod.snd_swap] at hh2
          have e2 : j.val + (a + 1) = i + a := (congrArg Fin.val hh2).symm
          omega
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val + (a + 1) = i := (congrArg Fin.val hh1).symm
          have hh2 := congrArg Prod.snd h
          simp only [Prod.snd, Prod.snd_swap] at hh2
          have e2 : j.val = i + a := (congrArg Fin.val hh2).symm
          omega
    have hle1 : indA (rowEdges a n xs ys) a i ≤ 1 := indA_le_one a i
    have hxi := hxle i
    omega

theorem indB_rowEdges {a n : ℕ} {xs ys : List ℕ} (hyle : ∀ i, ys.getD i 0 ≤ 1)
    {i : ℕ} (hi : i + (a + 1) < n) :
    indB (rowEdges a n xs ys) (a + 1) i = ys.getD i 0 := by
  by_cases hy : ys.getD i 0 = 1
  · rw [(indB_eq_one_iff hi).mpr ?_, hy]
    unfold rowEdges
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨(⟨i, by omega⟩ : Fin n), ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and]
      exact ⟨hy, hi⟩
    · simp only [hi, ↓reduceDIte]
  · have hne : indB (rowEdges a n xs ys) (a + 1) i ≠ 1 := by
      intro h1
      have hm := (indB_eq_one_iff hi).mp h1
      unfold rowEdges at hm
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · rw [Finset.mem_image] at hm
        obtain ⟨j, hjmem, hj⟩ := hm
        rw [Finset.mem_filter] at hjmem
        rw [dif_pos hjmem.2.2] at hj
        have h2 : s((⟨i, by omega⟩ : Fin n), (⟨i + (a + 1), hi⟩ : Fin n)) =
            s((⟨j.val, j.isLt⟩ : Fin n), (⟨j.val + a, by omega⟩ : Fin n)) := hj.symm
        rw [Sym2.eq, Sym2.rel_iff'] at h2
        rcases h2 with h | h
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val = i := (congrArg Fin.val hh1).symm
          have hh2 := congrArg Prod.snd h
          simp only [Prod.snd, Prod.snd_swap] at hh2
          have e2 : j.val + a = i + (a + 1) := (congrArg Fin.val hh2).symm
          omega
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val + a = i := (congrArg Fin.val hh1).symm
          have hh2 := congrArg Prod.snd h
          simp only [Prod.snd, Prod.snd_swap] at hh2
          have e2 : j.val = i + (a + 1) := (congrArg Fin.val hh2).symm
          omega
      · rw [Finset.mem_image] at hm
        obtain ⟨j, hjmem, hj⟩ := hm
        rw [Finset.mem_filter] at hjmem
        rw [dif_pos hjmem.2.2] at hj
        have h2 : s((⟨i, by omega⟩ : Fin n), (⟨i + (a + 1), hi⟩ : Fin n)) =
            s((⟨j.val, j.isLt⟩ : Fin n), (⟨j.val + (a + 1), by omega⟩ : Fin n)) := hj.symm
        rw [Sym2.eq, Sym2.rel_iff'] at h2
        rcases h2 with h | h
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val = i := (congrArg Fin.val hh1).symm
          rw [e1] at hjmem
          exact hy hjmem.2.1
        · have hh1 := congrArg Prod.fst h
          simp only [Prod.fst, Prod.fst_swap] at hh1
          have e1 : j.val + (a + 1) = i := (congrArg Fin.val hh1).symm
          have hh2 := congrArg Prod.snd h
          simp only [Prod.snd, Prod.snd_swap] at hh2
          have e2 : j.val = i + (a + 1) := (congrArg Fin.val hh2).symm
          have e3 : j.val = i := by omega
          rw [e3] at hjmem
          exact hy hjmem.2.1
    have hle1 : indB (rowEdges a n xs ys) (a + 1) i ≤ 1 := indB_le_one (a + 1) i
    have hyi := hyle i
    omega

/-- BFS reachability set of a row: vertices reachable from `0` within `n`
steps along row edges. -/
def bfsStep (a n : ℕ) (xs ys : List ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ (Finset.univ.filter (fun w => ∃ u ∈ S, s(u, w) ∈ rowEdges a n xs ys))

def reachRow (a n : ℕ) (xs ys : List ℕ) : Finset (Fin n) :=
  (bfsStep a n xs ys)^[n] (Finset.univ.filter (fun v => v.val = 0))

theorem tour_reachRow {n : ℕ} (hn : 0 < n) {E : Finset (Sym2 (Fin n))}
    (h : IsTour (piGraph 2 3 n) E) :
    reachRow 2 n ((List.range n).map (fun i => indA E 2 i))
      ((List.range n).map (fun i => indB E 3 i)) = Finset.univ := by
  have hsub : E ⊆ (piGraph 2 3 n).edgeFinset := tour_subset_edgeFinset h
  obtain ⟨v₀, p, hp, hpe⟩ := h
  have hEeq : E = rowEdges 2 n ((List.range n).map (fun i => indA E 2 i))
      ((List.range n).map (fun i => indB E 3 i)) := by
    refine edgeFinset_eq_of_ind hsub ?_ ?_ ?_
    · intro e he
      have he2 := he
      unfold rowEdges at he2
      rw [Finset.mem_union] at he2
      rcases he2 with he2 | he2
      · rw [Finset.mem_image] at he2
        obtain ⟨j, hjmem, hj⟩ := he2
        rw [Finset.mem_filter] at hjmem
        rw [dif_pos hjmem.2.2] at hj
        rw [← hj]
        exact SimpleGraph.mem_edgeFinset.mpr (by
          rw [SimpleGraph.mem_edgeSet, piGraph_adj]
          refine ⟨?_, Or.inl rfl⟩
          intro hcon
          have := congrArg Fin.val hcon
          simp at this)
      · rw [Finset.mem_image] at he2
        obtain ⟨j, hjmem, hj⟩ := he2
        rw [Finset.mem_filter] at hjmem
        rw [dif_pos hjmem.2.2] at hj
        rw [← hj]
        exact SimpleGraph.mem_edgeFinset.mpr (by
          rw [SimpleGraph.mem_edgeSet, piGraph_adj]
          refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
          intro hcon
          have := congrArg Fin.val hcon
          simp at this)
    · intro i
      by_cases hi : i + 2 < n
      · have hbA : ∀ k, ((List.range n).map (fun i => indA E 2 i)).getD k 0 ≤ 1 := by
          intro k
          by_cases hk : k < n
          · rw [getD_map_range _ hk]; exact indA_le_one 2 k
          · have : ((List.range n).map (fun i => indA E 2 i)).getD k 0 = 0 :=
              getD_of_ge_length (by simp; omega)
            omega
        rw [indA_rowEdges hbA hi, getD_map_range _ (by omega : i < n)]
      · have e1 : indA E 2 i = 0 := by unfold indA; rw [dif_neg (by omega : ¬ i + 2 < n)]
        have e2 : indA (rowEdges 2 n ((List.range n).map (fun i => indA E 2 i))
            ((List.range n).map (fun i => indB E 3 i))) 2 i = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ i + 2 < n)]
        omega
    · intro i
      by_cases hi : i + 3 < n
      · have hi' : i + (2 + 1) < n := by omega
        have hbB : ∀ k, ((List.range n).map (fun i => indB E 3 i)).getD k 0 ≤ 1 := by
          intro k
          by_cases hk : k < n
          · rw [getD_map_range _ hk]; exact indB_le_one 3 k
          · have : ((List.range n).map (fun i => indB E 3 i)).getD k 0 = 0 :=
              getD_of_ge_length (by simp; omega)
            omega
        have e2 := indB_rowEdges hbB (a := 2) (xs := (List.range n).map (fun i => indA E 2 i))
          (ys := (List.range n).map (fun i => indB E 3 i)) hi'
        rw [getD_map_range _ (by omega : i < n)] at e2
        rw [← e2]
      · have e1 : indB E 3 i = 0 := by unfold indB; rw [dif_neg (by omega : ¬ i + 3 < n)]
        have e2 : indB (rowEdges 2 n ((List.range n).map (fun i => indA E 2 i))
            ((List.range n).map (fun i => indB E 3 i))) (2 + 1) i = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ i + (2 + 1) < n)]
        have e1' : indB E (2 + 1) i = 0 := e1
        omega
  -- rotate the cycle to start at 0
  have h0mem : (⟨0, hn⟩ : Fin n) ∈ p.support := hp.mem_support _
  set q := p.rotate ⟨0, hn⟩ h0mem with hq
  have hqham : q.IsHamiltonianCycle := hp.rotate _
  have hqedges : q.edges.toFinset = E := by
    have h1 : List.Perm q.edges p.edges := (SimpleGraph.Walk.rotate_edges p ⟨0, hn⟩ h0mem).perm
    rw [← hpe]
    ext e
    simp only [List.mem_toFinset]
    exact h1.mem_iff
  -- BFS iterates are monotone in the exponent
  have hmono : ∀ (k m : ℕ) (S : Finset (Fin n)), k ≤ m →
      (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
        ((List.range n).map (fun i => indB E 3 i)))^[k] S ⊆
      (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
        ((List.range n).map (fun i => indB E 3 i)))^[m] S := by
    intro k m S hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply']
      intro v hv
      have h1 : v ∈ bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
          ((List.range n).map (fun i => indB E 3 i))
          ((bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
            ((List.range n).map (fun i => indB E 3 i)))^[k + d] S) := by
        have := ih (Nat.le_add_right k d) hv
        exact Finset.mem_union_left _ this
      exact h1
  -- walk induction into BFS iterates
  have hwalk : ∀ {u v : Fin n} (w : (piGraph 2 3 n).Walk u v) (k : ℕ),
      u ∈ (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
        ((List.range n).map (fun i => indB E 3 i)))^[k] (Finset.univ.filter (fun v => v.val = 0)) →
      (∀ e ∈ w.edges, e ∈ E) →
      v ∈ (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
        ((List.range n).map (fun i => indB E 3 i)))^[k + w.length] (Finset.univ.filter (fun v => v.val = 0)) := by
    intro u v w
    induction w with
    | nil =>
      intro k hu _
      simpa using hu
    | cons hadj w ih =>
      rename_i u v' w'
      intro k hu heE
      have hedge : s(u, v') ∈ E := by
        apply heE
        simp [SimpleGraph.Walk.edges_cons]
      have hstep : v' ∈ (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
          ((List.range n).map (fun i => indB E 3 i)))^[k + 1] (Finset.univ.filter (fun v => v.val = 0)) := by
        rw [Function.iterate_succ_apply']
        apply Finset.mem_union_right
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, u, hu, by rw [← hEeq]; exact hedge⟩
      have hrest := ih (k + 1) hstep (fun e he => heE e (by
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
        exact Or.inr he))
      rw [SimpleGraph.Walk.length_cons]
      rwa [show k + 1 + w.length = k + (w.length + 1) by omega] at hrest
  -- every vertex is reached
  ext v
  simp only [Finset.mem_univ, iff_true]
  have hvmem : v ∈ q.support := hqham.mem_support v
  have hlen : (q.takeUntil v hvmem).length ≤ n := by
    have h1 := q.length_takeUntil_le_length hvmem
    have h2 : q.length = n := by
      have h3 := hqham.length_eq
      simp at h3
      omega
    omega
  have hstart : (⟨0, hn⟩ : Fin n) ∈ (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
      ((List.range n).map (fun i => indB E 3 i)))^[0] (Finset.univ.filter (fun v => v.val = 0)) := by simp
  have hreach := hwalk (q.takeUntil v hvmem) 0 hstart (fun e he => by
    have h1 : e ∈ q.edges := q.edges_takeUntil_subset_edges hvmem he
    have h2 : e ∈ q.edges.toFinset := List.mem_toFinset.mpr h1
    rwa [hqedges] at h2)
  have hmem : v ∈ (bfsStep 2 n ((List.range n).map (fun i => indA E 2 i))
      ((List.range n).map (fun i => indB E 3 i)))^[0 + (q.takeUntil v hvmem).length] (Finset.univ.filter (fun v => v.val = 0)) := hreach
  have hle : 0 + (q.takeUntil v hvmem).length ≤ n := by omega
  exact hmono _ _ _ hle hmem

def diag2CheckBool (n : ℕ) : Bool :=
  (sweepFactors 2 n).all (fun r₁ => (sweepFactors 2 n).all (fun r₂ =>
    !(reachRow 2 n r₁.1 r₁.2 == Finset.univ) || !(reachRow 2 n r₂.1 r₂.2 == Finset.univ) ||
      (r₁ == r₂)))

theorem diag2_check : ∀ n < 15, diag2CheckBool n = true := by
  intro n hn
  interval_cases n <;> decide

/-- `a = 2` below threshold: at most one tour for every `n < 15`. Follows from
completeness + a kernel check on the emitted candidates (connectedness filter),
never from a brute-force decide. -/
theorem diag2_unique_below {n : ℕ} (hn : n < 15)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph 2 3 n) E₁) (h₂ : IsTour (piGraph 2 3 n) E₂) :
    E₁ = E₂ := by
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨v, _, _, _⟩ := h₁
    exact absurd v.isLt (by simp)
  have hdeg₁ := degEqTwo_of_tour h₁
  have hdeg₂ := degEqTwo_of_tour h₂
  have hsub₁ : E₁ ⊆ (piGraph 2 (2 + 1) n).edgeFinset := tour_subset_edgeFinset h₁
  have hsub₂ : E₂ ⊆ (piGraph 2 (2 + 1) n).edgeFinset := tour_subset_edgeFinset h₂
  have hmem₁ := mem_sweepFactors_of_factor hdeg₁ hsub₁ (by omega)
  have hmem₂ := mem_sweepFactors_of_factor hdeg₂ hsub₂ (by omega)
  have hreach₁ : reachRow 2 n ((List.range n).map (fun i => indA E₁ 2 i))
      ((List.range n).map (fun i => indB E₁ 3 i)) = Finset.univ :=
    tour_reachRow (by omega) h₁
  have hreach₂ : reachRow 2 n ((List.range n).map (fun i => indA E₂ 2 i))
      ((List.range n).map (fun i => indB E₂ 3 i)) = Finset.univ :=
    tour_reachRow (by omega) h₂
  have hcheck := diag2_check n hn
  rw [diag2CheckBool, List.all_eq_true] at hcheck
  have hrow : (∀ a < n, indA E₁ 2 a = indA E₂ 2 a) ∧ ∀ a < n, indB E₁ 3 a = indB E₂ 3 a := by
    have h1 := hcheck _ hmem₁
    rw [List.all_eq_true] at h1
    have h2 := h1 _ hmem₂
    simp only [Bool.or_eq_true, Bool.not_eq_true, beq_iff_eq] at h2
    simp [hreach₁, hreach₂] at h2
    exact h2
  obtain ⟨hxrow, hyrow⟩ := hrow
  apply edgeFinset_eq_of_ind hsub₁ hsub₂
  · intro i
    by_cases hi : i < n
    · exact hxrow i hi
    · have e1 : indA E₁ 2 i = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ i + 2 < n)]
      have e2 : indA E₂ 2 i = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ i + 2 < n)]
      omega
  · intro i
    by_cases hi : i < n
    · exact hyrow i hi
    · have e1 : indB E₁ (2 + 1) i = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ i + (2 + 1) < n)]
      have e2 : indB E₂ (2 + 1) i = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ i + (2 + 1) < n)]
      omega

def turnList15 : List (Fin 15) :=
  [0, 3, 1, 4, 6, 8, 10, 13, 11, 14, 12, 9, 7, 5, 2]

def straightList15 : List (Fin 15) :=
  [0, 3, 1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2]

/-- `a = 2` threshold: exactly the two tours at `n = 15`. -/
theorem diag2_two_at :
    ∃ E₁ E₂ : Finset (Sym2 (Fin 15)),
      IsTour (piGraph 2 3 15) E₁ ∧ IsTour (piGraph 2 3 15) E₂ ∧ E₁ ≠ E₂ := by
  have hchain1 : turnList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose1 : (piGraph 2 3 15).Adj (turnList15.getLast (by decide)) (turnList15.head (by decide)) := by
    decide +kernel
  have hnodup1 : turnList15.Nodup := by decide
  have hlen1 : turnList15.length = 15 := by decide
  have hchain2 : straightList15.IsChain (piGraph 2 3 15).Adj := by decide
  have hclose2 : (piGraph 2 3 15).Adj (straightList15.getLast (by decide)) (straightList15.head (by decide)) := by
    decide +kernel
  have hnodup2 : straightList15.Nodup := by decide
  have hlen2 : straightList15.length = 15 := by decide
  refine ⟨cycleEdges turnList15 (by decide) hchain1 hclose1,
    cycleEdges straightList15 (by decide) hchain2 hclose2,
    isTour_of_listCycle _ hchain1 hclose1 hnodup1 hlen1 (by omega),
    isTour_of_listCycle _ hchain2 hclose2 hnodup2 hlen2 (by omega), ?_⟩
  have hmem : s((⟨4, by omega⟩ : Fin 15), (⟨6, by omega⟩ : Fin 15)) ∈
      cycleEdges turnList15 (by decide) hchain1 hclose1 := by
    apply mem_cycleEdges_of_chain
    left
    decide
  have hnotmem : s((⟨4, by omega⟩ : Fin 15), (⟨6, by omega⟩ : Fin 15)) ∉
      cycleEdges straightList15 (by decide) hchain2 hclose2 := by
    apply notMem_cycleEdges
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  exact tour_ne_of_mem_notMem hmem hnotmem

/-- `a = 2` conclusion: `muVar 2 3 = 15 = 3(2·2+1)`. -/
theorem muVar_two_three_aux : muVar 2 3 = ((3 * (2 * 2 + 1) : ℕ) : WithTop ℕ) := by
  obtain ⟨E₁, E₂, h₁, h₂, hne⟩ := diag2_two_at
  have hup : muVar 2 3 ≤ ((15 : ℕ) : WithTop ℕ) := muVar_le_of_two_tours h₁ h₂ hne
  have huniq : ∀ m < 15, ∀ F₁ F₂ : Finset (Sym2 (Fin m)),
      IsTour (piGraph 2 3 m) F₁ → IsTour (piGraph 2 3 m) F₂ → F₁ = F₂ := by
    intro m hm F₁ F₂ hF₁ hF₂
    exact diag2_unique_below hm hF₁ hF₂
  have hlow : ((15 : ℕ) : WithTop ℕ) ≤ muVar 2 3 := le_muVar_of_unique_below huniq
  exact le_antisymm hup hlow

end Leaper
