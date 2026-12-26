import Proofs.SkNum
import Papers.arxiv_2408_05377.PreimagesFertility
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preimages under the consecutive `aba` stack-sorting map

A preimage of `q` is determined by the number `t` of socks that are popped early. For fixed
`t` the preimages are obtained from `r = (q.drop t).reverse` by inserting the letters of
`q.take t`, in order, into different pairs of equal neighbours of `r`.
-/

namespace Sock

open Papers.arxiv_2408_05377 Finset

/-- A structural version of `sandwichRun`. -/
def sr : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [x] => ([], [x])
  | [x, y] => ([], [x, y])
  | x :: y :: z :: t =>
    if z = x ∧ y ≠ x then (y :: (sr (z :: t)).1, x :: (sr (z :: t)).2)
    else ((sr (y :: z :: t)).1, x :: (sr (y :: z :: t)).2)

theorem sand_zero {x a b : ℕ} {t : List ℕ} :
    IsSandwichedPos (x :: a :: b :: t) 0 ↔ x = b ∧ x ≠ a := by
  simp [IsSandwichedPos]

theorem sand_succ {x : ℕ} {t : List ℕ} {j : ℕ} :
    IsSandwichedPos (x :: t) (j + 1) ↔ IsSandwichedPos t j := by
  constructor
  · rintro ⟨h, h1⟩
    refine ⟨by simp only [List.length_cons] at h; omega, ?_⟩
    simpa using h1
  · rintro ⟨h, h1⟩
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simpa using h1

theorem sandwichRun_cons : ∀ (L : ℕ) (t : List ℕ), t.length ≤ L → ∀ x : ℕ,
    ¬ IsSandwichedPos (x :: t) 0 →
      sandwichRun (x :: t) = ((sandwichRun t).1, x :: (sandwichRun t).2) := by
  intro L
  induction L with
  | zero =>
    intro t ht x hx
    obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
    have h1 : premierSandwichedIdx? [x] = none := by
      rw [premierSandwichedIdx?_eq_none_iff]
      rintro j ⟨h, _⟩
      simp at h
    rw [sandwichRun_none h1, sandwichRun_nil]
  | succ L ih =>
    intro t ht x hx
    rcases h : premierSandwichedIdx? t with _ | j
    · have h1 : premierSandwichedIdx? (x :: t) = none := by
        rw [premierSandwichedIdx?_eq_none_iff] at h ⊢
        rintro (_ | j)
        · exact hx
        · rw [sand_succ]; exact h j
      rw [sandwichRun_none h1, sandwichRun_none h]
    · have h1 : premierSandwichedIdx? (x :: t) = some (j + 1) := by
        rw [premierSandwichedIdx?_eq_some_iff] at h ⊢
        refine ⟨sand_succ.2 h.1, ?_⟩
        rintro (_ | i) hi
        · exact hx
        · rw [sand_succ]; exact h.2 i (by omega)
      have hs := (premierSandwichedIdx?_eq_some_iff.1 h).1
      have hj : j + 2 < t.length := hs.1
      have hlen : (t.eraseIdx (j + 1)).length ≤ L := by
        rw [List.length_eraseIdx_of_lt (by omega)]; omega
      have hx' : ¬ IsSandwichedPos (x :: t.eraseIdx (j + 1)) 0 := by
        rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · simp at hj
        · simp at hj
        · simp at hj
        · rcases j with _ | j
          · have h2 := sand_zero.1 hs
            simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
            rw [sand_zero]
            rintro ⟨h3, h4⟩
            exact h4 (h3.trans h2.1.symm)
          · rw [sand_zero] at hx
            simp only [List.eraseIdx_cons_succ]
            rcases h5 : (c :: t).eraseIdx j with _ | ⟨d, u⟩
            · rintro ⟨h, h'⟩
              simp at h'
              exact hx h'
            · rw [sand_zero]; exact hx
      rw [sandwichRun_some h1, sandwichRun_some h]
      simp only [List.eraseIdx_cons_succ, ih _ hlen x hx', List.getElem_cons_succ]

theorem sandwichRun_eq_sr (p : List ℕ) : sandwichRun p = sr p := by
  induction p using sr.induct with
  | case1 => rw [sandwichRun_nil, sr]
  | case2 x =>
    rw [sandwichRun_cons 0 [] (by simp) x (by rintro ⟨h, _⟩; simp at h), sandwichRun_nil, sr]
  | case3 x y =>
    rw [sandwichRun_cons 1 [y] (by simp) x (by rintro ⟨h, _⟩; simp at h),
      sandwichRun_cons 0 [] (by simp) y (by rintro ⟨h, _⟩; simp at h), sandwichRun_nil, sr]
  | case4 x y z t h ih =>
    obtain ⟨rfl, hy⟩ := h
    have h1 : premierSandwichedIdx? (z :: y :: z :: t) = some 0 := by
      rw [premierSandwichedIdx?_eq_some_iff]
      exact ⟨sand_zero.2 ⟨rfl, hy.symm⟩, by simp⟩
    rw [sandwichRun_some h1, sr, ite_eq_left ⟨rfl, hy⟩]
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, Nat.zero_add]
    have h2 : ¬ IsSandwichedPos (z :: z :: t) 0 := by
      rcases t with _ | ⟨b, t⟩
      · rintro ⟨h, _⟩; simp at h
      · rw [sand_zero]; tauto
    rw [sandwichRun_cons _ _ le_rfl z h2, ih]
    simp
  | case5 x y z t h ih =>
    have h2 : ¬ IsSandwichedPos (x :: y :: z :: t) 0 := by
      rw [sand_zero]; rintro ⟨h3, h4⟩; exact h ⟨h3.symm, h4.symm⟩
    rw [sandwichRun_cons _ _ le_rfl x h2, ih, sr, ite_eq_right h]

/-- A structural version of `phiConsAba`. -/
def phi (p : List ℕ) : List ℕ := (sr p).1 ++ (sr p).2.reverse

theorem phiConsAba_eq_phi (p : List ℕ) : phiConsAba p = phi p := by
  rw [phiConsAba_eq_sandwich_append_reverse, sandwichRun_eq_sr, phi]

theorem sr_head (x : ℕ) (t : List ℕ) : (sr (x :: t)).2.head? = some x := by
  rcases t with _ | ⟨y, _ | ⟨z, t⟩⟩
  · simp [sr]
  · simp [sr]
  · rw [sr]; split_ifs <;> rfl

/-- The candidates for words `p` with `sr p = (e, r)`; the first argument is `r`. -/
def pre : List ℕ → List ℕ → List (List ℕ)
  | [], [] => [[]]
  | [], _ :: _ => []
  | x :: r, [] => (pre r []).map (x :: ·)
  | x :: r, y :: e => (pre r (y :: e)).map (x :: ·) ++
      if r.head? = some x ∧ y ≠ x then (pre r e).map (fun p => x :: y :: p) else []

theorem mem_pre_cons {x : ℕ} {r e p : List ℕ} (h : p ∈ pre r e) : x :: p ∈ pre (x :: r) e := by
  rcases e with _ | ⟨y, e⟩
  · rw [pre]; exact List.mem_map_of_mem h
  · rw [pre]; exact List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_pre_sand {x y : ℕ} {r e p : List ℕ} (h : p ∈ pre r e) (h1 : r.head? = some x)
    (h2 : y ≠ x) : x :: y :: p ∈ pre (x :: r) (y :: e) := by
  rw [pre, ite_eq_left ⟨h1, h2⟩]
  exact List.mem_append_right _ (List.mem_map.2 ⟨p, h, rfl⟩)

theorem mem_pre (p : List ℕ) : p ∈ pre (sr p).2 (sr p).1 := by
  induction p using sr.induct with
  | case1 => simp [sr, pre]
  | case2 x => simp [sr, pre]
  | case3 x y => simp [sr, pre]
  | case4 x y z t h ih =>
    rw [sr, ite_eq_left h]
    obtain ⟨rfl, hy⟩ := h
    exact mem_pre_sand ih (sr_head _ _) hy
  | case5 x y z t h ih =>
    rw [sr, ite_eq_right h]
    exact mem_pre_cons ih

/-- The number of pairs of equal neighbours. -/
def eq2 : List ℕ → ℕ
  | [] => 0
  | x :: t => (if t.head? = some x then 1 else 0) + eq2 t

theorem length_pre (r : List ℕ) : ∀ e : List ℕ, (pre r e).length ≤ (eq2 r).choose e.length := by
  induction r with
  | nil => rintro (_ | ⟨y, e⟩) <;> simp [pre, eq2]
  | cons x r ih =>
    rintro (_ | ⟨y, e⟩)
    · have := ih []
      simpa [pre] using this
    · have h1 := ih (y :: e)
      have h2 := ih e
      rw [pre, eq2]
      by_cases h : r.head? = some x
      · rw [ite_eq_left h, Nat.add_comm 1, List.length_cons, Nat.choose_succ_succ']
        rw [List.length_cons] at h1
        by_cases hy : y ≠ x
        · rw [ite_eq_left ⟨h, hy⟩]
          simp only [List.length_append, List.length_map]
          omega
        · rw [ite_eq_right (fun h' => hy h'.2)]
          simp only [List.length_append, List.length_map, List.length_nil]
          omega
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]
        simpa using h1

theorem pre_replicate (z m : ℕ) : ∀ e : List ℕ, pre (List.replicate m z) (e ++ [z]) = [] := by
  induction m with
  | zero => rintro (_ | ⟨y, e⟩) <;> simp [pre]
  | succ m ih =>
    rintro (_ | ⟨y, e⟩)
    · have := ih []
      simp only [List.nil_append] at this
      simp [List.replicate_succ, pre, this]
    · have h1 := ih (y :: e)
      have h2 := ih e
      simp only [List.cons_append] at h1
      simp [List.replicate_succ, pre, h1, h2]

theorem head_append_two (r : List ℕ) (c : ℕ) :
    (r ++ [c, c]).head? = (r ++ [c]).head? := by cases r <;> rfl

/-- The refined bound when the last inserted letter equals the letter of the last run. -/
theorem length_pre_refined (c : ℕ) (r : List ℕ) : ∀ e : List ℕ,
    (pre (r ++ [c, c]) (e ++ [c])).length ≤ (eq2 (r ++ [c])).choose (e.length + 1) := by
  induction r with
  | nil =>
    intro e
    have : pre ([] ++ [c, c]) (e ++ [c]) = [] := pre_replicate c 2 e
    rw [this]; simp
  | cons x r ih =>
    have hh := head_append_two r c
    rintro (_ | ⟨y, e⟩)
    · have h1 := ih []
      have h2 := length_pre (r ++ [c, c]) []
      simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.choose_one_right,
        Nat.choose_zero_right] at h1 h2
      simp only [List.nil_append, List.cons_append, List.length_nil, Nat.zero_add,
        Nat.choose_one_right]
      rw [pre, eq2, hh]
      by_cases h : (r ++ [c]).head? = some x
      · rw [ite_eq_left h]
        split_ifs <;> simp only [List.length_append, List.length_map, List.length_nil] <;> omega
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]
        simpa using h1
    · have h1 := ih (y :: e)
      have h2 := ih e
      simp only [List.cons_append, List.length_cons] at h1 ⊢
      rw [pre, eq2, hh]
      by_cases h : (r ++ [c]).head? = some x
      · rw [ite_eq_left h, Nat.add_comm 1, Nat.choose_succ_succ']
        split_ifs <;> simp only [List.length_append, List.length_map, List.length_nil] <;> omega
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]
        simpa using h1

theorem eq2_concat (l : List ℕ) (x : ℕ) :
    eq2 (l ++ [x]) = eq2 l + if l.getLast? = some x then 1 else 0 := by
  induction l with
  | nil => simp [eq2]
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [eq2, eq_comm]
    · rw [List.cons_append, eq2, ih, List.getLast?_cons_cons,
        show eq2 (a :: b :: l) = (if (b :: l).head? = some a then 1 else 0) + eq2 (b :: l) from rfl]
      simp only [List.cons_append, List.head?_cons]
      exact (Nat.add_assoc _ _ _).symm

theorem eq2_reverse (l : List ℕ) : eq2 l.reverse = eq2 l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.reverse_cons, eq2_concat, ih, List.getLast?_reverse, eq2]; omega

theorem eq2_le : ∀ l : List ℕ, eq2 l ≤ l.length - 1
  | [] => by simp [eq2]
  | [x] => by simp [eq2]
  | x :: y :: l => by
    have := eq2_le (y :: l)
    rw [eq2]
    simp only [List.length_cons] at this ⊢
    split_ifs <;> omega

theorem eq2_const : ∀ (l : List ℕ) (x : ℕ), l.length ≤ eq2 (x :: l) → ∀ y ∈ l, y = x
  | [], _, _ => by simp
  | z :: l, x, h => by
    have h1 := eq2_le (z :: l)
    rw [eq2] at h
    simp only [List.length_cons] at h h1
    by_cases hz : z = x
    · subst hz
      have h2 := eq2_const l z (by simp only [List.head?_cons, ite_true] at h; omega)
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · exact h2 y hy
    · simp only [List.head?_cons, Option.some.injEq, hz, ite_false] at h
      omega

theorem eq2_two {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (h : x ≠ y) :
    eq2 l + 2 ≤ l.length := by
  rcases l with _ | ⟨a, l⟩
  · simp at hx
  · by_contra hc
    have h1 := eq2_const l a (by simp only [List.length_cons] at hc; omega)
    have h2 : ∀ z ∈ a :: l, z = a := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · rfl
      · exact h1 z hz
    exact h ((h2 x hx).trans (h2 y hy).symm)

/-- The number of words mapped to `q`. -/
def fert (q : List ℕ) : ℕ := (q.permutations.toFinset.filter fun w => phiConsAba w = q).card

/-- The contribution of the preimages with `t` early pops. -/
def N (q : List ℕ) (t : ℕ) : ℕ := (pre (q.drop t).reverse (q.take t)).length

theorem fert_le_sum {q : List ℕ} (hq : q ≠ []) : fert q ≤ ∑ t ∈ range q.length, N q t := by
  have h : (q.permutations.toFinset.filter fun w => phiConsAba w = q) ⊆
      (range q.length).biUnion fun t => (pre (q.drop t).reverse (q.take t)).toFinset := by
    intro w hw
    have hw' : phi w = q := by rw [← phiConsAba_eq_phi]; exact (mem_filter.1 hw).2
    have hr : (sr w).2 ≠ [] := by
      rcases w with _ | ⟨x, w⟩
      · exact absurd hw'.symm (by simpa [phi, sr] using hq)
      · intro h; have := sr_head x w; rw [h] at this; simp at this
    have hpos := List.length_pos_iff.2 hr
    rw [mem_biUnion]
    refine ⟨(sr w).1.length, ?_, ?_⟩
    · rw [mem_range, ← hw', phi]; simp only [List.length_append, List.length_reverse]; omega
    · rw [List.mem_toFinset, ← hw', phi, List.drop_left, List.take_left, List.reverse_reverse]
      exact mem_pre w
  exact (card_le_card h).trans (card_biUnion_le.trans
    (sum_le_sum fun t _ => List.toFinset_card_le _))

theorem N_le (q : List ℕ) {t : ℕ} (ht : t ≤ q.length) : N q t ≤ (eq2 (q.drop t)).choose t := by
  have := length_pre (q.drop t).reverse (q.take t)
  rwa [eq2_reverse, List.length_take, Nat.min_eq_left ht] at this

theorem exists_last_run (q : List ℕ) (z : ℕ) :
    ∃ q0 k, q ++ [z] = q0 ++ List.replicate (k + 1) z ∧ q0.getLast? ≠ some z := by
  induction q using List.reverseRecOn with
  | nil => exact ⟨[], 0, by simp, by simp⟩
  | append_singleton q x ih =>
    by_cases hx : x = z
    · subst hx
      obtain ⟨q0, k, h1, h2⟩ := ih
      refine ⟨q0, k + 1, ?_, h2⟩
      rw [h1, List.append_assoc, ← List.replicate_succ']
    · exact ⟨q ++ [x], 0, by simp, by simpa using hx⟩

section run

variable {q0 : List ℕ} {k z : ℕ}

theorem drop_two {t : ℕ} (hz : q0.getLast? ≠ some z) (ht : t < q0.length) :
    ∃ y ∈ (q0 ++ List.replicate (k + 1) z).drop t,
      z ∈ (q0 ++ List.replicate (k + 1) z).drop t ∧ y ≠ z := by
  have hne : q0.drop t ≠ [] := by simp; omega
  refine ⟨(q0.drop t).getLast hne, ?_, ?_, ?_⟩
  · rw [List.drop_append_of_le_length ht.le]
    exact List.mem_append_left _ (List.getLast_mem hne)
  · rw [List.drop_append_of_le_length ht.le]
    exact List.mem_append_right _ (by simp)
  · intro h
    apply hz
    rw [List.getLast_drop] at h
    rw [List.getLast?_eq_some_getLast (by intro h0; subst h0; simp at ht), h]

theorem N_before {t : ℕ} (hz : q0.getLast? ≠ some z) (ht : t < q0.length) :
    N (q0 ++ List.replicate (k + 1) z) t ≤ (q0.length + k + 1 - 2 - t).choose t := by
  obtain ⟨y, h1, h2, h3⟩ := drop_two (k := k) hz ht
  have h4 := eq2_two h1 h2 h3
  refine (N_le _ (by simp; omega)).trans (Nat.choose_le_choose t ?_)
  simp only [List.length_drop, List.length_append, List.length_replicate] at h4
  omega

theorem N_at : N (q0 ++ List.replicate (k + 1) z) q0.length ≤ k.choose q0.length := by
  refine (N_le _ (by simp)).trans (Nat.choose_le_choose _ ?_)
  rw [List.drop_left]
  simpa using eq2_le (List.replicate (k + 1) z)

theorem N_after {j : ℕ} (hj : j < k) :
    N (q0 ++ List.replicate (k + 1) z) (q0.length + (j + 1)) = 0 := by
  unfold N
  rw [List.drop_append, List.take_append, List.drop_of_length_le (by omega),
    List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.nil_append,
    List.drop_replicate, List.reverse_replicate, List.take_replicate,
    Nat.min_eq_left (by omega), List.replicate_succ', ← List.append_assoc, pre_replicate]
  rfl

theorem sum_N : ∑ t ∈ range (q0 ++ List.replicate (k + 1) z).length,
    N (q0 ++ List.replicate (k + 1) z) t =
      ∑ t ∈ range q0.length, N (q0 ++ List.replicate (k + 1) z) t +
        N (q0 ++ List.replicate (k + 1) z) q0.length := by
  rw [List.length_append, List.length_replicate, sum_range_add, sum_range_succ',
    sum_eq_zero fun j hj => N_after (mem_range.1 hj)]
  simp

theorem fert_le_B (hz : q0.getLast? ≠ some z) :
    fert (q0 ++ List.replicate (k + 1) z) ≤ B q0.length (q0.length + k + 1) := by
  refine (fert_le_sum (by simp)).trans ?_
  rw [sum_N, B]
  refine Nat.add_le_add (sum_le_sum fun t ht => N_before hz (mem_range.1 ht)) ?_
  rw [show q0.length + k + 1 - 1 - q0.length = k by omega]
  exact N_at

theorem fert_lt_B (hz : q0.getLast? ≠ some z) (h4 : 4 ≤ q0.length) (h6 : 6 ≤ q0.length + k + 1) :
    fert (q0 ++ List.replicate (k + 1) z) < B q0.length (q0.length + k + 1) := by
  refine (fert_le_sum (by simp)).trans_lt ?_
  rw [sum_N, B]
  have hat : N (q0 ++ List.replicate (k + 1) z) q0.length ≤
      (q0.length + k + 1 - 1 - q0.length).choose q0.length := by
    rw [show q0.length + k + 1 - 1 - q0.length = k by omega]
    exact N_at
  refine Nat.add_lt_add_of_lt_of_le (sum_lt_sum
    (fun t ht => N_before hz (mem_range.1 ht)) ?_) hat
  obtain ⟨y, h1, h2, h3⟩ := drop_two (k := k) (t := 3) hz (by omega)
  have h5 := eq2_two h1 h2 h3
  have hlen : (q0 ++ List.replicate (k + 1) z).length = q0.length + k + 1 := by simp; omega
  have hN1 := N_le (q0 ++ List.replicate (k + 1) z) (t := 1) (by omega)
  have hN2 := N_le (q0 ++ List.replicate (k + 1) z) (t := 2) (by omega)
  have hN2' : N (q0 ++ List.replicate (k + 1) z) 2 =
    (pre ((q0 ++ List.replicate (k + 1) z).drop 2).reverse
      ((q0 ++ List.replicate (k + 1) z).take 2)).length := rfl
  have hc2 : ∀ {m : ℕ}, m ≤ q0.length + k + 1 - 5 →
      m.choose 2 < (q0.length + k + 1 - 2 - 2).choose 2 := by
    intro m hm
    refine (Nat.choose_le_choose 2 hm).trans_lt ?_
    obtain ⟨j, hj⟩ : ∃ j, q0.length + k + 1 = j + 5 := ⟨q0.length + k + 1 - 5, by omega⟩
    rw [hj, show j + 5 - 5 = j by omega, show j + 5 - 2 - 2 = j + 1 by omega,
      Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    change j.choose 2 < j + j.choose 2
    omega
  generalize q0 ++ List.replicate (k + 1) z = q at *
  rcases q with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, R⟩⟩⟩⟩
  · simp at h1
  · simp at h1
  · simp at h1
  · simp at h1
  simp only [List.drop_succ_cons, List.drop_zero, List.length_cons, List.take_succ_cons,
    List.take_zero] at h5 hN1 hN2 hN2' hlen
  have e2 : eq2 (a2 :: a3 :: R) = (if a3 = a2 then 1 else 0) + eq2 (a3 :: R) := by
    rw [eq2]; simp
  have e1 : eq2 (a1 :: a2 :: a3 :: R) = (if a2 = a1 then 1 else 0) + eq2 (a2 :: a3 :: R) := by
    rw [eq2]; simp
  by_cases h12 : a2 = a1
  · by_cases h23 : a3 = a2
    · refine ⟨2, mem_range.2 (by omega), ?_⟩
      subst h23
      subst h12
      have h6 := length_pre_refined a3 R.reverse [a0]
      have h7 : (a3 :: a3 :: R).reverse = R.reverse ++ [a3, a3] := by simp
      have h8 : R.reverse ++ [a3] = (a3 :: R).reverse := by simp
      rw [h7] at hN2'
      rw [h8, eq2_reverse] at h6
      rw [hN2']
      exact h6.trans_lt (hc2 (by omega))
    · refine ⟨2, mem_range.2 (by omega), hN2.trans_lt (hc2 ?_)⟩
      rw [e2, ite_eq_right h23]; omega
  · refine ⟨1, mem_range.2 (by omega), hN1.trans_lt ?_⟩
    have h9 : eq2 (a2 :: a3 :: R) ≤ 1 + eq2 (a3 :: R) := by rw [e2]; split_ifs <;> omega
    rw [Nat.choose_one_right, Nat.choose_one_right, e1, ite_eq_right h12]
    omega

end run

theorem exists_form {q : List ℕ} (hq : q ≠ []) : ∃ q0 k z,
    q = q0 ++ List.replicate (k + 1) z ∧ q0.getLast? ≠ some z := by
  obtain ⟨q0, k, h1, h2⟩ := exists_last_run q.dropLast (q.getLast hq)
  exact ⟨q0, k, _, by rw [← h1, List.dropLast_append_getLast hq], h2⟩

/-- Every nonempty word of length `n` has at most `a n` preimages. -/
theorem fert_le_a {q : List ℕ} (hq : q ≠ []) : fert q ≤ a q.length := by
  obtain ⟨q0, k, z, rfl, hz⟩ := exists_form hq
  refine (fert_le_B hz).trans ?_
  rw [List.length_append, List.length_replicate, ← Nat.add_assoc]
  exact B_le_a (by omega)

/-- The bound is never attained from length 12 on. -/
theorem fert_lt_a {q : List ℕ} (hq : 12 ≤ q.length) : fert q < a q.length := by
  obtain ⟨q0, k, z, rfl, hz⟩ := exists_form (q := q) (by rintro rfl; simp at hq)
  rw [List.length_append, List.length_replicate, ← Nat.add_assoc] at hq ⊢
  by_cases h4 : 4 ≤ q0.length
  · exact (fert_lt_B hz h4 (by omega)).trans_le (B_le_a (by omega))
  · exact (fert_le_B hz).trans_lt (B_small_lt (by omega) hq)

/-- An explicit list of preimages. -/
def fertL (q : List ℕ) : List (List ℕ) :=
  (List.range q.length).flatMap fun t =>
    (pre (q.drop t).reverse (q.take t)).filter fun w => phi w = q

theorem fertL_le (q : List ℕ) : (fertL q).dedup.length ≤ fert q := by
  rw [← List.card_toFinset]
  refine card_le_card fun w hw => ?_
  obtain ⟨t, -, h⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hw)
  have h1 : phiConsAba w = q := by
    rw [phiConsAba_eq_phi]; simpa using (List.mem_filter.1 h).2
  rw [mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨h1 ▸ (phiConsAba_perm w).symm, h1⟩

end Sock
