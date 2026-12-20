import Proofs.ConjAW_Local
import Proofs.ConjAW_Glue
import Proofs.ConjAW_Flood

namespace ConjAW

/-!
Route and pairing interface for arbitrary `A`, without per-letter path
tables. The directed one-step relation `arcW` and the walk predicate
`walkW` are the general forms of the `A = 5` definitions. The
`mateOf`/`freeOf` functions and the candidate permutation `pairSigma`
lift a link list to a pairing of `Fin w`; under the hypotheses bundled
in `PairingOfLinks`, `pairOfLinks` constructs such a pairing, and
`pairOfLinks_isPairing` proves those hypotheses for the left and right
link lists of every letter. The `corr` pairings agree with
`leftLinks`/`rightLinks` (`corrLeftLinks_eq`, `corrRightLinks_eq`).
The locality lemmas for `arcW`/`walkW` under `take`/`drop`, the
conditional endpoint lemma `run_touch_left`, the column bound
`walkW_mid_col_le`, and the conditional dictionary statement
`decList_dict_of` support the route-existence assembly in
`routeExistsW_of`, which combines the left, right, and through-walk
hypotheses into the three route conclusions.
-/

open Finset

/-- One directed arc from `u` to `v` in column `u.1`. -/
def arcW (ps : List specAW) (ms : List ℕ) (u v : ℕ × ℕ) : Bool :=
  match ps[u.1]?, ms[u.1]? with
  | some p, some m => (List.range 2).any fun r =>
      decide (u.2 < p.1) && m.testBit (2*u.2+r) && (v == (u.1+1,u.2+p.2.2-r))
  | _, _ => false

theorem arcW_eq {ps : List specAW} {ms : List ℕ} {f : ℕ → ℕ → Bool}
    (h : ∀ k p m, ps[k]? = some p → ms[k]? = some m → ∀ i < p.1, ∀ s < 2,
      m.testBit (2*i+s) = true → f k i = f (k+1) (i+p.2.2-s))
    {u v : ℕ × ℕ} (e : arcW ps ms u v = true) : f u.1 u.2 = f v.1 v.2 := by
  unfold arcW at e
  split at e
  · rename_i p m hp hm
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp e
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rw [he.2]
    exact h _ _ _ hp hm _ he.1.1 _ (List.mem_range.mp hr) he.1.2
  · contradiction

/-- A walk with intermediate points `ws`, ending at `v`. -/
def walkW (ps : List specAW) (ms : List ℕ) (v : ℕ × ℕ) :
    ℕ × ℕ → List (ℕ × ℕ) → Bool
  | u, [] => u == v
  | u, w::ws => (arcW ps ms u w || arcW ps ms w u) && walkW ps ms v w ws

theorem walkW_eq {ps : List specAW} {ms : List ℕ} {f : ℕ → ℕ → Bool}
    (h : ∀ k p m, ps[k]? = some p → ms[k]? = some m → ∀ i < p.1, ∀ s < 2,
      m.testBit (2*i+s) = true → f k i = f (k+1) (i+p.2.2-s))
    {u v : ℕ × ℕ} {ws : List (ℕ × ℕ)}
    (e : walkW ps ms v u ws = true) : f u.1 u.2 = f v.1 v.2 := by
  induction ws generalizing u with
  | nil => simp [walkW] at e; rw [e]
  | cons w ws ih =>
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at e
    refine Eq.trans ?_ (ih e.2)
    exact e.1.elim (arcW_eq h) (fun a => (arcW_eq h a).symm)

theorem walkW_append {ps : List specAW} {ms : List ℕ} {u v w : ℕ × ℕ} {ws₁ ws₂ : List (ℕ × ℕ)}
    (h₁ : walkW ps ms w u ws₁ = true) (h₂ : walkW ps ms v w ws₂ = true) :
    walkW ps ms v u (ws₁ ++ ws₂) = true := by
  induction ws₁ generalizing u with
  | nil =>
    simp only [walkW, List.nil_append] at h₁ ⊢
    rw [beq_iff_eq] at h₁
    subst h₁
    exact h₂
  | cons a ws₁ ih =>
    simp only [List.cons_append]
    simp only [walkW, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2⟩

theorem walkW_mid {ps : List specAW} {ms : List ℕ} {u v : ℕ × ℕ} {ws : List (ℕ × ℕ)}
    (h : walkW ps ms v u ws = true) :
    ∀ t ∈ ws, ∃ ws₁ ws₂, ws = ws₁ ++ ws₂ ∧ walkW ps ms t u ws₁ = true ∧ walkW ps ms v t ws₂ = true := by
  induction ws generalizing u with
  | nil =>
    simp only [walkW, beq_iff_eq] at h
    intro t ht
    simp at ht
  | cons a ws ih =>
    simp only [walkW, Bool.and_eq_true] at h
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · refine ⟨[t], ws, rfl, ?_, h.2⟩
      simp only [walkW, Bool.and_eq_true, beq_self_eq_true]
      exact ⟨h.1, trivial⟩
    · obtain ⟨ws₁, ws₂, hws, h₁, h₂⟩ := ih h.2 t ht
      refine ⟨a :: ws₁, ws₂, ?_, ?_, h₂⟩
      · simp only [List.cons_append, hws]
      · simp only [walkW, Bool.and_eq_true]
        exact ⟨h.1, h₁⟩

theorem arcW_col_succ {ps : List specAW} {ms : List ℕ} {a b : ℕ × ℕ} (h : arcW ps ms a b = true) :
    b.1 = a.1 + 1 ∧ a.1 < ms.length := by
  unfold arcW at h
  split at h
  · rename_i p m hp hm
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨-, hb⟩ := he
    constructor
    · have hfst := congrArg Prod.fst hb
      simpa using hfst
    · have hlen := (List.getElem?_eq_some_iff.mp hm).1
      omega
  · contradiction

theorem walkW_col_step {ps : List specAW} {ms : List ℕ} {v a : ℕ × ℕ} {ws : List (ℕ × ℕ)}
    (h : walkW ps ms v a ws = true) :
    (a = v ∧ ws = []) ∨ (∃ b ws', ws = b :: ws' ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) := by
  cases ws with
  | nil =>
    left
    simp only [walkW, beq_iff_eq] at h
    exact ⟨h, rfl⟩
  | cons b ws' =>
    right
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨b, ws', rfl, ?_⟩
    rcases h.1 with h1 | h1
    · left; exact (arcW_col_succ h1).1
    · right
      have hstep := (arcW_col_succ h1).1
      omega

/-- Partner of point `i` in `links`: the other endpoint of a link covering
`i`, or `i` itself if no link covers `i` (in particular at a free point). -/
def mateOf (links : Links) (i : ℕ) : ℕ :=
  (links.find? fun e => e.1 = i || e.2 = i).elim i
    (fun e => if e.1 = i then e.2 else e.1)

/-- Free point: the least point in `List.range w` occurring in no link
(default `0` if there is none). -/
def freeOf (links : Links) (w : ℕ) : ℕ :=
  ((List.range w).filter fun i =>
    links.all fun e => !(e.1 = i || e.2 = i))[0]?.getD 0

/-- Candidate pairing permutation on `Fin w` defined from `mateOf`,
truncated at `w - 1` to stay total. -/
def pairSigma (links : Links) (w : ℕ) : Fin w → Fin w :=
  fun i => ⟨min (mateOf links i.val) (w - 1), by
    have hi := i.isLt
    have h1 : w - 1 < w := by omega
    have h2 := Nat.min_le_right (mateOf links i.val) (w - 1)
    omega⟩

theorem mateOf_cons_new {p : Links} {u v t : ℕ} (h1 : t ≠ u) (h2 : t ≠ v) :
    mateOf ((u, v) :: p) t = mateOf p t := by
  unfold mateOf
  rw [List.find?_cons]
  have hf : (decide (u = t) || decide (v = t)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun hh => h1 hh.symm, fun hh => h2 hh.symm⟩
  rw [hf]

theorem mateOf_cons_left {p : Links} {u v t : ℕ} (h : t = u) :
    mateOf ((u, v) :: p) t = v := by
  unfold mateOf
  rw [List.find?_cons]
  have hf : (decide (u = t) || decide (v = t)) = true := by simp [h]
  rw [hf]
  simp [h]

theorem mateOf_cons_right {p : Links} {u v t : ℕ} (h : t = v) (hne : t ≠ u) :
    mateOf ((u, v) :: p) t = u := by
  unfold mateOf
  rw [List.find?_cons]
  have hf : (decide (u = t) || decide (v = t)) = true := by simp [h]
  rw [hf]
  simp [Ne.symm hne]

theorem mateOf_of_forall_ne {p : Links} {t : ℕ}
    (h : ∀ u v : ℕ, (u, v) ∈ p → t ≠ u ∧ t ≠ v) :
    mateOf p t = t := by
  unfold mateOf
  have hnone : (p.find? fun e => e.1 = t || e.2 = t) = none := by
    rw [List.find?_eq_none]
    intro e he
    cases e with
    | mk u v =>
      have hh := h u v he
      exact fun hh' => by
        rw [Bool.or_eq_true] at hh'
        rcases hh' with hh1 | hh2
        · rw [decide_eq_true_eq] at hh1; exact hh.1 hh1.symm
        · rw [decide_eq_true_eq] at hh2; exact hh.2 hh2.symm
  rw [hnone]
  rfl

theorem mateOf_map_succ {p : Links} {t : ℕ} (ht : 1 ≤ t) :
    mateOf (p.map fun (u, v) => (u + 1, v + 1)) t = mateOf p (t - 1) + 1 := by
  induction p with
  | nil => simp [mateOf]; omega
  | cons e es ih =>
    cases e with
    | mk u v =>
      simp only [List.map_cons]
      by_cases ht1 : t = u + 1
      · rw [mateOf_cons_left ht1]
        have hmate : mateOf ((u, v) :: es) (t - 1) = v := mateOf_cons_left (by omega)
        rw [hmate]
      · by_cases ht2 : t = v + 1
        · rw [mateOf_cons_right ht2 ht1]
          have hmate : mateOf ((u, v) :: es) (t - 1) = u :=
            mateOf_cons_right (by omega) (by omega)
          rw [hmate]
        · rw [mateOf_cons_new ht1 ht2, ih]
          congr 1
          exact (mateOf_cons_new (by omega) (by omega)).symm

theorem mateOf_eq_self_of_count_zero {p : Links} {t : ℕ}
    (h : (p.map fun e => [e.1, e.2]).flatten.count t = 0) :
    mateOf p t = t := by
  apply mateOf_of_forall_ne
  intro u v huv
  have hmem : t ∉ (p.map fun e => [e.1, e.2]).flatten := by
    rwa [List.count_eq_zero] at h
  rw [flatten_mem_iff] at hmem
  push Not at hmem
  exact hmem u v huv

theorem mem_free_filter_iff {p : Links} {w t : ℕ} :
    t ∈ (List.range w).filter (fun i => p.all fun e => !(e.1 = i || e.2 = i))
      ↔ t < w ∧ (p.map fun e => [e.1, e.2]).flatten.count t = 0 := by
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨ht, hall⟩
    refine ⟨ht, ?_⟩
    rw [List.count_eq_zero, flatten_mem_iff]
    push Not
    intro u v huv
    have h1 := (List.all_eq_true.mp hall) (u, v) huv
    have hfalse : (decide (u = t) || decide (v = t)) = false := by
      by_contra hc
      have : (decide (u = t) || decide (v = t)) = true := by
        cases hbe : (decide (u = t) || decide (v = t)) <;> simp_all
      rw [this] at h1
      simp at h1
    rw [Bool.or_eq_false_iff] at hfalse
    exact ⟨fun hh => by
      have := hfalse.1
      rw [decide_eq_false_iff_not] at this
      exact this hh.symm, fun hh => by
      have := hfalse.2
      rw [decide_eq_false_iff_not] at this
      exact this hh.symm⟩
  · rintro ⟨ht, hcount⟩
    refine ⟨ht, ?_⟩
    rw [List.all_eq_true]
    intro e he
    rw [List.count_eq_zero, flatten_mem_iff] at hcount
    push Not at hcount
    cases e with
    | mk u v =>
      have h1 := hcount u v he
      have hf1 : decide (u = t) = false := by simp only [decide_eq_false_iff_not]; exact fun hh => h1.1 hh.symm
      have hf2 : decide (v = t) = false := by simp only [decide_eq_false_iff_not]; exact fun hh => h1.2 hh.symm
      simp [hf1, hf2]

theorem mateOf_le_of_bound {p : Links} {t B : ℕ}
    (hB : ∀ u v : ℕ, (u, v) ∈ p → u ≤ B ∧ v ≤ B) (ht : t ≤ B) :
    mateOf p t ≤ B := by
  unfold mateOf
  by_cases hf : (p.find? fun e => e.1 = t || e.2 = t) = none
  · rw [hf]; exact ht
  · obtain ⟨e, he⟩ : ∃ e, (p.find? fun e => e.1 = t || e.2 = t) = some e := by
      cases hcase : (p.find? fun e => e.1 = t || e.2 = t) with
      | none => exact absurd hcase hf
      | some e => exact ⟨e, rfl⟩
    rw [he]
    have he_mem : e ∈ p := List.mem_of_find?_eq_some he
    cases e with
    | mk u v =>
      have hb := hB u v he_mem
      have hval : (some (u, v)).elim t (fun e => if e.1 = t then e.2 else e.1) = if u = t then v else u := rfl
      rw [hval]
      split <;> omega

theorem shift_key {A : ℕ} (x : Bits) (i : ℕ)
    (ih : ∀ t ≤ 2 * i,
      mateOf (stage A x i).2 (mateOf (stage A x i).2 t) = t ∧
      (mateOf (stage A x i).2 t = t ↔ t = (stage A x i).1))
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * i + 1) (htF : t ≠ (stage A x i).1 + 1) :
    let S := (stage A x i).2.map fun (u, v) => (u + 1, v + 1)
    mateOf S (mateOf S t) = t ∧ mateOf S t ≠ t ∧ mateOf S t ≠ (stage A x i).1 + 1 ∧
      mateOf S t ≤ 2 * i + 1 ∧ 1 ≤ mateOf S t := by
  intro S
  obtain ⟨hf, hb⟩ := stage_bound x i
  have hs_le : t - 1 ≤ 2 * i := by omega
  obtain ⟨hinv, hfix⟩ := ih (t - 1) hs_le
  have hm_eq : mateOf S t = mateOf (stage A x i).2 (t - 1) + 1 := mateOf_map_succ ht1
  have hs_ne : t - 1 ≠ (stage A x i).1 := fun hh => htF (by omega)
  have hm_ne : mateOf (stage A x i).2 (t - 1) ≠ t - 1 := fun hh => hs_ne (hfix.mp hh)
  have hm_le : mateOf (stage A x i).2 (t - 1) ≤ 2 * i := mateOf_le_of_bound hb hs_le
  have hFfix : mateOf (stage A x i).2 (stage A x i).1 = (stage A x i).1 :=
    (ih _ hf).2.mpr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm_eq, mateOf_map_succ (by omega : 1 ≤ mateOf (stage A x i).2 (t - 1) + 1)]
    have hsub : mateOf (stage A x i).2 (t - 1) + 1 - 1 = mateOf (stage A x i).2 (t - 1) := by omega
    rw [hsub, hinv]
    omega
  · omega
  · intro hh
    rw [hm_eq] at hh
    have hmeq : mateOf (stage A x i).2 (t - 1) = (stage A x i).1 := by omega
    rw [hmeq, hFfix] at hinv
    exact hs_ne hinv.symm
  · omega
  · omega

theorem stage_mateOf_succ_true {A : ℕ} (x : Bits) (i : ℕ)
    (ih : ∀ t ≤ 2 * i,
      mateOf (stage A x i).2 (mateOf (stage A x i).2 t) = t ∧
      (mateOf (stage A x i).2 t = t ↔ t = (stage A x i).1))
    (hc : x[2 * i + A % 2]?.getD false = true) :
    ∀ t ≤ 2 * (i + 1),
      mateOf (( (stage A x i).1 + 1, 2 * (i + 1)) ::
        (stage A x i).2.map fun (u, v) => (u + 1, v + 1))
          (mateOf (( (stage A x i).1 + 1, 2 * (i + 1)) ::
            (stage A x i).2.map fun (u, v) => (u + 1, v + 1)) t) = t ∧
      (mateOf (( (stage A x i).1 + 1, 2 * (i + 1)) ::
          (stage A x i).2.map fun (u, v) => (u + 1, v + 1)) t = t ↔
        t = (if x[2 * i + A % 2]?.getD false then 0 else 2 * (i + 1))) := by
  intro t ht
  obtain ⟨hf, hb⟩ := stage_bound x i
  set F := (stage A x i).1 with hFdef
  set S := (stage A x i).2.map fun (u, v) => (u + 1, v + 1) with hSdef
  have hshift0 : mateOf S 0 = 0 := by
    apply mateOf_of_forall_ne
    intro u v huv
    obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp huv
    simp only [Prod.mk.injEq] at heq
    omega
  by_cases ht0 : t = 0
  · subst ht0
    have hm1 : mateOf ((F + 1, 2 * (i + 1)) :: S) 0 = 0 := by
      rw [mateOf_cons_new (by omega) (by omega)]
      exact hshift0
    have hm2 : mateOf ((F + 1, 2 * (i + 1)) :: S) (2 * (i + 1)) = F + 1 :=
      mateOf_cons_right rfl (by omega)
    refine ⟨by rw [hm1, hm1], ?_⟩
    rw [if_pos hc]
    simp [hm1]
  · by_cases htF : t = F + 1
    · subst htF
      have hm1 : mateOf ((F + 1, 2 * (i + 1)) :: S) (F + 1) = 2 * (i + 1) := mateOf_cons_left rfl
      have hm2 : mateOf ((F + 1, 2 * (i + 1)) :: S) (2 * (i + 1)) = F + 1 :=
        mateOf_cons_right rfl (by intro hh; omega)
      refine ⟨by rw [hm1, hm2], ?_⟩
      rw [if_pos hc]
      have hneTop : 2 * (i + 1) ≠ F + 1 := by omega
      simp [hm1, hneTop]
    · by_cases htTop : t = 2 * (i + 1)
      · subst htTop
        have hm1 : mateOf ((F + 1, 2 * (i + 1)) :: S) (2 * (i + 1)) = F + 1 :=
          mateOf_cons_right rfl (by intro hh; omega)
        have hm2 : mateOf ((F + 1, 2 * (i + 1)) :: S) (F + 1) = 2 * (i + 1) :=
          mateOf_cons_left rfl
        refine ⟨by rw [hm1, hm2], ?_⟩
        rw [if_pos hc]
        have hneTop : 2 * (i + 1) ≠ F + 1 := by omega
        simp [hm1, hneTop, Ne.symm hneTop]
      · have ht1 : 1 ≤ t := by omega
        have ht2 : t ≤ 2 * i + 1 := by omega
        obtain ⟨hinvS, hneS, hneFS, hleS, hgeS⟩ := shift_key x i ih ht1 ht2 htF
        have hm1 : mateOf ((F + 1, 2 * (i + 1)) :: S) t = mateOf S t :=
          mateOf_cons_new htF (fun hh => by omega)
        have hm2 : mateOf ((F + 1, 2 * (i + 1)) :: S) (mateOf S t) = mateOf S (mateOf S t) :=
          mateOf_cons_new hneFS (fun hh => absurd (hh ▸ hleS) (by omega))
        refine ⟨by rw [hm1, hm2, hinvS], ?_⟩
        rw [if_pos hc, hm1]
        exact ⟨fun hh => absurd hh hneS, fun hh => absurd hh ht0⟩

theorem stage_mateOf {A : ℕ} (x : Bits) : ∀ i : ℕ, ∀ t ≤ 2 * i,
    mateOf (stage A x i).2 (mateOf (stage A x i).2 t) = t ∧
    (mateOf (stage A x i).2 t = t ↔ t = (stage A x i).1) := by
  intro i
  induction i with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [stage, mateOf]
  | succ i ih =>
    intro t ht
    obtain ⟨hf, hb⟩ := stage_bound x i
    set F := (stage A x i).1 with hFdef
    have hstep : stage A x (i + 1) =
        (if x[2 * i + A % 2]?.getD false then 0 else 2 * (i + 1),
         (F + 1, if x[2 * i + A % 2]?.getD false then 2 * (i + 1) else 0) ::
          (stage A x i).2.map fun (u, v) => (u + 1, v + 1)) := rfl
    rw [hstep]
    by_cases hc : x[2 * i + A % 2]?.getD false = true
    · rw [if_pos hc, if_pos hc]
      have h := stage_mateOf_succ_true x i ih hc t ht
      rwa [if_pos hc] at h
    · rw [if_neg (by simpa using hc), if_neg (by simpa using hc)]
      set S := (stage A x i).2.map fun (u, v) => (u + 1, v + 1) with hSdef
      have hshift0 : mateOf S 0 = 0 := by
        apply mateOf_of_forall_ne
        intro u v huv
        obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp huv
        simp only [Prod.mk.injEq] at heq
        omega
      by_cases htTop : t = 2 * (i + 1)
      · subst htTop
        have hm1 : mateOf ((F + 1, 0) :: S) (2 * (i + 1)) = 2 * (i + 1) := by
          rw [mateOf_cons_new (by omega) (by omega)]
          apply mateOf_eq_self_of_count_zero
          · have htop : 2 * (i + 1) = 2 * i + 2 := by omega
            rw [count_shift_flatten (p := (stage A x i).2)]
            have hge : ¬ (2 * (i + 1) = 0) := by omega
            rw [if_neg hge]
            rw [List.count_eq_zero, flatten_mem_iff]
            push Not
            intro a b hab
            have hbb := hb a b hab
            omega
        refine ⟨by rw [hm1, hm1], ?_⟩
        simp [hm1]
      · by_cases htF1 : t = F + 1
        · subst htF1
          have hm1 : mateOf ((F + 1, 0) :: S) (F + 1) = 0 := mateOf_cons_left rfl
          have hm2 : mateOf ((F + 1, 0) :: S) 0 = F + 1 := mateOf_cons_right rfl (by omega)
          refine ⟨by rw [hm1, hm2], ?_⟩
          have hneTop : 2 * (i + 1) ≠ F + 1 := by omega
          simp [hm1, hneTop, Ne.symm hneTop]
        · by_cases ht0 : t = 0
          · subst ht0
            have hm1 : mateOf ((F + 1, 0) :: S) 0 = F + 1 := mateOf_cons_right rfl (by omega)
            have hm2 : mateOf ((F + 1, 0) :: S) (F + 1) = 0 := mateOf_cons_left rfl
            refine ⟨by rw [hm1, hm2], ?_⟩
            have hneTop : 2 * (i + 1) ≠ F + 1 := by omega
            simp [hm1, hneTop, Ne.symm hneTop]
          · have ht1 : 1 ≤ t := by omega
            have ht2 : t ≤ 2 * i + 1 := by omega
            obtain ⟨hinvS, hneS, hneFS, hleS, hgeS⟩ := shift_key x i ih ht1 ht2 htF1
            have hm1 : mateOf ((F + 1, 0) :: S) t = mateOf S t :=
              mateOf_cons_new htF1 (fun hh => by omega)
            have hm2 : mateOf ((F + 1, 0) :: S) (mateOf S t) = mateOf S (mateOf S t) :=
              mateOf_cons_new hneFS (fun hh => by
                rw [hSdef] at hh
                have hge := hgeS
                omega)
            refine ⟨by rw [hm1, hm2, hinvS], ?_⟩
            rw [hm1]
            exact ⟨fun hh => absurd hh hneS, fun hh => absurd hh htTop⟩

/-- The free filter of a `stage` chain is the singleton list containing
its free point. -/
theorem stage_free_filter {A : ℕ} (x : Bits) (i : ℕ) :
    ((List.range (2 * i + 1)).filter fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))
      = [(stage A x i).1] := by
  obtain ⟨hf, hb⟩ := stage_bound (A := A) x i
  have hmemF : (stage A x i).1 ∈ (List.range (2 * i + 1)).filter (fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j)) := by
    rw [mem_free_filter_iff]
    exact ⟨by omega, by
      have hc0 := stage_count_family (A := A) x i (t := (stage A x i).1) hf
      rwa [if_pos rfl] at hc0⟩
  have hnodup : ((List.range (2 * i + 1)).filter (fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hle : ∀ t : ℕ, ((List.range (2 * i + 1)).filter (fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))).count t ≤ 1 :=
    fun t => (List.nodup_iff_count_le_one.mp hnodup) t
  have hperm : (((List.range (2 * i + 1)).filter fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))).Perm [(stage A x i).1] := by
    apply List.Subperm.antisymm
    · rw [List.subperm_iff_count]
      intro t
      rw [List.count_singleton]
      by_cases hmem : t ∈ (List.range (2 * i + 1)).filter (fun j =>
        (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))
      · rw [mem_free_filter_iff] at hmem
        obtain ⟨htlt, hcount0⟩ := hmem
        have hc := stage_count_family (A := A) x i (t := t) (by omega)
        rw [hcount0] at hc
        have htf : t = (stage A x i).1 := by
          by_contra hne
          rw [if_neg hne] at hc
          omega
        rw [htf]
        have h1 := hle (stage A x i).1
        have hbe : ((stage A x i).1 == (stage A x i).1) = true := by simp
        rw [if_pos hbe]
        exact h1
      · by_cases ht1 : t = (stage A x i).1
        · subst ht1
          exact absurd hmemF hmem
        · rw [List.count_eq_zero.mpr hmem]
          have hbe : ((stage A x i).1 == t) = false := by
            rw [beq_eq_false_iff_ne]
            exact fun hh => ht1 hh.symm
          rw [if_neg (by simp [hbe])]
    · rw [List.subperm_iff_count]
      intro t
      rw [List.count_singleton]
      by_cases ht1 : t = (stage A x i).1
      · subst ht1
        have hbe : ((stage A x i).1 == (stage A x i).1) = true := by simp
        rw [if_pos hbe]
        have hpos : 0 < ((List.range (2 * i + 1)).filter (fun j =>
          (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))).count (stage A x i).1 :=
          List.count_pos_iff.mpr hmemF
        omega
      · have hbe : ((stage A x i).1 == t) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun hh => ht1 hh.symm
        rw [if_neg (by simp [hbe])]
        exact Nat.zero_le _
  have hlen : (((List.range (2 * i + 1)).filter fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j))).length = 1 := by
    have h := hperm.length_eq
    rw [List.length_singleton] at h
    exact h
  obtain ⟨y, hy⟩ : ∃ y, (List.range (2 * i + 1)).filter (fun j =>
      (stage A x i).2.all fun e => !(e.1 = j || e.2 = j)) = [y] := by
    have hne : (List.range (2 * i + 1)).filter (fun j =>
        (stage A x i).2.all fun e => !(e.1 = j || e.2 = j)) ≠ [] := by
      intro hh
      rw [hh] at hmemF
      simp at hmemF
    obtain ⟨y, ys, hcons⟩ : ∃ y ys, (List.range (2 * i + 1)).filter (fun j =>
        (stage A x i).2.all fun e => !(e.1 = j || e.2 = j)) = y :: ys := by
      cases hlist : (List.range (2 * i + 1)).filter (fun j =>
          (stage A x i).2.all fun e => !(e.1 = j || e.2 = j)) with
      | nil => exact absurd hlist hne
      | cons y ys => exact ⟨y, ys, rfl⟩
    refine ⟨y, ?_⟩
    rw [hcons] at hlen
    have hys : ys = [] := by
      simp only [List.length_cons] at hlen
      cases ys with
      | nil => rfl
      | cons z zs => simp at hlen
    rw [hcons, hys]
  rw [hy] at hmemF
  simp only [List.mem_singleton] at hmemF
  rw [hy, hmemF]

theorem stage_freeOf {A : ℕ} (x : Bits) (i : ℕ) :
    freeOf (stage A x i).2 (2 * i + 1) = (stage A x i).1 := by
  unfold freeOf
  rw [stage_free_filter]
  simp

theorem count_loop_ge_two {p : Links} {t : ℕ} (h : (t, t) ∈ p) :
    2 ≤ (p.map fun e => [e.1, e.2]).flatten.count t := by
  induction p with
  | nil => simp at h
  | cons e es ih =>
    cases e with
    | mk a b =>
      simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_cons]
      by_cases heq : (a, b) = (t, t)
      · have h1 : a = t := congrArg Prod.fst heq
        have h2 : b = t := congrArg Prod.snd heq
        rw [h1, h2]
        simp only [beq_self_eq_true, ↓reduceIte]
        have htail : 0 ≤ (es.map fun e => [e.1, e.2]).flatten.count t := Nat.zero_le _
        omega
      · have hmem : (t, t) ∈ es := by
          have hh : (t = a ∧ t = b) ∨ (t, t) ∈ es := by
            simpa using h
          rcases hh with ⟨rfl, rfl⟩ | hh
          · exact absurd rfl heq
          · exact hh
        have ih2 := ih hmem
        by_cases h1 : a = t <;> by_cases h2 : b = t <;> simp [h1, h2] <;> omega

/-- When every count is at most `1`, `mateOf p t = t` if and only if the
count of `t` is `0`. -/

theorem mateOf_eq_self_iff_count_zero {p : Links} {t : ℕ}
    (hcount_le : ∀ s : ℕ, (p.map fun e => [e.1, e.2]).flatten.count s ≤ 1) :
    mateOf p t = t ↔ (p.map fun e => [e.1, e.2]).flatten.count t = 0 := by
  constructor
  · intro hm
    by_contra hne
    rw [List.count_eq_zero, flatten_mem_iff] at hne
    push Not at hne
    obtain ⟨u, v, huv, hteq⟩ := hne
    have hfind_some : ∃ e, (p.find? fun e => e.1 = t || e.2 = t) = some e := by
      cases hcase : (p.find? fun e => e.1 = t || e.2 = t) with
      | none =>
        exfalso
        have hall := (List.find?_eq_none).mp hcase (u, v) huv
        rcases hteq with rfl | rfl <;> simp at hall
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hfind_some
    have he_mem : e ∈ p := List.mem_of_find?_eq_some he
    have hmate : mateOf p t = if e.1 = t then e.2 else e.1 := by
      unfold mateOf
      rw [he]
      rfl
    have hhit : e.1 = t ∨ e.2 = t := by
      have hpred := List.find?_some he
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hpred
      rcases hpred with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    cases e with
    | mk a b =>
      simp only at hmate hhit he_mem
      rcases hhit with h1 | h2
      · rw [if_pos h1] at hmate
        have hba : b = a := by
          by_contra hneba
          have hcc := hcount_le t
          have hpos1 : 0 < (p.map fun e => [e.1, e.2]).flatten.count t :=
            List.count_pos_iff.mpr (by
              rw [flatten_mem_iff]
              exact ⟨a, b, he_mem, Or.inl h1.symm⟩)
          have hpos2 : 0 < (p.map fun e => [e.1, e.2]).flatten.count b :=
            List.count_pos_iff.mpr (by
              rw [flatten_mem_iff]
              exact ⟨a, b, he_mem, Or.inr rfl⟩)
          have hccb := hcount_le b
          have hat : a = t := h1
          have hbt : b = t := by omega
          have hloopmem : (t, t) ∈ p := by
            rw [hat, hbt] at he_mem
            exact he_mem
          have hge2 := count_loop_ge_two hloopmem
          omega
        have hloopmem : (t, t) ∈ p := by
          have : (a, b) = (t, t) := by
            have e1 : a = t := h1
            have e2 : b = t := by rw [hba, h1]
            rw [e1, e2]
          rw [this] at he_mem
          exact he_mem
        have hge2 := count_loop_ge_two hloopmem
        have hcc := hcount_le t
        omega
      · have hne1 : ¬ (a = t) := by
          intro ha
          have hloopmem : (t, t) ∈ p := by
            rw [ha, h2] at he_mem
            exact he_mem
          have hge2 := count_loop_ge_two hloopmem
          have hcc := hcount_le t
          omega
        rw [if_neg hne1] at hmate
        have hab2 : a = b := by
          by_contra hneab
          have hcc := hcount_le t
          have hpos1 : 0 < (p.map fun e => [e.1, e.2]).flatten.count t :=
            List.count_pos_iff.mpr (by
              rw [flatten_mem_iff]
              exact ⟨a, b, he_mem, Or.inr h2.symm⟩)
          have hpos2 : 0 < (p.map fun e => [e.1, e.2]).flatten.count a :=
            List.count_pos_iff.mpr (by
              rw [flatten_mem_iff]
              exact ⟨a, b, he_mem, Or.inl rfl⟩)
          have hcca := hcount_le a
          have hbt : b = t := h2
          have hat : a = t := by omega
          have hloopmem : (t, t) ∈ p := by
            rw [hat, hbt] at he_mem
            exact he_mem
          have hge2 := count_loop_ge_two hloopmem
          omega
        have hloopmem : (t, t) ∈ p := by
          have : (a, b) = (t, t) := by
            have e2 : b = t := h2
            have e1 : a = t := by rw [hab2, h2]
            rw [e1, e2]
          rw [this] at he_mem
          exact he_mem
        have hge2 := count_loop_ge_two hloopmem
        have hcc := hcount_le t
        omega
  · intro hcount
    exact mateOf_eq_self_of_count_zero hcount

/-- Under the bound `mateOf links i < w`, the truncation in `pairSigma`
is inactive. -/
theorem pairSigma_val_of_bnd {links : Links} {w : ℕ}
    (hbnd : ∀ i < w, mateOf links i < w) (i : Fin w) :
    (pairSigma links w i).val = mateOf links i.val := by
  unfold pairSigma
  have hi : i.val < w := i.isLt
  have hb : mateOf links i.val < w := hbnd i.val hi
  simp only []
  omega

/-- Edge endpoints are partners: a count bound of `1` excludes two
distinct edges at the same endpoint. -/
theorem mateOf_of_mem_edge {links : Links} {u v : ℕ}
    (hcount_le : ∀ s : ℕ, (links.map fun e => [e.1, e.2]).flatten.count s ≤ 1)
    (huv : (u, v) ∈ links) (hne : u ≠ v) :
    mateOf links u = v := by
  induction links with
  | nil => simp at huv
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    simp only [List.mem_cons] at huv
    have hcount_es : ∀ s : ℕ, (es.map fun e => [e.1, e.2]).flatten.count s ≤ 1 := by
      intro s
      have h1 := hcount_le s
      simp only [List.map_cons, List.flatten_cons, List.count_append] at h1
      omega
    by_cases hhead : (u, v) = (x, y)
    · have hx : u = x := congrArg Prod.fst hhead
      have hy : v = y := congrArg Prod.snd hhead
      subst hx
      subst hy
      exact mateOf_cons_left rfl
    · have huv_es : (u, v) ∈ es := by
        rcases huv with hh | hh
        · exact absurd hh hhead
        · exact hh
      have hmate_es : mateOf es u = v := ih hcount_es huv_es
      have hdecomp : ∀ t : ℕ,
          (((x, y) :: es).map fun e => [e.1, e.2]).flatten.count t
            = ([x, y] : List ℕ).count t
              + (es.map fun e => [e.1, e.2]).flatten.count t := by
        intro t
        simp only [List.map_cons, List.flatten_cons, List.count_append]
      by_cases hu1 : u = x
      · have hmate : mateOf ((x, y) :: es) u = y :=
          mateOf_cons_left hu1
        rw [hmate]
        by_contra hne2
        have hyv : y ≠ v := hne2
        have hcc := hcount_le u
        rw [hdecomp u] at hcc
        have hheadcount : ([x, y] : List ℕ).count u ≥ 1 := by
          have hpos : 0 < ([x, y] : List ℕ).count u :=
            List.count_pos_iff.mpr (by
              rw [hu1]
              simp)
          omega
        have hpos_tail : 0 < (es.map fun e => [e.1, e.2]).flatten.count u :=
          List.count_pos_iff.mpr (by
            rw [flatten_mem_iff]
            exact ⟨u, v, huv_es, Or.inl rfl⟩)
        omega
      · by_cases hu2 : u = y
        · have hmate : mateOf ((x, y) :: es) u = x :=
            mateOf_cons_right hu2 (by omega)
          rw [hmate]
          by_contra hne2
          have hcc := hcount_le u
          rw [hdecomp u] at hcc
          have hheadcount : ([x, y] : List ℕ).count u ≥ 1 := by
            have hpos : 0 < ([x, y] : List ℕ).count u :=
              List.count_pos_iff.mpr (by
                rw [hu2]
                simp)
            omega
          have hpos_tail : 0 < (es.map fun e => [e.1, e.2]).flatten.count u :=
            List.count_pos_iff.mpr (by
              rw [flatten_mem_iff]
              exact ⟨u, v, huv_es, Or.inl rfl⟩)
          omega
        · rw [mateOf_cons_new hu1 hu2]
          exact hmate_es

theorem mateOf_mem_edge {links : Links} {t : ℕ}
    (hcount_le : ∀ s : ℕ, (links.map fun e => [e.1, e.2]).flatten.count s ≤ 1)
    (h : mateOf links t ≠ t) :
    ∃ u v : ℕ, (u, v) ∈ links ∧ ((u = t ∧ v = mateOf links t) ∨ (v = t ∧ u = mateOf links t)) := by
  by_cases hfind : ∃ e, (links.find? fun e => e.1 = t || e.2 = t) = some e
  · obtain ⟨e, he⟩ := hfind
    have hem : e ∈ links := List.mem_of_find?_eq_some he
    have hmate : mateOf links t = if e.1 = t then e.2 else e.1 := by
      unfold mateOf; rw [he]; rfl
    have hhit : e.1 = t ∨ e.2 = t := by
      have hpred := List.find?_some he
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hpred
      rcases hpred with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    cases e with
    | mk u₁ v₁ =>
      simp only at hmate hhit hem
      refine ⟨u₁, v₁, hem, ?_⟩
      rcases hhit with h1 | h1
      · rw [if_pos h1] at hmate
        exact Or.inl ⟨h1, hmate.symm⟩
      · have hne1 : ¬ (u₁ = t) := by
          intro hh
          have hloopmem : (t, t) ∈ links := by
            rw [hh, h1] at hem; exact hem
          have hge := count_loop_ge_two hloopmem
          have hcc := hcount_le t
          omega
        rw [if_neg hne1] at hmate
        exact Or.inr ⟨h1, hmate.symm⟩
  · exfalso
    have hnone : (links.find? fun e => e.1 = t || e.2 = t) = none := by
      cases hcase : (links.find? fun e => e.1 = t || e.2 = t) with
      | none => rfl
      | some e => exact absurd ⟨e, hcase⟩ hfind
    have hmeq : mateOf links t = t := by unfold mateOf; rw [hnone]; rfl
    exact h hmeq

/-- Bundled hypotheses for `pairOfLinks`: `mateOf` is an involution with
a unique fixed point (the free point), and respects the bound `w`. -/
structure PairingOfLinks (links : Links) (w : ℕ) : Prop where
  hinv : ∀ i < w, mateOf links (mateOf links i) = i
  hfixed : ∀ i < w, (mateOf links i = i ↔ i = freeOf links w)
  hbnd : ∀ i < w, mateOf links i < w

/-- Construct a `Pairing` from a `PairingOfLinks`; here the permutation is
`pairSigma` and the remaining fields follow from the bundled hypotheses. -/
noncomputable def pairOfLinks (links : Links) (w : ℕ) (hw : 0 < w)
    (h : PairingOfLinks links w) : Pairing w := by
  classical
  refine {
    σ := pairSigma links w
    free := ⟨freeOf links w, ?_⟩
    hσinv := ?_
    hfixed := ?_
    hfree := ?_ }
  · -- freeOf < w: freeOf is the first filtered value or 0, using hfixed
    -- and w >= 1
    have hmem : freeOf links w ∈ (List.range w).filter (fun i =>
        links.all fun e => !(e.1 = i || e.2 = i)) ∨ freeOf links w = 0 := by
      by_cases hc : ((List.range w).filter (fun i =>
          links.all fun e => !(e.1 = i || e.2 = i)))[0]? = none
      · right
        unfold freeOf
        rw [hc]
        rfl
      · left
        unfold freeOf
        have hlen : 0 < ((List.range w).filter (fun i =>
            links.all fun e => !(e.1 = i || e.2 = i))).length := by
          by_contra hcon
          push_neg at hcon
          have hnone : ((List.range w).filter (fun i =>
              links.all fun e => !(e.1 = i || e.2 = i)))[0]? = none := by
            rw [List.getElem?_eq_none_iff]
            omega
          exact hc hnone
        rw [List.getElem?_eq_getElem hlen]
        exact List.getElem_mem _
    rcases hmem with h' | h'
    · simp only [List.mem_filter, List.mem_range] at h'
      exact h'.1
    · rw [h']; exact hw
  · -- hσinv
    intro i
    have hi : i.val < w := i.isLt
    have hb1 : mateOf links i.val < w := h.hbnd i.val hi
    have hσi : (pairSigma links w i).val = mateOf links i.val := by
      unfold pairSigma
      simp only []
      have hmin : min (mateOf links i.val) (w - 1) = mateOf links i.val := by omega
      rw [hmin]
    have hσ2 : (pairSigma links w (pairSigma links w i)).val
        = mateOf links (mateOf links i.val) := by
      unfold pairSigma
      simp only []
      have hmin : min (mateOf links ((pairSigma links w i).val)) (w - 1)
          = mateOf links (mateOf links i.val) := by
        rw [hσi]
        have h2 : mateOf links (mateOf links i.val) = i.val := h.hinv i.val hi
        have hb2 : mateOf links (mateOf links i.val) < w := by omega
        omega
      have hmin' : min (mateOf links (min (mateOf links i.val) (w - 1))) (w - 1)
          = mateOf links (mateOf links i.val) := hmin
      rw [hmin']
    apply Fin.ext
    rw [hσ2, h.hinv i.val hi]
  · -- hfixed
    intro i
    have hi : i.val < w := i.isLt
    have hb1 : mateOf links i.val < w := h.hbnd i.val hi
    have hσi : (pairSigma links w i).val = mateOf links i.val := by
      unfold pairSigma
      simp only []
      have hmin : min (mateOf links i.val) (w - 1) = mateOf links i.val := by omega
      rw [hmin]
    constructor
    · intro hσeq
      apply Fin.ext
      have hval : (pairSigma links w i).val = i.val := by rw [hσeq]
      rw [hσi] at hval
      exact (h.hfixed i.val hi).mp hval
    · intro hfree_eq
      apply Fin.ext
      have hval : i.val = freeOf links w := by
        have := congrArg Fin.val hfree_eq
        simpa using this
      rw [hσi]
      exact (h.hfixed i.val hi).mpr hval
  · -- hfree
    have hfree_lt : freeOf links w < w := by
      have hmem : freeOf links w ∈ (List.range w).filter (fun i =>
          links.all fun e => !(e.1 = i || e.2 = i)) ∨ freeOf links w = 0 := by
        by_cases hc : ((List.range w).filter (fun i =>
            links.all fun e => !(e.1 = i || e.2 = i)))[0]? = none
        · right
          unfold freeOf
          rw [hc]
          rfl
        · left
          unfold freeOf
          have hlen : 0 < ((List.range w).filter (fun i =>
              links.all fun e => !(e.1 = i || e.2 = i))).length := by
            by_contra hcon
            push_neg at hcon
            have hnone : ((List.range w).filter (fun i =>
                links.all fun e => !(e.1 = i || e.2 = i)))[0]? = none := by
              rw [List.getElem?_eq_none_iff]
              omega
            exact hc hnone
          rw [List.getElem?_eq_getElem hlen]
          exact List.getElem_mem _
      rcases hmem with h' | h'
      · simp only [List.mem_filter, List.mem_range] at h'
        exact h'.1
      · rw [h']; exact hw
    apply Fin.ext
    have hσv : (pairSigma links w ⟨freeOf links w, hfree_lt⟩).val
        = mateOf links (freeOf links w) := by
      unfold pairSigma
      simp only []
      have hmin : min (mateOf links (freeOf links w)) (w - 1)
          = mateOf links (freeOf links w) := by
        have hb1 : mateOf links (freeOf links w) < w := h.hbnd _ hfree_lt
        omega
      rw [hmin]
    rw [hσv]
    exact (h.hfixed _ hfree_lt).mpr rfl

/-- `mateOf` commutes with reflection of a link list. -/
theorem mateOf_map_mirror {p : Links} {w t : ℕ}
    (hB : ∀ u v : ℕ, (u, v) ∈ p → u ≤ w ∧ v ≤ w) (ht : t ≤ w) :
    mateOf (p.map fun (u, v) => (w - u, w - v)) t = w - mateOf p (w - t) := by
  induction p with
  | nil => simp [mateOf]; omega
  | cons e es ih =>
    cases e with
    | mk a b =>
      have hb : a ≤ w ∧ b ≤ w := hB a b List.mem_cons_self
      have hB' : ∀ u v : ℕ, (u, v) ∈ es → u ≤ w ∧ v ≤ w :=
        fun u v huv => hB u v (List.mem_cons_of_mem _ huv)
      have htf : t ≤ w := ht
      simp only [List.map_cons]
      by_cases h1 : t = w - a
      · rw [mateOf_cons_left h1]
        have hmate : mateOf ((a, b) :: es) (w - t) = b := by
          have hsub : w - t = a := by omega
          rw [hsub]
          exact mateOf_cons_left rfl
        rw [hmate]
      · by_cases h2 : t = w - b
        · rw [mateOf_cons_right h2 h1]
          have hmate : mateOf ((a, b) :: es) (w - t) = a := by
            have hsub : w - t = b := by omega
            rw [hsub]
            exact mateOf_cons_right rfl (by omega)
          rw [hmate]
        · rw [mateOf_cons_new h1 h2, ih hB']
          have hmatet : mateOf ((a, b) :: es) (w - t) = mateOf es (w - t) := by
            apply mateOf_cons_new <;> omega
          rw [hmatet]

/-- Free filter of a reflected chain: if the original filter is `[f]`, the
reflected filter is `[B - f]`. -/
theorem mirror_free_filter {p : Links} {B f : ℕ}
    (hB : ∀ u v : ℕ, (u, v) ∈ p → u ≤ B ∧ v ≤ B)
    (hfilt : ((List.range (B + 1)).filter fun j =>
      p.all fun e => !(e.1 = j || e.2 = j)) = [f]) :
    ((List.range (B + 1)).filter fun j =>
      (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))
      = [B - f] := by
  have hcount_iff : ∀ s : ℕ, s ≤ B →
      (((p.map fun e => [e.1, e.2]).flatten).count s = 0 ↔ s = f) := by
    intro s hs
    constructor
    · intro hc
      have hmem : s ∈ (List.range (B + 1)).filter (fun j =>
          p.all fun e => !(e.1 = j || e.2 = j)) := by
        rw [mem_free_filter_iff]
        exact ⟨by omega, hc⟩
      rw [hfilt] at hmem
      simpa using hmem
    · intro hs_eq
      subst hs_eq
      have hmem : s ∈ (List.range (B + 1)).filter (fun j =>
          p.all fun e => !(e.1 = j || e.2 = j)) := by
        rw [hfilt]; simp
      rw [mem_free_filter_iff] at hmem
      exact hmem.2
  have hnodup : (((List.range (B + 1)).filter fun j =>
      (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hle : ∀ t : ℕ, (((List.range (B + 1)).filter fun j =>
      (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))).count t ≤ 1 :=
    fun t => (List.nodup_iff_count_le_one.mp hnodup) t
  have hmem_target : B - f ∈ (List.range (B + 1)).filter (fun j =>
      (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j)) := by
    rw [mem_free_filter_iff]
    refine ⟨by omega, ?_⟩
    rw [count_mirror_flatten hB (by omega : B - f ≤ B)]
    have hws : B - (B - f) = f := by
      by_cases hfB : f ≤ B
      · omega
      · -- f is in the filter, so f <= B
        exfalso
        have hmemf : f ∈ (List.range (B + 1)).filter (fun j =>
            p.all fun e => !(e.1 = j || e.2 = j)) := by rw [hfilt]; simp
        rw [mem_free_filter_iff] at hmemf
        omega
    rw [hws]
    have hmemf : f ∈ (List.range (B + 1)).filter (fun j =>
        p.all fun e => !(e.1 = j || e.2 = j)) := by rw [hfilt]; simp
    rw [mem_free_filter_iff] at hmemf
    have hfle : f ≤ B := by omega
    exact (hcount_iff f hfle).mpr rfl
  have hperm : (((List.range (B + 1)).filter fun j =>
        (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))).Perm
      [B - f] := by
    apply List.Subperm.antisymm
    · rw [List.subperm_iff_count]
      intro t
      rw [List.count_singleton]
      by_cases hmem : t ∈ (List.range (B + 1)).filter (fun j =>
          (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))
      · rw [mem_free_filter_iff] at hmem
        obtain ⟨htlt, hcount0⟩ := hmem
        have hc := count_mirror_flatten hB (show t ≤ B by omega)
        rw [hcount0] at hc
        have htF : B - t = f := (hcount_iff (B - t) (by omega)).mp hc.symm
        have htf : t = B - f := by
          have hfB : f ≤ B := by
            have hmemf : f ∈ (List.range (B + 1)).filter (fun j =>
                p.all fun e => !(e.1 = j || e.2 = j)) := by rw [hfilt]; simp
            rw [mem_free_filter_iff] at hmemf
            omega
          omega
        rw [htf]
        have h1 := hle (B - f)
        have hbe : ((B - f) == (B - f)) = true := by simp
        rw [if_pos hbe]
        exact h1
      · by_cases ht1 : t = B - f
        · subst ht1
          exact absurd hmem_target hmem
        · rw [List.count_eq_zero.mpr hmem]
          have hbe : ((B - f) == t) = false := by
            rw [beq_eq_false_iff_ne]
            exact fun hh => ht1 hh.symm
          rw [if_neg (by simp [hbe])]
    · rw [List.subperm_iff_count]
      intro t
      rw [List.count_singleton]
      by_cases ht1 : t = B - f
      · subst ht1
        have hbe : ((B - f) == (B - f)) = true := by simp
        rw [if_pos hbe]
        have hpos : 0 < ((List.range (B + 1)).filter (fun j =>
            (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))).count (B - f) :=
          List.count_pos_iff.mpr hmem_target
        omega
      · have hbe : ((B - f) == t) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun hh => ht1 hh.symm
        rw [if_neg (by simp [hbe])]
        exact Nat.zero_le _
  have hlen : (((List.range (B + 1)).filter fun j =>
      (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j))).length = 1 := by
    have h := hperm.length_eq
    rw [List.length_singleton] at h
    exact h
  obtain ⟨y, hy⟩ : ∃ y, (List.range (B + 1)).filter (fun j =>
      (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j)) = [y] := by
    have hne : (List.range (B + 1)).filter (fun j =>
        (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j)) ≠ [] := by
      intro hh
      rw [hh] at hmem_target
      simp at hmem_target
    obtain ⟨y, ys, hcons⟩ : ∃ y ys, (List.range (B + 1)).filter (fun j =>
        (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j)) = y :: ys := by
      cases hlist : (List.range (B + 1)).filter (fun j =>
          (p.map fun (u, v) => (B - u, B - v)).all fun e => !(e.1 = j || e.2 = j)) with
      | nil => exact absurd hlist hne
      | cons y ys => exact ⟨y, ys, rfl⟩
    refine ⟨y, ?_⟩
    rw [hcons] at hlen
    have hys : ys = [] := by
      simp only [List.length_cons] at hlen
      cases ys with
      | nil => rfl
      | cons z zs => simp at hlen
    rw [hcons, hys]
  rw [hy] at hmem_target
  simp only [List.mem_singleton] at hmem_target
  rw [hy, hmem_target]

/-- The left and right link lists of every letter satisfy the
`PairingOfLinks` hypotheses. -/
theorem pairOfLinks_isPairing {A : ℕ} (hA : 2 ≤ A) (x : Bits) :
    let w := cutWidthW A
    (∀ i < w, mateOf (leftLinks A x) (mateOf (leftLinks A x) i) = i) ∧
    (∀ i < w, (mateOf (leftLinks A x) i = i ↔ i = freeOf (leftLinks A x) w)) ∧
    (∀ i < w, mateOf (rightLinks A x) (mateOf (rightLinks A x) i) = i) ∧
    (∀ i < w, (mateOf (rightLinks A x) i = i ↔ i = freeOf (rightLinks A x) w)) := by
  have hw : cutWidthW A = 2 * (A / 2) + 1 := rfl
  set B := 2 * (A / 2) with hBdef
  obtain ⟨hfL, hbL⟩ := stage_bound (A := A) x (A / 2)
  obtain ⟨hfR, hbR⟩ := stage_bound (A := A) x.reverse (A / 2)
  have hRL : rightLinks A x
      = (leftLinks A x.reverse).map fun (u, v) => (B - u, B - v) := rfl
  have hleftFree : freeOf (leftLinks A x) (cutWidthW A) = (stage A x (A / 2)).1 := by
    have h := stage_freeOf (A := A) x (A / 2)
    exact h
  have hrightFree : freeOf (rightLinks A x) (cutWidthW A)
      = B - (stage A x.reverse (A / 2)).1 := by
    have hfilt := stage_free_filter (A := A) x.reverse (A / 2)
    have hmf := mirror_free_filter (p := (stage A x.reverse (A / 2)).2)
      (B := B) (f := (stage A x.reverse (A / 2)).1) hbR hfilt
    have hcut : cutWidthW A = B + 1 := by omega
    have hgoal : ((List.range (B + 1)).filter fun j =>
        (rightLinks A x).all fun e => !(e.1 = j || e.2 = j))
        = [B - (stage A x.reverse (A / 2)).1] := by
      rw [hRL]
      exact hmf
    unfold freeOf
    rw [hcut]
    rw [hgoal]
    simp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i ≤ B := by rw [hw] at hi; omega
    exact (stage_mateOf (A := A) x (A / 2) i hi').1
  · have hi' : i ≤ B := by rw [hw] at hi; omega
    rw [hleftFree]
    exact (stage_mateOf (A := A) x (A / 2) i hi').2
  · have hi' : i ≤ B := by rw [hw] at hi; omega
    have hB' : ∀ u v : ℕ, (u, v) ∈ leftLinks A x.reverse → u ≤ B ∧ v ≤ B := hbR
    have hmk : mateOf (rightLinks A x) i = B - mateOf (leftLinks A x.reverse) (B - i) := by
      rw [hRL]
      exact mateOf_map_mirror hB' hi'
    have hB'' : mateOf (leftLinks A x.reverse) (B - i) ≤ B :=
      mateOf_le_of_bound hB' (by omega)
    rw [hmk]
    have hmk2 : mateOf (rightLinks A x) (B - mateOf (leftLinks A x.reverse) (B - i))
        = B - mateOf (leftLinks A x.reverse) (B - (B - mateOf (leftLinks A x.reverse) (B - i))) := by
      rw [hRL]
      exact mateOf_map_mirror hB' (by omega)
    rw [hmk2]
    have hsub1 : B - (B - mateOf (leftLinks A x.reverse) (B - i))
        = mateOf (leftLinks A x.reverse) (B - i) := by omega
    rw [hsub1]
    have hinv : mateOf (leftLinks A x.reverse)
        (mateOf (leftLinks A x.reverse) (B - i)) = B - i :=
      (stage_mateOf (A := A) x.reverse (A / 2) (B - i) (by omega)).1
    rw [hinv]
    omega
  · have hi' : i ≤ B := by rw [hw] at hi; omega
    have hB' : ∀ u v : ℕ, (u, v) ∈ leftLinks A x.reverse → u ≤ B ∧ v ≤ B := hbR
    have hmk : mateOf (rightLinks A x) i = B - mateOf (leftLinks A x.reverse) (B - i) := by
      rw [hRL]
      exact mateOf_map_mirror hB' hi'
    have hB'' : mateOf (leftLinks A x.reverse) (B - i) ≤ B :=
      mateOf_le_of_bound hB' (by omega)
    rw [hmk, hrightFree]
    constructor
    · intro hh
      have h1 : mateOf (leftLinks A x.reverse) (B - i) = B - i := by omega
      have h2 := (stage_mateOf (A := A) x.reverse (A / 2) (B - i) (by omega)).2.mp h1
      omega
    · intro hh
      have h2 : B - i = (stage A x.reverse (A / 2)).1 := by omega
      have h1 : mateOf (leftLinks A x.reverse) (B - i) = B - i :=
        (stage_mateOf (A := A) x.reverse (A / 2) (B - i) (by omega)).2.mpr h2
      omega

/-- The left link list satisfies `PairingOfLinks` (from
`pairOfLinks_isPairing` and `stage_bound`). -/

theorem pairingOfLinks_left {A : ℕ} (hA : 2 ≤ A) (x : Bits) :
    PairingOfLinks (leftLinks A x) (cutWidthW A) := by
  obtain ⟨hinv, hfixed, _, _⟩ := pairOfLinks_isPairing hA x
  have hb : ∀ u v : ℕ, (u, v) ∈ leftLinks A x → u ≤ 2 * (A / 2) ∧ v ≤ 2 * (A / 2) :=
    (stage_bound x (A / 2)).2
  refine ⟨hinv, hfixed, fun i hi => ?_⟩
  have hi' : i ≤ 2 * (A / 2) := by unfold cutWidthW at hi; omega
  have hle := mateOf_le_of_bound hb hi'
  unfold cutWidthW
  omega

/-- The right link list satisfies `PairingOfLinks` (from
`pairOfLinks_isPairing` and the mirror bound). -/

theorem pairingOfLinks_right {A : ℕ} (hA : 2 ≤ A) (x : Bits) :
    PairingOfLinks (rightLinks A x) (cutWidthW A) := by
  obtain ⟨_, _, hinv, hfixed⟩ := pairOfLinks_isPairing hA x
  have hb0 : ∀ u v : ℕ, (u, v) ∈ leftLinks A x.reverse →
      u ≤ 2 * (A / 2) ∧ v ≤ 2 * (A / 2) := (stage_bound x.reverse (A / 2)).2
  have hb : ∀ u v : ℕ, (u, v) ∈ rightLinks A x →
      u ≤ 2 * (A / 2) ∧ v ≤ 2 * (A / 2) := by
    intro u v huv
    unfold rightLinks at huv
    obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp huv
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hbb := hb0 a b hab
    omega
  refine ⟨hinv, hfixed, fun i hi => ?_⟩
  have hi' : i ≤ 2 * (A / 2) := by unfold cutWidthW at hi; omega
  have hle := mateOf_le_of_bound hb hi'
  unfold cutWidthW
  omega

/-- Stage recursion: at step `i + 1`, shift the previous pairs by `1` and
prepend `(f + 1, j)` with new free point `0`, or `(f + 1, 0)` with new
free point `j`, according to bit `x[2*i + A % 2]`, where `j = 2*(i + 1)`. -/

def corrStep (A : ℕ) (x : Bits) : ℕ → ℕ × Links
  | 0 => (0, [])
  | i + 1 =>
    let (f, p) := corrStep A x i
    let j := 2 * (i + 1)
    let c := x[2 * i + A % 2]?.getD false
    let p' := p.map fun (u, v) => (u + 1, v + 1)
    if c then (0, (f + 1, j) :: p') else (j, (f + 1, 0) :: p')

theorem corr_eq_spec (A : ℕ) (x : Bits) : ∀ i, corrStep A x i = stage A x i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨f, p⟩ := stage A x i
    rw [corrStep, stage]
    simp only [ih]
    split <;> rfl


/-- Left pairing defined from `corrStep`; it equals `leftLinks`
(see `corrLeftLinks_eq`). -/
def corrLeftLinks (A : ℕ) (x : Bits) : Links := (corrStep A x (A / 2)).2

/-- Right pairing: `R(b) = mirror(L(b^rev))`, reflecting by
`u |-> 2*(A / 2) - u`. -/
def corrRightLinks (A : ℕ) (x : Bits) : Links :=
  (corrLeftLinks A x.reverse).map fun (u, v) => (2 * (A / 2) - u, 2 * (A / 2) - v)

/-- Canonical representative of the pair containing `i`: the smaller of
`i` and its partner; a free point represents itself. -/
def repOf (links : Links) (i : ℕ) : ℕ := min i (mateOf links i)

/-- `corrLeftLinks` equals `leftLinks` (via `corr_eq_spec`). -/
theorem corrLeftLinks_eq (A : ℕ) (x : Bits) :
    corrLeftLinks A x = leftLinks A x := by
  unfold corrLeftLinks leftLinks
  have h := corr_eq_spec A x (A / 2)
  rw [h]

/-- `corrRightLinks` equals `rightLinks`. -/
theorem corrRightLinks_eq (A : ℕ) (x : Bits) :
    corrRightLinks A x = rightLinks A x := by
  unfold corrRightLinks rightLinks
  rw [corrLeftLinks_eq]


section
variable {ps : List specAW} {ms z y : List ℕ} {u v w : ℕ × ℕ}

theorem run_last_bound (h : runW ps z ms y) {k : ℕ} {p : specAW} {m : ℕ}
    (hp : ps[k]? = some p) (hm : ms[k]? = some m) (hk : k+1 = ms.length) :
    okW p m ∧ p.2.1 = y.length := by
  induction ps generalizing z ms k with
  | nil => simp at hp
  | cons a l ih =>
    cases ms with
    | nil => simp at hm
    | cons b t =>
      obtain ⟨ha, ht⟩ := h
      cases k with
      | succ k => exact ih ht hp hm (Nat.succ.inj hk)
      | zero =>
        simp at hp hm hk
        subst p m t
        have hl := runW_lengthW _ _ _ _ ht
        replace hl := List.length_eq_zero_iff.mp hl.symm
        subst l
        change nxW a b = y at ht
        exact ⟨ha.1, by rw [← ht]; simp [nxW]⟩

theorem run_head_bound (h : runW ps z ms y) {p : specAW} (hp : ps[0]? = some p) : p.1 = z.length := by
  cases ps with
  | nil => simp at hp
  | cons a l =>
    simp at hp
    subst p
    cases ms with
    | nil => simp [runW] at h
    | cons b t => exact h.1.2.1.symm

theorem shiftSpecs_head_bound {A : ℕ} (hA : 2 ≤ A) (big : Bool) {p : specAW}
    (hp : (shiftSpecs A big)[0]? = some p) : p.1 = cutWidthW A := by
  by_cases h2 : A = 2
  · subst A; cases big <;> simp [shiftSpecs, segSpecs, edPairs] at hp <;> subst p <;> rfl
  unfold shiftSpecs at hp
  rw [List.getElem?_append_left (by rw [List.length_drop, segSpecs_length A hA]; omega),
      List.getElem?_drop, Nat.add_zero, segSpecs_length A hA, segSpecs_get hA (by omega)] at hp
  replace hp := Option.some.inj hp
  subst p
  unfold cutWidthW
  cases big <;> simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;>
    split_ifs <;> simp only [specD, specU, specV, specE] <;>
    (try simp only [Nat.even_iff] at *) <;> omega

theorem walk_endpoints_lt (h : runW ps z ms y) {k i : ℕ} {p : specAW}
    (hp : ps[k]? = some p) (hi : i < p.1) {ws : List (ℕ × ℕ)}
    (e : walkW ps ms v (k,i) ws = true) :
    (v.1 = 0 → v.2 < z.length) ∧ (v.1 = ms.length → v.2 < y.length) := by
  have ha : ∀ a b, arcW ps ms a b = true →
      (a.1 = 0 → a.2 < z.length) ∧ (b.1 = ms.length → b.2 < y.length) ∧ b.1 = a.1+1 ∧ a.1 < ms.length := by
    intro a b he
    unfold arcW at he
    split at he
    · rename_i q m hq hm
      obtain ⟨r,hr,he⟩ := List.any_eq_true.mp he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
      rw [he.2]
      refine ⟨fun h0 => ?_, fun hn => ?_, rfl, (List.getElem?_eq_some_iff.mp hm).1⟩
      · rw [h0] at hq
        rw [← run_head_bound h hq]; exact he.1.1
      · obtain ⟨hok, hy⟩ := run_last_bound h hq hm hn
        have := hok.2 _ he.1.1 _ (List.mem_range.mp hr) he.1.2
        dsimp; omega
    · contradiction
  have aux : ∀ a, walkW ps ms v a ws = true → a = v ∨
      ((v.1 = 0 → v.2 < z.length) ∧ (v.1 = ms.length → v.2 < y.length)) := by
    clear e
    induction ws with
    | nil => simp [walkW]
    | cons b ws ih =>
      intro a he
      simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at he
      rcases ih b he.2 with rfl | hv
      · right
        rcases he.1 with hab | hba
        · obtain ⟨_, hn, hc, _⟩ := ha _ _ hab; exact ⟨by omega, hn⟩
        · obtain ⟨h0, _, _, hl⟩ := ha _ _ hba; exact ⟨h0, by omega⟩
      · exact Or.inr hv
  rcases aux _ e with rfl | hv
  · have hk := (List.getElem?_eq_some_iff.mp hp).1
    have := runW_lengthW _ _ _ _ h
    dsimp
    refine ⟨fun h0 => ?_, by omega⟩
    subst k; rw [← run_head_bound h hp]; exact hi
  · exact hv

end

/-- Locality of `arcW` under `take k`: for `u.1 < k`, the arcs of the
truncated lists agree with those of the original lists. -/
theorem arcW_take {ps : List specAW} {ms : List ℕ} {k : ℕ} {u v : ℕ × ℕ}
    (hu : u.1 < k) :
    arcW (ps.take k) (ms.take k) u v = arcW ps ms u v := by
  unfold arcW
  rw [List.getElem?_take, List.getElem?_take, if_pos hu, if_pos hu]

/-- Locality of `arcW` under `drop k` (shifted column version): an arc
`u -> v` with `v.1 = u.1 + 1` corresponds after dropping to the arc
`(u.1 - k, u.2) -> (v.1 - k, v.2)`; rows and bit tests are unchanged,
only column indices decrease by `k`. -/
theorem arcW_drop {ps : List specAW} {ms : List ℕ} {k : ℕ} {u v : ℕ × ℕ}
    (hv : v.1 = u.1 + 1) (hku : k ≤ u.1) :
    arcW (ps.drop k) (ms.drop k) (u.1 - k, u.2) (v.1 - k, v.2) =
      arcW ps ms u v := by
  have hidx : k + (u.1 - k) = u.1 := by omega
  have hveq : v.1 - k = (u.1 - k) + 1 := by omega
  unfold arcW
  simp only [Prod.fst, Prod.snd]
  rw [List.getElem?_drop, List.getElem?_drop, hidx, hveq]
  split
  · rename_i p m hp hm
    congr 1
    funext r
    have e1 : (u.1 - k + 1, v.2) == (u.1 - k + 1, u.2 + p.2.2 - r) ↔
        v == (u.1 + 1, u.2 + p.2.2 - r) := by
      simp only [beq_iff_eq]
      constructor
      · intro heq
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp heq
        exact Prod.ext hv h2
      · intro heq
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp heq
        exact Prod.ext (by omega) h2
    by_cases hdec : decide (u.2 < p.1) && m.testBit (2 * u.2 + r) = true
    · simp only [Bool.and_eq_true] at hdec ⊢
      have e2 : ((u.1 - k + 1, v.2) == (u.1 - k + 1, u.2 + p.2.2 - r)) =
          (v == (u.1 + 1, u.2 + p.2.2 - r)) := by
        cases hb1 : ((u.1 - k + 1, v.2) == (u.1 - k + 1, u.2 + p.2.2 - r)) <;>
        cases hb2 : (v == (u.1 + 1, u.2 + p.2.2 - r)) <;>
          simp_all [beq_iff_eq]
      rw [e2]
    · have hz : (decide (u.2 < p.1) && m.testBit (2 * u.2 + r)) = false := by
        cases hb : decide (u.2 < p.1) && m.testBit (2 * u.2 + r) with
        | false => rfl
        | true => exact absurd hb hdec
      simp only [Bool.and_eq_false_iff, hz, Bool.true_eq_false, false_and, and_false]
      rfl
  · rfl

/-- Transfer of `walkW` under column truncation: in the prefix `take k`,
walks with endpoints and intermediate points in columns `< k` agree
with walks in the original lists. The proof inducts on `ws`, using
`arcW_col_succ` to keep intermediate columns `< k`. -/
theorem walkW_take_iff {ps : List specAW} {ms : List ℕ} {k : ℕ}
    {u v : ℕ × ℕ} {ws : List (ℕ × ℕ)}
    (hu : u.1 < k) (hv : v.1 < k)
    (hmid : ∀ t ∈ ws, t.1 < k) :
    walkW (ps.take k) (ms.take k) v u ws = true ↔ walkW ps ms v u ws = true := by
  induction ws generalizing u with
  | nil => exact Iff.rfl
  | cons w ws ih =>
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true]
    have hw : w.1 < k := hmid w List.mem_cons_self
    have ih' := ih hw (fun t ht => hmid t (List.mem_cons_of_mem _ ht))
    by_cases h1 : arcW ps ms u w = true
    · have h1' : arcW (ps.take k) (ms.take k) u w = true := by
        rw [arcW_take hu]; exact h1
      simp only [h1, h1', Bool.or_true, true_or, true_and]
      exact ih'
    · by_cases h2 : arcW ps ms w u = true
      · have h2' : arcW (ps.take k) (ms.take k) w u = true := by
          rw [arcW_take hw]; exact h2
        have h1t : arcW (ps.take k) (ms.take k) u w = false := by
          cases hb : arcW (ps.take k) (ms.take k) u w with
          | false => rfl
          | true => rw [arcW_take hu] at hb; exact absurd hb h1
        simp only [h1, h2, h2', h1t, Bool.or_true, false_or, true_or, true_and, false_and, true_and, and_true, or_true]
        exact ih'
      · -- the first arc is false on both sides (on the take side by `arcW_take`)
        have h1t : arcW (ps.take k) (ms.take k) u w = false := by
          cases hb : arcW (ps.take k) (ms.take k) u w with
          | false => rfl
          | true => rw [arcW_take hu] at hb; exact absurd hb h1
        have h2t : arcW (ps.take k) (ms.take k) w u = false := by
          cases hb : arcW (ps.take k) (ms.take k) w u with
          | false => rfl
          | true => rw [arcW_take hw] at hb; exact absurd hb h2
        have hf1 : arcW ps ms u w = false := by
          cases hb : arcW ps ms u w with
          | false => rfl
          | true => exact absurd hb h1
        have hf2 : arcW ps ms w u = false := by
          cases hb : arcW ps ms w u with
          | false => rfl
          | true => exact absurd hb h2
        simp [hf1, hf2, h1t, h2t]

/-- Column bound from the first step of a nonempty `walkW`: the head
point's column is `u.1 + 1`, or `u.1 = w.1 + 1`. -/
theorem walkW_head_col {ps : List specAW} {ms : List ℕ} {u v : ℕ × ℕ}
    {w : ℕ × ℕ} {ws : List (ℕ × ℕ)}
    (h : walkW ps ms v u (w :: ws) = true) :
    w.1 = u.1 + 1 ∨ u.1 = w.1 + 1 := by
  simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with h1 | h1
  · exact Or.inl (arcW_col_succ h1).1
  · exact Or.inr (arcW_col_succ h1).1

/-- Prefix truncation: a walk whose endpoint, start, and intermediate
points lie in columns `< k` holds in `take k`. -/
theorem walkW_take_prefix {ps : List specAW} {ms : List ℕ} {k : ℕ}
    {u v t : ℕ × ℕ} {ws₁ ws₂ : List (ℕ × ℕ)}
    (h₁ : walkW ps ms t u ws₁ = true) (ht : t.1 < k) (hu : u.1 < k)
    (hmid : ∀ s ∈ ws₁, s.1 < k) :
    walkW (ps.take k) (ms.take k) t u ws₁ = true :=
  (walkW_take_iff hu ht hmid).mpr h₁

#print axioms shiftSpecs_head_bound
#print axioms walk_endpoints_lt
#print axioms arcW_eq
#print axioms walkW_eq
#print axioms walkW_append
#print axioms walkW_mid
#print axioms arcW_col_succ
#print axioms walkW_col_step
#print axioms pairOfLinks_isPairing
#print axioms arcW_take
#print axioms arcW_drop
#print axioms walkW_take_iff

/-- Conditional endpoint lemma under column truncation: given a walk from
some left endpoint `(0, j)` to each valid grid point `t` staying in
columns `<= t.1` (hypothesis `hh`), the same walk lies in every prefix
`take k` with `t.1 < k`, by `walkW_take_iff`. Validity means
`t.2 < (ps[t.1]?).map Prod.fst |>.getD (z.length)`. -/
theorem run_touch_left {ps : List specAW} {ms z y : List ℕ}
    (h : runW ps z ms y)
    (hh : ∀ (t : ℕ × ℕ), t.1 ≤ ps.length →
        t.2 < (((ps[t.1]?).map Prod.fst).getD z.length) →
        ∃ (j : ℕ) (ws : List (ℕ × ℕ)), walkW ps ms (0, j) t ws = true ∧
          ∀ s ∈ ws, s.1 ≤ t.1) :
    ∀ k, ∀ t : ℕ × ℕ, t.1 ≤ ps.length → t.1 < k →
      t.2 < (((ps[t.1]?).map Prod.fst).getD z.length) →
      ∃ (j : ℕ) (ws : List (ℕ × ℕ)),
        walkW (ps.take k) (ms.take k) (0, j) t ws = true := by
  intro k t h1 htk hi
  obtain ⟨j, ws, hws, hmid⟩ := hh t h1 hi
  refine ⟨j, ws, ?_⟩
  exact (walkW_take_iff (ps := ps) (ms := ms) (k := k)
    (u := t) (v := (0, j)) (ws := ws)
    htk (by omega)
    (fun s hs => by have := hmid s hs; omega)).mpr hws

#print axioms run_touch_left

/-- Column bound for intermediate points of a walk: starting from `t`,
the point at step `n` has column at most `t.1 + n`; in particular every
intermediate point has column at most `t.1 + ws.length`. This uses only
that consecutive columns differ by `1`. -/
theorem walkW_mid_col_le {ps : List specAW} {ms : List ℕ} {t u : ℕ × ℕ}
    {ws : List (ℕ × ℕ)} (h : walkW ps ms u t ws = true) :
    ∀ s ∈ ws, s.1 ≤ t.1 + ws.length := by
  induction ws generalizing t with
  | nil =>
    intro s hs; simp at hs
  | cons w ws ih =>
    intro s hs
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hstep, htail⟩ := h
    have hw : w.1 ≤ t.1 + 1 := by
      rcases hstep with h1 | h1
      · have := (arcW_col_succ h1).1; omega
      · have := (arcW_col_succ h1).1; omega
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [List.length_cons]; omega
    · have ih' := ih htail s hs
      simp only [List.length_cons]; omega

#print axioms walkW_mid_col_le

/-- Conditional dictionary recurrence (S case): under the four hypotheses
`FwdRHyp`/`BwdCHyp`/`KHyp`/`StepHyp`, the `decListW` of any
ones-to-ones run is an S-letter, and its prefix counts are given by
counting `decodeBitW` over `List.range k`. -/
theorem decList_dict_of {A : ℕ} (hA : 2 ≤ A)
    (hF : FwdRHyp A) (hB : BwdCHyp A) (hK : KHyp A) (hStep : StepHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A)) :
    isS A (decListW A (shiftSpecsW A false) ms) ∧
    ∀ k, k ≤ 2 * A - 1 →
      ∃ S, S ≤ min k (A - 1) ∧ min k (A - 1) - S < nK A k ∧
        boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) =
          sigma (A := A) k S ∧
        S = ((List.range k).map fun j =>
          decodeBitW A j (shiftSpecsW A false) ms).count true :=
  ⟨isS_decList_of hA hF hB hK hStep h,
   state_sigma_ind hA hF hB hK hStep h⟩

#print axioms decList_dict_of



/-- Conditional route-existence assembly: from the `Good` hypothesis on
the left/right pairings and the explicit hypotheses `hL`/`hR`/`hT`
(the left and right representative walks and the through walk), the
three route-existence conclusions follow by direct assembly. -/
theorem routeExistsW_of {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A)
    (hgood : Good (pairOfLinks (leftLinks A x) (cutWidthW A) (by unfold cutWidthW; omega)
              (pairingOfLinks_left hA x))
      (pairOfLinks (rightLinks A x) (cutWidthW A) (by unfold cutWidthW; omega)
              (pairingOfLinks_right hA x)))
    (hL : ∀ i < cutWidthW A, ∃ ws,
      walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        (0, repOf (leftLinks A x) i) (0, i) ws = true)
    (hR : ∀ i < cutWidthW A, ∃ ws,
      walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        ((shiftSpecsW A (decide (x = letterB A))).length,
          repOf (rightLinks A x) i)
        ((shiftSpecsW A (decide (x = letterB A))).length, i) ws = true)
    (hT : ∃ ws,
      walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        ((shiftSpecsW A (decide (x = letterB A))).length,
          freeOf (rightLinks A x) (cutWidthW A))
        (0, freeOf (leftLinks A x) (cutWidthW A)) ws = true) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    let w := cutWidthW A
    (∀ i < w, ∃ ws, walkW ps ms (0, repOf (leftLinks A x) i) (0, i) ws = true) ∧
    (∀ i < w, ∃ ws, walkW ps ms (ps.length, repOf (rightLinks A x) i) (ps.length, i) ws = true) ∧
    (∃ ws, walkW ps ms (ps.length, freeOf (rightLinks A x) w) (0, freeOf (leftLinks A x) w) ws = true) :=
  ⟨hL, hR, hT⟩

#print axioms routeExistsW_of


end ConjAW
