import Proofs.ConjAW_Spec

namespace ConjAW

/-!
Foundational lemmas on `stage` and `flood` for arbitrary `A`, assuming
only the frozen `ConjAW_Spec` interface. Contents: counts of `true`
bits in `strings`, bounds for `stage`, the endpoint-count family for
flattened link lists (each point occurs at most once, and the free
point occurs zero times), and the one-step expansion, monotonicity,
bounds, and reachability characterization of `flood`.
`ConjAW_Model`, `ConjAW_Routes`, and `ConjAW_Join` build on these results.
-/

theorem count_boundary_false (A : ℕ) : (boundary A).count true = 0 := by
  unfold boundary
  rw [List.count_replicate]
  simp

theorem strings_count_true : ∀ n k (x : Bits), x ∈ strings n k → x.count true = k := by
  intro n
  induction n with
  | zero =>
    intro k x hx
    rw [strings] at hx
    split at hx
    · rename_i h
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [List.count_nil]
      rw [beq_iff_eq] at h
      exact h.symm
    · simp at hx
  | succ n ih =>
    intro k x hx
    rw [strings, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hcc := ih k y hy
      rw [List.count_cons]
      simp [hcc]
    · by_cases hk : (k == 0) = true
      · rw [beq_iff_eq] at hk
        subst hk
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_nil_iff] at hx
      · rw [if_neg hk] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hcc := ih (k - 1) y hy
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; simp at hk
          · exact h
        rw [List.count_cons]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega

theorem boundary_not_mem_strings {A : ℕ} (hA : 2 ≤ A) :
    boundary A ∉ strings (2 * A - 1) (A - 1) := by
  intro h
  have h1 := strings_count_true (2 * A - 1) (A - 1) (boundary A) h
  have h2 := count_boundary_false A
  omega

theorem stage_bound {A : ℕ} (x : Bits) : ∀ i : ℕ,
    (stage A x i).1 ≤ 2 * i ∧ ∀ u v : ℕ, (u, v) ∈ (stage A x i).2 → u ≤ 2 * i ∧ v ≤ 2 * i := by
  intro i
  induction i with
  | zero => simp [stage]
  | succ i ih =>
    obtain ⟨hf, hb⟩ := ih
    have hstep : stage A x (i + 1) =
        (if x[2 * i + A % 2]?.getD false then 0 else 2 * (i + 1),
         ((stage A x i).1 + 1, if x[2 * i + A % 2]?.getD false then 2 * (i + 1) else 0) ::
          (stage A x i).2.map fun (u, v) => (u + 1, v + 1)) := rfl
    rw [hstep]
    by_cases hc : x[2 * i + A % 2]?.getD false = true
    · rw [if_pos hc, if_pos hc]
      constructor
      · omega
      · intro u v huv
        simp only [List.mem_cons, List.mem_map, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, ⟨h1, h2⟩⟩
        · omega
        · obtain ⟨ha, hb'⟩ := hb a b hab
          omega
    · rw [if_neg (by simpa using hc), if_neg (by simpa using hc)]
      constructor
      · omega
      · intro u v huv
        simp only [List.mem_cons, List.mem_map, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, ⟨h1, h2⟩⟩
        · omega
        · obtain ⟨ha, hb'⟩ := hb a b hab
          omega

/-- Endpoint count for a shifted chain: for `t >= 1`, the count at `t` in
the flattened chain with entries incremented by `1` equals the count
at `t - 1` in the original flattened chain; at `t = 0` it is `0`. -/
theorem count_shift_flatten (p : Links) (t : ℕ) :
    ((p.map fun (u, v) => (u + 1, v + 1)).map fun e => [e.1, e.2]).flatten.count t
      = if t = 0 then 0 else ((p.map fun e => [e.1, e.2]).flatten).count (t - 1) := by
  induction p with
  | nil => simp
  | cons e es ih =>
    cases e with
    | mk u v =>
      simp only [List.map_cons, List.flatten_cons, List.count_append]
      rw [ih]
      by_cases ht : t = 0
      · subst ht
        simp
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have hif : ¬ (s + 1 = 0) := by omega
        rw [if_neg hif]
        have hc1 : ([u + 1, v + 1] : List ℕ).count (s + 1) = ([u, v] : List ℕ).count s := by
          by_cases h1 : u = s <;> by_cases h2 : v = s <;>
            simp [h1, h2, List.count_cons]
        simp only [Nat.add_sub_cancel] at *
        rw [hc1, if_neg hif]

theorem flatten_mem_iff (p : Links) (t : ℕ) :
    t ∈ (p.map fun e => [e.1, e.2]).flatten ↔ ∃ u v : ℕ, (u, v) ∈ p ∧ (t = u ∨ t = v) := by
  induction p with
  | nil => simp
  | cons e es ih =>
    cases e with
    | mk u v =>
      simp only [List.map_cons, List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
      constructor
      · rintro (h | ⟨a, b, hab, hteq⟩)
        · exact ⟨u, v, Or.inl rfl, h⟩
        · exact ⟨a, b, Or.inr hab, hteq⟩
      · rintro ⟨a, b, hab, hteq⟩
        rcases hab with hab | hab
        · have hau : a = u := by
            have := congrArg Prod.fst hab
            simpa using this
          have hbv : b = v := by
            have := congrArg Prod.snd hab
            simpa using this
          exact Or.inl (by rwa [hau, hbv] at hteq)
        · exact Or.inr ⟨a, b, hab, hteq⟩

/-- Complete count induction: within the bound, every point has count `0`
if it is the free point and count `1` otherwise. -/
theorem stage_count_family {A : ℕ} (x : Bits) : ∀ i : ℕ, ∀ t : ℕ,
    t ≤ 2 * i → (((stage A x i).2.map fun e => [e.1, e.2]).flatten).count t
      = if t = (stage A x i).1 then 0 else 1 := by
  intro i
  induction i with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [stage]
  | succ i ih =>
    intro t ht
    have hf : (stage A x i).1 ≤ 2 * i := (stage_bound x i).1
    set F := (stage A x i).1 with hFdef
    have hstep : stage A x (i + 1) =
        (if x[2 * i + A % 2]?.getD false then 0 else 2 * (i + 1),
         (F + 1, if x[2 * i + A % 2]?.getD false then 2 * (i + 1) else 0) ::
          (stage A x i).2.map fun (u, v) => (u + 1, v + 1)) := rfl
    rw [hstep]
    simp only [List.map_cons, List.flatten_cons, List.count_append, count_shift_flatten]
    by_cases hc : x[2 * i + A % 2]?.getD false = true
    · rw [if_pos hc, if_pos hc]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [Nat.zero_eq, if_true, ↓reduceIte]
        rw [List.count_cons, List.count_cons]
        simp only [beq_iff_eq]
        have h1 : F + 1 ≠ 0 := by omega
        have h2 : 2 * (i + 1) ≠ 0 := by omega
        simp [h1, h2]
      · rw [if_neg ht0]
        have htle : t ≤ 2 * (i + 1) := ht
        have ht1le : t - 1 ≤ 2 * i ∨ t = 2 * (i + 1) := by omega
        rw [List.count_cons, List.count_cons]
        simp only [beq_iff_eq]
        rcases ht1le with hle | heq
        · have hih := ih (t - 1) hle
          rw [hih]
          by_cases h1 : F + 1 = t <;> by_cases h2 : 2 * (i + 1) = t <;>
            by_cases htf : t - 1 = F <;> simp [h1, h2, htf] <;> omega
        · subst heq
          have hg : F ≤ 2 * i := hf
          have hshift0 : (((stage A x i).2.map fun (u, v) => (u + 1, v + 1)).map fun e => [e.1, e.2]).flatten.count (2 * (i + 1)) = 0 := by
            rw [List.count_eq_zero]
            intro hm
            rw [flatten_mem_iff] at hm
            obtain ⟨a, b, hab, ht⟩ := hm
            obtain ⟨cd, hcd, hceq⟩ := List.mem_map.mp hab
            have hbb := (stage_bound x i).2 cd.1 cd.2 hcd
            have hce1 : cd.1 + 1 = a := by have h := congrArg Prod.fst hceq; simpa using h
            have hce2 : cd.2 + 1 = b := by have h := congrArg Prod.snd hceq; simpa using h
            rcases ht with h | h <;> omega
          have hold0 : ((stage A x i).2.map fun e => [e.1, e.2]).flatten.count (2 * (i + 1) - 1) = 0 := by
            rw [List.count_eq_zero]
            intro hm
            rw [flatten_mem_iff] at hm
            obtain ⟨a, b, hab, ht⟩ := hm
            have hbb := (stage_bound x i).2 a b hab
            rcases ht with h | h <;> omega
          have htop : (2 * (i + 1) - 1) = 2 * i + 1 := by omega
          have h1 : F + 1 ≠ 2 * (i + 1) := by omega
          simp [h1, hshift0, hold0]
    · have hcf : ¬ (x[2 * i + A % 2]?.getD false = true) := hc
      rw [if_neg hcf, if_neg hcf]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte]
        rw [List.count_cons, List.count_cons]
        simp only [beq_iff_eq]
        have h1 : F + 1 ≠ 0 := by omega
        have h2 : (0 : ℕ) ≠ 2 * (i + 1) := by omega
        simp [h1, h2]
      · rw [if_neg ht0]
        have ht1le : t - 1 ≤ 2 * i ∨ t = 2 * (i + 1) := by omega
        rw [List.count_cons, List.count_cons]
        simp only [beq_iff_eq]
        rcases ht1le with hle | heq
        · have hih := ih (t - 1) hle
          rw [hih]
          have hne2 : t ≠ 2 * (i + 1) := by omega
          by_cases h1 : F + 1 = t <;> by_cases htf : t - 1 = F <;>
            simp [h1, htf, hne2] <;> omega
        · subst heq
          have hg : F ≤ 2 * i := hf
          have hshift0 : (((stage A x i).2.map fun (u, v) => (u + 1, v + 1)).map fun e => [e.1, e.2]).flatten.count (2 * (i + 1)) = 0 := by
            rw [List.count_eq_zero]
            intro hm
            rw [flatten_mem_iff] at hm
            obtain ⟨a, b, hab, ht⟩ := hm
            obtain ⟨cd, hcd, hceq⟩ := List.mem_map.mp hab
            have hbb := (stage_bound x i).2 cd.1 cd.2 hcd
            have hce1 : cd.1 + 1 = a := by have h := congrArg Prod.fst hceq; simpa using h
            have hce2 : cd.2 + 1 = b := by have h := congrArg Prod.snd hceq; simpa using h
            rcases ht with h | h <;> omega
          have hold0 : ((stage A x i).2.map fun e => [e.1, e.2]).flatten.count (2 * (i + 1) - 1) = 0 := by
            rw [List.count_eq_zero]
            intro hm
            rw [flatten_mem_iff] at hm
            obtain ⟨a, b, hab, ht⟩ := hm
            have hbb := (stage_bound x i).2 a b hab
            rcases ht with h | h <;> omega
          have h1 : F + 1 ≠ 2 * (i + 1) := by omega
          have h2 : (0 : ℕ) ≠ 2 * (i + 1) := by omega
          simp only [h1, h2, ↓reduceIte, hshift0, hold0, List.count_nil]


theorem le_or_self (s m : ℕ) : s ≤ s ||| m := by
  have h : s &&& (s ||| m) = s := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or]
    by_cases hs : s.testBit i = true <;> simp [hs]
  have h2 := Nat.and_le_right (n := s) (m := s ||| m)
  omega

theorem flood_succ (p : Links) (n s : ℕ) :
    flood p (n + 1) s = flood p n (p.foldl (fun t e =>
      let mask := 2^e.1 ||| 2^e.2
      if t &&& mask == 0 then t else t ||| mask) s) := rfl

theorem foldl_flood_mono (p : Links) (s : ℕ) :
    s ≤ (p.foldl (fun t e =>
      let mask := 2^e.1 ||| 2^e.2
      if t &&& mask == 0 then t else t ||| mask) s) := by
  induction p generalizing s with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    by_cases h0 : (s &&& (2^e.1 ||| 2^e.2)) == 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      exact le_or_self s _

theorem flood_mono (p : Links) : ∀ n s, s ≤ flood p n s := by
  intro n
  induction n with
  | zero => intro s; exact le_rfl
  | succ n ih =>
    intro s
    rw [flood_succ]
    exact le_trans (foldl_flood_mono p s) (ih _)

theorem foldl_flood_bit (p : Links) (s t : ℕ) (h : s.testBit t = true) :
    (p.foldl (fun t e =>
      let mask := 2^e.1 ||| 2^e.2
      if t &&& mask == 0 then t else t ||| mask) s).testBit t = true := by
  induction p generalizing s with
  | nil => exact h
  | cons e es ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases h0 : (s &&& (2^e.1 ||| 2^e.2)) == 0
    · rw [if_pos h0]; exact h
    · rw [if_neg h0, Nat.testBit_or, h]; rfl

theorem flood_bit_mono (p : Links) : ∀ n s t, s.testBit t = true → (flood p n s).testBit t = true := by
  intro n
  induction n with
  | zero => intro s t h; exact h
  | succ n ih =>
    intro s t hst
    rw [flood_succ]
    exact ih _ t (foldl_flood_bit p s t hst)

theorem fold_step_both {s u v : ℕ} (hu : s.testBit u = true) :
    (let mask := 2^u ||| 2^v
     if s &&& mask == 0 then s else s ||| mask).testBit u = true ∧
    (let mask := 2^u ||| 2^v
     if s &&& mask == 0 then s else s ||| mask).testBit v = true := by
  have hne : (s &&& (2^u ||| 2^v)) ≠ 0 := by
    intro hh
    have hbit := congrArg (fun n => n.testBit u) hh
    simp only [Nat.zero_testBit] at hbit
    rw [Nat.testBit_and, Nat.testBit_or, hu] at hbit
    simp at hbit
  have hcond : ¬ ((s &&& (2^u ||| 2^v)) == 0) := by
    rw [beq_iff_eq]
    exact hne
  rw [if_neg hcond, Nat.testBit_or, Nat.testBit_or, hu, Nat.testBit_two_pow_self]
  exact ⟨by simp, by simp⟩

theorem foldl_flood_bit' (p : Links) (s t : ℕ) (h : s.testBit t = true) :
    (p.foldl (fun t e =>
      let mask := 2^e.1 ||| 2^e.2
      if t &&& mask == 0 then t else t ||| mask) s).testBit t = true := by
  induction p generalizing s with
  | nil => exact h
  | cons e es ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases h0 : (s &&& (2^e.1 ||| 2^e.2)) == 0
    · rw [if_pos h0]; exact h
    · rw [if_neg h0, Nat.testBit_or, h]; rfl

theorem foldl_flood_edge (p : Links) (s u v : ℕ) (h : (u, v) ∈ p)
    (hu : s.testBit u = true) :
    (p.foldl (fun t e =>
      let mask := 2^e.1 ||| 2^e.2
      if t &&& mask == 0 then t else t ||| mask) s).testBit v = true := by
  induction p generalizing s with
  | nil => simp at h
  | cons e es ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at h
    rcases h with h | h
    · have huv : (u, v) = e := h
      subst huv
      have hstep := (fold_step_both (s := s) (u := u) (v := v) hu).2
      exact foldl_flood_bit' es _ v hstep
    · have hu' : (let mask := 2^e.1 ||| 2^e.2
          if s &&& mask == 0 then s else s ||| mask).testBit u = true := by
        by_cases h0 : (s &&& (2^e.1 ||| 2^e.2)) == 0
        · rw [if_pos h0]; exact hu
        · rw [if_neg h0, Nat.testBit_or, hu]; rfl
      exact ih _ h hu'

theorem flood_succ_last (p : Links) : ∀ n s,
    flood p (n + 1) s = p.foldl (fun t e =>
      let mask := 2^e.1 ||| 2^e.2
      if t &&& mask == 0 then t else t ||| mask) (flood p n s) := by
  intro n
  induction n with
  | zero =>
    intro s
    rfl
  | succ k ih =>
    intro s
    rw [flood_succ, ih, flood_succ]

theorem flood_edge (p : Links) (n u v : ℕ) (h : (u, v) ∈ p)
    (hu : (flood p n 1).testBit u = true) :
    (flood p (n + 1) 1).testBit v = true := by
  have hfold := foldl_flood_edge p (flood p n 1) u v h hu
  rw [flood_succ_last]
  exact hfold

theorem flood_edge_symm (p : Links) (n u v : ℕ) (h : (v, u) ∈ p)
    (hu : (flood p n 1).testBit u = true) :
    (flood p (n + 1) 1).testBit v = true := by
  have hstep : ∀ (s : ℕ), s.testBit u = true →
      (let mask := 2^v ||| 2^u
       if s &&& mask == 0 then s else s ||| mask).testBit v = true := by
    intro s hs
    have hne : (s &&& (2^v ||| 2^u)) ≠ 0 := by
      intro hh
      have hbit := congrArg (fun n => n.testBit u) hh
      simp only [Nat.zero_testBit] at hbit
      rw [Nat.testBit_and, Nat.testBit_or, hs] at hbit
      simp at hbit
    have hcond : ¬ ((s &&& (2^v ||| 2^u)) == 0) := by
      rw [beq_iff_eq]; exact hne
    rw [if_neg hcond, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]
    simp
  have hfold_gen : ∀ (q : Links) (s : ℕ), (v, u) ∈ q → s.testBit u = true →
      (q.foldl (fun t e =>
        let mask := 2^e.1 ||| 2^e.2
        if t &&& mask == 0 then t else t ||| mask) s).testBit v = true := by
    intro q
    induction q with
    | nil => intro s h hs; simp at h
    | cons e es ih =>
      intro s h hs
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at h
      rcases h with h | h
      · have huv : (v, u) = e := h
        subst huv
        have hv1 := hstep s hs
        exact foldl_flood_bit' es _ v hv1
      · have hs' : (let mask := 2^e.1 ||| 2^e.2
            if s &&& mask == 0 then s else s ||| mask).testBit u = true := by
          by_cases h0 : (s &&& (2^e.1 ||| 2^e.2)) == 0
          · rw [if_pos h0]; exact hs
          · rw [if_neg h0, Nat.testBit_or, hs]; rfl
        exact ih _ h hs'
  have hfold := hfold_gen p (flood p n 1) h hu
  rw [flood_succ_last]
  exact hfold

/-- One flood step loses no set bits. -/
theorem flood_bit_step_mono (p : Links) : ∀ n s t,
    (flood p n s).testBit t = true → (flood p (n + 1) s).testBit t = true := by
  intro n
  induction n with
  | zero =>
    intro s t h
    rw [flood_succ]
    exact foldl_flood_bit' p s t h
  | succ k ih =>
    intro s t h
    have heq1 : flood p (k + 1) s = flood p k (p.foldl (fun t e =>
        let mask := 2^e.1 ||| 2^e.2
        if t &&& mask == 0 then t else t ||| mask) s) := flood_succ p k s
    have heq2 : flood p (k + 1 + 1) s = flood p (k + 1) (p.foldl (fun t e =>
        let mask := 2^e.1 ||| 2^e.2
        if t &&& mask == 0 then t else t ||| mask) s) := flood_succ p (k + 1) s
    rw [heq2]
    apply ih
    rwa [heq1] at h

/-- `flood` is monotone in the number of steps: a bit set after `m` steps
remains set after `m + n` steps. -/
theorem flood_bit_add_mono (p : Links) (m n t : ℕ)
    (h : (flood p m 1).testBit t = true) :
    (flood p (m + n) 1).testBit t = true := by
  induction n with
  | zero => simpa using h
  | succ k ih =>
    have h1 : (flood p (m + k + 1) 1).testBit t = true :=
      flood_bit_step_mono p (m + k) 1 t ih
    have heq : m + (k + 1) = m + k + 1 := Nat.add_assoc m k 1
    rwa [heq]

/-- Undirected edge relation: pairs occurring in either orientation in `p`. -/
def EdgeRel (p : Links) (a b : ℕ) : Prop := (a, b) ∈ p ∨ (b, a) ∈ p

/-- Grounded analysis of one fold step, in propositional form. -/
theorem fold_step_or {s a b t : ℕ} :
    (let mask := 2^a ||| 2^b
     if s &&& mask == 0 then s else s ||| mask).testBit t = true →
    s.testBit t = true ∨
    (∃ i, s.testBit i = true ∧ (i = a ∨ i = b) ∧ (t = a ∨ t = b) ∧ (a, b) = (a, b)) := by
  intro h
  by_cases h0 : (s &&& (2^a ||| 2^b)) == 0
  · left
    rw [if_pos h0] at h
    exact h
  · rw [if_neg h0, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hs | hm
    · exact Or.inl hs
    · right
      rw [Nat.testBit_or, Bool.or_eq_true] at hm
      have hne : (s &&& (2^a ||| 2^b)) ≠ 0 := by
        rw [beq_iff_eq] at h0
        exact h0
      have hbit : ∃ i, (s &&& (2^a ||| 2^b)).testBit i = true := by
        by_contra hc
        push Not at hc
        have hz : s &&& (2^a ||| 2^b) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi : ¬ (s &&& (2^a ||| 2^b)).testBit i = true := hc i
          cases hb : (s &&& (2^a ||| 2^b)).testBit i with
          | false => simp
          | true => exact absurd hb hi
        exact hne hz
      obtain ⟨i, hi⟩ := hbit
      rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hi
      obtain ⟨hsi, hmashi⟩ := hi
      have hia_or : i = a ∨ i = b := by
        rcases hmashi with h1 | h1
        · left
          by_contra hne'
          rw [Nat.testBit_two_pow] at h1
          exact hne' (of_decide_eq_true h1).symm
        · right
          by_contra hne'
          rw [Nat.testBit_two_pow] at h1
          exact hne' (of_decide_eq_true h1).symm
      have hta_or : t = a ∨ t = b := by
        rcases hm with h1 | h1
        · left
          by_contra hne'
          rw [Nat.testBit_two_pow] at h1
          exact hne' (of_decide_eq_true h1).symm
        · right
          by_contra hne'
          rw [Nat.testBit_two_pow] at h1
          exact hne' (of_decide_eq_true h1).symm
      exact ⟨i, hsi, hia_or, hta_or, rfl⟩

/-- Monotonicity of `EdgeRel` under inclusion of link lists. -/
theorem edgeRel_mono {p q : Links} (hsub : ∀ a b, (a, b) ∈ p → (a, b) ∈ q) :
    ∀ {x y : ℕ}, Relation.ReflTransGen (EdgeRel p) x y →
      Relation.ReflTransGen (EdgeRel q) x y := by
  intro x y hxy
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih' =>
    refine ih'.tail ?_
    rcases hstep with h1 | h1
    · exact Or.inl (hsub _ _ h1)
    · exact Or.inr (hsub _ _ h1)

theorem foldl_bit_grounded (p : Links) :
    ∀ (s : ℕ) (t : ℕ),
      (p.foldl (fun t e =>
        let mask := 2^e.1 ||| 2^e.2
        if t &&& mask == 0 then t else t ||| mask) s).testBit t = true →
      s.testBit t = true ∨ ∃ u, s.testBit u = true ∧ Relation.ReflTransGen (EdgeRel p) u t := by
  intro s t
  induction p generalizing s with
  | nil =>
    intro h
    exact Or.inl h
  | cons e es ih =>
    intro h
    simp only [List.foldl_cons] at h
    obtain ⟨a, b⟩ := e
    rcases ih _ h with hold | ⟨u, hu, hedge⟩
    · rcases fold_step_or hold with hs | ⟨i, hsi, hiab, htab, _⟩
      · exact Or.inl hs
      · right
        have hedge1 : Relation.ReflTransGen (EdgeRel ((a, b) :: es)) i t := by
          rcases hiab with rfl | rfl <;> rcases htab with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single (Or.inl (by simp))
          · exact Relation.ReflTransGen.single (Or.inr (by simp))
          · exact Relation.ReflTransGen.refl
        exact ⟨i, hsi, hedge1⟩
    · right
      -- `hu` is a bit of `s'`; apply the one-step grounded analysis to `s'`
      -- to recover the source of `u`
      rcases fold_step_or hu with hs | ⟨i, hsi, hiab, huab, _⟩
      · exact ⟨u, hs, edgeRel_mono (p := es) (fun a b h => List.mem_cons_of_mem _ h) hedge⟩
      · refine ⟨i, hsi, ?_⟩
        have hstep : Relation.ReflTransGen (EdgeRel ((a, b) :: es)) i u := by
          rcases hiab with rfl | rfl <;> rcases huab with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single (Or.inl (by simp))
          · exact Relation.ReflTransGen.single (Or.inr (by simp))
          · exact Relation.ReflTransGen.refl
        have htail : Relation.ReflTransGen (EdgeRel ((a, b) :: es)) u t :=
          edgeRel_mono (p := es) (fun a b h => List.mem_cons_of_mem _ h) hedge
        exact hstep.trans htail

/-- A bit set by `flood` from seed `1` is reachable from `0` via
`EdgeRel p`. -/
theorem flood_bit_reachable (p : Links) : ∀ n t,
    (flood p n 1).testBit t = true →
    Relation.ReflTransGen (EdgeRel p) 0 t := by
  intro n
  induction n with
  | zero =>
    intro t h
    have ht0 : t = 0 := by
      have h1 : (1 : ℕ).testBit t = true := h
      cases t with
      | zero => rfl
      | succ t' =>
        exfalso
        have h3 : (1 : ℕ).testBit (t' + 1) = false := by
          have hle : 1 < 2 ^ (t' + 1) := by
            have h2 : (1 : ℕ) < 2 := by omega
            have hpow : 2 ≤ 2 ^ (t' + 1) := by
              have h := Nat.one_le_pow (t' + 1) 2 (by omega)
              have h' : (2 : ℕ) ^ 1 ≤ 2 ^ (t' + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              omega
            omega
          rw [Nat.testBit]
          have hshr : 1 >>> (t' + 1) = 0 := by
            rw [Nat.shiftRight_eq_zero]
            exact hle
          rw [hshr]
          simp
        rw [h3] at h1
        exact absurd h1 (by simp)
    subst ht0
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro t h
    rw [flood_succ_last] at h
    have hfold := foldl_bit_grounded p (flood p k 1) t h
    rcases hfold with hseed | ⟨u, hu, hedge⟩
    · exact ih t hseed
    · exact (ih u hu).trans hedge

/-- Count family for a reflected chain: the count at `s` equals the count
at `w - s` in the original chain. -/
theorem count_mirror_flatten {p : Links} {w s : ℕ}
    (hB : ∀ u v : ℕ, (u, v) ∈ p → u ≤ w ∧ v ≤ w) (hs : s ≤ w) :
    ((p.map fun (u, v) => (w - u, w - v)).map fun e => [e.1, e.2]).flatten.count s
      = (p.map fun e => [e.1, e.2]).flatten.count (w - s) := by
  induction p with
  | nil => simp
  | cons e es ih =>
    cases e with
    | mk a b =>
      have hb : a ≤ w ∧ b ≤ w := hB a b List.mem_cons_self
      simp only [List.map_cons, List.flatten_cons, List.count_append]
      rw [ih (fun u v huv => hB u v (List.mem_cons_of_mem _ huv))]
      simp only [List.count_cons, beq_iff_eq]
      have hsub_a : (w - a = s) ↔ a = w - s := by
        constructor <;> intro hh <;> omega
      have hsub_b : (w - b = s) ↔ b = w - s := by
        constructor <;> intro hh <;> omega
      have hws : w - (w - s) = s := by omega
      by_cases h1 : w - a = s <;> by_cases h2 : w - b = s
      · have h3 : a = w - s := hsub_a.mp h1
        have h4 : b = w - s := hsub_b.mp h2
        simp only [h1, h2, h3, h4, hws, List.count_nil, ↓reduceIte]
      · have h3 : a = w - s := hsub_a.mp h1
        have h4 : ¬ b = w - s := fun hh => h2 (hsub_b.mpr hh)
        simp only [h1, h2, h3, h4, hws, List.count_nil, ↓reduceIte]
      · have h3 : ¬ a = w - s := fun hh => h1 (hsub_a.mpr hh)
        have h4 : b = w - s := hsub_b.mp h2
        simp only [h1, h2, h3, h4, hws, List.count_nil, ↓reduceIte]
      · have h3 : ¬ a = w - s := fun hh => h1 (hsub_a.mpr hh)
        have h4 : ¬ b = w - s := fun hh => h2 (hsub_b.mpr hh)
        simp only [h1, h2, h3, h4, hws, List.count_nil, ↓reduceIte]

/-- Every point occurs at most once in a `stage` chain (with count `0`
outside the bound). -/
theorem stage_count_le_one {A : ℕ} (x : Bits) (i : ℕ) (s : ℕ) :
    (((stage A x i).2.map fun e => [e.1, e.2]).flatten).count s ≤ 1 := by
  by_cases hs : s ≤ 2 * i
  · have h := stage_count_family (A := A) x i s hs
    rw [h]
    split <;> omega
  · have h0 : (((stage A x i).2.map fun e => [e.1, e.2]).flatten).count s = 0 := by
      rw [List.count_eq_zero, flatten_mem_iff]
      push Not
      intro u v huv
      have hb := (stage_bound x i).2 u v huv
      omega
    omega

/-- Every point occurs at most once in `rightLinks`. -/
theorem rightLinks_count_le_one {A : ℕ} (x : Bits) (s : ℕ) :
    (((rightLinks A x).map fun e => [e.1, e.2]).flatten).count s ≤ 1 := by
  set B := 2 * (A / 2) with hBdef
  have hB : ∀ u v : ℕ, (u, v) ∈ leftLinks A x.reverse →
      u ≤ B ∧ v ≤ B := (stage_bound x.reverse (A / 2)).2
  by_cases hs : s ≤ B
  · have heq : (((rightLinks A x).map fun e => [e.1, e.2]).flatten).count s
        = ((leftLinks A x.reverse).map fun e => [e.1, e.2]).flatten.count (B - s) := by
      unfold rightLinks
      exact count_mirror_flatten hB hs
    rw [heq]
    exact stage_count_le_one x.reverse (A / 2) _
  · have h0 : (((rightLinks A x).map fun e => [e.1, e.2]).flatten).count s = 0 := by
      rw [List.count_eq_zero, flatten_mem_iff]
      push Not
      intro u v huv
      unfold rightLinks at huv
      obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp huv
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hbb := hB a b hab
      omega
    omega

/-- If `i` is reachable from `0` under `EdgeRel p`, then `i = 0` or `i` is
an endpoint of some edge in `p`. -/
theorem reachable_zero_mem {p : Links} {i : ℕ}
    (hrel : Relation.ReflTransGen (EdgeRel p) 0 i) :
    i = 0 ∨ ∃ u v, (u, v) ∈ p ∧ (i = u ∨ i = v) := by
  induction hrel with
  | refl => exact Or.inl rfl
  | tail htail hstep ih =>
    rcases hstep with h1 | h1
    · exact Or.inr ⟨_, _, h1, Or.inr rfl⟩
    · exact Or.inr ⟨_, _, h1, Or.inl rfl⟩

/-- Bits at or beyond `w` remain false when every edge endpoint of `p` is
below `w`. -/
theorem flood_bit_false_of_ge {p : Links} {w : ℕ} (hw : 0 < w)
    (hfb : ∀ e ∈ p, e.1 < w ∧ e.2 < w) (n i : ℕ) (hi : w ≤ i) :
    (flood p n 1).testBit i = false := by
  by_contra htrue
  have h1 : (flood p n 1).testBit i = true := by
    cases hb : (flood p n 1).testBit i with
    | false => exact absurd hb htrue
    | true => rfl
  have hrel := flood_bit_reachable p n i h1
  rcases reachable_zero_mem hrel with hi0 | ⟨u, v, huv, huv_or⟩
  · omega
  · have hb := hfb (u, v) huv
    rcases huv_or with hiu | hiv <;> omega

/-- The flood result is full (`2^w - 1`) if and only if every bit below
`w` is set. -/
theorem flood_full_iff {p : Links} {w : ℕ} (hw : 0 < w) (n : ℕ)
    (hfb : ∀ e ∈ p, e.1 < w ∧ e.2 < w) :
    (flood p n 1 == 2 ^ w - 1) = true ↔ ∀ t < w, (flood p n 1).testBit t = true := by
  constructor
  · intro h t ht
    have h1 : flood p n 1 = 2 ^ w - 1 := beq_iff_eq.mp h
    rw [h1, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < w
    · rw [h i hi, Nat.testBit_two_pow_sub_one]
      simp [hi]
    · have hfalse := flood_bit_false_of_ge hw hfb n i (by omega)
      rw [hfalse, Nat.testBit_two_pow_sub_one]
      simp [hi]

theorem boundary_reverse (A : ℕ) : (boundary A).reverse = boundary A := by
  unfold boundary
  rw [List.reverse_replicate]

theorem boundary_stage_false (A : ℕ) (i : ℕ) :
    (boundary A)[2 * i + A % 2]?.getD false = false := by
  unfold boundary
  rw [List.getElem?_replicate]
  by_cases h : 2 * i + A % 2 < 2 * A - 1
  · simp [h]
  · simp [h]

theorem boundary_stage_links (A : ℕ) : ∀ i : ℕ,
    stage A (boundary A) i =
      (2 * i, (List.range i).map fun k => (2 * i - 1 - k, k)) := by
  intro i
  induction i with
  | zero => simp [stage]
  | succ i ih =>
    have hstep : stage A (boundary A) (i + 1) =
        (if (boundary A)[2 * i + A % 2]?.getD false then 0 else 2 * (i + 1),
         ((stage A (boundary A) i).1 + 1,
          if (boundary A)[2 * i + A % 2]?.getD false then 2 * (i + 1) else 0) ::
          (stage A (boundary A) i).2.map fun (u, v) => (u + 1, v + 1)) := rfl
    have hbit := boundary_stage_false A i
    rw [hstep, ih]
    rw [if_neg (by simpa using hbit), if_neg (by simpa using hbit)]
    apply Prod.ext
    · simp only []
    · simp only []
      have hmap : ((List.range i).map fun k => (2 * i - 1 - k, k)).map
            (fun (u, v) => (u + 1, v + 1))
          = (List.range i).map (fun k => (2 * i + 1 - (k + 1), k + 1)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k hk
        have hk' : k < i := List.mem_range.mp hk
        apply Prod.ext <;> simp only [Function.comp_apply] <;> omega
      rw [hmap, List.range_succ]
      simp only [List.map_append]
      apply List.ext_getElem
      · simp
      · intro idx hidx1 hidx2
        simp only [List.length_cons, List.length_map, List.length_range,
          List.length_append, List.length_singleton] at hidx1 hidx2
        by_cases hidx0 : idx = 0
        · subst hidx0
          by_cases hi0 : i = 0
          · subst hi0
            simp only [List.getElem_cons_zero, List.getElem_append, List.getElem_map,
              List.getElem_range, List.length_map, List.length_range, List.length_nil]
            rw [dif_neg (by simp : ¬ (0 : ℕ) < 0)]
            simp only [List.getElem_singleton]
          · simp only [List.getElem_cons_zero, List.getElem_append, List.getElem_map,
              List.getElem_range, List.length_map, List.length_range]
            rw [dif_pos (by omega : (0 : ℕ) < i)]
            apply Prod.ext <;> simp only [] <;> omega
        · obtain ⟨j, rfl⟩ : ∃ j, idx = j + 1 := ⟨idx - 1, by omega⟩
          simp only [List.getElem_cons_succ]
          have hji : j + 1 < i + 1 := by omega
          have hji2 : j < i := by omega
          simp only [List.getElem_append, List.getElem_map, List.getElem_range,
            List.length_map, List.length_range]
          by_cases hj : j + 1 < i
          · rw [dif_pos hj]
            apply Prod.ext <;> simp only [] <;> omega
          · have hje : j + 1 = i := by omega
            rw [dif_neg hj]
            subst hje
            simp only [List.getElem_singleton]
            apply Prod.ext <;> simp only [] <;> omega

theorem leftLinks_boundary (A : ℕ) :
    leftLinks A (boundary A)
      = (List.range (A / 2)).map (fun k => (2 * (A / 2) - 1 - k, k)) := by
  unfold leftLinks
  rw [boundary_stage_links]

theorem rightLinks_boundary (A : ℕ) :
    rightLinks A (boundary A)
      = (List.range (A / 2)).map (fun k => (k + 1, 2 * (A / 2) - k)) := by
  unfold rightLinks
  simp only []
  rw [boundary_reverse, leftLinks_boundary]
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk' : k < A / 2 := List.mem_range.mp hk
  apply Prod.ext <;> simp only [Function.comp_apply] <;> omega

/-- Unified edge description of the two boundary chains. -/
theorem boundary_edges (A : ℕ) :
    rightLinks A (boundary A) ++ leftLinks A (boundary A)
      = ((List.range (A / 2)).map (fun k => (k + 1, 2 * (A / 2) - k))) ++
        ((List.range (A / 2)).map (fun k => (2 * (A / 2) - 1 - k, k))) := by
  rw [rightLinks_boundary, leftLinks_boundary]

/-- Flood from the boundary chains is full: the alternating chain
`0, 2*i - 1, 2, 2*i - 3, 4, ...` (meeting at the center and then
returning through `1, 2*i`) covers every point within `2*i + 1` steps.
The induction on `m` reaches `{2*j : j <= m} U {2*i - 1 - 2*j : j <= m}`
together with the points near the center after `2*m + 1` steps. -/
theorem boundary_flood_full (A : ℕ) {hA : 2 ≤ A} :
    compat A (boundary A) (boundary A) = true := by
  unfold compat joins
  set i := A / 2 with hidef
  set p := rightLinks A (boundary A) ++ leftLinks A (boundary A) with hpdef
  have hfb : ∀ e ∈ p, e.1 < 2 * i + 1 ∧ e.2 < 2 * i + 1 := by
    intro e he
    rw [hpdef, List.mem_append] at he
    rcases he with he | he
    · rw [rightLinks_boundary] at he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      have hk' : k < i := List.mem_range.mp hk
      constructor <;> omega
    · rw [leftLinks_boundary] at he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      have hk' : k < i := List.mem_range.mp hk
      constructor <;> omega
  apply (flood_full_iff (w := 2 * i + 1) (by omega) (2 * i + 1) hfb).mpr
  intro t ht
  have hedgesL : ∀ k < i, (2 * i - 1 - k, k) ∈ p := by
    intro k hk
    rw [hpdef, List.mem_append]
    right
    rw [leftLinks_boundary]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have hedgesR : ∀ k < i, (k + 1, 2 * i - k) ∈ p := by
    intro k hk
    rw [hpdef, List.mem_append]
    left
    rw [rightLinks_boundary]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have h0 : ∀ n, (flood p n 1).testBit 0 = true := by
    intro n
    have h1 : (1 : ℕ).testBit 0 = true := by decide
    exact flood_bit_mono p n 1 0 h1
  have hopL : ∀ k < i, ∀ n : ℕ,
      (flood p n 1).testBit k = true →
      (flood p (n + 1) 1).testBit (2 * i - 1 - k) = true := by
    intro k hk n hn
    exact flood_edge_symm p n k (2 * i - 1 - k) (hedgesL k hk) hn
  have hopR : ∀ k, k + 1 < i → ∀ n : ℕ,
      (flood p n 1).testBit (2 * i - 1 - k) = true →
      (flood p (n + 1) 1).testBit (k + 2) = true := by
    intro k hk n hn
    have he : (k + 2, 2 * i - 1 - k) ∈ p := by
      have he2 := hedgesR (k + 1) hk
      have hcc1 : k + 1 + 1 = k + 2 := rfl
      have hcc2 : 2 * i - (k + 1) = 2 * i - 1 - k := by omega
      rw [hcc1, hcc2] at he2
      exact he2
    exact flood_edge_symm p n (2 * i - 1 - k) (k + 2) he hn
  have hi1 : 1 <= i := by omega
  -- Edge 1: `2*j` is joined to `2*i - 1 - 2*j` by an L-edge (the two
  -- orientations are mutually exclusive; exactly one holds).
  have edgeL : ∀ j : ℕ, j < i →
      (2 * i - 1 - 2 * j, 2 * j) ∈ p ∨ (2 * j, 2 * i - 1 - 2 * j) ∈ p := by
    intro j hj
    by_cases hcase : 2 * j < i
    · exact Or.inl (hedgesL (2 * j) hcase)
    · right
      have hb : 2 * i - 1 - 2 * j < i := by omega
      have he := hedgesL (2 * i - 1 - 2 * j) hb
      have hcc : 2 * i - 1 - (2 * i - 1 - 2 * j) = 2 * j := by omega
      rwa [hcc] at he
  -- Edge 2: `2*i - 1 - 2*j` is joined to `2*j + 2` by an R-edge (the two
  -- orientations are mutually exclusive; exactly one holds).
  have edgeR : ∀ j : ℕ, j < i →
      (2 * j + 2, 2 * i - 1 - 2 * j) ∈ p ∨ (2 * i - 1 - 2 * j, 2 * j + 2) ∈ p := by
    intro j hj
    by_cases hcase : 2 * j + 1 < i
    · left
      have he := hedgesR (2 * j + 1) hcase
      have hcc2 : 2 * i - (2 * j + 1) = 2 * i - 1 - 2 * j := by omega
      rwa [hcc2] at he
    · right
      have hb1 : 2 * i - 1 - 2 * j - 1 < i := by omega
      have he := hedgesR (2 * i - 1 - 2 * j - 1) hb1
      have hcc1 : 2 * i - 1 - 2 * j - 1 + 1 = 2 * i - 1 - 2 * j := by omega
      have hcc2 : 2 * i - (2 * i - 1 - 2 * j - 1) = 2 * j + 2 := by omega
      rwa [hcc1, hcc2] at he
  -- Alternating-chain induction (one hop per step, total length `2*i`):
  -- even part: bit `2*j` at step `2*j`; odd part: bit `2*i - 1 - 2*j` at
  -- step `2*j + 1` (for `j < i`).
  have key : ∀ j : ℕ, j ≤ i →
      (flood p (2 * j) 1).testBit (2 * j) = true ∧
      (j < i → (flood p (2 * j + 1) 1).testBit (2 * i - 1 - 2 * j) = true) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · have h1 : (1 : ℕ).testBit 0 = true := by decide
        exact h1
      · intro _
        have h0 : (flood p (2 * 0) 1).testBit (2 * 0) = true := by
          have h1 : (1 : ℕ).testBit 0 = true := by decide
          exact h1
        rcases edgeL 0 (by omega) with he | he
        · exact flood_edge_symm p (2 * 0) (2 * 0) (2 * i - 1 - 2 * 0) he h0
        · exact flood_edge p (2 * 0) (2 * 0) (2 * i - 1 - 2 * 0) he h0
    | succ j ih =>
      have hj1 : j ≤ i := by omega
      have hjlt : j < i := by omega
      obtain ⟨ihEven, ihOddImp⟩ := ih hj1
      have ihOdd := ihOddImp hjlt
      have hEven : (flood p (2 * (j + 1)) 1).testBit (2 * (j + 1)) = true := by
        rcases edgeR j hjlt with he | he
        · exact flood_edge_symm p (2 * j + 1) (2 * i - 1 - 2 * j) (2 * j + 2) he ihOdd
        · exact flood_edge p (2 * j + 1) (2 * i - 1 - 2 * j) (2 * j + 2) he ihOdd
      refine ⟨hEven, ?_⟩
      intro hj1lt
      rcases edgeL (j + 1) hj1lt with he | he
      · exact flood_edge_symm p (2 * (j + 1)) (2 * (j + 1)) (2 * i - 1 - 2 * (j + 1)) he hEven
      · exact flood_edge p (2 * (j + 1)) (2 * (j + 1)) (2 * i - 1 - 2 * (j + 1)) he hEven
  -- Cover: every `t < 2*i + 1` is an even or odd point of the chain;
  -- monotonicity extends this to `2*i + 1` steps.
  have hmono_to : ∀ m s : ℕ, m ≤ 2 * i + 1 →
      (flood p m 1).testBit s = true → (flood p (2 * i + 1) 1).testBit s = true := by
    intro m s hm hs
    have hmono := flood_bit_add_mono p m (2 * i + 1 - m) s hs
    have heq : m + (2 * i + 1 - m) = 2 * i + 1 := by omega
    rwa [heq] at hmono
  -- parity split via t % 2 (Even/Odd may be out of scope under ConjAW_Spec imports)
  by_cases ht_even : t % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * j := ⟨t / 2, by omega⟩
    have hjle : j ≤ i := by omega
    exact hmono_to (2 * j) (2 * j) (by omega) (key j hjle).1
  · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
    have hslt : s < i := by omega
    have hodd := (key (i - 1 - s) (by omega)).2 (by omega)
    have hpt : 2 * i - 1 - 2 * (i - 1 - s) = 2 * s + 1 := by omega
    rw [hpt] at hodd
    exact hmono_to (2 * (i - 1 - s) + 1) (2 * s + 1) (by omega) hodd

end ConjAW
