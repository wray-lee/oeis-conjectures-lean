module

public import Proofs.Wordle.Cubic

/-!
# Many strategies tie with the cyclic shift when more guesses are allowed

Let `S` be a cyclic strategy of length `n` which uses the cyclic shift on every wrong set with more
than `K` elements.  If `r ≤ n` and `K (n - r + (K - 1) (K - 2) / 2) < n`, then `S` and the cyclic
shift solve exactly the same secrets within `r` guesses.
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

open Finset

variable {n : ℕ} (S : Strategy n) (π : Equiv.Perm (Fin n))

/-- One round against the secret `π`. -/
noncomputable def next (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  g * move S (incorrectPositions g π)

lemma iterGuess_eq_iterate (t : ℕ) : S.iterGuess π t = (next S π)^[t] 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Strategy.iterGuess_succ, Function.iterate_succ_apply', ← ih, Strategy.step_eq_stepBy,
      stepBy_eq_mul]
    rfl

lemma val_sub_fin (a b : Fin n) :
    (a - b).val = if b ≤ a then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · have := Fin.lt_def.mp (not_le.mp h)
    have := b.isLt
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega

/-- No element of `W` lies strictly between the cyclic predecessor of `x` and `x`. -/
lemma dist_cyclePred_le {W : Finset (Fin n)} (hW : 2 ≤ W.card) {x q : Fin n} (hx : x ∈ W)
    (hq : q ∈ W) (hne : q ≠ cyclePred W x) :
    (x - cyclePred W x).val ≤ (q - cyclePred W x).val := by
  have hxy : cyclePred W x ≠ x := cyclePred_ne_self hW hx
  have hy : cyclePred W x ∈ W := cyclePred_mem hx
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_ge q x with h' | h'
    · have hqy := le_cyclePred_of_lt hW hx hq h'
      have hqy' : q < cyclePred W x := lt_of_le_of_ne hqy hne
      rw [val_sub_fin, val_sub_fin, ite_eq_left h.le, ite_eq_right (not_le.mpr hqy')]
      have := Fin.lt_def.mp h
      have := (cyclePred W x).isLt
      have := x.isLt
      omega
    · have := Fin.le_def.mp h'
      have := Fin.lt_def.mp h
      rw [val_sub_fin, val_sub_fin, ite_eq_left h.le, ite_eq_left (h.le.trans h')]
      omega
  · have hmin : ∀ w ∈ W, x ≤ w := by
      intro w hw
      by_contra hwx
      exact lt_asymm h (cyclePred_lt_of_exists_lt hW hx ⟨w, hw, not_le.mp hwx⟩)
    have hqy : q < cyclePred W x := lt_of_le_of_ne (le_cyclePred_of_min hW hx hmin hq) hne
    have := Fin.lt_def.mp h
    have := Fin.lt_def.mp hqy
    have := Fin.le_def.mp (hmin q hq)
    have := (cyclePred W x).isLt
    rw [val_sub_fin, val_sub_fin, ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr hqy)]
    omega

/-- The wrong entry at position `x` has its destination among the wrong positions. -/
lemma dest_mem (g : Equiv.Perm (Fin n)) {x : Fin n} (hx : x ∈ incorrectPositions g π) :
    π.symm (g x) ∈ incorrectPositions g π ∧ π.symm (g x) ≠ x := by
  rw [mem_incorrectPositions_iff] at hx
  have hne : π.symm (g x) ≠ x := fun h ↦ hx (by rw [← h, Equiv.apply_symm_apply, h])
  refine ⟨?_, hne⟩
  rw [mem_incorrectPositions_iff, Equiv.apply_symm_apply]
  exact fun h ↦ hne (g.injective h)

/-- Along the cyclic shift the forward distance of a wrong entry drops at every round. -/
lemma dist_add_le (t : ℕ) {x : Fin n}
    (hx : x ∈ incorrectPositions ((next (cyclicShift n) π)^[t] 1) π) :
    (π.symm ((next (cyclicShift n) π)^[t] 1 x) - x).val + t + 1 ≤ n := by
  induction t generalizing x with
  | zero =>
    have := (π.symm ((next (cyclicShift n) π)^[0] 1 x) - x).isLt
    omega
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hx ⊢
    set g := (next (cyclicShift n) π)^[t] 1 with hg
    set W := incorrectPositions g π with hW
    set m := move (cyclicShift n) W with hm
    have hn : next (cyclicShift n) π g = g * m := rfl
    rw [hn] at hx ⊢
    have hC := (cyclicShift_isCyclic n).isDeranged
    have hxW : x ∈ W := by
      by_contra h
      have h1 : g x = π x := by
        by_contra h'
        exact h (mem_incorrectPositions_iff.mpr h')
      rw [mem_incorrectPositions_iff, Equiv.Perm.mul_apply, hm, move_notMem _ _ h] at hx
      exact hx h1
    have hW2 : 2 ≤ W.card := by
      have h1 : W.card ≠ 1 := card_incorrectPositions_ne_one _ _
      have := card_pos.mpr ⟨x, hxW⟩
      omega
    have hy : m x ∈ W := move_mem _ W hxW
    have hyx : m x = cyclePred W x := move_cyclicShift W hxW
    have hq := dest_mem π g hy
    have hqx : π.symm (g (m x)) ≠ x := by
      intro h
      rw [mem_incorrectPositions_iff, Equiv.Perm.mul_apply] at hx
      apply hx
      have := congrArg π h
      rwa [Equiv.apply_symm_apply] at this
    have h1 := ih hy
    have h2 := dist_cyclePred_le hW2 hxW hq.1 (hyx ▸ hq.2)
    rw [← hyx] at h2
    have h3 : x ≠ m x := Ne.symm (move_ne _ hC hW2 hxW)
    rw [Equiv.Perm.mul_apply]
    set q := π.symm (g (m x))
    have h4 : (q - x).val + (x - m x).val = (q - m x).val := by
      have := q.isLt
      have := x.isLt
      have := (m x).isLt
      simp only [val_sub_fin, Fin.le_def] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    have h5 : 0 < (x - m x).val := by
      have := Fin.val_ne_of_ne h3
      have := x.isLt
      have := (m x).isLt
      rw [val_sub_fin]
      split_ifs with h <;> simp only [Fin.le_def] at h <;> omega
    omega

/-- The forward distances of all wrong entries add up to at least `n`. -/
lemma le_sum_dist (g : Equiv.Perm (Fin n)) (hg : (incorrectPositions g π).Nonempty) :
    n ≤ ∑ x ∈ incorrectPositions g π, (π.symm (g x) - x).val := by
  set W := incorrectPositions g π with hW
  obtain ⟨x0, hx0⟩ := hg
  have : NeZero n := ⟨by have := x0.isLt; omega⟩
  have hmap : W.map (g.trans π.symm).toEmbedding = W := by
    refine eq_of_subset_of_card_le (fun y hy ↦ ?_) (card_map _).ge
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact (dest_mem π g hx).1
  have h0 : ∑ x ∈ W, (π.symm (g x) - x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    conv_rhs => rw [← hmap, sum_map]
    rfl
  have h1 : (∑ x ∈ W, (π.symm (g x) - x).val) % n = 0 := by
    open Fin.CommRing in
    have e : ((∑ x ∈ W, (π.symm (g x) - x).val : ℕ) : Fin n) = 0 := by
      rw [Nat.cast_sum, ← h0]
      exact sum_congr rfl fun x _ ↦ Fin.cast_val_eq_self _
    have := congrArg Fin.val e
    rwa [Fin.val_natCast, Fin.val_zero] at this
  have h2 : 0 < ∑ x ∈ W, (π.symm (g x) - x).val := by
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x0, hx0, Nat.pos_of_ne_zero fun h ↦ ?_⟩
    have : π.symm (g x0) - x0 = 0 := Fin.ext (by rw [h, Fin.val_zero])
    exact (dest_mem π g hx0).2 (sub_eq_zero.mp this)
  exact Nat.le_of_dvd h2 (Nat.dvd_of_mod_eq_zero h1)

/-- The number of further rounds which suffices for `k` wrong entries. -/
def bound (k : ℕ) : ℕ := if k = 0 then 0 else 1 + (k - 1) * (k - 2) / 2

lemma bound_mono : Monotone bound := by
  intro a b h
  unfold bound
  split_ifs with ha hb
  · omega
  · omega
  · omega
  · have := Nat.mul_le_mul (Nat.sub_le_sub_right h 1) (Nat.sub_le_sub_right h 2)
    omega

lemma bound_step {k : ℕ} (hk : 3 ≤ k) : k - 2 + bound (k - 1) = bound k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
  simp only [bound, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), e,
    Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
  omega

lemma le_bound {k : ℕ} (hk : 2 ≤ k) : k - 1 ≤ bound k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := bound_step (k := k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at this ⊢
    omega

/-- A cycle moves any wrong position onto any other within fewer than `|W|` steps. -/
lemma exists_pow_move (hS : S.IsCyclic) {W : Finset (Fin n)} (hW : 2 ≤ W.card) {x q : Fin n}
    (hx : x ∈ W) (hq : q ∈ W) : ∃ e < W.card, (move S W ^ e) q = x := by
  have hkn : W.card ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n)
  obtain ⟨hc, hs⟩ := hS W.card hW hkn
  set s := S.component W.card (by omega) hkn with hsdef
  set f := W.orderEmbOfFin rfl with hf
  have himg : univ.image f = W := image_orderEmbOfFin_univ W rfl
  have hm : ∀ j, move S W (f j) = f (s⁻¹ j) := by
    intro j
    have := move_image S (by omega) hkn f f.strictMono j
    rwa [himg] at this
  have hpow : ∀ e j, (move S W ^ e) (f j) = f ((s⁻¹ ^ e) j) := by
    intro e j
    induction e with
    | zero => rfl
    | succ e ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hm]
  obtain ⟨a, ha⟩ : ∃ a, f a = q := by
    rw [← himg] at hq
    simpa using hq
  obtain ⟨b, hb⟩ : ∃ b, f b = x := by
    rw [← himg] at hx
    simpa using hx
  have hmem : ∀ j, s⁻¹ j ≠ j := by
    intro j
    rw [← Equiv.Perm.mem_support, Equiv.Perm.support_inv, hs]
    exact mem_univ _
  obtain ⟨i, hi⟩ := hc.inv.exists_pow_eq (hmem a) (hmem b)
  have ho : orderOf s⁻¹ = W.card := by
    rw [hc.inv.orderOf, Equiv.Perm.support_inv, hs, card_univ, Fintype.card_fin]
  refine ⟨i % W.card, Nat.mod_lt _ (by omega), ?_⟩
  have e : s⁻¹ ^ (i % W.card) = s⁻¹ ^ i :=
    (congrArg (fun k ↦ s⁻¹ ^ (i % k)) ho.symm).trans (pow_mod_orderOf _ _)
  rw [← ha, hpow, e, hi, hb]

/-- Every cyclic strategy solves `k` wrong entries within `bound k` further rounds. -/
lemma exists_solve (hS : S.IsCyclic) (g : Equiv.Perm (Fin n)) :
    ∃ e ≤ bound (incorrectPositions g π).card, (next S π)^[e] g = π := by
  induction hk : (incorrectPositions g π).card using Nat.strong_induction_on generalizing g with
  | _ k ih =>
    set W := incorrectPositions g π with hW
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [← hk, card_eq_zero, hW, incorrectPositions_eq_empty_iff] at h0
      exact h0
    have hk2 : 2 ≤ k := by
      have : W.card ≠ 1 := card_incorrectPositions_ne_one _ _
      omega
    set m := move S W with hm
    have hfix : ∀ i x, x ∉ W → (m ^ i) x = x := fun i x hx ↦
      Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (move_notMem S W hx) i
    have hsub : ∀ i, incorrectPositions (g * m ^ i) π ⊆ W := by
      intro i x hx
      by_contra h
      have h1 : g x = π x := by
        by_contra h'
        exact h (mem_incorrectPositions_iff.mpr h')
      rw [mem_incorrectPositions_iff, Equiv.Perm.mul_apply, hfix i x h] at hx
      exact hx h1
    have hreach : ∀ q ∈ W, ∃ e < k, (g * m ^ e) q = π q := by
      intro q hq
      have hx : g.symm (π q) ∈ W := by
        rw [hW, mem_incorrectPositions_iff, Equiv.apply_symm_apply]
        intro h
        have h' := π.injective h
        rw [mem_incorrectPositions_iff, ← Equiv.apply_symm_apply g (π q), ← h'] at hq
        exact hq rfl
      obtain ⟨e, he, h⟩ := exists_pow_move S hS (hk ▸ hk2) hx hq
      refine ⟨e, hk ▸ he, ?_⟩
      rw [Equiv.Perm.mul_apply, hm, h, Equiv.apply_symm_apply]
    obtain ⟨q0, hq0⟩ : W.Nonempty := card_pos.mp (by omega)
    have hex : ∃ j, incorrectPositions (g * m ^ j) π ≠ W := by
      obtain ⟨e, -, h⟩ := hreach q0 hq0
      refine ⟨e, fun hc ↦ ?_⟩
      rw [← hc, mem_incorrectPositions_iff] at hq0
      exact hq0 h
    classical
    set j := Nat.find hex with hj
    have hjk : j < k := by
      obtain ⟨e, he, h⟩ := hreach q0 hq0
      refine lt_of_le_of_lt (Nat.find_min' hex fun hc ↦ ?_) he
      rw [← hc, mem_incorrectPositions_iff] at hq0
      exact hq0 h
    have hiter : ∀ i ≤ j, (next S π)^[i] g = g * m ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ihi =>
        intro hi
        have hW' : incorrectPositions (g * m ^ i) π = W :=
          not_not.mp (Nat.find_min hex (by omega : i < j))
        rw [Function.iterate_succ_apply', ihi (by omega), next, hW', pow_succ, mul_assoc]
    set g' := g * m ^ j with hg'
    have hlt : (incorrectPositions g' π).card < k :=
      hk ▸ card_lt_card ((hsub j).ssubset_of_ne (Nat.find_spec hex))
    obtain ⟨e, he, h⟩ := ih _ hlt g' rfl
    refine ⟨e + j, ?_, by rw [Function.iterate_add_apply, hiter j le_rfl, h]⟩
    rcases (incorrectPositions g' π).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · rw [h0, card_empty] at he
      have := le_bound hk2
      simp only [bound, ↓reduceIte] at he
      omega
    · have hqW : q ∈ W := hsub j hq
      obtain ⟨e', he', h'⟩ := hreach q hqW
      have hje : j < e' := by
        by_contra hc
        rcases (not_lt.mp hc).lt_or_eq with hc | hc
        · have hW' : incorrectPositions (g * m ^ e') π = W := not_not.mp (Nat.find_min hex hc)
          rw [← hW', mem_incorrectPositions_iff] at hqW
          exact hqW h'
        · rw [hg', ← hc, mem_incorrectPositions_iff] at hq
          exact hq h'
      have h2 : 2 ≤ (incorrectPositions g' π).card := by
        have : (incorrectPositions g' π).card ≠ 1 := card_incorrectPositions_ne_one _ _
        have := card_pos.mpr ⟨q, hq⟩
        omega
      have h3 := bound_mono (show (incorrectPositions g' π).card ≤ k - 1 by omega)
      have := bound_step (k := k) (by omega)
      omega

variable {K r : ℕ}

/-- Strategies which differ from the cyclic shift only on wrong sets with at most `K` elements
solve the same secrets within `r` guesses as the cyclic shift. -/
theorem solved_iff_cyclicShift (hS : S.IsCyclic)
    (hK : ∀ k (h1 : 1 ≤ k) (hk : k ≤ n), K < k → S.component k h1 hk = finRotate k)
    (hr : r ≤ n) (h : K * (n - r + (K - 1) * (K - 2) / 2) < n) :
    (∃ t < r, S.iterGuess π t = π) ↔ ∃ t < r, (cyclicShift n).iterGuess π t = π := by
  classical
  simp only [iterGuess_eq_iterate]
  set C := cyclicShift n with hCdef
  have hCc : C.IsCyclic := cyclicShift_isCyclic n
  set P : ℕ → Prop := fun t ↦ (incorrectPositions ((next C π)^[t] 1) π).card ≤ K with hP
  have hmove : ∀ g, K < (incorrectPositions g π).card → next S π g = next C π g := by
    intro g hg
    set W := incorrectPositions g π with hW
    have hkn : W.card ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n)
    have h1 : 1 ≤ W.card := by omega
    have : move S W = move C W := by
      unfold move Strategy.stepBy
      rw [dite_eq_left h1, dite_eq_left h1, hK W.card h1 hkn hg, hCdef, cyclicShift_component]
    rw [next, next, ← hW, this]
  have hagree : ∀ t, (∀ i < t, ¬ P i) → (next S π)^[t] 1 = (next C π)^[t] 1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih fun i hi ↦ ht i (by omega)]
      exact hmove _ (not_le.mp (ht t (by omega)))
  have hsolved : ∀ g : Equiv.Perm (Fin n), g = π → (incorrectPositions g π).card ≤ K := by
    intro g hg
    rw [(incorrectPositions_eq_empty_iff g π).mpr hg, card_empty]
    omega
  have key : (∃ t, t < r ∧ P t) → ∀ T : Strategy n, T.IsCyclic →
      (∀ t, (∀ i < t, ¬ P i) → (next T π)^[t] 1 = (next C π)^[t] 1) →
      ∃ t < r, (next T π)^[t] 1 = π := by
    rintro ⟨t1, ht1, hPt1⟩ T hT hTa
    have hex : ∃ t, P t := ⟨t1, hPt1⟩
    set t0 := Nat.find hex with ht0
    have ht0r : t0 < r := lt_of_le_of_lt (Nat.find_min' hex hPt1) ht1
    have hP0 : P t0 := Nat.find_spec hex
    set g := (next C π)^[t0] 1 with hg
    have hgT : (next T π)^[t0] 1 = g := hTa t0 fun i hi ↦ Nat.find_min hex hi
    set k := (incorrectPositions g π).card with hk
    have hkK : k ≤ K := hP0
    obtain ⟨e, he, hsol⟩ := exists_solve T π hT g
    rw [← hk] at he
    refine ⟨e + t0, ?_, by rw [Function.iterate_add_apply, hgT, hsol]⟩
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0] at he
      simp only [bound, ↓reduceIte] at he
      omega
    by_contra hc
    have hne : (incorrectPositions g π).Nonempty := card_pos.mp (hk ▸ hpos)
    have hsum := le_sum_dist π g hne
    have hle : ∑ x ∈ incorrectPositions g π, (π.symm (g x) - x).val
        ≤ k * (n - r + (K - 1) * (K - 2) / 2) := by
      rw [hk, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx ↦ ?_
      have h1 := dist_add_le π t0 (x := x) (hg ▸ hx)
      rw [← hCdef, ← hg] at h1
      have h2 := he.trans (bound_mono hkK)
      have h3 : bound K ≤ 1 + (K - 1) * (K - 2) / 2 := by
        unfold bound
        split_ifs <;> omega
      omega
    have := Nat.mul_le_mul_right (n - r + (K - 1) * (K - 2) / 2) hkK
    omega
  have hex : ∀ T : Strategy n,
      (∀ t, (∀ i < t, ¬ P i) → (next T π)^[t] 1 = (next C π)^[t] 1) →
      (∃ t < r, (next T π)^[t] 1 = π) → ∃ t, t < r ∧ P t := by
    rintro T hTa ⟨t, ht, hsol⟩
    by_cases hc : ∀ i < t, ¬ P i
    · exact ⟨t, ht, hsolved _ (by rw [← hTa t hc]; exact hsol)⟩
    · push Not at hc
      obtain ⟨i, hi, hPi⟩ := hc
      exact ⟨i, by omega, hPi⟩
  constructor
  · intro hs
    exact key (hex S hagree hs) C hCc fun _ _ ↦ rfl
  · intro hs
    exact key (hex C (fun _ _ ↦ rfl) hs) S hS hagree

/-- `WinsIn` form: solved within `r` guesses. -/
lemma exists_winsIn_le_iff (r : ℕ) :
    (∃ k ≤ r, S.WinsIn π k) ↔ ∃ t < r, S.iterGuess π t = π := by
  classical
  constructor
  · rintro ⟨k, hk, h1, h2, -⟩
    exact ⟨k - 1, by omega, h2⟩
  · rintro ⟨t, ht, h⟩
    have hex : ∃ t, S.iterGuess π t = π := ⟨t, h⟩
    have hle := Nat.find_min' hex h
    refine ⟨Nat.find hex + 1, by omega, by omega, Nat.find_spec hex, fun u hu1 hu ↦ ?_⟩
    exact Nat.find_min hex (show u - 1 < Nat.find hex by omega)

/-- The numbers of secrets solved within `r` guesses agree. -/
theorem card_solved_eq_cyclicShift (hS : S.IsCyclic)
    (hK : ∀ k (h1 : 1 ≤ k) (hk : k ≤ n), K < k → S.component k h1 hk = finRotate k)
    (hr : r ≤ n) (h : K * (n - r + (K - 1) * (K - 2) / 2) < n) :
    Nat.card {π : Equiv.Perm (Fin n) // ∃ k ≤ r, S.WinsIn π k} =
      Nat.card {π : Equiv.Perm (Fin n) // ∃ k ≤ r, (cyclicShift n).WinsIn π k} :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun π ↦ by
    rw [exists_winsIn_le_iff, exists_winsIn_le_iff, solved_iff_cyclicShift S π hS hK hr h]

/-- The cyclic shift with the component of size three reversed. -/
def reverseThree (n : ℕ) : Strategy n where
  component k _ _ := if k = 3 then (finRotate k)⁻¹ else finRotate k

/-- For `n ≥ 7` a third strategy solves as many secrets within `n - 1` guesses as the cyclic
shift. -/
theorem reverseThree_tie (hn : 7 ≤ n) :
    reverseThree n ≠ cyclicShift n ∧ reverseThree n ≠ allCyclicShiftLeft n ∧
      Nat.card {π : Equiv.Perm (Fin n) // ∃ k ≤ n - 1, (reverseThree n).WinsIn π k} =
        Nat.card {π : Equiv.Perm (Fin n) // ∃ k ≤ n - 1, (cyclicShift n).WinsIn π k} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := congrArg (fun S : Strategy n ↦ S.component 3 (by omega) (by omega)) h
    simp only [reverseThree, ↓reduceIte, cyclicShift_component] at this
    exact absurd this (by decide)
  · have := congrArg (fun S : Strategy n ↦ S.component 4 (by omega) (by omega)) h
    simp only [reverseThree, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
      allCyclicShiftLeft_component] at this
    exact absurd this (by decide)
  refine card_solved_eq_cyclicShift (K := 3) (reverseThree n) ?_ ?_ (by omega) (by omega)
  · intro k hk1 hkn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    change Equiv.Perm.IsCycle (if m + 2 = 3 then (finRotate (m + 2))⁻¹ else finRotate (m + 2)) ∧
      Equiv.Perm.support (if m + 2 = 3 then (finRotate (m + 2))⁻¹ else finRotate (m + 2)) = univ
    split_ifs
    · rw [Equiv.Perm.isCycle_inv, Equiv.Perm.support_inv]
      exact ⟨isCycle_finRotate, support_finRotate⟩
    · exact ⟨isCycle_finRotate, support_finRotate⟩
  · intro k _ _ hk
    exact ite_eq_right (by omega)

end Papers.arxiv_2506_23452
