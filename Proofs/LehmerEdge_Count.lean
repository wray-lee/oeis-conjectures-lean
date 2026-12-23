import Proofs.LehmerEdge_Coef

/-!
Counting placements.

Placements are counted letter by letter from the right. The number of ways to
continue from a letter at position `y` is always a constant times
`Kf z E y`, the number of ways to write `E - y` as an ordered sum of `z`
nonnegative integers.
-/

namespace LehmerHomomesy

open Finset

/-- Number of ways to write `m` as an ordered sum of `z` nonnegative integers. -/
def comps : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | z + 1, m => (m + z).choose z

/-- `comps z (E - y)` when `y ≤ E`, and zero otherwise. -/
def Kf (z E y : ℕ) : ℕ := if y ≤ E then comps z (E - y) else 0

theorem Kf_zero (E y : ℕ) : Kf 0 E y = if y = E then 1 else 0 := by
  show (if y ≤ E then (if E - y = 0 then 1 else 0) else 0) = _
  split_ifs <;> omega

theorem sum_comps (z m : ℕ) : ∑ j ∈ range (m + 1), comps z j = comps (z + 1) m := by
  cases z with
  | zero =>
    rw [sum_range_succ', sum_eq_zero fun j _ => (show comps 0 (j + 1) = 0 from if_neg (by omega))]
    simp [comps]
  | succ z =>
    show ∑ j ∈ range (m + 1), (j + z).choose z = (m + (z + 1)).choose (z + 1)
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, show m + 1 + (z + 1) = (m + (z + 1)) + 1 by omega,
        Nat.choose_succ_succ, add_comm, show m + 1 + z = m + (z + 1) by omega]

theorem sum_Kf {z E n : ℕ} (hE : E < n) : ∑ y ∈ range n, Kf z E y = comps (z + 1) E := by
  rw [← sum_comps, ← sum_range_reflect (fun j => comps z j)]
  have h : range (E + 1) ⊆ range n := range_subset_range.2 hE
  rw [← sum_subset h fun y _ hy => by
    unfold Kf; rw [if_neg]; rw [mem_range] at hy; omega]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  unfold Kf
  rw [if_pos (by omega)]
  congr 1

theorem sum_Kf_gt {z E n : ℕ} (hE : E + 1 < n) (x : ℕ) :
    ∑ y ∈ range n, (if x < y then Kf z (E + 1) y else 0) = Kf (z + 1) E x := by
  by_cases hx : x ≤ E
  · have h1 : ∑ y ∈ range n, (if x < y then Kf z (E + 1) y else 0) =
        ∑ y ∈ range (n - (x + 1)), Kf z (E - x) y := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show x + 1 ≤ n by omega)
      rw [hc, sum_range_add, sum_eq_zero fun y hy => if_neg (by
        have := mem_range.1 hy; omega), zero_add, Nat.add_sub_cancel_left]
      refine sum_congr rfl fun y _ => ?_
      rw [if_pos (by omega)]
      unfold Kf
      by_cases hy : y ≤ E - x
      · rw [if_pos (by omega), if_pos hy]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hy]
    rw [h1, sum_Kf (by omega)]
    unfold Kf
    rw [if_pos hx]
  · unfold Kf
    rw [if_neg hx]
    refine sum_eq_zero fun y _ => ?_
    split_ifs <;> first | rfl | omega

/-- Constraint between consecutive letters. -/
def link (b : Bool) (x y : ℕ) : Prop := if b then y = x + 1 else x < y

instance (b : Bool) (x y : ℕ) : Decidable (link b x y) := by unfold link; infer_instance

theorem step_Kf {z E n : ℕ} (hE : E + 1 < n) (b : Bool) (x : ℕ) :
    ∑ y ∈ range n, (if link b x y then Kf z (E + 1) y else 0) =
      Kf (if b then z else z + 1) E x := by
  cases b with
  | false => simpa [link] using sum_Kf_gt hE x
  | true =>
    simp only [link, if_true]
    rw [sum_ite_eq']
    by_cases h : x + 1 < n
    · rw [if_pos (mem_range.2 h)]
      unfold Kf
      by_cases hx : x ≤ E
      · rw [if_pos (by omega), if_pos hx]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hx]
    · rw [if_neg (by rw [mem_range]; exact h)]
      unfold Kf
      rw [if_neg (by omega)]

/-! ### Chains -/

/-- Number of chains of `l + 1` letters whose first letter is at `x`. -/
def chain (n : ℕ) : ℕ → (ℕ → Bool) → (ℕ → ℕ → Bool) → ℕ → ℕ
  | 0, _, A, x => if A 0 x then 1 else 0
  | l + 1, m, A, x => if A 0 x then
      ∑ y ∈ range n, (if link (m 0) x y then
        chain n l (fun i => m (i + 1)) (fun i => A (i + 1)) y else 0) else 0

/-- The condition counted by `chain`. -/
def Chain {n l : ℕ} (m : ℕ → Bool) (A : ℕ → ℕ → Bool) (J : Fin (l + 1) → Fin n) : Prop :=
  (∀ i, A i.1 (J i).1 = true) ∧ ∀ i : Fin l, link (m i.1) (J i.castSucc).1 (J i.succ).1

theorem Chain_cons {n l : ℕ} (m : ℕ → Bool) (A : ℕ → ℕ → Bool) (x : Fin n)
    (J : Fin (l + 1) → Fin n) :
    Chain m A (Fin.cons x J : Fin (l + 2) → Fin n) ↔ A 0 x.1 = true ∧ link (m 0) x.1 (J 0).1 ∧
      Chain (fun i => m (i + 1)) (fun i => A (i + 1)) J := by
  unfold Chain
  rw [Fin.forall_fin_succ (P := fun i => A i.1 ((Fin.cons x J : Fin (l + 2) → Fin n) i).1 = true),
    Fin.forall_fin_succ (P := fun i : Fin (l + 1) => link (m i.1)
      ((Fin.cons x J : Fin (l + 2) → Fin n) i.castSucc).1
      ((Fin.cons x J : Fin (l + 2) → Fin n) i.succ).1)]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Fin.castSucc_zero,
    Fin.castSucc_succ]
  tauto

theorem sum_cons {n l : ℕ} (f : (Fin (l + 1) → Fin n) → ℕ) :
    ∑ J, f J = ∑ x : Fin n, ∑ J : Fin l → Fin n, f (Fin.cons x J) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (l + 1) => Fin n) f, Fintype.sum_prod_type]
  rfl

open Classical in
theorem card_chain {n : ℕ} : ∀ (l : ℕ) (m : ℕ → Bool) (A : ℕ → ℕ → Bool) (h : ℕ → ℕ),
    ∑ J : Fin (l + 1) → Fin n, (if Chain m A J then h (J 0).1 else 0) =
      ∑ x ∈ range n, h x * chain n l m A x := by
  intro l
  induction l with
  | zero =>
    intro m A h
    rw [sum_cons, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_unique]
    have : Chain m A (Fin.cons x default : Fin 1 → Fin n) ↔ A 0 x.1 = true := by
      unfold Chain
      rw [Fin.forall_fin_one]
      simp
    simp only [this, chain, Fin.cons_zero]
    split_ifs <;> simp
  | succ l ih =>
    intro m A h
    rw [sum_cons, ← Fin.sum_univ_eq_sum_range (fun x => h x * chain n (l + 1) m A x) n]
    refine sum_congr rfl fun x _ => ?_
    simp only [Chain_cons, Fin.cons_zero, chain]
    by_cases hA : A 0 x.1 = true
    · simp only [hA, true_and, if_true]
      have h1 := ih (fun i => m (i + 1)) (fun i => A (i + 1))
        (fun y => if link (m 0) x.1 y then h x.1 else 0)
      rw [mul_sum]
      refine Eq.trans (sum_congr rfl fun J _ => ?_) (h1.trans (sum_congr rfl fun y _ => ?_))
      · by_cases h2 : link (m 0) x.1 (J 0).1 <;> simp [h2]
      · split_ifs <;> simp
    · simp [hA]

/-- Number of unconstrained gaps among the first `a`. -/
def zc (m : ℕ → Bool) (a : ℕ) : ℕ := ∑ i ∈ range a, if m i then 0 else 1

theorem zc_succ' (m : ℕ → Bool) (a : ℕ) :
    zc m (a + 1) = zc (fun i => m (i + 1)) a + if m 0 then 0 else 1 := by
  unfold zc
  exact sum_range_succ' _ _

/-- Adding `a` letters on the left. -/
theorem chain_prefix {n l V z : ℕ} : ∀ (a E : ℕ) (m : ℕ → Bool) (A : ℕ → ℕ → Bool)
    (_ : a ≤ E) (_ : E < n) (_ : ∀ i < a, ∀ x, x + (a - i) ≤ E → A i x = true)
    (_ : ∀ x, chain n l (fun i => m (i + a)) (fun i => A (i + a)) x = V * Kf z E x) (x : ℕ),
    chain n (l + a) m A x = V * Kf (z + zc m a) (E - a) x := by
  intro a
  induction a with
  | zero => intro E m A _ _ _ h x; simpa [zc] using h x
  | succ a ih =>
    intro E m A hE hn hA h x
    have h1 := ih E (fun i => m (i + 1)) (fun i => A (i + 1)) (by omega) hn
      (fun i hi y hy => hA (i + 1) (by omega) y (by omega)) h
    show (if A 0 x then ∑ y ∈ range n, (if link (m 0) x y then
        chain n (l + a) (fun i => m (i + 1)) (fun i => A (i + 1)) y else 0) else 0) = _
    simp only [h1]
    have h2 : ∑ y ∈ range n, (if link (m 0) x y then
        V * Kf (z + zc (fun i => m (i + 1)) a) (E - a) y else 0) =
        V * Kf (z + zc m (a + 1)) (E - (a + 1)) x := by
      have h3 := step_Kf (z := z + zc (fun i => m (i + 1)) a) (E := E - (a + 1)) (n := n)
        (by omega) (m 0) x
      rw [show E - (a + 1) + 1 = E - a by omega] at h3
      rw [zc_succ', show (z + (zc (fun i => m (i + 1)) a + if m 0 = true then 0 else 1)) =
        (if m 0 then z + zc (fun i => m (i + 1)) a else z + zc (fun i => m (i + 1)) a + 1) by
          split_ifs <;> omega, ← h3, mul_sum]
      exact sum_congr rfl fun y _ => (mul_ite_zero _ _ _).symm
    rw [h2]
    by_cases hx : x + (a + 1) ≤ E
    · rw [if_pos (hA 0 (by omega) x (by omega))]
    · have : Kf (z + zc m (a + 1)) (E - (a + 1)) x = 0 := if_neg (by omega)
      rw [this, mul_zero, ite_self]

/-- Constraint for a placement type: `a` letters left of `p`, letter `a` at `p`
or right of it, and the last two letters `K`, `K + 1` at `e`, `e + 1`. -/
def At (a p e K : ℕ) (used : Bool) (i y : ℕ) : Bool :=
  (if i < a then decide (y < p) else if i = a then (if used then decide (y = p) else decide (p < y))
    else true) && ((if i = K then decide (y = e) else true) &&
      (if i = K + 1 then decide (y = e + 1) else true))

theorem At_K {a p e K : ℕ} {u : Bool} (h : a < K) (y : ℕ) :
    At a p e K u K y = decide (y = e) := by
  unfold At
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]
  simp

theorem At_K1 {a p e K : ℕ} {u : Bool} (h : a < K + 1) (y : ℕ) :
    At a p e K u (K + 1) y = decide (y = e + 1) := by
  unfold At
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  simp

theorem chain_last {n e : ℕ} (he : e + 1 < n) (m : ℕ → Bool) (A : ℕ → ℕ → Bool)
    (h0 : ∀ y, A 0 y = decide (y = e)) (h1 : ∀ y, A 1 y = decide (y = e + 1)) (x : ℕ) :
    chain n 1 m A x = 1 * Kf 0 e x := by
  show (if A 0 x then ∑ y ∈ range n, (if link (m 0) x y then (if A 1 y then 1 else 0) else 0)
    else 0) = _
  rw [one_mul, h0]
  by_cases hx : x = e
  · subst hx
    rw [if_pos (by simp), sum_eq_single (x + 1)]
    · rw [if_pos (by unfold link; split_ifs <;> omega), h1]
      simp [Kf, comps]
    · intro y _ hy
      rw [h1]
      simp [hy]
    · intro h
      exact absurd (mem_range.2 he) h
  · rw [if_neg (by simpa using hx), Kf_zero, if_neg hx]

/-- Letters from index `a + 1` on are unconstrained up to the final pair. -/
theorem chain_tail {n a p e K : ℕ} (hK : a + 1 ≤ K) (heK : K ≤ e + (a + 1)) (he : e + 1 < n)
    (u : Bool) (m : ℕ → Bool) (x : ℕ) :
    chain n (1 + (K - (a + 1))) (fun i => m (i + (a + 1))) (fun i => At a p e K u (i + (a + 1))) x =
      1 * Kf (0 + zc (fun i => m (i + (a + 1))) (K - (a + 1))) (e - (K - (a + 1))) x := by
  refine chain_prefix _ e _ _ (by omega) (by omega) ?_ ?_ x
  · intro i hi y _
    simp [At, show ¬ i + (a + 1) < a by omega, show i + (a + 1) ≠ a by omega,
      show i + (a + 1) ≠ K by omega, show i + (a + 1) ≠ K + 1 by omega]
  · intro y
    refine chain_last he _ _ (fun y => ?_) (fun y => ?_) y
    · show At a p e K u (0 + (K - (a + 1)) + (a + 1)) y = _
      rw [show 0 + (K - (a + 1)) + (a + 1) = K by omega, At_K (by omega)]
    · show At a p e K u (1 + (K - (a + 1)) + (a + 1)) y = _
      rw [show 1 + (K - (a + 1)) + (a + 1) = K + 1 by omega, At_K1 (by omega)]

/-- Number of placements with `a` letters left of `p` and letter `a` at `p`. -/
theorem count_used {n a p e K : ℕ} (hK : a + 1 ≤ K) (heK : K ≤ e + (a + 1)) (he : e + 1 < n)
    (hp : p < e) (hap : a ≤ p) (m : ℕ → Bool) (h1 : 1 ≤ e - (K - (a + 1))) :
    ∑ x ∈ range n, chain n (K + 1) m (At a p e K true) x =
      comps (zc m a + 1) (p - a) *
        Kf (zc (fun i => m (i + a)) (K - a)) (e - (K - (a + 1)) - 1) p := by
  set V := Kf (zc (fun i => m (i + a)) (K - a)) (e - (K - (a + 1)) - 1) p with hV
  have hbase : ∀ x, chain n (1 + (K - (a + 1)) + 1) (fun i => m (i + a))
      (fun i => At a p e K true (i + a)) x = V * Kf 0 p x := by
    intro x
    have ht := chain_tail (p := p) hK heK he true m
    have hs : ∀ i, i + 1 + a = i + (a + 1) := fun i => by omega
    show (if At a p e K true (0 + a) x then ∑ y ∈ range n, (if link (m (0 + a)) x y then
        chain n (1 + (K - (a + 1))) (fun i => m (i + 1 + a)) (fun i => At a p e K true (i + 1 + a)) y
        else 0) else 0) = _
    simp only [hs, ht, one_mul, zero_add]
    have hA : At a p e K true a x = decide (x = p) := by
      simp [At, show a ≠ K by omega, show a ≠ K + 1 by omega]
    rw [hA]
    by_cases hx : x = p
    · subst hx
      have h3 := step_Kf (z := zc (fun i => m (i + (a + 1))) (K - (a + 1)))
        (E := e - (K - (a + 1)) - 1) (n := n) (by omega) (m a) x
      rw [Nat.sub_add_cancel h1] at h3
      have h4 : zc (fun i => m (i + a)) (K - a) =
          if m a then zc (fun i => m (i + (a + 1))) (K - (a + 1)) else
            zc (fun i => m (i + (a + 1))) (K - (a + 1)) + 1 := by
        rw [show K - a = K - (a + 1) + 1 by omega, zc_succ']
        simp only [hs, zero_add]
        split_ifs <;> omega
      rw [if_pos (by simp), h3, hV, h4]
      simp [Kf, comps]
    · rw [if_neg (by simpa using hx)]
      rw [Kf_zero, if_neg hx, mul_zero]
  have h := chain_prefix (l := 1 + (K - (a + 1)) + 1) a p m (At a p e K true) hap (by omega)
    (by
      intro i hi x hx
      simp [At, hi, show x < p by omega, show i ≠ K by omega, show i ≠ K + 1 by omega])
    hbase
  rw [show K + 1 = 1 + (K - (a + 1)) + 1 + a by omega, sum_congr rfl fun x _ => h x, ← mul_sum,
    sum_Kf (by omega), mul_comm, zero_add]

/-- Number of placements with `a + 1` letters left of `p` and none at `p`. -/
theorem count_unused {n a p e K : ℕ} (hK : a + 1 ≤ K) (heK : K ≤ e + (a + 1)) (he : e + 1 < n)
    (hp : p < e) (hap : a + 1 ≤ p) (m : ℕ → Bool) (h1 : 1 ≤ e - (K - (a + 1))) :
    ∑ x ∈ range n, chain n (K + 1) m (At (a + 1) p e K false) x =
      if m a then 0 else comps (zc m a + 2) (p - 1 - a) *
        Kf (zc (fun i => m (i + (a + 1))) (K - (a + 1)) + 1) (e - (K - (a + 1)) - 1) p := by
  set W := Kf (zc (fun i => m (i + (a + 1))) (K - (a + 1)) + 1) (e - (K - (a + 1)) - 1) p with hW
  have htail : ∀ y, chain n (1 + (K - (a + 1))) (fun i => m (i + (a + 1)))
      (fun i => At (a + 1) p e K false (i + (a + 1))) y =
      if p < y then Kf (zc (fun i => m (i + (a + 1))) (K - (a + 1))) (e - (K - (a + 1))) y
      else 0 := by
    intro y
    rcases Nat.eq_or_lt_of_le hK with hKa | hKa
    · -- the free letter is the first of the final pair
      have h := chain_last he (fun i => m (i + (a + 1)))
        (fun i => At (a + 1) p e K false (i + (a + 1)))
        (fun y => by
          simp only [At, zero_add, lt_irrefl, if_false, if_true, hKa]
          by_cases hy : y = e
          · subst hy; simp [hp]
          · simp [hy])
        (fun y => by
          show At (a + 1) p e K false (1 + (a + 1)) y = _
          rw [show 1 + (a + 1) = K + 1 by omega, At_K1 (by omega)]) y
      rw [show 1 + (K - (a + 1)) = 1 by omega, h, one_mul, show K - (a + 1) = 0 by omega]
      simp only [zc, range_zero, sum_empty, Nat.sub_zero]
      rw [Kf_zero]
      split_ifs <;> first | rfl | omega
    · have ht := chain_tail (p := p) (a := a + 1) hKa (by omega) he false m
      have hs : ∀ i, i + 1 + (a + 1) = i + (a + 1 + 1) := fun i => by omega
      rw [show 1 + (K - (a + 1)) = 1 + (K - (a + 1 + 1)) + 1 by omega]
      show (if At (a + 1) p e K false (0 + (a + 1)) y then ∑ y' ∈ range n,
        (if link (m (0 + (a + 1))) y y' then
        chain n (1 + (K - (a + 1 + 1))) (fun i => m (i + 1 + (a + 1)))
          (fun i => At (a + 1) p e K false (i + 1 + (a + 1))) y' else 0) else 0) = _
      simp only [hs, ht, one_mul, zero_add]
      have hA : At (a + 1) p e K false (a + 1) y = decide (p < y) := by
        simp [At, show a + 1 ≠ K by omega, show a ≠ K by omega]
      rw [hA]
      have h3 := step_Kf (z := zc (fun i => m (i + (a + 1 + 1))) (K - (a + 1 + 1)))
        (E := e - (K - (a + 1))) (n := n) (by omega) (m (a + 1)) y
      rw [show e - (K - (a + 1)) + 1 = e - (K - (a + 1 + 1)) by omega] at h3
      rw [h3]
      have h4 : zc (fun i => m (i + (a + 1))) (K - (a + 1)) =
          if m (a + 1) then zc (fun i => m (i + (a + 1 + 1))) (K - (a + 1 + 1)) else
            zc (fun i => m (i + (a + 1 + 1))) (K - (a + 1 + 1)) + 1 := by
        rw [show K - (a + 1) = K - (a + 1 + 1) + 1 by omega, zc_succ']
        simp only [hs, zero_add]
        split_ifs <;> omega
      rw [h4]
      simp only [decide_eq_true_eq]
  set V := if m a then 0 else W with hV
  have hbase : ∀ x, chain n (1 + (K - (a + 1)) + 1) (fun i => m (i + a))
      (fun i => At (a + 1) p e K false (i + a)) x = V * Kf 1 (p - 1) x := by
    intro x
    have hs : ∀ i, i + 1 + a = i + (a + 1) := fun i => by omega
    show (if At (a + 1) p e K false (0 + a) x then ∑ y ∈ range n, (if link (m (0 + a)) x y then
        chain n (1 + (K - (a + 1))) (fun i => m (i + 1 + a))
          (fun i => At (a + 1) p e K false (i + 1 + a)) y else 0) else 0) = _
    simp only [hs, htail, zero_add]
    have hA : At (a + 1) p e K false a x = decide (x < p) := by
      simp [At, show a ≠ K by omega, show a ≠ K + 1 by omega]
    rw [hA]
    by_cases hx : x < p
    · have hk : Kf 1 (p - 1) x = 1 := by
        unfold Kf comps
        rw [if_pos (by omega)]
        simp
      rw [if_pos (by simpa using hx), hk, mul_one, hV]
      cases hm : m a with
      | true =>
        simp only [if_true, link]
        refine sum_eq_zero fun y _ => ?_
        split_ifs <;> first | rfl | omega
      | false =>
        have h3 := sum_Kf_gt (z := zc (fun i => m (i + (a + 1))) (K - (a + 1)))
          (E := e - (K - (a + 1)) - 1) (n := n) (by omega) p
        rw [Nat.sub_add_cancel h1] at h3
        rw [if_neg (by simp), hW, ← h3]
        refine sum_congr rfl fun y _ => ?_
        simp only [link, Bool.false_eq_true, if_false]
        split_ifs <;> first | rfl | omega
    · rw [if_neg (by simpa using hx)]
      have : Kf 1 (p - 1) x = 0 := if_neg (by omega)
      rw [this, mul_zero]
  have h := chain_prefix (l := 1 + (K - (a + 1)) + 1) a (p - 1) m (At (a + 1) p e K false)
    (by omega) (by omega)
    (by
      intro i hi x hx
      simp [At, show i < a + 1 by omega, show x < p by omega, show i ≠ K by omega,
        show i ≠ K + 1 by omega])
    hbase
  rw [show K + 1 = 1 + (K - (a + 1)) + 1 + a by omega, sum_congr rfl fun x _ => h x, ← mul_sum,
    sum_Kf (by omega), hV, show 1 + zc m a + 1 = zc m a + 2 by omega]
  split_ifs
  · rw [zero_mul]
  · rw [mul_comm]

end LehmerHomomesy
