import Proofs.MuDiv_LowerCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Lower bound for `muDiv a (a+1)`: the splice certificate gap count

Pure arithmetic on the sign certificate `π` of the paper proof.
`A(v) = θ a v`, `B(v) = θ (a+1) v`, `Br(v) = B(n-1-v)`, and for a splice
point `K`, `π(v) = A(v)` below `K` and `Br(v)` from `K` on. We count
`g = Σπ − N_{++}` in both branches (`K ≤ 0`: pure Br; `K ≥ 1`: splice, `g = 1`).
-/

namespace Leaper

/-- `A(v) = (-1)^(v/a)`. -/
def sgnA (a v : ℕ) : ℤ := thSign a v

/-- `B(v) = (-1)^(v/(a+1))`. -/
def sgnB (a v : ℕ) : ℤ := thSign (a + 1) v

/-- `Br(v) = B(n-1-v)`. -/
def sgnBr (a n v : ℕ) : ℤ := thSign (a + 1) (n - 1 - v)

/-- Splice certificate: `A` below `K`, `Br` from `K` on. -/
def certPi (a n K v : ℕ) : ℤ := if v < K then sgnA a v else sgnBr a n v

/-! ## Sign arithmetic helpers -/

theorem sgnA_cases (a v : ℕ) : sgnA a v = 1 ∨ sgnA a v = -1 :=
  thSign_cases a v

theorem sgnBr_cases (a n v : ℕ) : sgnBr a n v = 1 ∨ sgnBr a n v = -1 :=
  thSign_cases (a + 1) (n - 1 - v)

theorem certPi_cases (a n K v : ℕ) : certPi a n K v = 1 ∨ certPi a n K v = -1 := by
  unfold certPi
  split_ifs
  · exact thSign_cases a v
  · exact thSign_cases (a + 1) (n - 1 - v)

theorem sgnA_add_a (ha : 1 ≤ a) (v : ℕ) : sgnA a (v + a) = - sgnA a v := by
  unfold sgnA
  exact thSign_add_L (by omega) v

theorem sgnB_add_a1 (ha : 1 ≤ a) (v : ℕ) : sgnB a (v + (a + 1)) = - sgnB a v := by
  unfold sgnB
  exact thSign_add_L (by omega) v

/-- `B` at step `a`: same block iff `r = 0`, else flips. -/
theorem sgnB_add_a (a v : ℕ) (ha : 1 ≤ a) :
    sgnB a (v + a) = if v % (a + 1) = 0 then sgnB a v else - sgnB a v := by
  unfold sgnB thSign
  have hL : 0 < a + 1 := by omega
  have hdiv : (v + a) / (a + 1) = v / (a + 1) + (if v % (a + 1) = 0 then 0 else 1) := by
    have hdm := Nat.div_add_mod v (a + 1)
    have hmod : v % (a + 1) < a + 1 := Nat.mod_lt v hL
    by_cases hr : v % (a + 1) = 0
    · rw [if_pos hr]
      have hExp : v + a = a + (a + 1) * (v / (a + 1)) := by
        have hv : v = (a + 1) * (v / (a + 1)) + v % (a + 1) := hdm.symm
        rw [hr, add_zero] at hv
        omega
      rw [hExp, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), zero_add, add_zero]
    · rw [if_neg hr]
      have hExp : v + a = (v % (a + 1) + a) + (a + 1) * (v / (a + 1)) := by
        have hv : v = (a + 1) * (v / (a + 1)) + v % (a + 1) := hdm.symm
        omega
      have hlt : v % (a + 1) + a < a + 1 + a := by omega
      have hge : a + 1 ≤ v % (a + 1) + a := by omega
      have hdiv2 : (v % (a + 1) + a) / (a + 1) = 1 := by
        apply Nat.div_eq_of_lt_le
        · have h2 : (1 : ℕ) * (a + 1) = a + 1 := by ring
          rw [h2]; exact hge
        · have : v % (a + 1) + a < 2 * (a + 1) := by omega
          have h2 : (1 + 1) * (a + 1) = 2 * (a + 1) := by ring
          rw [h2]; exact this
      rw [hExp, Nat.add_mul_div_left _ _ hL, hdiv2, add_comm]
  rw [hdiv]
  by_cases hr : v % (a + 1) = 0
  · rw [if_pos hr, if_pos hr]
    simp
  · rw [if_neg hr, if_neg hr]
    by_cases hpar : (v / (a + 1)) % 2 = 0
    · have h2 : ¬ ((v / (a + 1) + 1) % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte, h2]
    · have h2 : (v / (a + 1) + 1) % 2 = 0 := by omega
      simp only [show ¬ ((v / (a + 1)) % 2 = 0) from hpar, h2, ↓reduceIte]
      norm_num

/-- `A` at step `a+1`: flips except at `r = a-1`, where it advances two blocks. -/
theorem sgnA_add_a1 (a v : ℕ) (ha : 1 ≤ a) :
    sgnA a (v + (a + 1)) =
      if v % a = a - 1 then sgnA a v else - sgnA a v := by
  unfold sgnA thSign
  have ha0 : 0 < a := by omega
  have hdiv : (v + (a + 1)) / a = v / a + (if v % a = a - 1 then 2 else 1) := by
    have hdm := Nat.div_add_mod v a
    have hmod : v % a < a := Nat.mod_lt v ha0
    by_cases hr : v % a = a - 1
    · rw [if_pos hr]
      have hExp : v + (a + 1) = (v % a + (a + 1)) + a * (v / a) := by
        have hv : v = a * (v / a) + v % a := hdm.symm
        omega
      have hdiv2 : (v % a + (a + 1)) / a = 2 := by
        rw [hr]
        apply Nat.div_eq_of_lt_le
        · have h1 : (a - 1) + (a + 1) = 2 * a := by omega
          have h2 : (2 : ℕ) * a = 2 * a := rfl
          omega
        · have h1 : (a - 1) + (a + 1) = 2 * a := by omega
          have h2 : (2 + 1) * a = 3 * a := by ring
          omega
      rw [hExp, Nat.add_mul_div_left _ _ ha0, hdiv2, add_comm]
    · rw [if_neg hr]
      have hExp : v + (a + 1) = (v % a + (a + 1)) + a * (v / a) := by
        have hv : v = a * (v / a) + v % a := hdm.symm
        omega
      have hge : a ≤ v % a + (a + 1) := by omega
      have hlt : v % a + (a + 1) < 2 * a := by omega
      have hdiv2 : (v % a + (a + 1)) / a = 1 := by
        apply Nat.div_eq_of_lt_le
        · have h2 : 1 * a = a := by ring
          omega
        · have h2 : (1 + 1) * a = 2 * a := by ring
          rw [h2]; exact hlt
      rw [hExp, Nat.add_mul_div_left _ _ ha0, hdiv2, add_comm]
  rw [hdiv]
  by_cases hr : v % a = a - 1
  · rw [if_pos hr, if_pos hr]
    by_cases hpar : (v / a) % 2 = 0
    · have h2 : (v / a + 2) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte, h2, if_true]
    · have h2 : ¬ ((v / a + 2) % 2 = 0) := by omega
      simp only [show ¬ ((v / a) % 2 = 0) from hpar, if_false, h2]
  · rw [if_neg hr, if_neg hr]
    by_cases hpar : (v / a) % 2 = 0
    · have h2 : ¬ ((v / a + 1) % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte, h2]
    · have h2 : (v / a + 1) % 2 = 0 := by omega
      simp only [show ¬ ((v / a) % 2 = 0) from hpar, h2, ↓reduceIte]
      norm_num

/-! ## Difference signs for `Br` -/

theorem sgnBr_step_cases (a n v d : ℕ) (hv : v + d < n) :
    sgnBr a n (v + d) = thSign (a + 1) (n - 1 - v - d) := by
  unfold sgnBr
  congr 1
  omega

/-- `Br` at step `a+1` flips: `Br(v+a+1) = -Br(v)` when both indices are in range
(reversal turns it into a `B` inequality at step `a+1`). -/
theorem sgnBr_add_a1 (a n v : ℕ) (ha : 1 ≤ a) (hv : v + (a + 1) < n) :
    sgnBr a n (v + (a + 1)) = - sgnBr a n v := by
  have hL : (0 : ℕ) < a + 1 := by omega
  have hExp : n - 1 - (v + (a + 1)) + (a + 1) = n - 1 - v := by omega
  have h := thSign_add_L hL (n - 1 - (v + (a + 1)))
  rw [hExp] at h
  have h1 : sgnBr a n (v + (a + 1)) = thSign (a + 1) (n - 1 - (v + (a + 1))) := rfl
  have h2 : sgnBr a n v = thSign (a + 1) (n - 1 - v) := rfl
  rw [h1, h2, h]
  simp

/-- `Br` at step `a`: `Br(v+a) = Br(v)` iff the reversed index has `r = 0`. -/
theorem sgnBr_add_a (a n v : ℕ) (ha : 1 ≤ a) (hv : v + a < n) :
    sgnBr a n (v + a) =
      if (n - 1 - (v + a)) % (a + 1) = 0 then sgnBr a n v else - sgnBr a n v := by
  have hstep := sgnB_add_a a (n - 1 - (v + a)) ha
  have hId : (n - 1 - (v + a)) + a = n - 1 - v := by omega
  unfold sgnB at hstep
  rw [hId] at hstep
  have h1 : sgnBr a n (v + a) = thSign (a + 1) (n - 1 - (v + a)) := rfl
  have h2 : sgnBr a n v = thSign (a + 1) (n - 1 - v) := rfl
  rw [h1, h2]
  by_cases hr : (n - 1 - (v + a)) % (a + 1) = 0
  · rw [if_pos hr] at hstep ⊢
    rw [hstep]
  · rw [if_neg hr] at hstep ⊢
    rw [hstep]
    simp

/-! ## Sums over intervals under reversal -/

/-- Sum of `Br` over an interval `[L, R)` inside `[0, n)` equals the sum of `B`
over the reflected interval. -/
theorem sum_sgnBr_Ico (a n L R : ℕ) (hLR : L ≤ R) (hRn : R ≤ n) (hn : 0 < n) :
    (∑ v ∈ Finset.Ico L R, sgnBr a n v) =
      ∑ w ∈ Finset.Ico (n - R) (n - L), thSign (a + 1) w := by
  have h : (∑ j ∈ Finset.Ico L R, thSign (a + 1) (n - 1 - j)) =
      ∑ j ∈ Finset.Ico (n - R) (n - L), thSign (a + 1) j := by
    have hreflect := Finset.sum_Ico_reflect (fun w => thSign (a + 1) w) L
      (m := R) (n := n - 1) (by omega)
    have h1 : n - 1 + 1 - R = n - R := by omega
    have h2 : n - 1 + 1 - L = n - L := by omega
    rw [h1, h2] at hreflect
    exact hreflect
  rw [← h]
  apply Finset.sum_congr rfl
  intro v _
  rfl

/-! ## The `++` counts as filters -/

/-- `max(0, πu+πw) = 2` iff both are `+1`, else `0`, for signs in `{±1}`. -/
theorem max_zero_add (x y : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    max 0 (x + y) = if x = 1 ∧ y = 1 then 2 else 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

theorem cost_eq_two_mul_card (π : ℕ → ℤ) (hπ : ∀ v, π v = 1 ∨ π v = -1)
    (a n : ℕ) :
    (∑ v ∈ Finset.range (n - a), max 0 (π v + π (v + a))) +
      (∑ v ∈ Finset.range (n - (a + 1)), max 0 (π v + π (v + (a + 1)))) =
    2 * (((Finset.range (n - a)).filter (fun v => π v = 1 ∧ π (v + a) = 1)).card +
      ((Finset.range (n - (a + 1))).filter
        (fun v => π v = 1 ∧ π (v + (a + 1)) = 1)).card : ℤ) := by
  have hterm : ∀ (s : Finset ℕ) (d : ℕ),
      (∑ v ∈ s, max 0 (π v + π (v + d))) =
        2 * ((s.filter (fun v => π v = 1 ∧ π (v + d) = 1)).card : ℤ) := by
    intro s d
    rw [Finset.sum_congr rfl (g := fun v => if π v = 1 ∧ π (v + d) = 1 then (2 : ℤ) else 0)
      (fun v _ => max_zero_add (π v) (π (v + d)) (hπ v) (hπ (v + d)))]
    have hcard : (s.filter (fun v => π v = 1 ∧ π (v + d) = 1)).card =
        ∑ v ∈ s, (if π v = 1 ∧ π (v + d) = 1 then (1 : ℤ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : π v = 1 ∧ π (v + d) = 1 <;> simp [h]
  rw [hterm, hterm]
  push_cast
  ring

/-! ## Pure-Br branch: `g_B` and its positivity -/

/-- The pure-B half-gap `(★)`: `ΣB − C_B` with `Q = n/(a+1)`, `R = n%(a+1)`. -/
theorem pureB_gap (a n : ℕ) (ha : 1 ≤ a) :
    (∑ v ∈ Finset.range n, sgnB a v) -
      ((Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
        (v / (a + 1)) % 2 = 0 ∧ v + a < n)).card =
    (a + 1 : ℤ) * (if (n / (a + 1)) % 2 = 1 then 1 else 0) +
      (((n % (a + 1)) : ℕ) : ℤ) * thSign (a + 1) ((a + 1) * (n / (a + 1))) -
      (n / (a + 1) - (n / (a + 1)) / 2 : ℕ) := by
  unfold sgnB
  rw [sum_thSign_range (a + 1) n (by omega), cardB a n ha]
  push_cast
  ring

/-- `Σ Br` over `[0,n)` equals `Σ B` over `[0,n)`. -/
theorem sum_sgnBr_range (a n : ℕ) :
    (∑ v ∈ Finset.range n, sgnBr a n v) = ∑ v ∈ Finset.range n, sgnB a v := by
  have h : (∑ v ∈ Finset.range n, sgnBr a n v) =
      ∑ v ∈ Finset.range n, thSign (a + 1) (n - 1 - v) :=
    Finset.sum_congr rfl (fun v _ => rfl)
  rw [h, Finset.sum_range_reflect]
  rfl

/-- `C_Br` for the `a`-step equals `C_B` (reversal bijection). -/
theorem cardBr_a (a n : ℕ) (ha : 1 ≤ a) :
    ((Finset.range (n - a)).filter (fun v => sgnBr a n v = 1 ∧
      sgnBr a n (v + a) = 1)).card =
    ((Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
      (v / (a + 1)) % 2 = 0 ∧ v + a < n)).card := by
  have hL : (0 : ℕ) < a + 1 := by omega
  have hbij : ∀ v ∈ Finset.range (n - a),
      (sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) ↔
      (n - 1 - (v + a) < n ∧ (n - 1 - (v + a)) % (a + 1) = 0 ∧
        ((n - 1 - (v + a)) / (a + 1)) % 2 = 0 ∧ (n - 1 - (v + a)) + a < n) := by
    intro v hv
    rw [Finset.mem_range] at hv
    have hva : v + a < n := by omega
    set w := n - 1 - (v + a) with hwdef
    have hBrv : sgnBr a n v = thSign (a + 1) (w + a) := by
      unfold sgnBr
      congr 2
      omega
    have hBrva : sgnBr a n (v + a) = thSign (a + 1) w := rfl
    have hstep : thSign (a + 1) (w + a) =
        if w % (a + 1) = 0 then thSign (a + 1) w else - thSign (a + 1) w :=
      sgnB_add_a a w ha
    constructor
    · intro ⟨h1, h2⟩
      rw [hBrv] at h1
      rw [hBrva] at h2
      have hw : w % (a + 1) = 0 := by
        by_contra hw0
        rw [ite_eq_right hw0, h2] at hstep
        rw [h1] at hstep
        norm_num at hstep
      have hlt : w < n := by omega
      have hwa : w + a < n := by omega
      have hpar : (w / (a + 1)) % 2 = 0 := by
        unfold thSign at h2
        by_contra hnp
        rw [ite_eq_right hnp] at h2
        norm_num at h2
      exact ⟨hlt, hw, hpar, hwa⟩
    · intro ⟨hlt, hw, hpar, hwa⟩
      have hBrw : thSign (a + 1) w = 1 := by
        unfold thSign
        rw [ite_eq_left hpar]
      rw [ite_eq_left hw, hBrw] at hstep
      constructor
      · rw [hBrv, hstep]
      · rw [hBrva, hBrw]
  have hset : (Finset.range (n - a)).filter (fun v => sgnBr a n v = 1 ∧
        sgnBr a n (v + a) = 1) =
      ((Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
        (v / (a + 1)) % 2 = 0 ∧ v + a < n)).image (fun w => n - 1 - (w + a)) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hw
      obtain ⟨hv, hv2⟩ := hw
      have hiff := (hbij w (Finset.mem_range.mpr hv)).mp hv2
      obtain ⟨hlt, hwmod, hwpar, hwa⟩ := hiff
      refine ⟨n - 1 - (w + a), ⟨by omega, hwmod, hwpar, hwa⟩, ?_⟩
      omega
    · intro hw
      obtain ⟨u, ⟨hun, humod, hupar, hua⟩, huweq⟩ := hw
      have huwn : n - 1 - (u + a) < n - a := by omega
      have hrev : n - 1 - (n - 1 - (u + a) + a) = u := by omega
      have hiff := (hbij (n - 1 - (u + a)) (Finset.mem_range.mpr huwn)).mpr (by
        refine ⟨by omega, ?_, ?_, by omega⟩ <;> rw [hrev] <;> assumption)
      have hwlt : w < n - a := by omega
      refine ⟨hwlt, ?_⟩
      rwa [huweq] at hiff
  have hinj : Set.InjOn (fun w => n - 1 - (w + a))
      ↑((Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
        (v / (a + 1)) % 2 = 0 ∧ v + a < n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    obtain ⟨_, hxm, _, hxa⟩ := hx
    obtain ⟨_, hym, _, hya⟩ := hy
    simp only at hxy
    have hx1 : n - 1 - (x + a) = n - 1 - (y + a) := hxy
    have hxy2 : x + a = y + a := by omega
    omega
  rw [hset, Finset.card_image_of_injOn hinj]

/-- Pure-Br `++` count at step `a+1` is zero (steps flip). -/
theorem cardBr_a1 (a n : ℕ) (ha : 1 ≤ a) :
    ((Finset.range (n - (a + 1))).filter (fun v => sgnBr a n v = 1 ∧
      sgnBr a n (v + (a + 1)) = 1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨hvlt, h1, h2⟩ := hv
  have hflip := sgnBr_add_a1 a n v ha (by omega)
  omega

/-- The pure-Br half-gap in closed form. -/
theorem pureBr_gap (a n : ℕ) (ha : 1 ≤ a) :
    (∑ v ∈ Finset.range n, sgnBr a n v) -
      (((Finset.range (n - a)).filter (fun v => sgnBr a n v = 1 ∧
        sgnBr a n (v + a) = 1)).card:ℤ) -
      (((Finset.range (n - (a + 1))).filter (fun v => sgnBr a n v = 1 ∧
        sgnBr a n (v + (a + 1)) = 1)).card:ℤ) =
    (∑ v ∈ Finset.range n, sgnB a v) -
      ((Finset.range n).filter (fun v => v % (a + 1) = 0 ∧
        (v / (a + 1)) % 2 = 0 ∧ v + a < n)).card := by
  rw [sum_sgnBr_range, cardBr_a a n ha, cardBr_a1 a n ha]
  simp

/-- pure-B positivity under K <= 0 via the u-trichotomy. -/
theorem pureB_pos_of_Kle (a m t : ℕ) (ha : 2 ≤ a) (hm : m ≤ a - 1) (ht1 : 1 ≤ t)
    (ht2 : t ≤ 2 * a) (hK : (m * (2 * a + 1) : ℤ) + 1 ≤ a * t) :
    1 ≤ (∑ v ∈ Finset.range (m * (2 * a + 1) + t), sgnB a v) -
      ((Finset.range (m * (2 * a + 1) + t)).filter (fun v =>
        v % (a + 1) = 0 ∧ (v / (a + 1)) % 2 = 0 ∧ v + a < m * (2 * a + 1) + t)).card := by
  set n := m * (2 * a + 1) + t with hn
  have hL : (0 : ℕ) < a + 1 := by omega
  have hgap := pureB_gap a n (by omega)
  have htm : m ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : a * t < a * m := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : a * m ≤ m * (2 * a + 1) := by
      have h3 : a * m = m * a := by ring
      rw [h3]
      exact Nat.mul_le_mul_left m (by omega)
    have h1z : (a : ℤ) * t < a * m := by exact_mod_cast h1
    have h2z : (a : ℤ) * m ≤ ((m * (2 * a + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    have hzc : ((m * (2 * a + 1) : ℕ) : ℤ) = (2 * a + 1) * (m : ℤ) := by push_cast; ring
    have hza : (a : ℤ) * m = (m : ℤ) * a := by ring
    have hle : (a : ℤ) * m ≤ (2 * a + 1) * (m : ℤ) := by omega
    have hchain : (a : ℤ) * t < (2 * a + 1) * (m : ℤ) := by omega
    have hK2 : ((m * (2 * a + 1) : ℕ) : ℤ) + 1 ≤ (a : ℤ) * t := hK
    omega
  have hKey : (a + 1) * (2 * m) = m * (2 * a + 1) + m := by ring
  have hExpSymm : (a + 1) * (2 * m) + (t - m) = n := by rw [hn]; omega
  have hnQ : n / (a + 1) = 2 * m ∨ n / (a + 1) = 2 * m + 1 := by
    have hlo : 2 * m ≤ n / (a + 1) := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      have h2 : (2 * m) * (a + 1) = (a + 1) * (2 * m) := by ring
      rw [h2, ← hExpSymm]
      exact Nat.le_add_right _ _
    have hhi : n / (a + 1) < 2 * m + 2 := by
      apply (Nat.div_lt_iff_lt_mul hL).mpr
      have h2 : (2 * m + 2) * (a + 1) = (a + 1) * (2 * m) + 2 * (a + 1) := by ring
      rw [h2, ← hExpSymm]
      have h3 : t - m < 2 * (a + 1) := by omega
      omega
    omega
  rcases hnQ with hQ | hQ
  · have hR : n % (a + 1) = t - m := by
      have hdm := Nat.div_add_mod n (a + 1)
      rw [hQ] at hdm
      omega
    have htgt : 2 * m < t := by
      by_contra hle
      push Not at hle
      have h1 : a * t ≤ a * (2 * m) := Nat.mul_le_mul_left a hle
      have h1z : (a : ℤ) * t ≤ a * (2 * m) := by exact_mod_cast h1
      have hzc : ((m * (2 * a + 1) : ℕ) : ℤ) = (2 * a + 1) * (m : ℤ) := by push_cast; ring
      have hK2 : ((m * (2 * a + 1) : ℕ) : ℤ) + 1 ≤ (a : ℤ) * t := hK
      have hza : (a : ℤ) * (2 * m) = 2 * ((a : ℤ) * m) := by ring
      have hcontra : (2 * a + 1) * (m : ℤ) + 1 ≤ 2 * ((a : ℤ) * m) := by omega
      have hcontra2 : (m : ℤ) + 1 ≤ 0 := by
        have h3 : (2 * a + 1) * (m : ℤ) = 2 * ((a : ℤ) * m) + m := by ring
        omega
      omega
    rw [hgap, hQ, hR]
    have hsign : thSign (a + 1) ((a + 1) * (2 * m)) = 1 := by
      rw [thSign_Lj _ _ hL]; simp
    rw [hsign]
    have hceil : ((2 * m) - (2 * m) / 2 : ℕ) = m := by omega
    rw [hceil]
    have hmod1 : ¬ ((2 * m) % 2 = 1) := by omega
    rw [ite_eq_right hmod1, mul_zero, zero_add, mul_one]
    have hcast : (((t - m) : ℕ) : ℤ) = (t : ℤ) - m := Nat.cast_sub htm
    have htgtz : (2 : ℤ) * m < t := by exact_mod_cast htgt
    rw [hcast]
    push_cast
    omega
  · have hR : n % (a + 1) = t - m - (a + 1) := by
      have hdm := Nat.div_add_mod n (a + 1)
      rw [hQ] at hdm
      have h1 : (a + 1) * (2 * m + 1) = (a + 1) * (2 * m) + (a + 1) := by ring
      rw [h1] at hdm
      omega
    rw [hgap, hQ, hR]
    have hsign : thSign (a + 1) ((a + 1) * (2 * m + 1)) = -1 := by
      rw [thSign_Lj _ _ hL]; simp
    rw [hsign]
    have hceil : ((2 * m + 1) - (2 * m + 1) / 2 : ℕ) = m + 1 := by omega
    rw [hceil]
    have hmod1 : (2 * m + 1) % 2 = 1 := by omega
    rw [ite_eq_left hmod1, mul_one]
    have hcast : (((t - m - (a + 1)) : ℕ) : ℤ) = (t : ℤ) - m - (a + 1) := by
      have htm2 : m + (a + 1) ≤ t := by
        have h1 : (a + 1) * (n / (a + 1)) + n % (a + 1) = n := Nat.div_add_mod n (a + 1)
        rw [hQ, hR] at h1
        have h2 : (a + 1) * (2 * m + 1) = (a + 1) * (2 * m) + (a + 1) := by ring
        rw [h2] at h1
        omega
      have h4 : ((t - (m + (a + 1)) : ℕ) : ℤ) = (t : ℤ) - ((m + (a + 1) : ℕ) : ℤ) :=
        Nat.cast_sub htm2
      have h5 : t - m - (a + 1) = t - (m + (a + 1)) := by omega
      rw [h5, h4]
      push_cast
      ring
    rw [hcast]
    push_cast
    omega

/-! ## Splice branch: segment sums and the six `++` counts -/

/-- `SA(K) = Σ_{v<K} A(v)` in closed form (Lemma 2 with `L = a`). -/
theorem segSumA (a K : ℕ) (ha : 1 ≤ a) :
    (∑ v ∈ Finset.range K, sgnA a v) =
      (a : ℤ) * (if (K / a) % 2 = 1 then 1 else 0) +
        (K % a : ℤ) * thSign a (a * (K / a)) := by
  unfold sgnA
  exact sum_thSign_range a K (by omega)

/-- `SB(N) = Σ_{v≥K} Br(v)` over the right segment, `N = n - K`. -/
theorem segSumBr (a n K : ℕ) (ha : 1 ≤ a) (hK : K ≤ n) (hn : 0 < n) :
    (∑ v ∈ Finset.Ico K n, sgnBr a n v) =
      ∑ w ∈ Finset.range (n - K), thSign (a + 1) w := by
  rw [sum_sgnBr_Ico a n K n hK le_rfl hn]
  have h1 : n - n = 0 := by omega
  rw [h1, Nat.Ico_zero_eq_range]

/-- Full sum of the splice certificate splits at `K`. -/
theorem sum_certPi_split (a n K : ℕ) (hK : K ≤ n) :
    (∑ v ∈ Finset.range n, certPi a n K v) =
      (∑ v ∈ Finset.range K, sgnA a v) + ∑ v ∈ Finset.Ico K n, sgnBr a n v := by
  have hsplit : (∑ v ∈ Finset.range n, certPi a n K v) =
      (∑ v ∈ Finset.Ico 0 K, certPi a n K v) +
        ∑ v ∈ Finset.Ico K n, certPi a n K v := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le K) hK]
    simp [Nat.Ico_zero_eq_range]
  rw [hsplit]
  congr 1
  · rw [Nat.Ico_zero_eq_range]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    unfold certPi sgnA
    rw [if_pos hv]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_Ico] at hv
    unfold certPi
    rw [if_neg (by omega)]

/-- `A` at step `a` flips, so the LL `a`-step `++` count is zero. -/
theorem cardLL_a (a K : ℕ) (ha : 1 ≤ a) :
    ((Finset.range K).filter (fun v => v + a < K ∧ sgnA a v = 1 ∧
      sgnA a (v + a) = 1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨_, h1, h2, h3⟩ := hv
  have hflip := sgnA_add_a ha v
  omega

/-- `B` at step `a+1` flips, so the RR `(a+1)`-step `++` count is zero. -/
theorem cardRR_a1 (a n K : ℕ) (ha : 1 ≤ a) :
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + (a + 1) < n ∧
      sgnBr a n v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨_, _, hvlt, h1, h2⟩ := hv
  have hflip := sgnBr_add_a1 a n v ha (by omega)
  omega

/-- Left `(a+1)`-step `++`: only `W` edges (`r = a-1`, even block) can be `++`. -/
theorem cardLL_a1_eq (a K : ℕ) (ha : 1 ≤ a) :
    ((Finset.range K).filter (fun v => v + (a + 1) < K ∧ sgnA a v = 1 ∧
      sgnA a (v + (a + 1)) = 1)).card =
    ((Finset.range K).filter (fun v => v % a = a - 1 ∧ (v / a) % 2 = 0 ∧
      v + (a + 1) < K)).card := by
  congr 1
  apply Finset.filter_congr
  intro v hv
  rw [Finset.mem_range] at hv
  have hstep := sgnA_add_a1 a v ha
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h1⟩
    · by_contra hr
      rw [ite_eq_right hr] at hstep
      omega
    · have hsign : sgnA a v = 1 := h2
      unfold sgnA thSign at hsign
      by_contra hnp
      rw [ite_eq_right hnp] at hsign
      norm_num at hsign
  · intro ⟨hr, hpar, hlt⟩
    have hsign : sgnA a v = 1 := by
      unfold sgnA thSign
      rw [ite_eq_left hpar]
    rw [ite_eq_left hr, hsign] at hstep
    exact ⟨hlt, hsign, hstep⟩

/-- Right `a`-step `++` count equals `t/2` when the right segment has length
`N = (a+1)(t-1)+a`. -/
theorem cardRR_a (a n K t : ℕ) (ha : 1 ≤ a) (hN : n - K = (a + 1) * (t - 1) + a)
    (ht : 1 ≤ t) (hK : K ≤ n) :
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
      sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1)).card = t / 2 := by
  have hL : (0 : ℕ) < a + 1 := by omega
  set N := n - K with hNdef
  have hNpos : 0 < N := by omega
  have hbij : ∀ v ∈ Finset.range n,
      (K ≤ v ∧ v + a < n ∧ sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) →
      (n - 1 - (v + a) < N ∧ (n - 1 - (v + a)) % (a + 1) = 0 ∧
        ((n - 1 - (v + a)) / (a + 1)) % 2 = 0 ∧ n - 1 - (v + a) + a < N) := by
    intro v hv h
    rw [Finset.mem_range] at hv
    obtain ⟨hKv, hva2, h1, h2⟩ := h
    set w := n - 1 - (v + a) with hwdef
    have hBrv : sgnBr a n v = thSign (a + 1) (w + a) := by
      unfold sgnBr
      congr 2
      omega
    have hBrva : sgnBr a n (v + a) = thSign (a + 1) w := rfl
    have hstep : thSign (a + 1) (w + a) =
        if w % (a + 1) = 0 then thSign (a + 1) w else - thSign (a + 1) w :=
      sgnB_add_a a w ha
    rw [hBrv] at h1
    rw [hBrva] at h2
    have hw : w % (a + 1) = 0 := by
      by_contra hw0
      rw [ite_eq_right hw0, h2] at hstep
      rw [h1] at hstep
      norm_num at hstep
    have hpar : (w / (a + 1)) % 2 = 0 := by
      unfold thSign at h2
      by_contra hnp
      rw [ite_eq_right hnp] at h2
      norm_num at h2
    have hwN : w < N := by omega
    have hwaN : w + a < N := by omega
    exact ⟨hwN, hw, hpar, hwaN⟩
  have hbij' : ∀ v ∈ Finset.range n,
      (v + a < n ∧ n - 1 - (v + a) < N ∧ (n - 1 - (v + a)) % (a + 1) = 0 ∧
        ((n - 1 - (v + a)) / (a + 1)) % 2 = 0 ∧ n - 1 - (v + a) + a < N) →
      (K ≤ v ∧ v + a < n ∧ sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) := by
    intro v hv h
    rw [Finset.mem_range] at hv
    obtain ⟨hva2, hwN, hw, hpar, hwaN⟩ := h
    set w := n - 1 - (v + a) with hwdef
    have hBrv : sgnBr a n v = thSign (a + 1) (w + a) := by
      unfold sgnBr
      congr 2
      omega
    have hBrva : sgnBr a n (v + a) = thSign (a + 1) w := rfl
    have hstep : thSign (a + 1) (w + a) =
        if w % (a + 1) = 0 then thSign (a + 1) w else - thSign (a + 1) w :=
      sgnB_add_a a w ha
    have hBrw : thSign (a + 1) w = 1 := by
      unfold thSign
      rw [ite_eq_left hpar]
    rw [ite_eq_left hw, hBrw] at hstep
    exact ⟨by omega, hva2, by rw [hBrv, hstep], by rw [hBrva, hBrw]⟩
  have hbij_full : ∀ v ∈ Finset.range n,
      (K ≤ v ∧ v + a < n ∧ sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) ↔
      (v + a < n ∧ n - 1 - (v + a) < N ∧ (n - 1 - (v + a)) % (a + 1) = 0 ∧
        ((n - 1 - (v + a)) / (a + 1)) % 2 = 0 ∧ n - 1 - (v + a) + a < N) := by
    intro v hv
    constructor
    · intro h
      obtain ⟨hk, hva2, h1, h2⟩ := h
      refine ⟨hva2, hbij v hv ⟨hk, hva2, h1, h2⟩⟩
    · intro h
      exact hbij' v hv h
  have hbij_old : ∀ v ∈ Finset.range n,
      (K ≤ v ∧ v + a < n ∧ sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) ↔
      (v + a < n ∧ (let w := n - 1 - (v + a); w < N ∧ w % (a + 1) = 0 ∧
        (w / (a + 1)) % 2 = 0 ∧ w + a < N)) := by
    intro v hv
    have h := hbij_full v hv
    exact h
  have hbij : ∀ v ∈ Finset.range n,
      (K ≤ v ∧ v + a < n ∧ sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) ↔
      (v + a < n ∧ (let w := n - 1 - (v + a); w < N ∧ w % (a + 1) = 0 ∧
        (w / (a + 1)) % 2 = 0 ∧ w + a < N)) := hbij_old
  have hset : (Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
        sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1) =
      ((Finset.range N).filter (fun w => w % (a + 1) = 0 ∧
        (w / (a + 1)) % 2 = 0 ∧ w + a < N)).image (fun w => n - 1 - (w + a)) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hw
      obtain ⟨hv, hv2⟩ := hw
      have hiff := (hbij v (Finset.mem_range.mpr hv)).mp hv2
      obtain ⟨hva2, hwN, hwmod, hwpar, hwaN⟩ := hiff
      refine ⟨n - 1 - (v + a), ⟨hwN, hwmod, hwpar, hwaN⟩, ?_⟩
      omega
    · intro hw
      obtain ⟨u, ⟨huN, humod, hupar, huaN⟩, huveq⟩ := hw
      have hrev : n - 1 - (n - 1 - (u + a) + a) = u := by omega
      have huwn : n - 1 - (u + a) < n := by omega
      have hva2 : n - 1 - (u + a) + a < n := by omega
      have hiff := (hbij (n - 1 - (u + a)) (Finset.mem_range.mpr huwn)).mpr (by
        refine ⟨hva2, by omega, ?_, ?_, by omega⟩ <;> rw [hrev] <;> assumption)
      refine ⟨by omega, ?_⟩
      rwa [huveq] at hiff
  have hinj : Set.InjOn (fun w => n - 1 - (w + a))
      ↑((Finset.range N).filter (fun w => w % (a + 1) = 0 ∧
        (w / (a + 1)) % 2 = 0 ∧ w + a < N)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    obtain ⟨hxN, _, _, hxa⟩ := hx
    obtain ⟨hyN, _, _, hya⟩ := hy
    simp only at hxy
    omega
  rw [hset, Finset.card_image_of_injOn hinj]
  have hcardN : N = (a + 1) * (t - 1) + a := hN
  have hfilterN : (Finset.range N).filter (fun w => w % (a + 1) = 0 ∧
        (w / (a + 1)) % 2 = 0 ∧ w + a < N) =
      ((Finset.range (t - 1)).filter (fun j => j % 2 = 0)).image
        (fun j => (a + 1) * j) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨hwN, hw0, hwe, hwa⟩
      have hwval : w = (a + 1) * (w / (a + 1)) := by
        have h1 := Nat.div_add_mod w (a + 1)
        rw [hw0, add_zero] at h1
        exact h1.symm
      refine ⟨w / (a + 1), ⟨?_, hwe⟩, hwval.symm⟩
      have h1 : (a + 1) * (w / (a + 1)) + a < (a + 1) * (t - 1) + a := by
        rw [← hwval, ← hcardN]; exact hwa
      by_contra hge
      push Not at hge
      have h2 : (a + 1) * (t - 1) ≤ (a + 1) * (w / (a + 1)) :=
        Nat.mul_le_mul_left _ hge
      omega
    · intro ⟨j, ⟨hjT, hje⟩, hwj⟩
      subst hwj
      have hjlt : (a + 1) * j < N := by
        rw [hcardN]
        have h1 : (a + 1) * j ≤ (a + 1) * (t - 1) := Nat.mul_le_mul_left _ (by omega)
        have hlt : (a + 1) * j < (a + 1) * (t - 1) + a ∨ (a + 1) * j = (a + 1) * (t - 1) + a := by
          omega
        rcases hlt with hlt | heq
        · omega
        · have hjQ : j = t - 1 := Nat.mul_left_cancel hL (by omega)
          omega
      refine ⟨hjlt, by simp, ?_, ?_⟩
      · have hdivj : ((a + 1) * j) / (a + 1) = j := Nat.mul_div_cancel_left _ hL
        rw [hdivj]
        exact hje
      · rw [hcardN]
        have hj2 : j + 1 ≤ t - 1 := by omega
        have h2 : (a + 1) * (j + 1) ≤ (a + 1) * (t - 1) := Nat.mul_le_mul_left _ hj2
        have h4 : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
        omega
  rw [hfilterN, Finset.card_image_of_injOn, card_even_lt]
  · have hmod : t / 2 = (t - 1 + 1) / 2 := by omega
    omega
  · intro x _ y _ hxy
    exact Nat.mul_left_cancel hL hxy

/-! ## Cross counts -/

/-- `Br` on the cross interval for `a`-edges: constant `ε(t-1)`. -/
theorem sgnBr_cross_a (a n K t v : ℕ) (ha : 1 ≤ a)
    (hN : n - K = (a + 1) * (t - 1) + a) (ht : 1 ≤ t) (hK : K ≤ n)
    (hv : K - a ≤ v) (hvK : v < K) (hva : v + a < n) :
    sgnBr a n (v + a) = thSign (a + 1) ((a + 1) * (t - 1)) := by
  unfold sgnBr thSign
  have hL : (0 : ℕ) < a + 1 := by omega
  have hw : n - 1 - (v + a) ∈ Finset.Ico ((a + 1) * (t - 1)) ((a + 1) * (t - 1) + (a + 1)) := by
    rw [Finset.mem_Ico]
    have h1 : n - 1 - (v + a) < (a + 1) * (t - 1) + (a + 1) := by omega
    have h2 : (a + 1) * (t - 1) ≤ n - 1 - (v + a) := by omega
    omega
  rw [Finset.mem_Ico] at hw
  obtain ⟨hlo, hhi⟩ := hw
  have hdiv1 : (n - 1 - (v + a)) / (a + 1) = t - 1 := by
    apply Nat.div_eq_of_lt_le
    · have h1 : (t - 1) * (a + 1) = (a + 1) * (t - 1) := by ring
      omega
    · have h1 : (t - 1 + 1) * (a + 1) = (a + 1) * (t - 1) + (a + 1) := by ring
      omega
  have hdiv2 : ((a + 1) * (t - 1)) / (a + 1) = t - 1 := Nat.mul_div_cancel_left _ hL
  rw [hdiv1, hdiv2]

/-- `Br` on the cross interval for `(a+1)`-edges: constant `ε(t-1)` except at
`v = K-1`. -/
theorem sgnBr_cross_a1 (a n K t v : ℕ) (ha : 1 ≤ a)
    (hN : n - K = (a + 1) * (t - 1) + a) (ht : 1 ≤ t) (hK : K ≤ n)
    (hv : K - (a + 1) ≤ v) (hvK : v < K) (hvne : v ≠ K - 1) (hva : v + (a + 1) < n) :
    sgnBr a n (v + (a + 1)) = thSign (a + 1) ((a + 1) * (t - 1)) := by
  unfold sgnBr thSign
  have hL : (0 : ℕ) < a + 1 := by omega
  have hw1 : (a + 1) * (t - 1) ≤ n - 1 - (v + (a + 1)) := by omega
  have hw2 : n - 1 - (v + (a + 1)) < (a + 1) * (t - 1) + (a + 1) := by omega
  have hdiv1 : (n - 1 - (v + (a + 1))) / (a + 1) = t - 1 := by
    apply Nat.div_eq_of_lt_le
    · have h1 : (t - 1) * (a + 1) = (a + 1) * (t - 1) := by ring
      omega
    · have h1 : (t - 1 + 1) * (a + 1) = (a + 1) * (t - 1) + (a + 1) := by ring
      omega
  have hdiv2 : ((a + 1) * (t - 1)) / (a + 1) = t - 1 := Nat.mul_div_cancel_left _ hL
  rw [hdiv1, hdiv2]

/-- `A(K-1)` sign: block `qA` if `rA > 0`, else block `qA-1`. -/
theorem sgnA_Ksub1 (a K : ℕ) (ha : 1 ≤ a) (hK : 1 ≤ K) :
    sgnA a (K - 1) = thSign a (a * ((K - 1) / a)) := by
  have h1 : sgnA a (K - 1) = thSign a (K - 1) := rfl
  have h2 : thSign a (a * ((K - 1) / a)) = thSign a (K - 1) := by
    obtain ⟨j, r, hv2, hr⟩ : ∃ j r, K - 1 = a * j + r ∧ r < a := by
      refine ⟨(K - 1) / a, (K - 1) % a, ?_, Nat.mod_lt _ (by omega)⟩
      have hdm := Nat.div_add_mod (K - 1) a
      omega
    have hdiv2 : (K - 1) / a = j := by
      rw [hv2, div_block a j r hr]
    rw [hdiv2, hv2, thSign_block a j r hr]
  rw [h1, h2]

/-- Count of `A = 1` on `[K-a, K)` via the prefix count. -/
theorem cntTh_prefix (L N : ℕ) (hL : 0 < L) :
    ((Finset.range N).filter (fun v => thSign L v = 1)).card =
      L * ((N / L + 1) / 2) + (if (N / L) % 2 = 0 then N % L else 0) := by
  have hdecomp : N = L * (N / L) + N % L := (Nat.div_add_mod ..).symm
  have hfull : ∀ Q : ℕ,
      ((Finset.range (L * (2 * Q))).filter (fun v => thSign L v = 1)).card = L * Q := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      have h2 : L * (2 * (Q + 1)) = L * (2 * Q) + L + L := by ring
      have hsplit : (Finset.range (L * (2 * (Q + 1)))).filter
          (fun v => thSign L v = 1) =
          ((Finset.range (L * (2 * Q))).filter (fun v => thSign L v = 1)) ∪
          ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1)) ∪
          ((Finset.Ico (L * (2 * Q) + L) (L * (2 * Q) + L + L)).filter
            (fun v => thSign L v = 1)) := by
        rw [h2]
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        constructor
        · intro ⟨hv, h1⟩
          by_cases hlt : v < L * (2 * Q)
          · exact Or.inl (Or.inl ⟨hlt, h1⟩)
          · by_cases hlt2 : v < L * (2 * Q) + L
            · have hle : L * (2 * Q) ≤ v := by omega
              exact Or.inl (Or.inr ⟨⟨hle, hlt2⟩, h1⟩)
            · have hle2 : L * (2 * Q) + L ≤ v := by omega
              exact Or.inr ⟨⟨hle2, by omega⟩, h1⟩
        · intro h
          rcases h with (h1 | h1) | h1
          · obtain ⟨g1, g2⟩ := h1
            exact ⟨by omega, g2⟩
          · obtain ⟨⟨g1, g2⟩, g3⟩ := h1
            exact ⟨by omega, g3⟩
          · obtain ⟨⟨g1, g2⟩, g3⟩ := h1
            exact ⟨by omega, g3⟩
      have hdisj1 : Disjoint ((Finset.range (L * (2 * Q))).filter
            (fun v => thSign L v = 1))
          ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx hy
        omega
      have hdisj2 : Disjoint (((Finset.range (L * (2 * Q))).filter
            (fun v => thSign L v = 1)) ∪
          ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1)))
          ((Finset.Ico (L * (2 * Q) + L) (L * (2 * Q) + L + L)).filter
            (fun v => thSign L v = 1)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ico] at hx hy
        rcases hx with hx | hx <;> omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1, ih]
      have hmid : ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
          (fun v => thSign L v = 1)).card = L := by
        have hset : (Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1) = Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L) := by
          apply Finset.filter_true_of_mem
          intro v hv
          rw [Finset.mem_Ico] at hv
          obtain ⟨j, r, hv2, hr⟩ : ∃ j r, v = L * j + r ∧ r < L := by
            refine ⟨v / L, v % L, ?_, Nat.mod_lt v hL⟩
            have hdm := Nat.div_add_mod v L
            omega
          have hj : j = 2 * Q := by
            have hdivj : v / L = 2 * Q := by
              apply Nat.div_eq_of_lt_le
              · have h1 : (2 * Q) * L = L * (2 * Q) := by ring
                omega
              · have h1 : (2 * Q + 1) * L = L * (2 * Q) + L := by ring
                omega
            have hdivj2 : v / L = j := by
              rw [hv2, div_block L j r hr]
            omega
          rw [hv2, thSign_block L j r hr, thSign_Lj L j hL, hj]
          simp
        rw [hset]
        simp [Nat.card_Ico]
      have hlast : ((Finset.Ico (L * (2 * Q) + L) (L * (2 * Q) + L + L)).filter
          (fun v => thSign L v = 1)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_Ico] at hv
        have hsign : thSign L v = 1 := hv.2
        have hlo : L * (2 * Q) + L ≤ v := hv.1.1
        obtain ⟨j, r, hv2, hr⟩ : ∃ j r, v = L * j + r ∧ r < L := by
          refine ⟨v / L, v % L, ?_, Nat.mod_lt v hL⟩
          have hdm := Nat.div_add_mod v L
          omega
        have hj : j = 2 * Q + 1 := by
          have hdivj : v / L = 2 * Q + 1 := by
            apply Nat.div_eq_of_lt_le
            · have h1 : (2 * Q + 1) * L = L * (2 * Q) + L := by ring
              omega
            · have h1 : (2 * Q + 1 + 1) * L = L * (2 * Q) + L + L := by ring
              omega
          have hdivj2 : v / L = j := by
            rw [hv2, div_block L j r hr]
          omega
        rw [hv2, thSign_block L j r hr, thSign_Lj L j hL, hj] at hsign
        simp at hsign
      rw [hmid, hlast]
      have hEq : L * Q + L + 0 = L * (Q + 1) := by ring
      omega
  have hsplitN : (Finset.range N).filter (fun v => thSign L v = 1) =
      ((Finset.range (L * (N / L))).filter (fun v => thSign L v = 1)) ∪
      ((Finset.Ico (L * (N / L)) N).filter (fun v => thSign L v = 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    constructor
    · intro ⟨hv, h1⟩
      by_cases hlt : v < L * (N / L)
      · exact Or.inl ⟨hlt, h1⟩
      · exact Or.inr ⟨⟨by omega, hv⟩, h1⟩
    · intro h
      rcases h with h1 | h1
      · obtain ⟨g1, g2⟩ := h1
        refine ⟨?_, g2⟩; omega
      · obtain ⟨⟨g1, g2⟩, g3⟩ := h1
        exact ⟨g2, g3⟩
  have hdisjN : Disjoint (((Finset.range (L * (N / L))).filter
        (fun v => thSign L v = 1)))
      (((Finset.Ico (L * (N / L)) N).filter (fun v => thSign L v = 1))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  rw [hsplitN, Finset.card_union_of_disjoint hdisjN]
  rcases Nat.even_or_odd (N / L) with hev | hod
  · obtain ⟨Q, hQ⟩ := hev
    have hfullN : ((Finset.range (L * (N / L))).filter
        (fun v => thSign L v = 1)).card = L * Q := by
      have h1 : L * (N / L) = L * (2 * Q) := by rw [hQ]; ring
      rw [h1]
      exact hfull Q
    have htail : ((Finset.Ico (L * (N / L)) N).filter
        (fun v => thSign L v = 1)).card = N % L := by
      have hset : (Finset.Ico (L * (N / L)) N).filter
          (fun v => thSign L v = 1) = Finset.Ico (L * (N / L)) N := by
        apply Finset.filter_true_of_mem
        intro v hv
        rw [Finset.mem_Ico] at hv
        obtain ⟨j, r, hv2, hr⟩ : ∃ j r, v = L * j + r ∧ r < L := by
          refine ⟨v / L, v % L, ?_, Nat.mod_lt v hL⟩
          have hdm := Nat.div_add_mod v L
          omega
        have hj : j = N / L := by
          have hdivj : v / L = N / L := by
            have hmodlt : N % L < L := Nat.mod_lt N hL
            have hdm := Nat.div_add_mod N L
            have h1 : L * (N / L) ≤ v := by omega
            have h2 : v < L * (N / L) + L := by omega
            apply Nat.div_eq_of_lt_le
            · have h3 : (N / L) * L = L * (N / L) := by ring
              omega
            · have h3 : (N / L + 1) * L = L * (N / L) + L := by ring
              omega
          have hdivj2 : v / L = j := by
            rw [hv2, div_block L j r hr]
          omega
        rw [hv2, thSign_block L j r hr, thSign_Lj L j hL, hj, hQ]
        rw [if_pos (by omega : (Q + Q) % 2 = 0)]
      rw [hset]
      have hcard : (Finset.Ico (L * (N / L)) N).card = N % L := by
        rw [Nat.card_Ico]
        have hdm := Nat.div_add_mod N L
        omega
      exact hcard
    have hpar : (N / L) % 2 = 0 := by omega
    rw [hfullN, htail, ite_eq_left hpar]
    have h1 : (N / L + 1) / 2 = Q := by omega
    rw [h1]
  · obtain ⟨Q, hQ⟩ := hod
    have hfullN : ((Finset.range (L * (N / L))).filter
        (fun v => thSign L v = 1)).card = L * (Q + 1) := by
      have h1 : L * (N / L) = L * (2 * Q) + L := by rw [hQ]; ring
      have hsplit2 : (Finset.range (L * (2 * Q) + L)).filter
          (fun v => thSign L v = 1) =
          ((Finset.range (L * (2 * Q))).filter (fun v => thSign L v = 1)) ∪
          ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        constructor
        · intro ⟨hv, h1⟩
          by_cases hlt : v < L * (2 * Q)
          · exact Or.inl ⟨hlt, h1⟩
          · exact Or.inr ⟨⟨by omega, hv⟩, h1⟩
        · intro h
          rcases h with h1 | h1
          · obtain ⟨g1, g2⟩ := h1
            refine ⟨?_, g2⟩; omega
          · obtain ⟨⟨g1, g2⟩, g3⟩ := h1
            refine ⟨?_, g3⟩; omega
      have hdisj2 : Disjoint ((Finset.range (L * (2 * Q))).filter
            (fun v => thSign L v = 1))
          ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx hy
        omega
      rw [h1, hsplit2, Finset.card_union_of_disjoint hdisj2, hfull Q]
      have hmid2 : ((Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
          (fun v => thSign L v = 1)).card = L := by
        have hset : (Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L)).filter
            (fun v => thSign L v = 1) = Finset.Ico (L * (2 * Q)) (L * (2 * Q) + L) := by
          apply Finset.filter_true_of_mem
          intro v hv
          rw [Finset.mem_Ico] at hv
          obtain ⟨j, r, hv2, hr⟩ : ∃ j r, v = L * j + r ∧ r < L := by
            refine ⟨v / L, v % L, ?_, Nat.mod_lt v hL⟩
            have hdm := Nat.div_add_mod v L
            omega
          have hj : j = 2 * Q := by
            have hdivj : v / L = 2 * Q := by
              apply Nat.div_eq_of_lt_le
              · have h1 : (2 * Q) * L = L * (2 * Q) := by ring
                omega
              · have h1 : (2 * Q + 1) * L = L * (2 * Q) + L := by ring
                omega
            have hdivj2 : v / L = j := by
              rw [hv2, div_block L j r hr]
            omega
          rw [hv2, thSign_block L j r hr, thSign_Lj L j hL, hj]
          simp
        rw [hset]
        simp [Nat.card_Ico]
      rw [hmid2]
      ring
    have htail : ((Finset.Ico (L * (N / L)) N).filter
        (fun v => thSign L v = 1)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_Ico] at hv
      have hsign : thSign L v = 1 := hv.2
      have hlo : L * (N / L) ≤ v := hv.1.1
      obtain ⟨j, r, hv2, hr⟩ : ∃ j r, v = L * j + r ∧ r < L := by
        refine ⟨v / L, v % L, ?_, Nat.mod_lt v hL⟩
        have hdm := Nat.div_add_mod v L
        omega
      have hj : j = N / L := by
        have hdivj : v / L = N / L := by
          have hmodlt : N % L < L := Nat.mod_lt N hL
          have hdm := Nat.div_add_mod N L
          apply Nat.div_eq_of_lt_le
          · have h3 : (N / L) * L = L * (N / L) := by ring
            omega
          · have h3 : (N / L + 1) * L = L * (N / L) + L := by ring
            omega
        have hdivj2 : v / L = j := by
          rw [hv2, div_block L j r hr]
        omega
      rw [hv2, thSign_block L j r hr, thSign_Lj L j hL, hj, hQ] at hsign
      simp at hsign
    have hodd1 : ¬ ((N / L) % 2 = 0) := by omega
    rw [hfullN, htail, ite_eq_right hodd1]
    have h1 : (N / L + 1) / 2 = Q + 1 := by omega
    rw [h1]

theorem cntTh_Ico (L lo hi : ℕ) (hL : 0 < L) (hlo : lo ≤ hi) :
    ((Finset.Ico lo hi).filter (fun v => thSign L v = 1)).card =
      ((Finset.range hi).filter (fun v => thSign L v = 1)).card -
      ((Finset.range lo).filter (fun v => thSign L v = 1)).card := by
  have hsplit : (Finset.range hi).filter (fun v => thSign L v = 1) =
      ((Finset.range lo).filter (fun v => thSign L v = 1)) ∪
      ((Finset.Ico lo hi).filter (fun v => thSign L v = 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    constructor
    · intro ⟨hv, h1⟩
      by_cases hlt : v < lo
      · exact Or.inl ⟨hlt, h1⟩
      · exact Or.inr ⟨⟨by omega, hv⟩, h1⟩
    · intro h
      rcases h with h1 | h1
      · obtain ⟨g1, g2⟩ := h1
        refine ⟨?_, g2⟩; omega
      · obtain ⟨⟨g1, g2⟩, g3⟩ := h1
        exact ⟨g2, g3⟩
  have hdisj : Disjoint ((Finset.range lo).filter (fun v => thSign L v = 1))
      ((Finset.Ico lo hi).filter (fun v => thSign L v = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj] at *
  omega

/-- Count of `A = 1` on `[K-a, K)`. -/
theorem cntA_a (a K : ℕ) (ha : 1 ≤ a) (hK : 1 ≤ K) :
    ((Finset.Ico (K - a) K).filter (fun v => sgnA a v = 1)).card =
      if (K / a) % 2 = 0 then K % a else a - K % a := by
  have hL : (0 : ℕ) < a := by omega
  have hlo : K - a ≤ K := by omega
  have h1 : ((Finset.Ico (K - a) K).filter (fun v => sgnA a v = 1)).card =
      ((Finset.range K).filter (fun v => thSign a v = 1)).card -
      ((Finset.range (K - a)).filter (fun v => thSign a v = 1)).card := by
    unfold sgnA
    exact cntTh_Ico a (K - a) K hL hlo
  rw [h1, cntTh_prefix a K hL, cntTh_prefix a (K - a) hL]
  by_cases hKa : a ≤ K
  · have hq : 1 ≤ K / a := (Nat.le_div_iff_mul_le hL).mpr (by omega)
    have hA : a * (K / a - 1) + a = a * (K / a) := by
      have h5 : K / a = (K / a - 1) + 1 := by omega
      calc a * (K / a - 1) + a = a * ((K / a - 1) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
        _ = a * (K / a) := by rw [← h5]
    have hdmK : a * (K / a) + K % a = K := Nat.div_add_mod K a
    have hExp : K - a = K % a + a * (K / a - 1) := by omega
    have hdivKm : (K - a) / a = K / a - 1 := by
      rw [hExp, Nat.add_mul_div_left _ _ hL,
        Nat.div_eq_of_lt (Nat.mod_lt K hL), zero_add]
    have hmodKm : (K - a) % a = K % a := by
      rw [hExp, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.mod_lt K hL)]
    rw [hdivKm, hmodKm]
    have hmodlt : K % a < a := Nat.mod_lt K hL
    by_cases hpar : (K / a) % 2 = 0
    · have hn : ¬ ((K / a - 1) % 2 = 0) := by omega
      have h1 : (K / a + 1) / 2 = K / a / 2 := by omega
      have h2 : ((K / a - 1) + 1) / 2 = K / a / 2 := by omega
      rw [h1, h2]
      simp only [hpar, hn, ↓reduceIte]
      omega
    · have hp : (K / a - 1) % 2 = 0 := by omega
      have h1 : (K / a + 1) / 2 = K / a / 2 + 1 := by omega
      have h2 : ((K / a - 1) + 1) / 2 = K / a / 2 := by omega
      have hmul : a * (K / a / 2 + 1) = a * (K / a / 2) + a := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h1, h2]
      simp only [hpar, hp, ↓reduceIte]
      omega
  · have hEq : K - a = 0 := by omega
    have hdiv : K / a = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : K % a = K := Nat.mod_eq_of_lt (by omega)
    rw [hEq, hdiv, hmod]
    simp


/-- Count of `A = 1` on `[K-(a+1), K)`. -/
theorem cntA_b (a K : ℕ) (ha : 1 ≤ a) (hK : 1 ≤ K) :
    ((Finset.Ico (K - (a + 1)) K).filter (fun v => sgnA a v = 1)).card =
      if (K / a) % 2 = 0 then
        (if K % a = 0 then 1 else K % a)
      else
        (if K % a = 0 then a else a + 1 - K % a) := by
  have hL : (0 : ℕ) < a := by omega
  have hlo : K - (a + 1) ≤ K := by omega
  have h1 : ((Finset.Ico (K - (a + 1)) K).filter (fun v => sgnA a v = 1)).card =
      ((Finset.range K).filter (fun v => thSign a v = 1)).card -
      ((Finset.range (K - (a + 1))).filter (fun v => thSign a v = 1)).card := by
    unfold sgnA
    exact cntTh_Ico a (K - (a + 1)) K hL hlo
  rw [h1, cntTh_prefix a K hL, cntTh_prefix a (K - (a + 1)) hL]
  have hmodlt : K % a < a := Nat.mod_lt K hL
  have hdmK : a * (K / a) + K % a = K := Nat.div_add_mod K a
  by_cases hKka : a + 1 ≤ K
  · have hq1 : 1 ≤ K / a := (Nat.le_div_iff_mul_le hL).mpr (by omega)
    have hA1 : a * (K / a - 1) + a = a * (K / a) := by
      have h5 : K / a = (K / a - 1) + 1 := by omega
      calc a * (K / a - 1) + a = a * ((K / a - 1) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
        _ = a * (K / a) := by rw [← h5]
    by_cases hr0 : K % a = 0
    · have hdmK0 : a * (K / a) = K := by
        have h := hdmK
        rw [hr0, add_zero] at h
        exact h
      have hq2 : 2 ≤ K / a := by
        have h7 : a + a ≤ a * (K / a) := by
          have h1' : 1 ≤ K / a := by
            have hge : 1 * a ≤ K := by omega
            have h8 : (1:ℕ) * a = a := by rw [one_mul]
            exact (Nat.le_div_iff_mul_le hL).mpr (by omega)
          have h2a : a * 2 = a + a := by ring
          have h3a : a * 1 ≤ a * (K / a) := Nat.mul_le_mul_left a h1'
          rw [mul_one] at h3a
          have h4a : a * (K / a) = a * (K / a - 1) + a := by
            have h5 : K / a = (K / a - 1) + 1 := by omega
            calc a * (K / a) = a * ((K / a - 1) + 1) := by rw [← h5]
              _ = a * (K / a - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
          have h5a : a ≤ a * (K / a - 1) := by
            have hpos : 1 ≤ K / a - 1 := by
              by_contra hc
              push Not at hc
              have h6 : K / a - 1 = 0 := by omega
              rw [h6, mul_zero] at h4a
              omega
            have h7a : a * 1 ≤ a * (K / a - 1) := Nat.mul_le_mul_left a hpos
            rw [mul_one] at h7a
            exact h7a
          omega
        apply (Nat.le_div_iff_mul_le hL).mpr
        have h6 : (2:ℕ) * a = a + a := by ring
        rw [h6]
        rw [hdmK0] at h7
        exact h7
      have hA2 : a * (K / a - 2) + a + a = a * (K / a) := by
        have h5 : K / a = (K / a - 2) + 2 := by omega
        calc a * (K / a - 2) + a + a = a * ((K / a - 2) + 2) := by
              rw [Nat.mul_add]; ring
          _ = a * (K / a) := by rw [← h5]
      have hExp : K - (a + 1) = (a - 1) + a * (K / a - 2) := by
        omega
      have hdivKm : (K - (a + 1)) / a = K / a - 2 := by
        rw [hExp, Nat.add_mul_div_left _ _ hL,
          Nat.div_eq_of_lt (by omega : a - 1 < a), zero_add]
      have hmodKm : (K - (a + 1)) % a = a - 1 := by
        rw [hExp, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : a - 1 < a)]
      rw [hdivKm, hmodKm]
      by_cases hpar : (K / a) % 2 = 0
      · have hp2 : (K / a - 2) % 2 = 0 := by omega
        have h1' : (K / a + 1) / 2 = K / a / 2 := by omega
        have h2' : ((K / a - 2) + 1) / 2 = K / a / 2 - 1 := by omega
        have hmulA : a * (K / a / 2) = a * (K / a / 2 - 1) + a := by
          have hp1 : 1 ≤ K / a / 2 := by omega
          have h5 : K / a / 2 = (K / a / 2 - 1) + 1 := by omega
          calc a * (K / a / 2) = a * ((K / a / 2 - 1) + 1) := by rw [← h5]
            _ = a * (K / a / 2 - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
        rw [h1', h2']
        simp only [hpar, hp2, hr0, ↓reduceIte]
        omega
      · have hp2 : ¬ ((K / a - 2) % 2 = 0) := by omega
        have h1' : (K / a + 1) / 2 = K / a / 2 + 1 := by omega
        have h2' : ((K / a - 2) + 1) / 2 = K / a / 2 := by omega
        have hmulA : a * (K / a / 2 + 1) = a * (K / a / 2) + a := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [h1', h2']
        simp only [hpar, hp2, hr0, ↓reduceIte]
        omega
    · have hr1 : 1 ≤ K % a := by omega
      have hExp : K - (a + 1) = (K % a - 1) + a * (K / a - 1) := by omega
      have hdivKm : (K - (a + 1)) / a = K / a - 1 := by
        rw [hExp, Nat.add_mul_div_left _ _ hL,
          Nat.div_eq_of_lt (by omega : K % a - 1 < a), zero_add]
      have hmodKm : (K - (a + 1)) % a = K % a - 1 := by
        rw [hExp, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : K % a - 1 < a)]
      rw [hdivKm, hmodKm]
      by_cases hpar : (K / a) % 2 = 0
      · have hn : ¬ ((K / a - 1) % 2 = 0) := by omega
        have h1' : (K / a + 1) / 2 = K / a / 2 := by omega
        have h2' : ((K / a - 1) + 1) / 2 = K / a / 2 := by omega
        rw [h1', h2']
        simp only [hpar, hn, hr0, ↓reduceIte]
        omega
      · have hp : (K / a - 1) % 2 = 0 := by omega
        have h1' : (K / a + 1) / 2 = K / a / 2 + 1 := by omega
        have h2' : ((K / a - 1) + 1) / 2 = K / a / 2 := by omega
        have hmulA : a * (K / a / 2 + 1) = a * (K / a / 2) + a := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [h1', h2']
        simp only [hpar, hp, hr0, ↓reduceIte]
        omega
  · have hKlt : K < a + 1 := by omega
    have hEq : K - (a + 1) = 0 := by omega
    have hdiv : K / a = 0 ∨ (K / a = 1 ∧ K % a = 0) := by
      by_cases hKa : a ≤ K
      · have hq1 : K / a = 1 := by
          apply Nat.div_eq_of_lt_le
          · omega
          · omega
        have hr0 : K % a = 0 := by
          rw [hq1] at hdmK
          omega
        exact Or.inr ⟨hq1, hr0⟩
      · exact Or.inl (Nat.div_eq_of_lt (by omega))
    rw [hEq]
    rcases hdiv with hdiv | ⟨hdiv, hmod⟩
    · have hprefix0 : ((Finset.range 0).filter (fun v => thSign a v = 1)).card = 0 := by simp
      have hKlt2 : K < a := by
        by_contra hge
        push Not at hge
        have h1 : 1 ≤ K / a := (Nat.le_div_iff_mul_le hL).mpr (by omega)
        omega
      have hmodKm : K % a = K := Nat.mod_eq_of_lt hKlt2
      rw [hdiv, hmodKm]
      have h0mod : (0 : ℕ) / a = 0 := Nat.zero_div a
      have h0mod2 : (0 : ℕ) % a = 0 := Nat.zero_mod a
      rw [h0mod, h0mod2]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
      by_cases hKr : K = 0
      · exfalso; omega
      · have hTrue : (True : Prop) = True := rfl
        simp only [hTrue, if_true]
        by_cases hKr0 : K = 0
        · exfalso; exact hKr hKr0
        · rw [if_neg hKr0]
          omega
    · rw [hdiv, hmod]
      simp

/-- W-edge `++` count: `#{j : a*(2j+2) < K}` in closed form. -/
theorem cardW_eq (a K : ℕ) (ha : 1 ≤ a) (hK : 1 ≤ K) :
    ((Finset.range K).filter (fun v => v % a = a - 1 ∧ (v / a) % 2 = 0 ∧
      v + (a + 1) < K)).card =
    if K % a = 0 then (K / a - 1) / 2 else (K / a) / 2 := by
  have hL : (0 : ℕ) < a := by omega
  have hdmK : a * (K / a) + K % a = K := Nat.div_add_mod K a
  have hmodlt : K % a < a := Nat.mod_lt K hL
  have hqle : K / a ≤ K := Nat.div_le_self K a
  have hset : (Finset.range K).filter (fun v => v % a = a - 1 ∧
        (v / a) % 2 = 0 ∧ v + (a + 1) < K) =
      ((Finset.range K).filter (fun u => a * u + (a - 1) < K ∧ u % 2 = 0 ∧
        a * (u + 2) < K)).image (fun u => a * u + (a - 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨hvK, hrm, hpar, hlt⟩
      have hdm : v = a * (v / a) + (a - 1) := by
        have h := Nat.div_add_mod v a
        rw [hrm] at h
        omega
      have h4 : a * ((v / a) + 2) = a * (v / a) + 2 * a := by ring
      have hqle2 : v / a ≤ v := Nat.div_le_self v a
      refine ⟨v / a, ⟨by omega, by omega, hpar, by omega⟩, ?_⟩
      · omega
    · intro ⟨u, ⟨huK, hlt1, hupar2, hult⟩, hveq⟩
      subst hveq
      have hdm : a * u + (a - 1) = a * u + (a - 1) := rfl
      have hmodv : (a * u + (a - 1)) % a = a - 1 := by
        rw [add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : a - 1 < a)]
      have hdivv : (a * u + (a - 1)) / a = u := by
        rw [add_comm, Nat.add_mul_div_left _ _ hL,
          Nat.div_eq_of_lt (by omega : a - 1 < a), zero_add]
      have h4 : a * (u + 2) = a * u + 2 * a := by ring
      refine ⟨by omega, hmodv, by rw [hdivv]; exact hupar2, by omega⟩
  have hfilter : (Finset.range K).filter (fun u => a * u + (a - 1) < K ∧
        u % 2 = 0 ∧ a * (u + 2) < K) =
      ((Finset.range K).filter (fun j => a * (2 * j + 2) < K ∧ j < K)).image
        (fun j => 2 * j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨huK, hlt1, hupar, hlt2⟩
      obtain ⟨j, hj⟩ : ∃ j, u = 2 * j := ⟨u / 2, by omega⟩
      have hule : u ≤ a * u + (a - 1) := by
        have h1 : u ≤ a * u := by
          calc u = 1 * u := by rw [one_mul]
            _ ≤ a * u := Nat.mul_le_mul_right u ha
        omega
      subst hj
      have h1 : j < K := by
        have hle : j ≤ a * (2 * j + 2) := by
          calc j ≤ 2 * j + 2 := by omega
            _ = 1 * (2 * j + 2) := by rw [one_mul]
            _ ≤ a * (2 * j + 2) := Nat.mul_le_mul_right _ ha
        omega
      refine ⟨j, ?_, rfl⟩
      exact ⟨h1, ⟨hlt2, h1⟩⟩
    · intro ⟨j, ⟨hk1, hk2⟩, hujeq⟩
      subst hujeq
      have h4 : a * (2 * j + 2) = a * (2 * j) + 2 * a := by ring
      have hle : 2 * j ≤ a * (2 * j + 2) := by
        calc 2 * j ≤ 2 * j + 2 := by omega
          _ = 1 * (2 * j + 2) := by rw [one_mul]
          _ ≤ a * (2 * j + 2) := Nat.mul_le_mul_right _ ha
      refine ⟨by omega, by omega, by simp, by omega⟩
  have hinj1 : Set.InjOn (fun u => a * u + (a - 1))
      ↑((Finset.range K).filter (fun u => a * u + (a - 1) < K ∧ u % 2 = 0 ∧
        a * (u + 2) < K)) := by
    intro x _ y _ hxy
    simp only at hxy
    have h1 : a * x = a * y := by omega
    exact Nat.mul_left_cancel hL h1
  have hinj2 : Set.InjOn (fun j => 2 * j)
      ↑((Finset.range K).filter (fun j => a * (2 * j + 2) < K ∧ j < K)) := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  have hcard_filter : ((Finset.range K).filter (fun j => a * (2 * j + 2) < K ∧
        j < K)).card = if K % a = 0 then (K / a - 1) / 2 else (K / a) / 2 := by
    by_cases hr0 : K % a = 0
    · rw [if_pos hr0]
      rw [hr0, add_zero] at hdmK
      have hsetj : (Finset.range K).filter (fun j => a * (2 * j + 2) < K ∧ j < K) =
          Finset.range ((K / a - 1) / 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨hjK, hlt, hjK'⟩
          have hlt2 : 2 * j + 2 < K / a := by
            by_contra hge
            push Not at hge
            have h3 : a * (K / a) ≤ a * (2 * j + 2) :=
              Nat.mul_le_mul_left a hge
            omega
          omega
        · intro hj'
          have hlt2 : 2 * j + 2 < K / a := by omega
          have h3 : a * (2 * j + 2) < a * (K / a) :=
            Nat.mul_lt_mul_of_pos_left hlt2 hL
          exact ⟨by omega, by omega, by omega⟩
      rw [hsetj, Finset.card_range]
    · rw [if_neg hr0]
      have hr1 : 1 ≤ K % a := by omega
      have hsetj : (Finset.range K).filter (fun j => a * (2 * j + 2) < K ∧ j < K) =
          Finset.range ((K / a) / 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨hjK, hlt, hjK'⟩
          have hle1 : 2 * j + 2 ≤ K / a := by
            by_contra hgt
            push Not at hgt
            have h3 : a * (K / a + 1) ≤ a * (2 * j + 2) :=
              Nat.mul_le_mul_left a hgt
            have h4 : a * (K / a + 1) = a * (K / a) + a := by
              rw [Nat.mul_add, Nat.mul_one]
            omega
          omega
        · intro hj'
          have hle1 : 2 * j + 2 ≤ K / a := by omega
          have h3 : a * (2 * j + 2) ≤ a * (K / a) :=
            Nat.mul_le_mul_left a hle1
          exact ⟨by omega, by omega, by omega⟩
      rw [hsetj, Finset.card_range]
  rw [hset, Finset.card_image_of_injOn hinj1, hfilter,
    Finset.card_image_of_injOn hinj2, hcard_filter]


/-- Cross `a`-step `++` count: `0` if `t` even, else `cntA_a`. -/
theorem cardX_a (a n K t : ℕ) (ha : 1 ≤ a) (hN : n - K = (a + 1) * (t - 1) + a)
    (ht : 1 ≤ t) (hK : K ≤ n) (hKn : K ≤ n - a) (hK1 : 1 ≤ K) :
    ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
      sgnA a v = 1 ∧ sgnBr a n (v + a) = 1)).card =
    if t % 2 = 1 then ((Finset.Ico (K - a) K).filter (fun v => sgnA a v = 1)).card
    else 0 := by
  have hL : (0 : ℕ) < a + 1 := by omega
  have hval : thSign (a + 1) ((a + 1) * (t - 1)) =
      (if (t - 1) % 2 = 0 then (1 : ℤ) else -1) := thSign_Lj _ _ hL
  have hset : (Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnA a v = 1 ∧ sgnBr a n (v + a) = 1) =
      ((Finset.Ico (K - a) K).filter (fun v => sgnA a v = 1)).filter
        (fun v => sgnBr a n (v + a) = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro ⟨hvn, hvK, hKv, hva, h1, h2⟩
      have hcross := sgnBr_cross_a a n K t v ha hN ht hK (by omega) hvK hva
      have h2' : sgnBr a n (v + a) = 1 := h2
      exact ⟨⟨⟨by omega, hvK⟩, h1⟩, h2'⟩
    · intro ⟨⟨⟨hvlo, hvK⟩, h1⟩, h2⟩
      have hva : v + a < n := by omega
      refine ⟨by omega, hvK, by omega, hva, h1, h2⟩
  rw [hset]
  by_cases htodd : t % 2 = 1
  · have hpar : (t - 1) % 2 = 0 := by omega
    rw [ite_eq_left htodd]
    rw [Finset.filter_true_of_mem]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_Ico] at hv
    obtain ⟨⟨hvlo, hvK⟩, _⟩ := hv
    have hva : v + a < n := by omega
    have hcross := sgnBr_cross_a a n K t v ha hN ht hK hvlo hvK hva
    rw [hcross, hval, ite_eq_left hpar]
  · have hpar : ¬ ((t - 1) % 2 = 0) := by omega
    rw [ite_eq_right htodd]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_Ico] at hv
    have hv2 := hv.2
    obtain ⟨hvlo, hvK⟩ := hv.1.1
    have hva : v + a < n := by omega
    have h2b : sgnBr a n (v + a) = 1 := hv.2
    have hcross := sgnBr_cross_a a n K t v ha hN ht hK hvlo hvK hva
    rw [hcross, hval, ite_eq_right hpar] at h2b
    norm_num at h2b

/-- Cross `(a+1)`-step `++` count. -/
theorem cardX_a1 (a n K t : ℕ) (ha : 1 ≤ a) (hN : n - K = (a + 1) * (t - 1) + a)
    (ht : 1 ≤ t) (hK : K ≤ n) (hKn : K ≤ n - a) (hK1 : 1 ≤ K) :
    ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
      v + (a + 1) < n ∧ sgnA a v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)).card =
    if t % 2 = 1 then
      ((Finset.Ico (K - (a + 1)) K).filter (fun v => sgnA a v = 1)).card -
      (if sgnA a (K - 1) = 1 then 1 else 0)
    else
      (if sgnA a (K - 1) = 1 then 1 else 0) := by
  have hL : (0 : ℕ) < a + 1 := by omega
  have hval : thSign (a + 1) ((a + 1) * (t - 1)) =
      (if (t - 1) % 2 = 0 then (1 : ℤ) else -1) := thSign_Lj _ _ hL
  have hsignK1 : sgnA a (K - 1) = thSign a (a * ((K - 1) / a)) :=
    sgnA_Ksub1 a K ha hK1
  by_cases htodd : t % 2 = 1
  · have hpar : (t - 1) % 2 = 0 := by omega
    rw [ite_eq_left htodd]
    have hset : (Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
          v + (a + 1) < n ∧ sgnA a v = 1 ∧
          sgnBr a n (v + (a + 1)) = 1) =
        ((Finset.Ico (K - (a + 1)) K).filter (fun v => sgnA a v = 1)).erase (K - 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
        Finset.mem_erase]
      constructor
      · intro ⟨hvn, hvK, hKv, hva, h1, h2⟩
        have hvne : v ≠ K - 1 := by
          intro hv_eq
          subst hv_eq
          by_cases ht1case : t = 1
          · subst ht1case
            have hN1 : n - K = a := by
              have h := hN
              simp at h
              omega
            have hle : K ≤ n - (a + 1) := by
              have hN' := hN
              have hKle : K ≤ n := hK
              omega
            omega
          · have ht3 : 3 ≤ t := by omega
            have hBrv : sgnBr a n (K - 1 + (a + 1)) = -1 := by
              have hval2 : sgnBr a n (K - 1 + (a + 1)) =
                  thSign (a + 1) ((a + 1) * (t - 2)) := by
                unfold sgnBr thSign
                have h1 : n - 1 - (K - 1 + (a + 1)) = (a + 1) * (t - 2) + a := by
                  have h2 : (a + 1) * (t - 2) + a + 1 = (a + 1) * (t - 1) := by
                    have h5 : t - 2 + 1 = t - 1 := by omega
                    have h6 : (a + 1) * (t - 2) + a + 1 = (a + 1) * (t - 2) + (a + 1) := by ring
                    have h7 : (a + 1) * (t - 2) + (a + 1) = (a + 1) * (t - 2 + 1) := by ring
                    rw [h5] at h7
                    rw [h6, h7]
                  have h3 : (a + 1) * (t - 1) + a = n - K := hN.symm
                  have h4 : n - K - 1 = (a + 1) * (t - 1) + a - 1 := by omega
                  omega
                rw [h1]
                have hdiv1 : ((a + 1) * (t - 2) + a) / (a + 1) = t - 2 := by
                  rw [add_comm, Nat.add_mul_div_left _ _ hL,
                    Nat.div_eq_of_lt (by omega : a < a + 1), zero_add]
                have hdiv2 : ((a + 1) * (t - 2)) / (a + 1) = t - 2 :=
                  Nat.mul_div_cancel_left _ hL
                rw [hdiv1, hdiv2]
              rw [hval2, thSign_Lj _ _ hL]
              have hpar2 : ¬ ((t - 2) % 2 = 0) := by omega
              rw [ite_eq_right hpar2]
            rw [hBrv] at h2
            norm_num at h2
        have hmem : v ∈ (Finset.Ico (K - (a + 1)) K).filter
          (fun v => sgnA a v = 1) := by
          simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, hvK⟩, h1⟩
        have hmem2 : (K - (a + 1) ≤ v ∧ v < K) ∧ sgnA a v = 1 := by
          have h := Finset.mem_filter.mp hmem
          obtain ⟨h1, h2⟩ := h
          rw [Finset.mem_Ico] at h1
          exact ⟨h1, h2⟩
        exact ⟨hvne, hmem2⟩
      · intro ⟨hvne, hmem⟩
        have hv2 : (K - (a + 1) ≤ v ∧ v < K) ∧ sgnA a v = 1 := hmem
        obtain ⟨⟨hvlo, hvK⟩, h1⟩ := hv2
        have hva : v + (a + 1) < n := by
          have h1 : K + a ≤ n := by omega
          have h3 : v + (a + 1) ≤ K + a - 1 := by omega
          have h8 : v + (a + 1) < n := by omega
          exact h8
        have hcross := sgnBr_cross_a1 a n K t v ha hN ht hK hvlo hvK hvne hva
        exact ⟨by omega, hvK, by omega, hva, h1,
          by rw [hcross, hval, ite_eq_left hpar]⟩
    rw [hset]
    by_cases hA : sgnA a (K - 1) = 1
    · have hmem : K - 1 ∈ (Finset.Ico (K - (a + 1)) K).filter
          (fun v => sgnA a v = 1) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hA⟩
      rw [Finset.card_erase_of_mem hmem, ite_eq_left hA]
    · have hnotmem : K - 1 ∉ (Finset.Ico (K - (a + 1)) K).filter
          (fun v => sgnA a v = 1) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega
      rw [Finset.erase_eq_of_notMem hnotmem, ite_eq_right hA, Nat.sub_zero]
  · have hpar : ¬ ((t - 1) % 2 = 0) := by omega
    have ht2 : 2 ≤ t := by omega
    rw [ite_eq_right htodd]
    by_cases hA : sgnA a (K - 1) = 1
    · rw [ite_eq_left hA]
      have hset : (Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
            v + (a + 1) < n ∧ sgnA a v = 1 ∧
            sgnBr a n (v + (a + 1)) = 1) = {K - 1} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          Finset.mem_singleton]
        constructor
        · intro ⟨hvn, hvK, hKv, hva, h1, h2⟩
          by_cases hv_eq : v = K - 1
          · exact hv_eq
          · have hcross := sgnBr_cross_a1 a n K t v ha hN ht hK
              (by omega) hvK hv_eq hva
            rw [hcross, hval, ite_eq_right hpar] at h2
            norm_num at h2
        · intro hveq
          subst hveq
          have hva : K - 1 + (a + 1) < n := by
            by_cases ht1case : t = 1
            · exfalso
              have hN1 : n - K = a := by
                have h := hN
                rw [ht1case] at h
                simp at h
                omega
              omega
            · have h1 : K + a ≤ n - 1 := by
                have hN' := hN
                have hKle : K ≤ n := hK
                have h5 : n - K = (a + 1) * (t - 1) + a := hN'
                have h6 : a + 1 ≤ (a + 1) * (t - 1) + a + 1 := by omega
                have h7 : t ≥ 2 := by omega
                have h8 : (a + 1) * (t - 1) ≥ a + 1 := by
                  have h9 : (a + 1) * 1 ≤ (a + 1) * (t - 1) := by
                    apply Nat.mul_le_mul_left
                    omega
                  have h10 : (a + 1) * 1 = a + 1 := by ring
                  omega
                omega
              have h7 : (K - 1) + (a + 1) = K + a := by omega
              have h8 : (K - 1) + (a + 1) < n := by omega
              exact h8
          have hBrv : sgnBr a n (K - 1 + (a + 1)) = 1 := by
            have hval2 : sgnBr a n (K - 1 + (a + 1)) =
                thSign (a + 1) ((a + 1) * (t - 2)) := by
              unfold sgnBr thSign
              have h1 : n - 1 - (K - 1 + (a + 1)) = (a + 1) * (t - 2) + a := by
                have h2 : (a + 1) * (t - 2) + a + 1 = (a + 1) * (t - 1) := by
                  have h5 : t - 2 + 1 = t - 1 := by omega
                  have h6 : (a + 1) * (t - 2) + a + 1 = (a + 1) * (t - 2) + (a + 1) := by ring
                  have h7 : (a + 1) * (t - 2) + (a + 1) = (a + 1) * (t - 2 + 1) := by ring
                  rw [h5] at h7
                  rw [h6, h7]
                have h3 : (a + 1) * (t - 1) + a = n - K := hN.symm
                have h4 : n - K - 1 = (a + 1) * (t - 1) + a - 1 := by omega
                omega
              rw [h1]
              have hdiv1 : ((a + 1) * (t - 2) + a) / (a + 1) = t - 2 := by
                rw [add_comm, Nat.add_mul_div_left _ _ hL,
                  Nat.div_eq_of_lt (by omega : a < a + 1), zero_add]
              have hdiv2 : ((a + 1) * (t - 2)) / (a + 1) = t - 2 :=
                Nat.mul_div_cancel_left _ hL
              rw [hdiv1, hdiv2]
            rw [hval2, thSign_Lj _ _ hL]
            have ht2p : (t - 2) % 2 = 0 := by omega
            rw [ite_eq_left ht2p]
          exact ⟨by omega, by omega, by omega, hva, hA, hBrv⟩
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right hA]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hv
      by_cases hv_eq : v = K - 1
      · subst hv_eq
        exact hA h1
      · have hcross := sgnBr_cross_a1 a n K t v ha hN ht hK
          (by omega) hvK hv_eq hva
        rw [hcross, hval, ite_eq_right hpar] at h2
        norm_num at h2


/-! ## Splice gap: `g = 1` when `K ≥ 1` -/

/-- The total `++` count of the splice certificate at step `a` splits into
LL / X / RR. -/
theorem certPi_pp_a (a n K : ℕ) (ha : 1 ≤ a) (hK : K ≤ n) (hK1 : 1 ≤ K) :
    ((Finset.range (n - a)).filter (fun v => certPi a n K v = 1 ∧
      certPi a n K (v + a) = 1)).card =
    ((Finset.range K).filter (fun v => v + a < K ∧ sgnA a v = 1 ∧
      sgnA a (v + a) = 1)).card +
    ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
      sgnA a v = 1 ∧ sgnBr a n (v + a) = 1)).card +
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
      sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1)).card := by
  have hset : (Finset.range (n - a)).filter (fun v => certPi a n K v = 1 ∧
        certPi a n K (v + a) = 1) =
      ((Finset.range K).filter (fun v => v + a < K ∧ sgnA a v = 1 ∧
        sgnA a (v + a) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnA a v = 1 ∧ sgnBr a n (v + a) = 1)) ∪
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
        sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · intro ⟨hv, h1, h2⟩
      have hva : v + a < n := by omega
      by_cases hvK : v < K
      · by_cases hv2K : v + a < K
        · left; left
          have e1 : certPi a n K v = sgnA a v := by
            unfold certPi; rw [ite_eq_left hvK]
          have e2 : certPi a n K (v + a) = sgnA a (v + a) := by
            unfold certPi; rw [ite_eq_left hv2K]
          exact ⟨by omega, hv2K, by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩
        · left; right
          have e1 : certPi a n K v = sgnA a v := by
            unfold certPi; rw [ite_eq_left hvK]
          have e2 : certPi a n K (v + a) = sgnBr a n (v + a) := by
            unfold certPi; rw [ite_eq_right (by omega : ¬ (v + a < K))]
          exact ⟨by omega, hvK, by omega, hva, by rw [← e1]; exact h1,
            by rw [← e2]; exact h2⟩
      · right
        have e1 : certPi a n K v = sgnBr a n v := by
          unfold certPi; rw [ite_eq_right hvK]
        have e2 : certPi a n K (v + a) = sgnBr a n (v + a) := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v + a < K))]
        exact ⟨by omega, by omega, hva, by rw [← e1]; exact h1,
          by rw [← e2]; exact h2⟩
    · intro hmem
      rcases hmem with (hL | hX) | hR
      · obtain ⟨hvK, hvlt, h1, h2⟩ := hL
        have e1 : certPi a n K v = sgnA a v := by
          unfold certPi; rw [ite_eq_left (by omega : v < K)]
        have e2 : certPi a n K (v + a) = sgnA a (v + a) := by
          unfold certPi; rw [ite_eq_left hvlt]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hX
        have e1 : certPi a n K v = sgnA a v := by
          unfold certPi; rw [ite_eq_left hvK]
        have e2 : certPi a n K (v + a) = sgnBr a n (v + a) := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v + a < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hKv, hva, h1, h2⟩ := hR
        have e1 : certPi a n K v = sgnBr a n v := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v < K))]
        have e2 : certPi a n K (v + a) = sgnBr a n (v + a) := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v + a < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
  rw [hset]
  have hd1 : Disjoint ((Finset.range K).filter (fun v => v + a < K ∧
        sgnA a v = 1 ∧ sgnA a (v + a) = 1))
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnA a v = 1 ∧ sgnBr a n (v + a) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    omega
  have hd2 : Disjoint (((Finset.range K).filter (fun v => v + a < K ∧
        sgnA a v = 1 ∧ sgnA a (v + a) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + a ∧ v + a < n ∧
        sgnA a v = 1 ∧ sgnBr a n (v + a) = 1)))
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + a < n ∧
        sgnBr a n v = 1 ∧ sgnBr a n (v + a) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hx with hx | hx <;> omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- The total `++` count of the splice certificate at step `a+1` splits into
LL / X / RR. -/
theorem certPi_pp_a1 (a n K : ℕ) (ha : 1 ≤ a) (hK : K ≤ n) (hK1 : 1 ≤ K) :
    ((Finset.range (n - (a + 1))).filter (fun v => certPi a n K v = 1 ∧
      certPi a n K (v + (a + 1)) = 1)).card =
    ((Finset.range K).filter (fun v => v + (a + 1) < K ∧ sgnA a v = 1 ∧
      sgnA a (v + (a + 1)) = 1)).card +
    ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
      v + (a + 1) < n ∧ sgnA a v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)).card +
    ((Finset.range n).filter (fun v => K ≤ v ∧ v + (a + 1) < n ∧
      sgnBr a n v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)).card := by
  have hset : (Finset.range (n - (a + 1))).filter (fun v => certPi a n K v = 1 ∧
        certPi a n K (v + (a + 1)) = 1) =
      ((Finset.range K).filter (fun v => v + (a + 1) < K ∧ sgnA a v = 1 ∧
        sgnA a (v + (a + 1)) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
        v + (a + 1) < n ∧ sgnA a v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)) ∪
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + (a + 1) < n ∧
        sgnBr a n v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · intro ⟨hv, h1, h2⟩
      have hva : v + (a + 1) < n := by omega
      by_cases hvK : v < K
      · by_cases hv2K : v + (a + 1) < K
        · left; left
          have e1 : certPi a n K v = sgnA a v := by
            unfold certPi; rw [ite_eq_left hvK]
          have e2 : certPi a n K (v + (a + 1)) = sgnA a (v + (a + 1)) := by
            unfold certPi; rw [ite_eq_left hv2K]
          exact ⟨by omega, hv2K, by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩
        · left; right
          have e1 : certPi a n K v = sgnA a v := by
            unfold certPi; rw [ite_eq_left hvK]
          have e2 : certPi a n K (v + (a + 1)) = sgnBr a n (v + (a + 1)) := by
            unfold certPi; rw [ite_eq_right (by omega : ¬ (v + (a + 1) < K))]
          exact ⟨by omega, hvK, by omega, hva, by rw [← e1]; exact h1,
            by rw [← e2]; exact h2⟩
      · right
        have e1 : certPi a n K v = sgnBr a n v := by
          unfold certPi; rw [ite_eq_right hvK]
        have e2 : certPi a n K (v + (a + 1)) = sgnBr a n (v + (a + 1)) := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v + (a + 1) < K))]
        exact ⟨by omega, by omega, hva, by rw [← e1]; exact h1,
          by rw [← e2]; exact h2⟩
    · intro hmem
      rcases hmem with (hL | hX) | hR
      · obtain ⟨hvK, hvlt, h1, h2⟩ := hL
        have e1 : certPi a n K v = sgnA a v := by
          unfold certPi; rw [ite_eq_left (by omega : v < K)]
        have e2 : certPi a n K (v + (a + 1)) = sgnA a (v + (a + 1)) := by
          unfold certPi; rw [ite_eq_left hvlt]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hvK, hKv, hva, h1, h2⟩ := hX
        have e1 : certPi a n K v = sgnA a v := by
          unfold certPi; rw [ite_eq_left hvK]
        have e2 : certPi a n K (v + (a + 1)) = sgnBr a n (v + (a + 1)) := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v + (a + 1) < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · obtain ⟨hvn, hKv, hva, h1, h2⟩ := hR
        have e1 : certPi a n K v = sgnBr a n v := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v < K))]
        have e2 : certPi a n K (v + (a + 1)) = sgnBr a n (v + (a + 1)) := by
          unfold certPi; rw [ite_eq_right (by omega : ¬ (v + (a + 1) < K))]
        exact ⟨by omega, by rw [e1]; exact h1, by rw [e2]; exact h2⟩
  rw [hset]
  have hd1 : Disjoint ((Finset.range K).filter (fun v => v + (a + 1) < K ∧
        sgnA a v = 1 ∧ sgnA a (v + (a + 1)) = 1))
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
        v + (a + 1) < n ∧ sgnA a v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    omega
  have hd2 : Disjoint (((Finset.range K).filter (fun v => v + (a + 1) < K ∧
        sgnA a v = 1 ∧ sgnA a (v + (a + 1)) = 1)) ∪
      ((Finset.range n).filter (fun v => v < K ∧ K ≤ v + (a + 1) ∧
        v + (a + 1) < n ∧ sgnA a v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)))
      ((Finset.range n).filter (fun v => K ≤ v ∧ v + (a + 1) < n ∧
        sgnBr a n v = 1 ∧ sgnBr a n (v + (a + 1)) = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hx with hx | hx <;> omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- `thSign a (a * (K / a))` in terms of `K / a` parity. -/
theorem thSign_self_parity (L j : ℕ) (hL : 0 < L) :
    thSign L (L * j) = if j % 2 = 0 then (1 : ℤ) else -1 := thSign_Lj L j hL

set_option maxHeartbeats 1200000 in
/-- The splice half-gap is exactly `1` when `K ≥ 1`: `Σπ − N_{++} = 1`. -/
theorem splice_gap_eq_one (a m t : ℕ) (ha : 2 ≤ a) (hm : m ≤ a - 1)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * a)
    (hKpos : 1 ≤ (m * (2 * a + 1) : ℤ) - a * t + 1) :
    (∑ v ∈ Finset.range (m * (2 * a + 1) + t), certPi a (m * (2 * a + 1) + t)
      (((m * (2 * a + 1) : ℤ) - a * t + 1).toNat) v) -
    (((Finset.range ((m * (2 * a + 1) + t) - a)).filter (fun v =>
      certPi a (m * (2 * a + 1) + t) (((m * (2 * a + 1) : ℤ) - a * t + 1).toNat) v = 1 ∧
      certPi a (m * (2 * a + 1) + t) (((m * (2 * a + 1) : ℤ) - a * t + 1).toNat)
        (v + a) = 1)).card : ℤ) -
    (((Finset.range ((m * (2 * a + 1) + t) - (a + 1))).filter (fun v =>
      certPi a (m * (2 * a + 1) + t) (((m * (2 * a + 1) : ℤ) - a * t + 1).toNat) v = 1 ∧
      certPi a (m * (2 * a + 1) + t) (((m * (2 * a + 1) : ℤ) - a * t + 1).toNat)
        (v + (a + 1)) = 1)).card : ℤ) = 1 := by
  set s := 2 * a + 1 with hsdef
  set n := m * s + t with hndef
  set Kz : ℤ := (m * (2 * a + 1) : ℤ) - a * t + 1 with hKzdef
  set K := Kz.toNat with hKdef
  have hKzge : (0 : ℤ) ≤ Kz := by omega
  have hKcast : (K : ℤ) = Kz := by
    rw [hKdef]
    exact (Int.toNat_of_nonneg hKzge)
  have hKlt : K ≤ n := by
    have h1 : (n : ℤ) - K = (a + 1) * t - 1 := by
      have h3 : (n : ℤ) = m * (2 * a + 1) + t := by
        rw [hndef, hsdef]; push_cast; ring
      have hza : ((m * (2 * a + 1) + t : ℕ) : ℤ) = (m * (2 * a + 1) : ℤ) + t := by push_cast; ring
      have hKpos2 : (1 : ℤ) ≤ (m * (2 * a + 1) : ℤ) - a * t + 1 := hKpos
      have hKcast2 : ((K : ℕ) : ℤ) = (m * (2 * a + 1) : ℤ) - a * t + 1 := by
        rw [hKcast, hKzdef]
      have hKcast3 : ((K : ℕ) : ℤ) = (m * (2 * a + 1) : ℤ) - a * t + 1 := hKcast2
      have hgoal : (n : ℤ) - ((K : ℕ) : ℤ) = (a + 1) * (t : ℤ) - 1 := by
        rw [h3, hKcast3]
        ring
      have hcast : ((n : ℤ) - ((K : ℕ) : ℤ)) = (n : ℤ) - K := by push_cast; ring
      omega
    have h2 : (K : ℤ) ≤ n := by
      have hge : (0 : ℤ) ≤ (a + 1) * t - 1 := by
        have h8 : (a + 1) * 1 ≤ (a + 1) * t := Nat.mul_le_mul_left _ ht1
        have h9 : ((a + 1 : ℕ) : ℤ) * 1 ≤ ((a + 1) * t : ℕ) := by exact_mod_cast h8
        push_cast at h9
        omega
      omega
    exact_mod_cast h2
  have hN : n - K = (a + 1) * (t - 1) + a := by
    have h1 : (n : ℤ) - K = (a + 1) * t - 1 := by
      have h3 : (n : ℤ) = m * (2 * a + 1) + t := by
        rw [hndef, hsdef]; push_cast; ring
      have hza : ((m * (2 * a + 1) + t : ℕ) : ℤ) = (m * (2 * a + 1) : ℤ) + t := by push_cast; ring
      have hKpos2 : (1 : ℤ) ≤ (m * (2 * a + 1) : ℤ) - a * t + 1 := hKpos
      have hKcast2 : ((K : ℕ) : ℤ) = (m * (2 * a + 1) : ℤ) - a * t + 1 := by
        rw [hKcast, hKzdef]
      have hgoal : (n : ℤ) - ((K : ℕ) : ℤ) = (a + 1) * (t : ℤ) - 1 := by
        rw [h3, hKcast2]
        ring
      have hcast : ((n : ℤ) - ((K : ℕ) : ℤ)) = (n : ℤ) - K := by push_cast; ring
      omega
    have h2 : (((n - K : ℕ)) : ℤ) = (((a + 1) * (t - 1) + a : ℕ) : ℤ) := by
      have hKle : K ≤ n := hKlt
      rw [Nat.cast_sub hKle]
      have h5 : ((a + 1) * (t - 1) + a : ℕ) = (a + 1) * t - 1 := by
        have h6 : (a + 1) * (t - 1) + a + 1 = (a + 1) * t := by
          have h7 : t - 1 + 1 = t := by omega
          calc (a + 1) * (t - 1) + a + 1 = (a + 1) * (t - 1) + (a + 1) := by ring
            _ = (a + 1) * (t - 1 + 1) := by ring
            _ = (a + 1) * t := by rw [h7]
        omega
      rw [h5]
      have h6 : (((a + 1) * t - 1 : ℕ) : ℤ) = (a + 1) * t - 1 := by
        have hge : 1 ≤ (a + 1) * t := by
          have h8 : (a + 1) * 1 ≤ (a + 1) * t := Nat.mul_le_mul_left _ ht1
          omega
        have hcast : (((a + 1) * t - 1 : ℕ) : ℤ) =
            (((a + 1) * t : ℕ) : ℤ) - 1 := Nat.cast_sub hge
        rw [hcast]
        push_cast
        ring
      rw [h6]
      push_cast
      omega
    exact_mod_cast h2
  have hK1 : 1 ≤ K := by omega
  have hsum : (∑ v ∈ Finset.range n, certPi a n K v) =
      (∑ v ∈ Finset.range K, sgnA a v) + ∑ v ∈ Finset.Ico K n, sgnBr a n v :=
    sum_certPi_split a n K hKlt
  have hSA := segSumA a K (by omega)
  have hSB : (∑ v ∈ Finset.Ico K n, sgnBr a n v) =
      (if t % 2 = 1 then (a : ℤ) else 1) := by
    rw [segSumBr a n K (by omega) hKlt (by omega),
      sum_thSign_range (a + 1) (n - K) (by omega)]
    rw [hN]
    have hq : ((a + 1) * (t - 1) + a) / (a + 1) = t - 1 := by
      rw [add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < a + 1),
        Nat.div_eq_of_lt (by omega : a < a + 1), zero_add]
    have hr : ((a + 1) * (t - 1) + a) % (a + 1) = a := by
      rw [add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : a < a + 1)]
    have hr' : (((a + 1) * (t - 1) + a : ℕ) : ℤ) % ((a + 1 : ℕ) : ℤ) = (a : ℤ) := by
      have h2 : (((a + 1) * (t - 1) + a) % (a + 1) : ℕ) = a := hr
      have h3 : ((((a + 1) * (t - 1) + a) % (a + 1) : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast h2
      have h4 : (((a + 1) * (t - 1) + a : ℕ) : ℤ) % ((a + 1 : ℕ) : ℤ) =
          ((((a + 1) * (t - 1) + a) % (a + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h4]
      exact h3
    rw [hq, hr', thSign_Lj _ _ (by omega : 0 < a + 1)]
    by_cases htodd : t % 2 = 1
    · have hpar : (t - 1) % 2 = 0 := by omega
      have hodd : ¬ ((t - 1) % 2 = 1) := by omega
      rw [ite_eq_left htodd, ite_eq_right hodd, ite_eq_left hpar]
      ring
    · have hm1 : (t - 1) % 2 = 1 := by omega
      have hpar : ¬ ((t - 1) % 2 = 0) := by omega
      rw [ite_eq_right htodd, ite_eq_left hm1, ite_eq_right hpar]
      have hcast : ((1 + a : ℕ) : ℤ) = (a : ℤ) + 1 := by push_cast; ring
      omega
  have hpp_a := certPi_pp_a a n K (by omega) hKlt hK1
  have hpp_a1 := certPi_pp_a1 a n K (by omega) hKlt hK1
  have hLL_a := cardLL_a a K (by omega)
  have hRR_a1 := cardRR_a1 a n K (by omega)
  have hLL_a1 : ((Finset.range K).filter (fun v => v + (a + 1) < K ∧
      sgnA a v = 1 ∧ sgnA a (v + (a + 1)) = 1)).card =
      ((Finset.range K).filter (fun v => v % a = a - 1 ∧ (v / a) % 2 = 0 ∧
        v + (a + 1) < K)).card := cardLL_a1_eq a K (by omega)
  have hcbL := cardW_eq a K (by omega) hK1
  have hRR_a := cardRR_a a n K t (by omega) hN ht1 hKlt
  have hKn_a : K ≤ n - a := by
    have h1 : n - K = (a + 1) * (t - 1) + a := hN
    have hKle : K ≤ n := hKlt
    have h2 : K + a ≤ K + ((a + 1) * (t - 1) + a) := by omega
    have h3 : K + ((a + 1) * (t - 1) + a) = n := by omega
    omega
  have hKn_a1 : K ≤ n - a := hKn_a
  have hX_a := cardX_a a n K t (by omega) hN ht1 hKlt hKn_a hK1
  have hX_a1 := cardX_a1 a n K t (by omega) hN ht1 hKlt hKn_a1 hK1
  have hcnt_a := cntA_a a K (by omega) hK1
  have hcnt_b := cntA_b a K (by omega) hK1
  have hsignK1 := sgnA_Ksub1 a K (by omega) hK1
  have ht_le : t ≤ 2 * m ∨ m = a - 1 := by
    by_cases hmcase : m = a - 1
    · exact Or.inr hmcase
    · left
      by_contra hgt
      push Not at hgt
      have hge : 2 * m < t := hgt
      have h9 : a * (2 * m) < a * t := Nat.mul_lt_mul_of_pos_left hge (by omega)
      have h12 : (a : ℤ) * (2 * m) < (a : ℤ) * t := by
        have h9z : ((a * (2 * m) : ℕ) : ℤ) < ((a * t : ℕ) : ℤ) := by exact_mod_cast h9
        push_cast at h9z
        exact h9z
      have h13 : (a : ℤ) * (2 * m + 1) = (a : ℤ) * (2 * m) + a := by ring
      have hza : (a : ℤ) * t ≥ (a : ℤ) * (2 * m + 1) := by
        have h9' : a * (2 * m + 1) ≤ a * t :=
          Nat.mul_le_mul_left a (by omega : 2 * m + 1 ≤ t)
        have h9z : ((a * (2 * m + 1) : ℕ) : ℤ) ≤ ((a * t : ℕ) : ℤ) := by
          exact_mod_cast h9'
        push_cast at h9z
        exact h9z
      have hzc : ((m * (2 * a + 1) : ℕ) : ℤ) = (2 * a + 1) * (m : ℤ) := by
        push_cast; ring
      have hza2 : (a : ℤ) * m = (m : ℤ) * a := by ring
      have hlt2 : (2 * a + 1) * (m : ℤ) + 1 < (a : ℤ) * t := by
        have h14 : (a : ℤ) * t ≥ (a : ℤ) * (2 * m + 1) := hza
        have h15 : (a : ℤ) * (2 * m + 1) = (a : ℤ) * (2 * m) + a := h13
        have h16 : (a : ℤ) * (2 * m) = 2 * ((a : ℤ) * m) := by ring
        have h17 : (2 * a + 1) * (m : ℤ) = 2 * ((a : ℤ) * m) + (m : ℤ) := by ring
        have h19 : (m : ℤ) + 1 < a := by
          have h20 : m + 1 < a := by omega
          exact_mod_cast h20
        omega
      have hK2 : 1 ≤ ((m * (2 * a + 1) : ℕ) : ℤ) - (a : ℤ) * t + 1 := by
        have h := hKpos
        rw [hKzdef] at h
        have hcast2 : ((m * (2 * a + 1) : ℤ)) = ((m * (2 * a + 1) : ℕ) : ℤ) := by
          push_cast; ring
        omega
      omega
  have hKeqB : m ≠ a - 1 → K = a * (2 * m - t) + (m + 1) := by
    intro hmcase
    have hge : t ≤ 2 * m := by
      rcases ht_le with h | h
      · exact h
      · exact absurd h hmcase
    have h5 : (K : ℤ) = ((a * (2 * m - t) + (m + 1) : ℕ) : ℤ) := by
      have hcast : ((2 * m - t : ℕ) : ℤ) = 2 * (m : ℤ) - t := Nat.cast_sub hge
      have hcast2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hcast3 : ((a * (2 * m - t) + (m + 1) : ℕ) : ℤ) =
          (a : ℤ) * (2 * (m : ℤ) - t) + ((m : ℤ) + 1) := by
        push_cast
        rw [hcast]
      rw [hcast3, hKcast, hKzdef]
      have hzc : ((m * (2 * a + 1) : ℕ) : ℤ) = (2 * a + 1) * (m : ℤ) := by
        push_cast; ring
      have hKpos2 : (1 : ℤ) ≤ ((m * (2 * a + 1) : ℕ) : ℤ) - (a : ℤ) * t + 1 := by
        have h := hKpos
        rw [hKzdef] at h
        exact h
      ring
    exact_mod_cast h5
  have hKeqA : m = a - 1 → K = a * (2 * a - 1 - t) := by
    intro hmcase
    have hge : t ≤ 2 * a - 1 := by
      by_contra hgt
      push Not at hgt
      have h9' : a * (2 * a) ≤ a * t :=
        Nat.mul_le_mul_left a (by omega : 2 * a ≤ t)
      have h9z : ((a * (2 * a) : ℕ) : ℤ) ≤ ((a * t : ℕ) : ℤ) := by
        exact_mod_cast h9'
      push_cast at h9z
      have hmz : (m : ℤ) = (a : ℤ) - 1 := by
        have h20 : m + 1 = a := by omega
        have h21 : ((m + 1 : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast h20
        push_cast at h21
        omega
      have hK2 : (1 : ℤ) ≤ (m : ℤ) * (2 * a + 1) - (a : ℤ) * t + 1 := by
        have h := hKpos
        rw [hKzdef] at h
        have hcast2 : ((m * (2 * a + 1) : ℤ)) = (m : ℤ) * (2 * a + 1) := by
          push_cast; ring
        omega
      have h10 : (a : ℤ) * (2 * a) ≤ (a : ℤ) * t := h9z
      have h11 : (m : ℤ) * (2 * (a : ℤ) + 1) = ((a : ℤ) - 1) * (2 * (a : ℤ) + 1) := by
        have h20 : (m : ℤ) = (a : ℤ) - 1 := hmz
        congr 1
      have h12 : ((a : ℤ) - 1) * (2 * (a : ℤ) + 1) = 2 * (a : ℤ) * (a : ℤ) - (a : ℤ) - 1 := by
        have h14 : ((a : ℤ) - 1) * (2 * (a : ℤ) + 1) = 2 * (a : ℤ) * (a : ℤ) - (a : ℤ) - 1 := by ring
        exact h14
      have h13 : (a : ℤ) * (2 * a) = 2 * (a : ℤ) * (a : ℤ) := by ring
      omega
    have h5 : (K : ℤ) = ((a * (2 * a - 1 - t) : ℕ) : ℤ) := by
      have hcast : ((2 * a - 1 - t : ℕ) : ℤ) = 2 * a - 1 - t := by
        have hcast' : ((2 * a - 1 - t : ℕ) : ℤ) = ((2 * a - 1 : ℕ) : ℤ) - t :=
          Nat.cast_sub (by omega)
        rw [hcast']
        have h1' : ((2 * a - 1 : ℕ) : ℤ) = ((2 * a : ℕ) : ℤ) - 1 :=
          Nat.cast_sub (by omega)
        rw [h1']
        push_cast
        ring
      have hmz : (m : ℤ) = (a : ℤ) - 1 := by
        have h20 : m + 1 = a := by omega
        have h21 : ((m + 1 : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast h20
        push_cast at h21
        omega
      have hzc : ((m * (2 * a + 1) : ℕ) : ℤ) = (2 * a + 1) * (m : ℤ) := by
        push_cast; ring
      have hgoal : (K : ℤ) = (a : ℤ) * (2 * a - 1 - t) := by
        rw [hKcast, hKzdef, hmz]
        have hKpos2 : (1 : ℤ) ≤ (m : ℤ) * (2 * a + 1) - (a : ℤ) * t + 1 := by
          have h := hKpos
          rw [hKzdef] at h
          omega
        ring
      have hcast3 : ((a * (2 * a - 1 - t) : ℕ) : ℤ) = (a : ℤ) * (2 * a - 1 - t) := by
        push_cast
        rw [hcast]
      rw [hcast3]
      exact hgoal
    exact_mod_cast h5
  have hKdiv : K / a = if m = a - 1 then 2 * a - 1 - t else 2 * m - t := by
    by_cases hmcase : m = a - 1
    · rw [ite_eq_left hmcase]
      have hKeq := hKeqA hmcase
      rw [hKeq]
      exact Nat.mul_div_cancel_left _ (by omega)
    · rw [ite_eq_right hmcase]
      have hKeq := hKeqB hmcase
      rw [hKeq, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < a),
        Nat.div_eq_of_lt (by omega : m + 1 < a), zero_add]
  have hKmod : K % a = if m = a - 1 then 0 else m + 1 := by
    by_cases hmcase : m = a - 1
    · rw [ite_eq_left hmcase]
      have hKeq := hKeqA hmcase
      rw [hKeq, Nat.mul_mod_right]
    · rw [ite_eq_right hmcase]
      have hKeq := hKeqB hmcase
      rw [hKeq, add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : m + 1 < a)]
  rw [hsum, hSA, hSB, hpp_a, hpp_a1, hLL_a, hRR_a1, hLL_a1, hcbL, hRR_a,
    hX_a, hX_a1, hcnt_a, hcnt_b]
  rw [hKdiv, hKmod]
  rw [thSign_self_parity _ _ (by omega : 0 < a)]
  by_cases hmcase : m = a - 1
  · by_cases htodd : t % 2 = 1
    · obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
      have hq : 2 * a - 1 - t = 2 * a - 2 - 2 * u := by omega
      have htge : t ≤ 2 * a - 2 := by
        have hKeq := hKeqA hmcase
        have hK1' : 1 ≤ K := hK1
        have hge2 : 1 ≤ a * (2 * a - 1 - t) := by
          rw [← hKeq]
          exact hK1'
        have hge3 : 1 ≤ 2 * a - 1 - t := by
          have h4 : 1 ≤ a * (2 * a - 1 - t) := hge2
          have h5 : a * (2 * a - 1 - t) = 0 ∨ 1 ≤ 2 * a - 1 - t := by
            have h6 : 1 ≤ 2 * a - 1 - t := by
              have h7 : 1 ≤ a * (2 * a - 1 - t) := h4
              by_contra h10
              push Not at h10
              have h11 : 2 * a - 1 - t = 0 := by omega
              have h12 : a * (2 * a - 1 - t) = 0 := by rw [h11, mul_zero]
              omega
            exact Or.inr h6
          rcases h5 with h5 | h5
          · omega
          · exact h5
        omega
      have hqe : 2 * a - 1 - t = 2 * (a - 1 - u) := by omega
      have hpar : (2 * a - 1 - t) % 2 = 0 := by rw [hqe]; omega
      have hodd : ¬ ((2 * a - 1 - t) % 2 = 1) := by rw [hqe]; omega
      have hcb : (2 * a - 1 - t - 1) / 2 = a - 2 - u := by
        have h1 : t = 2 * u + 1 := hu
        have h2 : u ≤ a - 2 := by omega
        omega
      have htdiv : t / 2 = u := by
        have h1 : t = 2 * u + 1 := hu
        omega
      have hsignv : sgnA a (K - 1) = -1 := by
        rw [hsignK1, thSign_self_parity _ _ (by omega : 0 < a)]
        have hdivK1 : (K - 1) / a = (2 * a - 1 - t) - 1 := by
          have hKeq := hKeqA hmcase
          have hge : 1 ≤ 2 * a - 1 - t := by omega
          rw [hKeq]
          have h1 : a * (2 * a - 1 - t) - 1 = a * (2 * a - 2 - t) + (a - 1) := by
            have h2 : 2 * a - 1 - t = (2 * a - 2 - t) + 1 := by omega
            calc a * (2 * a - 1 - t) - 1 = a * ((2 * a - 2 - t) + 1) - 1 := by rw [h2]
              _ = a * (2 * a - 2 - t) + a - 1 := by ring
              _ = a * (2 * a - 2 - t) + (a - 1) := by omega
          rw [h1, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (by omega : a - 1 < a), zero_add]
          omega
        rw [hdivK1]
        have hpar2 : ¬ (((2 * a - 1 - t) - 1) % 2 = 0) := by omega
        rw [ite_eq_right hpar2]
      have hsignif : (if sgnA a (K - 1) = 1 then (1 : ℕ) else 0) = 0 := by
        rw [ite_eq_right (by omega : ¬ (sgnA a (K - 1) = 1))]
      simp only [hmcase, eq_self_iff_true, ↓reduceIte]
      rw [hsignv, hcb, htdiv]
      simp only [htodd, hpar, hodd, ↓reduceIte]
      push_cast
      ring_nf
      have hKm : ((K % a : ℕ) : ℤ) = (K : ℤ) % (a : ℤ) := by simp
      rw [← hKm, hKmod]
      simp only [hmcase, eq_self_iff_true, ↓reduceIte]
      push_cast
      omega
    · obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
      have htge : t ≤ 2 * a - 2 := by
        have hKeq := hKeqA hmcase
        have hK1' : 1 ≤ K := hK1
        have hge2 : 1 ≤ a * (2 * a - 1 - t) := by
          rw [← hKeq]
          exact hK1'
        have hge3 : 1 ≤ 2 * a - 1 - t := by
          have h4 : 1 ≤ a * (2 * a - 1 - t) := hge2
          by_contra h10
          push Not at h10
          have h11 : 2 * a - 1 - t = 0 := by omega
          have h12 : a * (2 * a - 1 - t) = 0 := by rw [h11, mul_zero]
          omega
        omega
      have hqe : 2 * a - 1 - t = 2 * (a - 1 - u) + 1 := by omega
      have hpar : ¬ ((2 * a - 1 - t) % 2 = 0) := by rw [hqe]; omega
      have hodd : (2 * a - 1 - t) % 2 = 1 := by rw [hqe]; omega
      have hcb : (2 * a - 1 - t - 1) / 2 = a - 1 - u := by omega
      have htdiv : t / 2 = u := by omega
      have hsignv : sgnA a (K - 1) = 1 := by
        rw [hsignK1, thSign_self_parity _ _ (by omega : 0 < a)]
        have hdivK1 : (K - 1) / a = (2 * a - 1 - t) - 1 := by
          have hKeq := hKeqA hmcase
          have hge : 1 ≤ 2 * a - 1 - t := by omega
          rw [hKeq]
          have h1 : a * (2 * a - 1 - t) - 1 = a * (2 * a - 2 - t) + (a - 1) := by
            have h2 : 2 * a - 1 - t = (2 * a - 2 - t) + 1 := by omega
            calc a * (2 * a - 1 - t) - 1 = a * ((2 * a - 2 - t) + 1) - 1 := by rw [h2]
              _ = a * (2 * a - 2 - t) + a - 1 := by ring
              _ = a * (2 * a - 2 - t) + (a - 1) := by omega
          rw [h1, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (by omega : a - 1 < a), zero_add]
          omega
        rw [hdivK1]
        have hpar2 : ((2 * a - 1 - t) - 1) % 2 = 0 := by omega
        rw [ite_eq_left hpar2]
      have hsignif : (if sgnA a (K - 1) = 1 then (1 : ℕ) else 0) = 1 := by
        rw [ite_eq_left hsignv]
      simp only [hmcase, eq_self_iff_true, ↓reduceIte]
      rw [hsignv, htdiv, hcb]
      simp only [htodd, hpar, hodd, ↓reduceIte]
      push_cast
      ring_nf
      have hKm : ((K % a : ℕ) : ℤ) = (K : ℤ) % (a : ℤ) := by simp
      rw [← hKm, hKmod]
      simp only [hmcase, eq_self_iff_true, ↓reduceIte]
      push_cast
      omega
  · by_cases htodd : t % 2 = 1
    · obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
      have hpar : ¬ ((2 * m - t) % 2 = 0) := by omega
      have hodd : (2 * m - t) % 2 = 1 := by omega
      have hcb : (2 * m - t) / 2 = m - u - 1 := by omega
      have htdiv : t / 2 = u := by omega
      have hsignv : sgnA a (K - 1) = -1 := by
        rw [hsignK1, thSign_self_parity _ _ (by omega : 0 < a)]
        have hdivK1 : (K - 1) / a = 2 * m - t := by
          have hKeq := hKeqB hmcase
          rw [hKeq]
          have h1 : a * (2 * m - t) + (m + 1) - 1 = a * (2 * m - t) + m := by omega
          rw [h1, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (by omega : m < a), zero_add]
        rw [hdivK1]
        have hpar2 : ¬ ((2 * m - t) % 2 = 0) := by omega
        rw [ite_eq_right hpar2]
      have hsignif : (if sgnA a (K - 1) = 1 then (1 : ℕ) else 0) = 0 := by
        rw [ite_eq_right (by omega : ¬ (sgnA a (K - 1) = 1))]
      simp only [hmcase, ↓reduceIte]
      rw [hsignv, hcb, htdiv]
      simp only [htodd, hpar, hodd, ↓reduceIte]
      push_cast
      ring_nf
      have hKm : ((K % a : ℕ) : ℤ) = (K : ℤ) % (a : ℤ) := by simp
      rw [← hKm, hKmod]
      simp only [hmcase, eq_self_iff_true, ↓reduceIte]
      push_cast
      omega
    · obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
      have hpar : (2 * m - t) % 2 = 0 := by omega
      have hodd : ¬ ((2 * m - t) % 2 = 1) := by omega
      have hcb : (2 * m - t) / 2 = m - u := by omega
      have htdiv : t / 2 = u := by omega
      have hsignv : sgnA a (K - 1) = 1 := by
        rw [hsignK1, thSign_self_parity _ _ (by omega : 0 < a)]
        have hdivK1 : (K - 1) / a = 2 * m - t := by
          have hKeq := hKeqB hmcase
          rw [hKeq]
          have h1 : a * (2 * m - t) + (m + 1) - 1 = a * (2 * m - t) + m := by omega
          rw [h1, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (by omega : m < a), zero_add]
        rw [hdivK1]
        have hpar2 : (2 * m - t) % 2 = 0 := by omega
        rw [ite_eq_left hpar2]
      have hsignif : (if sgnA a (K - 1) = 1 then (1 : ℕ) else 0) = 1 := by
        rw [ite_eq_left hsignv]
      simp only [hmcase, ↓reduceIte]
      rw [hsignv, hcb, htdiv]
      simp only [htodd, hpar, hodd, ↓reduceIte]
      push_cast
      ring_nf
      have hKm : ((K % a : ℕ) : ℤ) = (K : ℤ) % (a : ℤ) := by simp
      rw [← hKm, hKmod]
      simp only [hmcase, eq_self_iff_true, ↓reduceIte]
      push_cast
      omega

end Leaper
