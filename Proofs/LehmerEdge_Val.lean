import Proofs.LehmerChar_Slope

/-!
Signed counts for a window whose first position is arbitrary.

Let `z` be a position such that every position not used by the pattern lies to
the right of `z`. The product of the signs `ρ x < ρ z` over all `x > z`, summed
over the permutations with prescribed comparisons on the pattern positions, is
evaluated in two cases. If `z` carries a pattern letter, only that letter
contributes. If `z` is free, the result is a signed sum over the pattern
letters to the left of `z`.
-/

namespace LehmerHomomesy

open Finset

/-! ### Identities for `G` -/

/-- Boundary value of `G`. -/
def GA : ℕ → ℕ → ℤ
  | 0, _ => 1
  | t + 1, N => (N + 1 : ℤ) * GA t (N + 1)

theorem two_G_succ (t : ℕ) : ∀ N b : ℕ,
    2 * G t (N + 1) (b + 1) = G t N (b + 1) + G t N b := by
  induction t with
  | zero => intro N b; simp [G_zero]
  | succ t ih =>
    intro N b
    have h1 := ih (N + 1) b
    have h2 := ih (N + 1) (b + 1)
    rw [G_succ, G_succ, G_succ]
    push_cast
    linear_combination (N - b : ℤ) * h1 - (b + 2 : ℤ) * h2

theorem two_G_zero (t : ℕ) : ∀ N : ℕ, 2 * G t (N + 1) 0 = G t N 0 + GA t N := by
  induction t with
  | zero => intro N; simp [G_zero, GA]
  | succ t ih =>
    intro N
    have h1 := ih (N + 1)
    have h2 := two_G_succ t (N + 1) 0
    rw [G_succ, G_succ, GA]
    push_cast
    simp only [zero_add] at h2 ⊢
    linear_combination (N + 1 : ℤ) * h1 - h2

theorem G_self (t : ℕ) : ∀ N : ℕ, G t N N = (-1) ^ t * GA t N := by
  induction t with
  | zero => intro N; simp [G_zero, GA]
  | succ t ih =>
    intro N
    rw [G_succ, ih (N + 1), GA, pow_succ]
    ring

theorem abel_two (f g h : ℕ → ℤ) (A : ℤ) (h0 : 2 * h 0 = g 0 + A)
    (hs : ∀ b, 2 * h (b + 1) = g (b + 1) + g b) (N : ℕ) :
    2 * ∑ x ∈ range (N + 1), f x * h x =
      f 0 * A + f N * g N + ∑ x ∈ range N, g x * (f x + f (x + 1)) := by
  induction N with
  | zero => simp; linear_combination f 0 * h0
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ (fun x => g x * (f x + f (x + 1)))]
    linear_combination f (N + 1) * hs N

/-- A free letter compared with the letters in `S`: only the other letters
contribute. -/
theorem sum_free_letter {t N : ℕ} (τ : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    (h : Odd (t + S.card)) :
    ∑ x : Fin (N + 1), (∏ i ∈ S, sg ((τ i).1 < x.1)) * G t (N + 1) x.1 =
      ∑ i ∈ Sᶜ, (∏ j ∈ S, sg (τ j < τ i)) * G t N (τ i).1 := by
  classical
  set f : ℕ → ℤ := fun x => ∏ i ∈ S, sg ((τ i).1 < x) with hf
  have hab := abel_two f (G t N) (G t (N + 1)) (GA t N) (two_G_zero t N) (two_G_succ t N) N
  have f0 : f 0 = 1 := prod_eq_one fun i _ => sg_neg (Nat.not_lt_zero _)
  have fN : f N = (-1) ^ S.card := by
    rw [hf]
    simp only
    rw [prod_congr rfl fun i _ => sg_pos (τ i).2, prod_const]
  have hcancel : f 0 * GA t N + f N * G t N N = 0 := by
    rw [f0, fN, G_self, ← mul_assoc, ← pow_add, add_comm S.card t, h.neg_one_pow]
    ring
  have hstep : ∀ i : Fin N, f ((τ i).1 + 1) = f (τ i).1 * (if i ∈ S then -1 else 1) := by
    intro i
    rw [← prod_ite_eq' S i (fun _ => (-1 : ℤ)), hf]
    simp only
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, sg_pos (Nat.lt_succ_self _), sg_neg (lt_irrefl _)]
      norm_num
    · have hne : (τ j).1 ≠ (τ i).1 := fun hh => hj (τ.injective (Fin.ext hh))
      rw [if_neg hj, mul_one]
      by_cases hl : (τ j).1 < (τ i).1
      · rw [sg_pos hl, sg_pos (by omega)]
      · rw [sg_neg hl, sg_neg (by omega)]
  have hsum : ∑ x ∈ range N, G t N x * (f x + f (x + 1)) =
      2 * ∑ i ∈ Sᶜ, f (τ i).1 * G t N (τ i).1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G t N x * (f x + f (x + 1))) N,
      ← Equiv.sum_comp τ, mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    rw [sum_eq_zero, zero_add]
    · refine sum_congr ?_ ?_
      · ext i; simp
      · intro i hi
        rw [mem_compl] at hi
        rw [hstep, if_neg hi]
        ring
    · intro i hi
      rw [hstep, if_pos (mem_filter.1 hi).2]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun x => f x * G t (N + 1) x) (N + 1)]
  rw [hsum] at hab
  have : 2 * ∑ x ∈ range (N + 1), f x * G t (N + 1) x =
      2 * ∑ i ∈ Sᶜ, f (τ i).1 * G t N (τ i).1 := by linear_combination hab + hcancel
  exact mul_left_cancel₀ (by norm_num) this

/-! ### Window sums -/

theorem prod_split {r t N : ℕ} (hr : t + N = r) (c : Fin N → Fin r) (hc : Function.Injective c)
    (z : Fin r) (hz : ∀ x, (∀ a, c a ≠ x) → z < x) :
    ∃ u : Fin t → Fin r, Function.Injective u ∧ (∀ i a, u i ≠ c a) ∧
      ∀ F : Fin r → ℤ, ∏ x ∈ univ.filter (z < ·), F x =
        (∏ i, F (u i)) * ∏ i ∈ univ.filter (fun i => z < c i), F (c i) := by
  classical
  have hcard : ((univ.image c)ᶜ).card = t := by
    rw [card_compl, card_image_of_injective _ hc, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  set u := ((univ.image c)ᶜ).orderEmbOfFin hcard with hu
  have hmem : ∀ i, u i ∈ (univ.image c)ᶜ := fun i => orderEmbOfFin_mem _ hcard i
  have hne : ∀ i a, u i ≠ c a := by
    intro i a h
    have := hmem i
    rw [mem_compl, h] at this
    exact this (mem_image_of_mem c (mem_univ a))
  refine ⟨u, u.injective, hne, fun F => ?_⟩
  have hrange : univ.image u = (univ.image c)ᶜ := by
    ext x
    have := congrArg (x ∈ ·) (range_orderEmbOfFin _ hcard)
    simp only [Set.mem_range, eq_iff_iff, mem_coe] at this
    rw [← this, mem_image]
    simp [hu]
  have hset : univ.filter (z < ·) =
      univ.image u ∪ (univ.filter (fun i => z < c i)).image c := by
    ext x
    rw [mem_filter, mem_union, hrange, mem_compl]
    constructor
    · rintro ⟨-, hx⟩
      by_cases h : x ∈ univ.image c
      · obtain ⟨a, -, rfl⟩ := mem_image.1 h
        exact Or.inr (mem_image_of_mem c (mem_filter.2 ⟨mem_univ _, hx⟩))
      · exact Or.inl h
    · rintro (h | h)
      · exact ⟨mem_univ _, hz x fun a ha => h (ha ▸ mem_image_of_mem c (mem_univ a))⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
        exact ⟨mem_univ _, (mem_filter.1 ha).2⟩
  rw [hset, prod_union, prod_image fun a _ b _ h => u.injective h,
    prod_image fun a _ b _ h => hc h]
  rw [disjoint_left]
  rintro x hx hx'
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨a, -, ha⟩ := mem_image.1 hx'
  exact hne i a ha.symm

/-- The distinguished position carries a letter of the core. -/
theorem sum_used {r t N : ℕ} (hr : t + N = r) (c : Fin N → Fin r) (hc : Function.Injective c)
    (p : Fin N) (hz : ∀ x, (∀ a, c a ≠ x) → c p < x) (Φ : (Fin N → Fin N → Prop) → ℤ) :
    ∑ ρ : Equiv.Perm (Fin r), (∏ x ∈ univ.filter (c p < ·), sg (ρ x < ρ (c p))) *
        Φ (fun a b => ρ (c a) < ρ (c b)) =
      ∑ τ : Equiv.Perm (Fin N), Φ (fun a b => τ a < τ b) *
        ((∏ i ∈ univ.filter (fun i => c p < c i), sg (τ i < τ p)) * G t N (τ p).1) := by
  obtain ⟨u, hu, huc, hprod⟩ := prod_split hr c hc (c p) hz
  have h := sum_free t N u c hu hc huc hr p
    (fun R => (∏ i ∈ univ.filter (fun i => c p < c i), sg (R i p)) * Φ R)
  refine (Eq.trans (sum_congr rfl fun ρ _ => ?_) h).trans (sum_congr rfl fun τ _ => ?_)
  · rw [hprod fun x => sg (ρ x < ρ (c p))]
    ring
  · ring

/-- The distinguished position is free. -/
theorem sum_unused {r t N : ℕ} (hr : t + (N + 1) = r) (c : Fin N → Fin r)
    (hc : Function.Injective c) (z : Fin r) (hzc : ∀ a, c a ≠ z)
    (hz : ∀ x, (∀ a, c a ≠ x) → x ≠ z → z < x)
    (hodd : Odd (t + (univ.filter (fun i => z < c i)).card)) (Φ : (Fin N → Fin N → Prop) → ℤ) :
    ∑ ρ : Equiv.Perm (Fin r), (∏ x ∈ univ.filter (z < ·), sg (ρ x < ρ z)) *
        Φ (fun a b => ρ (c a) < ρ (c b)) =
      ∑ τ : Equiv.Perm (Fin N), Φ (fun a b => τ a < τ b) *
        ∑ i ∈ (univ.filter (fun i => z < c i))ᶜ,
          (∏ j ∈ univ.filter (fun i => z < c i), sg (τ j < τ i)) * G t N (τ i).1 := by
  classical
  have h := sum_used hr (Fin.cons z c)
    (by rw [Fin.cons_injective_iff]; exact ⟨fun ⟨a, ha⟩ => hzc a ha, hc⟩) 0
    (by
      intro x hx
      rw [Fin.cons_zero]
      refine hz x (fun a => ?_) fun hh => ?_
      · have := hx a.succ
        rwa [Fin.cons_succ] at this
      · have := hx 0
        rw [Fin.cons_zero] at this
        exact this hh.symm)
    (fun R => Φ fun a b => R a.succ b.succ)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [h, sum_perm_succ, sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← sum_free_letter τ _ hodd, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [insertFirst_zero, insertFirst_succ, Fin.succAbove_lt_succAbove_iff]
  congr 2
  have hset : (univ.filter fun i : Fin (N + 1) => z < (Fin.cons z c : Fin (N + 1) → Fin r) i) =
      (univ.filter fun i => z < c i).map (Fin.succEmb N) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [hset, prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.coe_succEmb, insertFirst_succ, succAbove_lt_iff']

end LehmerHomomesy
