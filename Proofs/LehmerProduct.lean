import Proofs.LehmerDigitPattern
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
The product of the number of inversions with the number of occurrences of `213` and `231`
is homomesic under Lehmer code rotation, for every `n`.

In terms of Lehmer digits `L_p`, the first factor is `∑ L_p` and the second is
`∑ L_p (n - 1 - p - L_p)`. Two digits with moduli `m`, `m'` see each other along an orbit only
modulo `d = gcd m m'`; averaging over residue classes turns each factor into the same expression
for the modulus `d`, and the reflection `t ↦ -1 - t` cancels the two mixed terms.
-/

namespace LehmerProduct

open LehmerHomomesy Finset

/-- Twice the centred digit. -/
def X (m : ℕ) (u : ZMod m) : ℤ := 2 * (u.val : ℤ) - ((m : ℤ) - 1)

/-- Digit times complementary digit. -/
def Y (m : ℕ) (u : ZMod m) : ℤ := (u.val : ℤ) * ((m : ℤ) - 1 - u.val)

theorem val_refl {d : ℕ} [NeZero d] (v : ZMod d) : ((-1 - v : ZMod d).val : ℤ) = d - 1 - v.val := by
  have hv := v.val_lt
  have e : (-1 - v : ZMod d) = ((d - 1 - v.val : ℕ) : ZMod d) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (NeZero.pos d), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem X_refl {d : ℕ} [NeZero d] (v : ZMod d) : X d (-1 - v) = -X d v := by
  unfold X; rw [val_refl]; ring

theorem Y_refl {d : ℕ} [NeZero d] (v : ZMod d) : Y d (-1 - v) = Y d v := by
  unfold Y; rw [val_refl]; ring

/-! ### Averages over residue classes -/

theorem sum_mod_shift {M e : ℕ} (hM : 0 < M) (he : Nat.Coprime e M) (q : ℕ) (G : ℕ → ℤ) :
    ∑ i ∈ range M, G ((q + i * e) % M) = ∑ j ∈ range M, G j := by
  have hmaps : Set.MapsTo (fun i => (q + i * e) % M) (range M) (range M) := fun i _ =>
    mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hM))
  have hinj : Set.InjOn (fun i => (q + i * e) % M) (range M) := by
    intro i hi j hj h
    have hi' := mem_range.mp (mem_coe.mp hi)
    have hj' := mem_range.mp (mem_coe.mp hj)
    have h1 : i * e ≡ j * e [MOD M] := Nat.ModEq.add_left_cancel' q h
    have h2 : i ≡ j [MOD M] := Nat.ModEq.cancel_right_of_coprime he.symm h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hi' hj'
  exact sum_nbij _ hmaps hinj (surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl) fun _ _ => rfl

theorem class_sum {d M e : ℕ} [NeZero (d * M)] (hd : 0 < d) (hM : 0 < M) (he : Nat.Coprime e M)
    (u : ZMod (d * M)) (F : ℕ → ℤ) :
    ∑ i ∈ range M, F (u + ((i * (d * e) : ℕ) : ZMod (d * M))).val =
      ∑ j ∈ range M, F (u.val % d + d * j) := by
  rw [← sum_mod_shift hM he (u.val / d) fun j => F (u.val % d + d * j)]
  refine sum_congr rfl fun i _ => ?_
  have h : (u + ((i * (d * e) : ℕ) : ZMod (d * M))).val = (u.val + i * (d * e)) % (d * M) := by
    rw [← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, Nat.mod_mul, show i * (d * e) = d * (i * e) by ring, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hd]

theorem gauss (M : ℕ) : 2 * ∑ j ∈ range M, (j : ℤ) = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem X_class (d M r : ℕ) :
    ∑ j ∈ range M, (2 * ((r + d * j : ℕ) : ℤ) - (((d * M : ℕ) : ℤ) - 1)) =
      M * (2 * (r : ℤ) - ((d : ℤ) - 1)) := by
  have h : ∀ j ∈ range M, (2 * ((r + d * j : ℕ) : ℤ) - (((d * M : ℕ) : ℤ) - 1)) =
      (2 * (r : ℤ) - (d * M - 1)) + d * (2 * (j : ℤ)) := fun j _ => by push_cast; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    ← mul_sum, gauss]
  ring

theorem Y_class (d M r : ℕ) :
    ∑ j ∈ range M, ((r + d * j : ℕ) : ℤ) * (((d * M : ℕ) : ℤ) - 1 - (r + d * j : ℕ)) =
      M * ((r : ℤ) * ((d : ℤ) - 1 - r)) +
        ∑ j ∈ range M, (d * j : ℤ) * (d * M - 1 - d * j) := by
  have h : ∀ j ∈ range M,
      ((r + d * j : ℕ) : ℤ) * (((d * M : ℕ) : ℤ) - 1 - (r + d * j : ℕ)) =
      (r : ℤ) * (d * M - 1 - r) + (-(r * d : ℤ)) * (2 * (j : ℤ)) +
        (d * j : ℤ) * (d * M - 1 - d * j) := fun j _ => by push_cast; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, gauss]
  ring

/-! ### The pair cancellation -/

section pair

variable {d M e P : ℕ} [NeZero d] [NeZero M] [NeZero e] [NeZero P]

/-- Replace a factor by its class average. -/
theorem reduce (h2 : d * e ∣ P) (h1 : d * M ∣ P) (he : Nat.Coprime e M)
    (f : ZMod (d * M) → ℤ) (g : ℕ → ℤ) (h : ZMod (d * e) → ℤ)
    (hf : ∀ u : ZMod (d * M), ∑ i ∈ range M, f (u + ((i * (d * e) : ℕ) : ZMod (d * M))) =
      M * g (u.val % d)) (a : ZMod (d * M)) (b : ZMod (d * e)) :
    ∑ t : ZMod P, f (a + ZMod.castHom h1 _ t) * h (b + ZMod.castHom h2 _ t) =
      ∑ t : ZMod P, g ((a + ZMod.castHom h1 _ t).val % d) * h (b + ZMod.castHom h2 _ t) := by
  have hM : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  apply mul_left_cancel₀ hM
  calc (M : ℤ) * ∑ t : ZMod P, f (a + ZMod.castHom h1 _ t) * h (b + ZMod.castHom h2 _ t)
      = ∑ i ∈ range M, ∑ t : ZMod P,
          f (a + ZMod.castHom h1 _ t) * h (b + ZMod.castHom h2 _ t) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ i ∈ range M, ∑ t : ZMod P, f (a + ZMod.castHom h1 _ t +
          ((i * (d * e) : ℕ) : ZMod (d * M))) * h (b + ZMod.castHom h2 _ t) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp (Equiv.addRight ((i * (d * e) : ℕ) : ZMod P))]
        refine sum_congr rfl fun t _ => ?_
        have z : ((i * (d * e) : ℕ) : ZMod (d * e)) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [Equiv.coe_addRight, map_add, map_add, map_natCast, map_natCast, z, add_zero, add_assoc]
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_mul, hf, mul_assoc]

theorem X_avg (he : Nat.Coprime e M) (u : ZMod (d * M)) :
    ∑ i ∈ range M, X (d * M) (u + ((i * (d * e) : ℕ) : ZMod (d * M))) =
      M * (2 * ((u.val % d : ℕ) : ℤ) - ((d : ℤ) - 1)) := by
  rw [← X_class]
  exact class_sum (NeZero.pos d) (NeZero.pos M) he u
    fun x => 2 * (x : ℤ) - (((d * M : ℕ) : ℤ) - 1)

theorem Y_avg (he : Nat.Coprime e M) (u : ZMod (d * M)) :
    ∑ i ∈ range M, Y (d * M) (u + ((i * (d * e) : ℕ) : ZMod (d * M))) =
      M * (((u.val % d : ℕ) : ℤ) * ((d : ℤ) - 1 - (u.val % d : ℕ))) +
        ∑ j ∈ range M, (d * j : ℤ) * (d * M - 1 - d * j) := by
  rw [← Y_class]
  exact class_sum (NeZero.pos d) (NeZero.pos M) he u
    fun x => (x : ℤ) * (((d * M : ℕ) : ℤ) - 1 - x)

theorem castHom_val (h : d ∣ d * M) (u : ZMod (d * M)) :
    (ZMod.castHom h (ZMod d) u).val = u.val % d := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

theorem sum_X_zero (hP : d ∣ P) (a : ZMod d) :
    ∑ t : ZMod P, X d (a + ZMod.castHom hP _ t) = 0 := by
  have hs : ZMod.castHom hP (ZMod d) (((-1 - 2 * a : ZMod d).val : ℕ) : ZMod P) = -1 - 2 * a := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have h := Equiv.sum_comp (Equiv.subLeft (((-1 - 2 * a : ZMod d).val : ℕ) : ZMod P))
    fun t => X d (a + ZMod.castHom hP _ t)
  have h2 : ∀ t : ZMod P, X d (a + ZMod.castHom hP _
      (Equiv.subLeft (((-1 - 2 * a : ZMod d).val : ℕ) : ZMod P) t)) =
      -X d (a + ZMod.castHom hP _ t) := fun t => by
    rw [Equiv.subLeft_apply, map_sub, hs, ← X_refl]
    congr 1; ring
  rw [sum_congr rfl fun t _ => h2 t, sum_neg_distrib] at h
  linarith

/-- The common modulus controls the mixed term. -/
theorem half (h1 : d * M ∣ P) (h2 : d * e ∣ P) (h0 : d ∣ P) (he : Nat.Coprime e M)
    (a : ZMod (d * M)) (b : ZMod (d * e)) :
    ∑ t : ZMod P, X _ (a + ZMod.castHom h1 _ t) * Y _ (b + ZMod.castHom h2 _ t) =
      ∑ t : ZMod P, X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) *
        Y d (ZMod.castHom (dvd_mul_right d e) _ b + ZMod.castHom h0 _ t) := by
  have ca : ∀ t : ZMod P, (a + ZMod.castHom h1 _ t).val % d =
      (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 (ZMod d) t).val := fun t => by
    rw [← castHom_val (dvd_mul_right d M), map_add]
    congr 2
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
      ((ZMod.castHom (dvd_mul_right d M) (ZMod d)).comp (ZMod.castHom h1 _)) (ZMod.castHom h0 _))) t
  have cb : ∀ t : ZMod P, (b + ZMod.castHom h2 _ t).val % d =
      (ZMod.castHom (dvd_mul_right d e) _ b + ZMod.castHom h0 (ZMod d) t).val := fun t => by
    rw [← castHom_val (dvd_mul_right d e), map_add]
    congr 2
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
      ((ZMod.castHom (dvd_mul_right d e) (ZMod d)).comp (ZMod.castHom h2 _)) (ZMod.castHom h0 _))) t
  rw [reduce h2 h1 he (X _) (fun r => 2 * (r : ℤ) - ((d : ℤ) - 1)) (Y _) (X_avg he)]
  have hx : ∀ t : ZMod P, (2 * (((a + ZMod.castHom h1 _ t).val % d : ℕ) : ℤ) - ((d : ℤ) - 1)) =
      X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) := fun t => by
    rw [ca]; rfl
  simp only [hx]
  let K : ℤ := ∑ j ∈ range e, (d * j : ℤ) * (d * e - 1 - d * j)
  have r2 := reduce (P := P) h1 h2 he.symm (fun u => (e : ℤ) * Y (d * e) u - K)
    (fun r => (e : ℤ) * ((r : ℤ) * ((d : ℤ) - 1 - r)))
    (fun v => 2 * ((v.val % d : ℕ) : ℤ) - ((d : ℤ) - 1)) (fun u => by
      rw [sum_sub_distrib, ← mul_sum, Y_avg he.symm, sum_const, card_range, nsmul_eq_mul]
      dsimp only [K]; ring) b a
  simp only [hx] at r2
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne e
  apply mul_left_cancel₀ he0
  have z := sum_X_zero (P := P) h0 (ZMod.castHom (dvd_mul_right d M) _ a)
  have r3 : ∑ t : ZMod P, ((e : ℤ) * Y (d * e) (b + ZMod.castHom h2 _ t) - K) *
      X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) =
      (e : ℤ) * ∑ t : ZMod P, X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) *
        Y _ (b + ZMod.castHom h2 _ t) := by
    rw [mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
    have : ∀ t : ZMod P, ((e : ℤ) * Y (d * e) (b + ZMod.castHom h2 _ t) - K) *
        X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) -
        (e : ℤ) * (X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) *
          Y _ (b + ZMod.castHom h2 _ t)) =
        -K * X d (ZMod.castHom (dvd_mul_right d M) _ a + ZMod.castHom h0 _ t) := fun t => by ring
    rw [sum_congr rfl fun t _ => this t, ← mul_sum, z, mul_zero]
  rw [← r3, r2, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [cb]
  unfold Y
  ring

theorem reflect (h0 : d ∣ P) (a b : ZMod d) :
    ∑ t : ZMod P, X d (a + ZMod.castHom h0 _ t) * Y d (b + ZMod.castHom h0 _ t) +
      ∑ t : ZMod P, X d (b + ZMod.castHom h0 _ t) * Y d (a + ZMod.castHom h0 _ t) = 0 := by
  have hs : ZMod.castHom h0 (ZMod d) (((-1 - a - b : ZMod d).val : ℕ) : ZMod P) = -1 - a - b := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [← Equiv.sum_comp (Equiv.subLeft (((-1 - a - b : ZMod d).val : ℕ) : ZMod P)),
    ← sum_add_distrib]
  refine sum_eq_zero fun t _ => ?_
  rw [Equiv.subLeft_apply, map_sub, hs,
    show a + (-1 - a - b - ZMod.castHom h0 (ZMod d) t) = -1 - (b + ZMod.castHom h0 _ t) by ring,
    show b + (-1 - a - b - ZMod.castHom h0 (ZMod d) t) = -1 - (a + ZMod.castHom h0 _ t) by ring,
    X_refl, Y_refl]
  ring

end pair

theorem sum_range_zmod {P : ℕ} [NeZero P] (F : ZMod P → ℤ) :
    ∑ k ∈ range P, F (k : ZMod P) = ∑ t : ZMod P, F t :=
  sum_nbij' (fun k => (k : ZMod P)) ZMod.val (fun _ _ => mem_univ _)
    (fun t _ => mem_range.mpr t.val_lt)
    (fun k hk => ZMod.val_natCast_of_lt (mem_range.mp hk))
    (fun t _ => ZMod.natCast_zmod_val t) fun _ _ => rfl

/-- Two digits with moduli `m`, `m'` rotating together: the two mixed terms cancel. -/
theorem pair_cancel {m m' P : ℕ} (hm : 0 < m) (hm' : 0 < m') (hP : 0 < P) (h1 : m ∣ P)
    (h2 : m' ∣ P) (a b : ℕ) :
    ∑ k ∈ range P, (2 * (((a + k) % m : ℕ) : ℤ) - ((m : ℤ) - 1)) *
        ((((b + k) % m' : ℕ) : ℤ) * ((m' : ℤ) - 1 - ((b + k) % m' : ℕ))) +
      ∑ k ∈ range P, (2 * (((b + k) % m' : ℕ) : ℤ) - ((m' : ℤ) - 1)) *
        ((((a + k) % m : ℕ) : ℤ) * ((m : ℤ) - 1 - ((a + k) % m : ℕ))) = 0 := by
  obtain ⟨M, e, hc, hM, he⟩ := Nat.exists_coprime m m'
  have hd : 0 < m.gcd m' := Nat.gcd_pos_of_pos_left _ hm
  generalize m.gcd m' = d at hd hM he
  rw [Nat.mul_comm] at hM he
  subst hM he
  haveI : NeZero d := ⟨hd.ne'⟩
  haveI : NeZero M := ⟨(Nat.pos_of_mul_pos_left hm).ne'⟩
  haveI : NeZero e := ⟨(Nat.pos_of_mul_pos_left hm').ne'⟩
  haveI : NeZero P := ⟨hP.ne'⟩
  have h0 : d ∣ P := (dvd_mul_right d M).trans h1
  have key : ∀ {M : ℕ} [NeZero M] (h : d * M ∣ P) (a k : ℕ),
      (((a + k) % (d * M) : ℕ) : ℤ) =
        ((((a : ZMod (d * M)) + ZMod.castHom h _ (k : ZMod P)).val : ℕ) : ℤ) := by
    intro M _ h a k
    rw [map_natCast, ← Nat.cast_add, ZMod.val_natCast]
  have s1 := half h1 h2 h0 hc.symm (a : ZMod (d * M)) (b : ZMod (d * e))
  have s2 := half h2 h1 h0 hc (b : ZMod (d * e)) (a : ZMod (d * M))
  have r := reflect h0 (ZMod.castHom (dvd_mul_right d M) _ (a : ZMod (d * M)))
    (ZMod.castHom (dvd_mul_right d e) _ (b : ZMod (d * e)))
  rw [← s1, ← s2, ← sum_range_zmod, ← sum_range_zmod] at r
  rw [← r]
  congr 1 <;> refine sum_congr rfl fun k _ => ?_ <;> rw [key h1, key h2] <;> rfl

/-! ### The product statistic -/

theorem inv_digits {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ pat ∈ univ.filter (fun pat : Equiv.Perm (Fin 2) => (lehmerCodeOf pat 0).1 = 1),
      occClassical pat σ = ∑ p : Fin n, (lehmerCodeOf σ p).1 := by
  classical
  rw [sum_occClassical_digit_eq]
  refine sum_congr rfl fun p _ => ?_
  simp

theorem mid_digits {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ pat ∈ univ.filter (fun pat : Equiv.Perm (Fin 3) => (lehmerCodeOf pat 0).1 = 1),
      occClassical pat σ =
      ∑ p : Fin n, (lehmerCodeOf σ p).1 * (n - 1 - p.1 - (lehmerCodeOf σ p).1) := by
  classical
  rw [sum_occClassical_digit_eq]
  refine sum_congr rfl fun p _ => ?_
  simp

theorem filter21 : univ.filter (fun pat : Equiv.Perm (Fin 2) => (lehmerCodeOf pat 0).1 = 1) =
    {Equiv.swap 0 1} := by decide

theorem filter_mid : univ.filter (fun pat : Equiv.Perm (Fin 3) => (lehmerCodeOf pat 0).1 = 1) =
    {pat213, pat231} := by decide

theorem occ21 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) σ = ∑ p : Fin n, (lehmerCodeOf σ p).1 := by
  rw [← inv_digits, filter21, sum_singleton]

theorem occ_mid {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical pat213 σ + occClassical pat231 σ =
      ∑ p : Fin n, (lehmerCodeOf σ p).1 * (n - 1 - p.1 - (lehmerCodeOf σ p).1) := by
  rw [← mid_digits, filter_mid, sum_pair (by decide)]

/-- The number of inversions times the number of occurrences of `213` and `231` is homomesic
under Lehmer code rotation, for every `n`. -/
theorem inv_mul_middle_homomesic {n : ℕ} :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occClassical (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) σ : ℤ) *
        ((occClassical pat213 σ : ℤ) + occClassical pat231 σ)) := by
  let x : Fin n → ℕ → ℤ := fun p r => 2 * (r : ℤ) - (((n - p.1 : ℕ) : ℤ) - 1)
  let y : Fin n → ℕ → ℤ := fun p r => (r : ℤ) * (((n - p.1 : ℕ) : ℤ) - 1 - r)
  have hy : ∀ σ : Equiv.Perm (Fin n), (occClassical pat213 σ : ℤ) + occClassical pat231 σ =
      ∑ p, y p (lehmerCodeOf σ p).1 := fun σ => by
    have h := congrArg (Nat.cast : ℕ → ℤ) (occ_mid σ)
    push_cast at h
    rw [h]
    refine sum_congr rfl fun p _ => ?_
    have h1 := (lehmerCodeOf σ p).2
    dsimp only [y]
    have : ((n - 1 - p.1 - (lehmerCodeOf σ p).1 : ℕ) : ℤ) =
        ((n - p.1 : ℕ) : ℤ) - 1 - (lehmerCodeOf σ p).1 := by omega
    rw [this]
  have hx : ∀ σ : Equiv.Perm (Fin n), 2 * (occClassical (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) σ : ℤ) =
      ∑ p, x p (lehmerCodeOf σ p).1 + ∑ p : Fin n, (((n - p.1 : ℕ) : ℤ) - 1) := fun σ => by
    rw [occ21, ← sum_add_distrib, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [x]; ring
  -- the centred product has orbit sum zero
  have hz : ∀ σ : Equiv.Perm (Fin n), ∑ k ∈ range (orbitPeriod n),
      (∑ p, x p (lehmerCodeOf ((lehmerRot ^ k) σ) p).1) *
        (∑ q, y q (lehmerCodeOf ((lehmerRot ^ k) σ) q).1) = 0 := by
    intro σ
    let O : Fin n → Fin n → ℤ := fun p q => ∑ k ∈ range (orbitPeriod n),
      x p (lehmerCodeOf ((lehmerRot ^ k) σ) p).1 * y q (lehmerCodeOf ((lehmerRot ^ k) σ) q).1
    have hO : ∀ p q, O p q + O q p = 0 := by
      intro p q
      dsimp only [O, x, y]
      simp only [lehmerRot_pow_apply]
      exact pair_cancel (by omega) (by omega) (orbitPeriod_pos n) (dvd_orbitPeriod (by omega) (Nat.sub_le _ _))
        (dvd_orbitPeriod (by omega) (Nat.sub_le _ _)) _ _
    have e : ∑ k ∈ range (orbitPeriod n), (∑ p, x p (lehmerCodeOf ((lehmerRot ^ k) σ) p).1) *
        (∑ q, y q (lehmerCodeOf ((lehmerRot ^ k) σ) q).1) = ∑ p, ∑ q, O p q := by
      simp only [sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
    have e2 : ∑ p, ∑ q, O p q + ∑ p, ∑ q, O p q = 0 := by
      have sc : ∑ p, ∑ q, O p q = ∑ p, ∑ q, O q p := sum_comm
      nth_rewrite 2 [sc]
      rw [← sum_add_distrib]
      refine sum_eq_zero fun p _ => ?_
      rw [← sum_add_distrib]
      exact sum_eq_zero fun q _ => hO p q
    rw [e]
    linarith
  have hY : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => ∑ p, y p (lehmerCodeOf σ p).1) :=
    isHomomesicZ_sum _ _ fun p _ => isHomomesicZ_digit_fn p (y p)
  rw [isHomomesicZ_iff_sum_eq] at hY ⊢
  have main : ∀ σ : Equiv.Perm (Fin n), 2 * ∑ k ∈ range (orbitPeriod n),
      (occClassical (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ((lehmerRot ^ k) σ) : ℤ) *
        ((occClassical pat213 ((lehmerRot ^ k) σ) : ℤ) + occClassical pat231 ((lehmerRot ^ k) σ)) =
      (∑ p : Fin n, (((n - p.1 : ℕ) : ℤ) - 1)) * ∑ k ∈ range (orbitPeriod n),
        ∑ p, y p (lehmerCodeOf ((lehmerRot ^ k) σ) p).1 := by
    intro σ
    rw [mul_sum, mul_sum, ← sub_eq_zero, ← hz σ, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hy, ← mul_assoc, hx]
    ring
  intro σ τ
  have h1 := main σ
  have h2 := main τ
  rw [hY σ τ, ← h2] at h1
  linarith

end LehmerProduct
