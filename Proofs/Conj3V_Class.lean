import Proofs.Conj3V_Bits
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Ring.Parity

namespace Leaper
variable {d r : ℕ} {F : Finset (Sym2 (Fin (7*d+4*r)))} {K : ℕ → ℤ}
variable (hd : 2*r < d) (h : IsK1Bits d r F K)
include hd h

theorem T2_R1_R3_zero : (∀ v < d+r, K v = 0) ∧
    ∀ v, 2*d+r ≤ v → v < 2*d+2*r → K v = 0 := by
  have z : ∀ v < d+r, K v = 0 := by
    intro v hv
    have p := local_interior h (v := v) (by omega) (by omega)
    simp only [lagZ, if_neg (by omega : ¬ 2*d+r ≤ v), if_neg (by omega : ¬ d+r ≤ v),
      (k1pat_R1 hv).1, (k1pat_R1 hv).2] at p
    omega
  refine ⟨z, ?_⟩
  intro v l u
  have p := local_interior h (v := v) (by omega) (by omega)
  simp only [lagZ, if_pos l, if_pos (by omega : d+r ≤ v), (k1pat_R3 l u).1,
    (k1pat_R3 l u).2, z (v-(d+r)) (by omega), z (v-(2*d+r)) (by omega)] at p
  omega

theorem T2_tail_prefix (j : ℕ) (hj : j < r) :
    K (4*d+2*r+j) = 0 ∨ K (4*d+2*r+j) = 1 := by
  let v := 4*d+2*r+j
  have p := (local_interior h (v := v) (by omega) (by omega)).1
  rw [(k1pat_R6 (d := d) (r := r) (v := v) (by omega) (by omega) (by omega)).1,
    lagZ, if_pos (by omega : 2*d+r ≤ v), (T2_R1_R3_zero hd h).2 (v-(2*d+r)) (by omega) (by omega)] at p
  change K v = 0 ∨ K v = 1
  omega

theorem T2_tail_system :
    (∀ v, 4*d+2*r ≤ v → v < 6*d+3*r → K (v+(d+r)) = -K v) ∧
    (∀ v, 4*d+2*r ≤ v → v < 5*d+3*r → K (v+(2*d+r)) = -K v) := by
  constructor
  · intro v l u
    have p := local_truncB h (v := v+(d+r)) (by omega) (by omega)
    have y : k1yE d r (v+(d+r)) = 0 := by
      by_cases t : v+(d+r) < 6*d+3*r
      · exact (k1pat_R8 (by omega) (by omega) t).2
      · exact (k1pat_R9 (by omega) (by omega)).2
    simpa [y, lagZ] using p
  · intro v l u
    obtain ⟨p,q⟩ := local_R9 h (v := v+(2*d+r)) (by omega) (by omega)
    rw [p] at q
    simpa [lagZ] using q

omit hd h in
private theorem rotate_mode {a b : ℕ} (f : ℕ → ℤ) (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime a (a+b)) (p : ∀ i < b, f (i+a) = -f i)
    (q : ∀ i < a, f (i+b) = -f i) :
    (∀ i < a+b, f i = 0) ∨ (Even (a+b) ∧ ∀ i < a+b, f i = (-1)^i * f 0) := by
  let N := a+b
  have rot (i : ℕ) (hi : i < N) : f ((i+a)%N) = -f i := by
    by_cases t : i < b
    · rw [Nat.mod_eq_of_lt (by omega : i+a < N), p i t]
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ i+a), Nat.mod_eq_of_lt (by omega : i+a-N < N)]
    have e := q (i+a-N) (by omega)
    rw [show i+a-N+b = i by omega] at e
    omega
  have it (j i : ℕ) (hi : i < N) : f ((i+a*j)%N) = (-1)^j * f i := by
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.mod_add_mod, rot _ (Nat.mod_lt _ (by omega)), ih, pow_succ]
      simp
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have step (i : ℕ) (hi : i < N) : f ((i+1)%N) = (-1)^m * f i := by
    have e := it m i hi
    rw [← Nat.add_mod_mod, show a*m%N = 1 from hm] at e
    exact e
  by_cases z : f 0 = 0
  · left
    intro i hi
    induction i with
    | zero => exact z
    | succ i ih =>
      have e := step i (by omega)
      rw [Nat.mod_eq_of_lt hi, ih (by omega), mul_zero] at e
      exact e
  have neg : (-1 : ℤ)^m = -1 := by
    rcases Nat.even_or_odd m with em|om
    · have c (i : ℕ) (hi : i < N) : f i = f 0 := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have e := step i (by omega)
          rw [Nat.mod_eq_of_lt hi, em.neg_one_pow, one_mul, ih (by omega)] at e
          exact e
      have e := p 0 hb
      rw [zero_add, c a (by omega)] at e
      omega
    · exact om.neg_one_pow
  have alt (i : ℕ) (hi : i ≤ N) : f (i%N) = (-1)^i * f 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := ih (by omega)
      rw [Nat.mod_eq_of_lt (by omega : i < N)] at e
      rw [step i (by omega), neg, e, pow_succ]
      simp
  right
  refine ⟨?_, fun i hi => by simpa only [Nat.mod_eq_of_lt (show i < N from hi)] using alt i (by omega)⟩
  rcases Nat.even_or_odd N with en|on
  · exact en
  have e := alt N le_rfl
  rw [Nat.mod_self, on.neg_one_pow, neg_one_mul] at e
  omega

theorem T2_tail_mode (hc : Nat.Coprime r d) :
    (∀ v, 4*d+2*r ≤ v → v < 7*d+4*r → K v = 0) ∨
    (Even d ∧ ∀ i < 3*d+2*r, K (4*d+2*r+i) = (-1)^i * K (4*d+2*r)) := by
  have c : Nat.Coprime (d+r) ((d+r)+(2*d+r)) := by
    rw [Nat.add_comm (d+r) (2*d+r), Nat.coprime_add_self_right,
        show 2*d+r = d+(d+r) by omega, Nat.coprime_add_self_right,
        Nat.add_comm d r, Nat.coprime_add_self_left]
    exact hc
  obtain ⟨p,q⟩ := T2_tail_system hd h
  rcases rotate_mode (fun i => K (4*d+2*r+i)) (by omega) (by omega) c
      (fun i hi => by rw [← Nat.add_assoc]; exact p _ (by omega) (by omega))
      (fun i hi => by rw [← Nat.add_assoc]; exact q _ (by omega) (by omega)) with z|⟨e,t⟩
  · left
    intro v l u
    simpa only [Nat.add_sub_of_le l] using z (v-(4*d+2*r)) (by omega)
  · right
    obtain ⟨k,hk⟩ := e
    exact ⟨⟨d/2, by omega⟩, fun i hi => by simpa using t i (by omega)⟩

theorem T2_tail_cases (hr : 0 < r) (hc : Nat.Coprime r d) :
    (∀ v, 4*d+2*r ≤ v → v < 7*d+4*r → K v = 0) ∨
    (r = 1 ∧ Even d ∧ K (4*d+2*r) = 1) := by
  rcases T2_tail_mode hd h hc with z|⟨e,t⟩
  · exact Or.inl z
  have base := T2_tail_prefix hd h 0 hr
  rw [Nat.add_zero] at base
  rcases base with z|o
  · left
    intro v l u
    simpa [Nat.add_sub_of_le l,z] using t (v-(4*d+2*r)) (by omega)
  right
  refine ⟨?_,e,o⟩
  by_contra ne
  have p := T2_tail_prefix hd h 1 (by omega)
  simp [t 1 (by omega),o] at p

theorem T2_clean_specialization (z : ∀ v, 6*d+3*r ≤ v → v < 7*d+4*r → K v = 0) :
    ∀ v, 4*d+2*r ≤ v → v < 7*d+4*r → K v = 0 := by
  have p := (T2_tail_system hd h).1
  have q (v : ℕ) (l : 5*d+2*r ≤ v) (u : v < 7*d+4*r) : K v = 0 := by
    by_cases t : 6*d+3*r ≤ v
    · exact z v t u
    have e := p v (by omega) (by omega)
    rw [z _ (by omega) (by omega)] at e
    omega
  intro v l u
  by_cases t : 5*d+2*r ≤ v
  · exact q v t u
  have e := p v l (by omega)
  rw [q _ (by omega) (by omega)] at e
  omega

theorem T2_tail_pull (z : ∀ v, 4*d+2*r ≤ v → v < 7*d+4*r → K v = 0) :
    (∀ v, 3*d+r ≤ v → v < 7*d+4*r → K v = 0) ∧
    ∀ v, 2*d+r ≤ v → v < 3*d+r → K v = 0 ∨ K v = 1 := by
  constructor
  · intro v l u
    by_cases t : 4*d+2*r ≤ v
    · exact z v t u
    have y : k1yE d r (v+(d+r)) = 1 := by
      by_cases w : v+(d+r) < 5*d+2*r
      · exact (k1pat_R6 (by omega) (by omega) w).2
      · exact (k1pat_R7 (by omega) (by omega) (by omega)).2
    have x : k1xE d r (v+(2*d+r)) = 1 := by
      by_cases w : v+(2*d+r) < 5*d+3*r
      · exact (k1pat_R7 (by omega) (by omega) w).1
      · exact (k1pat_R8 (by omega) (by omega) (by omega)).1
    have p := (h (v+(d+r)) (by omega)).2
    have q := (h (v+(2*d+r)) (by omega)).1
    have s := indA_le_one (E := F) (d+r) (v+(2*d+r))
    have b := indB_le_one (E := F) (2*d+r) (v+(d+r))
    simp only [x,y,lagZ,if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
      z (v+(d+r)) (by omega) (by omega),z (v+(2*d+r)) (by omega) (by omega)] at p q
    omega
  · intro v l u
    have p := (local_interior h (v := v+(2*d+r)) (by omega) (by omega)).1
    have x : k1xE d r (v+(2*d+r)) = 0 := (k1pat_R6 (by omega) (by omega) (by omega)).1
    simp [lagZ,x,z (v+(2*d+r)) (by omega) (by omega)] at p
    omega

theorem T2_head_clean (z : ∀ v, 3*d+r ≤ v → v < 7*d+4*r → K v = 0)
    (b : ∀ v, 2*d+r ≤ v → v < 3*d+r → K v = 0 ∨ K v = 1) :
    (∀ v < d+r, K v = 0) ∧ (∀ v, d+r ≤ v → v < 2*d → K v = 0 ∨ K v = 1) ∧
    (∀ v, 2*d ≤ v → v < 2*d+2*r → K v = 0) ∧
    (∀ v, 2*d+2*r ≤ v → v < 3*d+r → K v = 0 ∨ K v = 1) := by
  have a (v : ℕ) (l : d+r ≤ v) (u : v < 2*d+r) : K v = 0 ∨ K v = 1 := by
    have p := (local_interior h (v := v) (by omega) (by omega)).1
    simpa [lagZ,if_neg (not_le.mpr u),(k1pat_R2 l u).1] using p
  obtain ⟨s,t⟩ := T2_R1_R3_zero hd h
  refine ⟨s,fun v l u => a v l (by omega),?_,fun v l u => b v (by omega) u⟩
  intro v l u
  by_cases w : 2*d+r ≤ v
  · exact t v w u
  have p := a v (by omega) (by omega)
  have q := (local_interior h (v := v+(d+r)) (by omega) (by omega)).2
  have y : k1yE d r (v+(d+r)) = 0 := (k1pat_R5 (by omega) (by omega) (by omega)).2
  simp [lagZ,y,z (v+(d+r)) (by omega) (by omega)] at q
  omega

theorem T2_slot (j : ℕ) (hj : j < d-r) :
    K (d+r+j)+K (2*d+2*r+j) = 0 ∨ K (d+r+j)+K (2*d+2*r+j) = 1 := by
  have p := (local_interior h (v := 2*d+2*r+j) (by omega) (by omega)).2
  have y : k1yE d r (2*d+2*r+j) = 1 := (k1pat_R4 (by omega) (by omega)).2
  rw [y,lagZ,if_pos (by omega : d+r ≤ 2*d+2*r+j),show 2*d+2*r+j-(d+r) = d+r+j by omega] at p
  omega

def T2Clean (d r : ℕ) (K : ℕ → ℤ) : Prop :=
  (∀ v < 7*d+4*r, (v < d+r ∨ 2*d ≤ v) → (v < 2*d+2*r ∨ 3*d+r ≤ v) → K v = 0) ∧
  ∀ j < d-r, (K (d+r+j) = 0 ∨ K (d+r+j) = 1) ∧
    (K (2*d+2*r+j) = 0 ∨ K (2*d+2*r+j) = 1) ∧ ¬(K (d+r+j) = 1 ∧ K (2*d+2*r+j) = 1)

theorem T2_clean_of_tail (z : ∀ v, 4*d+2*r ≤ v → v < 7*d+4*r → K v = 0) : T2Clean d r K := by
  obtain ⟨t,b⟩ := T2_tail_pull hd h z
  obtain ⟨p,q,s,w⟩ := T2_head_clean hd h t b
  constructor
  · intro v u l m
    rcases l with l|l
    · exact p v l
    rcases m with m|m
    · exact s v l m
    · exact t v m u
  · intro j hj
    refine ⟨q _ (by omega) (by omega),w _ (by omega) (by omega),?_⟩
    have e := T2_slot hd h j hj
    omega

theorem T2_class (hr : 0 < r) (hc : Nat.Coprime r d) :
    T2Clean d r K ∨ (r = 1 ∧ Even d ∧ K (4*d+2*r) = 1) :=
  (T2_tail_cases hd h hr hc).imp_left (T2_clean_of_tail hd h)

end Leaper
