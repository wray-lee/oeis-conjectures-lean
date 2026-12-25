import Proofs.PolyFace
import Proofs.TuttePath

/-!
# Face numbers of the Tutte polytope

The Tutte polytope of Konvalinka and Pak is the set of `x ∈ ℝⁿ` with `x_n ≥ 1 - q` and
`q x_i ≤ q (1+t) x_{i-1} - t (1-q) (1 - x_{j-1})` for `1 ≤ j ≤ i ≤ n`, where `x_0 = 1`. For
`0 < q < 1` and `t > 0` it has `∑ k ≤ n, ∑ j, C(k,2j) C(k-j,d)` faces of dimension `d`. The
cases `d = 1, 2` are Conjecture 12.1 of Konvalinka and Pak.
-/

namespace TutteFaces

open Set Module Ltr

/-- The Tutte polytope. With `X = (1, x_1, …, x_n)`, the index `i : Fin n` stands for `x_{i+1}` and
`j ≤ i` for `x_j`, so the inequality is the one of the paper with `(i, j)` shifted by one. -/
def tuttePolytope (n : ℕ) (q t : ℝ) : Set (Fin n → ℝ) :=
  {x | 1 - q ≤ (Fin.cons 1 x : Fin (n + 1) → ℝ) (Fin.last n) ∧
    ∀ i : Fin n, ∀ j : Fin (n + 1), j ≤ i.castSucc →
      q * x i ≤ q * (1 + t) * (Fin.cons 1 x : Fin (n + 1) → ℝ) i.castSucc
        - t * (1 - q) * (1 - (Fin.cons 1 x : Fin (n + 1) → ℝ) j)}

variable {n : ℕ}

/-- The shifted coordinates `x_i - (1 - q)`, extended by zero. -/
def U (q : ℝ) (x : Fin n → ℝ) : ℕ → ℝ
  | 0 => q
  | k + 1 => if h : k < n then x ⟨k, h⟩ - (1 - q) else 0

/-- The linear parts of the coordinates `U`. -/
def lc (n : ℕ) : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ
  | 0 => 0
  | k + 1 => if h : k < n then LinearMap.proj ⟨k, h⟩ else 0

theorem U_add (q : ℝ) (x v : Fin n → ℝ) : ∀ i, U q (x + v) i = U q x i + lc n i v
  | 0 => by simp [U, lc]
  | k + 1 => by
    by_cases h : k < n
    · simp only [U, lc, h, dif_pos, Pi.add_apply, LinearMap.proj_apply]; ring
    · simp [U, lc, h]

theorem U_fin (q : ℝ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    U q x i = (Fin.cons 1 x : Fin (n + 1) → ℝ) i - (1 - q) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [U]
  · simp [U]

/-- The index set of the constraints; `(0,0)` is the lower bound for the last coordinate. -/
def Ix (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun p => p = (0, 0) ∨ p.2 < p.1)

theorem mem_Ix_succ {i j : ℕ} : (i + 1, j) ∈ Ix n ↔ i < n ∧ j ≤ i := by
  simp only [Ix, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
  omega

theorem mem_Ix_zero {j : ℕ} : (0, j) ∈ Ix n ↔ j = 0 := by
  constructor
  · intro h
    have h1 := (Finset.mem_filter.1 h).2
    rcases h1 with h1 | h1
    · exact (Prod.mk.inj h1).2
    · exact absurd h1 (Nat.not_lt_zero _)
  · rintro rfl
    simp [Ix]

/-- The slack functions. -/
def sl (n : ℕ) (q a c : ℝ) : ℕ × ℕ → (Fin n → ℝ) → ℝ
  | (0, _), x => U q x n
  | (i + 1, j), x => a * U q x i + c * U q x j - U q x (i + 1)

/-- The linear parts of the slack functions. -/
def li (n : ℕ) (a c : ℝ) : ℕ × ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ
  | (0, _) => lc n n
  | (i + 1, j) => a • lc n i + c • lc n j - lc n (i + 1)

theorem sl_add (q a c : ℝ) : ∀ (p : ℕ × ℕ) (x v : Fin n → ℝ),
    sl n q a c p (x + v) = sl n q a c p x + li n a c p v
  | (0, _), x, v => U_add q x v n
  | (i + 1, j), x, v => by
    simp only [sl, li, U_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring

theorem mem_poly {q a c : ℝ} {x : Fin n → ℝ} : x ∈ PolyFace.poly (Ix n) (sl n q a c) ↔
    0 ≤ U q x n ∧ ∀ i < n, ∀ j ≤ i, U q x (i + 1) ≤ a * U q x i + c * U q x j := by
  constructor
  · intro h
    exact ⟨h (0, 0) (mem_Ix_zero.2 rfl),
      fun i hi j hj => sub_nonneg.1 (h (i + 1, j) (mem_Ix_succ.2 ⟨hi, hj⟩))⟩
  · rintro ⟨h1, h2⟩ ⟨i, j⟩ hp
    cases i with
    | zero => exact h1
    | succ i =>
      obtain ⟨hi, hj⟩ := mem_Ix_succ.1 hp
      exact sub_nonneg.2 (h2 i hi j hj)

theorem tuttePolytope_eq {q t : ℝ} (hq : 0 < q) :
    tuttePolytope n q t = PolyFace.poly (Ix n) (sl n q (1 + t) (t * (1 - q) / q)) := by
  ext x
  rw [mem_poly]
  have key : ∀ (i : Fin n) (j : Fin (n + 1)),
      (q * x i ≤ q * (1 + t) * (Fin.cons 1 x : Fin (n + 1) → ℝ) i.castSucc
        - t * (1 - q) * (1 - (Fin.cons 1 x : Fin (n + 1) → ℝ) j)) ↔
      U q x (i + 1) ≤ (1 + t) * U q x i + t * (1 - q) / q * U q x j := by
    intro i j
    have h1 := U_fin q x i.succ
    have h2 := U_fin q x i.castSucc
    have h3 := U_fin q x j
    rw [Fin.val_succ, Fin.cons_succ] at h1
    rw [Fin.val_castSucc] at h2
    rw [h1, h2, h3, ← sub_nonneg, ← sub_nonneg (b := x i - (1 - q)),
      ← mul_nonneg_iff_of_pos_left hq (b := _ + _ - _)]
    have e : q * ((1 + t) * ((Fin.cons 1 x : Fin (n + 1) → ℝ) i.castSucc - (1 - q)) +
        t * (1 - q) / q * ((Fin.cons 1 x : Fin (n + 1) → ℝ) j - (1 - q)) - (x i - (1 - q))) =
        q * (1 + t) * (Fin.cons 1 x : Fin (n + 1) → ℝ) i.castSucc
        - t * (1 - q) * (1 - (Fin.cons 1 x : Fin (n + 1) → ℝ) j) - q * x i := by
      field_simp
      ring
    rw [e]
  have h0 := U_fin q x (Fin.last n)
  rw [Fin.val_last] at h0
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h0]; linarith, fun i hi j hj => ?_⟩
    exact (key ⟨i, hi⟩ ⟨j, by omega⟩).1 (h2 _ _ hj)
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h0] at h1; linarith, fun i j hj => ?_⟩
    exact (key i j).2 (h2 i i.2 j hj)

/-- The constraints that are active when the zeros start after the index `k`. -/
def Zr (n k : ℕ) : Set (ℕ × ℕ) :=
  {p | k < n ∧ (p = (0, 0) ∨ ∃ i j, k < j ∧ j ≤ i ∧ i < n ∧ p = (i + 1, j))}

/-- The set of active constraints encoded by a word. -/
def code (n : ℕ) (w : List Ltr) : Set (ℕ × ℕ) := D 0 {0} w ∪ Zr n w.length

theorem act_eq {q a c : ℝ} (ha : 1 < a) (hc : 0 < c) {x : Fin n → ℝ} {k : ℕ} (hk : k ≤ n)
    (hp : ∀ i ≤ k, 0 < U q x i) (hz : ∀ i, k < i → i ≤ n → U q x i = 0) :
    PolyFace.act (Ix n) (sl n q a c) x = S a c (U q x) 0 k ∪ Zr n k := by
  ext ⟨i, j⟩
  cases i with
  | zero =>
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl := mem_Ix_zero.1 h1
      refine Or.inr ⟨?_, Or.inl rfl⟩
      by_contra h
      have h3 := hp n (by omega)
      have h4 : U q x n = 0 := h2
      linarith
    · rintro (⟨l, -, -, j', -, h, -⟩ | ⟨h1, h2 | ⟨i, j', -, -, -, h⟩⟩)
      · simp at h
      · obtain rfl : j = 0 := (Prod.mk.inj h2).2
        exact ⟨mem_Ix_zero.2 rfl, hz n h1 le_rfl⟩
      · simp at h
  | succ i =>
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hi, hj⟩ := mem_Ix_succ.1 h1
      have h3 : a * U q x i + c * U q x j - U q x (i + 1) = 0 := h2
      rcases lt_trichotomy i k with h | rfl | h
      · exact Or.inl ⟨i, by omega, by omega, j, hj, rfl, by linarith⟩
      · have h4 := hz (i + 1) (by omega) (by omega)
        have h5 := mul_pos (by linarith : 0 < a) (hp i le_rfl)
        have h6 := mul_pos hc (hp j hj)
        linarith
      · rw [hz (i + 1) (by omega) (by omega), hz i h (by omega)] at h3
        refine Or.inr ⟨by omega, Or.inr ⟨i, j, ?_, hj, hi, rfl⟩⟩
        by_contra h4
        have h5 := mul_pos hc (hp j (by omega))
        linarith
    · rintro (⟨l, -, h1, j', h2, h, h3⟩ | ⟨h1, h2 | ⟨i', j', h2, h3, h4, h⟩⟩)
      · obtain ⟨h4, rfl⟩ := Prod.mk.inj h
        obtain rfl : i = l := by omega
        refine ⟨mem_Ix_succ.2 ⟨by omega, h2⟩, ?_⟩
        change a * U q x i + c * U q x j - U q x (i + 1) = 0
        linarith
      · simp at h2
      · obtain ⟨h5, rfl⟩ := Prod.mk.inj h
        obtain rfl : i = i' := by omega
        refine ⟨mem_Ix_succ.2 ⟨h4, h3⟩, ?_⟩
        change a * U q x i + c * U q x j - U q x (i + 1) = 0
        rw [hz i (by omega) (by omega), hz j h2 (by omega), hz (i + 1) (by omega) (by omega)]
        ring

theorem am_zero (u : ℕ → ℝ) : am u 0 = {0} := by
  ext j
  constructor
  · rintro ⟨h, -⟩
    exact Nat.le_zero.1 h
  · rintro rfl
    exact ⟨le_rfl, fun l hl => by rw [Nat.le_zero.1 hl]⟩

theorem act_iff {q a c : ℝ} (hq : 0 < q) (ha : 1 < a) (hc : 0 < c) (A : Set (ℕ × ℕ)) :
    (∃ x ∈ PolyFace.poly (Ix n) (sl n q a c), PolyFace.act (Ix n) (sl n q a c) x = A) ↔
      ∃ w : List Ltr, w.length ≤ n ∧ acc w false ∧ code n w = A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_poly.1 hx
    obtain ⟨k, hk, hp, hz⟩ := zeros hc (by linarith : 0 < a) (show 0 < U q x 0 from hq) n h1 h2
    obtain ⟨w, e, hw, h3⟩ := exists_word ha hc (U q x) k 0 (by simpa using hp)
      (fun l _ hl j hj => h2 l (by omega) j hj)
    refine ⟨w, by omega, hw, ?_⟩
    rw [act_eq ha hc hk hp hz, ← h3, am_zero, code, e]
  · rintro ⟨w, hk, hw, rfl⟩
    obtain ⟨v, h1, h2, h3, h4⟩ := exists_path ha hc w 0 (fun _ => q) (fun _ _ => hq)
    simp only [zero_add] at h2 h3
    set x : Fin n → ℝ := fun i => (if (i : ℕ) + 1 ≤ w.length then v (i + 1) else 0) + (1 - q)
      with hx
    have hU : ∀ i ≤ w.length, U q x i = v i := by
      intro i hi
      cases i with
      | zero => exact (h1 0 le_rfl).symm
      | succ i =>
        have : i < n := by omega
        simp [U, hx, this, show ¬ w.length ≤ i by omega]
    have hZ : ∀ i, w.length < i → i ≤ n → U q x i = 0 := by
      intro i hi hi'
      cases i with
      | zero => omega
      | succ i =>
        have h5 : i < n := by omega
        have h6 : ¬ i + 1 ≤ w.length := by omega
        simp only [U, hx, h5, h6, dif_pos, if_false]
        ring
    have hp : ∀ i ≤ w.length, 0 < U q x i := fun i hi => by rw [hU i hi]; exact h2 i hi
    refine ⟨x, mem_poly.2 ⟨?_, fun i hi j hj => ?_⟩, ?_⟩
    · rcases hk.eq_or_lt with h | h
      · exact (hp n h.ge).le
      · exact (hZ n h le_rfl).ge
    · have pos : ∀ l ≤ n, 0 ≤ U q x l := fun l hl => by
        rcases le_or_gt l w.length with h | h
        · exact (hp l h).le
        · exact (hZ l h hl).ge
      rcases lt_or_ge i w.length with h | h
      · rw [hU _ h, hU i h.le, hU j (by omega)]
        exact h3 i (Nat.zero_le _) h j hj
      · rw [hZ (i + 1) (by omega) (by omega)]
        have h5 := mul_nonneg (by linarith : 0 ≤ a) (pos i hi.le)
        have h6 := mul_nonneg hc.le (pos j (by omega))
        linarith
    · rw [act_eq ha hc hk hp hZ, code]
      congr 1
      rw [am_zero] at h4
      rw [h4]
      ext p
      constructor
      · rintro ⟨l, h5, h6, j, hj, h7, h8⟩
        refine ⟨l, h5, h6, j, hj, h7, ?_⟩
        rwa [hU (l + 1) (by omega), hU l (by omega), hU j (by omega)] at h8
      · rintro ⟨l, h5, h6, j, hj, h7, h8⟩
        refine ⟨l, h5, h6, j, hj, h7, ?_⟩
        rwa [hU (l + 1) (by omega), hU l (by omega), hU j (by omega)]

theorem code_inj {v w : List Ltr} (hv : v.length ≤ n) (hw : w.length ≤ n) (av : acc v false)
    (aw : acc w false) (h : code n v = code n w) : v = w := by
  have key : ∀ {v w : List Ltr}, w.length ≤ n → code n v = code n w →
      ¬ v.length < w.length := by
    intro v w hw h hlt
    have h1 : ((0, 0) : ℕ × ℕ) ∈ code n v := Or.inr ⟨by omega, Or.inl rfl⟩
    have h2 : w.length < n := by
      rw [h] at h1
      rcases h1 with h1 | h1
      · have := (D_fst h1).1; simp at this
      · exact h1.1
    have h3 : (w.length + 1, v.length + 1) ∈ code n v :=
      Or.inr ⟨by omega, Or.inr ⟨w.length, v.length + 1, by omega, by omega, h2, rfl⟩⟩
    rw [h] at h3
    rcases h3 with h3 | ⟨-, h3 | ⟨i, j, h4, h5, -, h6⟩⟩
    · have := (D_fst h3).2; simp at this
    · simp at h3
    · obtain ⟨h7, h8⟩ := Prod.mk.inj h6
      omega
  have hlen : v.length = w.length := by
    have h1 := key hw h
    have h2 := key hv h.symm
    omega
  have sep : ∀ {u : List Ltr} {p : ℕ × ℕ}, p ∈ D 0 {0} u ↔
      p ∈ code n u ∧ 1 ≤ p.1 ∧ p.1 ≤ u.length := by
    intro u p
    constructor
    · intro hp
      have := D_fst hp
      exact ⟨Or.inl hp, by omega, by omega⟩
    · rintro ⟨h1 | ⟨-, rfl | ⟨i, j, h2, h3, -, rfl⟩⟩, h4, h5⟩
      · exact h1
      · simp at h4
      · simp only at h5; omega
  refine D_inj av aw hlen (singleton_nonempty 0) (fun j hj => (show j = 0 from hj).le) ?_
  ext p
  rw [sep, sep, h, hlen]

/-! ### The dimension of a face -/

/-- The free positions of a word. -/
def fr : ℕ → List Ltr → Finset ℕ
  | _, [] => ∅
  | i, T :: w => fr (i + 1) w
  | i, N :: w => insert (i + 1) (fr (i + 1) w)
  | i, E :: w => fr (i + 1) w
  | i, L :: w => insert (i + 1) (fr (i + 1) w)

theorem fr_lt : ∀ {w : List Ltr} {i j : ℕ}, j ∈ fr i w → i + 1 ≤ j ∧ j ≤ i + w.length
  | [], _, _, h => by simp [fr] at h
  | x :: w, i, j, h => by
    have h' : j = i + 1 ∨ j ∈ fr (i + 1) w := by
      cases x <;> simp only [fr, Finset.mem_insert] at h
      · exact Or.inr h
      · exact h
      · exact Or.inr h
      · exact h
    simp only [List.length_cons]
    rcases h' with rfl | h'
    · omega
    · have := fr_lt h'
      omega

theorem card_fr : ∀ (w : List Ltr) (i : ℕ), (fr i w).card = wt w
  | [], _ => rfl
  | x :: w, i => by
    have h : i + 1 ∉ fr (i + 1) w := fun h => by have := (fr_lt h).1; omega
    cases x <;> simp [fr, wt, card_fr w (i + 1), h]

/-- The homogeneous equations attached to a set of pairs. -/
def Eqs (a c : ℝ) (A : Set (ℕ × ℕ)) (u : ℕ → ℝ) : Prop :=
  ∀ l j, (l + 1, j) ∈ A → u (l + 1) = a * u l + c * u j

theorem Eqs_cons {a c : ℝ} {i : ℕ} {b : Set ℕ} {x : Ltr} {w : List Ltr} {u : ℕ → ℝ} :
    Eqs a c (D i b (x :: w)) u ↔
      (x = T → ∀ j ∈ b, u (i + 1) = a * u i + c * u j) ∧ Eqs a c (D (i + 1) (nxt i b x) w) u := by
  constructor
  · intro h
    exact ⟨fun hx j hj => h i j (Or.inl ⟨hx, rfl, hj⟩), fun l j hl => h l j (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l j (⟨hx, h3, h4⟩ | h3)
    · obtain rfl : l = i := by simpa using h3
      exact h1 hx j h4
    · exact h2 l j h3

theorem eq_on_min {a c : ℝ} (hc : c ≠ 0) {u : ℕ → ℝ} : ∀ {w : List Ltr} {i : ℕ} {b : Set ℕ},
    acc w true → Eqs a c (D i b w) u → ∀ j ∈ b, ∀ j' ∈ b, u j = u j'
  | [], _, _, h, _, _, _, _, _ => by cases h
  | T :: w, i, b, _, h, j, hj, j', hj' => by
    have h1 := (Eqs_cons.1 h).1 rfl
    have h2 := h1 j hj
    rw [h1 j' hj'] at h2
    exact (mul_left_cancel₀ hc (add_left_cancel h2)).symm
  | N :: w, i, b, hw, h, j, hj, j', hj' =>
    eq_on_min hc (w := w) (i := i + 1) (b := b) hw (Eqs_cons.1 h).2 j hj j' hj'
  | E :: w, i, b, hw, h, j, hj, j', hj' =>
    eq_on_min hc (w := w) (i := i + 1) (b := insert (i + 1) b) hw (Eqs_cons.1 h).2
      j (Or.inr hj) j' (Or.inr hj')
  | L :: _, _, _, h, _, _, _, _, _ => absurd h.1 (by decide)

theorem eq_zero_of_free {a c : ℝ} (hc : c ≠ 0) {u : ℕ → ℝ} :
    ∀ {w : List Ltr} {i : ℕ} {b : Set ℕ}, acc w false → b.Nonempty → Eqs a c (D i b w) u →
      u i = 0 → (∀ j ∈ b, u j = 0) → (∀ j ∈ fr i w, u j = 0) →
      ∀ l, i ≤ l → l ≤ i + w.length → u l = 0
  | [], i, _, _, _, _, h0, _, _, l, h1, h2 => by
    obtain rfl : l = i := by simp at h2; omega
    exact h0
  | x :: w, i, b, hw, ⟨k, hk⟩, h, h0, hb, hf, l, h1, h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact h0
    obtain ⟨h3, h4⟩ := Eqs_cons.1 h
    have hl : l ≤ i + 1 + w.length := by simp at h2; omega
    cases x with
    | T =>
      have h5 : u (i + 1) = 0 := by rw [h3 rfl k hk, h0, hb k hk]; ring
      exact eq_zero_of_free hc (w := w) (b := b) hw ⟨k, hk⟩ h4 h5 hb hf l h1 hl
    | N =>
      have h5 : u (i + 1) = 0 := hf _ (Finset.mem_insert_self _ _)
      exact eq_zero_of_free hc (w := w) (b := b) hw ⟨k, hk⟩ h4 h5 hb
        (fun j hj => hf j (Finset.mem_insert_of_mem hj)) l h1 hl
    | E =>
      have h5 : u (i + 1) = 0 :=
        (eq_on_min hc hw h4 (i + 1) (Or.inl rfl) k (Or.inr hk)).trans (hb k hk)
      refine eq_zero_of_free hc (w := w) (b := insert (i + 1) b) (acc_false (s := true) hw)
        ⟨k, Or.inr hk⟩ h4 h5 ?_ hf l h1 hl
      rintro j (rfl | hj)
      · exact h5
      · exact hb j hj
    | L =>
      have h5 : u (i + 1) = 0 := hf _ (Finset.mem_insert_self _ _)
      refine eq_zero_of_free hc (w := w) (b := {i + 1}) (acc_false hw.2)
        (singleton_nonempty _) h4 h5 ?_ (fun j hj => hf j (Finset.mem_insert_of_mem hj)) l h1 hl
      rintro j rfl
      exact h5

theorem exists_free (a c : ℝ) (f : ℕ → ℝ) : ∀ (w : List Ltr) (i : ℕ) (b : Set ℕ) (m : ℝ)
    (u : ℕ → ℝ), (∀ j ∈ b, j ≤ i ∧ u j = m) →
    ∃ v : ℕ → ℝ, (∀ l ≤ i, v l = u l) ∧ Eqs a c (D i b w) v ∧ ∀ j ∈ fr i w, v j = f j
  | [], _, _, _, u, _ => ⟨u, fun _ _ => rfl, fun _ _ h => h.elim, fun _ h => by simp [fr] at h⟩
  | x :: w, i, b, m, u, hb => by
    obtain ⟨y, m', hT, hF, hb'⟩ : ∃ y m' : ℝ, (x = T → y = a * u i + c * m) ∧
        (x = N ∨ x = L → y = f (i + 1)) ∧
        ∀ j ∈ nxt i b x, j ≤ i + 1 ∧ Function.update u (i + 1) y j = m' := by
      have old : ∀ y, ∀ j ∈ b, j ≤ i + 1 ∧ Function.update u (i + 1) y j = m := fun y j hj => by
        have := (hb j hj).1
        rw [Function.update_of_ne (by omega)]
        exact ⟨by omega, (hb j hj).2⟩
      cases x with
      | T => exact ⟨a * u i + c * m, m, fun _ => rfl, by simp, old _⟩
      | N => exact ⟨f (i + 1), m, by simp, fun _ => rfl, old _⟩
      | E =>
        refine ⟨m, m, by simp, by simp, ?_⟩
        rintro j (rfl | hj)
        · exact ⟨le_rfl, Function.update_self ..⟩
        · exact old _ j hj
      | L =>
        refine ⟨f (i + 1), f (i + 1), by simp, fun _ => rfl, ?_⟩
        rintro j rfl
        exact ⟨le_rfl, Function.update_self ..⟩
    obtain ⟨v, h1, h2, h3⟩ := exists_free a c f w (i + 1) (nxt i b x) m' _ hb'
    have hv : ∀ l ≤ i, v l = u l := fun l hl => by
      rw [h1 l (by omega), Function.update_of_ne (by omega)]
    have hy : v (i + 1) = y := by rw [h1 _ le_rfl, Function.update_self]
    refine ⟨v, hv, Eqs_cons.2 ⟨fun hx j hj => ?_, h2⟩, fun j hj => ?_⟩
    · rw [hy, hv i le_rfl, hv j (hb j hj).1, (hb j hj).2, hT hx]
    · cases x <;> simp only [fr, Finset.mem_insert] at hj
      · exact h3 j hj
      · rcases hj with rfl | hj
        · rw [hy, hF (Or.inl rfl)]
        · exact h3 j hj
      · exact h3 j hj
      · rcases hj with rfl | hj
        · rw [hy, hF (Or.inr rfl)]
        · exact h3 j hj

theorem mem_dir_code {a c : ℝ} {w : List Ltr} {v : Fin n → ℝ} :
    v ∈ PolyFace.dir (li n a c) (code n w) ↔
      Eqs a c (code n w) (fun l => lc n l v) ∧ (w.length < n → lc n n v = 0) := by
  constructor
  · intro h
    refine ⟨fun l j hl => ?_, fun hn => h (0, 0) (Or.inr ⟨hn, Or.inl rfl⟩)⟩
    have h1 : a * lc n l v + c * lc n j v - lc n (l + 1) v = 0 := h _ hl
    simp only
    linarith
  · rintro ⟨h1, h2⟩ ⟨i, j⟩ hp
    cases i with
    | zero =>
      rcases hp with hp | hp
      · have := (D_fst hp).1; simp at this
      · exact h2 hp.1
    | succ i =>
      have h3 := h1 i j hp
      simp only at h3
      change a * lc n i v + c * lc n j v - lc n (i + 1) v = 0
      linarith

theorem finrank_code {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {w : List Ltr} (hw : w.length ≤ n)
    (aw : acc w false) : finrank ℝ (PolyFace.dir (li n a c) (code n w)) = wt w := by
  let φ : PolyFace.dir (li n a c) (code n w) →ₗ[ℝ] (fr 0 w → ℝ) :=
    LinearMap.pi fun j => (lc n j).comp (Submodule.subtype _)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h0
    obtain ⟨h1, h2⟩ := mem_dir_code.1 hv
    have h3 : ∀ l ≤ w.length, lc n l v = 0 := fun l hl =>
      eq_zero_of_free hc.ne' (u := fun l => lc n l v) aw (singleton_nonempty 0)
        (fun l j hl => h1 l j (Or.inl hl)) rfl (by rintro j rfl; rfl)
        (fun j hj => congrFun h0 ⟨j, hj⟩) l (Nat.zero_le _) (by omega)
    have h4 : ∀ d l, w.length < l → l + d = n → lc n l v = 0 := by
      intro d
      induction d with
      | zero => rintro l hl rfl; exact h2 hl
      | succ d ih =>
        intro l hl hd
        have h5 := ih (l + 1) (by omega) (by omega)
        have h6 := h1 l l (Or.inr ⟨by omega, Or.inr ⟨l, l, hl, le_rfl, by omega, rfl⟩⟩)
        simp only [h5] at h6
        have h7 : (a + c) * lc n l v = 0 := by linarith
        exact (mul_eq_zero.1 h7).resolve_left (by positivity)
    ext i
    have h5 : lc n (i + 1) v = v i := by simp [lc]
    change v i = 0
    rw [← h5]
    rcases le_or_gt ((i : ℕ) + 1) w.length with h | h
    · exact h3 _ h
    · exact h4 (n - (i + 1)) _ h (by omega)
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨u, h1, h2, h3⟩ := exists_free a c (fun j => if h : j ∈ fr 0 w then f ⟨j, h⟩ else 0)
      w 0 {0} 0 (fun _ => 0) (by rintro j rfl; exact ⟨le_rfl, rfl⟩)
    let v : Fin n → ℝ := fun i => if (i : ℕ) + 1 ≤ w.length then u (i + 1) else 0
    have hv : ∀ l ≤ w.length, lc n l v = u l := by
      intro l hl
      cases l with
      | zero => exact (h1 0 le_rfl).symm
      | succ l =>
        have : l < n := by omega
        simp [lc, v, this, show ¬ w.length ≤ l by omega]
    have hv0 : ∀ l, w.length < l → lc n l v = 0 := by
      intro l hl
      cases l with
      | zero => omega
      | succ l =>
        have h5 : ¬ l + 1 ≤ w.length := by omega
        by_cases h : l < n
        · simp only [lc, h, dif_pos, LinearMap.proj_apply, v, h5, if_false]
        · simp [lc, h]
    have hD : ∀ l j, (l + 1, j) ∈ D 0 {0} w → j ≤ l := by
      have : ∀ (w : List Ltr) (i : ℕ) (b : Set ℕ), (∀ j ∈ b, j ≤ i) →
          ∀ l j, (l + 1, j) ∈ D i b w → j ≤ l := by
        intro w
        induction w with
        | nil => exact fun _ _ _ _ _ h => h.elim
        | cons x w ih =>
          rintro i b hb l j (⟨-, h6, h7⟩ | h6)
          · have := hb j h7
            simp only at h6
            omega
          · exact ih _ _ (nxt_le hb x) l j h6
      exact this w 0 {0} (fun j hj => (show j = 0 from hj).le)
    refine ⟨⟨v, mem_dir_code.2 ⟨?_, fun h => hv0 n h⟩⟩, ?_⟩
    · rintro l j (h | ⟨-, h | ⟨i, j', h5, h6, -, h7⟩⟩)
      · have h5 := (D_fst h).2
        have h6 := hD l j h
        simp only at h5 ⊢
        rw [hv _ (by omega), hv l (by omega), hv j (by omega)]
        exact h2 l j h
      · simp at h
      · obtain ⟨h8, rfl⟩ := Prod.mk.inj h7
        simp only
        rw [hv0 _ (by omega), hv0 l (by omega), hv0 j h5]
        ring
    · ext ⟨j, hj⟩
      change lc n j v = f ⟨j, hj⟩
      have := (fr_lt hj).2
      rw [hv j (by omega), h3 j hj, dif_pos hj]
  rw [(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, finrank_fintype_fun_eq_card,
    Fintype.card_coe, card_fr]

/-! ### Main results -/

/-- The face numbers of the Tutte polytope. Faces are the nonempty exposed subsets, the polytope
itself included. -/
theorem card_faces (n d : ℕ) {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    {F | IsExposed ℝ (tuttePolytope n q t) F ∧ F.Nonempty ∧
      finrank ℝ (vectorSpan ℝ F) = d}.ncard =
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      k.choose (2 * j) * (k - j).choose d := by
  classical
  have ha : 1 < 1 + t := by linarith
  have hc : 0 < t * (1 - q) / q := div_pos (mul_pos ht (by linarith)) hq
  rw [tuttePolytope_eq hq, PolyFace.ncard_faces (sl_add q _ _)]
  set A : Finset (List Ltr) :=
    (Finset.range (n + 1)).biUnion fun k => (W k false).filter (fun w => wt w = d) with hA
  have hmem : ∀ w, w ∈ A ↔ w.length ≤ n ∧ acc w false ∧ wt w = d := by
    intro w
    simp only [hA, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_W]
    constructor
    · rintro ⟨k, h1, ⟨h2, h3⟩, h4⟩
      exact ⟨by omega, h3, h4⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨w.length, by omega, ⟨rfl, h2⟩, h3⟩
  have e : {S | (∃ x ∈ PolyFace.poly (Ix n) (sl n q (1 + t) (t * (1 - q) / q)),
      PolyFace.act (Ix n) (sl n q (1 + t) (t * (1 - q) / q)) x = S) ∧
      finrank ℝ (PolyFace.dir (li n (1 + t) (t * (1 - q) / q)) S) = d} =
      code n '' (A : Set (List Ltr)) := by
    ext B
    simp only [mem_setOf_eq, act_iff hq ha hc]
    constructor
    · rintro ⟨⟨w, h1, h2, rfl⟩, h3⟩
      rw [finrank_code (by linarith) hc h1 h2] at h3
      exact ⟨w, (hmem w).2 ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨w, h, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hmem w).1 h
      exact ⟨⟨w, h1, h2, rfl⟩, by rw [finrank_code (by linarith) hc h1 h2, h3]⟩
  have hinj : InjOn (code n) (A : Set (List Ltr)) := by
    intro v hv w hw h
    obtain ⟨h1, h2, -⟩ := (hmem v).1 hv
    obtain ⟨h3, h4, -⟩ := (hmem w).1 hw
    exact code_inj h1 h3 h2 h4 h
  rw [e, hinj.ncard_image, Set.ncard_coe_finset, hA, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ => card_W k d
  · intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    have h3 := (mem_W.1 (Finset.mem_filter.1 h1).1).1
    have h4 := (mem_W.1 (Finset.mem_filter.1 h2).1).1
    exact hne (h3.symm.trans h4)

/-- Exposed faces can be replaced by convex extreme subsets. -/
theorem isExposed_iff_isExtreme (n : ℕ) {q t : ℝ} (hq : 0 < q) {F : Set (Fin n → ℝ)}
    (hF : F.Nonempty) : IsExposed ℝ (tuttePolytope n q t) F ↔
      IsExtreme ℝ (tuttePolytope n q t) F ∧ Convex ℝ F := by
  rw [tuttePolytope_eq hq]
  exact PolyFace.isExposed_iff (sl_add q _ _) hF

/-- Conjecture 12.1 of Konvalinka and Pak, edges. -/
theorem card_edges {n : ℕ} (hn : 1 ≤ n) {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    ({F | IsExposed ℝ (tuttePolytope n q t) F ∧ F.Nonempty ∧
      finrank ℝ (vectorSpan ℝ F) = 1}.ncard : ℝ) = 3 * (n - 1) * 2 ^ ((n : ℤ) - 2) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_faces _ _ hq hq1 ht]
  have h : (4 : ℝ) * (fv (m + 1) 1 : ℕ) = 3 * m * 2 ^ (m + 1) + 4 := by exact_mod_cast fv_one m
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  change ((fv (m + 1) 1 : ℕ) : ℝ) = _
  push_cast
  norm_num
  linarith

/-- Conjecture 12.1 of Konvalinka and Pak, two-dimensional faces. -/
theorem card_two_faces {n : ℕ} (hn : 2 ≤ n) {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    ({F | IsExposed ℝ (tuttePolytope n q t) F ∧ F.Nonempty ∧
      finrank ℝ (vectorSpan ℝ F) = 2}.ncard : ℝ) =
      2 ^ ((n : ℤ) - 5) * (9 * n ^ 2 - 29 * n + 38) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_faces _ _ hq hq1 ht]
  have h : (32 : ℝ) * ((fv (m + 2) 2 : ℕ) + 1) = 2 ^ (m + 2) * (9 * m ^ 2 + 7 * m + 16) := by
    exact_mod_cast fv_two m
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  change ((fv (m + 2) 2 : ℕ) : ℝ) = _
  push_cast
  norm_num
  linear_combination h / 32

end TutteFaces
