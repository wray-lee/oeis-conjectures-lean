import Proofs.ShFirst

/-!
# The two sizes below the first wrap
-/

namespace ShQ

/-- The situation left open by the comparison at the first size with a wrap. -/
structure Sit (n G X p q M : ℕ) (T f g : ℕ → ℕ) : Prop where
  h : Fac n G X p q T
  odd : M % 2 = 1
  lo : 2 * G + 2 * X < M
  hi : 2 * M + 2 ≤ 6 * G + 2 * X
  m7 : 7 ≤ M - 2 * n
  hf : Rep G X M (M - 2 * n) p q T f
  hg : Rep G X (M + 2 * G) (M + 2 * G - 2 * n) p q T g

lemma pow_le_four {d : ℕ} (hd : d ≤ 2) : 1 ≤ 2 ^ d ∧ 2 ^ d ≤ 4 := by interval_cases d <;> simp

lemma second_four {n X p q M d e : ℕ} {T f g : ℕ → ℕ} (S : Sit n 4 X p q M T f g)
    (hd : d ≤ 2) (he : e ≤ 2)
    (e1 : f ((D (M - 2 * n))^[1] (2 ^ d * 1 + 2)) = g ((D (M + 2 * 4 - 2 * n))^[2] (2 ^ e * 1 + 2)))
    (e2 : d = 0 → e = 0 →
      f ((D (M - 2 * n))^[1] (2 ^ d * 2 + 2)) = g ((D (M + 2 * 4 - 2 * n))^[2] (2 ^ e * 2 + 2))) :
    False := by
  obtain ⟨h, hM, h1, h2, h3, hf, hg⟩ := S
  have hn := h.n1
  have hX : n = p + q ∧ 1 ≤ q ∧ X + 4 = 2 * p + 4 * q := by rcases h.cas with h | h | h <;> omega
  obtain ⟨hX1, hX2, hX3⟩ := hX
  have T0 := h.t0
  have T1 := h.todd 0 (by omega)
  have T2 := h.t2 (by omega)
  have T3 := h.todd 1 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd] at T1 T3
  have dl := pow_le_four hd
  have el := pow_le_four he
  have key : ∀ x y, 1 ≤ x → 1 ≤ y → x < 7 → y < 15 →
      f ((D (M - 2 * n))^[1] x) = g ((D (M + 2 * 4 - 2 * n))^[2] y) →
      ∃ V k l w v, k < 2 ∧ l < 4 ∧ w < 4 ∧ v < 4 ∧ 1 ≤ V ∧ V < M ∧
        V + w * M = 4 * (2 * x - k * (M - 2 * n)) + 2 * 4 + 2 * X + T w ∧ k * (M - 2 * n) < 2 * x ∧
        V + v * (M + 2 * 4) = 4 * (4 * y - l * (M + 2 * 4 - 2 * n)) + 2 * 4 + 2 * X + T v ∧
        l * (M + 2 * 4 - 2 * n) < 4 * y ∧ (w = 2 → 2 + 4 * p ≤ V) ∧ (v = 2 → 2 + 4 * p ≤ V) := by
    intro x y hx hy hx7 hy7 hxy
    obtain ⟨k, k1, k2, k3, k4⟩ :=
      D_iter (m := M - 2 * n) (x := x) (e := 1) (by omega) hx (by omega) (by omega)
    obtain ⟨l, l1, l2, l3, l4⟩ :=
      D_iter (m := M + 2 * 4 - 2 * n) (x := y) (e := 2) (by omega) hy (by omega) (by omega)
    obtain ⟨w, w1, w2, w3, w4, w5, -⟩ := hf _ k3 k4
    obtain ⟨v, v1, v2, v3, v4, v5, -⟩ := hg _ l3 l4
    rw [← hxy] at v2 v3 v4 v5
    refine ⟨_, k, l, w, v, by omega, by omega, w1, v1, w3, w4, ?_, by omega, ?_, by omega,
      fun a => w5 (by omega), fun a => v5 (by omega)⟩
    · rw [w2]; congr 4; omega
    · rw [v2]; congr 4; omega
  obtain ⟨V, k, l, w, v, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
    key _ _ (by omega) (by omega) (by omega) (by omega) e1
  have hXs : X = 0 ∧ p = 0 ∧ q = 1 ∨ X = 2 ∧ p = 1 ∧ q = 1 := by omega
  have e2' := fun a b => key _ _ (by omega) (by omega)
    (by rw [a]; norm_num) (by rw [b]; norm_num) (e2 a b)
  clear key hf hg h e1 e2
  rcases hXs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hM' : M = 9 ∨ M = 11 := by omega
    subst hX1
    rcases hM' with rfl | rfl <;> interval_cases d <;> interval_cases e <;>
      simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at * <;>
      interval_cases k <;> interval_cases l <;> try omega
    all_goals interval_cases w <;> interval_cases v <;> try omega
    all_goals
      obtain ⟨V', k', l', w', v', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
        e2' trivial trivial
      interval_cases k' <;> interval_cases l' <;> try omega
    all_goals interval_cases w' <;> interval_cases v' <;> omega
  · have hM' : M = 13 := by omega
    subst hX1 hM'
    interval_cases d <;> interval_cases e <;>
      simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at * <;>
      interval_cases k <;> interval_cases l <;> try omega
    all_goals interval_cases w <;> interval_cases v <;> try omega
    all_goals
      obtain ⟨V', k', l', w', v', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
        e2' trivial trivial
      interval_cases k' <;> interval_cases l' <;> try omega
    all_goals interval_cases w' <;> interval_cases v' <;> omega

/-- Numerical facts for `8 ≤ G`. -/
structure Num (G X p q M : ℕ) (T : ℕ → ℕ) : Prop where
  xb : 2 * p + 4 * q ≤ X
  gx : G ≤ 4 * X
  lo : 2 * G + 2 * X < M
  hi : 2 * M + 2 ≤ 6 * G + 2 * X
  odd : M % 2 = 1
  cas : G = 8 ∨ (G = 16 ∧ 2 * p + 4 ≤ X) ∨ (32 ≤ G ∧ G % 8 = 0 ∧ G + 8 * p + 16 * q ≤ 4 * X)
  t0 : T 0 = 0
  t1 : T 1 = 0
  t2 : T 2 = 4 * p
  t3 : T 3 = 4 * p
  t4 : T 4 = 8 * p + 8 * q
  t5 : T 5 = 8 * p + 8 * q
  t6 : T 6 = 12 * p + 8 * q
  t7 : T 7 = 12 * p + 8 * q
  t9 : 16 ≤ G → T 9 = T 8
  t10 : 16 ≤ G → T 10 = T 8 + 4 * p
  t11 : 16 ≤ G → T 11 = T 8 + 4 * p

/-- Two final positions, of starting positions `x` and `y`, agree and are equal to `V`. -/
structure Eqn (G X p q M : ℕ) (T : ℕ → ℕ) (x y V w v : ℕ) : Prop where
  a1 : w ≤ (x + 1) / 2
  a2 : v ≤ (y + 1) / 2
  a3 : w < G
  a4 : v < G
  a5 : 1 ≤ V
  a6 : V < M
  a7 : V + w * M = G * x + 2 * G + 2 * X + T w
  a8 : V + v * (M + 2 * G) = G * y + 2 * G + 2 * X + T v
  a9 : T w ≤ w * X
  a10 : T v ≤ v * X
  a11 : w % 4 = 2 → 2 + 4 * p ≤ V
  a12 : v % 4 = 2 → 2 + 4 * p ≤ V
  a13 : w % 8 = 4 → 4 + 4 * p + 8 * q ≤ V
  a14 : v % 8 = 4 → 4 + 4 * p + 8 * q ≤ V

lemma Sit.num {n G X p q M : ℕ} {T f g : ℕ → ℕ} (S : Sit n G X p q M T f g) (hG : 8 ≤ G) :
    Num G X p q M T := by
  have h := S.h
  have hn := h.n1
  have hcas : 2 * p + 4 * q ≤ X ∧ G ≤ 4 * X ∧
      (G = 8 ∨ (G = 16 ∧ 2 * p + 4 ≤ X) ∨ (32 ≤ G ∧ G % 8 = 0 ∧ G + 8 * p + 16 * q ≤ 4 * X)) := by
    rcases h.cas with h | h | h <;> omega
  have T0 := h.t0
  have T1 := h.todd 0 (by omega)
  have T2 := h.t2 (by omega)
  have T3 := h.todd 1 (by omega)
  have T4 := h.t4 (by omega)
  have T5 := h.todd 2 (by omega)
  have T6 := h.t6 (by omega)
  have T7 := h.todd 3 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul] at T1 T3 T5 T7
  exact ⟨hcas.1, hcas.2.1, S.lo, S.hi, S.odd, hcas.2.2, T0, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, fun h16 => h.todd 4 (by omega),
    fun h16 => by rw [h.t10 h16, T2], fun h16 => by rw [h.todd 5 (by omega), h.t10 h16, T2]⟩

lemma Sit.eqn {n G X p q M : ℕ} {T f g : ℕ → ℕ} (S : Sit n G X p q M T f g) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x < M - 2 * n) (hy' : y < M + 2 * G - 2 * n)
    (hxy : f x = g y) : ∃ V w v, Eqn G X p q M T x y V w v := by
  obtain ⟨w, a1, a2, a3, a4, a5, a6, a7, a8⟩ := S.hf.small S.h S.lo hx hx'
  obtain ⟨v, b1, b2, b3, b4, b5, b6, b7, b8⟩ := S.hg.small S.h (by have := S.lo; omega) hy hy'
  rw [← hxy] at b3 b5 b7 b8
  exact ⟨_, w, v, a1, b1, a2, b2, a5, a6, a3, b3, a4, b4, a7, b7, a8, b8⟩

set_option maxHeartbeats 4000000 in
lemma eq_6_12 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 6 12 V w v) : w = 3 ∧ v = 3 := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> first | exact ⟨rfl, rfl⟩ | (exfalso; omega)

set_option maxHeartbeats 4000000 in
lemma eq_6_16 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 6 16 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_6_24 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 6 24 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_8_12 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 8 12 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_8_16 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 8 16 V w v) : w = 4 ∧ v = 4 := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> first | exact ⟨rfl, rfl⟩ | (exfalso; omega)

set_option maxHeartbeats 4000000 in
lemma eq_8_24 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 8 24 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_12_12 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 12 12 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_12_16 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 12 16 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_12_24 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (E : Eqn G X p q M T 12 24 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_10_20 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 10 20 V w v) : w = 5 ∧ v = 5 := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> first | exact ⟨rfl, rfl⟩ | (exfalso; omega)

set_option maxHeartbeats 4000000 in
lemma eq_10_24 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 10 24 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_10_32 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 10 32 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_12_20 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 12 20 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_12_32 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 12 32 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_16_20 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 16 20 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_16_24 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 16 24 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

set_option maxHeartbeats 4000000 in
lemma eq_16_32 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 16 32 V w v) : w = 8 ∧ v = 8 := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> first | exact ⟨rfl, rfl⟩ | (exfalso; omega)

set_option maxHeartbeats 4000000 in
lemma eq_24_48 {G X p q M V w v : ℕ} {T : ℕ → ℕ} (N : Num G X p q M T)
    (hG : 16 ≤ G)
    (h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p)
    (h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q)
    (E : Eqn G X p q M T 24 48 V w v) : False := by
  obtain ⟨xb, gx, lo, hi, odd, cas, t0, t1, t2, t3, t4, t5, t6, t7, t9, t10, t11⟩ := N
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := E
  simp only [Nat.reduceAdd, Nat.reduceDiv] at a1 a2
  rcases cas with rfl | ⟨rfl, c⟩ | ⟨c, c', c''⟩
  all_goals interval_cases w <;> try omega
  all_goals interval_cases v <;> omega

end ShQ
