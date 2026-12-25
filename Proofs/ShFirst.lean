import Proofs.ShCore

/-!
# The first size at which a card wraps
-/

namespace ShQ

lemma w_bound {G X M x w t v : ℕ} (h1 : 2 * G + 2 * X < M) (h2 : v + w * M = G * x + 2 * G + 2 * X + t)
    (h3 : 1 ≤ v) (h4 : t ≤ w * X) (hG : 1 ≤ G) (hx : 1 ≤ x) : 2 * w ≤ x + 1 := by
  by_contra hw
  have h5 : w * (2 * G + 2 * X + 1) ≤ w * M := Nat.mul_le_mul_left _ h1
  obtain ⟨u, hu⟩ : ∃ u, 2 * w = x + 2 + u := ⟨2 * w - (x + 2), by omega⟩
  have h6 : G * x + 2 * G + G * u = 2 * (w * G) := by
    calc G * x + 2 * G + G * u = G * (x + 2 + u) := by ring
      _ = _ := by rw [← hu]; ring
  have h7 : w * (2 * G + 2 * X + 1) = 2 * (w * G) + 2 * (w * X) + w := by ring
  have h8 : 2 * X ≤ w * X := Nat.mul_le_mul_right _ (by omega)
  omega

/-- What a representation says for one small starting position. -/
lemma Rep.small {n G X p q M m x : ℕ} {T f : ℕ → ℕ} (h : Fac n G X p q T) (hf : Rep G X M m p q T f)
    (h1 : 2 * G + 2 * X < M) (hx : 1 ≤ x) (hxm : x < m) :
    ∃ w, w ≤ (x + 1) / 2 ∧ w < G ∧ f x + w * M = G * x + 2 * G + 2 * X + T w ∧ T w ≤ w * X ∧
      1 ≤ f x ∧ f x < M ∧ (w % 4 = 2 → 2 + 4 * p ≤ f x) ∧ (w % 8 = 4 → 4 + 4 * p + 8 * q ≤ f x) := by
  obtain ⟨w, a1, a2, a3, a4, a5, a6⟩ := hf x hx hxm
  have := h.two_le
  exact ⟨w, by have := w_bound h1 a2 a3 (h.tle w a1) (by omega) hx; omega, a1, a2, h.tle w a1, a3, a4, a5, a6⟩

/-- Conclusion of the comparison at the first size where the two shuffles may differ. -/
def Concl (n G X M r d e : ℕ) : Prop :=
  (d = e ∧ 2 ^ (d + 1) * G + 2 * G + 2 * X < M) ∨
    (d = 1 ∧ e = 2 ∧ r = G ∧ 4 ≤ G ∧ 2 * M + 2 ≤ 6 * G + 2 * X ∧ 7 ≤ M - 2 * n)

lemma first_two {n X p q M r d e : ℕ} {T f g : ℕ → ℕ} (h : Fac n 2 X p q T) (hM : M % 2 = 1)
    (h1 : 2 * 2 + 2 * X < M) (hr : 1 ≤ r) (hd : d ≤ 2) (he : e ≤ 2)
    (hf : Rep 2 X M (M - 2 * n) p q T f) (hg : Rep 2 X (M + 2 * r) (M + 2 * r - 2 * n) p q T g)
    (e1 : f ((D (M - 2 * n))^[d] 1) = g ((D (M + 2 * r - 2 * n))^[e] 1))
    (e2 : f ((D (M - 2 * n))^[d] 2) = g ((D (M + 2 * r - 2 * n))^[e] 2)) :
    Concl n 2 X M r d e := by
  have hn := h.n1
  have hX : X + 2 = 2 * n := by rcases h.cas with h | h | h <;> omega
  have T0 := h.t0
  have T1 := h.todd 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at T1
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := D_iter (m := M - 2 * n) (x := 1) (by omega) (by omega) (by omega) hd
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := D_iter (m := M - 2 * n) (x := 2) (by omega) (by omega) (by omega) hd
  obtain ⟨a', ha', ha1', ha2', ha3'⟩ :=
    D_iter (m := M + 2 * r - 2 * n) (x := 1) (by omega) (by omega) (by omega) he
  obtain ⟨b', hb', hb1', hb2', hb3'⟩ :=
    D_iter (m := M + 2 * r - 2 * n) (x := 2) (by omega) (by omega) (by omega) he
  obtain ⟨w1, u1, v1, z1, z1', -⟩ := hf _ ha2 ha3
  obtain ⟨w2, u2, v2, z2, z2', -⟩ := hf _ hb2 hb3
  obtain ⟨w3, u3, v3, z3, z3', -⟩ := hg _ ha2' ha3'
  obtain ⟨w4, u4, v4, z4, z4', -⟩ := hg _ hb2' hb3'
  rw [← e1] at v3 z3 z3'
  rw [← e2] at v4 z4 z4'
  generalize f ((D (M - 2 * n))^[d] 1) = V1 at *
  generalize f ((D (M - 2 * n))^[d] 2) = V2 at *
  generalize (D (M - 2 * n))^[d] 1 = y1 at *
  generalize (D (M - 2 * n))^[d] 2 = y2 at *
  generalize (D (M + 2 * r - 2 * n))^[e] 1 = y3 at *
  generalize (D (M + 2 * r - 2 * n))^[e] 2 = y4 at *
  unfold Concl
  have tt : ∀ w, w < 2 → T w = 0 := by
    intro w hw
    have : w = 0 ∨ w = 1 := by omega
    rcases this with rfl | rfl <;> omega
  rw [tt _ u1] at v1
  rw [tt _ u2] at v2
  rw [tt _ u3] at v3
  rw [tt _ u4] at v4
  interval_cases d <;> interval_cases e <;> simp only [Nat.reducePow, Nat.reduceAdd] at * <;>
    interval_cases a <;> interval_cases a' <;> interval_cases w1 <;> interval_cases w3 <;>
    first
      | omega
      | (interval_cases b <;> interval_cases b' <;> interval_cases w2 <;> interval_cases w4 <;>
        first | omega | (simp only [true_and]; omega))

lemma first_four {n X p q M r d e : ℕ} {T f g : ℕ → ℕ} (h : Fac n 4 X p q T) (hM : M % 2 = 1)
    (h1 : 2 * 4 + 2 * X < M) (hr : 1 ≤ r) (hd : d ≤ 2) (he : e ≤ 2)
    (hf : Rep 4 X M (M - 2 * n) p q T f) (hg : Rep 4 X (M + 2 * r) (M + 2 * r - 2 * n) p q T g)
    (e1 : f ((D (M - 2 * n))^[d] 1) = g ((D (M + 2 * r - 2 * n))^[e] 1))
    (e2 : f ((D (M - 2 * n))^[d] 2) = g ((D (M + 2 * r - 2 * n))^[e] 2)) :
    Concl n 4 X M r d e := by
  have hn := h.n1
  have hX : n = p + q ∧ 1 ≤ q ∧ X + 4 = 2 * p + 4 * q := by rcases h.cas with h | h | h <;> omega
  obtain ⟨hX1, hX2, hX3⟩ := hX
  have T0 := h.t0
  have T1 := h.todd 0 (by omega)
  have T2 := h.t2 (by omega)
  have T3 := h.todd 1 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd] at T1 T3
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := D_iter (m := M - 2 * n) (x := 1) (by omega) (by omega) (by omega) hd
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := D_iter (m := M - 2 * n) (x := 2) (by omega) (by omega) (by omega) hd
  obtain ⟨a', ha', ha1', ha2', ha3'⟩ :=
    D_iter (m := M + 2 * r - 2 * n) (x := 1) (by omega) (by omega) (by omega) he
  obtain ⟨b', hb', hb1', hb2', hb3'⟩ :=
    D_iter (m := M + 2 * r - 2 * n) (x := 2) (by omega) (by omega) (by omega) he
  have a0 : a = 0 := by interval_cases d <;> interval_cases a <;> omega
  have a0' : a' = 0 := by interval_cases e <;> interval_cases a' <;> omega
  have b0' : b' = 0 := by interval_cases e <;> interval_cases b' <;> omega
  subst a0 a0' b0'
  obtain ⟨w1, u1, v1, z1, z1', l1, -⟩ := hf _ ha2 ha3
  obtain ⟨w2, u2, v2, z2, z2', l2, -⟩ := hf _ hb2 hb3
  obtain ⟨w3, u3, v3, z3, z3', l3, -⟩ := hg _ ha2' ha3'
  obtain ⟨w4, u4, v4, z4, z4', l4, -⟩ := hg _ hb2' hb3'
  rw [← e1] at v3 z3 z3' l3
  rw [← e2] at v4 z4 z4' l4
  generalize f ((D (M - 2 * n))^[d] 1) = V1 at *
  generalize f ((D (M - 2 * n))^[d] 2) = V2 at *
  generalize (D (M - 2 * n))^[d] 1 = y1 at *
  generalize (D (M - 2 * n))^[d] 2 = y2 at *
  generalize (D (M + 2 * r - 2 * n))^[e] 1 = y3 at *
  generalize (D (M + 2 * r - 2 * n))^[e] 2 = y4 at *
  unfold Concl
  clear hf hg h
  interval_cases d <;> interval_cases e <;> simp only [Nat.reducePow, Nat.reduceAdd] at * <;>
    interval_cases w1 <;> interval_cases w3 <;>
    first
      | omega
      | (interval_cases b <;> interval_cases w2 <;> interval_cases w4 <;>
        first | omega | (simp only [true_and]; omega))

lemma pow_apply {m x e : ℕ} (hx : 2 ^ e * x < m) (he : e ≤ 2) : (D m)^[e] x = 2 ^ e * x := by
  interval_cases e
  · simp
  · simp only [Function.iterate_one, D, Nat.reducePow] at *
    split_ifs <;> omega
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, D,
      Nat.reducePow] at *
    split_ifs <;> omega

lemma first_big {n G X p q M r d e : ℕ} {T f g : ℕ → ℕ} (h : Fac n G X p q T) (hG : 8 ≤ G)
    (hM : M % 2 = 1) (h1 : 2 * G + 2 * X < M) (hr : 1 ≤ r) (hd : d ≤ 2) (he : e ≤ 2)
    (hf : Rep G X M (M - 2 * n) p q T f) (hg : Rep G X (M + 2 * r) (M + 2 * r - 2 * n) p q T g)
    (e1 : f ((D (M - 2 * n))^[d] 1) = g ((D (M + 2 * r - 2 * n))^[e] 1))
    (e2 : f ((D (M - 2 * n))^[d] 2) = g ((D (M + 2 * r - 2 * n))^[e] 2)) :
    Concl n G X M r d e := by
  have hn := h.n1
  have hxn := h.xn
  have hX : p + q + 1 ≤ n ∧ 2 * p + 4 * q + 8 * n ≤ X + 8 * p + 8 * q + 8 ∧ G % 2 = 0 := by
    rcases h.cas with h | h | h <;> omega
  obtain ⟨hX1, hX2, hX3⟩ := hX
  have T0 := h.t0
  have T1 := h.todd 0 (by omega)
  have T2 := h.t2 (by omega)
  have T3 := h.todd 1 (by omega)
  have T4 := h.t4 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd] at T1 T3
  have dl : 2 ^ d ≤ 4 := by interval_cases d <;> simp
  have el : 2 ^ e ≤ 4 := by interval_cases e <;> simp
  rw [pow_apply (by omega) hd, pow_apply (by omega) he] at e1 e2
  obtain ⟨w1, u1, -, v1, -, z1, z1', l1, k1⟩ := hf.small h h1 (x := 2 ^ d * 1) (by simp [Nat.one_le_two_pow]) (by omega)
  obtain ⟨w2, u2, -, v2, -, z2, z2', l2, k2⟩ := hf.small h h1 (x := 2 ^ d * 2) (by have := Nat.one_le_two_pow (n := d); have := Nat.one_le_two_pow (n := e); omega) (by omega)
  obtain ⟨w3, u3, -, v3, -, z3, z3', l3, k3⟩ :=
    hg.small h (by omega) (x := 2 ^ e * 1) (by simp [Nat.one_le_two_pow]) (by omega)
  obtain ⟨w4, u4, -, v4, -, z4, z4', l4, k4⟩ :=
    hg.small h (by omega) (x := 2 ^ e * 2) (by have := Nat.one_le_two_pow (n := d); have := Nat.one_le_two_pow (n := e); omega) (by omega)
  rw [← e1] at v3 z3 z3' l3 k3
  rw [← e2] at v4 z4 z4' l4 k4
  generalize f (2 ^ d * 1) = V1 at *
  generalize f (2 ^ d * 2) = V2 at *
  unfold Concl
  clear hf hg h
  interval_cases d <;> interval_cases e <;>
    simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at * <;>
    interval_cases w1 <;> interval_cases w3 <;>
    first
      | omega
      | (interval_cases w2 <;> interval_cases w4 <;>
        first | omega | (simp only [true_and]; omega))

end ShQ
