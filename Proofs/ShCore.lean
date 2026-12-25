import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.GCongr

/-!
# Doubling modulo a decreasing odd modulus

An in-shuffle of `2 j` cards sends the card at position `c` from the bottom to position
`2 c mod (2 j + 1)` from the bottom.  Two new cards are added below between two sizes.  This file
describes the final position of a card as long as the cards that are added later never wrap.
-/

namespace ShQ

/-- One in-shuffle, on positions counted from the bottom; `M` is the number of cards plus one. -/
def D (M x : ℕ) : ℕ := if M ≤ 2 * x then 2 * x - M else 2 * x

/-- Final position of the card at position `x` when `n` sizes above are still to come; `e i` is the
number of shuffles at the `i`-th size counted from the last one. -/
def F (s : ℕ → ℕ → ℕ) (e : ℕ → ℕ) (M : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => F s e M n ((s (M - 2 * n))^[e n] (x + 2))

/-- The linear description of a final position. -/
def Rep (G X M m p q : ℕ) (T : ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, 1 ≤ x → x < m → ∃ w, w < G ∧ f x + w * M = G * x + 2 * G + 2 * X + T w ∧ 1 ≤ f x ∧ f x < M ∧
    (w % 4 = 2 → 2 + 4 * p ≤ f x) ∧ (w % 8 = 4 → 4 + 4 * p + 8 * q ≤ f x)

/-- The numerical facts on the top part. -/
structure Fac (n G X p q : ℕ) (T : ℕ → ℕ) : Prop where
  n1 : 1 ≤ n
  xn : 2 * n ≤ X + 2
  t0 : T 0 = 0
  todd : ∀ v, 2 * v + 1 < G → T (2 * v + 1) = T (2 * v)
  tle : ∀ w, w < G → T w ≤ w * X
  t2 : 4 ≤ G → T 2 = 4 * p
  t4 : 8 ≤ G → T 4 = 8 * (p + q)
  t6 : 8 ≤ G → T 6 = T 4 + T 2
  t10 : 16 ≤ G → T 10 = T 8 + T 2
  cas : (G = 2 ∧ X + 2 = 2 * n) ∨ (G = 4 ∧ n = p + q ∧ 1 ≤ q ∧ X + 4 = 2 * p + 4 * q) ∨
    (p + q + 1 ≤ n ∧ 2 * p + 4 * q + 8 * n ≤ X + 8 * p + 8 * q + 8 ∧ G ≤ 4 * X ∧
      (G = 8 ∨ (G = 16 ∧ 2 * p + 4 ≤ X) ∨ (32 ≤ G ∧ G % 8 = 0 ∧ G + 8 * p + 16 * q ≤ 4 * X)))

/-- Update of the correction term. -/
def Tn (n G : ℕ) (T : ℕ → ℕ) (w : ℕ) : ℕ := T (w % G) + 2 * n * (G * (w / G))

lemma D_iter {m x e : ℕ} (hm : m % 2 = 1) (hx : 1 ≤ x) (hxm : x < m) (he : e ≤ 2) :
    ∃ k, k < 2 ^ e ∧ (D m)^[e] x + k * m = 2 ^ e * x ∧ 1 ≤ (D m)^[e] x ∧ (D m)^[e] x < m := by
  interval_cases e
  · exact ⟨0, by simp, by simp, hx, hxm⟩
  · simp only [Function.iterate_one, D]
    split_ifs
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega, by omega⟩
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, D]
    split_ifs
    · exact ⟨3, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega, by omega⟩

lemma Fac.two_le {n G X p q : ℕ} {T : ℕ → ℕ} (h : Fac n G X p q T) : 2 ≤ G := by
  rcases h.cas with h | h | ⟨_, _, _, h⟩ <;> omega

lemma Fac.even {n G X p q : ℕ} {T : ℕ → ℕ} (h : Fac n G X p q T) : G % 2 = 0 := by
  rcases h.cas with h | h | ⟨_, _, _, h⟩ <;> omega

lemma Tn_lt {n G w : ℕ} {T : ℕ → ℕ} (h : w < G) : Tn n G T w = T w := by
  simp [Tn, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

lemma Tn_mul_add {n G k w : ℕ} {T : ℕ → ℕ} (h : w < G) :
    Tn n G T (G * k + w) = T w + 2 * n * (G * k) := by
  have : (G * k + w) / G = k := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  simp [Tn, this, Nat.mod_eq_of_lt h]

lemma Tn_odd {n G X p q : ℕ} {T : ℕ → ℕ} (h : Fac n G X p q T) (v : ℕ) :
    Tn n G T (2 * v + 1) = Tn n G T (2 * v) := by
  obtain ⟨g, rfl⟩ : ∃ g, G = 2 * g := ⟨G / 2, by have := h.even; omega⟩
  have hg : 0 < g := by have := h.two_le; omega
  have h0 := Nat.div_add_mod v g
  have h1 := Nat.mod_lt v hg
  have e1 : 2 * v = 2 * g * (v / g) + 2 * (v % g) := by
    calc 2 * v = 2 * (g * (v / g) + v % g) := by rw [h0]
      _ = _ := by ring
  rw [show 2 * v + 1 = 2 * g * (v / g) + (2 * (v % g) + 1) by omega, Tn_mul_add (by omega), e1,
    Tn_mul_add (by omega), h.todd _ (by omega)]

lemma Tn_le {n G X p q : ℕ} {T : ℕ → ℕ} (h : Fac n G X p q T) (w : ℕ) :
    Tn n G T w ≤ w * (X + G) := by
  have hG := h.two_le
  have h1 := Nat.mod_lt w (show 0 < G by omega)
  have h0 := Nat.div_add_mod w G
  have h2 := h.tle _ h1
  have h3 := h.xn
  unfold Tn
  calc T (w % G) + 2 * n * (G * (w / G))
      ≤ (w % G) * X + (X + G) * (G * (w / G)) :=
        Nat.add_le_add h2 (Nat.mul_le_mul_right _ (by omega))
    _ ≤ (w % G) * (X + G) + (X + G) * (G * (w / G)) := by gcongr; omega
    _ = (G * (w / G) + w % G) * (X + G) := by ring
    _ = _ := by rw [h0]

lemma rep_step {n G X p q e : ℕ} {T : ℕ → ℕ} (h : Fac n G X p q T) (he : e ≤ 2) {M : ℕ}
    {f : ℕ → ℕ} (hM : M % 2 = 1) (hn : 2 * n + 2 < M) (hf : Rep G X M (M - 2 * n) p q T f)
    {x : ℕ} (hx : 1 ≤ x) (hxm : x < M - 2 * (n + 1)) :
    ∃ k w y, k < 2 ^ e ∧ w < G ∧ y + k * (M - 2 * n) = 2 ^ e * (x + 2) ∧ 1 ≤ y ∧
      y = (D (M - 2 * n))^[e] (x + 2) ∧ f y + w * M = G * y + 2 * G + 2 * X + T w ∧
      f y + (G * k + w) * M = 2 ^ e * G * x + 2 * (2 ^ e * G) + 2 * (X + G) +
        Tn n G T (G * k + w) ∧ 1 ≤ f y ∧ f y < M ∧
      (w % 4 = 2 → 2 + 4 * p ≤ f y) ∧ (w % 8 = 4 → 4 + 4 * p + 8 * q ≤ f y) := by
  obtain ⟨k, hk, h1, h2, h3⟩ :=
    D_iter (m := M - 2 * n) (x := x + 2) (by omega) (by omega) (by omega) he
  obtain ⟨w, hw, h4, h5, h6, h7, h8⟩ := hf _ h2 h3
  refine ⟨k, w, _, hk, hw, h1, h2, rfl, h4, ?_, h5, h6, h7, h8⟩
  rw [Tn_mul_add hw]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 * n := ⟨M - 2 * n, by omega⟩
  rw [Nat.add_sub_cancel] at h1 h4 ⊢
  generalize (D m)^[e] (x + 2) = y at *
  generalize 2 ^ e = E at *
  zify at *
  linear_combination h4 + (G : ℤ) * h1

lemma fac_step {n G X p q e : ℕ} {T : ℕ → ℕ} (h : Fac n G X p q T) (he : e ≤ 2) :
    ∃ p' q', Fac (n + 1) (2 ^ e * G) (X + G) p' q' (Tn n G T) ∧
      ∀ M f, M % 2 = 1 → 2 * n + 2 < M → Rep G X M (M - 2 * n) p q T f →
        Rep (2 ^ e * G) (X + G) M (M - 2 * (n + 1)) p' q' (Tn n G T)
          (fun x => f ((D (M - 2 * n))^[e] (x + 2))) := by
  have hn1 := h.n1
  have hxn := h.xn
  have hG2 := h.two_le
  have t00 : Tn n G T 0 = 0 := by rw [Tn_lt (by omega), h.t0]
  have hwlt : ∀ k w, k < 2 ^ e → w < G → G * k + w < 2 ^ e * G := by
    intro k w hk hw
    calc G * k + w < G * k + G := by omega
      _ = G * (k + 1) := by ring
      _ ≤ G * 2 ^ e := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have base : ∀ p' q', (4 ≤ 2 ^ e * G → Tn n G T 2 = 4 * p') →
      (8 ≤ 2 ^ e * G → Tn n G T 4 = 8 * (p' + q')) →
      (8 ≤ 2 ^ e * G → Tn n G T 6 = Tn n G T 4 + Tn n G T 2) →
      (16 ≤ 2 ^ e * G → Tn n G T 10 = Tn n G T 8 + Tn n G T 2) → _ →
      Fac (n + 1) (2 ^ e * G) (X + G) p' q' (Tn n G T) := fun p' q' a b c c' d =>
    ⟨by omega, by omega, t00, fun v _ => Tn_odd h v, fun w _ => Tn_le h w, a, b, c, c', d⟩
  have rep : ∀ p' q', (∀ (M : ℕ) (f : ℕ → ℕ) (x k w y : ℕ), M % 2 = 1 → y + k * (M - 2 * n) = 2 ^ e * (x + 2) → 1 ≤ y →
      k < 2 ^ e → w < G →
      f y + w * M = G * y + 2 * G + 2 * X + T w → (w % 4 = 2 → 2 + 4 * p ≤ f y) →
      (w % 8 = 4 → 4 + 4 * p + 8 * q ≤ f y) →
      ((G * k + w) % 4 = 2 → 2 + 4 * p' ≤ f y) ∧
      ((G * k + w) % 8 = 4 → 4 + 4 * p' + 8 * q' ≤ f y)) →
      ∀ M f, M % 2 = 1 → 2 * n + 2 < M → Rep G X M (M - 2 * n) p q T f →
        Rep (2 ^ e * G) (X + G) M (M - 2 * (n + 1)) p' q' (Tn n G T)
          (fun x => f ((D (M - 2 * n))^[e] (x + 2))) := by
    intro p' q' H M f hM hn hf x hx hxm
    obtain ⟨k, w, y, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
      rep_step h he hM hn hf hx hxm
    obtain ⟨c1, c2⟩ := H M f x k w y hM a3 a4 a1 a2 a6 a10 a11
    dsimp only
    rw [← a5]
    exact ⟨G * k + w, hwlt k w a1 a2, a7, a8, a9, c1, c2⟩
  rcases h.cas with ⟨rfl, hX⟩ | ⟨rfl, hn, hq, hX⟩ | ⟨c1, c2, c3, c4⟩
  · have T0 := h.t0
    have T1 := h.todd 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at T1
    have e2 : Tn n 2 T 2 = 4 * n := by simp [Tn, T0]; ring
    have e4 : Tn n 2 T 4 = 8 * n := by simp [Tn, T0]; ring
    have e6 : Tn n 2 T 6 = 12 * n := by simp [Tn, T0]; ring
    interval_cases e
    · refine ⟨n + 1, 0, base _ _ (by omega) (by omega) (by omega) (by omega) (by left; omega), rep _ _ ?_⟩
      intro M f x k w y hM h1 h2 h3 h4 h5 h6 h7
      have : k = 0 := by omega
      subst this
      omega
    · refine ⟨n, 1, base _ _ (by omega) (by omega) (by omega) (by omega) (by right; left; omega), rep _ _ ?_⟩
      intro M f x k w y hM h1 h2 h3 h4 h5 h6 h7
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · constructor
        · intro h8
          have : w = 0 := by omega
          subst this
          omega
        · omega
    · refine ⟨n, 0, base _ _ (by omega) (by omega) (by omega) (by omega) (by right; right; omega), rep _ _ ?_⟩
      intro M f x k w y hM h1 h2 h3 h4 h5 h6 h7
      have : k < 4 := by omega
      constructor
      · intro h8
        have : w = 0 := by omega
        subst this
        omega
      · intro h8
        have h9 : w = 0 := by omega
        have h10 : k = 2 := by omega
        subst h9 h10
        omega
  · have T0 := h.t0
    have T2 := h.t2 (by omega)
    have e2 : Tn n 4 T 2 = 4 * p := by simp [Tn, T2]
    have e4 : Tn n 4 T 4 = 8 * n := by simp [Tn, T0]; ring
    have e6 : Tn n 4 T 6 = 4 * p + 8 * n := by simp [Tn, T2]; ring
    have e8 : Tn n 4 T 8 = 16 * n := by simp [Tn, T0]; ring
    have e10 : Tn n 4 T 10 = 4 * p + 16 * n := by simp [Tn, T2]; ring
    interval_cases e
    · refine ⟨p, q + 1, base _ _ (by omega) (by omega) (by omega) (by omega) (by right; left; omega),
        rep _ _ ?_⟩
      intro M f x k w y hM h1 h2 h3 h4 h5 h6 h7
      have : k = 0 := by omega
      subst this
      omega
    all_goals
      refine ⟨p, q, base _ _ (by omega) (by omega) (by omega) (by omega) (by right; right; omega), rep _ _ ?_⟩
      intro M f x k w y hM h1 h2 h3 h4 h5 h6 h7
      constructor
      · intro h8
        exact h6 (by omega)
      · intro h8
        have : w = 0 := by omega
        subst this
        omega
  · have T0 := h.t0
    have hG8 : 8 ≤ G := by omega
    have hd : G % 8 = 0 := by omega
    have e2 : Tn n G T 2 = 4 * p := by rw [Tn_lt (by omega), h.t2 (by omega)]
    have e4 : Tn n G T 4 = 8 * (p + q) := by rw [Tn_lt (by omega), h.t4 (by omega)]
    have e6 : Tn n G T 6 = 8 * (p + q) + 4 * p := by
      rw [Tn_lt (by omega), h.t6 (by omega), h.t4 (by omega), h.t2 (by omega)]
    have e10 : 16 ≤ 2 ^ e * G → Tn n G T 10 = Tn n G T 8 + Tn n G T 2 := by
      intro _
      by_cases h16 : 16 ≤ G
      · rw [Tn_lt (by omega), Tn_lt (by omega), Tn_lt (by omega), h.t10 h16]
      · have : G = 8 := by omega
        subst this
        simp [Tn, T0]; ring
    refine ⟨p, q, base _ _ (by omega) (by omega) (by omega) e10 ?_, rep _ _ ?_⟩
    · right; right
      interval_cases e <;> omega
    · intro M f x k w y hM h1 h2 h3 h4 h5 h6 h7
      obtain ⟨g, rfl⟩ : ∃ g, G = 8 * g := ⟨G / 8, by omega⟩
      rw [Nat.mul_assoc]
      generalize g * k = t
      constructor
      · intro h8
        exact h6 (by omega)
      · intro h8
        exact h7 (by omega)

lemma fac_one {e : ℕ} (he : e = 1 ∨ e = 2) :
    ∃ p q, Fac 1 (2 ^ e) 0 p q (fun _ => 0) ∧ ∀ M, M % 2 = 1 → 3 ≤ M →
      Rep (2 ^ e) 0 M (M - 2) p q (fun _ => 0) (fun x => (D M)^[e] (x + 2)) := by
  rcases he with rfl | rfl
  · refine ⟨0, 0, ⟨by simp, by simp, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    intro M hM h3 x hx hxm
    obtain ⟨k, hk, h1, h2, h4⟩ := D_iter (e := 1) hM (show 1 ≤ x + 2 by omega) (by omega) (by simp)
    refine ⟨k, hk, by dsimp only; omega, h2, h4, by omega, by omega⟩
  · refine ⟨0, 1, ⟨by simp, by simp, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    intro M hM h3 x hx hxm
    obtain ⟨k, hk, h1, h2, h4⟩ := D_iter (e := 2) hM (show 1 ≤ x + 2 by omega) (by omega) (by simp)
    refine ⟨k, hk, by dsimp only; omega, h2, h4, ?_, by omega⟩
    intro hk2
    have : k = 2 := by omega
    subst this
    dsimp only
    omega

end ShQ
