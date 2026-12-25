import Proofs.ShLate

/-!
# In-shuffles of two different sizes never agree
-/

namespace ShQ

lemma Sit.false {n G X p q M : ℕ} {T f g : ℕ → ℕ} (S : Sit n G X p q M T f g) {d e d' e' : ℕ}
    (hd : d ≤ 2) (he : e ≤ 2) (hd' : d' ≤ 2) (he' : e' ≤ 2)
    (A : ∀ c, 1 ≤ c → c ≤ 2 → f ((D (M - 2 * n))^[1] ((D (M - 2 * (n + 1)))^[d] c + 2)) =
      g ((D (M + 2 * G - 2 * n))^[2] ((D (M + 2 * G - 2 * (n + 1)))^[e] c + 2)))
    (B : ∀ c, 1 ≤ c → c ≤ 2 → f ((D (M - 2 * n))^[1] ((D (M - 2 * (n + 1)))^[d]
        ((D (M - 2 * (n + 2)))^[d'] c + 2) + 2)) =
      g ((D (M + 2 * G - 2 * n))^[2] ((D (M + 2 * G - 2 * (n + 1)))^[e]
        ((D (M + 2 * G - 2 * (n + 2)))^[e'] c + 2) + 2))) : False := by
  have m7 := S.m7
  have dl := pow_le_four hd
  have el := pow_le_four he
  have dl' := pow_le_four hd'
  have el' := pow_le_four he'
  have hG2 := S.h.two_le
  have hn := S.h.n1
  have hxn := S.h.xn
  by_cases hG : G < 8
  · have : G = 4 := by
      rcases S.h.cas with h | h | h
      · have := S.hi
        have := S.lo
        have := S.odd
        obtain ⟨h1, h2⟩ := h
        omega
      · exact h.1
      · omega
    subst this
    refine second_four S hd he ?_ ?_
    · have := A 1 le_rfl (by omega)
      rwa [pow_apply (by omega) hd, pow_apply (by omega) he] at this
    · rintro rfl rfl
      have := A 2 (by omega) le_rfl
      rwa [pow_apply (by omega) hd, pow_apply (by omega) he] at this
  · have hG8 : 8 ≤ G := by omega
    have N := S.num hG8
    have lo := S.lo
    have gx := N.gx
    have A' : ∀ c, 1 ≤ c → c ≤ 2 → 2 * (2 ^ d * c + 2) < M - 2 * n →
        4 * (2 ^ e * c + 2) < M + 2 * G - 2 * n →
        f (2 * (2 ^ d * c + 2)) = g (4 * (2 ^ e * c + 2)) := by
      intro c h1 h2 h3 h4
      have := A c h1 h2
      have hc : c = 1 ∨ c = 2 := by omega
      rcases hc with rfl | rfl <;>
      · rw [pow_apply (by omega) hd, pow_apply (by omega) he,
          pow_apply (e := 1) (by omega) (by omega), pow_apply (e := 2) (by omega) (by omega)] at this
        simpa using this
    have B' : d = 0 → e = 0 → ∀ c, 1 ≤ c → c ≤ 2 → 2 * (2 ^ d' * c + 4) < M - 2 * n →
        4 * (2 ^ e' * c + 4) < M + 2 * G - 2 * n →
        f (2 * (2 ^ d' * c + 4)) = g (4 * (2 ^ e' * c + 4)) := by
      rintro rfl rfl c h1 h2 h3 h4
      have := B c h1 h2
      have hc : c = 1 ∨ c = 2 := by omega
      rcases hc with rfl | rfl <;>
      · rw [pow_apply (by omega) hd', pow_apply (by omega) he', Function.iterate_zero, id,
          Function.iterate_zero, id,
          pow_apply (e := 1) (by omega) (by omega), pow_apply (e := 2) (by omega) (by omega)] at this
        simpa [Nat.add_assoc] using this
    have a1 := A' 1 le_rfl (by omega) (by omega) (by omega)
    obtain ⟨V, w, v, E⟩ := S.eqn (by omega) (by omega) (by omega) (by omega) a1
    have h00 : d = 0 ∧ e = 0 := by
      clear B B' A
      interval_cases d <;> interval_cases e <;>
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at E
      · exact ⟨rfl, rfl⟩
      · exact (eq_6_16 N E).elim
      · exact (eq_6_24 N E).elim
      · exact (eq_8_12 N E).elim
      · have a2 := A' 2 (by omega) le_rfl (by omega) (by omega)
        obtain ⟨V, w, v, E'⟩ := S.eqn (by omega) (by omega) (by omega) (by omega) a2
        exact (eq_12_24 N E').elim
      · exact (eq_8_24 N E).elim
      · exact (eq_12_12 N E).elim
      · exact (eq_12_16 N E).elim
      · exact (eq_12_24 N E).elim
    obtain ⟨rfl, rfl⟩ := h00
    have a2 := A' 2 (by omega) le_rfl (by omega) (by omega)
    obtain ⟨V', w', v', E'⟩ := S.eqn (by omega) (by omega) (by omega) (by omega) a2
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at E E'
    obtain ⟨rfl, rfl⟩ := eq_6_12 N E
    obtain ⟨rfl, rfl⟩ := eq_8_16 N E'
    have h3 : 3 * M + 1 ≤ 8 * G + 2 * X + 4 * p := by
      have := E.a5; have := E.a7; have := N.t3; omega
    have h4 : 4 * M + 4 + 4 * p + 8 * q ≤ 10 * G + 2 * X + 8 * p + 8 * q := by
      have := E'.a13 rfl; have := E'.a7; have := N.t4; omega
    have b1 := B' rfl rfl 1 le_rfl (by omega) (by omega) (by omega)
    obtain ⟨V1, w1, v1, E1⟩ := S.eqn (by omega) (by omega) (by omega) (by omega) b1
    clear A B
    have two : 2 * (2 ^ d' * 2 + 4) < M - 2 * n → 4 * (2 ^ e' * 2 + 4) < M + 2 * G - 2 * n →
        ∃ V w v, Eqn G X p q M T (2 * (2 ^ d' * 2 + 4)) (4 * (2 ^ e' * 2 + 4)) V w v :=
      fun u1 u2 => S.eqn (by omega) (by omega) u1 u2 (B' rfl rfl 2 (by omega) le_rfl u1 u2)
    interval_cases d' <;> interval_cases e' <;>
      simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at E1 two
    · obtain ⟨V, w, v, E2⟩ := two (by omega) (by omega)
      exact eq_12_24 N E2
    · exact eq_10_24 N h3 h4 E1
    · exact eq_10_32 N h3 h4 E1
    · exact eq_12_20 N h3 h4 E1
    · exact eq_12_24 N E1
    · exact eq_12_32 N h3 h4 E1
    · exact eq_16_20 N h3 h4 E1
    · exact eq_16_24 N h3 h4 E1
    · obtain ⟨rfl, rfl⟩ := eq_16_32 N h3 h4 E1
      have := E1.a3
      have hG16 : 16 ≤ G := by
        have := N.cas; omega
      obtain ⟨V, w, v, E2⟩ := two (by omega) (by omega)
      exact eq_24_48 N hG16 h3 h4 E2

lemma first {n G X p q M r d e : ℕ} {T f g : ℕ → ℕ} (h : Fac n G X p q T)
    (hM : M % 2 = 1) (h1 : 2 * G + 2 * X < M) (hr : 1 ≤ r) (hd : d ≤ 2) (he : e ≤ 2)
    (hf : Rep G X M (M - 2 * n) p q T f) (hg : Rep G X (M + 2 * r) (M + 2 * r - 2 * n) p q T g)
    (e1 : f ((D (M - 2 * n))^[d] 1) = g ((D (M + 2 * r - 2 * n))^[e] 1))
    (e2 : f ((D (M - 2 * n))^[d] 2) = g ((D (M + 2 * r - 2 * n))^[e] 2)) :
    Concl n G X M r d e := by
  have h' := h.cas
  by_cases h8 : 8 ≤ G
  · exact first_big h h8 hM h1 hr hd he hf hg e1 e2
  · have : G = 2 ∨ G = 4 := by omega
    rcases this with rfl | rfl
    · exact first_two h hM h1 hr hd he hf hg e1 e2
    · exact first_four h hM h1 hr hd he hf hg e1 e2

/-- Two sequences of in-shuffles, for `L` and for `L + r` sizes, that end with the same number of
shuffles do not put the last `2 L` cards in the same way. -/
theorem no_agree {L r : ℕ} {d e : ℕ → ℕ} (hr : 1 ≤ r) (hd : ∀ i, d i ≤ 2) (he : ∀ i, e i ≤ 2)
    (h0 : d 0 = e 0) (h1 : d 0 ≠ 0) (hL : 1 ≤ L) (hL1 : L = 1 → d 0 = 1)
    (A : ∀ n < L, ∀ c, 1 ≤ c → c ≤ 2 →
      F (fun M => D M) d (2 * L + 1) n ((D (2 * L + 1 - 2 * n))^[d n] c) =
      F (fun M => D M) e (2 * L + 1 + 2 * r) n ((D (2 * L + 1 + 2 * r - 2 * n))^[e n] c)) : False := by
  have key : ∀ k n, n + k = L → 1 ≤ n → (∃ G X p q T, Fac n G X p q T ∧ 2 * G + 2 * X < 2 * L + 1 ∧
      Rep G X (2 * L + 1) (2 * L + 1 - 2 * n) p q T (F (fun M => D M) d (2 * L + 1) n) ∧
      Rep G X (2 * L + 1 + 2 * r) (2 * L + 1 + 2 * r - 2 * n) p q T
        (F (fun M => D M) e (2 * L + 1 + 2 * r) n)) → False := by
    intro k
    induction k with
    | zero =>
      rintro n hn hn1 ⟨G, X, p, q, T, h, h2, -, -⟩
      have := h.xn
      have := h.two_le
      omega
    | succ k ih =>
      rintro n hn hn1 ⟨G, X, p, q, T, h, h2, hf, hg⟩
      rcases first h (by omega) h2 hr (hd n) (he n) hf hg (A n (by omega) 1 le_rfl (by omega))
        (A n (by omega) 2 (by omega) le_rfl) with ⟨hde, h3⟩ | ⟨hd1, he2, hrG, -, h4, h5⟩
      · refine ih (n + 1) (by omega) (by omega) ?_
        obtain ⟨p', q', h6, h7⟩ := fac_step h (hd n)
        refine ⟨_, _, p', q', _, h6, ?_, h7 _ _ (by omega) (by omega) hf, ?_⟩
        · have : 2 ^ (d n + 1) * G = 2 * (2 ^ d n * G) := by ring
          omega
        · have := h7 _ _ (by omega) (by omega) hg
          rw [hde] at this ⊢
          exact this
      · subst hrG
        have S : Sit n r X p q (2 * L + 1) T _ _ := ⟨h, by omega, h2, h4, h5, hf, hg⟩
        refine S.false (hd (n + 1)) (he (n + 1)) (hd (n + 2)) (he (n + 2)) ?_ ?_
        · intro c hc1 hc2
          have := A (n + 1) (by omega) c hc1 hc2
          simp only [F, hd1, he2] at this
          exact this
        · intro c hc1 hc2
          have := A (n + 2) (by omega) c hc1 hc2
          simp only [F, hd1, he2] at this
          exact this
  have hd0 := hd 0
  have h12 : d 0 = 1 ∨ d 0 = 2 := by omega
  by_cases h3 : 2 * 2 ^ d 0 < 2 * L + 1
  · obtain ⟨p, q, h4, h5⟩ := fac_one h12
    refine key (L - 1) 1 (by omega) le_rfl ⟨_, _, p, q, _, h4, by omega, ?_, ?_⟩
    · exact h5 _ (by omega) (by omega)
    · have := h5 (2 * L + 1 + 2 * r) (by omega) (by omega)
      rw [h0] at this ⊢
      exact this
  · have a := A 0 (by omega) 2 (by omega) le_rfl
    rw [← h0] at a
    simp only [F] at a
    rcases h12 with h12 | h12 <;> rw [h12] at a h3 <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, D,
        Nat.reducePow] at a h3 <;>
      split_ifs at a <;> omega

end ShQ
