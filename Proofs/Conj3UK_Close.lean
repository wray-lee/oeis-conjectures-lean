import Proofs.Conj3UK_ArcsB
import Proofs.Conj3UK_Flow

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: slot-level closure (G11)

Given G5 (support on cells with sign `eps`), G6 (up-closure, `kG6_A`/`kG6_B`), G7 (`kG7`) and a
bottom cell `c` of maximal index `j*` with `kk c = 1`, the arc `Z_A(j*,l)` (or `Z_B` when `c` is a
`B` cell) is closed in `F`: every crossing slot carries no `F`-edge.
-/

namespace Leaper

/-- The G5 conclusion (as produced by `kG5_of_flow_tail`). -/
def kG5Prop (k d r : ℕ) (kk : ℕ → ℤ) : Prop :=
  (∀ w, w < 4 * k * (2 * k * d + r) - d → ¬ KIsCellA k d r w → ¬ KIsCellB k d r w → kk w = 0) ∧
    (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      kk (kcellA k d r t j l) = 0 ∨ kk (kcellA k d r t j l) = keps t) ∧
    (∀ t j l, 1 ≤ t → t ≤ 2 * k - 1 → j < t → l < d - r →
      kk (kcellB k d r t j l) = 0 ∨ kk (kcellB k d r t j l) = keps t)

theorem keps_bot {k : ℕ} (hk : 1 ≤ k) : keps (2 * k - 1) = 1 := keps_odd (by omega)

/-- Up-closure to the bottom row, `A` side: `kk = eps(T)` at `(T, J, L)` forces `kk = 1` at
every bottom cell `(2k-1, J', L)` with `J ≤ J' ≤ J + (2k-1-T)`. -/
theorem kup_A {k d r L : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))}
    {kk : ℕ → ℤ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk) (hL : L < d - r) :
    ∀ m T J, T + m = 2 * k - 1 → 1 ≤ T → J < T → kk (kcellA k d r T J L) = keps T →
      ∀ J', J ≤ J' → J' ≤ J + m → kk (kcellA k d r (2 * k - 1) J' L) = 1 := by
  intro m
  induction m with
  | zero =>
    intro T J hTm hT hJ h J' h1 h2
    have hT' : T = 2 * k - 1 := by omega
    have hJ'' : J' = J := by omega
    subst hT' hJ''
    rw [h, keps_bot hk]
  | succ m ih =>
    intro T J hTm hT hJ h J' h1 h2
    obtain ⟨hA1, hA2⟩ := kG6_A hk hd hr hmr hbits hG5.2.1 hT (by omega) hJ hL h
    by_cases hJ' : J' ≤ J + m
    · exact ih (T + 1) J (by omega) (by omega) (by omega) hA1 J' h1 hJ'
    · exact ih (T + 1) (J + 1) (by omega) (by omega) (by omega) hA2 J' (by omega) (by omega)

/-- Up-closure to the bottom row, `B` side. -/
theorem kup_B {k d r L : ℕ} {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))}
    {kk : ℕ → ℤ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk) (hG5 : kG5Prop k d r kk) (hL : L < d - r) :
    ∀ m T J, T + m = 2 * k - 1 → 1 ≤ T → J < T → kk (kcellB k d r T J L) = keps T →
      ∀ J', J ≤ J' → J' ≤ J + m → kk (kcellB k d r (2 * k - 1) J' L) = 1 := by
  intro m
  induction m with
  | zero =>
    intro T J hTm hT hJ h J' h1 h2
    have hT' : T = 2 * k - 1 := by omega
    have hJ'' : J' = J := by omega
    subst hT' hJ''
    rw [h, keps_bot hk]
  | succ m ih =>
    intro T J hTm hT hJ h J' h1 h2
    obtain ⟨hB1, hB2⟩ := kG6_B hk hd hr hmr hbits hG5.2.2 hT (by omega) hJ hL h
    by_cases hJ' : J' ≤ J + m
    · exact ih (T + 1) J (by omega) (by omega) (by omega) hB1 J' h1 hJ'
    · exact ih (T + 1) (J + 1) (by omega) (by omega) (by omega) hB2 J' (by omega) (by omega)

/-- Closure from slots: if no `F`-edge lies in a slot crossing `Z`, the set `{v : Z v = 1}` is
closed under `F`-edges. -/
theorem kclosed_of_slots {n a b : ℕ} {F : Finset (Sym2 (Fin n))}
    (hsubF : F ⊆ (piGraph a b n).edgeFinset) (Z : ℕ → ℕ)
    (hx : ∀ p, p + a < n → Z p ≠ Z (p + a) → indA F a p = 0)
    (hy : ∀ p, p + b < n → Z p ≠ Z (p + b) → indB F b p = 0)
    (u v : Fin n) (hu : Z u.val = 1) (he : s(u, v) ∈ F) : Z v.val = 1 := by
  obtain ⟨x, y, heq, hd⟩ := piGraph_diff_of_mem (hsubF he)
  have hval : u.val + a = v.val ∨ v.val + a = u.val ∨ u.val + b = v.val ∨ v.val + b = u.val := by
    rw [Sym2.eq, Sym2.rel_iff'] at heq
    rcases heq with h | h
    · have h1 : u.val = x.val := congrArg Fin.val (congrArg Prod.fst h)
      have h2 : v.val = y.val := congrArg Fin.val (congrArg Prod.snd h)
      rcases hd with hd | hd | hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · have h1 : u.val = y.val := congrArg Fin.val (congrArg Prod.fst h)
      have h2 : v.val = x.val := congrArg Fin.val (congrArg Prod.snd h)
      rcases hd with hd | hd | hd | hd
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
  rcases hval with h | h | h | h
  · have hn : u.val + a < n := by have := v.isLt; omega
    have hA : indA F a u.val = 1 := by
      rw [indA_eq_one_iff hn]
      have e1 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
      have e2 : (⟨u.val + a, hn⟩ : Fin n) = v := Fin.ext (by simp; omega)
      rw [e1, e2]; exact he
    by_contra hz
    have hne : Z u.val ≠ Z (u.val + a) := by rw [h]; omega
    have := hx u.val hn hne
    omega
  · have hn : v.val + a < n := by have := u.isLt; omega
    have hA : indA F a v.val = 1 := by
      rw [indA_eq_one_iff hn]
      have e1 : (⟨v.val, by omega⟩ : Fin n) = v := Fin.ext rfl
      have e2 : (⟨v.val + a, hn⟩ : Fin n) = u := Fin.ext (by simp; omega)
      rw [e1, e2, Sym2.eq_swap]; exact he
    by_contra hz
    have hne : Z v.val ≠ Z (v.val + a) := by rw [h]; omega
    have := hx v.val hn hne
    omega
  · have hn : u.val + b < n := by have := v.isLt; omega
    have hB : indB F b u.val = 1 := by
      rw [indB_eq_one_iff hn]
      have e1 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
      have e2 : (⟨u.val + b, hn⟩ : Fin n) = v := Fin.ext (by simp; omega)
      rw [e1, e2]; exact he
    by_contra hz
    have hne : Z u.val ≠ Z (u.val + b) := by rw [h]; omega
    have := hy u.val hn hne
    omega
  · have hn : v.val + b < n := by have := u.isLt; omega
    have hB : indB F b v.val = 1 := by
      rw [indB_eq_one_iff hn]
      have e1 : (⟨v.val, by omega⟩ : Fin n) = v := Fin.ext rfl
      have e2 : (⟨v.val + b, hn⟩ : Fin n) = u := Fin.ext (by simp; omega)
      rw [e1, e2, Sym2.eq_swap]; exact he
    by_contra hz
    have hne : Z v.val ≠ Z (v.val + b) := by rw [h]; omega
    have := hy v.val hn hne
    omega

end Leaper
