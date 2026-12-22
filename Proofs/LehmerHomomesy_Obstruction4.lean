import Proofs.LehmerHomomesy_Vincular3
import Mathlib.Tactic.LinearCombination

/-!
No single classical or consecutive pattern of length four is homomesic under
Lehmer code rotation, for every `n ≥ 4`.

For classical patterns, inserting a first entry in all possible ways sends the
count of pattern `q` to `(n + 2)` times itself, plus the counts of the three patterns
obtained by moving the first entry to a later slot, plus a length-three count.  Hence
the differences of fibre sums over the two rotation orbits of `S_4` satisfy a finite
linear recurrence, solved by `n!` times an explicit quadratic without integer roots.
For consecutive patterns the correction term depends on three leading digits only, so
the difference is multiplied by `n + 1` at each step from `n = 5` on.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-! ### Relative order of four values -/

theorem patIdx4_congr {a b c d a' b' c' d' : ℕ} (h1 : a < b ↔ a' < b') (h2 : a < c ↔ a' < c')
    (h3 : a < d ↔ a' < d') (h4 : b < c ↔ b' < c') (h5 : b < d ↔ b' < d')
    (h6 : c < d ↔ c' < d') :
    WitnessData.patIdx4 a b c d = WitnessData.patIdx4 a' b' c' d' := by
  simp only [WitnessData.patIdx4, h1, h2, h3, h4, h5, h6]

/-- Four distinct naturals are order-isomorphic to four distinct elements of `Fin 4`. -/
theorem exists_rank4 {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ a' b' c' d' : Fin 4, (a < b ↔ a'.1 < b'.1) ∧ (a < c ↔ a'.1 < c'.1) ∧
      (a < d ↔ a'.1 < d'.1) ∧ (b < c ↔ b'.1 < c'.1) ∧ (b < d ↔ b'.1 < d'.1) ∧
      (c < d ↔ c'.1 < d'.1) ∧ a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d' := by
  have key : ∀ x y z w : ℕ, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      let rx := (if y < x then 1 else 0) + (if z < x then 1 else 0) + (if w < x then 1 else 0)
      let ry := (if x < y then 1 else 0) + (if z < y then 1 else 0) + (if w < y then 1 else 0)
      (x < y ↔ rx < ry) ∧ rx ≠ ry ∧ rx < 4 := by
    intro x y z w h1 h2 h3 h4 h5
    dsimp only
    split_ifs <;> omega
  have k1 := key a b c d hab hac had hbc hbd
  have k2 := key a c b d hac hab had hbc.symm hcd
  have k3 := key a d b c had hab hac hbd.symm hcd.symm
  have k4 := key b c a d hbc hab.symm hbd hac.symm hcd
  have k5 := key b d a c hbd hab.symm hbc had.symm hcd.symm
  have k6 := key c d a b hcd hac.symm hbc.symm had.symm hbd.symm
  have k7 := key d a b c had.symm hbd.symm hcd.symm hab hac
  dsimp only at k1 k2 k3 k4 k5 k6 k7
  generalize (if a < b then 1 else 0) = ab at *
  generalize (if b < a then 1 else 0) = ba at *
  generalize (if a < c then 1 else 0) = ac at *
  generalize (if c < a then 1 else 0) = ca at *
  generalize (if a < d then 1 else 0) = ad at *
  generalize (if d < a then 1 else 0) = da at *
  generalize (if b < c then 1 else 0) = bc at *
  generalize (if c < b then 1 else 0) = cb at *
  generalize (if b < d then 1 else 0) = bd at *
  generalize (if d < b then 1 else 0) = db at *
  generalize (if c < d then 1 else 0) = cd at *
  generalize (if d < c then 1 else 0) = dc at *
  refine ⟨⟨ba + ca + da, by omega⟩, ⟨ab + cb + db, by omega⟩, ⟨ac + bc + dc, by omega⟩,
    ⟨ad + bd + cd, by omega⟩, ?_⟩
  simp only [ne_eq, Fin.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Pattern index `q` means agreement with `pat4 q` on all pairs. -/
theorem patIdx4_eq_iff {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (q : Fin 24) :
    WitnessData.patIdx4 a b c d = q.1 ↔
      (a < b ↔ (pat4 q 0).1 < (pat4 q 1).1) ∧ (a < c ↔ (pat4 q 0).1 < (pat4 q 2).1) ∧
      (a < d ↔ (pat4 q 0).1 < (pat4 q 3).1) ∧ (b < c ↔ (pat4 q 1).1 < (pat4 q 2).1) ∧
      (b < d ↔ (pat4 q 1).1 < (pat4 q 3).1) ∧ (c < d ↔ (pat4 q 2).1 < (pat4 q 3).1) := by
  have fin : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ q : Fin 24, WitnessData.patIdx4 a.1 b.1 c.1 d.1 = q.1 ↔
      (a.1 < b.1 ↔ (pat4 q 0).1 < (pat4 q 1).1) ∧ (a.1 < c.1 ↔ (pat4 q 0).1 < (pat4 q 2).1) ∧
      (a.1 < d.1 ↔ (pat4 q 0).1 < (pat4 q 3).1) ∧ (b.1 < c.1 ↔ (pat4 q 1).1 < (pat4 q 2).1) ∧
      (b.1 < d.1 ↔ (pat4 q 1).1 < (pat4 q 3).1) ∧
      (c.1 < d.1 ↔ (pat4 q 2).1 < (pat4 q 3).1) := by decide +kernel
  obtain ⟨a', b', c', d', h1, h2, h3, h4, h5, h6, n1, n2, n3, n4, n5, n6⟩ :=
    exists_rank4 hab hac had hbc hbd hcd
  rw [patIdx4_congr h1 h2 h3 h4 h5 h6, h1, h2, h3, h4, h5, h6]
  exact fin a' b' c' d' n1 n2 n3 n4 n5 n6 q

/-- Pattern after moving the first entry to the second, third, and fourth slot. -/
def mv1 : Fin 24 → Fin 24 :=
  ![6, 7, 12, 13, 18, 19, 0, 1, 14, 15, 20, 21, 2, 3, 8, 9, 22, 23, 4, 5, 10, 11, 16, 17]

@[inherit_doc mv1]
def mv2 : Fin 24 → Fin 24 :=
  ![8, 10, 14, 16, 20, 22, 2, 4, 12, 17, 18, 23, 0, 5, 6, 11, 19, 21, 1, 3, 7, 9, 13, 15]

@[inherit_doc mv1]
def mv3 : Fin 24 → Fin 24 :=
  ![9, 11, 15, 17, 21, 23, 3, 5, 13, 16, 19, 22, 1, 4, 7, 10, 18, 20, 0, 2, 6, 8, 12, 14]

/-- Pattern after deleting the first entry. -/
def del4 (q : Fin 24) : Fin 6 := ⟨q.1 % 6, by omega⟩

theorem patIdx4_move {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (q : Fin 24) :
    (WitnessData.patIdx4 a b c d = q.1 ↔ WitnessData.patIdx4 b a c d = (mv1 q).1) ∧
    (WitnessData.patIdx4 a b c d = q.1 ↔ WitnessData.patIdx4 b c a d = (mv2 q).1) ∧
    (WitnessData.patIdx4 a b c d = q.1 ↔ WitnessData.patIdx4 b c d a = (mv3 q).1) := by
  have fin1 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ q : Fin 24, WitnessData.patIdx4 a.1 b.1 c.1 d.1 = q.1 ↔
        WitnessData.patIdx4 b.1 a.1 c.1 d.1 = (mv1 q).1 := by decide +kernel
  have fin2 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ q : Fin 24, WitnessData.patIdx4 a.1 b.1 c.1 d.1 = q.1 ↔
        WitnessData.patIdx4 b.1 c.1 a.1 d.1 = (mv2 q).1 := by decide +kernel
  have fin3 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ q : Fin 24, WitnessData.patIdx4 a.1 b.1 c.1 d.1 = q.1 ↔
        WitnessData.patIdx4 b.1 c.1 d.1 a.1 = (mv3 q).1 := by decide +kernel
  obtain ⟨a', b', c', d', h1, h2, h3, h4, h5, h6, n1, n2, n3, n4, n5, n6⟩ :=
    exists_rank4 hab hac had hbc hbd hcd
  have m1 : a'.1 ≠ b'.1 := fun h => n1 (Fin.ext h)
  have m2 : a'.1 ≠ c'.1 := fun h => n2 (Fin.ext h)
  have m3 : a'.1 ≠ d'.1 := fun h => n3 (Fin.ext h)
  have r1 : b < a ↔ b'.1 < a'.1 := by omega
  have r2 : c < a ↔ c'.1 < a'.1 := by omega
  have r3 : d < a ↔ d'.1 < a'.1 := by omega
  rw [patIdx4_congr h1 h2 h3 h4 h5 h6, patIdx4_congr r1 h4 h5 h2 h3 h6,
    patIdx4_congr h4 r1 h5 r2 h6 h3, patIdx4_congr h4 h5 r1 h6 r2 r3]
  exact ⟨fin1 a' b' c' d' n1 n2 n3 n4 n5 n6 q, fin2 a' b' c' d' n1 n2 n3 n4 n5 n6 q,
    fin3 a' b' c' d' n1 n2 n3 n4 n5 n6 q⟩

theorem exists_rank3 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ a' b' c' : Fin 3, (a < b ↔ a'.1 < b'.1) ∧ (a < c ↔ a'.1 < c'.1) ∧
      (b < c ↔ b'.1 < c'.1) ∧ a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' := by
  refine ⟨⟨(if b < a then 1 else 0) + (if c < a then 1 else 0), by split_ifs <;> omega⟩,
    ⟨(if a < b then 1 else 0) + (if c < b then 1 else 0), by split_ifs <;> omega⟩,
    ⟨(if a < c then 1 else 0) + (if b < c then 1 else 0), by split_ifs <;> omega⟩, ?_⟩
  simp only [ne_eq, Fin.mk.injEq]
  split_ifs <;> omega

/-- Among the four gaps left by three values, exactly one extends pattern `del4 q` to `q`. -/
theorem gap_sum {b c d : ℕ} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (q : Fin 24) :
    (if WitnessData.patIdx4 (2 * 0) (2 * b + 1) (2 * c + 1) (2 * d + 1) = q.1
        then (1 : ℤ) else 0) +
      (if WitnessData.patIdx4 (2 * (b + 1)) (2 * b + 1) (2 * c + 1) (2 * d + 1) = q.1
        then 1 else 0) +
      (if WitnessData.patIdx4 (2 * (c + 1)) (2 * b + 1) (2 * c + 1) (2 * d + 1) = q.1
        then 1 else 0) +
      (if WitnessData.patIdx4 (2 * (d + 1)) (2 * b + 1) (2 * c + 1) (2 * d + 1) = q.1
        then 1 else 0) =
      if WitnessData.patIdx3 b c d = (del4 q).1 then 1 else 0 := by
  have fin : ∀ b c d : Fin 3, b ≠ c → b ≠ d → c ≠ d → ∀ q : Fin 24,
      (if WitnessData.patIdx4 (2 * 0) (2 * b.1 + 1) (2 * c.1 + 1) (2 * d.1 + 1) = q.1
        then (1 : ℤ) else 0) +
      (if WitnessData.patIdx4 (2 * (b.1 + 1)) (2 * b.1 + 1) (2 * c.1 + 1) (2 * d.1 + 1) = q.1
        then 1 else 0) +
      (if WitnessData.patIdx4 (2 * (c.1 + 1)) (2 * b.1 + 1) (2 * c.1 + 1) (2 * d.1 + 1) = q.1
        then 1 else 0) +
      (if WitnessData.patIdx4 (2 * (d.1 + 1)) (2 * b.1 + 1) (2 * c.1 + 1) (2 * d.1 + 1) = q.1
        then 1 else 0) =
      if WitnessData.patIdx3 b.1 c.1 d.1 = (del4 q).1 then 1 else 0 := by decide +kernel
  obtain ⟨b', c', d', h1, h2, h3, n1, n2, n3⟩ := exists_rank3 hbc hbd hcd
  have m1 : b'.1 ≠ c'.1 := fun h => n1 (Fin.ext h)
  have m2 : b'.1 ≠ d'.1 := fun h => n2 (Fin.ext h)
  have m3 : c'.1 ≠ d'.1 := fun h => n3 (Fin.ext h)
  rw [patIdx4_congr (a := 2 * 0) (a' := 2 * 0) (b' := 2 * b'.1 + 1) (c' := 2 * c'.1 + 1)
      (d' := 2 * d'.1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    patIdx4_congr (a := 2 * (b + 1)) (a' := 2 * (b'.1 + 1)) (b' := 2 * b'.1 + 1)
      (c' := 2 * c'.1 + 1) (d' := 2 * d'.1 + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    patIdx4_congr (a := 2 * (c + 1)) (a' := 2 * (c'.1 + 1)) (b' := 2 * b'.1 + 1)
      (c' := 2 * c'.1 + 1) (d' := 2 * d'.1 + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    patIdx4_congr (a := 2 * (d + 1)) (a' := 2 * (d'.1 + 1)) (b' := 2 * b'.1 + 1)
      (c' := 2 * c'.1 + 1) (d' := 2 * d'.1 + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    patIdx3_congr (a' := b'.1) (b' := c'.1) (c' := d'.1)
      h1 (by omega) h2 (by omega) h3 (by omega)]
  exact fin b' c' d' n1 n2 n3 q

/-! ### Occurrence counts as explicit sums -/

theorem isOccGen4_iff {n : ℕ} (q : Fin 24) (adj : Fin (4 - 1) → Bool)
    (σ : Equiv.Perm (Fin n)) (idx : Fin 4 → Fin n) :
    isOccGen (pat4 q) adj σ idx ↔
      idx 0 < idx 1 ∧ idx 1 < idx 2 ∧ idx 2 < idx 3 ∧
      WitnessData.patIdx4 (σ (idx 0)).1 (σ (idx 1)).1 (σ (idx 2)).1 (σ (idx 3)).1 = q.1 ∧
      (adj ⟨0, by omega⟩ = true → (idx 1).1 = (idx 0).1 + 1) ∧
      (adj ⟨1, by omega⟩ = true → (idx 2).1 = (idx 1).1 + 1) ∧
      (adj ⟨2, by omega⟩ = true → (idx 3).1 = (idx 2).1 + 1) := by
  have hne : ∀ {a b : Fin n}, a < b → (σ a).1 ≠ (σ b).1 := fun h => perm_val_ne σ (ne_of_lt h)
  constructor
  · rintro ⟨hm, ha, hc⟩
    have h01 : idx 0 < idx 1 := hm (by decide)
    have h12 : idx 1 < idx 2 := hm (by decide)
    have h23 : idx 2 < idx 3 := hm (by decide)
    have h02 := lt_trans h01 h12
    have h13 := lt_trans h12 h23
    exact ⟨h01, h12, h23, (patIdx4_eq_iff (hne h01) (hne h02) (hne (lt_trans h01 h13)) (hne h12)
      (hne h13) (hne h23) q).mpr ⟨hc 0 1, hc 0 2, hc 0 3, hc 1 2, hc 1 3, hc 2 3⟩,
      fun h => ha ⟨0, by omega⟩ h, fun h => ha ⟨1, by omega⟩ h, fun h => ha ⟨2, by omega⟩ h⟩
  · rintro ⟨h01, h12, h23, hp, ha0, ha1, ha2⟩
    have h02 := lt_trans h01 h12
    have h13 := lt_trans h12 h23
    have h03 := lt_trans h01 h13
    have n01 := hne h01
    have n02 := hne h02
    have n03 := hne h03
    have n12 := hne h12
    have n13 := hne h13
    have n23 := hne h23
    obtain ⟨c01, c02, c03, c12, c13, c23⟩ := (patIdx4_eq_iff n01 n02 n03 n12 n13 n23 q).mp hp
    have hpne : ∀ {p r : Fin 4}, p ≠ r → (pat4 q p).1 ≠ (pat4 q r).1 := fun h heq =>
      h ((pat4 q).injective (Fin.ext heq))
    have p01 := hpne (by decide : (0 : Fin 4) ≠ 1)
    have p02 := hpne (by decide : (0 : Fin 4) ≠ 2)
    have p03 := hpne (by decide : (0 : Fin 4) ≠ 3)
    have p12 := hpne (by decide : (1 : Fin 4) ≠ 2)
    have p13 := hpne (by decide : (1 : Fin 4) ≠ 3)
    have p23 := hpne (by decide : (2 : Fin 4) ≠ 3)
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd hab (by decide)
          | exact h01
          | exact h02
          | exact h03
          | exact h12
          | exact h13
          | exact h23
    · rintro ⟨j, hj⟩ h
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl
      · exact ha0 h
      · exact ha1 h
      · exact ha2 h
    · intro a b
      fin_cases a <;> fin_cases b
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact c01
      · exact c02
      · exact c03
      · change (σ (idx 1)).1 < (σ (idx 0)).1 ↔ (pat4 q 1).1 < (pat4 q 0).1
        omega
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact c12
      · exact c13
      · change (σ (idx 2)).1 < (σ (idx 0)).1 ↔ (pat4 q 2).1 < (pat4 q 0).1
        omega
      · change (σ (idx 2)).1 < (σ (idx 1)).1 ↔ (pat4 q 2).1 < (pat4 q 1).1
        omega
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact c23
      · change (σ (idx 3)).1 < (σ (idx 0)).1 ↔ (pat4 q 3).1 < (pat4 q 0).1
        omega
      · change (σ (idx 3)).1 < (σ (idx 1)).1 ↔ (pat4 q 3).1 < (pat4 q 1).1
        omega
      · change (σ (idx 3)).1 < (σ (idx 2)).1 ↔ (pat4 q 3).1 < (pat4 q 2).1
        omega
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)

/-- Nested sum over position quadruples. -/
def quadSum {n : ℕ} (P : Fin n → Fin n → Fin n → Fin n → Prop)
    [∀ a b c d, Decidable (P a b c d)] : ℤ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, if P a b c d then 1 else 0

theorem quadSum_congr {n : ℕ} {P Q : Fin n → Fin n → Fin n → Fin n → Prop}
    [∀ a b c d, Decidable (P a b c d)] [∀ a b c d, Decidable (Q a b c d)]
    (h : ∀ a b c d, P a b c d ↔ Q a b c d) : quadSum P = quadSum Q := by
  unfold quadSum
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  exact if_congr (h a b c d) rfl rfl

/-- Increasing position quadruples whose values form pattern `q`. -/
def Quad {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 24) (a b c d : Fin n) : Prop :=
  a < b ∧ b < c ∧ c < d ∧
    WitnessData.patIdx4 (σ a).1 (σ b).1 (σ c).1 (σ d).1 = q.1

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 24) (a b c d : Fin n) :
    Decidable (Quad σ q a b c d) := by unfold Quad; infer_instance

theorem occClassical4_sum {n : ℕ} (q : Fin 24) (σ : Equiv.Perm (Fin n)) :
    (occClassical (pat4 q) σ : ℤ) = quadSum (Quad σ q) := by
  have hcard : occClassical (pat4 q) σ =
      ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
        fun t => Quad σ q t.1 t.2.1 t.2.2.1 t.2.2.2).card := by
    unfold occClassical occGen
    have hiff : ∀ idx : Fin 4 → Fin n, isOccGen (pat4 q) (fun _ => false) σ idx ↔
        Quad σ q (idx 0) (idx 1) (idx 2) (idx 3) := by
      intro idx
      rw [isOccGen4_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, _⟩
        exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, h4, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
          fun h => Bool.noConfusion h⟩
    apply Finset.card_bij (fun idx _ => (idx 0, idx 1, idx 2, idx 3))
    · intro idx hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff idx).mp (Finset.mem_filter.mp hidx).2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      funext x
      fin_cases x
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2.1
      · exact hab.2.2.2
    · intro t ht
      exact ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff _).mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩
  rw [hcard, Finset.card_filter]
  unfold quadSum
  rw [← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-! ### One-step recurrence for classical patterns -/

/-- Summing over the inserted value: one gap term plus one term per remaining entry. -/
theorem sum_x_quad {n : ℕ} (τ : Equiv.Perm (Fin n)) (q : Fin 24) {b c d : Fin n}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∑ x : Fin (n + 1), if WitnessData.patIdx4 x.1 (x.succAbove (τ b)).1
        (x.succAbove (τ c)).1 (x.succAbove (τ d)).1 = q.1 then (1 : ℤ) else 0) =
      (∑ a : Fin n, if (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
        WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1 then (1 : ℤ) else 0) +
      if WitnessData.patIdx3 (τ b).1 (τ c).1 (τ d).1 = (del4 q).1 then 1 else 0 := by
  let f : ℕ → ℤ := fun k => if WitnessData.patIdx4 (2 * k) (2 * (τ b).1 + 1)
    (2 * (τ c).1 + 1) (2 * (τ d).1 + 1) = q.1 then 1 else 0
  have hx : ∀ x : Fin (n + 1), (if WitnessData.patIdx4 x.1 (x.succAbove (τ b)).1
        (x.succAbove (τ c)).1 (x.succAbove (τ d)).1 = q.1 then (1 : ℤ) else 0) = f x.1 := by
    intro x
    have h : ∀ u : Fin n, (x.1 < (x.succAbove u).1 ↔ 2 * x.1 < 2 * u.1 + 1) := fun u =>
      (lt_succAbove_iff x u).trans (by omega)
    have h' : ∀ u v : Fin n, ((x.succAbove u).1 < (x.succAbove v).1 ↔
        2 * u.1 + 1 < 2 * v.1 + 1) := fun u v =>
      (succAbove_lt_succAbove_iff' x u v).trans (by rw [Fin.lt_def]; omega)
    dsimp only [f]
    rw [patIdx4_congr (h (τ b)) (h (τ c)) (h (τ d)) (h' (τ b) (τ c)) (h' (τ b) (τ d))
      (h' (τ c) (τ d))]
  rw [Finset.sum_congr rfl fun x _ => hx x, Fin.sum_univ_succ,
    ← Equiv.sum_comp τ (fun y : Fin n => f y.succ.1),
    ← gap_sum (perm_val_ne τ hbc) (perm_val_ne τ hbd) (perm_val_ne τ hcd) q]
  have hpt : ∀ a : Fin n, f (τ a).succ.1 =
      (if (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
        WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1 then (1 : ℤ) else 0) +
      (if a = b then f ((τ b).1 + 1) else 0) + (if a = c then f ((τ c).1 + 1) else 0) +
      (if a = d then f ((τ d).1 + 1) else 0) := by
    intro a
    rw [Fin.val_succ]
    by_cases h1 : a = b
    · subst h1; simp [hbc, hbd]
    · by_cases h2 : a = c
      · subst h2; simp [h1, hcd]
      · by_cases h3 : a = d
        · subst h3; simp [h1, h2]
        · have n1 := perm_val_ne τ h1
          have n2 := perm_val_ne τ h2
          have n3 := perm_val_ne τ h3
          simp only [h1, h2, h3, ite_false, add_zero, ne_eq, not_false_eq_true, true_and, f]
          rw [patIdx4_congr (a := 2 * ((τ a).1 + 1)) (a' := (τ a).1) (b' := (τ b).1)
            (c' := (τ c).1) (d' := (τ d).1) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)]
  rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b, Finset.sum_ite_eq' Finset.univ c,
    Finset.sum_ite_eq' Finset.univ d]
  simp only [Finset.mem_univ, ite_true]
  change f 0 + _ = _ + (f 0 + f ((τ b).1 + 1) + f ((τ c).1 + 1) + f ((τ d).1 + 1))
  ring

/-- Counts of an inserted permutation split by whether the first position is used. -/
theorem quad_insertFirst {n : ℕ} (τ : Equiv.Perm (Fin n)) (q : Fin 24) (x : Fin (n + 1)) :
    quadSum (Quad (insertFirst x τ) q) = quadSum (Quad τ q) +
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, if (b < c ∧ c < d) ∧
        WitnessData.patIdx4 x.1 (x.succAbove (τ b)).1 (x.succAbove (τ c)).1
          (x.succAbove (τ d)).1 = q.1 then (1 : ℤ) else 0 := by
  have hdrop : ∀ (a : Fin (n + 1)),
      (∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
        if Quad (insertFirst x τ) q a b c d then (1 : ℤ) else 0) =
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if Quad (insertFirst x τ) q a b.succ c.succ d.succ then (1 : ℤ) else 0 := by
    intro a
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ =>
      if_neg fun h => absurd h.1 (Fin.not_lt_zero _), zero_add]
    apply Finset.sum_congr rfl; intro b _
    refine sum_succ_succ (fun c d => if Quad (insertFirst x τ) q a b.succ c d
      then (1 : ℤ) else 0) (fun d => if_neg fun h => absurd h.2.1 (Fin.not_lt_zero _))
      (fun c => if_neg fun h => absurd h.2.2.1 (Fin.not_lt_zero _))
  unfold quadSum
  rw [Finset.sum_congr rfl fun a _ => hdrop a, Fin.sum_univ_succ, add_comm]
  congr 1
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    refine if_congr ?_ rfl rfl
    unfold Quad
    rw [insertFirst_succ, insertFirst_succ, insertFirst_succ, insertFirst_succ,
      Fin.succ_lt_succ_iff, Fin.succ_lt_succ_iff, Fin.succ_lt_succ_iff,
      patIdx4_congr (succAbove_lt_succAbove_iff' x (τ a) (τ b))
        (succAbove_lt_succAbove_iff' x (τ a) (τ c)) (succAbove_lt_succAbove_iff' x (τ a) (τ d))
        (succAbove_lt_succAbove_iff' x (τ b) (τ c)) (succAbove_lt_succAbove_iff' x (τ b) (τ d))
        (succAbove_lt_succAbove_iff' x (τ c) (τ d))]
  · apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    refine if_congr ?_ rfl rfl
    unfold Quad
    rw [insertFirst_zero, insertFirst_succ, insertFirst_succ, insertFirst_succ,
      Fin.succ_lt_succ_iff, Fin.succ_lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩,
      fun h => ⟨Fin.succ_pos b, h.1.1, h.1.2, h.2⟩⟩

theorem occClassical3_sum {n : ℕ} (i : Fin 6) (σ : Equiv.Perm (Fin n)) :
    (occClassical (pat3 i) σ : ℤ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if (a < b ∧ b < c) ∧
        WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 then (1 : ℤ) else 0 := by
  unfold occClassical occGen
  refine card_filter_fin3 _ (fun a b c => (a < b ∧ b < c) ∧
    WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1) (fun idx => ?_)
  rw [isOccGen3_iff]
  constructor
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- The one-step recurrence for length-four classical counts. -/
theorem sum_insertFirst_occClassical4 {n : ℕ} (q : Fin 24) (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1), (occClassical (pat4 q) (insertFirst x τ) : ℤ)) =
      ((n : ℤ) + 2) * occClassical (pat4 q) τ + occClassical (pat3 (del4 q)) τ +
        occClassical (pat4 (mv1 q)) τ + occClassical (pat4 (mv2 q)) τ +
        occClassical (pat4 (mv3 q)) τ := by
  have hstart : (∑ x : Fin (n + 1), ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      if (b < c ∧ c < d) ∧
        WitnessData.patIdx4 x.1 (x.succAbove (τ b)).1 (x.succAbove (τ c)).1
          (x.succAbove (τ d)).1 = q.1 then (1 : ℤ) else 0) =
      (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
          WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1 then (1 : ℤ) else 0) +
      occClassical (pat3 (del4 q)) τ := by
    rw [occClassical3_sum, ← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    by_cases h : b < c ∧ c < d
    · simp only [h, true_and]
      exact sum_x_quad τ q (ne_of_lt h.1) (ne_of_lt (lt_trans h.1 h.2)) (ne_of_lt h.2)
    · simp only [h, false_and, ite_false, Finset.sum_const_zero, add_zero]
  have hslots : (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
          WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1 then (1 : ℤ) else 0) =
      quadSum (Quad τ q) + quadSum (Quad τ (mv1 q)) + quadSum (Quad τ (mv2 q)) +
        quadSum (Quad τ (mv3 q)) := by
    have e0 : quadSum (Quad τ q) = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if Quad τ q a b c d then (1 : ℤ) else 0 := by
      unfold quadSum
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]
    have e1 : quadSum (Quad τ (mv1 q)) = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if Quad τ (mv1 q) b a c d then (1 : ℤ) else 0 := by
      unfold quadSum
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]
    have e2 : quadSum (Quad τ (mv2 q)) = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if Quad τ (mv2 q) b c a d then (1 : ℤ) else 0 := by
      unfold quadSum
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]
    have e3 : quadSum (Quad τ (mv3 q)) = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n,
        if Quad τ (mv3 q) b c d a then (1 : ℤ) else 0 := rfl
    rw [e0, e1, e2, e3]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro a _
    unfold Quad
    by_cases h : (b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d)
    · obtain ⟨⟨hbc, hcd⟩, hab, hac, had⟩ := h
      obtain ⟨m1, m2, m3⟩ := patIdx4_move (perm_val_ne τ hab) (perm_val_ne τ hac)
        (perm_val_ne τ had) (perm_val_ne τ (ne_of_lt hbc))
        (perm_val_ne τ (ne_of_lt (lt_trans hbc hcd))) (perm_val_ne τ (ne_of_lt hcd)) q
      simp only [← m1, ← m2, ← m3]
      by_cases hp : WitnessData.patIdx4 (τ a).1 (τ b).1 (τ c).1 (τ d).1 = q.1
      · have vab : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        have vac : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
        have vad : a.1 ≠ d.1 := fun h => had (Fin.ext h)
        rw [if_pos ⟨⟨hbc, hcd⟩, ⟨hab, hac, had⟩, hp⟩]
        simp only [hp, and_true]
        simp only [Fin.lt_def] at hbc hcd ⊢
        split_ifs <;> omega
      · simp only [hp, and_false, ite_false, add_zero]
    · have h0 : ∀ Q : Prop, ¬ ((b < c ∧ c < d) ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ Q) :=
        fun Q hh => h ⟨hh.1, hh.2.1⟩
      have h1 : ∀ Q : Prop, ¬ (a < b ∧ b < c ∧ c < d ∧ Q) := fun Q hh =>
        h ⟨⟨hh.2.1, hh.2.2.1⟩, ne_of_lt hh.1, ne_of_lt (lt_trans hh.1 hh.2.1),
          ne_of_lt (lt_trans hh.1 (lt_trans hh.2.1 hh.2.2.1))⟩
      have h2 : ∀ Q : Prop, ¬ (b < a ∧ a < c ∧ c < d ∧ Q) := fun Q hh =>
        h ⟨⟨lt_trans hh.1 hh.2.1, hh.2.2.1⟩, ne_of_gt hh.1, ne_of_lt hh.2.1,
          ne_of_lt (lt_trans hh.2.1 hh.2.2.1)⟩
      have h3 : ∀ Q : Prop, ¬ (b < c ∧ c < a ∧ a < d ∧ Q) := fun Q hh =>
        h ⟨⟨hh.1, lt_trans hh.2.1 hh.2.2.1⟩, ne_of_gt (lt_trans hh.1 hh.2.1), ne_of_gt hh.2.1,
          ne_of_lt hh.2.2.1⟩
      have h4 : ∀ Q : Prop, ¬ (b < c ∧ c < d ∧ d < a ∧ Q) := fun Q hh =>
        h ⟨⟨hh.1, hh.2.1⟩, ne_of_gt (lt_trans hh.1 (lt_trans hh.2.1 hh.2.2.1)),
          ne_of_gt (lt_trans hh.2.1 hh.2.2.1), ne_of_gt hh.2.2.1⟩
      rw [if_neg (h0 _), if_neg (h1 _), if_neg (h2 _), if_neg (h3 _), if_neg (h4 _)]
      rfl
  have hq : ∀ r, (occClassical (pat4 r) τ : ℤ) = quadSum (Quad τ r) :=
    fun r => occClassical4_sum r τ
  rw [Finset.sum_congr rfl fun x _ => (occClassical4_sum q (insertFirst x τ)).trans
    (quad_insertFirst τ q x), Finset.sum_add_distrib, hstart, hslots, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq, hq, hq, hq]
  push_cast
  ring

/-! ### Solving the recurrence from the two orbits of `S_4` -/

theorem orbitPeriod_four : orbitPeriod 4 = 12 := by decide

/-- Orbit sums of a scalar list statistic at any level. -/
theorem orbit_scalar_sum {m P : ℕ} (hP : orbitPeriod m = P) (f : List ℕ → ℕ)
    (F : Equiv.Perm (Fin m) → ℤ) (h : ∀ σ, F σ = (f (permList σ) : ℤ)) (ck : LehmerCode m) :
    (∑ σ ∈ orbitFinset ((lehmerEquiv m).symm ck), F σ) =
      (WitnessData.sumScalarOverOrbit f (WitnessData.orbitPerms m P (codeList ck)) : ℤ) := by
  rw [sum_orbitFinset_eq_sum_range, hP, sumScalar_foldl_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => h _

def code4_0 : LehmerCode 4 := fun _ => ⟨0, by omega⟩

def code4_1 : LehmerCode 4 :=
  fun j => ⟨if j.1 = 2 then 1 else 0, by have := j.2; split_ifs <;> omega⟩

theorem codeList_code4_0 : codeList code4_0 = [0, 0, 0, 0] := by decide
theorem codeList_code4_1 : codeList code4_1 = [0, 0, 1, 0] := by decide

/-- Fibre-sum difference between the two orbits of `S_4`. -/
noncomputable def fibDiff {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin n) → ℤ) : ℤ :=
  (∑ σ ∈ projPreimage hn (orbitFinset ((lehmerEquiv 4).symm code4_0)), f σ) -
    ∑ σ ∈ projPreimage hn (orbitFinset ((lehmerEquiv 4).symm code4_1)), f σ

/-- In length four a classical count is a single comparison. -/
def one4 (q : ℕ) (p : List ℕ) : ℕ :=
  if WitnessData.patIdx4 (WitnessData.getAt p 0) (WitnessData.getAt p 1)
    (WitnessData.getAt p 2) (WitnessData.getAt p 3) = q then 1 else 0

theorem occClassical4_four (q : Fin 24) (σ : Equiv.Perm (Fin 4)) :
    (occClassical (pat4 q) σ : ℤ) = (one4 q.1 (permList σ) : ℤ) := by
  rw [occClassical4_sum]
  unfold quadSum
  have hlt : ∀ a b c d : Fin 4, a < b ∧ b < c ∧ c < d → a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by
    decide
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 1, Finset.sum_eq_single 2,
    Finset.sum_eq_single 3]
  · unfold Quad one4
    rw [getAt_permList σ 0 (by omega), getAt_permList σ 1 (by omega),
      getAt_permList σ 2 (by omega), getAt_permList σ 3 (by omega)]
    push_cast
    exact if_congr ⟨fun h => h.2.2.2, fun h => ⟨by decide, by decide, by decide, h⟩⟩ rfl rfl
  · intro d _ hd
    exact if_neg fun h => hd (hlt _ _ _ _ ⟨h.1, h.2.1, h.2.2.1⟩).2.2.2
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    exact Finset.sum_eq_zero fun d _ => if_neg fun h =>
      hc (hlt _ _ _ _ ⟨h.1, h.2.1, h.2.2.1⟩).2.2.1
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => if_neg fun h =>
      hb (hlt _ _ _ _ ⟨h.1, h.2.1, h.2.2.1⟩).2.1
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun d _ => if_neg fun h =>
        ha (hlt _ _ _ _ ⟨h.1, h.2.1, h.2.2.1⟩).1
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Length-three orbit differences in `S_4`. -/
def base3 : Fin 6 → ℤ := ![2, -2, 0, 0, -2, 2]

theorem base3_data : ∀ i : Fin 6,
    ((WitnessData.sumScalarOverOrbit (fun p => (WitnessData.countClassical3 p).getD i.1 0)
      (WitnessData.orbitPerms 4 12 [0, 0, 0, 0]) : ℕ) : ℤ) -
    ((WitnessData.sumScalarOverOrbit (fun p => (WitnessData.countClassical3 p).getD i.1 0)
      (WitnessData.orbitPerms 4 12 [0, 0, 1, 0]) : ℕ) : ℤ) = base3 i := by
  decide +kernel

theorem base4_data : ∀ q : Fin 24,
    1440 * (((WitnessData.sumScalarOverOrbit (one4 q.1)
      (WitnessData.orbitPerms 4 12 [0, 0, 0, 0]) : ℕ) : ℤ) -
    ((WitnessData.sumScalarOverOrbit (one4 q.1)
      (WitnessData.orbitPerms 4 12 [0, 0, 1, 0]) : ℕ) : ℤ)) =
      24 * WitnessData.deltaClassical720 q.1 4 := by
  decide +kernel

/-- Three coefficient identities making the quadratics solve the recurrence. -/
theorem coeff_identities : ∀ q : Fin 24,
    let A := fun r : Fin 24 => (WitnessData.classicalCoeffs r.1).1
    let B := fun r : Fin 24 => (WitnessData.classicalCoeffs r.1).2.1
    let C := fun r : Fin 24 => (WitnessData.classicalCoeffs r.1).2.2
    A q = A (mv1 q) + A (mv2 q) + A (mv3 q) ∧
    3 * A q = B (mv1 q) + B (mv2 q) + B (mv3 q) + 12 * base3 (del4 q) ∧
    A q + B q = C q + C (mv1 q) + C (mv2 q) + C (mv3 q) + 12 * base3 (del4 q) := by
  decide +kernel

theorem delta_eq (q : ℕ) (t : ℤ) : WitnessData.deltaClassical720 q t =
    (WitnessData.classicalCoeffs q).1 * (t * t) + (WitnessData.classicalCoeffs q).2.1 * t +
      (WitnessData.classicalCoeffs q).2.2 := rfl

theorem fibDiff3_closed {n : ℕ} (hn : 4 ≤ n) (i : Fin 6) :
    120 * fibDiff hn (fun σ => (occClassical (pat3 i) σ : ℤ)) =
      ((n + 1).factorial : ℤ) * base3 i := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold fibDiff
    rw [projPreimage_refl, projPreimage_refl]
    have h := fun ck => orbit_scalar_sum orbitPeriod_four
      (fun p => (WitnessData.countClassical3 p).getD i.1 0)
      (fun σ => (occClassical (pat3 i) σ : ℤ))
      (fun σ => by rw [countClassical3_getD_eq_occClassical]) ck
    rw [h, h, codeList_code4_0, codeList_code4_1, base3_data i]
    rfl
  | succ n hn ih =>
    have h := occClassical_fiber_diff_scaling hn i ((lehmerEquiv 4).symm code4_0)
      ((lehmerEquiv 4).symm code4_1)
    unfold fibDiff at ih ⊢
    rw [h, Nat.factorial_succ (n + 1)]
    push_cast
    linear_combination ((n : ℤ) + 2) * ih

theorem fibDiff4_closed {n : ℕ} (hn : 4 ≤ n) : ∀ q : Fin 24,
    1440 * fibDiff hn (fun σ => (occClassical (pat4 q) σ : ℤ)) =
      (n.factorial : ℤ) * WitnessData.deltaClassical720 q.1 (n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro q
    unfold fibDiff
    rw [projPreimage_refl, projPreimage_refl]
    have h := fun ck => orbit_scalar_sum orbitPeriod_four (one4 q.1)
      (fun σ => (occClassical (pat4 q) σ : ℤ)) (occClassical4_four q) ck
    rw [h, h, codeList_code4_0, codeList_code4_1]
    exact base4_data q
  | succ n hn ih =>
    intro q
    have hrec : fibDiff (Nat.le_succ_of_le hn) (fun σ => (occClassical (pat4 q) σ : ℤ)) =
        ((n : ℤ) + 2) * fibDiff hn (fun σ => (occClassical (pat4 q) σ : ℤ)) +
        fibDiff hn (fun σ => (occClassical (pat3 (del4 q)) σ : ℤ)) +
        fibDiff hn (fun σ => (occClassical (pat4 (mv1 q)) σ : ℤ)) +
        fibDiff hn (fun σ => (occClassical (pat4 (mv2 q)) σ : ℤ)) +
        fibDiff hn (fun σ => (occClassical (pat4 (mv3 q)) σ : ℤ)) := by
      unfold fibDiff
      rw [sum_projPreimage_succ hn, sum_projPreimage_succ hn]
      simp only [sum_insertFirst_occClassical4, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have h0 := ih q
    have h1 := ih (mv1 q)
    have h2 := ih (mv2 q)
    have h3 := ih (mv3 q)
    have hw := fibDiff3_closed hn (del4 q)
    obtain ⟨cA, cB, cC⟩ := coeff_identities q
    dsimp only at cA cB cC
    rw [delta_eq] at h0 h1 h2 h3 ⊢
    rw [Nat.factorial_succ] at hw ⊢
    push_cast at hw ⊢
    rw [hrec]
    linear_combination ((n : ℤ) + 2) * h0 + h1 + h2 + h3 + 12 * hw -
      (n.factorial : ℤ) * ((n : ℤ) * n * cA + (n : ℤ) * cB + cC)

theorem classical4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n)
    (pat : Equiv.Perm (Fin 4)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  obtain ⟨q, rfl⟩ := pat4_surjective pat
  intro hf
  have h := fibDiff4_closed hn q
  unfold fibDiff at h
  rw [homomesic_preimage_sum_eq hn _ hf _ ((lehmerEquiv 4).symm code4_1), sub_self,
    mul_zero] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (WitnessData.deltaClassical720_ne_zero q.1 q.2 n) h.symm

/-! ### Consecutive patterns -/

/-- Value of `σ` at a natural-number position. -/
def valAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ := WitnessData.getAt (permList σ) k

/-- `succAbove` on naturals. -/
def shift (x v : ℕ) : ℕ := if v < x then v else v + 1

theorem shift_lt_shift (x u v : ℕ) : shift x u < shift x v ↔ u < v := by
  unfold shift; split_ifs <;> omega

theorem valAt_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    valAt σ k = (σ ⟨k, hk⟩).1 := getAt_permList σ k hk

theorem valAt_insert_zero {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    valAt (insertFirst x τ) 0 = x.1 := by
  rw [valAt_eq _ 0 (Nat.succ_pos n)]
  exact congrArg Fin.val (insertFirst_zero x τ)

theorem valAt_insert_succ {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k < n) : valAt (insertFirst x τ) (k + 1) = shift x.1 (valAt τ k) := by
  rw [valAt_eq _ (k + 1) (Nat.succ_lt_succ hk), valAt_eq _ k hk]
  exact (congrArg Fin.val (insertFirst_succ x τ ⟨k, hk⟩)).trans
    (succAbove_val n x (τ ⟨k, hk⟩).1 (τ ⟨k, hk⟩).2)

/-- Occurrences of a consecutive pattern as a single sum over window starts. -/
theorem occConsecutive4_sum {n : ℕ} (q : Fin 24) (σ : Equiv.Perm (Fin n)) :
    (occConsecutive (pat4 q) σ : ℤ) = ∑ a : Fin n, if a.1 + 3 < n ∧
      WitnessData.patIdx4 (valAt σ a.1) (valAt σ (a.1 + 1)) (valAt σ (a.1 + 2))
        (valAt σ (a.1 + 3)) = q.1 then (1 : ℤ) else 0 := by
  have hcard : occConsecutive (pat4 q) σ = ((Finset.univ : Finset (Fin n)).filter fun a =>
      a.1 + 3 < n ∧ WitnessData.patIdx4 (valAt σ a.1) (valAt σ (a.1 + 1)) (valAt σ (a.1 + 2))
        (valAt σ (a.1 + 3)) = q.1).card := by
    unfold occConsecutive occGen
    have hv : ∀ (a : Fin n) (k : ℕ), k = a.1 → valAt σ k = (σ a).1 := by
      rintro a k rfl; exact valAt_eq σ a.1 a.2
    apply Finset.card_bij (fun idx _ => idx 0)
    · intro idx hidx
      have h := (isOccGen4_iff q _ σ idx).mp (Finset.mem_filter.mp hidx).2
      obtain ⟨_, _, _, hp, h1, h2, h3⟩ := h
      have h1' := h1 rfl
      have h2' := h2 rfl
      have h3' := h3 rfl
      have := (idx 3).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
      rw [hv (idx 0) _ rfl, hv (idx 1) _ (by omega), hv (idx 2) _ (by omega),
        hv (idx 3) _ (by omega)]
      exact hp
    · intro a ha b hb hab
      have h := (isOccGen4_iff q _ σ a).mp (Finset.mem_filter.mp ha).2
      have h' := (isOccGen4_iff q _ σ b).mp (Finset.mem_filter.mp hb).2
      obtain ⟨_, _, _, _, h1, h2, h3⟩ := h
      obtain ⟨_, _, _, _, k1, k2, k3⟩ := h'
      have h1' := h1 rfl
      have h2' := h2 rfl
      have h3' := h3 rfl
      have k1' := k1 rfl
      have k2' := k2 rfl
      have k3' := k3 rfl
      have h0 : (a 0).1 = (b 0).1 := congrArg Fin.val hab
      funext x
      apply Fin.ext
      fin_cases x
      · exact h0
      · change (a 1).1 = (b 1).1; omega
      · change (a 2).1 = (b 2).1; omega
      · change (a 3).1 = (b 3).1; omega
    · intro a ha
      obtain ⟨hlt, hp⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨![a, ⟨a.1 + 1, by omega⟩, ⟨a.1 + 2, by omega⟩, ⟨a.1 + 3, by omega⟩],
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isOccGen4_iff q _ σ _).mpr ?_⟩, rfl⟩
      rw [valAt_eq σ _ a.2, valAt_eq σ (a.1 + 1) (by omega), valAt_eq σ (a.1 + 2) (by omega),
        valAt_eq σ (a.1 + 3) (by omega)] at hp
      exact ⟨Fin.lt_def.mpr (Nat.lt_succ_self a.1), Fin.lt_def.mpr (Nat.lt_succ_self (a.1 + 1)),
        Fin.lt_def.mpr (Nat.lt_succ_self (a.1 + 2)), hp, fun _ => rfl, fun _ => rfl,
        fun _ => rfl⟩
  rw [hcard, Finset.card_filter]
  push_cast
  rfl

/-- The first window of an inserted permutation, in terms of three leading digits. -/
def firstWindow (n q a b c : ℕ) : ℤ :=
  ∑ x : Fin (n + 1), if WitnessData.patIdx4 x.1 (shift x.1 a) (shift x.1 (shift a b))
    (shift x.1 (shift a (shift b c))) = q then 1 else 0

/-- Digit at a natural-number position. -/
def digAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) : ℕ :=
  (lehmerCodeOf σ ⟨k, hk⟩).1

theorem exists_insertFirst {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)), insertFirst x τ = σ := by
  obtain ⟨⟨x, τ⟩, h⟩ := (insertFirstEquiv n).surjective σ
  exact ⟨x, τ, h⟩

theorem digAt_insert_zero {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    digAt (insertFirst x τ) 0 (Nat.succ_pos n) = x.1 := lehmerCodeOf_insertFirst_zero x τ

theorem digAt_insert_succ {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k < n) : digAt (insertFirst x τ) (k + 1) (Nat.succ_lt_succ hk) = digAt τ k hk :=
  lehmerCodeOf_insertFirst_succ x τ ⟨k, hk⟩

theorem valAt_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : 0 < n) :
    valAt σ 0 = digAt σ 0 h := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, τ, rfl⟩ := exists_insertFirst σ
  rw [valAt_insert_zero, digAt_insert_zero]

theorem valAt_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : 1 < n) :
    valAt σ 1 = shift (digAt σ 0 (by omega)) (digAt σ 1 h) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, τ, rfl⟩ := exists_insertFirst σ
  rw [valAt_insert_succ x τ 0 (by omega), valAt_zero τ (by omega), digAt_insert_zero,
    digAt_insert_succ x τ 0 (by omega)]

theorem valAt_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : 2 < n) :
    valAt σ 2 = shift (digAt σ 0 (by omega)) (shift (digAt σ 1 (by omega)) (digAt σ 2 h)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, τ, rfl⟩ := exists_insertFirst σ
  rw [valAt_insert_succ x τ 1 (by omega), valAt_one τ (by omega), digAt_insert_zero,
    digAt_insert_succ x τ 0 (by omega), digAt_insert_succ x τ 1 (by omega)]

/-- One-step identity for consecutive patterns. -/
theorem sum_insertFirst_occConsecutive4 {n : ℕ} (hn : 3 ≤ n) (q : Fin 24)
    (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1), (occConsecutive (pat4 q) (insertFirst x τ) : ℤ)) =
      ((n : ℤ) + 1) * occConsecutive (pat4 q) τ +
        firstWindow n q.1 (digAt τ 0 (by omega)) (digAt τ 1 (by omega)) (digAt τ 2 hn) := by
  have hx : ∀ x : Fin (n + 1), (occConsecutive (pat4 q) (insertFirst x τ) : ℤ) =
      occConsecutive (pat4 q) τ + if WitnessData.patIdx4 x.1 (shift x.1 (valAt τ 0))
        (shift x.1 (valAt τ 1)) (shift x.1 (valAt τ 2)) = q.1 then (1 : ℤ) else 0 := by
    intro x
    rw [occConsecutive4_sum, Fin.sum_univ_succ, add_comm, occConsecutive4_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro a _
      rw [Fin.val_succ]
      by_cases ha : a.1 + 3 < n
      · have e : ∀ k, a.1 + k < n →
            valAt (insertFirst x τ) (a.1 + 1 + k) = shift x.1 (valAt τ (a.1 + k)) := by
          intro k hk
          rw [show a.1 + 1 + k = a.1 + k + 1 by omega, valAt_insert_succ x τ _ hk]
        rw [show valAt (insertFirst x τ) (a.1 + 1) = shift x.1 (valAt τ a.1) from
          valAt_insert_succ x τ _ a.2, e 1 (by omega), e 2 (by omega), e 3 (by omega),
          patIdx4_congr (shift_lt_shift _ _ _) (shift_lt_shift _ _ _) (shift_lt_shift _ _ _)
            (shift_lt_shift _ _ _) (shift_lt_shift _ _ _) (shift_lt_shift _ _ _)]
        exact if_congr ⟨fun h => ⟨ha, h.2⟩, fun h => ⟨by omega, h.2⟩⟩ rfl rfl
      · rw [if_neg fun h => ha (by have := h.1; omega), if_neg fun h => ha h.1]
    · change (if 0 + 3 < n + 1 ∧ WitnessData.patIdx4 (valAt (insertFirst x τ) 0)
        (valAt (insertFirst x τ) (0 + 1)) (valAt (insertFirst x τ) (1 + 1))
        (valAt (insertFirst x τ) (2 + 1)) = q.1 then (1 : ℤ) else 0) = _
      rw [valAt_insert_zero, valAt_insert_succ x τ 0 (by omega),
        valAt_insert_succ x τ 1 (by omega), valAt_insert_succ x τ 2 (by omega)]
      exact if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, valAt_zero τ (by omega),
    valAt_one τ (by omega), valAt_two τ (by omega)]
  push_cast
  rfl

/-- Fibre sums over `S_5` orbits of a function of three leading digits agree for `n ≥ 5`. -/
theorem three_digit_fiber_eq {n : ℕ} (hn : 5 ≤ n) (g : ℕ → ℕ → ℕ → ℤ)
    (τ₁ τ₂ : Equiv.Perm (Fin 5)) :
    (∑ σ ∈ projPreimage hn (orbitFinset τ₁),
      g (digAt σ 0 (by omega)) (digAt σ 1 (by omega)) (digAt σ 2 (by omega))) =
    ∑ σ ∈ projPreimage hn (orbitFinset τ₂),
      g (digAt σ 0 (by omega)) (digAt σ 1 (by omega)) (digAt σ 2 (by omega)) := by
  rcases Nat.lt_or_ge 5 n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 5 ≤ m := by omega
    rw [sum_projPreimage_succ hm, sum_projPreimage_succ hm]
    refine homomesic_preimage_sum_eq hm (fun τ => ∑ x : Fin (m + 1), _) ?_ τ₁ τ₂
    refine isHomomesicZ_congr (fun τ => ?_) (isHomomesicZ_adj_pair_fn (n := m) ⟨0, by omega⟩
      (show 0 + 1 < m by omega) (fun a b => ∑ x : Fin (m + 1), g x.1 a b))
    apply Finset.sum_congr rfl; intro x _
    rw [digAt_insert_zero, digAt_insert_succ x τ 0 (by omega), digAt_insert_succ x τ 1 (by omega)]
    rfl
  · obtain rfl : n = 5 := by omega
    exact homomesic_preimage_sum_eq hn _ (isHomomesicZ_consec_triple_odd_fn (n := 5) ⟨0, by omega⟩
      (show 0 + 2 < 5 by omega) (by decide) g) τ₁ τ₂

theorem orbitPeriod_five : orbitPeriod 5 = 60 := by decide

def code5_0 : LehmerCode 5 := fun _ => ⟨0, by omega⟩

def code5_1 : LehmerCode 5 :=
  fun j => ⟨if j.1 = 3 then 1 else 0, by have := j.2; split_ifs <;> omega⟩

theorem codeList_code5_0 : codeList code5_0 = [0, 0, 0, 0, 0] := by decide
theorem codeList_code5_1 : codeList code5_1 = [0, 0, 0, 1, 0] := by decide

/-- Consecutive count in length five. -/
def two5 (q : ℕ) (p : List ℕ) : ℕ :=
  ((List.range 5).map fun a => if a + 3 < 5 ∧ WitnessData.patIdx4 (WitnessData.getAt p a)
    (WitnessData.getAt p (a + 1)) (WitnessData.getAt p (a + 2)) (WitnessData.getAt p (a + 3)) = q
    then 1 else 0).sum

theorem consecutive5_data : ∀ q : Fin 24,
    WitnessData.sumScalarOverOrbit (two5 q.1) (WitnessData.orbitPerms 5 60 [0, 0, 0, 0, 0]) ≠
    WitnessData.sumScalarOverOrbit (two5 q.1) (WitnessData.orbitPerms 5 60 [0, 0, 0, 1, 0]) := by
  decide +kernel

theorem occConsecutive4_five (q : Fin 24) (σ : Equiv.Perm (Fin 5)) :
    (occConsecutive (pat4 q) σ : ℤ) = (two5 q.1 (permList σ) : ℤ) := by
  rw [occConsecutive4_sum]
  unfold two5
  rw [listSum_range_eq_finsetSum, sum_range_eq_sum_fin]
  push_cast
  rfl

theorem consecutive4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n)
    (pat : Equiv.Perm (Fin 4)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occConsecutive pat σ : ℤ)) := by
  rcases Nat.lt_or_ge 4 n with h | h
  · have h5 : 5 ≤ n := h
    obtain ⟨q, rfl⟩ := pat4_surjective pat
    intro hf
    have hprod : (∑ σ ∈ projPreimage h5 (orbitFinset ((lehmerEquiv 5).symm code5_0)),
          (occConsecutive (pat4 q) σ : ℤ)) -
        (∑ σ ∈ projPreimage h5 (orbitFinset ((lehmerEquiv 5).symm code5_1)),
          (occConsecutive (pat4 q) σ : ℤ)) =
        (∏ k ∈ Finset.Ico 5 n, ((k : ℤ) + 1)) *
          ((∑ σ ∈ orbitFinset ((lehmerEquiv 5).symm code5_0), (occConsecutive (pat4 q) σ : ℤ)) -
            ∑ σ ∈ orbitFinset ((lehmerEquiv 5).symm code5_1),
              (occConsecutive (pat4 q) σ : ℤ)) := by
      clear hf h hn
      induction n, h5 using Nat.le_induction with
      | base => simp only [projPreimage_refl, Finset.Ico_self, Finset.prod_empty, one_mul]
      | succ k hk ih =>
        rw [sum_projPreimage_succ hk, sum_projPreimage_succ hk, Finset.prod_Ico_succ_top hk]
        simp only [sum_insertFirst_occConsecutive4 (show 3 ≤ k by omega), Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [three_digit_fiber_eq hk (firstWindow k q.1) _ ((lehmerEquiv 5).symm code5_1)]
        linear_combination ((k : ℤ) + 1) * ih
    rw [homomesic_preimage_sum_eq h5 _ hf _ ((lehmerEquiv 5).symm code5_1), sub_self] at hprod
    have hne : (∏ k ∈ Finset.Ico 5 n, ((k : ℤ) + 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k _
      positivity
    have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hprod.symm).resolve_left hne)
    have hs := fun ck => orbit_scalar_sum orbitPeriod_five (two5 q.1)
      (fun σ => (occConsecutive (pat4 q) σ : ℤ)) (occConsecutive4_five q) ck
    rw [hs, hs, codeList_code5_0, codeList_code5_1] at h0
    exact consecutive5_data q (Nat.cast_injective h0)
  · obtain rfl : n = 4 := by omega
    exact not_homomesic_single_at_len (le_refl 4) pat (fun _ => true)

end LehmerHomomesy
