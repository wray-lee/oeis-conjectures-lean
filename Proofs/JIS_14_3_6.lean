/-!
# JIS 14.3.6: the GCD conjecture for the star of David of length 4 is false

Source: R. Flórez, R. A. Higuita, L. Junes, "GCD property of the generalized star of David
in the generalized Hosoya triangle", J. Integer Seq. 17 (2014), Article 14.3.6.

Definitions (source, Section 2): for integers `a, b`, `G_1(a,b) = a`, `G_2(a,b) = b`,
`G_n = G_{n-1} + G_{n-2}`. The star of David of length `l` whose vertex `a_2` has diagonal
coordinates `(m, n)`, `n > 2(l-1)`, has vertices
`a1 = G_{m+(l-1)} G_{n-2(l-1)}`, `a2 = G_m G_n`, `a3 = G_{m+2(l-1)} G_{n-(l-1)}`,
`b1 = G_m G_{n-(l-1)}`, `b2 = G_{m+2(l-1)} G_{n-2(l-1)}`, `b3 = G_{m+(l-1)} G_n`.

Conjecture (source, Section 6): let `d = gcd(a,b)`, `a' = a/d`, `b' = b/d` and `G'` the
generalized Fibonacci sequence of `(a', b')`. Then
`gcd(G'_{m+i}, G'_{n-i}, Q) ≠ Q for i = 0, …, 2(l-1)` iff `gcd(a1,a2,a3) = gcd(b1,b2,b3)`,
"where `Q` depends only on `l`" (the paper tabulates the empirical value `Q = 16` for `l = 4`).

`Conjecture l` states this with `Q` existentially quantified. We restrict `a, b, m` to positive
integers: this only weakens the statement, so `¬ Conjecture 4` refutes the source conjecture
for `l = 4` a fortiori. `Q` ranges over `Nat` (a gcd is a natural number, so a negative `Q`
would make the left side trivially true; it is refuted by the first instance below as well).

Proof: with `a = b = 1` (so `G = G' = F`):
* `(m, n) = (6, 18)` has vertex gcds `32 ≠ 16`, so the left side fails: `Q ∣ D_i` for some
  `i ≤ 6`, where `D_i = gcd(F_{6+i}, F_{18-i}) ∈ {8, 1, 21, 2, 1, 1, 144}`.
* `(m, n) = (7, 17)` has vertex gcds `1 = 1`, so the left side holds; its `D_i` include
  `21` (`i = 1`) and `144` (`i = 5`), so `Q ∤ 21` and `Q ∤ 144`.
Every value `8, 1, 2, 144` divides `144`, and the remaining one is `21`: contradiction.
All numerical facts are checked by `decide` (kernel evaluation, GMP-accelerated `Nat.gcd`).
-/

namespace JIS1436

/-- Generalized Fibonacci number `G_n(a,b)` for `n ≥ 1` via consecutive pairs.
`G a b 0` is a junk value never used by the conjecture (all indices there are `≥ 1`). -/
def pairs (a b : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | k + 1 => let p := pairs a b k; (p.2, p.1 + p.2)

/-- `G a b n = G_n(a,b)`: `pairs a b k = (G_{k+1}, G_{k+2})`. -/
def G (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (pairs a b n).1

theorem G_one (a b : Nat) : G a b 1 = a := rfl
theorem G_two (a b : Nat) : G a b 2 = b := rfl
theorem G_succ_succ (a b n : Nat) : G a b (n + 3) = G a b (n + 2) + G a b (n + 1) := by
  show (pairs a b (n + 2)).1 = (pairs a b (n + 1)).1 + (pairs a b n).1
  simp only [pairs]
  omega

/-- The six vertices of the star of David of length `l` at `(m, n)`. -/
def a1 (a b l m n : Nat) : Nat := G a b (m + (l - 1)) * G a b (n - 2 * (l - 1))
def a2 (a b _l m n : Nat) : Nat := G a b m * G a b n
def a3 (a b l m n : Nat) : Nat := G a b (m + 2 * (l - 1)) * G a b (n - (l - 1))
def b1 (a b l m n : Nat) : Nat := G a b m * G a b (n - (l - 1))
def b2 (a b l m n : Nat) : Nat := G a b (m + 2 * (l - 1)) * G a b (n - 2 * (l - 1))
def b3 (a b l m n : Nat) : Nat := G a b (m + (l - 1)) * G a b n

/-- The conjecture of Section 6 for a fixed length `l`, with `Q` existential. -/
def Conjecture (l : Nat) : Prop :=
  ∃ Q : Nat, ∀ a b m n : Nat, 0 < a → 0 < b → 0 < m → 2 * (l - 1) < n →
    ((∀ i : Nat, i ≤ 2 * (l - 1) →
        Nat.gcd (Nat.gcd (G (a / Nat.gcd a b) (b / Nat.gcd a b) (m + i))
          (G (a / Nat.gcd a b) (b / Nat.gcd a b) (n - i))) Q ≠ Q) ↔
      Nat.gcd (Nat.gcd (a1 a b l m n) (a2 a b l m n)) (a3 a b l m n) =
        Nat.gcd (Nat.gcd (b1 a b l m n) (b2 a b l m n)) (b3 a b l m n))

/-- Sanity check against the source: `G_n(1,1) = F_n`, and the printed `l = 3` example
`(m, n) = (8, 16)` has `a`-vertices `7920, 20727, 54288` and `b`-vertices `7917, 20736, 54285`. -/
example : (List.range 9).map (G 1 1) = [0, 1, 1, 2, 3, 5, 8, 13, 21] := by decide +kernel
example : (a1 1 1 3 8 16, a2 1 1 3 8 16, a3 1 1 3 8 16) = (7920, 20727, 54288) := by decide +kernel
example : (b1 1 1 3 8 16, b2 1 1 3 8 16, b3 1 1 3 8 16) = (7917, 20736, 54285) := by decide +kernel

/-- `(6, 18)` with `a = b = 1`: vertex gcds `32` and `16`. -/
theorem differ :
    Nat.gcd (Nat.gcd (a1 1 1 4 6 18) (a2 1 1 4 6 18)) (a3 1 1 4 6 18) = 32 ∧
    Nat.gcd (Nat.gcd (b1 1 1 4 6 18) (b2 1 1 4 6 18)) (b3 1 1 4 6 18) = 16 := by decide +kernel

/-- `(7, 17)` with `a = b = 1`: both vertex gcds are `1`. -/
theorem equal :
    Nat.gcd (Nat.gcd (a1 1 1 4 7 17) (a2 1 1 4 7 17)) (a3 1 1 4 7 17) = 1 ∧
    Nat.gcd (Nat.gcd (b1 1 1 4 7 17) (b2 1 1 4 7 17)) (b3 1 1 4 7 17) = 1 := by decide +kernel

theorem not_conjecture_four : ¬ Conjecture 4 := by
  rintro ⟨Q, hQ⟩
  have e : 1 / Nat.gcd 1 1 = 1 := by decide +kernel
  have h1 := hQ 1 1 6 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := hQ 1 1 7 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [e] at h1 h3
  have L3 := h3.mpr (by rw [equal.1, equal.2])
  have k : ∀ i, i ≤ 6 → ¬ Q ∣ Nat.gcd (G 1 1 (7 + i)) (G 1 1 (17 - i)) :=
    fun i hi hd => L3 i hi (Nat.gcd_eq_right hd)
  have k1 : ¬ Q ∣ 21 := by
    have := k 1 (by decide +kernel)
    rwa [show Nat.gcd (G 1 1 (7 + 1)) (G 1 1 (17 - 1)) = 21 by decide +kernel] at this
  have k5 : ¬ Q ∣ 144 := by
    have := k 5 (by decide +kernel)
    rwa [show Nat.gcd (G 1 1 (7 + 5)) (G 1 1 (17 - 5)) = 144 by decide +kernel] at this
  apply mt h1.mp (by rw [differ.1, differ.2]; decide)
  intro i hi heq
  have hd : Q ∣ Nat.gcd (G 1 1 (6 + i)) (G 1 1 (18 - i)) := heq ▸ Nat.gcd_dvd_left _ _
  have to144 : ∀ v, v ∣ 144 → Q ∣ v → False := fun v hv hq => k5 (Nat.dvd_trans hq hv)
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact to144 8 (by decide +kernel) (by rwa [show Nat.gcd (G 1 1 (6 + 0)) (G 1 1 (18 - 0)) = 8 by decide +kernel] at hd)
  · exact to144 1 (by decide +kernel) (by rwa [show Nat.gcd (G 1 1 (6 + 1)) (G 1 1 (18 - 1)) = 1 by decide +kernel] at hd)
  · exact k1 (by rwa [show Nat.gcd (G 1 1 (6 + 2)) (G 1 1 (18 - 2)) = 21 by decide +kernel] at hd)
  · exact to144 2 (by decide +kernel) (by rwa [show Nat.gcd (G 1 1 (6 + 3)) (G 1 1 (18 - 3)) = 2 by decide +kernel] at hd)
  · exact to144 1 (by decide +kernel) (by rwa [show Nat.gcd (G 1 1 (6 + 4)) (G 1 1 (18 - 4)) = 1 by decide +kernel] at hd)
  · exact to144 1 (by decide +kernel) (by rwa [show Nat.gcd (G 1 1 (6 + 5)) (G 1 1 (18 - 5)) = 1 by decide +kernel] at hd)
  · exact to144 144 (by decide +kernel) (by rwa [show Nat.gcd (G 1 1 (6 + 6)) (G 1 1 (18 - 6)) = 144 by decide +kernel] at hd)

/-! ## The same argument for `l = 5, 6, 7`, via a checked certificate

A certificate for `l` is one instance `(a, b, m, n)` whose vertex gcds differ, together with,
for each `i ≤ 2(l-1)`, an instance `(a, b, m₂, n₂)` with equal vertex gcds and an index
`j ≤ 2(l-1)` such that `D_i(m, n) ∣ D_j(m₂, n₂)`. Then no `Q` works: the left side fails at
`(m, n)`, so `Q ∣ D_i(m, n)` for some `i`, hence `Q ∣ D_j(m₂, n₂)`, contradicting the left side,
which must hold at `(m₂, n₂)`. -/

/-- Endpoint gcd `gcd(G'_{m+i}, G'_{n-i})` with `G'` built from `(a/d, b/d)`. -/
def Dp (a b m n i : Nat) : Nat :=
  Nat.gcd (G (a / Nat.gcd a b) (b / Nat.gcd a b) (m + i)) (G (a / Nat.gcd a b) (b / Nat.gcd a b) (n - i))

/-- The vertex gcd condition `gcd(a1,a2,a3) = gcd(b1,b2,b3)`. -/
abbrev VEq (a b l m n : Nat) : Prop :=
  Nat.gcd (Nat.gcd (a1 a b l m n) (a2 a b l m n)) (a3 a b l m n) =
    Nat.gcd (Nat.gcd (b1 a b l m n) (b2 a b l m n)) (b3 a b l m n)

def killOK (a b l m n i : Nat) : Option (Nat × Nat × Nat) → Bool
  | some (m₂, n₂, j) =>
    decide (0 < m₂) && decide (2 * (l - 1) < n₂) && decide (j ≤ 2 * (l - 1)) &&
      decide (VEq a b l m₂ n₂) && decide (Dp a b m n i ∣ Dp a b m₂ n₂ j)
  | none => false

def certOK (a b l m n : Nat) (w : List (Nat × Nat × Nat)) : Bool :=
  decide (0 < a) && decide (0 < b) && decide (0 < m) && decide (2 * (l - 1) < n) &&
    decide (¬ VEq a b l m n) && (List.range (2 * (l - 1) + 1)).all (fun i => killOK a b l m n i w[i]?)

theorem not_conjecture_of_cert (a b l m n : Nat) (w : List (Nat × Nat × Nat))
    (h : certOK a b l m n w = true) : ¬ Conjecture l := by
  rintro ⟨Q, hQ⟩
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hm⟩, hn⟩, hdiff⟩, hall⟩ := h
  apply mt (hQ a b m n ha hb hm hn).mp hdiff
  intro i hi heq
  have hQi : Q ∣ Dp a b m n i := heq ▸ Nat.gcd_dvd_left _ _
  have hk := hall i (by omega)
  cases hw : w[i]? with
  | none => rw [hw] at hk; simp [killOK] at hk
  | some t =>
    obtain ⟨m₂, n₂, j⟩ := t
    rw [hw] at hk
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨hm₂, hn₂⟩, hj⟩, heq₂⟩, hdvd⟩ := hk
    exact (hQ a b m₂ n₂ ha hb hm₂ hn₂).mpr heq₂ j hj (Nat.gcd_eq_right (Nat.dvd_trans hQi hdvd))

theorem not_conjecture_five : ¬ Conjecture 5 :=
  not_conjecture_of_cert 1 1 5 48 64
    [(8,24,8), (1,13,6), (1,9,0), (1,9,0), (1,11,3), (1,9,0), (1,9,0), (1,9,0), (49,63,7)]
    (by decide +kernel)

theorem not_conjecture_six : ¬ Conjecture 6 :=
  not_conjecture_of_cert 2 1 6 46 66
    [(1,11,5), (1,11,0), (1,11,0), (1,11,0), (1,11,0), (1,11,0), (1,11,0), (1,11,0), (1,11,0),
      (1,11,0), (47,65,9)]
    (by decide +kernel)

theorem not_conjecture_seven : ¬ Conjecture 7 :=
  not_conjecture_of_cert 1 1 7 12 36
    [(1,23,11), (1,13,0), (1,13,0), (1,14,2), (4,28,12), (1,13,0), (1,17,5), (1,13,0), (1,15,3),
      (1,14,2), (1,13,0), (1,13,0), (13,35,11)]
    (by decide +kernel)

/-- The certificate route also reproduces `l = 4`. -/
theorem not_conjecture_four' : ¬ Conjecture 4 :=
  not_conjecture_of_cert 1 1 4 6 18
    [(1,11,5), (1,7,0), (2,14,6), (1,8,2), (1,7,0), (1,7,0), (7,17,5)]
    (by decide +kernel)

end JIS1436
