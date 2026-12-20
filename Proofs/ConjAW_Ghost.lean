import Proofs.ConjAW_Color
import Proofs.ConjAW_Cycle

namespace ConjAW

/-!
No ghosts for general A. The four pure-arithmetic lemmas for the R family are transported
verbatim (independent of A, already proved); the statement of `noGhostW` is generalised:
the out-degree at the first `cutWidth` layers of the cut column `shiftCol 0` is 1, that is,
`Graph.IW`. The return total 6 and the middle position `L-(A-2)` follow `Return.returnW`.
-/

open Finset SimpleGraph
open Leaper

variable {A d r : ℕ}

theorem gh_step (k : ℕ) : ((k + 1) * r) % d = ((k * r) % d + r) % d := by
  rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

theorem gh_R {x : ℕ} (hx : x < d) (hr : r < d) :
    (x + r) % d = if x + r < d then x + r else x + r - d := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem gh_R_inj {x y : ℕ} (hx : x < d) (hy : y < d) (hr : r < d)
    (h : (x + r) % d = (y + r) % d) : x = y := by
  rw [gh_R hx hr, gh_R hy hr] at h
  split_ifs at h <;> omega

theorem gh_R_ne {x : ℕ} (hx : x < d) (hp : 0 < r) (hr : r < d) : (x + r) % d ≠ x := by
  intro h
  rw [gh_R hx hr] at h
  split_ifs at h <;> omega

theorem gh_R2_ne {x : ℕ} (hx : x < d) (hd : 2 < d) (hp : 0 < r) (hr : r < d)
    (hc : Nat.Coprime r d) : ((x + r) % d + r) % d ≠ x := by
  have h2 : d ≠ 2 * r := fun e => by
    have := Nat.Coprime.eq_one_of_dvd hc (Dvd.intro 2 (by omega))
    omega
  intro h
  rw [gh_R (Nat.mod_lt _ (by omega)) hr, gh_R hx hr] at h
  split_ifs at h <;> omega

theorem gh_len2 {A d r x : ℕ} (hA : 2 ≤ A) (hx : x < d) :
    2 ≤ (segSpecs A (decide (d ≤ x + r))).length := by
  rw [segSpecs_length A hA]
  split <;> simp <;> omega

/-- Tours have no ghost (corresponding to `w5_noGhost`): the conclusion is `IW`. The skeleton
is the same as in the source (total 3 all-ones branch / totals 2 and 4 alternating construction,
contradicting the patch and `colorW`); the source specifications `(5,6,1)/(6,5,0)` are replaced
by the specifications of the first two columns of the shift segment, with layer bound
`cutWidth A`; it depends on `Return.returnW`, `Masks.runsW`, and `Color.colorW`. -/
theorem noGhostW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : edgesW A d r) (h : IsTour (graphW A d r) E) : IW A d r E := by
  obtain ⟨two, mono⟩ := (cycleW hA hd hp hr hc E).1 h
  obtain ⟨M, hM⟩ := reads_exists hp hr E false
  obtain ⟨Z, hZ⟩ := runsW hA hp hr two hM
  have hR : ∀ x, (x + r) % d < d := fun x => Nat.mod_lt _ (by omega)
  have ret (x : ℕ) (hx : x < d) := returnW hA (hZ x hx).1 (hZ _ (hR x)).1 (hZ x hx).2.1
  have lo : ∀ x < d, 2 ≤ (Z x).sum := fun x hx => endsW_two hA (hZ x hx).1
  obtain ⟨T, hTd⟩ : ∃ T : ℕ → ℕ, ∀ k, T k = (Z ((k*r) % d)).sum := ⟨_, fun _ => rfl⟩
  have hT : ∀ k, T k + T (k+1) = 6 := by
    intro k
    rw [hTd, hTd, gh_step k]
    exact (ret _ (Nat.mod_lt _ (by omega))).1
  have par : ∀ k, T k = if k % 2 = 0 then T 0 else 6 - T 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hT k
      have h0 : T 0 + T 1 = 6 := hT 0
      split_ifs at ih ⊢ <;> omega
  have T0 : T 0 = (Z 0).sum := by rw [hTd, Nat.zero_mul, Nat.zero_mod]
  have T1 : T 1 = (Z r).sum := by rw [hTd, Nat.one_mul, Nat.mod_eq_of_lt hr]
  have all : ∀ x < d, (Z x).sum = T 0 ∨ (Z x).sum = 6 - T 0 := by
    intro x hx
    obtain ⟨k, ⟨_, hkx⟩, _⟩ := orbitW (A := A) hp hr hc hx
    have e := par k
    rw [hTd, hkx] at e
    split_ifs at e
    · exact Or.inl e
    · exact Or.inr e
  by_cases h3 : T 0 = 3
  ·
    have all3 : ∀ x < d, (Z x).sum = 3 := fun x hx => by rcases all x hx with e | e <;> omega
    exact fun x hx => (hZ x hx).2.2 ((ret x hx).2.2 (all3 x hx))
  · exfalso
    have h24 : T 0 = 2 ∨ T 0 = 4 := by
      have a := lo 0 (by omega)
      have b := lo r hr
      have c : T 0 + T 1 = 6 := hT 0
      rw [← T0] at a; rw [← T1] at b
      omega
    obtain ⟨k0, hk0⟩ : ∃ k0, T k0 = 2 := by
      rcases h24 with e | e
      · exact ⟨0, e⟩
      · exact ⟨1, by have : T 0 + T 1 = 6 := hT 0; omega⟩
    have hk2 : T (k0+2) = 2 := by
      have a := par k0; have b := par (k0+2)
      rw [show (k0+2) % 2 = k0 % 2 by omega] at b
      omega
    obtain ⟨x0, hx0, hx0d⟩ : ∃ x0, x0 = (k0*r) % d ∧ x0 < d := ⟨_, rfl, Nat.mod_lt _ (by omega)⟩
    obtain ⟨x1, hx1⟩ : ∃ x1, x1 = (x0 + r) % d := ⟨_, rfl⟩
    obtain ⟨x2, hx2⟩ : ∃ x2, x2 = (x1 + r) % d := ⟨_, rfl⟩
    have hx1d : x1 < d := hx1 ▸ hR x0
    have s0 : (Z x0).sum = 2 := by rw [hx0, ← hTd]; exact hk0
    have s2 : (Z x2).sum = 2 := by
      rw [hx2, hx1, hx0, ← gh_step, ← gh_step, ← hTd]; exact hk2
    have n01 : x0 ≠ x1 := fun e => gh_R_ne hx0d hp hr (by rw [← hx1]; exact e.symm)
    have n12 : x1 ≠ x2 := fun e => gh_R_ne hx1d hp hr (by rw [← hx2]; exact e.symm)
    have n02 : x0 ≠ x2 := fun e => gh_R2_ne hx0d hd hp hr hc (by rw [← hx1, ← hx2]; exact e.symm)
    have gap : ∀ x < d, (Z x).sum = 2 → (M x)[1]? = some 0 :=
      fun x hx hs => ((ret x hx).2.1 hs).2
    let F : ℕ → ℕ → ℕ → Bool := fun x k _ =>
      (decide (x = x0) && decide (2 ≤ k)) || decide (x = x1) || (decide (x = x2) && decide (k < 2))
    have patch : patchW A d r false M F := by
      intro x hx
      refine ⟨?_, ?_⟩
      · intro k p m _ hmk i _ s _ hbit
        by_cases hk : k = 1
        · subst hk
          by_cases hA : x = x0 ∨ x = x2
          · have hz : (Z x).sum = 2 := by rcases hA with rfl | rfl <;> assumption
            rw [gap x hx hz] at hmk
            obtain rfl : (0:ℕ) = m := Option.some.inj hmk
            simp at hbit
          · push_neg at hA
            simp [F, hA.1, hA.2]
        · have e1 : decide (2 ≤ k + 1) = decide (2 ≤ k) := by
            simp only [decide_eq_decide]; omega
          have e2 : decide (k + 1 < 2) = decide (k < 2) := by
            simp only [decide_eq_decide]; omega
          simp only [F, e1, e2]
      · have hL : 2 ≤ (M x).length := by rw [(hM x hx).1]; exact gh_len2 (r := r) hA hx
        have i1 : decide ((x + r) % d = x1) = decide (x = x0) := by
          rw [hx1, decide_eq_decide]
          exact ⟨gh_R_inj hx hx0d hr, fun e => by rw [e]⟩
        have i2 : decide ((x + r) % d = x2) = decide (x = x1) := by
          rw [hx2, decide_eq_decide]
          exact ⟨gh_R_inj hx hx1d hr, fun e => by rw [e]⟩
        have a1 : decide (2 ≤ (M x).length) = true := decide_eq_true hL
        have a2 : decide ((M x).length < 2) = false := decide_eq_false (by omega)
        simp only [F, i1, i2, a1, a2]
        simp
    obtain ⟨c, hc'⟩ := (colorW hA hp hr two.1 hM).1 mono F patch
    have hb0 : decide (d ≤ x0 + r) = false := ((ret x0 hx0d).2.1 s0).1
    have eS : specsW A d r false x0 = segSpecs A false := by simp [specsW,hb0]
    have e2 : (segSpecs A false)[2]? = some (specE A) := by
      rw [segSpecs_get_pw hA (by simp; omega),pwSpec_false_mk hA]
      simp
    have v0 := hc' x0 hx0d 0 (specD A) (by rw [eS]; rfl) 0 (by simp [specD])
    have v2 := hc' x0 hx0d 2 (specE A) (by rw [eS]; exact e2) 0 (by simp [specE]; omega)
    have f0 : F x0 0 0 = false := by simp [F, n01, n02]
    have f2 : F x0 2 0 = true := by simp [F]
    rw [f0] at v0
    rw [f2, ← v0] at v2
    exact absurd v2 (by decide)

#print axioms gh_step
#print axioms gh_R_inj
#print axioms gh_R2_ne
#print axioms noGhostW
end ConjAW
