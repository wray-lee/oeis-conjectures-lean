import Proofs.Conj5W_Masks
import Proofs.Conj5W_Color
import Proofs.Conj5W_Cycle

/-!
# α=5 组 G：tour 无 ghost（计划 §Ghost）

`w5_noGhost`：tour 边集在每个切口列 `x+6d+r` 五层各出一条边。
返回态和处处为 3 时由 `w5_runs` 末项直接得到；否则和 2、4 沿 `R x = (x+r)%d` 交替，
和为 2 的段第二步不选边（`w5_return` 第二项）。取相继两个这样的点
`x0`、`x2 = R²x0`，把 `(x0, 第 2 列起)` 到 `(x2, 第 2 列前)` 染 true、其余染 false，
得到满足 `w5Patch` 而非 `w5Solid` 的着色，与 `w5_color` 加 `w5Mono` 矛盾。
-/

namespace Leaper
open Finset

variable {d r : ℕ}

theorem w5Gh_step (k : ℕ) : ((k+1)*r) % d = ((k*r) % d + r) % d := by
  rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

theorem w5Gh_R {x : ℕ} (hx : x < d) (hr : r < d) :
    (x + r) % d = if x + r < d then x + r else x + r - d := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem w5Gh_R_inj {x y : ℕ} (hx : x < d) (hy : y < d) (hr : r < d)
    (h : (x + r) % d = (y + r) % d) : x = y := by
  rw [w5Gh_R hx hr, w5Gh_R hy hr] at h
  split_ifs at h <;> omega

theorem w5Gh_R_ne {x : ℕ} (hx : x < d) (hp : 0 < r) (hr : r < d) : (x + r) % d ≠ x := by
  intro h
  rw [w5Gh_R hx hr] at h
  split_ifs at h <;> omega

theorem w5Gh_R2_ne {x : ℕ} (hx : x < d) (hd : 2 < d) (hp : 0 < r) (hr : r < d)
    (hc : Nat.Coprime r d) : ((x + r) % d + r) % d ≠ x := by
  have h2 : d ≠ 2*r := fun e => by
    have := Nat.Coprime.eq_one_of_dvd hc (Dvd.intro 2 (by omega))
    omega
  intro h
  rw [w5Gh_R (Nat.mod_lt _ (by omega)) hr, w5Gh_R hx hr] at h
  split_ifs at h <;> omega

theorem w5Gh_len2 (x : ℕ) (hx : x < d) : 2 ≤ (w5Specs false d r x).length := by
  rw [w5_specs_len false hx]
  split <;> decide

theorem w5_noGhost (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : w5Edges d r) (h : IsTour (w5Graph d r) E) : w5I d r E := by
  obtain ⟨two, mono⟩ := (w5_cycle hd hp hr hc E).1 h
  obtain ⟨M, hM⟩ := w5_read_exists hp hr E false
  obtain ⟨Z, hZ⟩ := w5_runs hp hr two hM
  have hR : ∀ x, (x + r) % d < d := fun x => Nat.mod_lt _ (by omega)
  have ret : ∀ x < d, (Z x).sum + (Z ((x+r)%d)).sum = 6 ∧
      ((Z x).sum = 2 → decide (d ≤ x+r) = false ∧ (M x)[1]? = some 0) ∧
      ((Z x).sum = 3 → w5Run (w5Steps (decide (d ≤ x+r))).dropLast.dropLast.dropLast
        (Z x) (M x).dropLast.dropLast.dropLast [1,1,1,1,1]) :=
    fun x hx => w5_return (hZ x hx).1 (hZ _ (hR x)).1 (hZ x hx).2.1
  have lo : ∀ x < d, 2 ≤ (Z x).sum := fun x hx => w5G_ends_two (hZ x hx).1
  obtain ⟨T, hTd⟩ : ∃ T : ℕ → ℕ, ∀ k, T k = (Z ((k*r) % d)).sum := ⟨_, fun _ => rfl⟩
  have hT : ∀ k, T k + T (k+1) = 6 := by
    intro k
    rw [hTd, hTd, w5Gh_step k]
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
    obtain ⟨k, ⟨_, hkx⟩, _⟩ := w5_orbit hp hr hc hx
    have e := par k
    rw [hTd, hkx] at e
    split_ifs at e
    · exact Or.inl e
    · exact Or.inr e
  by_cases h3 : T 0 = 3
  · -- clean：每个返回态和为 3。
    have all3 : ∀ x < d, (Z x).sum = 3 := fun x hx => by rcases all x hx with e | e <;> omega
    intro y hy i hi
    have hx : (if r ≤ y then y - r else y + d - r) < d := by split <;> omega
    have hxy : ((if r ≤ y then y - r else y + d - r) + r) % d = y := by
      split
      · rw [show y - r + r = y by omega]; exact Nat.mod_eq_of_lt hy
      · rw [show y + d - r + r = y + d by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hy
    have := (hZ _ hx).2.2 ((ret _ hx).2.2 (all3 _ hx))
    rw [hxy] at this
    exact this i hi
  · -- ghost：和 2、4 交替，构造非恒色的 Patch。
    exfalso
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
      rw [hx2, hx1, hx0, ← w5Gh_step, ← w5Gh_step, ← hTd]; exact hk2
    have n01 : x0 ≠ x1 := fun e => w5Gh_R_ne hx0d hp hr (by rw [← hx1]; exact e.symm)
    have n12 : x1 ≠ x2 := fun e => w5Gh_R_ne hx1d hp hr (by rw [← hx2]; exact e.symm)
    have n02 : x0 ≠ x2 := fun e => w5Gh_R2_ne hx0d hd hp hr hc (by rw [← hx1, ← hx2]; exact e.symm)
    have gap : ∀ x < d, (Z x).sum = 2 → (M x)[1]? = some 0 :=
      fun x hx hs => ((ret x hx).2.1 hs).2
    let F : ℕ → ℕ → ℕ → Bool := fun x k _ =>
      (decide (x = x0) && decide (2 ≤ k)) || decide (x = x1) || (decide (x = x2) && decide (k < 2))
    have patch : w5Patch false d r M F := by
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
      · have hL : 2 ≤ (M x).length := by rw [(hM x hx).1]; exact w5Gh_len2 x hx
        have i1 : decide ((x + r) % d = x1) = decide (x = x0) := by
          rw [hx1, decide_eq_decide]
          exact ⟨w5Gh_R_inj hx hx0d hr, fun e => by rw [e]⟩
        have i2 : decide ((x + r) % d = x2) = decide (x = x1) := by
          rw [hx2, decide_eq_decide]
          exact ⟨w5Gh_R_inj hx hx1d hr, fun e => by rw [e]⟩
        have a1 : decide (2 ≤ (M x).length) = true := decide_eq_true hL
        have a2 : decide ((M x).length < 2) = false := decide_eq_false (by omega)
        simp only [F, i1, i2, a1, a2]
        simp
    obtain ⟨c, hc'⟩ := (w5_color hp hr two.1 hM).1 mono F patch
    have hb0 : decide (d ≤ x0 + r) = false := ((ret x0 hx0d).2.1 s0).1
    have eS : w5Specs false d r x0 = w5Steps false := by simp [w5Specs, hb0]
    have v0 := hc' x0 hx0d 0 (6,5,0) (by rw [eS]; rfl) 0 (by decide)
    have v2 := hc' x0 hx0d 2 (5,6,1) (by rw [eS]; rfl) 0 (by decide)
    have f0 : F x0 0 0 = false := by simp [F, n01, n02]
    have f2 : F x0 2 0 = true := by simp [F]
    rw [f0] at v0
    rw [f2, ← v0] at v2
    exact absurd v2 (by decide)

#print axioms w5_noGhost
end Leaper
