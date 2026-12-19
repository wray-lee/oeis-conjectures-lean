import Proofs.Conj5W_Masks
import Proofs.Conj5W_Color

namespace Leaper
variable {d r : ℕ}

/-- `w5Rep` 的值 < 5（有限表，`decide`）。 -/
private theorem w5RepTab : ∀ (t : Fin 4) (i : Fin 5), w5Rep t i.val < 5 := by decide

private theorem w5Rep_lt (t : Fin 4) (i : ℕ) (hi : i < 5) : w5Rep t i < 5 :=
  w5RepTab t ⟨i, hi⟩

private theorem w5BadTab (a b : Fin 4) (h : a + 2 ≠ b) :
    ∃ f : Fin 5 → Bool,
      (∀ i : Fin 5, f i = f ⟨w5Rep a i.val, w5Rep_lt a i.val i.isLt⟩) ∧
      (∀ i : Fin 5, f i = f ⟨w5Rep b i.val, w5Rep_lt b i.val i.isLt⟩) ∧
      f ⟨w5Free a, by unfold w5Free; split <;> simp⟩ = false ∧
      f ⟨w5Free b, by unfold w5Free; split <;> simp⟩ = false ∧
      f 2 = true := by
  revert a b h
  decide

/-- 相容时 `A x` 五行同色（对 `ℕ → Bool` 用有限表，索引 <5）。 -/
private theorem w5JoinPairNat {a b : Fin 4} (h : a + 2 = b) {f : ℕ → Bool}
    (ha : w5Pair a f) (hb : w5Pair b f) : ∀ i < 5, f i = f 1 := by
  have key : ∀ (a b : Fin 4), a + 2 = b → ∀ g : Fin 5 → Bool,
      (∀ i : Fin 5, g i = g ⟨w5Rep a i.val, w5Rep_lt a i.val i.isLt⟩) →
      (∀ i : Fin 5, g i = g ⟨w5Rep b i.val, w5Rep_lt b i.val i.isLt⟩) →
      ∀ i : Fin 5, g i = g 1 := by
    decide +revert
  intro i hi
  let g : Fin 5 → Bool := fun j => f j.val
  have hga : ∀ j : Fin 5, g j = g ⟨w5Rep a j.val, w5Rep_lt a j.val j.isLt⟩ := by
    intro j
    exact ha j.val j.isLt
  have hgb : ∀ j : Fin 5, g j = g ⟨w5Rep b j.val, w5Rep_lt b j.val j.isLt⟩ := by
    intro j
    exact hb j.val j.isLt
  have := key a b h g hga hgb ⟨i, hi⟩
  exact this

private theorem w5JoinGood (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    {W : w5Word d} (h : w5Legal r W) (A : ℕ → ℕ → Bool)
    (p : ∀ x < d, w5Ports (w5At W x) (A x) (A ((x+r)%d))) :
    ∀ x < d, ∀ i < 5, A x i = A 0 1 := by
  have same (x) (hx : x < d) : ∀ i < 5, A x i = A x 1 := by
    let y := (x+(d-r))%d
    have hy : y < d := Nat.mod_lt _ (by omega)
    have e : (y+r)%d = x := by
      unfold y
      rw [Nat.mod_add_mod, show x+(d-r)+r = x+d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have b := (p y hy).2.1
    have n := h.2 y hy
    rw [e] at b n
    -- n : w5Compat (w5At W y) (w5At W x), i.e. w5Right (w5At W y) + 2 = w5Left (w5At W x)
    unfold w5Compat at n
    exact w5JoinPairNat n b (p x hx).1
  have step (x) (hx : x < d) : A ((x+r)%d) 1 = A x 1 := by
    have e := (p x hx).2.2
    have hfree : ∀ (t : Fin 4), w5Free t < 5 := by
      intro t; unfold w5Free; split <;> simp
    rw [same x hx _ (hfree _),
      same _ (Nat.mod_lt (x+r) (by omega : 0 < d)) _ (hfree _)] at e
    exact e.symm
  have orbit (k : ℕ) : A (k*r%d) 1 = A 0 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.mod_add_mod, step _ (Nat.mod_lt _ (by omega)), ih]
  intro x hx i hi
  obtain ⟨k,⟨_,e⟩,_⟩ := w5_orbit hp hr hc hx
  exact (same x hx i hi).trans (e ▸ orbit k)

/-- 只给坏接口的配对染色：坏切口处为见证 `g`（两 Free 为 false、第 2 格 true），
其余全 false；所有贯穿端点（两 Free）都保持 false。 -/
private theorem w5JoinBad (hp : 0 < r) (hr : r < d) (W : w5Word d) {u : ℕ} (hu : u < d)
    (bad : ¬ w5Compat (w5At W u) (w5At W ((u+r)%d))) :
    ∃ A : ℕ → ℕ → Bool, (∀ x < d, w5Ports (w5At W x) (A x) (A ((x+r)%d))) ∧
      A ((u+r)%d) (w5Free (w5Left (w5At W ((u+r)%d)))) = false ∧
      A ((u+r)%d) 2 = true := by
  classical
  let y := (u+r)%d
  have hy : y < d := Nat.mod_lt _ (by omega : 0 < d)
  have hne : w5Right (w5At W u) + 2 ≠ w5Left (w5At W y) := bad
  obtain ⟨g5, hgpa, hgpb, hgfa, hgfb, hg2⟩ := w5BadTab _ _ hne
  let g : ℕ → Bool := fun i => if h : i < 5 then g5 ⟨i, h⟩ else false
  have hg_apply : ∀ i (hi : i < 5), g i = g5 ⟨i, hi⟩ := fun i hi => dif_pos hi
  -- 说明：g 在 0..4 上与 g5 一致；Pair 只需 <5。
  have hgpairR : w5Pair (w5Right (w5At W u)) g := by
    intro i hi
    rw [hg_apply i hi, hg_apply (w5Rep (w5Right (w5At W u)) i) (w5Rep_lt _ i hi)]
    exact hgpa ⟨i, hi⟩
  have hgpairL : w5Pair (w5Left (w5At W y)) g := by
    intro i hi
    rw [hg_apply i hi, hg_apply (w5Rep (w5Left (w5At W y)) i) (w5Rep_lt _ i hi)]
    exact hgpb ⟨i, hi⟩
  have hgfreeR : g (w5Free (w5Right (w5At W u))) = false := by
    have hf : w5Free (w5Right (w5At W u)) < 5 := by unfold w5Free; split <;> simp
    rw [hg_apply _ hf]; exact hgfa
  have hgfreeL : g (w5Free (w5Left (w5At W y))) = false := by
    have hf : w5Free (w5Left (w5At W y)) < 5 := by unfold w5Free; split <;> simp
    rw [hg_apply _ hf]; exact hgfb
  have hg2' : g 2 = true := by rw [hg_apply 2 (by decide)]; exact hg2
  let A (x i : ℕ) := if x = y then g i else false
  have hAy : A y = g := funext fun i => by simp [A]
  have hinj : ∀ x < d, (x+r)%d = y → x = u := by
    intro x hx hR
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' r
      (show x+r ≡ u+r [MOD d] from hR)) hx hu
  have hne_y : (y+r)%d ≠ y := by
    intro hcon
    have hle : r < d := hr
    have hr0 : r = 0 := by
      have e1 : (y+r) % d = y % d := by rw [hcon, Nat.mod_eq_of_lt hy]
      have e2 : y + r ≡ y [MOD d] := e1
      have e3 : r ≡ 0 [MOD d] := Nat.ModEq.add_left_cancel' y e2
      have e4 : r % d = 0 % d := e3
      rw [Nat.mod_eq_of_lt hle, Nat.zero_mod] at e4
      exact e4
    omega
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    have hAy_left : w5Pair (w5Left (w5At W x)) (A x) := by
      by_cases hx2 : x = y
      · subst hx2; rw [hAy]; exact hgpairL
      · intro i hi; simp [A, hx2]
    have hAy_right : w5Pair (w5Right (w5At W x)) (A ((x+r)%d)) := by
      by_cases hR : (x+r)%d = y
      · have ex := hinj x hx hR
        subst x
        rw [show A ((u+r)%d) = A y from rfl, hAy]
        exact hgpairR
      · intro i hi; simp [A, hR]
    refine ⟨hAy_left, hAy_right, ?_⟩
    by_cases hx2 : x = y
    · subst hx2
      have e1 : A y (w5Free (w5Left (w5At W y))) = false := by rw [hAy]; exact hgfreeL
      have e2 : A ((y+r)%d) (w5Free (w5Right (w5At W y))) = false := by
        simp [A, hne_y]
      rw [e1, e2]
    · by_cases hR : (x+r)%d = y
      · have ex := hinj x hx hR
        subst x
        have e1 : A u (w5Free (w5Left (w5At W u))) = false := by simp [A, hx2]
        have e2 : A ((u+r)%d) (w5Free (w5Right (w5At W u))) = false := by
          rw [show A ((u+r)%d) = A y from rfl, hAy]; exact hgfreeR
        rw [e1, e2]
      · have e1 : A x (w5Free (w5Left (w5At W x))) = false := by simp [A, hx2]
        have e2 : A ((x+r)%d) (w5Free (w5Right (w5At W x))) = false := by simp [A, hR]
        rw [e1, e2]
  · rw [hAy]; exact hgfreeL
  · rw [hAy]; exact hg2'

theorem w5_join (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (W : w5Word d) (E : w5Edges d r) (h : w5Shape r W) (he : w5RepE r W E) :
    w5Mono d r E ↔ w5Legal r W := by
  have spec (x) (hx : x < d) : w5Specs true d r x = w5Shift (decide (w5At W x = 126)) := by
    have e : decide (w5At W x = 126) = decide (d ≤ x+r) := by
      apply Bool.eq_iff_iff.mpr; simpa using h x hx
    rw [e]; rfl
  rw [w5_color hp hr he.1 (t:=true) (M:=fun x => w5Masks (w5At W x)) (w5_rep_reads hp hr h he)]
  constructor
  · intro solid
    refine ⟨h,?_⟩
    intro u hu
    by_contra bad
    obtain ⟨A,pa,hfreeL,h2⟩ := w5JoinBad hp hr W hu bad
    choose f hf using fun x hx => w5_extend _ _ _ (pa x hx)
    let F (x : ℕ) := if hx : x < d then f x hx else fun _ _ => false
    have start (x) (hx : x < d) : F x 0 = A x := by
      unfold F; rw [dif_pos hx]; exact (hf x hx).2.1
    have patch : w5Patch true d r (fun x => w5Masks (w5At W x)) F := by
      intro x hx
      rw [spec x hx, start _ (Nat.mod_lt _ (by omega : 0 < d))]
      unfold F; rw [dif_pos hx]
      exact ⟨(hf x hx).1,(hf x hx).2.2⟩
    obtain ⟨c,sc⟩ := solid F patch
    have hy := Nat.mod_lt (u+r) (by omega : 0 < d)
    have a := sc _ hy 0 (5,6,1) rfl
    rw [start _ hy] at a
    have e1 := a 2 (by decide)
    have e2 := a (w5Free (w5Left (w5At W ((u+r)%d)))) (by unfold w5Free; split <;> simp)
    rw [hfreeL] at e2
    rw [h2] at e1
    rw [← e1] at e2
    exact absurd e2 (by decide)
  · intro legal F patch
    have localPorts (x) (hx : x < d) := w5_ports (w5At W x) (F x)
      (by rw [← spec x hx]; exact (patch x hx).1)
    have hports : ∀ x < d, w5Ports (w5At W x) (F x 0) (F ((x+r)%d) 0) := fun x hx => by
      have p := localPorts x hx
      have hlen : (w5Masks (w5At W x)).length = (w5Specs true d r x).length := by
        rw [w5_size (w5At W x)]
        have e : decide (w5At W x = 126) = decide (d ≤ x+r) := by
          apply Bool.eq_iff_iff.mpr; simpa using h x hx
        rw [e]; rfl
      refine ⟨p.1, ?_, ?_⟩
      · have q := p.2.1
        have hp2 : (fun x => w5Masks (w5At W x)) = fun x => w5Masks (w5At W x) := rfl
        have e2 := (patch x hx).2
        rw [hlen] at q
        have : (w5Specs true d r x).length = ((fun x => w5Masks (w5At W x)) x).length := hlen.symm
        rwa [this, e2] at q
      · have q := p.2.2
        have e2 := (patch x hx).2
        rw [hlen] at q
        have : (w5Specs true d r x).length = ((fun x => w5Masks (w5At W x)) x).length := hlen.symm
        rwa [this, e2] at q
    have same := w5JoinGood hp hr hc legal (fun x => F x 0) hports
    refine ⟨F 0 0 1,?_⟩
    intro x hx
    rw [spec x hx]
    apply w5Interior _ _ (by rw [← spec x hx]; exact (patch x hx).1) _
    · intro i hi
      exact same x hx i hi
    · intro i hi
      have hlen : (w5Masks (w5At W x)).length = (w5Specs true d r x).length := by
        rw [w5_size (w5At W x)]
        have e : decide (w5At W x = 126) = decide (d ≤ x+r) := by
          apply Bool.eq_iff_iff.mpr; simpa using h x hx
        rw [e]; rfl
      have hp2 : F x (w5Masks (w5At W x)).length = F ((x+r)%d) 0 := (patch x hx).2
      rw [hp2]
      exact same _ (Nat.mod_lt _ (by omega : 0 < d)) i hi

#print axioms w5_join
end Leaper
