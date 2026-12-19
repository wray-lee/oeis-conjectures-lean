import Proofs.Conj4W_Masks
import Proofs.Conj4W_Color

/-!
# α=4 组 G 的连通接口（计划 §12）

镜像 `Conj3W_Join.lean`，但 α=4 的端口类型是 `Fin 4`（`w4Pair`/`w4Free`/`w4Ports`
在 `Conj4W_Local`），兼容是 `w4Right l + 2 = w4Left m`（`Fin 4` 加法）。
要点：
- 相容的两个 `w4Pair` 强迫五行同色（有限表 `w4PairJoin`，`decide`）。
- 不相容的两个端口有一非常值 `Bool` 着色，两 `Free` 处为 `false`、第 2 格为 `true`
  （有限表 `w4BadTab`，`decide`）；沿 `R` 其余各点全 `false`，桥接等式两边皆 `false`。
- 内部全色用 `Conj4W_Color.w4Interior`（Local 的 `w4_ports` 没有这一项）。
边集实现谓词用 `w4RepE`（`Conj4W_Local.w4Rep` 已被端口重编号占用）。
-/

namespace Leaper
variable {d r : ℕ}

/-- `w4Rep` 的值 < 5（有限表，`decide`）。 -/
private theorem w4RepTab : ∀ (t : Fin 4) (i : Fin 5), w4Rep t i.val < 5 := by decide

private theorem w4Rep_lt (t : Fin 4) (i : ℕ) (hi : i < 5) : w4Rep t i < 5 :=
  w4RepTab t ⟨i, hi⟩

private theorem w4BadTab (a b : Fin 4) (h : a + 2 ≠ b) :
    ∃ f : Fin 5 → Bool,
      (∀ i : Fin 5, f i = f ⟨w4Rep a i.val, w4Rep_lt a i.val i.isLt⟩) ∧
      (∀ i : Fin 5, f i = f ⟨w4Rep b i.val, w4Rep_lt b i.val i.isLt⟩) ∧
      f ⟨w4Free a, by unfold w4Free; split <;> simp⟩ = false ∧
      f ⟨w4Free b, by unfold w4Free; split <;> simp⟩ = false ∧
      f 2 = true := by
  revert a b h
  decide

/-- 相容时 `A x` 五行同色（对 `ℕ → Bool` 用有限表，索引 <5）。 -/
private theorem w4JoinPairNat {a b : Fin 4} (h : a + 2 = b) {f : ℕ → Bool}
    (ha : w4Pair a f) (hb : w4Pair b f) : ∀ i < 5, f i = f 1 := by
  have key : ∀ (a b : Fin 4), a + 2 = b → ∀ g : Fin 5 → Bool,
      (∀ i : Fin 5, g i = g ⟨w4Rep a i.val, w4Rep_lt a i.val i.isLt⟩) →
      (∀ i : Fin 5, g i = g ⟨w4Rep b i.val, w4Rep_lt b i.val i.isLt⟩) →
      ∀ i : Fin 5, g i = g 1 := by
    decide +revert
  intro i hi
  let g : Fin 5 → Bool := fun j => f j.val
  have hga : ∀ j : Fin 5, g j = g ⟨w4Rep a j.val, w4Rep_lt a j.val j.isLt⟩ := by
    intro j
    exact ha j.val j.isLt
  have hgb : ∀ j : Fin 5, g j = g ⟨w4Rep b j.val, w4Rep_lt b j.val j.isLt⟩ := by
    intro j
    exact hb j.val j.isLt
  have := key a b h g hga hgb ⟨i, hi⟩
  exact this

private theorem w4JoinGood (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    {W : w4Word d} (h : w4Legal r W) (A : ℕ → ℕ → Bool)
    (p : ∀ x < d, w4Ports (w4At W x) (A x) (A ((x+r)%d))) :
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
    -- n : w4Compat (w4At W y) (w4At W x), i.e. w4Right (w4At W y) + 2 = w4Left (w4At W x)
    unfold w4Compat at n
    exact w4JoinPairNat n b (p x hx).1
  have step (x) (hx : x < d) : A ((x+r)%d) 1 = A x 1 := by
    have e := (p x hx).2.2
    have hfree : ∀ (t : Fin 4), w4Free t < 5 := by
      intro t; unfold w4Free; split <;> simp
    rw [same x hx _ (hfree _),
      same _ (Nat.mod_lt (x+r) (by omega : 0 < d)) _ (hfree _)] at e
    exact e.symm
  have orbit (k : ℕ) : A (k*r%d) 1 = A 0 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.mod_add_mod, step _ (Nat.mod_lt _ (by omega)), ih]
  intro x hx i hi
  obtain ⟨k,⟨_,e⟩,_⟩ := w4_orbit hp hr hc hx
  exact (same x hx i hi).trans (e ▸ orbit k)

/-- 只给坏接口的配对染色：坏切口处为见证 `g`（两 Free 为 false、第 2 格 true），
其余全 false；所有贯穿端点（两 Free）都保持 false。 -/
private theorem w4JoinBad (hp : 0 < r) (hr : r < d) (W : w4Word d) {u : ℕ} (hu : u < d)
    (bad : ¬ w4Compat (w4At W u) (w4At W ((u+r)%d))) :
    ∃ A : ℕ → ℕ → Bool, (∀ x < d, w4Ports (w4At W x) (A x) (A ((x+r)%d))) ∧
      A ((u+r)%d) (w4Free (w4Left (w4At W ((u+r)%d)))) = false ∧
      A ((u+r)%d) 2 = true := by
  classical
  let y := (u+r)%d
  have hy : y < d := Nat.mod_lt _ (by omega : 0 < d)
  have hne : w4Right (w4At W u) + 2 ≠ w4Left (w4At W y) := bad
  obtain ⟨g5, hgpa, hgpb, hgfa, hgfb, hg2⟩ := w4BadTab _ _ hne
  let g : ℕ → Bool := fun i => if h : i < 5 then g5 ⟨i, h⟩ else false
  have hg_apply : ∀ i (hi : i < 5), g i = g5 ⟨i, hi⟩ := fun i hi => dif_pos hi
  -- 说明：g 在 0..4 上与 g5 一致；Pair 只需 <5。
  have hgpairR : w4Pair (w4Right (w4At W u)) g := by
    intro i hi
    rw [hg_apply i hi, hg_apply (w4Rep (w4Right (w4At W u)) i) (w4Rep_lt _ i hi)]
    exact hgpa ⟨i, hi⟩
  have hgpairL : w4Pair (w4Left (w4At W y)) g := by
    intro i hi
    rw [hg_apply i hi, hg_apply (w4Rep (w4Left (w4At W y)) i) (w4Rep_lt _ i hi)]
    exact hgpb ⟨i, hi⟩
  have hgfreeR : g (w4Free (w4Right (w4At W u))) = false := by
    have hf : w4Free (w4Right (w4At W u)) < 5 := by unfold w4Free; split <;> simp
    rw [hg_apply _ hf]; exact hgfa
  have hgfreeL : g (w4Free (w4Left (w4At W y))) = false := by
    have hf : w4Free (w4Left (w4At W y)) < 5 := by unfold w4Free; split <;> simp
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
    have hAy_left : w4Pair (w4Left (w4At W x)) (A x) := by
      by_cases hx2 : x = y
      · subst hx2; rw [hAy]; exact hgpairL
      · intro i hi; simp [A, hx2]
    have hAy_right : w4Pair (w4Right (w4At W x)) (A ((x+r)%d)) := by
      by_cases hR : (x+r)%d = y
      · have ex := hinj x hx hR
        subst x
        rw [show A ((u+r)%d) = A y from rfl, hAy]
        exact hgpairR
      · intro i hi; simp [A, hR]
    refine ⟨hAy_left, hAy_right, ?_⟩
    by_cases hx2 : x = y
    · subst hx2
      have e1 : A y (w4Free (w4Left (w4At W y))) = false := by rw [hAy]; exact hgfreeL
      have e2 : A ((y+r)%d) (w4Free (w4Right (w4At W y))) = false := by
        simp [A, hne_y]
      rw [e1, e2]
    · by_cases hR : (x+r)%d = y
      · have ex := hinj x hx hR
        subst x
        have e1 : A u (w4Free (w4Left (w4At W u))) = false := by simp [A, hx2]
        have e2 : A ((u+r)%d) (w4Free (w4Right (w4At W u))) = false := by
          rw [show A ((u+r)%d) = A y from rfl, hAy]; exact hgfreeR
        rw [e1, e2]
      · have e1 : A x (w4Free (w4Left (w4At W x))) = false := by simp [A, hx2]
        have e2 : A ((x+r)%d) (w4Free (w4Right (w4At W x))) = false := by simp [A, hR]
        rw [e1, e2]
  · rw [hAy]; exact hgfreeL
  · rw [hAy]; exact hg2'

theorem w4_join (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (W : w4Word d) (E : w4Edges d r) (h : w4Shape r W) (he : w4RepE r W E) :
    w4Mono d r E ↔ w4Legal r W := by
  have spec (x) (hx : x < d) : w4Specs true d r x = w4Shift (decide (w4At W x = 35)) := by
    have e : decide (w4At W x = 35) = decide (d ≤ x+r) := by
      apply Bool.eq_iff_iff.mpr; simpa using h x hx
    rw [e]; rfl
  rw [w4_color hp hr he.1 (t:=true) (M:=fun x => w4Masks (w4At W x)) (w4_rep_reads hp hr h he)]
  constructor
  · intro solid
    refine ⟨h,?_⟩
    intro u hu
    by_contra bad
    obtain ⟨A,pa,hfreeL,h2⟩ := w4JoinBad hp hr W hu bad
    choose f hf using fun x hx => w4_extend _ _ _ (pa x hx)
    let F (x : ℕ) := if hx : x < d then f x hx else fun _ _ => false
    have start (x) (hx : x < d) : F x 0 = A x := by
      unfold F; rw [dif_pos hx]; exact (hf x hx).2.1
    have patch : w4Patch true d r (fun x => w4Masks (w4At W x)) F := by
      intro x hx
      rw [spec x hx, start _ (Nat.mod_lt _ (by omega : 0 < d))]
      unfold F; rw [dif_pos hx]
      exact ⟨(hf x hx).1,(hf x hx).2.2⟩
    obtain ⟨c,sc⟩ := solid F patch
    have hy := Nat.mod_lt (u+r) (by omega : 0 < d)
    have a := sc _ hy 0 (5,4,0) rfl
    rw [start _ hy] at a
    have e1 := a 2 (by decide)
    have e2 := a (w4Free (w4Left (w4At W ((u+r)%d)))) (by unfold w4Free; split <;> simp)
    rw [hfreeL] at e2
    rw [h2] at e1
    rw [← e1] at e2
    exact absurd e2 (by decide)
  · intro legal F patch
    have localPorts (x) (hx : x < d) := w4_ports (w4At W x) (F x)
      (by rw [← spec x hx]; exact (patch x hx).1)
    have hports : ∀ x < d, w4Ports (w4At W x) (F x 0) (F ((x+r)%d) 0) := fun x hx => by
      have p := localPorts x hx
      have hlen : (w4Masks (w4At W x)).length = (w4Specs true d r x).length := by
        rw [w4_size (w4At W x)]
        have e : decide (w4At W x = 35) = decide (d ≤ x+r) := by
          apply Bool.eq_iff_iff.mpr; simpa using h x hx
        rw [e]; rfl
      refine ⟨p.1, ?_, ?_⟩
      · have q := p.2.1
        have hp2 : (fun x => w4Masks (w4At W x)) = fun x => w4Masks (w4At W x) := rfl
        have e2 := (patch x hx).2
        rw [hlen] at q
        have : (w4Specs true d r x).length = ((fun x => w4Masks (w4At W x)) x).length := hlen.symm
        rwa [this, e2] at q
      · have q := p.2.2
        have e2 := (patch x hx).2
        rw [hlen] at q
        have : (w4Specs true d r x).length = ((fun x => w4Masks (w4At W x)) x).length := hlen.symm
        rwa [this, e2] at q
    have same := w4JoinGood hp hr hc legal (fun x => F x 0) hports
    refine ⟨F 0 0 1,?_⟩
    intro x hx
    rw [spec x hx]
    apply w4Interior _ _ (by rw [← spec x hx]; exact (patch x hx).1) _
    · intro i hi
      exact same x hx i hi
    · intro i hi
      have hlen : (w4Masks (w4At W x)).length = (w4Specs true d r x).length := by
        rw [w4_size (w4At W x)]
        have e : decide (w4At W x = 35) = decide (d ≤ x+r) := by
          apply Bool.eq_iff_iff.mpr; simpa using h x hx
        rw [e]; rfl
      have hp2 : F x (w4Masks (w4At W x)).length = F ((x+r)%d) 0 := (patch x hx).2
      rw [hp2]
      exact same _ (Nat.mod_lt _ (by omega : 0 < d)) i hi

#print axioms w4_join
end Leaper
