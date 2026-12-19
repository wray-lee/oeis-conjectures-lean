import Proofs.Conj3W_Masks
import Proofs.Conj3W_Color

namespace Leaper
variable {d r : ℕ}

private theorem w3JoinPair {a b : Bool} {f : ℕ → Bool} (ne : a ≠ b)
    (ha : w3Pair a f) (hb : w3Pair b f) : ∀ i < 3, f i = f 1 := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    cases a <;> cases b <;> simp [w3Pair] at ne ha hb ⊢ <;> first | exact ha.symm | exact hb.symm

private theorem w3JoinGood (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    {W : w3Word d} (h : w3Legal r W) (A : ℕ → ℕ → Bool)
    (p : ∀ x < d, w3Ports (w3At W x) (A x) (A ((x+r)%d))) :
    ∀ x < d, ∀ i < 3, A x i = A 0 1 := by
  have same (x) (hx : x < d) : ∀ i < 3, A x i = A x 1 := by
    let y := (x+(d-r))%d
    have hy : y < d := Nat.mod_lt _ (by omega)
    have e : (y+r)%d = x := by
      unfold y
      rw [Nat.mod_add_mod, show x+(d-r)+r = x+d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have b := (p y hy).2.1
    have n := h.2 y hy
    rw [e] at b n
    exact w3JoinPair n b (p x hx).1
  have step (x) (hx : x < d) : A ((x+r)%d) 1 = A x 1 := by
    have e := (p x hx).2.2
    rw [same x hx _ (by unfold w3Free; split <;> decide),
      same _ (Nat.mod_lt (x+r) (by omega : 0 < d)) _ (by unfold w3Free; split <;> decide)] at e
    exact e.symm
  have orbit (k : ℕ) : A (k*r%d) 1 = A 0 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.mod_add_mod, step _ (Nat.mod_lt _ (by omega)), ih]
  intro x hx i hi
  obtain ⟨k,⟨_,e⟩,_⟩ := w3_orbit hp hr hc hx
  exact (same x hx i hi).trans (e ▸ orbit k)

-- 只给坏接口的配对染色，所有贯穿路径的端点保持 false。
private theorem w3JoinBad (hr : r < d) (W : w3Word d) {u : ℕ} (hu : u < d)
    (bad : w3Right (w3At W u) = w3Left (w3At W ((u+r)%d))) :
    ∃ A : ℕ → ℕ → Bool, (∀ x < d, w3Ports (w3At W x) (A x) (A ((x+r)%d))) ∧
      A ((u+r)%d) 1 ≠ A ((u+r)%d) (w3Free (w3Right (w3At W u))) := by
  let y := (u+r)%d
  let t := w3Right (w3At W u)
  let A (x i : ℕ) := if x = y then decide (i ≠ w3Free t) else false
  have mark (x : ℕ) (b : Bool) (e : x = y → b = t) :
      w3Pair b (A x) ∧ A x (w3Free b) = false := by
    by_cases a : x = y
    · rw [e a]; unfold w3Pair A; rw [if_pos a, if_pos a, if_pos a]; cases t <;> decide
    · simp [A,a,w3Pair]
  refine ⟨A,?_,?_⟩
  · intro x hx
    obtain ⟨l,fl⟩ := mark x (w3Left (w3At W x)) (fun e => by rw [e]; exact bad.symm)
    obtain ⟨b,fb⟩ := mark ((x+r)%d) (w3Right (w3At W x)) (fun e => by
      have ex := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' r
        (show x+r ≡ u+r [MOD d] from e)) hx hu
      rw [ex])
    exact ⟨l,b,fl.trans fb.symm⟩
  · change A y 1 ≠ A y (w3Free t)
    unfold A
    rw [if_pos rfl, if_pos rfl]
    cases t <;> decide

theorem w3_join (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (W : w3Word d) (E : w3Edges d r) (h : w3Shape r W) (he : w3Rep r W E) :
    w3Mono d r E ↔ w3Legal r W := by
  have spec (x) (hx : x < d) : w3Specs true d r x = w3Shift (decide (w3At W x = 10)) := by
    have e : decide (w3At W x = 10) = decide (d ≤ x+r) := by
      apply Bool.eq_iff_iff.mpr; simpa using h x hx
    rw [e]; rfl
  rw [w3_color hp hr he.1 (t:=true) (M:=fun x => w3Masks (w3At W x)) (w3_rep_reads hp hr h he)]
  constructor
  · intro solid
    refine ⟨h,?_⟩
    intro u hu bad
    obtain ⟨A,pa,ne⟩ := w3JoinBad hr W hu bad
    choose f hf using fun x hx => w3_extend _ _ _ (pa x hx)
    let F (x : ℕ) := if hx : x < d then f x hx else fun _ _ => false
    have start (x) (hx : x < d) : F x 0 = A x := by
      unfold F; rw [dif_pos hx]; exact (hf x hx).2.1
    have patch : w3Patch d r true (fun x => w3Masks (w3At W x)) F := by
      intro x hx
      rw [spec x hx, start _ (Nat.mod_lt _ (by omega))]
      unfold F; rw [dif_pos hx]
      exact ⟨(hf x hx).1,(hf x hx).2.2⟩
    obtain ⟨c,sc⟩ := solid F patch
    have hy := Nat.mod_lt (u+r) (by omega : 0 < d)
    have a := sc _ hy 0 (3,4,1) rfl
    rw [start _ hy] at a
    exact ne ((a 1 (by decide)).trans (a _ (by change w3Free _ < 3; unfold w3Free; split <;> decide)).symm)
  · intro legal F patch
    have localPorts (x) (hx : x < d) := w3_ports (w3At W x) (F x)
      (by rw [← spec x hx]; exact (patch x hx).1)
    have same := w3JoinGood hp hr hc legal (fun x => F x 0) (by
      intro x hx
      have p := (localPorts x hx).1
      rw [(patch x hx).2] at p
      exact p)
    refine ⟨F 0 0 1,?_⟩
    intro x hx
    rw [spec x hx]
    apply (localPorts x hx).2 _ (same x hx)
    rw [(patch x hx).2]
    exact same _ (Nat.mod_lt _ (by omega))

#print axioms w3_join
end Leaper
