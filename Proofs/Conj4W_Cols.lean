import Proofs.Conj4W_Defs

namespace Leaper

def w4Coord (H v : ℕ) := (v % H, v / H)

theorem w4_coord {H u i : ℕ} (hu : u < H) : w4Coord H (u + H*i) = (u,i) := by
  simp [w4Coord, Nat.add_mul_div_left _ _ (show 0 < H by omega),
    Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]

theorem w4_next {a b u : ℕ} (hu : u < a+b) :
    (u+a) % (a+b) = if b ≤ u then u-b else u+a := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

theorem w4_add {a b v : ℕ} (hp : 0 < a+b) :
    let H := a+b
    let u := v % H
    w4Coord H (v+a) = ((u+a)%H, v/H + if b ≤ u then 1 else 0) := by
  intro H u
  have hu : u < H := Nat.mod_lt _ hp
  have e : u + H*(v/H) = v := Nat.mod_add_div _ _
  have hn : (u+a)%H = if b ≤ u then u-b else u+a := w4_next hu
  have hm := Nat.mod_lt (u+a) hp
  convert w4_coord (i := v/H + if b ≤ u then 1 else 0) hm using 2
  dsimp [H] at *
  rw [Nat.mul_add, hn]
  split <;> simp <;> omega

theorem w4_sub {a b v : ℕ} (hp : 0 < a+b) (hv : b ≤ v) :
    let H := a+b
    let u := v % H
    w4Coord H (v-b) = ((u+a)%H, v/H - if b ≤ u then 0 else 1) := by
  intro H u
  have h := w4_add (v := v) hp
  change w4Coord H (v+a) = ((u+a)%H, v/H + if b ≤ u then 1 else 0) at h
  have e : v+a = v-b+H := by dsimp [H]; omega
  rw [e] at h
  have hp' : 0 < H := hp
  simp only [w4Coord, Nat.add_mod_right, Nat.add_div_right _ hp', Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  change (v-b)/H = v/H - if b ≤ u then 0 else 1
  have hh := h.2
  by_cases c : b ≤ u
  · rw [if_pos c] at hh ⊢
    exact Nat.add_right_cancel hh
  · rw [if_neg c] at hh ⊢
    rw [← Nat.add_zero (v/H), ← hh, Nat.add_sub_cancel]

theorem w4_height {d r u i : ℕ} (hu : u < 7*d+2*r) :
    u + (7*d+2*r)*i < 8*(4*d+r)-d ↔ i < (if u < 3*d then 5 else 4) := by
  by_cases hi : 5 ≤ i
  · have h := Nat.mul_le_mul_left (7*d+2*r) hi
    split <;> omega
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> split <;> omega

def w4Col (d r x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => (w4Col d r x k + (3*d+r)) % (7*d+2*r)

theorem w4_first {d r x : ℕ} (hx : x < d) (hr : r < d) :
    let L := if x+r < d then 7 else 9
    (∀ k, 0 < k → k < L → d ≤ w4Col d r x k) ∧
    w4Col d r x L = (x+r)%d ∧ (x+r)%d < d := by
  intro L
  let f := w4Col d r x
  have step (k : ℕ) (h : f k < 7*d+2*r) :
      f (k+1) = if 4*d+r ≤ f k then f k-(4*d+r) else f k+(3*d+r) := by
    change (f k + (3*d+r)) % (7*d+2*r) = _
    rw [show 7*d+2*r = 3*d+r+(4*d+r) by omega, w4_next (by omega)]
  have e0 : f 0 = x := rfl
  have e1 : f 1 = x+3*d+r := by rw [step 0 (by omega)]; split <;> omega
  have e2 : f 2 = x+6*d+2*r := by rw [step 1 (by omega)]; split <;> omega
  have e3 : f 3 = x+2*d+r := by rw [step 2 (by omega)]; split <;> omega
  have e4 : f 4 = x+5*d+2*r := by rw [step 3 (by omega)]; split <;> omega
  have e5 : f 5 = x+d+r := by rw [step 4 (by omega)]; split <;> omega
  have e6 : f 6 = x+4*d+2*r := by rw [step 5 (by omega)]; split <;> omega
  have e7 : f 7 = x+r := by rw [step 6 (by omega)]; split <;> omega
  have e8 : f 8 = x+3*d+2*r := by rw [step 7 (by omega)]; split <;> omega
  refine ⟨?_, ?_, Nat.mod_lt _ (by omega)⟩
  · intro k hk hl
    change d ≤ f k
    dsimp [L] at hl
    have hk' : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by split at hl <;> omega
    rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> split at hl <;> omega
  · change f (if x+r < d then 7 else 9) = _
    split
    · rw [Nat.mod_eq_of_lt (by omega), e7]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), step 8 (by omega)]
      split <;> omega

#print axioms w4_coord
#print axioms w4_next
#print axioms w4_add
#print axioms w4_sub
#print axioms w4_height
#print axioms w4_first
end Leaper
