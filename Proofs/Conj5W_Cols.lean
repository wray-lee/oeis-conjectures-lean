import Proofs.Conj5W_Defs

namespace Leaper

def w5Coord (H v : ℕ) := (v % H, v / H)

theorem w5_coord {H u i : ℕ} (hu : u < H) : w5Coord H (u + H*i) = (u,i) := by
  simp [w5Coord, Nat.add_mul_div_left _ _ (show 0 < H by omega),
    Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]

theorem w5_next {a b u : ℕ} (hu : u < a+b) :
    (u+a) % (a+b) = if b ≤ u then u-b else u+a := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

theorem w5_add {a b v : ℕ} (hp : 0 < a+b) :
    let H := a+b
    let u := v % H
    w5Coord H (v+a) = ((u+a)%H, v/H + if b ≤ u then 1 else 0) := by
  intro H u
  have hu : u < H := Nat.mod_lt _ hp
  have e : u + H*(v/H) = v := Nat.mod_add_div _ _
  have hn : (u+a)%H = if b ≤ u then u-b else u+a := w5_next hu
  have hm := Nat.mod_lt (u+a) hp
  convert w5_coord (i := v/H + if b ≤ u then 1 else 0) hm using 2
  dsimp [H] at *
  rw [Nat.mul_add, hn]
  split <;> simp <;> omega

theorem w5_sub {a b v : ℕ} (hp : 0 < a+b) (hv : b ≤ v) :
    let H := a+b
    let u := v % H
    w5Coord H (v-b) = ((u+a)%H, v/H - if b ≤ u then 0 else 1) := by
  intro H u
  have h := w5_add (v := v) hp
  change w5Coord H (v+a) = ((u+a)%H, v/H + if b ≤ u then 1 else 0) at h
  have e : v+a = v-b+H := by dsimp [H]; omega
  rw [e] at h
  have hp' : 0 < H := hp
  simp only [w5Coord, Nat.add_mod_right, Nat.add_div_right _ hp', Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  change (v-b)/H = v/H - if b ≤ u then 0 else 1
  have hh := h.2
  by_cases c : b ≤ u
  · rw [if_pos c] at hh ⊢
    exact Nat.add_right_cancel hh
  · rw [if_neg c] at hh ⊢
    rw [← Nat.add_zero (v/H), ← hh, Nat.add_sub_cancel]

theorem w5_height {d r u i : ℕ} (hu : u < 9*d+2*r) :
    u + (9*d+2*r)*i < 10*(5*d+r)-d ↔ i < (if u < 4*d then 6 else 5) := by
  by_cases hi : 6 ≤ i
  · have h := Nat.mul_le_mul_left (9*d+2*r) hi
    split <;> omega
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> split <;> omega

def w5Col (d r x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => (w5Col d r x k + (4*d+r)) % (9*d+2*r)

theorem w5_col_vals {d r x : ℕ} (hx : x < d) (hr : r < d) :
    w5Col d r x 1 = x+4*d+r ∧ w5Col d r x 2 = x+8*d+2*r ∧
    w5Col d r x 3 = x+3*d+r ∧ w5Col d r x 4 = x+7*d+2*r ∧
    w5Col d r x 5 = x+2*d+r ∧ w5Col d r x 6 = x+6*d+2*r ∧
    w5Col d r x 7 = x+d+r ∧ w5Col d r x 8 = x+5*d+2*r ∧
    w5Col d r x 9 = x+r ∧ w5Col d r x 10 = x+4*d+2*r := by
  have step (k : ℕ) (h : w5Col d r x k < 9*d+2*r) :
      w5Col d r x (k+1) = if 5*d+r ≤ w5Col d r x k then w5Col d r x k-(5*d+r) else w5Col d r x k+(4*d+r) := by
    change (w5Col d r x k + (4*d+r)) % (9*d+2*r) = _
    rw [show 9*d+2*r = 4*d+r+(5*d+r) by omega, w5_next (by omega)]
  have e0 : w5Col d r x 0 = x := rfl
  have e1 : w5Col d r x 1 = x+4*d+r := by rw [step 0 (by rw [e0]; omega), e0]; split <;> omega
  have e2 : w5Col d r x 2 = x+8*d+2*r := by rw [step 1 (by omega), e1]; split <;> omega
  have e3 : w5Col d r x 3 = x+3*d+r := by rw [step 2 (by omega), e2]; split <;> omega
  have e4 : w5Col d r x 4 = x+7*d+2*r := by rw [step 3 (by omega), e3]; split <;> omega
  have e5 : w5Col d r x 5 = x+2*d+r := by rw [step 4 (by omega), e4]; split <;> omega
  have e6 : w5Col d r x 6 = x+6*d+2*r := by rw [step 5 (by omega), e5]; split <;> omega
  have e7 : w5Col d r x 7 = x+d+r := by rw [step 6 (by omega), e6]; split <;> omega
  have e8 : w5Col d r x 8 = x+5*d+2*r := by rw [step 7 (by omega), e7]; split <;> omega
  have e9 : w5Col d r x 9 = x+r := by rw [step 8 (by omega), e8]; split <;> omega
  have e10 : w5Col d r x 10 = x+4*d+2*r := by rw [step 9 (by omega), e9]; split <;> omega
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩

theorem w5_col_step {d r x k : ℕ} (h : w5Col d r x k < 9*d+2*r) :
    w5Col d r x (k+1) = if 5*d+r ≤ w5Col d r x k then w5Col d r x k-(5*d+r) else w5Col d r x k+(4*d+r) := by
  change (w5Col d r x k + (4*d+r)) % (9*d+2*r) = _
  rw [show 9*d+2*r = 4*d+r+(5*d+r) by omega, w5_next (by omega)]

theorem w5_ge {d r x k : ℕ} (hx : x < d) (hr : r < d)
    (hk : k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨(k=9∧d≤x+r)∨(k=10∧d≤x+r)) :
    d ≤ w5Col d r x k := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := w5_col_vals hx hr
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨rfl,h⟩|⟨rfl,h⟩
  · rw [e1]; omega
  · rw [e2]; omega
  · rw [e3]; omega
  · rw [e4]; omega
  · rw [e5]; omega
  · rw [e6]; omega
  · rw [e7]; omega
  · rw [e8]; omega
  · rw [e9]; omega
  · rw [e10]; omega

theorem w5_col11 {d r x : ℕ} (hx : x < d) (hr : r < d) (hxr : d ≤ x+r) :
    w5Col d r x 11 = x+r-d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, e10⟩ := w5_col_vals hx hr
  have hstep : w5Col d r x 11 =
      if 5*d+r ≤ w5Col d r x 10 then w5Col d r x 10-(5*d+r) else w5Col d r x 10+(4*d+r) :=
    w5_col_step (by omega : w5Col d r x 10 < 9*d+2*r)
  rw [hstep, e10]
  split
  · omega
  · show x+4*d+2*r+(4*d+r) = x+r-d
    have hmod : (x+8*d+3*r) % (9*d+2*r) = x+r-d := by
      rw [Nat.mod_eq_sub_mod (by omega : 9*d+2*r ≤ x+8*d+3*r),
        Nat.mod_eq_of_lt (by omega : x+8*d+3*r-(9*d+2*r) < 9*d+2*r)]
      omega
    omega

theorem w5_first {d r x : ℕ} (hx : x < d) (hr : r < d) :
    let L := if x+r < d then 9 else 11
    (∀ k, 0 < k → k < L → d ≤ w5Col d r x k) ∧
    w5Col d r x L = (x+r)%d ∧ (x+r)%d < d := by
  intro L
  obtain ⟨_, _, _, _, _, _, _, _, e9, e10⟩ := w5_col_vals hx hr
  refine ⟨?_, ?_, Nat.mod_lt _ (by omega)⟩
  · intro k hk hl
    by_cases hxr : x+r < d
    · have hL : L = 9 := if_pos hxr
      rw [hL] at hl
      apply w5_ge hx hr
      omega
    · have hL : L = 11 := if_neg hxr
      rw [hL] at hl
      apply w5_ge hx hr
      omega
  · by_cases hxr : x+r < d
    · have hL : L = 9 := if_pos hxr
      rw [hL, Nat.mod_eq_of_lt hxr, e9]
    · have hL : L = 11 := if_neg hxr
      rw [hL]
      have hm : (x+r)%d = x+r-d := by
        rw [Nat.mod_eq_sub_mod (by omega : d ≤ x+r), Nat.mod_eq_of_lt (by omega : x+r-d < d)]
      rw [w5_col11 hx hr (by omega), hm]

#print axioms w5_coord
#print axioms w5_next
#print axioms w5_add
#print axioms w5_sub
#print axioms w5_height
#print axioms w5_first
#print axioms w5_col_vals
end Leaper
