import Proofs.ConjAW_PairRule

namespace ConjAW

def rk (A k : ℕ) := (k + 1 - A % 2) / 2
def sh (A k : ℕ) := A / 2 - rk A k
def shLinks (A : ℕ) (x : Bits) (k : ℕ) : Links :=
  (stage A x (rk A k)).2.map fun p => (p.1 + sh A k, p.2 + sh A k)

def pk (A : ℕ) (x : Bits) (k i : ℕ) :=
  if i < loK A k then i
  else if i = loK A k + (k - (x.take k).count true) then
    (stage A x (rk A k)).1 + sh A k
  else i + cutWidthW A - Lvec A k

variable {A k : ℕ} {x : Bits}

theorem shLinks_end (hA : 2 ≤ A) : shLinks A x (A-1) = leftLinks A x := by
  have hr : rk A (A-1) = A / 2 := by unfold rk; omega
  simp [shLinks, sh, hr, leftLinks]

theorem shLinks_same (hv : vK A k = 2) : shLinks A x (k+1) = shLinks A x k := by
  have hp : (k+A)%2 = 1 := by by_contra h; have := vK_eq_zero h; omega
  have hr : rk A (k+1) = rk A k := by unfold rk; omega
  simp only [shLinks, sh, hr]

theorem shLinks_add (hk : k < A-1) (hv : vK A k = 0) :
    shLinks A x (k+1) = ((stage A x (rk A k)).1 + sh A k,
      if x[k]?.getD false then A/2 + rk A (k+1) else sh A (k+1)) :: shLinks A x k := by
  have hp : (k+A)%2 ≠ 1 := by intro h; have := vK_eq_two h; omega
  have hr : rk A (k+1) = rk A k + 1 := by unfold rk; omega
  have he : 2 * rk A k + A%2 = k := by unfold rk; omega
  have hs : sh A k = 1 + sh A (k+1) := by unfold sh rk; omega
  have ht : 2 * (rk A k + 1) + sh A (k+1) = A/2 + (rk A k + 1) := by unfold sh rk; omega
  simp only [shLinks, hr, stage, he, List.map_cons, List.map_map, Function.comp_def,
    hs, ← Nat.add_assoc]
  split <;> simp [ht, ← Nat.add_assoc]

def LeftReach (ps : List specAW) (ms : List ℕ) (u v : ℕ × ℕ) : Prop :=
  ∃ ws, walkW ps ms v u ws = true

namespace LeftReach
variable {ps : List specAW} {ms : List ℕ} {u v w : ℕ × ℕ}

theorem refl (u : ℕ × ℕ) : LeftReach ps ms u u := ⟨[], by simp [walkW]⟩

theorem trans (a : LeftReach ps ms u v) (b : LeftReach ps ms v w) : LeftReach ps ms u w := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨_, hb⟩ := b
  exact ⟨_, walkW_append ha hb⟩

theorem edge (h : arcW ps ms u v = true) : LeftReach ps ms u v :=
  ⟨[v], by simp [walkW, h]⟩

theorem symm (a : LeftReach ps ms u v) : LeftReach ps ms v u := by
  obtain ⟨ws, h⟩ := a
  induction ws generalizing u with
  | nil => simp [walkW] at h; subst u; exact refl _
  | cons z ws ih =>
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at h
    exact (ih h.2).trans ⟨[u], by simp [walkW, h.1.symm]⟩

-- A common right neighbor joins each consecutive pair of left rows.
theorem zigzag {l r : ℕ} (edges : ∀ i, l ≤ i → i < r →
    arcW ps ms (k,i) (k+1,i) = true ∧ arcW ps ms (k,i+1) (k+1,i) = true)
    {i : ℕ} (hl : l ≤ i) (hr : i ≤ r) : LeftReach ps ms (k,l) (k,i) := by
  induction i, hl using Nat.le_induction with
  | base => exact refl _
  | succ i hi ih =>
    obtain ⟨a,b⟩ := edges i hi hr
    exact (ih (by omega)).trans ((edge a).trans (edge b).symm)

end LeftReach

#print axioms shLinks_add
#print axioms LeftReach.zigzag
end ConjAW
