import Proofs.LehmerDen_Real

/-!
# The jump functional for general letters

A letter is either free (`none`: uniform position and uniform value) or carries a position function
and a density. `NO` is the jump functional on such letters; `NN` is its value on blocks.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- A position function and a density. -/
abbrev Lett : Type := (ℝ → ℂ) × (ℝ → ℂ)

/-- The position function of a letter. -/
noncomputable def stdA : Option Lett → ℝ → ℂ
  | none => fun x => if 0 < x ∧ x < 1 then 1 else 0
  | some g => g.1

/-- The density of a letter. -/
noncomputable def chiO : Option Lett → ℝ → ℂ
  | none => fun _ => 1
  | some g => g.2

/-- The position function of the upper letter of the jump. -/
noncomputable def topA (z : ℕ → ℝ) (y : ℝ) (a : ℕ) : Option Lett → ℝ → ℂ
  | none => aTop z y a [] []
  | some g => fun x => -(y : ℂ)⁻¹ * (if posz z x < y then 0 else g.1 x)

/-- The position function of the lower letter of the jump. -/
noncomputable def botA (z : ℕ → ℝ) (y : ℝ) (b : ℕ) : Option Lett → ℝ → ℂ
  | none => aM z [] [b]
  | some g => fun x => (y : ℂ)⁻¹ * (if posz z x < y then g.1 x else 0)

variable {k : ℕ}

/-- The position functions for the pair `p`, `q`. -/
noncomputable def slotA (z : ℕ → ℝ) (y : ℝ) (a b : ℕ) (o : Fin k → Option Lett) (p q : Fin k) :
    Fin k → ℝ → ℂ :=
  Function.update (Function.update (fun u => stdA (o u)) p (topA z y a (o p))) q (botA z y b (o q))

/-- The jump functional. -/
noncomputable def NO (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) (θ : ℝ → ℂ)
    (o : Fin k → Option Lett) : ℂ :=
  ∑ q : Fin k, ∑ p ∈ univ \ {q}, ∑ σ : Equiv.Perm (Fin k),
    VV (nu N) (posJ z y b) 2 (slotA z y a b o p q) σ *
    Mg c (σ.symm p) (σ.symm q) (fun x => chiO (o p) x * chiO (o q) x * θ x)
      (fun i => chiO (o (σ i)))

/-- The letter of a block with left elements `J` and right elements `J'`. -/
noncomputable def blk (z : ℕ → ℝ) (ξ : ℕ → ℤ) (J J' : List ℕ) : Lett := (aM z J J', chiM ξ J J')

/-- The letter of a possibly empty block. -/
noncomputable def blkO (z : ℕ → ℝ) (ξ : ℕ → ℤ) (J J' : List ℕ) : Option Lett :=
  if J = [] ∧ J' = [] then none else some (blk z ξ J J')

variable {z : ℕ → ℝ} {ξ : ℕ → ℤ} {N a b : ℕ} {y : ℝ}

lemma stdA_blkO (J J' : List ℕ) : stdA (blkO z ξ J J') = aM z J J' := by
  unfold blkO
  split_ifs with h
  · rw [h.1, h.2]; rfl
  · rfl

lemma chiO_blkO (J J' : List ℕ) : chiO (blkO z ξ J J') = chiM ξ J J' := by
  unfold blkO
  split_ifs with h
  · rw [h.1, h.2]; rfl
  · rfl

lemma topA_blkO (hza : z a = y) {J J' : List ℕ} (hJ : ∀ j ∈ J, y < z j) (hJ' : ∀ j ∈ J', z j < y) :
    topA z y a (blkO z ξ J J') = aTop z y a J J' := by
  unfold blkO
  split_ifs with h
  · rw [h.1, h.2]; rfl
  funext x
  simp only [topA, blk, aTop, aM, List.cons_ne_nil, if_false]
  by_cases h1 : J = []
  · have h2 : J' ≠ [] := fun h2 => h ⟨h1, h2⟩
    simp only [h1, if_true, aR, h2, false_and, if_false, sub_zero, hza]
    split_ifs with hx
    · ring
    · ring
  · by_cases h2 : J' = []
    · simp only [h1, h2, if_true, if_false]
      split_ifs with hx
      · rw [aL_supp h1 hJ hx]; ring
      · ring
    · simp [h1, h2]

lemma botA_blkO (hzb : z b = y) {J J' : List ℕ} (hJ : ∀ j ∈ J, y < z j) :
    botA z y b (blkO z ξ J J') = aM z J (b :: J') := by
  unfold blkO
  split_ifs with h
  · rw [h.1, h.2]; rfl
  funext x
  simp only [botA, blk, aM, List.cons_ne_nil, if_false]
  by_cases h1 : J = []
  · have h2 : J' ≠ [] := fun h2 => h ⟨h1, h2⟩
    simp only [h1, if_true, aR, h2, false_and, if_false, sub_zero, hzb]
  · by_cases h2 : J' = []
    · simp only [h1, h2, if_true, if_false]
      split_ifs with hx
      · rw [aL_supp h1 hJ hx]; ring
      · ring
    · simp [h1, h2]

/-- The functional on assignments is the functional on the letters of the blocks. -/
lemma NN_eq_NO (c : Equiv.Perm (Fin k) → ℂ) (hza : z a = y) (hzb : z b = y) (a0 : ℤ)
    {JL JR : Fin k → List ℕ} (hL : ∀ u, ∀ j ∈ JL u, y < z j) (hR : ∀ u, ∀ j ∈ JR u, z j < y) :
    NN c z ξ N y a b a0 JL JR = NO c z N y a b (ch a0) fun u => blkO z ξ (JL u) (JR u) := by
  unfold NN NO slotA
  simp only [stdA_blkO, chiO_blkO]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun σ _ => ?_
  rw [topA_blkO hza (hL p) (hR p), botA_blkO hzb (hL q)]

/-- Well-formed letters. -/
def GoodL (g : Lett) : Prop := BP g.1 ∧ Continuous g.2

lemma NO_congr (c : Equiv.Perm (Fin k) → ℂ) (θ : ℝ → ℂ) {o o' : Fin k → Option Lett}
    (h : ∀ u, o u = o' u) : NO c z N y a b θ o = NO c z N y a b θ o' := by
  rw [funext h]

lemma slotA_zero {o : Fin k → Option Lett} {v : Fin k} {g : Lett} (ho : o v = some g)
    (hg : ∀ x, g.1 x = 0) (p q : Fin k) : ∀ x, slotA z y a b o p q v x = 0 := by
  intro x
  unfold slotA
  rcases eq_or_ne v q with rfl | hq
  · rw [Function.update_self, ho]; simp [botA, hg]
  · rw [Function.update_of_ne hq]
    rcases eq_or_ne v p with rfl | hp
    · rw [Function.update_self, ho]; simp [topA, hg]
    · rw [Function.update_of_ne hp, ho]; exact hg x

/-- A letter without mass. -/
lemma NO_zero (c : Equiv.Perm (Fin k) → ℂ) (θ : ℝ → ℂ) {o : Fin k → Option Lett} {v : Fin k}
    {g : Lett} (ho : o v = some g) (hg : ∀ x, g.1 x = 0) : NO c z N y a b θ o = 0 := by
  unfold NO
  refine sum_eq_zero fun q _ => sum_eq_zero fun p _ => sum_eq_zero fun σ _ => ?_
  rw [VV_zero_slot _ _ v (slotA_zero ho hg p q), zero_mul]

end LehmerLim
