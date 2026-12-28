import Mathlib.Tactic
import Papers.arxiv_1904_05533.FamilyM
import Papers.arxiv_1904_05533.UniqueMinimalProlific
import Proofs.PrCrit

/-!
# The Albert--Tannock conjecture for the family Mk: general case

For 1 <= k and Crit k v, v contains some candidate W k j (0 <= j <= k),
and conversely. Each W k j satisfies Crit, the family is an antichain,
and minProlific (familyM k) is exactly its image.
-/

namespace Prol

open Papers.arxiv_1904_05533 Combinatorics

/-! ### Size monotonicity under compLe -/

lemma domSub_sum_le {l₁ l₂ : List ℕ+} (h : Order.DominatedSubword (· ≤ ·) l₁ l₂) :
    (l₁.map PNat.val).sum ≤ (l₂.map PNat.val).sum := by
  induction h with
  | nil => simp
  | cons_right _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons₂ hab _ ih =>
    rename_i x y _ _ _
    simp only [List.map_cons, List.sum_cons]
    have h2 : (x : ℕ) ≤ (y : ℕ) := (PNat.coe_le_coe x y).mpr hab
    omega

lemma size_le_of_compLe {u v : Comp} (h : compLe u v) : u.size ≤ v.size := by
  rw [PosComposition.size_def, PosComposition.size_def]
  exact domSub_sum_le h

lemma length_le_of_compLe {u v : Comp} (h : compLe u v) : u.length ≤ v.length :=
  PosComposition.length_le_of_le h

lemma xAt_mono {v : Comp} {M : ℕ} (_hM : 3 ≤ M) (hL : M + 2 ≤ (U v).length) :
    StrictMono fun i : Fin M => (uAt v (i.1 + 1) : ℤ) := by
  intro i j hij
  have h1 : i.1 < j.1 := hij
  have h2 : uAt v (i.1 + 1) < uAt v (j.1 + 1) :=
    uAt_lt_of_lt (by omega) (by have := j.isLt; omega)
  show (uAt v (i.1 + 1) : ℤ) < uAt v (j.1 + 1)
  exact_mod_cast h2

-- The blocks list agrees with `part` on indices below the length.
lemma part_eq_blocks_get {u : Comp} (i : Fin u.length) :
    u.part i = u.blocks.getD i.1 1 := by
  have hbi : i.1 < u.blocks.length := by
    have h1 := i.isLt
    have h2 : u.blocks.length = u.length := PosComposition.length_def u
    omega
  rw [getD_eq_getElem_of_lt hbi]
  rfl

lemma exists_le_of_dominated {u v : Comp} (h : compLe u v) :
    ∃ f : Fin u.length → Fin v.length, StrictMono f ∧
      ∀ i, (u.part i : ℕ) ≤ (v.blocks.getD (f i).1 1 : ℕ) := by
  obtain ⟨e, he⟩ := compLe_iff_exists_orderEmbedding.mp h
  refine ⟨fun i => e i, e.strictMono, fun i => ?_⟩
  have hpart : u.part i ≤ v.part (e i) := he i
  have h2 := part_eq_blocks_get (e i)
  have h3 : (u.part i : ℕ) ≤ (v.part (e i) : ℕ) := (PNat.coe_le_coe _ _).mpr hpart
  rw [h2] at h3
  exact h3

lemma compLe_of_positions {u v : Comp} (p : Fin u.length → ℕ) (hp : ∀ i, p i < v.length)
    (hmono : ∀ i j, i < j → p i < p j) (hle : ∀ i, (u.part i : ℕ) ≤ (v.blocks.getD (p i) 1 : ℕ)) :
    compLe u v := by
  have hbl : ∀ i, p i < v.blocks.length := by
    intro i
    have h2 : v.blocks.length = v.length := PosComposition.length_def v
    have h3 := hp i
    omega
  have hdom : Order.DominatedSubword (· ≤ ·) u.blocks v.blocks := by
    refine domSub_of_positions p (fun i => Nat.zero_le _) hbl hmono (fun i => ?_)
    have h2 := hle i
    have h3 : (u.blocks.get i : ℕ) = (u.part i : ℕ) := rfl
    rw [h3]
    exact h2
  exact hdom

lemma two_part_eq_one_or_two {w : Comp} {i : Fin w.length} (h2 : (w.part i : ℕ) ≤ 2) :
    w.part i = 1 ∨ w.part i = 2 := by
  have hpos : 1 ≤ (w.part i : ℕ) := (w.part i).pos
  have hval : (w.part i : ℕ) = 1 ∨ (w.part i : ℕ) = 2 := by omega
  rcases hval with h1 | h2'
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext h2')

/-- Literal head and tail chunks of `W`, indexed by `getElem?`. -/
lemma getQ_122 (x : ℕ) (hx : x < 3) :
    ([1, 2, 2] : List ℕ+)[x]? = some (if x = 0 then (1 : ℕ+) else 2) := by
  interval_cases x <;> rfl

lemma getQ_221 (x : ℕ) (hx : x < 3) :
    ([2, 2, 1] : List ℕ+)[x]? = some (if x = 2 then (1 : ℕ+) else 2) := by
  interval_cases x <;> rfl

set_option maxHeartbeats 800000 in
/-- The part of `W k k` at each index, as a natural number. -/
lemma Wk_part_getD {k : ℕ} (i : Fin (W k k).length) :
    ((W k k).part i : ℕ) =
      if i.1 = 0 then 1
      else if i.1 = 1 then 2
      else if i.1 = 2 then 2
      else if i.1 ≤ k + 2 then 1
      else if i.1 = k + 3 then 2
      else if i.1 ≤ 2 * k + 3 then 1
      else if i.1 = 2 * k + 4 then 2
      else if i.1 = 2 * k + 5 then 2
      else 1 := by
  have hj : ¬ k < k := by omega
  have hlen2 : i.1 < 2 * k + 7 := by
    have h1 := i.isLt
    have h2 := length_W_ge hj
    omega
  have hget : (([1, 2, 2] : List ℕ+) ++ List.replicate k 1 ++ [2] ++
        List.replicate k 1 ++ [2, 2, 1])[i.1]? =
      if i.1 = 0 then some 1
      else if i.1 = 1 then some 2
      else if i.1 = 2 then some 2
      else if i.1 ≤ k + 2 then some 1
      else if i.1 = k + 3 then some 2
      else if i.1 ≤ 2 * k + 3 then some 1
      else if i.1 = 2 * k + 4 then some 2
      else if i.1 = 2 * k + 5 then some 2
      else some 1 := by
    simp only [List.getElem?_append, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, List.getElem?_replicate,
      List.getElem?_singleton]
    split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
    all_goals
      (try omega)
      (try simp_all)
      (try omega)
      (try rw [show 2 * k + 4 - (3 + k + 1 + k) = (0 : ℕ) by omega]; rfl)
      (try rw [show 2 * k + 5 - (3 + k + 1 + k) = (1 : ℕ) by omega]; rfl)
      (try rw [show i.1 - (3 + k + 1 + k) = (2 : ℕ) by omega]; rfl)
      (try norm_num [show i.1 - (3 + k + 1 + k) = 0 by omega])
      (try norm_num [show i.1 - (3 + k + 1 + k) = 2 by omega])
  have hblocks : (W k k).blocks[i.1]? =
      (([1, 2, 2] : List ℕ+) ++ List.replicate k 1 ++ [2] ++
        List.replicate k 1 ++ [2, 2, 1])[i.1]? := by
    rw [blocks_W_ge hj]
  have hpart := part_eq_blocks_get i
  have hval : ((W k k).part i : ℕ) =
      (((W k k).blocks[i.1]?).getD 1 : ℕ) := by
    rw [hpart, List.getD_eq_getElem?_getD]
  rw [hval, hblocks, hget]
  split_ifs <;> rfl

-- reason: the 7-chunk getElem? simp/split proof needs extra headroom.
set_option maxHeartbeats 3200000 in
/-- The part of `W k s` at each index, as a natural number. -/
lemma Ws_part_getD {k s : ℕ} (hs : s < k) (i : Fin (W k s).length) :
    ((W k s).part i : ℕ) =
      if i.1 = 0 then 1
      else if i.1 = 1 then 2
      else if i.1 = 2 then 2
      else if i.1 ≤ s + 2 then 1
      else if i.1 = s + 3 then 2
      else if i.1 ≤ s + 3 + (k - 1 - s) then 1
      else if i.1 = s + 3 + (k - 1 - s) + 1 then 2
      else if i.1 ≤ s + 3 + (k - 1 - s) + 1 + s then 1
      else if i.1 = s + 3 + (k - 1 - s) + 1 + s + 1 then 2
      else if i.1 = s + 3 + (k - 1 - s) + 1 + s + 2 then 2
      else 1 := by
  have hlen2 : i.1 < k + 7 + s := by
    have h1 := i.isLt
    have h2 := length_W_lt hs
    omega
  have hks : k - 1 - s + s = k - 1 := by omega
  have hget : (([1, 2, 2] : List ℕ+) ++ List.replicate s 1 ++ [2] ++
        List.replicate (k - 1 - s) 1 ++ [2] ++ List.replicate s 1 ++ [2, 2, 1])[i.1]? =
      if i.1 = 0 then some 1
      else if i.1 = 1 then some 2
      else if i.1 = 2 then some 2
      else if i.1 ≤ s + 2 then some 1
      else if i.1 = s + 3 then some 2
      else if i.1 ≤ s + 3 + (k - 1 - s) then some 1
      else if i.1 = s + 3 + (k - 1 - s) + 1 then some 2
      else if i.1 ≤ s + 3 + (k - 1 - s) + 1 + s then some 1
      else if i.1 = s + 3 + (k - 1 - s) + 1 + s + 1 then some 2
      else if i.1 = s + 3 + (k - 1 - s) + 1 + s + 2 then some 2
      else some 1 := by
    simp only [List.getElem?_append, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, List.getElem?_replicate,
      List.getElem?_singleton]
    split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22
    all_goals
      (try omega)
      (try simp_all)
      (try omega)
      (try norm_num [show i.1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = 0 by omega])
      (try norm_num [show i.1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = 1 by omega])
      (try norm_num [show i.1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = 2 by omega])
      (try rw [show i.1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = (0 : ℕ) by omega]; rfl)
      (try rw [show i.1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = (1 : ℕ) by omega]; rfl)
      (try rw [show i.1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = (2 : ℕ) by omega]; rfl)
      (try rw [show s + 3 + (k - 1 - s) + 1 + s + 1 - (3 + s + 1 + (k - 1 - s) + 1 + s) = (0 : ℕ) by omega]; rfl)
      (try rw [show s + 3 + (k - 1 - s) + 1 + s + 2 - (3 + s + 1 + (k - 1 - s) + 1 + s) = (1 : ℕ) by omega]; rfl)
      (try rw [show s + 3 + (k - 1 - s) + 1 + s + 3 - (3 + s + 1 + (k - 1 - s) + 1 + s) = (2 : ℕ) by omega]; rfl)
  have hblocks : (W k s).blocks[i.1]? =
      (([1, 2, 2] : List ℕ+) ++ List.replicate s 1 ++ [2] ++
        List.replicate (k - 1 - s) 1 ++ [2] ++ List.replicate s 1 ++ [2, 2, 1])[i.1]? := by
    rw [blocks_W_lt hs]
  have hpart := part_eq_blocks_get i
  have hval : ((W k s).part i : ℕ) =
      (((W k s).blocks[i.1]?).getD 1 : ℕ) := by
    rw [hpart, List.getD_eq_getElem?_getD]
  rw [hval, hblocks, hget]
  split_ifs <;> rfl

/-- `Ws_part_getD` at a plain Nat index < length (the `Fin.val` projection is reduced). -/
lemma Ws_part_at {k s : ℕ} (hs : s < k) (t : ℕ) (ht : t < (W k s).length) :
    ((W k s).part ⟨t, ht⟩ : ℕ) =
      if t = 0 then 1
      else if t = 1 then 2
      else if t = 2 then 2
      else if t ≤ s + 2 then 1
      else if t = s + 3 then 2
      else if t ≤ s + 3 + (k - 1 - s) then 1
      else if t = s + 3 + (k - 1 - s) + 1 then 2
      else if t ≤ s + 3 + (k - 1 - s) + 1 + s then 1
      else if t = s + 3 + (k - 1 - s) + 1 + s + 1 then 2
      else if t = s + 3 + (k - 1 - s) + 1 + s + 2 then 2
      else 1 := Ws_part_getD hs ⟨t, ht⟩

/-- Positions witnessing `W k k` inside `v` from five `U`-positions (as a function of the index). -/
def posWkT (z1 z2 z3 z4 z5 : ℕ) (k : ℕ) (t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = 1 then z1
  else if t = 2 then z2
  else if t ≤ k + 2 then z2 + (t - 2)
  else if t = k + 3 then z3
  else if t ≤ 2 * k + 3 then z3 + (t - (k + 3))
  else if t = 2 * k + 4 then z4
  else if t = 2 * k + 5 then z5
  else z5 + 1

/-- Positions witnessing `W k k` on `Fin` indices. -/
def posWk (z1 z2 z3 z4 z5 : ℕ) (k : ℕ) (i : Fin (W k k).length) : ℕ :=
  posWkT z1 z2 z3 z4 z5 k i.1

lemma posWkT_eq_of_le_mid1 {k z1 z2 z3 z4 z5 t : ℕ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (hm : t ≤ k + 2) :
    posWkT z1 z2 z3 z4 z5 k t = z2 + (t - 2) := by
  unfold posWkT
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos hm]

lemma posWkT_eq_of_le_mid2 {k z1 z2 z3 z4 z5 t : ℕ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (hm : ¬ t ≤ k + 2) (he : t ≠ k + 3)
    (hm2 : t ≤ 2 * k + 3) :
    posWkT z1 z2 z3 z4 z5 k t = z3 + (t - (k + 3)) := by
  unfold posWkT
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg hm, if_neg he, if_pos hm2]

lemma posWkT_step {k : ℕ} {z1 z2 z3 z4 z5 : ℕ} (hz1 : 1 ≤ z1)
    (h12 : z1 < z2) (h23 : z2 + k + 1 ≤ z3) (h34 : z3 + k + 1 ≤ z4) (h45 : z4 < z5)
    (t : ℕ) (ht : t + 1 < 2 * k + 7) :
    posWkT z1 z2 z3 z4 z5 k t + 1 ≤ posWkT z1 z2 z3 z4 z5 k (t + 1) := by
  by_cases h0 : t = 0
  · subst h0
    have e1 : posWkT z1 z2 z3 z4 z5 k 0 = 0 := by
      unfold posWkT; rw [if_pos rfl]
    have e2 : posWkT z1 z2 z3 z4 z5 k (0 + 1) = z1 := by
      unfold posWkT; rw [if_neg (by omega), if_pos (by omega)]
    omega
  by_cases h1 : t = 1
  · subst h1
    have e1 : posWkT z1 z2 z3 z4 z5 k 1 = z1 := by
      unfold posWkT; rw [if_neg (by omega), if_pos (by omega)]
    have e2 : posWkT z1 z2 z3 z4 z5 k (1 + 1) = z2 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases h2 : t = 2
  · subst h2
    by_cases hk0 : k = 0
    · subst hk0
      have e1 : posWkT z1 z2 z3 z4 z5 0 2 = z2 := by
        unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have e2 : posWkT z1 z2 z3 z4 z5 0 (2 + 1) = z3 := by
        unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      omega
    · have e1 : posWkT z1 z2 z3 z4 z5 k 2 = z2 := by
        unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have e2 : posWkT z1 z2 z3 z4 z5 k (2 + 1) = z2 + (2 + 1 - 2) :=
        posWkT_eq_of_le_mid1 (by omega) (by omega) (by omega) (by omega)
      omega
  by_cases hm1 : t ≤ k + 1
  · have e1 : posWkT z1 z2 z3 z4 z5 k t = z2 + (t - 2) :=
      posWkT_eq_of_le_mid1 (by omega) (by omega) (by omega) (by omega)
    have e2 : posWkT z1 z2 z3 z4 z5 k (t + 1) = z2 + (t + 1 - 2) :=
      posWkT_eq_of_le_mid1 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm12 : t = k + 2
  · subst hm12
    have e1 : posWkT z1 z2 z3 z4 z5 k (k + 2) = z2 + (k + 2 - 2) :=
      posWkT_eq_of_le_mid1 (by omega) (by omega) (by omega) (by omega)
    have e2 : posWkT z1 z2 z3 z4 z5 k (k + 2 + 1) = z3 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm2 : t = k + 3
  · subst hm2
    have e1 : posWkT z1 z2 z3 z4 z5 k (k + 3) = z3 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    by_cases hk0 : k = 0
    · subst hk0
      have e2 : posWkT z1 z2 z3 z4 z5 0 (0 + 3 + 1) = z4 := by
        unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      omega
    · have e2 : posWkT z1 z2 z3 z4 z5 k (k + 3 + 1) = z3 + (k + 3 + 1 - (k + 3)) :=
        posWkT_eq_of_le_mid2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  by_cases hm3 : t ≤ 2 * k + 2
  · have e1 : posWkT z1 z2 z3 z4 z5 k t = z3 + (t - (k + 3)) :=
      posWkT_eq_of_le_mid2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e2 : posWkT z1 z2 z3 z4 z5 k (t + 1) = z3 + (t + 1 - (k + 3)) :=
      posWkT_eq_of_le_mid2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm4 : t = 2 * k + 3
  · subst hm4
    have e1 : posWkT z1 z2 z3 z4 z5 k (2 * k + 3) = z3 + (2 * k + 3 - (k + 3)) :=
      posWkT_eq_of_le_mid2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e2 : posWkT z1 z2 z3 z4 z5 k (2 * k + 3 + 1) = z4 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm5 : t = 2 * k + 4
  · subst hm5
    have e1 : posWkT z1 z2 z3 z4 z5 k (2 * k + 4) = z4 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e2 : posWkT z1 z2 z3 z4 z5 k (2 * k + 4 + 1) = z5 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    omega
  by_cases hm6 : t = 2 * k + 5
  · subst hm6
    have e1 : posWkT z1 z2 z3 z4 z5 k (2 * k + 5) = z5 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    have e2 : posWkT z1 z2 z3 z4 z5 k (2 * k + 5 + 1) = z5 + 1 := by
      unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    omega
  · omega


lemma posWk_mono {k : ℕ} {z1 z2 z3 z4 z5 : ℕ} (hz1 : 1 ≤ z1)
    (h12 : z1 < z2) (h23 : z2 + k + 1 ≤ z3) (h34 : z3 + k + 1 ≤ z4) (h45 : z4 < z5) :
    ∀ i j : Fin (W k k).length, i < j →
      posWk z1 z2 z3 z4 z5 k i < posWk z1 z2 z3 z4 z5 k j := by
  intro i j hij
  have hlenj : j.1 < 2 * k + 7 := by
    have h1 := j.isLt; have h2 := length_W_ge (k := k) (j := k) (by omega); omega
  have key : ∀ d a : ℕ, a + d < 2 * k + 7 →
      posWkT z1 z2 z3 z4 z5 k a + d ≤ posWkT z1 z2 z3 z4 z5 k (a + d) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      show posWkT z1 z2 z3 z4 z5 k a + 0 ≤ posWkT z1 z2 z3 z4 z5 k a
      omega
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := posWkT_step hz1 h12 h23 h34 h45 (a + d) (by omega)
      have hrw : a + (d + 1) = a + d + 1 := by omega
      rw [hrw]
      omega
  have hij' : i.1 < j.1 := hij
  have hle := key (j.1 - i.1) i.1 (by omega)
  rw [show i.1 + (j.1 - i.1) = j.1 from by omega] at hle
  show posWkT z1 z2 z3 z4 z5 k i.1 < posWkT z1 z2 z3 z4 z5 k j.1
  omega

lemma posWk_bounds {k : ℕ} {z1 z2 z3 z4 z5 n : ℕ} (_hk : 1 ≤ k)
    (hz1 : 1 ≤ z1) (h12 : z1 < z2) (h23 : z2 + k + 1 ≤ z3) (h34 : z3 + k + 1 ≤ z4)
    (h45 : z4 < z5) (hz5 : z5 + 2 ≤ n) :
    ∀ i : Fin (W k k).length, posWk z1 z2 z3 z4 z5 k i < n := by
  intro i
  have hlen : i.1 < 2 * k + 7 := by
    have h1 := i.isLt; have h2 := length_W_ge (k := k) (j := k) (by omega); omega
  show posWkT z1 z2 z3 z4 z5 k i.1 < n
  by_cases h0 : i.1 = 0
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = 0 := by
      rw [h0]; unfold posWkT; rw [if_pos rfl]
    omega
  by_cases h1 : i.1 = 1
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z1 := by
      rw [h1]; unfold posWkT; rw [if_neg (by omega), if_pos (by omega)]
    omega
  by_cases h2 : i.1 = 2
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z2 := by
      rw [h2]; unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm1 : i.1 ≤ k + 2
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z2 + (i.1 - 2) :=
      posWkT_eq_of_le_mid1 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm2 : i.1 = k + 3
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z3 := by
      rw [hm2]; unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm3 : i.1 ≤ 2 * k + 3
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z3 + (i.1 - (k + 3)) :=
      posWkT_eq_of_le_mid2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm4 : i.1 = 2 * k + 4
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z4 := by
      rw [hm4]; unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm5 : i.1 = 2 * k + 5
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z5 := by
      rw [hm5]; unfold posWkT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    omega
  · have e : posWkT z1 z2 z3 z4 z5 k i.1 = z5 + 1 := by
      unfold posWkT; rw [if_neg h0, if_neg h1, if_neg h2, if_neg hm1, if_neg hm2,
        if_neg hm3, if_neg hm4, if_neg hm5]
    omega


/-- Positions witnessing `W k s` inside `v` from six `U`-positions (index function). -/
def posWsT (y1 y2 y3 y4 y5 y6 : ℕ) (k s : ℕ) (t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = 1 then y1
  else if t = 2 then y2
  else if t ≤ s + 2 then y2 + (t - 2)
  else if t = s + 3 then y3
  else if t ≤ s + 3 + (k - 1 - s) then y3 + (t - (s + 3))
  else if t = s + 3 + (k - 1 - s) + 1 then y4
  else if t ≤ s + 3 + (k - 1 - s) + 1 + s then y4 + (t - (s + 3 + (k - 1 - s) + 1))
  else if t = s + 3 + (k - 1 - s) + 1 + s + 1 then y5
  else if t = s + 3 + (k - 1 - s) + 1 + s + 2 then y6
  else y6 + 1

/-- Positions witnessing `W k s` on `Fin` indices. -/
def posWs (y1 y2 y3 y4 y5 y6 : ℕ) (k s : ℕ) (i : Fin (W k s).length) : ℕ :=
  posWsT y1 y2 y3 y4 y5 y6 k s i.1

lemma posWsT_eq_seg3 {k s : ℕ} {y1 y2 y3 y4 y5 y6 t : ℕ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (hm1 : ¬ t ≤ s + 2) (he : t ≠ s + 3)
    (hm : t ≤ s + 3 + (k - 1 - s)) :
    posWsT y1 y2 y3 y4 y5 y6 k s t = y3 + (t - (s + 3)) := by
  unfold posWsT
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg hm1, if_neg he, if_pos hm]

lemma posWsT_eq_seg5 {k s : ℕ} {y1 y2 y3 y4 y5 y6 t : ℕ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (hm1 : ¬ t ≤ s + 2) (he2 : t ≠ s + 3)
    (hm3 : ¬ t ≤ s + 3 + (k - 1 - s)) (he4 : t ≠ s + 3 + (k - 1 - s) + 1)
    (hm : t ≤ s + 3 + (k - 1 - s) + 1 + s) :
    posWsT y1 y2 y3 y4 y5 y6 k s t = y4 + (t - (s + 3 + (k - 1 - s) + 1)) := by
  unfold posWsT
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg hm1, if_neg he2, if_neg hm3,
    if_neg he4, if_pos hm]

set_option maxHeartbeats 1600000 in
-- reason: side-condition omega calls over the 10-branch chain need headroom.
set_option maxHeartbeats 800000 in
lemma posWsT_step {k s : ℕ} (hs : s < k) {y1 y2 y3 y4 y5 y6 : ℕ} (hy1 : 1 ≤ y1)
    (h12 : y1 < y2) (h23 : y2 + s + 1 ≤ y3) (h34 : y3 + (k - 1 - s) + 1 ≤ y4)
    (h45 : y4 + s + 1 ≤ y5) (h56 : y5 < y6) (t : ℕ) (ht : t + 1 < k + 7 + s) :
    posWsT y1 y2 y3 y4 y5 y6 k s t + 1 ≤ posWsT y1 y2 y3 y4 y5 y6 k s (t + 1) := by
  have hks : k - 1 - s + s = k - 1 := by omega
  by_cases h0 : t = 0
  · subst h0
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s 0 = 0 := by
      unfold posWsT; rw [if_pos rfl]
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (0 + 1) = y1 := by
      unfold posWsT; rw [if_neg (by omega), if_pos (by omega)]
    omega
  by_cases h1 : t = 1
  · subst h1
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s 1 = y1 := by
      unfold posWsT; rw [if_neg (by omega), if_pos (by omega)]
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (1 + 1) = y2 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases h2 : t = 2
  · subst h2
    by_cases hs0 : s = 0
    · subst hs0
      have e1 : posWsT y1 y2 y3 y4 y5 y6 k 0 2 = y2 := by
        unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have e2 : posWsT y1 y2 y3 y4 y5 y6 k 0 (2 + 1) = y3 := by
        unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      omega
    · have e1 : posWsT y1 y2 y3 y4 y5 y6 k s 2 = y2 := by
        unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (2 + 1) = y2 + (2 + 1 - 2) := by
        unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      omega
  by_cases hm1 : t ≤ s + 1
  · have e1 : posWsT y1 y2 y3 y4 y5 y6 k s t = y2 + (t - 2) := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (t + 1) = y2 + (t + 1 - 2) := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    omega
  by_cases hm12 : t = s + 2
  · subst hm12
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 2) = y2 + (s + 2 - 2) := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 2 + 1) = y3 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm2 : t = s + 3
  · subst hm2
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3) = y3 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    by_cases hmid0 : k - 1 - s = 0
    · have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + 1) = y4 := by
        unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      omega
    · have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + 1) = y3 + (s + 3 + 1 - (s + 3)) :=
        posWsT_eq_seg3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  by_cases hm3 : t ≤ s + 2 + (k - 1 - s)
  · have e1 : posWsT y1 y2 y3 y4 y5 y6 k s t = y3 + (t - (s + 3)) :=
      posWsT_eq_seg3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (t + 1) = y3 + (t + 1 - (s + 3)) :=
      posWsT_eq_seg3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm4 : t = s + 3 + (k - 1 - s) + 1
  · subst hm4
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1) = y4 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    by_cases hs0 : s = 0
    · subst hs0
      have e2 : posWsT y1 y2 y3 y4 y5 y6 k 0 (0 + 3 + (k - 1 - 0) + 1 + 1) = y5 := by
        unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      omega
    · have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + 1) =
        y4 + (s + 3 + (k - 1 - s) + 1 + 1 - (s + 3 + (k - 1 - s) + 1)) := by
        unfold posWsT
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      omega
  by_cases heq : t = s + 3 + (k - 1 - s)
  · subst heq
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s)) =
        y3 + (s + 3 + (k - 1 - s) - (s + 3)) := by
      unfold posWsT
      split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
      all_goals omega
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1) = y4 := by
      unfold posWsT
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm5 : t ≤ s + 3 + (k - 1 - s) + 1 + s - 1
  · have e1 : posWsT y1 y2 y3 y4 y5 y6 k s t =
        y4 + (t - (s + 3 + (k - 1 - s) + 1)) := by
      unfold posWsT
      split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
      all_goals omega
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (t + 1) =
        y4 + (t + 1 - (s + 3 + (k - 1 - s) + 1)) :=
      posWsT_eq_seg5 (t := t + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    omega
  by_cases hm6 : t = s + 3 + (k - 1 - s) + 1 + s
  · subst hm6
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + s) =
        y4 + (s + 3 + (k - 1 - s) + 1 + s - (s + 3 + (k - 1 - s) + 1)) :=
      posWsT_eq_seg5 (t := s + 3 + (k - 1 - s) + 1 + s) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + s + 1) = y5 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm7 : t = s + 3 + (k - 1 - s) + 1 + s + 1
  · subst hm7
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + s + 1) = y5 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + s + 1 + 1) = y6 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm8 : t = s + 3 + (k - 1 - s) + 1 + s + 2
  · subst hm8
    have e1 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + s + 2) = y6 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e2 : posWsT y1 y2 y3 y4 y5 y6 k s (s + 3 + (k - 1 - s) + 1 + s + 2 + 1) = y6 + 1 := by
      unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    omega
  · omega


lemma posWs_mono {k s : ℕ} (hs : s < k) {y1 y2 y3 y4 y5 y6 : ℕ} (hy1 : 1 ≤ y1)
    (h12 : y1 < y2) (h23 : y2 + s + 1 ≤ y3) (h34 : y3 + (k - 1 - s) + 1 ≤ y4)
    (h45 : y4 + s + 1 ≤ y5) (h56 : y5 < y6) :
    ∀ i j : Fin (W k s).length, i < j →
      posWs y1 y2 y3 y4 y5 y6 k s i < posWs y1 y2 y3 y4 y5 y6 k s j := by
  intro i j hij
  have hlenj : j.1 < k + 7 + s := by
    have h1 := j.isLt; have h2 := length_W_lt hs; omega
  have hks : k - 1 - s + s = k - 1 := by omega
  have key : ∀ d a : ℕ, a + d < k + 7 + s →
      posWsT y1 y2 y3 y4 y5 y6 k s a + d ≤ posWsT y1 y2 y3 y4 y5 y6 k s (a + d) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      show posWsT y1 y2 y3 y4 y5 y6 k s a + 0 ≤ posWsT y1 y2 y3 y4 y5 y6 k s a
      omega
    | succ d ih =>
      intro a ha
      have h1 : posWsT y1 y2 y3 y4 y5 y6 k s a + d ≤
          posWsT y1 y2 y3 y4 y5 y6 k s (a + d) := ih a (by omega)
      have h2 : posWsT y1 y2 y3 y4 y5 y6 k s (a + d) + 1 ≤
          posWsT y1 y2 y3 y4 y5 y6 k s (a + d + 1) :=
        posWsT_step hs hy1 h12 h23 h34 h45 h56 (a + d) (by omega)
      have hrw : a + (d + 1) = a + d + 1 := by omega
      rw [hrw]
      omega
  have hij' : i.1 < j.1 := hij
  have hle := key (j.1 - i.1) i.1 (by omega)
  rw [show i.1 + (j.1 - i.1) = j.1 from by omega] at hle
  show posWsT y1 y2 y3 y4 y5 y6 k s i.1 < posWsT y1 y2 y3 y4 y5 y6 k s j.1
  omega

-- reason: side-condition omega calls over the 10-branch chain need headroom.
set_option maxHeartbeats 800000 in
lemma posWs_bounds {k s : ℕ} (hs : s < k) {y1 y2 y3 y4 y5 y6 n : ℕ}
    (hy1 : 1 ≤ y1) (h12 : y1 < y2) (h23 : y2 + s + 1 ≤ y3)
    (h34 : y3 + (k - 1 - s) + 1 ≤ y4) (h45 : y4 + s + 1 ≤ y5) (h56 : y5 < y6)
    (hy6 : y6 + 2 ≤ n) :
    ∀ i : Fin (W k s).length, posWs y1 y2 y3 y4 y5 y6 k s i < n := by
  intro i
  have hlen : i.1 < k + 7 + s := by
    have h1 := i.isLt; have h2 := length_W_lt hs; omega
  have hks : k - 1 - s + s = k - 1 := by omega
  show posWsT y1 y2 y3 y4 y5 y6 k s i.1 < n
  by_cases h0 : i.1 = 0
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = 0 := by
      rw [h0]; unfold posWsT; rw [if_pos rfl]
    omega
  by_cases h1 : i.1 = 1
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y1 := by
      rw [h1]; unfold posWsT; rw [if_neg (by omega), if_pos (by omega)]
    omega
  by_cases h2 : i.1 = 2
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y2 := by
      rw [h2]; unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm1 : i.1 ≤ s + 2
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y2 + (i.1 - 2) := by
      unfold posWsT; rw [if_neg h0, if_neg h1, if_neg h2, if_pos hm1]
    omega
  by_cases hm2 : i.1 = s + 3
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y3 := by
      rw [hm2]; unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm3 : i.1 ≤ s + 3 + (k - 1 - s)
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y3 + (i.1 - (s + 3)) :=
      posWsT_eq_seg3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm4 : i.1 = s + 3 + (k - 1 - s) + 1
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y4 := by
      rw [hm4]; unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm5 : i.1 ≤ s + 3 + (k - 1 - s) + 1 + s
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 =
        y4 + (i.1 - (s + 3 + (k - 1 - s) + 1)) :=
      posWsT_eq_seg5 (t := _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    omega
  by_cases hm6 : i.1 = s + 3 + (k - 1 - s) + 1 + s + 1
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y5 := by
      rw [hm6]; unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    omega
  by_cases hm7 : i.1 = s + 3 + (k - 1 - s) + 1 + s + 2
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y6 := by
      rw [hm7]; unfold posWsT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  · have e : posWsT y1 y2 y3 y4 y5 y6 k s i.1 = y6 + 1 := by
      unfold posWsT; rw [if_neg h0, if_neg h1, if_neg h2, if_neg hm1, if_neg hm2,
        if_neg hm3, if_neg hm4, if_neg hm5, if_neg hm6, if_neg hm7]
    omega


lemma Wk_compLe_of_gaps {k : ℕ} (hk : 1 ≤ k) {v : Comp} {z1 z2 z3 z4 z5 : ℕ}
    (hz1 : 1 ≤ z1) (h12 : z1 < z2) (h23 : z2 + k + 1 ≤ z3) (h34 : z3 + k + 1 ≤ z4)
    (h45 : z4 < z5)
    (h2 : ∀ z ∈ ({z1, z2, z3, z4, z5} : Finset ℕ), z < v.length ∧ z + 2 ≤ v.length ∧
      2 ≤ (v.blocks.getD z 1 : ℕ)) :
    compLe (W k k) v := by
  have hz5n : z5 + 2 ≤ v.length := (h2 z5 (by simp)).2.1
  have hlenv : v.blocks.length = v.length := PosComposition.length_def v
  refine compLe_of_positions (posWk z1 z2 z3 z4 z5 k) ?_ ?_ ?_
  · intro i
    exact posWk_bounds hk hz1 h12 h23 h34 h45 hz5n i
  · intro i j hij
    exact posWk_mono hz1 h12 h23 h34 h45 i j hij
  · intro i
    rw [Wk_part_getD i]
    unfold posWk posWkT
    split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8
    · have hz1' : z1 < v.length := (h2 z1 (by simp)).1
      have hz0 : (0:ℕ) < v.length := by omega
      exact blocks_getD_pos (by omega)
    · exact (h2 z1 (by simp)).2.2
    · exact (h2 z2 (by simp)).2.2
    · have hb : z2 + (i.1 - 2) < v.blocks.length := by
        have hz := (h2 z5 (by simp)).2.1; omega
      exact blocks_getD_pos hb
    · exact (h2 z3 (by simp)).2.2
    · have hz : z5 + 2 ≤ v.length := (h2 z5 (by simp)).2.1
      have hlenv2 : v.blocks.length = v.length := hlenv
      have hb : z3 + (i.1 - (k + 3)) < v.blocks.length := by omega
      exact blocks_getD_pos hb
    · exact (h2 z4 (by simp)).2.2
    · exact (h2 z5 (by simp)).2.2
    · have hb : z5 + 1 < v.blocks.length := by omega
      exact blocks_getD_pos hb

-- reason: 22-way split_ifs over the part/position chains needs extra headroom.
set_option maxHeartbeats 3200000 in
lemma Ws_compLe_of_gaps {k s : ℕ} (hs : s < k) {v : Comp} {y1 y2 y3 y4 y5 y6 : ℕ}
    (hy1 : 1 ≤ y1) (h12 : y1 < y2) (h23 : y2 + s + 1 ≤ y3)
    (h34 : y3 + (k - 1 - s) + 1 ≤ y4) (h45 : y4 + s + 1 ≤ y5) (h56 : y5 < y6)
    (h2 : ∀ y ∈ ({y1, y2, y3, y4, y5, y6} : Finset ℕ), y < v.length ∧ y + 2 ≤ v.length ∧
      2 ≤ (v.blocks.getD y 1 : ℕ)) :
    compLe (W k s) v := by
  have hy6n : y6 + 2 ≤ v.length := (h2 y6 (by simp)).2.1
  have hlenv : v.blocks.length = v.length := PosComposition.length_def v
  have hks : k - 1 - s + s = k - 1 := by omega
  refine compLe_of_positions (posWs y1 y2 y3 y4 y5 y6 k s) ?_ ?_ ?_
  · intro i
    exact posWs_bounds hs hy1 h12 h23 h34 h45 h56 hy6n i
  · intro i j hij
    exact posWs_mono hs hy1 h12 h23 h34 h45 h56 i j hij
  · intro i
    rw [Ws_part_getD hs i]
    unfold posWs posWsT
    split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    · have hy1' : y1 < v.length := (h2 y1 (by simp)).1
      have hy0 : (0:ℕ) < v.length := by omega
      exact blocks_getD_pos (by omega)
    · exact (h2 y1 (by simp)).2.2
    · exact (h2 y2 (by simp)).2.2
    · have hb : y2 + (i.1 - 2) < v.blocks.length := by
        have hz := (h2 y6 (by simp)).2.1; omega
      exact blocks_getD_pos hb
    · exact (h2 y3 (by simp)).2.2
    · have hb : y3 + (i.1 - (s + 3)) < v.blocks.length := by
        have hz := (h2 y6 (by simp)).2.1; omega
      exact blocks_getD_pos hb
    · exact (h2 y4 (by simp)).2.2
    · have hb : y4 + (i.1 - (s + 3 + (k - 1 - s) + 1)) < v.blocks.length := by
        have hz := (h2 y6 (by simp)).2.1; omega
      exact blocks_getD_pos hb
    · exact (h2 y5 (by simp)).2.2
    · exact (h2 y6 (by simp)).2.2
    · have hb : y6 + 1 < v.blocks.length := by omega
      exact blocks_getD_pos hb

/-- Lemma 4.2: `Crit k v` implies some `W k j` (`j ≤ k`) is dominated by `v`.
Apply the ℤ combinatorial lemma with `M = (U v).length - 2` and
`x i = (U v)[i+1]`; G1 gives `W k k`, G2 gives `W k s`. -/
lemma crit_exists_W {k : ℕ} (hk : 1 ≤ k) {v : Comp} (hv : Crit k v) :
    ∃ j : ℕ, j ≤ k ∧ compLe (W k j) v := by
  obtain ⟨⟨b, c, hb2, hbc, hcL, hgap1⟩, hL5, hgap2⟩ := hv
  set L := (U v).length with hLdef
  set M := L - 2 with hMdef
  have hM3 : 3 ≤ M := by omega
  have hx : StrictMono fun i : Fin M => (uAt v (i.1 + 1) : ℤ) :=
    xAt_mono hM3 (by omega)
  have h1 : ∃ i j : Fin M, 1 ≤ i.1 ∧ i < j ∧ (k : ℤ) ≤
      (fun i : Fin M => (uAt v (i.1 + 1) : ℤ)) j -
        (fun i : Fin M => (uAt v (i.1 + 1) : ℤ)) i - 1 := by
    have hcL5 : c + 2 ≤ L := hcL
    have hbM : b - 1 < M := by rw [hMdef]; omega
    have hcM : c - 1 < M := by rw [hMdef]; omega
    have hb1M : 1 ≤ b - 1 := by omega
    refine ⟨⟨b - 1, hbM⟩, ⟨c - 1, hcM⟩, hb1M, ?_, ?_⟩
    · show (b - 1 : ℕ) < c - 1; omega
    · have hcast : (uAt v b + k + 1 : ℤ) ≤ (uAt v c : ℤ) := by exact_mod_cast hgap1
      have hb1 : uAt v (b - 1 + 1) = uAt v b := by congr 2; omega
      have hc1 : uAt v (c - 1 + 1) = uAt v c := by congr 2; omega
      show (k : ℤ) ≤ (uAt v (c - 1 + 1) : ℤ) - (uAt v (b - 1 + 1) : ℤ) - 1
      rw [hb1, hc1]; omega
  have h2 : (k : ℤ) ≤ (fun i : Fin M => (uAt v (i.1 + 1) : ℤ)) ⟨M - 2, by omega⟩ -
      (fun i : Fin M => (uAt v (i.1 + 1) : ℤ)) ⟨0, by omega⟩ - 1 := by
    have hcast : (uAt v 1 + k + 1 : ℤ) ≤ (uAt v (L - 3) : ℤ) := by exact_mod_cast hgap2
    have e1 : M - 2 + 1 = L - 3 := by omega
    show (k : ℤ) ≤ (uAt v (M - 2 + 1) : ℤ) - (uAt v (0 + 1) : ℤ) - 1
    rw [e1]; show (k : ℤ) ≤ (uAt v (L - 3) : ℤ) - (uAt v 1 : ℤ) - 1; omega
  have hcomb := comb_lemma hk hM3 (fun i : Fin M => (uAt v (i.1 + 1) : ℤ)) hx h1 h2
  have hU : ∀ i : ℕ, i < L → 1 ≤ uAt v i ∧ uAt v i + 2 ≤ v.length ∧
      2 ≤ (v.blocks.getD (uAt v i) 1 : ℕ) := by
    intro i hi
    refine ⟨uAt_one_le hi, uAt_add_two_le hi, ?_⟩
    have h3 := uAt_two_le_getD hi
    exact h3
  rcases hcomb with hG1 | hG2
  · obtain ⟨i, j, l, hij, hjl, hg1, hg2⟩ := hG1
    refine ⟨k, le_rfl, ?_⟩
    have hgap1' : uAt v (i.1 + 1) + k + 1 ≤ uAt v (j.1 + 1) := by
      have hcast : (k : ℤ) ≤ (uAt v (j.1 + 1) : ℤ) - (uAt v (i.1 + 1) : ℤ) - 1 := hg1
      omega
    have hgap2' : uAt v (j.1 + 1) + k + 1 ≤ uAt v (l.1 + 1) := by
      have hcast : (k : ℤ) ≤ (uAt v (l.1 + 1) : ℤ) - (uAt v (j.1 + 1) : ℤ) - 1 := hg2
      omega
    refine Wk_compLe_of_gaps hk (z1 := uAt v 0) (z2 := uAt v (i.1 + 1))
      (z3 := uAt v (j.1 + 1)) (z4 := uAt v (l.1 + 1)) (z5 := uAt v (l.1 + 2)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hU 0 (by omega)).1
    · exact uAt_lt_of_lt (by omega) (by have := i.isLt; omega)
    · exact hgap1'
    · exact hgap2'
    · exact uAt_lt_of_lt (by omega) (by have := l.isLt; omega)
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by have h := (hU 0 (by omega)).2.1; omega, (hU 0 (by omega)).2.1,
          (hU 0 (by omega)).2.2⟩
      · exact ⟨by have h := (hU (i.1 + 1) (by have := i.isLt; omega)).2.1; omega,
          (hU (i.1 + 1) (by have := i.isLt; omega)).2.1,
          (hU (i.1 + 1) (by have := i.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (j.1 + 1) (by have := j.isLt; omega)).2.1; omega,
          (hU (j.1 + 1) (by have := j.isLt; omega)).2.1,
          (hU (j.1 + 1) (by have := j.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (l.1 + 1) (by have := l.isLt; omega)).2.1; omega,
          (hU (l.1 + 1) (by have := l.isLt; omega)).2.1,
          (hU (l.1 + 1) (by have := l.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (l.1 + 2) (by have := l.isLt; omega)).2.1; omega,
          (hU (l.1 + 2) (by have := l.isLt; omega)).2.1,
          (hU (l.1 + 2) (by have := l.isLt; omega)).2.2⟩
  · obtain ⟨i, j, l, m, hij, hjl, hlm, hg⟩ := hG2
    have hdi : (0 : ℤ) ≤ (uAt v (j.1 + 1) : ℤ) - (uAt v (i.1 + 1) : ℤ) - 1 := by
      have h := hx hij; dsimp only at h; omega
    have hdm : (0 : ℤ) ≤ (uAt v (m.1 + 1) : ℤ) - (uAt v (l.1 + 1) : ℤ) - 1 := by
      have h := hx hlm; dsimp only at h; omega
    have hmid : (0 : ℤ) ≤ (uAt v (l.1 + 1) : ℤ) - (uAt v (j.1 + 1) : ℤ) - 1 := by
      have h := hx hjl; dsimp only at h; omega
    set di : ℕ := ((uAt v (j.1 + 1) : ℤ) - (uAt v (i.1 + 1) : ℤ) - 1).toNat with hdidef
    set dm : ℕ := ((uAt v (m.1 + 1) : ℤ) - (uAt v (l.1 + 1) : ℤ) - 1).toNat with hdmdef
    set mid : ℕ := ((uAt v (l.1 + 1) : ℤ) - (uAt v (j.1 + 1) : ℤ) - 1).toNat with hmiddef
    have hdiZ : (di : ℤ) = (uAt v (j.1 + 1) : ℤ) - (uAt v (i.1 + 1) : ℤ) - 1 :=
      Int.toNat_of_nonneg hdi
    have hdmZ : (dm : ℤ) = (uAt v (m.1 + 1) : ℤ) - (uAt v (l.1 + 1) : ℤ) - 1 :=
      Int.toNat_of_nonneg hdm
    have hmidZ : (mid : ℤ) = (uAt v (l.1 + 1) : ℤ) - (uAt v (j.1 + 1) : ℤ) - 1 :=
      Int.toNat_of_nonneg hmid
    have hgZ : (k : ℤ) - 1 ≤ min (di : ℤ) (dm : ℤ) + (mid : ℤ) := by
      rw [hdiZ, hdmZ, hmidZ]; exact hg
    set s : ℕ := min (k - 1) (min di dm) with hsdef
    have hs1 : s ≤ k - 1 := by omega
    have hs2 : s ≤ di := by omega
    have hs3 : s ≤ dm := by omega
    have hs4 : (k : ℤ) - 1 ≤ (s : ℤ) + (mid : ℤ) := by
      have hcast : (s : ℤ) = min ((k - 1 : ℕ) : ℤ) (min (di : ℤ) (dm : ℤ)) := by
        simp [hsdef, Nat.cast_min]
      rw [hcast] at *
      omega
    have hsk : s < k := by omega
    have hg23 : uAt v (i.1 + 1) + s + 1 ≤ uAt v (j.1 + 1) := by omega
    have hg45 : uAt v (l.1 + 1) + s + 1 ≤ uAt v (m.1 + 1) := by omega
    have hg34 : uAt v (j.1 + 1) + (k - 1 - s) + 1 ≤ uAt v (l.1 + 1) := by omega
    refine ⟨s, by omega, ?_⟩
    refine Ws_compLe_of_gaps hsk (y1 := uAt v 0) (y2 := uAt v (i.1 + 1))
      (y3 := uAt v (j.1 + 1)) (y4 := uAt v (l.1 + 1)) (y5 := uAt v (m.1 + 1))
      (y6 := uAt v (m.1 + 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hU 0 (by omega)).1
    · exact uAt_lt_of_lt (by omega) (by have := i.isLt; omega)
    · exact hg23
    · exact hg34
    · exact hg45
    · exact uAt_lt_of_lt (by omega) (by have := m.isLt; omega)
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by have h := (hU 0 (by omega)).2.1; omega, (hU 0 (by omega)).2.1,
          (hU 0 (by omega)).2.2⟩
      · exact ⟨by have h := (hU (i.1 + 1) (by have := i.isLt; omega)).2.1; omega,
          (hU (i.1 + 1) (by have := i.isLt; omega)).2.1,
          (hU (i.1 + 1) (by have := i.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (j.1 + 1) (by have := j.isLt; omega)).2.1; omega,
          (hU (j.1 + 1) (by have := j.isLt; omega)).2.1,
          (hU (j.1 + 1) (by have := j.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (l.1 + 1) (by have := l.isLt; omega)).2.1; omega,
          (hU (l.1 + 1) (by have := l.isLt; omega)).2.1,
          (hU (l.1 + 1) (by have := l.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (m.1 + 1) (by have := m.isLt; omega)).2.1; omega,
          (hU (m.1 + 1) (by have := m.isLt; omega)).2.1,
          (hU (m.1 + 1) (by have := m.isLt; omega)).2.2⟩
      · exact ⟨by have h := (hU (m.1 + 2) (by have := m.isLt; omega)).2.1; omega,
          (hU (m.1 + 2) (by have := m.isLt; omega)).2.1,
          (hU (m.1 + 2) (by have := m.isLt; omega)).2.2⟩


-- reason: the 11-branch part-chain case analysis needs extra headroom.
set_option maxHeartbeats 1600000 in
/-- Membership in `Uset (W k s)` (`s < k`): exactly the six 2-positions. -/
lemma mem_Uset_Ws {k s : ℕ} (hs : s < k) {i : ℕ} :
    i ∈ Uset (W k s) ↔ i ∈ ({1, 2, s + 3, s + 3 + (k - 1 - s) + 1,
      s + 3 + (k - 1 - s) + 1 + s + 1, s + 3 + (k - 1 - s) + 1 + s + 2} : Finset ℕ) := by
  have hlen : (W k s).length = k + 7 + s := length_W_lt hs
  have hks : k - 1 - s + s = k - 1 := by omega
  have htwo : ∀ t : ℕ, ∀ ht : t < (W k s).length,
      2 ≤ ((W k s).part ⟨t, ht⟩ : ℕ) →
      t = 1 ∨ t = 2 ∨ t = s + 3 ∨ t = s + 3 + (k - 1 - s) + 1 ∨
        t = s + 3 + (k - 1 - s) + 1 + s + 1 ∨ t = s + 3 + (k - 1 - s) + 1 + s + 2 := by
    intro t ht h2
    rw [Ws_part_at hs t ht] at h2
    by_cases c0 : t = 0
    · simp [c0] at h2
    by_cases c1 : t = 1
    · exact Or.inl c1
    by_cases c2 : t = 2
    · exact Or.inr (Or.inl c2)
    by_cases c3 : t ≤ s + 2
    · simp [c0, c1, c2, c3] at h2
    by_cases c4 : t = s + 3
    · exact Or.inr (Or.inr (Or.inl c4))
    by_cases c5 : t ≤ s + 3 + (k - 1 - s)
    · simp [c0, c1, c2, c3, c4, c5] at h2
    by_cases c6 : t = s + 3 + (k - 1 - s) + 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl c6)))
    by_cases c7 : t ≤ s + 3 + (k - 1 - s) + 1 + s
    · simp [c0, c1, c2, c3, c4, c5, c6, c7] at h2
    by_cases c8 : t = s + 3 + (k - 1 - s) + 1 + s + 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c8))))
    by_cases c9 : t = s + 3 + (k - 1 - s) + 1 + s + 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c9))))
    · simp [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] at h2
  constructor
  · intro hi
    rw [mem_Uset] at hi
    obtain ⟨h1, h2b, h3⟩ := hi
    have hi' : i < (W k s).length := by omega
    have hi'b : i < (W k s).blocks.length := by
      have h := PosComposition.length_def (W k s); omega
    rw [isTwoAt_iff hi'b] at h3
    have h3part : 2 ≤ ((W k s).part ⟨i, hi'⟩ : ℕ) := h3
    have hdisj := htwo i hi' h3part
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_Uset]
    have hmem : 1 ≤ i ∧ i + 2 ≤ (W k s).length ∧ i < (W k s).length := by
      rw [hlen]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨hmem.1, hmem.2.1, ?_⟩
    have hi'b : i < (W k s).blocks.length := by
      have h := PosComposition.length_def (W k s); omega
    rw [isTwoAt_iff hi'b]
    have h3part : 2 ≤ ((W k s).part ⟨i, hmem.2.2⟩ : ℕ) := by
      have hp1 : ((W k s).part ⟨1, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Ws_part_at hs (1) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_pos (by omega)]
      have hp2 : ((W k s).part ⟨2, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Ws_part_at hs (2) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp3 : ((W k s).part ⟨s + 3, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Ws_part_at hs (s + 3) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp4 : ((W k s).part ⟨s + 3 + (k - 1 - s) + 1, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Ws_part_at hs (s + 3 + (k - 1 - s) + 1) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp5 : ((W k s).part ⟨s + 3 + (k - 1 - s) + 1 + s + 1, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Ws_part_at hs (s + 3 + (k - 1 - s) + 1 + s + 1) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp6 : ((W k s).part ⟨s + 3 + (k - 1 - s) + 1 + s + 2, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Ws_part_at hs (s + 3 + (k - 1 - s) + 1 + s + 2) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hidx : ((⟨i, hmem.2.2⟩ : Fin (W k s).length) : ℕ) = i := rfl
      rcases hi with h | h | h | h | h | h
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k s).length) = ⟨1, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp1]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k s).length) = ⟨2, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp2]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k s).length) = ⟨s + 3, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp3]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k s).length) =
          ⟨s + 3 + (k - 1 - s) + 1, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp4]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k s).length) =
          ⟨s + 3 + (k - 1 - s) + 1 + s + 1, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp5]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k s).length) =
          ⟨s + 3 + (k - 1 - s) + 1 + s + 2, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp6]
    exact h3part

/-- Two strictly increasing lists with the same elements are equal. -/
lemma sortedLT_eq_of_mem_iff {l₁ l₂ : List ℕ} (h₁ : l₁.SortedLT) (h₂ : l₂.SortedLT)
    (h : ∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂' =>
      have hb : b ∈ ([] : List ℕ) := (h b).mpr (by simp)
      simp at hb
  | cons a l₁' ih =>
    cases l₂ with
    | nil =>
      have ha : a ∈ ([] : List ℕ) := (h a).mp (by simp)
      simp at ha
    | cons b l₂' =>
      have h1c := List.sortedLT_cons.mp h₁
      have h2c := List.sortedLT_cons.mp h₂
      have ha_mem : a ∈ b :: l₂' := (h a).mp (by simp)
      have hb_mem : b ∈ a :: l₁' := (h b).mpr (by simp)
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with e | hm
        · omega
        · exact le_of_lt (h2c.1 a hm)
      have hab_le : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with e | hm
        · omega
        · exact le_of_lt (h1c.1 b hm)
      have hab : a = b := le_antisymm hab_le hba
      subst hab
      have hanot1 : a ∉ l₁' := fun hm => lt_irrefl a (h1c.1 a hm)
      have hanot2 : a ∉ l₂' := fun hm => lt_irrefl a (h2c.1 a hm)
      congr 1
      apply ih h1c.2 h2c.2
      intro x
      by_cases hx : x = a
      · subst hx; simp [hanot1, hanot2]
      · have hx2 : x ∈ a :: l₁' ↔ x ∈ a :: l₂' := h x
        simp only [List.mem_cons, hx, false_or] at hx2
        exact hx2

/-- `Wk_part_getD` at a plain Nat index < length. -/
lemma Wk_part_at {k : ℕ} (t : ℕ) (ht : t < (W k k).length) :
    ((W k k).part ⟨t, ht⟩ : ℕ) =
      if t = 0 then 1
      else if t = 1 then 2
      else if t = 2 then 2
      else if t ≤ k + 2 then 1
      else if t = k + 3 then 2
      else if t ≤ 2 * k + 3 then 1
      else if t = 2 * k + 4 then 2
      else if t = 2 * k + 5 then 2
      else 1 := Wk_part_getD ⟨t, ht⟩

-- reason: the 11-branch part-chain case analysis needs extra headroom.
set_option maxHeartbeats 1600000 in
/-- A part `≥ 2` of `W k s` (`s < k`) sits at one of the six 2-positions. -/
lemma Ws_part_ge_two_mem {k s : ℕ} (hs : s < k) {t : ℕ} (ht : t < (W k s).length)
    (h2 : 2 ≤ ((W k s).part ⟨t, ht⟩ : ℕ)) :
    t = 1 ∨ t = 2 ∨ t = s + 3 ∨ t = s + 3 + (k - 1 - s) + 1 ∨
      t = s + 3 + (k - 1 - s) + 1 + s + 1 ∨ t = s + 3 + (k - 1 - s) + 1 + s + 2 := by
  rw [Ws_part_at hs t ht] at h2
  by_cases c0 : t = 0
  · simp [c0] at h2
  by_cases c1 : t = 1
  · exact Or.inl c1
  by_cases c2 : t = 2
  · exact Or.inr (Or.inl c2)
  by_cases c3 : t ≤ s + 2
  · simp [c0, c1, c2, c3] at h2
  by_cases c4 : t = s + 3
  · exact Or.inr (Or.inr (Or.inl c4))
  by_cases c5 : t ≤ s + 3 + (k - 1 - s)
  · simp [c0, c1, c2, c3, c4, c5] at h2
  by_cases c6 : t = s + 3 + (k - 1 - s) + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl c6)))
  by_cases c7 : t ≤ s + 3 + (k - 1 - s) + 1 + s
  · simp [c0, c1, c2, c3, c4, c5, c6, c7] at h2
  by_cases c8 : t = s + 3 + (k - 1 - s) + 1 + s + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c8))))
  by_cases c9 : t = s + 3 + (k - 1 - s) + 1 + s + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c9))))
  · simp [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] at h2

-- reason: the 9-branch part-chain case analysis needs extra headroom.
set_option maxHeartbeats 1600000 in
/-- A part `≥ 2` of `W k k` sits at one of the five 2-positions. -/
lemma Wk_part_ge_two_mem {k : ℕ} {t : ℕ} (ht : t < (W k k).length)
    (h2 : 2 ≤ ((W k k).part ⟨t, ht⟩ : ℕ)) :
    t = 1 ∨ t = 2 ∨ t = k + 3 ∨ t = 2 * k + 4 ∨ t = 2 * k + 5 := by
  rw [Wk_part_at t ht] at h2
  by_cases c0 : t = 0
  · simp [c0] at h2
  by_cases c1 : t = 1
  · exact Or.inl c1
  by_cases c2 : t = 2
  · exact Or.inr (Or.inl c2)
  by_cases c3 : t ≤ k + 2
  · simp [c0, c1, c2, c3] at h2
  by_cases c4 : t = k + 3
  · exact Or.inr (Or.inr (Or.inl c4))
  by_cases c5 : t ≤ 2 * k + 3
  · simp [c0, c1, c2, c3, c4, c5] at h2
  by_cases c6 : t = 2 * k + 4
  · exact Or.inr (Or.inr (Or.inr (Or.inl c6)))
  by_cases c7 : t = 2 * k + 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr c7)))
  · simp [c0, c1, c2, c3, c4, c5, c6, c7] at h2

-- reason: the 9-branch part-chain case analysis needs extra headroom.
set_option maxHeartbeats 1600000 in
/-- Membership in `Uset (W k k)`: exactly the five 2-positions. -/
lemma mem_Uset_Wk {k : ℕ} {i : ℕ} :
    i ∈ Uset (W k k) ↔ i ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
  have hlen : (W k k).length = 2 * k + 7 := length_W_ge (by omega)
  constructor
  · intro hi
    rw [mem_Uset] at hi
    obtain ⟨h1, h2b, h3⟩ := hi
    have hi' : i < (W k k).length := by omega
    have hi'b : i < (W k k).blocks.length := by
      have h := PosComposition.length_def (W k k); omega
    rw [isTwoAt_iff hi'b] at h3
    have h3part : 2 ≤ ((W k k).part ⟨i, hi'⟩ : ℕ) := h3
    have hdisj := Wk_part_ge_two_mem hi' h3part
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hdisj with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_Uset]
    have hmem : 1 ≤ i ∧ i + 2 ≤ (W k k).length ∧ i < (W k k).length := by
      rw [hlen]
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨hmem.1, hmem.2.1, ?_⟩
    have hi'b : i < (W k k).blocks.length := by
      have h := PosComposition.length_def (W k k); omega
    rw [isTwoAt_iff hi'b]
    have h3part : 2 ≤ ((W k k).part ⟨i, hmem.2.2⟩ : ℕ) := by
      have hp1 : ((W k k).part ⟨1, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Wk_part_at (1) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_pos (by omega)]
      have hp2 : ((W k k).part ⟨2, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Wk_part_at (2) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp3 : ((W k k).part ⟨k + 3, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Wk_part_at (k + 3) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp4 : ((W k k).part ⟨2 * k + 4, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Wk_part_at (2 * k + 4) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hp5 : ((W k k).part ⟨2 * k + 5, by rw [hlen]; omega⟩ : ℕ) = 2 := by
        rw [Wk_part_at (2 * k + 5) (by rw [hlen]; omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rcases hi with h | h | h | h | h
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k k).length) = ⟨1, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp1]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k k).length) = ⟨2, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp2]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k k).length) = ⟨k + 3, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp3]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k k).length) =
          ⟨2 * k + 4, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp4]
      · have e : (⟨i, hmem.2.2⟩ : Fin (W k k).length) =
          ⟨2 * k + 5, by rw [hlen]; omega⟩ := Fin.ext h
        rw [e, hp5]
    exact h3part

/-- `U (W k s)` (`s < k`) is the explicit list of its six 2-positions. -/
lemma U_Ws {k s : ℕ} (hs : s < k) :
    U (W k s) = [1, 2, s + 3, s + 3 + (k - 1 - s) + 1,
      s + 3 + (k - 1 - s) + 1 + s + 1, s + 3 + (k - 1 - s) + 1 + s + 2] := by
  have hsorted : ([1, 2, s + 3, s + 3 + (k - 1 - s) + 1,
      s + 3 + (k - 1 - s) + 1 + s + 1, s + 3 + (k - 1 - s) + 1 + s + 2] : List ℕ).SortedLT := by
    simp only [List.sortedLT_cons, List.sortedLT_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b hb <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> omega
  apply sortedLT_eq_of_mem_iff (U_sortedLT (W k s)) hsorted
  intro x
  rw [mem_U, mem_Uset_Ws hs]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]

/-- `U (W k k)` is the explicit list of its five 2-positions. -/
lemma U_Wk {k : ℕ} : U (W k k) = [1, 2, k + 3, 2 * k + 4, 2 * k + 5] := by
  have hsorted : ([1, 2, k + 3, 2 * k + 4, 2 * k + 5] : List ℕ).SortedLT := by
    simp only [List.sortedLT_cons, List.sortedLT_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro b hb <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> omega
  apply sortedLT_eq_of_mem_iff (U_sortedLT (W k k)) hsorted
  intro x
  rw [mem_U, mem_Uset_Wk]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]

lemma length_U_Ws {k s : ℕ} (hs : s < k) : (U (W k s)).length = 6 := by simp [U_Ws hs]

lemma length_U_Wk {k : ℕ} : (U (W k k)).length = 5 := by simp [U_Wk]

/-- Each candidate `W k j` satisfies the criterion `Crit k`. -/
lemma W_crit {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) : Crit k (W k j) := by
  by_cases hjk : j < k
  · have hl : (U (W k j)).length = 6 := length_U_Ws hjk
    have e1 : uAt (W k j) 1 = 2 := by simp [uAt, U_Ws hjk]
    have e2 : uAt (W k j) 2 = j + 3 := by simp [uAt, U_Ws hjk]
    have e3 : uAt (W k j) 3 = j + 3 + (k - 1 - j) + 1 := by simp [uAt, U_Ws hjk]
    have e4 : uAt (W k j) 4 = j + 3 + (k - 1 - j) + 1 + j + 1 := by simp [uAt, U_Ws hjk]
    refine ⟨⟨2, 4, by omega, by omega, by omega, ?_⟩, by omega, ?_⟩
    · rw [e2, e4]; omega
    · rw [hl, e1]
      show 2 + k + 1 ≤ uAt (W k j) 3
      rw [e3]; omega
  · have hjk2 : j = k := by omega
    rw [hjk2]
    have hl : (U (W k k)).length = 5 := length_U_Wk
    have e1 : uAt (W k k) 1 = 2 := by simp [uAt, U_Wk]
    have e2 : uAt (W k k) 2 = k + 3 := by simp [uAt, U_Wk]
    have e3 : uAt (W k k) 3 = 2 * k + 4 := by simp [uAt, U_Wk]
    refine ⟨⟨2, 3, by omega, by omega, by omega, ?_⟩, by omega, ?_⟩
    · rw [e2, e3]; omega
    · rw [hl, e1]
      show 2 + k + 1 ≤ uAt (W k k) 2
      rw [e2]; omega

/-- Each candidate `W k j` is prolific for `familyM k`. -/
lemma isProlific_W {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) :
    IsProlific (familyM k) (W k j) :=
  (isProlific_familyM_iff_crit k hk (W k j)).mpr (W_crit hk j hj)

/-- Bridge: `getD` of blocks at an in-range index is the part there. -/
lemma getD_blocks_eq_part {v : Comp} {q : ℕ} (hq : q < v.length) :
    (v.blocks.getD q 1 : ℕ) = (v.part ⟨q, hq⟩ : ℕ) := by
  have hb : q < v.blocks.length := by
    have h := PosComposition.length_def v; omega
  have h1 : v.blocks.getD q 1 = v.blocks[q]'hb := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
    rfl
  have h2 : v.blocks[q]'hb = v.part ⟨q, hq⟩ := rfl
  rw [h1, h2]

-- reason: three 6-way counting chains funnel six disjunctions into omega.
set_option maxHeartbeats 1600000 in
/-- The candidates form an antichain: `W k i ≤ W k j` forces `i = j`. -/
lemma W_eq_of_compLe {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (h : compLe (W k i) (W k j)) :
    i = j := by
  by_cases hik : i < k
  · by_cases hjk : j < k
    · -- both below k: six 2-positions map onto six 2-positions; two gaps force a = b
      have step : ∀ {a b : ℕ}, a < k → b < k → compLe (W k a) (W k b) → a = b := by
        intro a b ha hb hab
        obtain ⟨f, hfmono, hfpart⟩ := exists_le_of_dominated hab
        have hla : ∀ t : ℕ, ∀ ht : t < (W k a).length, (W k a).part ⟨t, ht⟩ = 1 ∨ (W k a).part ⟨t, ht⟩ = 2 := by
          intro t ht
          have h2 : ((W k a).part ⟨t, ht⟩ : ℕ) ≤ 2 := by
            rw [Ws_part_at ha t ht]
            split_ifs <;> omega
          have hpos : 1 ≤ ((W k a).part ⟨t, ht⟩ : ℕ) := ((W k a).part ⟨t, ht⟩).pos
          have h3 : ((W k a).part ⟨t, ht⟩ : ℕ) = 1 ∨ ((W k a).part ⟨t, ht⟩ : ℕ) = 2 := by omega
          rcases h3 with h1 | h1
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h1)
        have hp2 : ∀ t : ℕ, ∀ ht : t < (W k a).length, ((W k a).part ⟨t, ht⟩ : ℕ) = 2 →
            t ∈ ({1, 2, a + 3, a + 3 + (k - 1 - a) + 1,
              a + 3 + (k - 1 - a) + 1 + a + 1, a + 3 + (k - 1 - a) + 1 + a + 2} : Finset ℕ) := by
          intro t ht h2eq
          have h2 : 2 ≤ ((W k a).part ⟨t, ht⟩ : ℕ) := by omega
          have hm := Ws_part_ge_two_mem ha ht h2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have hq2 : ∀ q : ℕ, ∀ hq : q < (W k b).length, ((W k b).part ⟨q, hq⟩ : ℕ) = 2 →
            q ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
              b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) := by
          intro q hq h2eq
          have h2 : 2 ≤ ((W k b).part ⟨q, hq⟩ : ℕ) := by omega
          have hm := Ws_part_ge_two_mem hb hq h2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have hmap : ∀ t : ℕ, ∀ ht : t < (W k a).length, ((W k a).part ⟨t, ht⟩ : ℕ) = 2 →
            ((W k b).part ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩ : ℕ) = 2 := by
          intro t ht h2eq
          have h2le : ((W k a).part ⟨t, ht⟩ : ℕ) ≤ 2 := by
            rw [Ws_part_at ha t ht]; split_ifs <;> omega
          have h1 : ((W k a).part ⟨t, ht⟩ : ℕ) ≤ ((W k b).blocks.getD (f ⟨t, ht⟩).1 1 : ℕ) :=
              hfpart ⟨t, ht⟩
          rw [getD_blocks_eq_part (f ⟨t, ht⟩).2] at h1
          have hdisj := (two_part_eq_one_or_two (w := W k b) (i := ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩) (by
            rw [Ws_part_at hb (f ⟨t, ht⟩).1 (f ⟨t, ht⟩).2]; split_ifs <;> omega))
          rcases hdisj with hone | htwo
          · have hone1 : ((W k b).part ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩ : ℕ) = 1 := by
              rw [hone]; rfl
            omega
          · rw [htwo]; rfl
        -- the six source 2-positions, as Fin indices of length_W_lt ha
        have hlenA : (W k a).length = k + 7 + a := length_W_lt ha
        have hlenB : (W k b).length = k + 7 + b := length_W_lt hb
        set P1 : ℕ := 1
        set P2 : ℕ := 2
        set P3 : ℕ := a + 3
        set P4 : ℕ := a + 3 + (k - 1 - a) + 1
        set P5 : ℕ := a + 3 + (k - 1 - a) + 1 + a + 1
        set P6 : ℕ := a + 3 + (k - 1 - a) + 1 + a + 2
        have hP3 : P3 = a + 3 := rfl
        have hP4 : P4 = k + 3 := by dsimp [P4]; omega
        have hP5 : P5 = k + 4 + a := by dsimp [P5]; omega
        have hP6 : P6 = k + 5 + a := by dsimp [P6]; omega
        have hlt12 : P1 < P2 := by omega
        have hlt23 : P2 < P3 := by omega
        have hlt34 : P3 < P4 := by omega
        have hlt45 : P4 < P5 := by omega
        have hlt56 : P5 < P6 := by omega
        have hA1 : ((W k a).part ⟨P1, by rw [hlenA]; omega⟩ : ℕ) = 2 := by
          rw [Ws_part_at ha P1 (by rw [hlenA]; omega)]
          rw [if_neg (by omega), if_pos (by omega)]
        have hA2 : ((W k a).part ⟨P2, by rw [hlenA]; omega⟩ : ℕ) = 2 := by
          rw [Ws_part_at ha P2 (by rw [hlenA]; omega)]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hA3 : ((W k a).part ⟨P3, by rw [hlenA]; omega⟩ : ℕ) = 2 := by
          rw [Ws_part_at ha P3 (by rw [hlenA]; omega)]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hA4 : ((W k a).part ⟨P4, by rw [hlenA]; omega⟩ : ℕ) = 2 := by
          rw [Ws_part_at ha P4 (by rw [hlenA]; omega)]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hA5 : ((W k a).part ⟨P5, by rw [hlenA]; omega⟩ : ℕ) = 2 := by
          rw [Ws_part_at ha P5 (by rw [hlenA]; omega)]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hA6 : ((W k a).part ⟨P6, by rw [hlenA]; omega⟩ : ℕ) = 2 := by
          rw [Ws_part_at ha P6 (by rw [hlenA]; omega)]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        -- images B_i = (f at P_i).1, using hmap
        set B1 : ℕ := (f ⟨P1, by rw [hlenA]; omega⟩).1
        set B2 : ℕ := (f ⟨P2, by rw [hlenA]; omega⟩).1
        set B3 : ℕ := (f ⟨P3, by rw [hlenA]; omega⟩).1
        set B4 : ℕ := (f ⟨P4, by rw [hlenA]; omega⟩).1
        set B5 : ℕ := (f ⟨P5, by rw [hlenA]; omega⟩).1
        set B6 : ℕ := (f ⟨P6, by rw [hlenA]; omega⟩).1
        have hB1 : ((W k b).part ⟨B1, (f ⟨P1, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 :=
          hmap P1 _ hA1
        have hB2 : ((W k b).part ⟨B2, (f ⟨P2, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 :=
          hmap P2 _ hA2
        have hB3 : ((W k b).part ⟨B3, (f ⟨P3, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 :=
          hmap P3 _ hA3
        have hB4 : ((W k b).part ⟨B4, (f ⟨P4, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 :=
          hmap P4 _ hA4
        have hB5 : ((W k b).part ⟨B5, (f ⟨P5, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 :=
          hmap P5 _ hA5
        have hB6 : ((W k b).part ⟨B6, (f ⟨P6, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 :=
          hmap P6 _ hA6
        have hm1 : B1 ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
            b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) :=
          hq2 B1 _ hB1
        have hm2 : B2 ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
            b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) :=
          hq2 B2 _ hB2
        have hm3 : B3 ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
            b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) :=
          hq2 B3 _ hB3
        have hm4 : B4 ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
            b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) :=
          hq2 B4 _ hB4
        have hm5 : B5 ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
            b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) :=
          hq2 B5 _ hB5
        have hm6 : B6 ∈ ({1, 2, b + 3, b + 3 + (k - 1 - b) + 1,
            b + 3 + (k - 1 - b) + 1 + b + 1, b + 3 + (k - 1 - b) + 1 + b + 2} : Finset ℕ) :=
          hq2 B6 _ hB6
        have hg12 : B1 < B2 := hfmono (show (⟨P1, by rw [hlenA]; omega⟩ : Fin (W k a).length) <
          ⟨P2, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt12)
        have hg23 : B2 < B3 := hfmono (show (⟨P2, by rw [hlenA]; omega⟩ : Fin (W k a).length) <
          ⟨P3, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt23)
        have hg34 : B3 < B4 := hfmono (show (⟨P3, by rw [hlenA]; omega⟩ : Fin (W k a).length) <
          ⟨P4, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt34)
        have hg45 : B4 < B5 := hfmono (show (⟨P4, by rw [hlenA]; omega⟩ : Fin (W k a).length) <
          ⟨P5, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt45)
        have hg56 : B5 < B6 := hfmono (show (⟨P5, by rw [hlenA]; omega⟩ : Fin (W k a).length) <
          ⟨P6, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt56)
        have hQ2 : B2 = 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4 hm5 hm6
          omega
        have hQ3 : B3 = b + 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4 hm5 hm6
          omega
        have hQ4 : B4 = k + 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4 hm5 hm6
          omega
        have hgap := strictMono_fin_add hfmono (i := ⟨P3, by rw [hlenA]; omega⟩)
          (j := ⟨P4, by rw [hlenA]; omega⟩) (Fin.mk_le_mk.mpr (by omega))
        have hr1 : (⟨P3, by rw [hlenA]; omega⟩ : Fin (W k a).length).1 = P3 := rfl
        have hr2 : (⟨P4, by rw [hlenA]; omega⟩ : Fin (W k a).length).1 = P4 := rfl
        rw [hr1, hr2] at hgap
        -- hgap: B3 + (P4 - P3) ≤ B4, i.e. b + 3 + (k - 1 - a) ≤ k + 3, so b ≤ a
        have hg12' : B1 + (P2 - P1) ≤ B2 := by
          have hg := strictMono_fin_add hfmono (i := ⟨P1, by rw [hlenA]; omega⟩)
            (j := ⟨P2, by rw [hlenA]; omega⟩) (Fin.mk_le_mk.mpr (by omega))
          have hr1' : (⟨P1, by rw [hlenA]; omega⟩ : Fin (W k a).length).1 = P1 := rfl
          have hr2' : (⟨P2, by rw [hlenA]; omega⟩ : Fin (W k a).length).1 = P2 := rfl
          rw [hr1', hr2'] at hg
          exact hg
        have hg23' : B2 + (P3 - P2) ≤ B3 := by
          have hg := strictMono_fin_add hfmono (i := ⟨P2, by rw [hlenA]; omega⟩)
            (j := ⟨P3, by rw [hlenA]; omega⟩) (Fin.mk_le_mk.mpr (by omega))
          have hr1' : (⟨P2, by rw [hlenA]; omega⟩ : Fin (W k a).length).1 = P2 := rfl
          have hr2' : (⟨P3, by rw [hlenA]; omega⟩ : Fin (W k a).length).1 = P3 := rfl
          rw [hr1', hr2'] at hg
          exact hg
        -- hg23': 2 + (a + 1) ≤ b + 3, so a ≤ b; combined with hgap gives a = b
        have eB2 : B2 = (f ⟨P2, by rw [hlenA]; omega⟩).1 := rfl
        have eB3 : B3 = (f ⟨P3, by rw [hlenA]; omega⟩).1 := rfl
        have eB4 : B4 = (f ⟨P4, by rw [hlenA]; omega⟩).1 := rfl
        omega
      exact step hik hjk h
    · -- j = k: six 2-positions of W k i land among the five of W k k
      have hjk2 : j = k := by omega
      rw [hjk2] at h
      obtain ⟨f, hfmono, hfpart⟩ := exists_le_of_dominated h
      have hlenA : (W k i).length = k + 7 + i := length_W_lt hik
      have hmap : ∀ t : ℕ, ∀ ht : t < (W k i).length, ((W k i).part ⟨t, ht⟩ : ℕ) = 2 →
          ((W k k).part ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩ : ℕ) = 2 := by
        intro t ht h2eq
        have h1 : ((W k i).part ⟨t, ht⟩ : ℕ) ≤ ((W k k).blocks.getD (f ⟨t, ht⟩).1 1 : ℕ) :=
          hfpart ⟨t, ht⟩
        rw [getD_blocks_eq_part (f ⟨t, ht⟩).2] at h1
        have hdisj := (two_part_eq_one_or_two (w := W k k) (i := ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩) (by
          rw [Wk_part_at (f ⟨t, ht⟩).1 (f ⟨t, ht⟩).2]; split_ifs <;> omega))
        rcases hdisj with hone | htwo
        · have hone1 : ((W k k).part ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩ : ℕ) = 1 := by
            have : ((W k k).part ⟨(f ⟨t, ht⟩).1, (f ⟨t, ht⟩).2⟩ : ℕ) = 1 := by rw [hone]; rfl
            exact this
          omega
        · rw [htwo]; rfl
      set P1 : ℕ := 1
      set P2 : ℕ := 2
      set P3 : ℕ := i + 3
      set P4 : ℕ := i + 3 + (k - 1 - i) + 1
      set P5 : ℕ := i + 3 + (k - 1 - i) + 1 + i + 1
      set P6 : ℕ := i + 3 + (k - 1 - i) + 1 + i + 2
      have hP4 : P4 = k + 3 := by dsimp [P4]; omega
      have hP5 : P5 = k + 4 + i := by dsimp [P5]; omega
      have hP6 : P6 = k + 5 + i := by dsimp [P6]; omega
      have hlt12 : P1 < P2 := by omega
      have hlt23 : P2 < P3 := by omega
      have hlt34 : P3 < P4 := by omega
      have hlt45 : P4 < P5 := by omega
      have hlt56 : P5 < P6 := by omega
      have hAi : ∀ t : ℕ, ∀ ht : t < (W k i).length, t = P1 ∨ t = P2 ∨ t = P3 ∨ t = P4 ∨ t = P5 ∨ t = P6 →
          ((W k i).part ⟨t, ht⟩ : ℕ) = 2 := by
        intro t ht ht6
        rw [Ws_part_at hik t ht]
        rcases ht6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      set B1 : ℕ := (f ⟨P1, by rw [hlenA]; omega⟩).1
      set B2 : ℕ := (f ⟨P2, by rw [hlenA]; omega⟩).1
      set B3 : ℕ := (f ⟨P3, by rw [hlenA]; omega⟩).1
      set B4 : ℕ := (f ⟨P4, by rw [hlenA]; omega⟩).1
      set B5 : ℕ := (f ⟨P5, by rw [hlenA]; omega⟩).1
      set B6 : ℕ := (f ⟨P6, by rw [hlenA]; omega⟩).1
      have hB1 : ((W k k).part ⟨B1, (f ⟨P1, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 := by
        apply hmap P1 _ _
        apply hAi
        exact Or.inl rfl
      have hB2 : ((W k k).part ⟨B2, (f ⟨P2, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 := by
        apply hmap P2 _ _
        apply hAi
        exact Or.inr (Or.inl rfl)
      have hB3 : ((W k k).part ⟨B3, (f ⟨P3, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 := by
        apply hmap P3 _ _
        apply hAi
        exact Or.inr (Or.inr (Or.inl rfl))
      have hB4 : ((W k k).part ⟨B4, (f ⟨P4, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 := by
        apply hmap P4 _ _
        apply hAi
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      have hB5 : ((W k k).part ⟨B5, (f ⟨P5, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 := by
        apply hmap P5 _ _
        apply hAi
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hB6 : ((W k k).part ⟨B6, (f ⟨P6, by rw [hlenA]; omega⟩).2⟩ : ℕ) = 2 := by
        apply hmap P6 _ _
        apply hAi
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hm1 : B1 ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
        have h2 : 2 ≤ ((W k k).part ⟨B1, (f ⟨P1, by rw [hlenA]; omega⟩).2⟩ : ℕ) := by omega
        have hm := Wk_part_ge_two_mem (f ⟨P1, by rw [hlenA]; omega⟩).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hm2 : B2 ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
        have h2 : 2 ≤ ((W k k).part ⟨B2, (f ⟨P2, by rw [hlenA]; omega⟩).2⟩ : ℕ) := by omega
        have hm := Wk_part_ge_two_mem (f ⟨P2, by rw [hlenA]; omega⟩).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hm3 : B3 ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
        have h2 : 2 ≤ ((W k k).part ⟨B3, (f ⟨P3, by rw [hlenA]; omega⟩).2⟩ : ℕ) := by omega
        have hm := Wk_part_ge_two_mem (f ⟨P3, by rw [hlenA]; omega⟩).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hm4 : B4 ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
        have h2 : 2 ≤ ((W k k).part ⟨B4, (f ⟨P4, by rw [hlenA]; omega⟩).2⟩ : ℕ) := by omega
        have hm := Wk_part_ge_two_mem (f ⟨P4, by rw [hlenA]; omega⟩).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hm5 : B5 ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
        have h2 : 2 ≤ ((W k k).part ⟨B5, (f ⟨P5, by rw [hlenA]; omega⟩).2⟩ : ℕ) := by omega
        have hm := Wk_part_ge_two_mem (f ⟨P5, by rw [hlenA]; omega⟩).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hm6 : B6 ∈ ({1, 2, k + 3, 2 * k + 4, 2 * k + 5} : Finset ℕ) := by
        have h2 : 2 ≤ ((W k k).part ⟨B6, (f ⟨P6, by rw [hlenA]; omega⟩).2⟩ : ℕ) := by omega
        have hm := Wk_part_ge_two_mem (f ⟨P6, by rw [hlenA]; omega⟩).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hg12 : B1 < B2 := hfmono (show (⟨P1, by rw [hlenA]; omega⟩ : Fin (W k i).length) <
        ⟨P2, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt12)
      have hg23 : B2 < B3 := hfmono (show (⟨P2, by rw [hlenA]; omega⟩ : Fin (W k i).length) <
        ⟨P3, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt23)
      have hg34 : B3 < B4 := hfmono (show (⟨P3, by rw [hlenA]; omega⟩ : Fin (W k i).length) <
        ⟨P4, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt34)
      have hg45 : B4 < B5 := hfmono (show (⟨P4, by rw [hlenA]; omega⟩ : Fin (W k i).length) <
        ⟨P5, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt45)
      have hg56 : B5 < B6 := hfmono (show (⟨P5, by rw [hlenA]; omega⟩ : Fin (W k i).length) <
        ⟨P6, by rw [hlenA]; omega⟩ from Fin.mk_lt_mk.mpr hlt56)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4 hm5 hm6
      omega
  · -- i = k: W k k ≤ W k j
    have hik2 : i = k := by omega
    rw [hik2] at h
    by_cases hjk : j < k
    · by_cases hjk1 : j = k - 1
      · rw [hjk1] at h ⊢
        -- j = k - 1: equal sizes, different lengths
        have hsz1 : (W k k).size = 2 * k + 12 := size_W_ge (by omega)
        have hsz2 : (W k (k - 1)).size = 2 * k + 12 := by
          rw [size_W_lt (by omega)]; omega
        have hlen1 : (W k k).length = 2 * k + 7 := length_W_ge (by omega)
        have hlen2 : (W k (k - 1)).length = 2 * k + 6 := by
          rw [length_W_lt (by omega)]; omega
        have hle1 : (W k k).length ≤ (W k (k - 1)).length := length_le_of_compLe h
        have hle2 : (W k (k - 1)).length ≤ (W k k).length := by rw [hlen1, hlen2]; omega
        omega
      · -- j ≤ k - 2: size argument
        have hsz1 : (W k k).size ≤ (W k j).size := size_le_of_compLe h
        have e1 : (W k k).size = 2 * k + 12 := size_W_ge (by omega)
        have e2 : (W k j).size = k + 13 + j := size_W_lt hjk
        omega
    · -- j = k: i = k as well, done
      have hjk2 : j = k := by omega
      rw [hjk2]
      exact hik2

/-- Each candidate `W k j` is minimal prolific for `familyM k`. -/
lemma isMinimalProlific_W {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) :
    IsMinimalProlific (familyM k) (W k j) := by
  rw [isMinimalProlific_iff]
  refine ⟨isProlific_W hk j hj, fun v hv hle => ?_⟩
  rcases crit_exists_W hk ((isProlific_familyM_iff_crit k hk v).mp hv) with ⟨t, ht, htv⟩
  have htw : compLe (W k t) (W k j) := le_trans htv hle
  have htj : t = j := W_eq_of_compLe ht hj htw
  subst htj
  exact le_antisymm hle htv

/-- The minimal prolific compositions of `familyM k` are exactly the candidates. -/
lemma minProlific_familyM_eq_image {k : ℕ} (hk : 1 ≤ k) :
    minProlific (familyM k) = (Finset.range (k + 1)).image (W k) := by
  ext v
  rw [mem_minProlific_iff, Finset.mem_image]
  constructor
  · intro hv
    have hvpro : IsProlific (familyM k) v := (isMinimalProlific_iff.mp hv).1
    rcases crit_exists_W hk ((isProlific_familyM_iff_crit k hk v).mp hvpro) with ⟨j, hj, hjv⟩
    have hveq : W k j = v := (isMinimalProlific_iff.mp hv).2 (W k j) (isProlific_W hk j hj) hjv
    exact ⟨j, Finset.mem_range.mpr (by omega), hveq⟩
  · rintro ⟨j, hjr, rfl⟩
    have hj : j ≤ k := by
      have := Finset.mem_range.mp hjr; omega
    exact isMinimalProlific_W hk j hj

/-- The injectivity of `W k` on `Finset.range (k + 1)`, from the antichain property. -/
lemma W_injOn {k : ℕ} : Set.InjOn (W k) ↑(Finset.range (k + 1)) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have hkx : x ≤ k := by omega
  have hky : y ≤ k := by omega
  apply W_eq_of_compLe hkx hky
  rw [hxy]

/-- `familyM k` has exactly `k + 1` minimal prolific compositions (1 ≤ k). -/
lemma card_minProlific_familyM {k : ℕ} (hk : 1 ≤ k) :
    (minProlific (familyM k)).card = k + 1 := by
  rw [minProlific_familyM_eq_image hk, Finset.card_image_of_injOn W_injOn, Finset.card_range]

/-- Every multiplicity `r` occurs as the number of minimal prolific compositions of some `u`. -/
theorem exists_card_minProlific_eq (r : ℕ) : ∃ u : Comp, (minProlific u).card = r := by
  cases r with
  | zero =>
    exact ⟨PosComposition.singleton 2, by
      rw [minProlific_def, PosComposition.minimalProlificFinset_singleton_two, Finset.card_empty]⟩
  | succ r =>
    cases r with
    | zero => exact ⟨familyM 0, card_minProlific_familyM_zero⟩
    | succ r => exact ⟨familyM (r + 1), card_minProlific_familyM (by omega)⟩

/-- The Albert--Tannock conjecture (arXiv:1904.05533): every multiplicity occurs. -/
theorem albertTannock : AlbertTannockProlificConjecture :=
  Papers.arxiv_1904_05533.albertTannockProlificConjecture_iff.mpr exists_card_minProlific_eq

end Prol















