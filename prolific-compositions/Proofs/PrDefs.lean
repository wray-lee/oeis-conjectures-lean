import Mathlib.Tactic
import Papers.arxiv_1904_05533.FamilyM
import Proofs.PrComb

/-!
# Basic definitions and lemmas for the Albert--Tannock family `M_k`

`M_k = 122 1^k 221` (upstream `familyM k`), the candidate minimal prolific words
`W_j` (`0 ≤ j ≤ k`), the list `U` of internal positions with part `≥ 2`, and the
step lemmas for the upstream automaton `prefixStep` on `M_k`.
-/

namespace Prol

open Papers.arxiv_1904_05533 Combinatorics

/-! ### The family `M_k` -/

lemma length_familyM (k : ℕ) : (familyM k).length = k + 6 := by
  rw [PosComposition.length_def, blocks_familyM]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

lemma part_familyM_zero (k : ℕ) (h : 0 < (familyM k).length) :
    (familyM k).part ⟨0, h⟩ = 1 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[0]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 1 := by
    simp
  exact key

lemma part_familyM_one (k : ℕ) (h : 1 < (familyM k).length) :
    (familyM k).part ⟨1, h⟩ = 2 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[1]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 2 := by
    simp
  exact key

lemma part_familyM_two (k : ℕ) (h : 2 < (familyM k).length) :
    (familyM k).part ⟨2, h⟩ = 2 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[2]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 2 := by
    simp
  exact key

lemma part_familyM_mid (k : ℕ) {i : ℕ} (hi1 : 3 ≤ i) (hi2 : i ≤ k + 2)
    (h : i < (familyM k).length) : (familyM k).part ⟨i, h⟩ = 1 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[i]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 1 := by
    rw [List.getElem_append_right (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_replicate]
  exact key

lemma part_familyM_k3 (k : ℕ) (h : k + 3 < (familyM k).length) :
    (familyM k).part ⟨k + 3, h⟩ = 2 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[k + 3]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 2 := by
    rw [List.getElem_append_right (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp
  exact key

lemma part_familyM_k4 (k : ℕ) (h : k + 4 < (familyM k).length) :
    (familyM k).part ⟨k + 4, h⟩ = 2 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[k + 4]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 2 := by
    rw [List.getElem_append_right (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp
  exact key

lemma part_familyM_k5 (k : ℕ) (h : k + 5 < (familyM k).length) :
    (familyM k).part ⟨k + 5, h⟩ = 1 := by
  have key : (([1, 2, 2] ++ (List.replicate k 1 ++ [2, 2, 1]) : List ℕ+))[k + 5]'(by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega) = 1 := by
    rw [List.getElem_append_right (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp
  exact key

/-! ### The automaton step `prefixStep` on `M_k` -/

lemma prefixStep_familyM_zero (k : ℕ) (x : ℕ+) : prefixStep (familyM k) 0 x = 1 := by
  rw [prefixStep_def]
  have h : 0 < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_zero k h]
  simp [PNat.one_le x]

lemma prefixStep_familyM_one (k : ℕ) (x : ℕ+) :
    prefixStep (familyM k) 1 x = if (2 : ℕ+) ≤ x then 2 else 1 := by
  rw [prefixStep_def]
  have h : 1 < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_one k h]

lemma prefixStep_familyM_two (k : ℕ) (x : ℕ+) :
    prefixStep (familyM k) 2 x = if (2 : ℕ+) ≤ x then 3 else 2 := by
  rw [prefixStep_def]
  have h : 2 < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_two k h]

lemma prefixStep_familyM_mid (k : ℕ) {p : ℕ} (hp1 : 3 ≤ p) (hp2 : p ≤ k + 2) (x : ℕ+) :
    prefixStep (familyM k) p x = p + 1 := by
  rw [prefixStep_def]
  have h : p < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_mid k hp1 hp2 h]
  simp [PNat.one_le x]

lemma prefixStep_familyM_k3 (k : ℕ) (x : ℕ+) :
    prefixStep (familyM k) (k + 3) x = if (2 : ℕ+) ≤ x then k + 4 else k + 3 := by
  rw [prefixStep_def]
  have h : k + 3 < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_k3 k h]

lemma prefixStep_familyM_k4 (k : ℕ) (x : ℕ+) :
    prefixStep (familyM k) (k + 4) x = if (2 : ℕ+) ≤ x then k + 5 else k + 4 := by
  rw [prefixStep_def]
  have h : k + 4 < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_k4 k h]

lemma prefixStep_familyM_k5 (k : ℕ) (x : ℕ+) :
    prefixStep (familyM k) (k + 5) x = k + 6 := by
  rw [prefixStep_def]
  have h : k + 5 < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_left h, part_familyM_k5 k h]
  simp [PNat.one_le x]

lemma prefixStep_familyM_ge (k : ℕ) {p : ℕ} (hp : k + 6 ≤ p) (x : ℕ+) :
    prefixStep (familyM k) p x = p := by
  rw [prefixStep_def]
  have h : ¬ p < (familyM k).length := by rw [length_familyM]; omega
  rw [dite_eq_right h]

/-! ### The candidate minimal prolific words `W_j` -/

/-- `W_j = 122 1^j 2 1^{k-1-j} 2 1^j 221` for `j < k`, and
`W_k = 122 1^k 2 1^k 221`. -/
def W (k j : ℕ) : Comp :=
  if j < k then
    ⟨[1, 2, 2] ++ List.replicate j 1 ++ [2] ++ List.replicate (k - 1 - j) 1 ++ [2] ++
      List.replicate j 1 ++ [2, 2, 1], by simp⟩
  else
    ⟨[1, 2, 2] ++ List.replicate k 1 ++ [2] ++ List.replicate k 1 ++ [2, 2, 1], by simp⟩

lemma blocks_W_lt {k j : ℕ} (hj : j < k) :
    (W k j).blocks = [1, 2, 2] ++ List.replicate j 1 ++ [2] ++
      List.replicate (k - 1 - j) 1 ++ [2] ++ List.replicate j 1 ++ [2, 2, 1] := by
  simp [W, hj]

lemma blocks_W_ge {k j : ℕ} (hj : ¬ j < k) :
    (W k j).blocks = [1, 2, 2] ++ List.replicate k 1 ++ [2] ++ List.replicate k 1 ++
      [2, 2, 1] := by
  simp [W, hj]

lemma length_W_lt {k j : ℕ} (hj : j < k) : (W k j).length = k + 7 + j := by
  rw [PosComposition.length_def, blocks_W_lt hj]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

lemma length_W_ge {k j : ℕ} (hj : ¬ j < k) : (W k j).length = 2 * k + 7 := by
  rw [PosComposition.length_def, blocks_W_ge hj]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

lemma size_W_lt {k j : ℕ} (hj : j < k) : (W k j).size = k + 13 + j := by
  rw [PosComposition.size_def, blocks_W_lt hj]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_nat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PNat.val_ofNat, mul_one]
  omega

lemma size_W_ge {k j : ℕ} (hj : ¬ j < k) : (W k j).size = 2 * k + 12 := by
  rw [PosComposition.size_def, blocks_W_ge hj]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_nat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PNat.val_ofNat, mul_one]
  omega

/-! ### The internal positions with part `≥ 2` -/

/-- `isTwoAt w i` says that the `i`-th block of `w` is at least `2`. -/
def isTwoAt (w : List ℕ+) (i : ℕ) : Bool :=
  match w[i]? with
  | some x => decide ((2 : ℕ) ≤ (x : ℕ))
  | none => false

/-- The finset of internal positions (0-indexed, `1 ≤ i ≤ n-2`) whose part is `≥ 2`. -/
def Uset (v : Comp) : Finset ℕ :=
  (Finset.range v.length).filter
    (fun i => 1 ≤ i ∧ i + 2 ≤ v.length ∧ isTwoAt v.blocks i = true)

/-- The sorted list of internal positions with part `≥ 2`. -/
def U (v : Comp) : List ℕ := (Uset v).sort (· ≤ ·)

lemma mem_Uset {v : Comp} {i : ℕ} :
    i ∈ Uset v ↔ 1 ≤ i ∧ i + 2 ≤ v.length ∧ isTwoAt v.blocks i = true := by
  simp only [Uset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2, h3⟩

lemma isTwoAt_iff {w : List ℕ+} {i : ℕ} (h : i < w.length) :
    isTwoAt w i = true ↔ (2 : ℕ) ≤ (w[i] : ℕ) := by
  simp [isTwoAt, List.getElem?_eq_getElem h]

lemma mem_U {v : Comp} {i : ℕ} : i ∈ U v ↔ i ∈ Uset v := by
  simp [U]

lemma U_sortedLT (v : Comp) : (U v).SortedLT := Finset.sortedLT_sort (Uset v)

lemma U_nodup (v : Comp) : (U v).Nodup := Finset.sort_nodup _ _

lemma U_length (v : Comp) : (U v).length = (Uset v).card := by
  simp [U]

lemma U_getElem_mem {v : Comp} {i : ℕ} (hi : i < (U v).length) : (U v)[i] ∈ Uset v := by
  rw [← mem_U]; exact List.getElem_mem hi

lemma U_getElem_one_le {v : Comp} {i : ℕ} (hi : i < (U v).length) : 1 ≤ (U v)[i] :=
  (mem_Uset.mp (U_getElem_mem hi)).1

lemma U_getElem_add_two_le {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    (U v)[i] + 2 ≤ v.length := (mem_Uset.mp (U_getElem_mem hi)).2.1

lemma U_getElem_lt_length {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    (U v)[i] < v.blocks.length := by
  have h := (mem_Uset.mp (U_getElem_mem hi)).2.1
  rw [PosComposition.length_def] at h
  omega

lemma U_getElem_two {v : Comp} {i : ℕ} (hi : i < (U v).length) :
    2 ≤ (v.blocks[(U v)[i]]'(U_getElem_lt_length hi) : ℕ) := by
  have h := (mem_Uset.mp (U_getElem_mem hi)).2.2
  rw [isTwoAt_iff (U_getElem_lt_length hi)] at h
  exact h

lemma U_getElem_lt {v : Comp} {i j : ℕ} (hij : i < j) (hj : j < (U v).length) :
    (U v)[i] < (U v)[j] :=
  (U_sortedLT v).getElem_lt_getElem_of_lt hij

lemma U_getElem_le {v : Comp} {i j : ℕ} (hij : i ≤ j) (hj : j < (U v).length) :
    (U v)[i] ≤ (U v)[j] :=
  (U_sortedLT v).sortedLE.getElem_le_getElem_of_le hij

lemma U_idxOf_lt_length {v : Comp} {x : ℕ} (hx : x ∈ U v) : (U v).idxOf x < (U v).length :=
  List.idxOf_lt_length_iff.mpr hx

lemma U_getElem_idxOf {v : Comp} {x : ℕ} (hx : x ∈ U v) :
    (U v)[(U v).idxOf x]'(U_idxOf_lt_length hx) = x :=
  List.getElem_idxOf (U_idxOf_lt_length hx)

lemma U_idxOf_lt_idxOf {v : Comp} {x y : ℕ} (hxy : x < y) (hx : x ∈ U v) (hy : y ∈ U v) :
    (U v).idxOf x < (U v).idxOf y := by
  have hxlt := U_idxOf_lt_length hx
  have hylt := U_idxOf_lt_length hy
  have hxget := U_getElem_idxOf hx
  have hyget := U_getElem_idxOf hy
  by_contra hle
  have hle' : (U v).idxOf y ≤ (U v).idxOf x := by omega
  rcases eq_or_lt_of_le hle' with heq | hlt
  · have hyx : y = x := (List.idxOf_inj hy).mp heq
    omega
  · have hlt2 := U_getElem_lt hlt hxlt
    omega

lemma mem_U_of_two {v : Comp} {i : ℕ} (hi : i < v.length) (h1 : 1 ≤ i) (h2 : i + 2 ≤ v.length)
    (h3 : 2 ≤ (v.blocks[i] : ℕ)) : i ∈ U v := by
  rw [mem_U, mem_Uset]
  exact ⟨h1, h2, (isTwoAt_iff hi).mpr h3⟩

end Prol
