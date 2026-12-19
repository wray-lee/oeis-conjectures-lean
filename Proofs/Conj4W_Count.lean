import Proofs.Conj4W_Chain
import Proofs.Conj4W_Defs

/-!
# r99 α=4 拆链与合法词计数

`w4_split`：合法词 ≃ 各链的合法 S 串；`w4_count`：合法词个数等于冻结公式右边。
-/

namespace Leaper
open Finset

/-- 非 B 字母退回 `Fin 35`（B 也映到某处，只在非 B 时用）。 -/
def w4S (l : w4Letter) : Fin 35 := ⟨l.val % 35, Nat.mod_lt _ (by decide)⟩

theorem w4_S_cast (l : w4Letter) (h : l ≠ 35) : (w4S l).castSucc = l := by
  revert l; decide

theorem w4_S_of (y : Fin 35) : w4S y.castSucc = y := by
  revert y; decide

theorem w4_cast_ne (y : Fin 35) : (y.castSucc : w4Letter) ≠ 35 := by
  revert y; decide

/-- `w4Chain` 改写成对任意与 `atPos` 一致的 `P` 的条件。 -/
theorem w4_chain_iff {h : ℕ} (f : Fin h → Fin 35) (P : ℕ → w4Letter)
    (hP : ∀ i ≤ h, P i = if hi : i < h then (f ⟨i,hi⟩).castSucc else 35) :
    w4Chain h f ↔ ∀ i ≤ h, w4Compat (if i = 0 then 35 else P (i-1)) (P i) := by
  dsimp only [w4Chain]
  refine forall₂_congr fun i hi => ?_
  rw [hP i hi]
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte]
  · rw [if_neg h0, if_neg h0, hP (i-1) (by omega)]

variable {d r : ℕ}

abbrev w4Chains (d r : ℕ) :=
  (j : Fin r) → {f : Fin (w4Len d r j.val) → Fin 35 // w4Chain (w4Len d r j.val) f}

/-- 链 `j` 第 `i` 位的字母；越界与链尾都是 B。 -/
def w4Val (F : w4Chains d r) (j i : ℕ) : w4Letter :=
  if hj : j < r then
    if hi : i < w4Len d r j then ((F ⟨j,hj⟩).1 ⟨i,hi⟩).castSucc else 35
  else 35

theorem w4_val_35 (F : w4Chains d r) {j i : ℕ} (hj : j < r) :
    w4Val F j i = 35 ↔ w4Len d r j ≤ i := by
  unfold w4Val
  rw [dif_pos hj]
  split
  · next hi => exact ⟨fun h => absurd h (w4_cast_ne _), fun h => by omega⟩
  · next hi => exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem w4_val_chain (F : w4Chains d r) {j : ℕ} (hj : j < r) :
    ∀ i ≤ w4Len d r j, w4Compat (if i = 0 then 35 else w4Val F j (i-1)) (w4Val F j i) :=
  (w4_chain_iff _ (w4Val F j) fun i _ => by rw [w4Val, dif_pos hj]).1 (F ⟨j,hj⟩).2

/-- 各链拼回整词：位置 `x` 属于链 `x % r` 第 `x / r` 位。 -/
def w4Glue (F : w4Chains d r) : w4Word d := fun x => w4Val F (x.val % r) (x.val / r)

theorem w4_at_glue (F : w4Chains d r) {x : ℕ} (hx : x < d) :
    w4At (w4Glue F) x = w4Val F (x % r) (x / r) := by
  rw [w4At, dif_pos hx]; rfl

/-- `x < d` 时，`x` 是 S 位当且仅当 `x < d-r`。 -/
theorem w4_S_pos (hp : 0 < r) (hr : r < d) {x : ℕ} :
    x / r < w4Len d r (x % r) ↔ x < d - r := by
  have h := (w4_bound hp hr (Nat.mod_lt x hp) (x / r)).1
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem w4_glue_legal (hp : 0 < r) (hr : r < d) (F : w4Chains d r) :
    w4Legal r (w4Glue F) := by
  have shape : w4Shape r (w4Glue F) := by
    intro x hx
    rw [w4_at_glue F hx, w4_val_35 F (Nat.mod_lt x hp), ← not_lt, w4_S_pos hp hr]
    omega
  refine ⟨shape, fun x hx => ?_⟩
  by_cases hs : x < d - r
  · have e : (x + r) % d = x + r := Nat.mod_eq_of_lt (by omega)
    have e1 : (x + r) % r = x % r := by rw [Nat.add_mod_right]
    have e2 : (x + r) / r = x / r + 1 := by rw [Nat.add_div_right _ hp]
    rw [e, w4_at_glue F hx, w4_at_glue F (by omega), e1, e2]
    have := w4_val_chain F (Nat.mod_lt x hp) (x / r + 1)
      (by have := (w4_S_pos hp hr).2 hs; omega)
    simpa using this
  · have e : (x + r) % d = x + r - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hj : x + r - d < r := by omega
    have hB : w4At (w4Glue F) x = 35 := (shape x hx).2 (by omega)
    rw [hB, e, w4_at_glue F (by omega), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    simpa using w4_val_chain F hj 0 (Nat.zero_le _)

/-- 由合法词读出链 `j`：位置 `j + r*i`。 -/
theorem w4_read_pos (hp : 0 < r) (hr : r < d) {W : w4Word d} (hW : w4Shape r W)
    {j : ℕ} (hj : j < r) {i : ℕ} (hi : i ≤ w4Len d r j) :
    w4At W (j + r*i) = if h : i < w4Len d r j then (w4S (w4At W (j + r*i))).castSucc else 35 := by
  have hb := w4_bound hp hr hj i
  have hx : j + r*i < d := hb.2.2 hi
  split
  · next h =>
    exact (w4_S_cast _ fun h10 => by have := (hW _ hx).1 h10; have := hb.1.2 h; omega).symm
  · next h =>
    exact (hW _ hx).2 (by have := mt hb.1.1 h; omega)

theorem w4_read_chain (hp : 0 < r) (hr : r < d) {W : w4Word d} (hW : w4Legal r W)
    {j : ℕ} (hj : j < r) :
    w4Chain (w4Len d r j) (fun i => w4S (w4At W (j + r*i.val))) := by
  refine (w4_chain_iff _ (fun i => w4At W (j + r*i))
    fun i hi => w4_read_pos hp hr hW.1 hj hi).2 fun i hi => ?_
  have hb := w4_bound hp hr hj
  by_cases h0 : i = 0
  · subst h0
    have hx : j + (d - r) < d := by omega
    have hB : w4At W (j + (d - r)) = 35 := (hW.1 _ hx).2 (by omega)
    have e : (j + (d - r) + r) % d = j := by
      rw [show j + (d - r) + r = j + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have := hW.2 _ hx
    rw [hB, e] at this
    simpa using this
  · have hlt : j + r*(i-1) < d - r := (hb (i-1)).1.2 (by omega)
    have e : (j + r*(i-1) + r) % d = j + r*i := by
      rw [Nat.mod_eq_of_lt (by omega)]
      have : r*(i-1) + r = r*i := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have := hW.2 _ (by omega : j + r*(i-1) < d)
    rw [e] at this
    simpa [h0] using this

/-- 由合法词读出的各链再拼回，得到原词。 -/
theorem w4_glue_read (hp : 0 < r) (hr : r < d) {W : w4Word d} (hW : w4Legal r W) :
    w4Glue (d := d) (fun j : Fin r => (⟨fun i => w4S (w4At W (j.val + r*i.val)),
      w4_read_chain hp hr hW j.2⟩ :
        {f : Fin (w4Len d r j.val) → Fin 35 // w4Chain (w4Len d r j.val) f})) = W := by
  funext x
  have hm := Nat.mod_lt x.val hp
  have hx : w4At W x.val = W x := by rw [w4At, dif_pos x.2]
  simp only [w4Glue]
  rw [w4Val, dif_pos hm]
  split
  · next h =>
    dsimp only
    rw [Nat.mod_add_div, hx]
    exact w4_S_cast _ fun h10 => by
      have := (hW.1 _ x.2).1 (hx ▸ h10); have := (w4_S_pos hp hr).1 h; omega
  · next h =>
    rw [← hx]
    exact ((hW.1 _ x.2).2 (by have := mt (w4_S_pos hp hr).2 h; omega)).symm

/-- 合法词与各链合法 S 串一一对应。 -/
def w4_split (hp : 0 < r) (hr : r < d) :
    {W : w4Word d // w4Legal r W} ≃
      ((j : Fin r) → {f : Fin (w4Len d r j.val) → Fin 35 // w4Chain (w4Len d r j.val) f}) where
  toFun W := fun j => ⟨fun i => w4S (w4At W.1 (j.val + r*i.val)), w4_read_chain hp hr W.2 j.2⟩
  invFun F := ⟨w4Glue F, w4_glue_legal hp hr F⟩
  left_inv W := Subtype.ext (w4_glue_read hp hr W.2)
  right_inv F := by
    funext j
    refine Subtype.ext (funext fun i => ?_)
    have hx : j.val + r*i.val < d := ((w4_bound hp hr j.2 i.val).2.2 (Nat.le_of_lt i.2))
    change w4S (w4At (w4Glue F) (j.val + r*i.val)) = (F j).1 i
    have e1 : (j.val + r*i.val) % r = j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have e2 : (j.val + r*i.val) / r = i.val := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt j.2, Nat.zero_add]
    rw [w4_at_glue F hx, e1, e2, w4Val, dif_pos j.2, dif_pos i.2]
    exact w4_S_of _

theorem w4_count (hp : 0 < r) (hr : r < d) :
    Nat.card {W : w4Word d // w4Legal r W} =
      g4 ((d-r)/r+1)^((d-r)%r) * g4 ((d-r)/r)^(r-(d-r)%r) := by
  rw [Nat.card_congr (w4_split hp hr), Nat.card_pi]
  simp only [w4_chain_card]
  rw [Fin.prod_univ_eq_prod_range (fun j => g4 (w4Len d r j)) r]
  have ht : (d-r)%r < r := Nat.mod_lt _ hp
  rw [show range r = range ((d-r)%r + (r - (d-r)%r)) by congr 1; omega, prod_range_add]
  congr 1
  · rw [prod_congr rfl fun j hj => by
      rw [w4Len, if_pos (mem_range.1 hj)], prod_const, card_range]
  · rw [prod_congr rfl fun j _ => by
      rw [w4Len, if_neg (by omega), Nat.add_zero], prod_const, card_range]

#print axioms w4_split
#print axioms w4_count
end Leaper
