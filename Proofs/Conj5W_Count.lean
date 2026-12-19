import Proofs.Conj5W_Chain
import Proofs.Conj5W_Defs

/-!
# r106 α=5 拆链与合法词计数

`w5_split`：合法词 ≃ 各链的合法 S 串；`w5_count`：合法词个数等于冻结公式右边。
-/

namespace Leaper
open Finset

/-- 非 B 字母退回 `Fin 126`（B 也映到某处，只在非 B 时用）。 -/
def w5S (l : w5Letter) : Fin 126 := ⟨l.val % 126, Nat.mod_lt _ (by decide)⟩

theorem w5_S_cast (l : w5Letter) (h : l ≠ 126) : (w5S l).castSucc = l := by
  revert l; decide

theorem w5_S_of (y : Fin 126) : w5S y.castSucc = y := by
  revert y; decide

theorem w5_cast_ne (y : Fin 126) : (y.castSucc : w5Letter) ≠ 126 := by
  revert y; decide

/-- `w5Chain` 改写成对任意与 `atPos` 一致的 `P` 的条件。 -/
theorem w5_chain_iff {h : ℕ} (f : Fin h → Fin 126) (P : ℕ → w5Letter)
    (hP : ∀ i ≤ h, P i = if hi : i < h then (f ⟨i,hi⟩).castSucc else 126) :
    w5Chain h f ↔ ∀ i ≤ h, w5Compat (if i = 0 then 126 else P (i-1)) (P i) := by
  dsimp only [w5Chain]
  refine forall₂_congr fun i hi => ?_
  rw [hP i hi]
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte]
  · rw [if_neg h0, if_neg h0, hP (i-1) (by omega)]

variable {d r : ℕ}

abbrev w5Chains (d r : ℕ) :=
  (j : Fin r) → {f : Fin (w5Len d r j.val) → Fin 126 // w5Chain (w5Len d r j.val) f}

/-- 链 `j` 第 `i` 位的字母；越界与链尾都是 B。 -/
def w5Val (F : w5Chains d r) (j i : ℕ) : w5Letter :=
  if hj : j < r then
    if hi : i < w5Len d r j then ((F ⟨j,hj⟩).1 ⟨i,hi⟩).castSucc else 126
  else 126

theorem w5_val_126 (F : w5Chains d r) {j i : ℕ} (hj : j < r) :
    w5Val F j i = 126 ↔ w5Len d r j ≤ i := by
  unfold w5Val
  rw [dif_pos hj]
  split
  · next hi => exact ⟨fun h => absurd h (w5_cast_ne _), fun h => by omega⟩
  · next hi => exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem w5_val_chain (F : w5Chains d r) {j : ℕ} (hj : j < r) :
    ∀ i ≤ w5Len d r j, w5Compat (if i = 0 then 126 else w5Val F j (i-1)) (w5Val F j i) :=
  (w5_chain_iff _ (w5Val F j) fun i _ => by rw [w5Val, dif_pos hj]).1 (F ⟨j,hj⟩).2

/-- 各链拼回整词：位置 `x` 属于链 `x % r` 第 `x / r` 位。 -/
def w5Glue (F : w5Chains d r) : w5Word d := fun x => w5Val F (x.val % r) (x.val / r)

theorem w5_at_glue (F : w5Chains d r) {x : ℕ} (hx : x < d) :
    w5At (w5Glue F) x = w5Val F (x % r) (x / r) := by
  rw [w5At, dif_pos hx]; rfl

/-- `x < d` 时，`x` 是 S 位当且仅当 `x < d-r`。 -/
theorem w5_S_pos (hp : 0 < r) (hr : r < d) {x : ℕ} :
    x / r < w5Len d r (x % r) ↔ x < d - r := by
  have h := (w5_bound hp hr (Nat.mod_lt x hp) (x / r)).1
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem w5_glue_legal (hp : 0 < r) (hr : r < d) (F : w5Chains d r) :
    w5Legal r (w5Glue F) := by
  have shape : w5Shape r (w5Glue F) := by
    intro x hx
    rw [w5_at_glue F hx, w5_val_126 F (Nat.mod_lt x hp), ← not_lt, w5_S_pos hp hr]
    omega
  refine ⟨shape, fun x hx => ?_⟩
  by_cases hs : x < d - r
  · have e : (x + r) % d = x + r := Nat.mod_eq_of_lt (by omega)
    have e1 : (x + r) % r = x % r := by rw [Nat.add_mod_right]
    have e2 : (x + r) / r = x / r + 1 := by rw [Nat.add_div_right _ hp]
    rw [e, w5_at_glue F hx, w5_at_glue F (by omega), e1, e2]
    have := w5_val_chain F (Nat.mod_lt x hp) (x / r + 1)
      (by have := (w5_S_pos hp hr).2 hs; omega)
    simpa using this
  · have e : (x + r) % d = x + r - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hj : x + r - d < r := by omega
    have hB : w5At (w5Glue F) x = 126 := (shape x hx).2 (by omega)
    rw [hB, e, w5_at_glue F (by omega), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    simpa using w5_val_chain F hj 0 (Nat.zero_le _)

/-- 由合法词读出链 `j`：位置 `j + r*i`。 -/
theorem w5_read_pos (hp : 0 < r) (hr : r < d) {W : w5Word d} (hW : w5Shape r W)
    {j : ℕ} (hj : j < r) {i : ℕ} (hi : i ≤ w5Len d r j) :
    w5At W (j + r*i) = if h : i < w5Len d r j then (w5S (w5At W (j + r*i))).castSucc else 126 := by
  have hb := w5_bound hp hr hj i
  have hx : j + r*i < d := hb.2.2 hi
  split
  · next h =>
    exact (w5_S_cast _ fun h10 => by have := (hW _ hx).1 h10; have := hb.1.2 h; omega).symm
  · next h =>
    exact (hW _ hx).2 (by have := mt hb.1.1 h; omega)

theorem w5_read_chain (hp : 0 < r) (hr : r < d) {W : w5Word d} (hW : w5Legal r W)
    {j : ℕ} (hj : j < r) :
    w5Chain (w5Len d r j) (fun i => w5S (w5At W (j + r*i.val))) := by
  refine (w5_chain_iff _ (fun i => w5At W (j + r*i))
    fun i hi => w5_read_pos hp hr hW.1 hj hi).2 fun i hi => ?_
  have hb := w5_bound hp hr hj
  by_cases h0 : i = 0
  · subst h0
    have hx : j + (d - r) < d := by omega
    have hB : w5At W (j + (d - r)) = 126 := (hW.1 _ hx).2 (by omega)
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
theorem w5_glue_read (hp : 0 < r) (hr : r < d) {W : w5Word d} (hW : w5Legal r W) :
    w5Glue (d := d) (fun j : Fin r => (⟨fun i => w5S (w5At W (j.val + r*i.val)),
      w5_read_chain hp hr hW j.2⟩ :
        {f : Fin (w5Len d r j.val) → Fin 126 // w5Chain (w5Len d r j.val) f})) = W := by
  funext x
  have hm := Nat.mod_lt x.val hp
  have hx : w5At W x.val = W x := by rw [w5At, dif_pos x.2]
  simp only [w5Glue]
  rw [w5Val, dif_pos hm]
  split
  · next h =>
    dsimp only
    rw [Nat.mod_add_div, hx]
    exact w5_S_cast _ fun h10 => by
      have := (hW.1 _ x.2).1 (hx ▸ h10); have := (w5_S_pos hp hr).1 h; omega
  · next h =>
    rw [← hx]
    exact ((hW.1 _ x.2).2 (by have := mt (w5_S_pos hp hr).2 h; omega)).symm

/-- 合法词与各链合法 S 串一一对应。 -/
def w5_split (hp : 0 < r) (hr : r < d) :
    {W : w5Word d // w5Legal r W} ≃
      ((j : Fin r) → {f : Fin (w5Len d r j.val) → Fin 126 // w5Chain (w5Len d r j.val) f}) where
  toFun W := fun j => ⟨fun i => w5S (w5At W.1 (j.val + r*i.val)), w5_read_chain hp hr W.2 j.2⟩
  invFun F := ⟨w5Glue F, w5_glue_legal hp hr F⟩
  left_inv W := Subtype.ext (w5_glue_read hp hr W.2)
  right_inv F := by
    funext j
    refine Subtype.ext (funext fun i => ?_)
    have hx : j.val + r*i.val < d := ((w5_bound hp hr j.2 i.val).2.2 (Nat.le_of_lt i.2))
    change w5S (w5At (w5Glue F) (j.val + r*i.val)) = (F j).1 i
    have e1 : (j.val + r*i.val) % r = j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have e2 : (j.val + r*i.val) / r = i.val := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt j.2, Nat.zero_add]
    rw [w5_at_glue F hx, e1, e2, w5Val, dif_pos j.2, dif_pos i.2]
    exact w5_S_of _

theorem w5_count (hp : 0 < r) (hr : r < d) :
    Nat.card {W : w5Word d // w5Legal r W} =
      g5 ((d-r)/r+1)^((d-r)%r) * g5 ((d-r)/r)^(r-(d-r)%r) := by
  rw [Nat.card_congr (w5_split hp hr), Nat.card_pi]
  simp only [w5_chain_card]
  rw [Fin.prod_univ_eq_prod_range (fun j => g5 (w5Len d r j)) r]
  have ht : (d-r)%r < r := Nat.mod_lt _ hp
  rw [show range r = range ((d-r)%r + (r - (d-r)%r)) by congr 1; omega, prod_range_add]
  congr 1
  · rw [prod_congr rfl fun j hj => by
      rw [w5Len, if_pos (mem_range.1 hj)], prod_const, card_range]
  · rw [prod_congr rfl fun j _ => by
      rw [w5Len, if_neg (by omega), Nat.add_zero], prod_const, card_range]

#print axioms w5_split
#print axioms w5_count
end Leaper
