import Proofs.Conj3W_Chain

/-!
# r94 α=3 拆链与合法词计数（组 A 余下两条，主会话接手）

`w3_split`：合法词 ≃ 各链的合法 S 串；`w3_count`：合法词个数等于冻结公式右边。
-/

namespace Leaper
open Finset

/-- 非 B 字母退回 `Fin 10`（B 也映到某处，只在非 B 时用）。 -/
def w3S (l : w3Letter) : Fin 10 := ⟨l.val % 10, Nat.mod_lt _ (by decide)⟩

theorem w3_S_cast (l : w3Letter) (h : l ≠ 10) : (w3S l).castSucc = l := by
  revert l; decide

theorem w3_S_of (y : Fin 10) : w3S y.castSucc = y := by
  revert y; decide

theorem w3_cast_ne (y : Fin 10) : (y.castSucc : w3Letter) ≠ 10 := by
  revert y; decide

/-- `w3Chain` 改写成对任意与 `atPos` 一致的 `P` 的条件。 -/
theorem w3_chain_iff {h : ℕ} (f : Fin h → Fin 10) (P : ℕ → w3Letter)
    (hP : ∀ i ≤ h, P i = if hi : i < h then (f ⟨i,hi⟩).castSucc else 10) :
    w3Chain h f ↔ ∀ i ≤ h, w3Compat (if i = 0 then 10 else P (i-1)) (P i) := by
  dsimp only [w3Chain]
  refine forall₂_congr fun i hi => ?_
  rw [hP i hi]
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte]
  · rw [if_neg h0, if_neg h0, hP (i-1) (by omega)]

variable {d r : ℕ}

abbrev w3Chains (d r : ℕ) :=
  (j : Fin r) → {f : Fin (w3Len d r j.val) → Fin 10 // w3Chain (w3Len d r j.val) f}

/-- 链 `j` 第 `i` 位的字母；越界与链尾都是 B。 -/
def w3Val (F : w3Chains d r) (j i : ℕ) : w3Letter :=
  if hj : j < r then
    if hi : i < w3Len d r j then ((F ⟨j,hj⟩).1 ⟨i,hi⟩).castSucc else 10
  else 10

theorem w3_val_ten (F : w3Chains d r) {j i : ℕ} (hj : j < r) :
    w3Val F j i = 10 ↔ w3Len d r j ≤ i := by
  unfold w3Val
  rw [dif_pos hj]
  split
  · next hi => exact ⟨fun h => absurd h (w3_cast_ne _), fun h => by omega⟩
  · next hi => exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem w3_val_chain (F : w3Chains d r) {j : ℕ} (hj : j < r) :
    ∀ i ≤ w3Len d r j, w3Compat (if i = 0 then 10 else w3Val F j (i-1)) (w3Val F j i) :=
  (w3_chain_iff _ (w3Val F j) fun i _ => by rw [w3Val, dif_pos hj]).1 (F ⟨j,hj⟩).2

/-- 各链拼回整词：位置 `x` 属于链 `x % r` 第 `x / r` 位。 -/
def w3Glue (F : w3Chains d r) : w3Word d := fun x => w3Val F (x.val % r) (x.val / r)

theorem w3_at_glue (F : w3Chains d r) {x : ℕ} (hx : x < d) :
    w3At (w3Glue F) x = w3Val F (x % r) (x / r) := by
  rw [w3At, dif_pos hx]; rfl

/-- `x < d` 时，`x` 是 S 位当且仅当 `x < d-r`。 -/
theorem w3_S_pos (hp : 0 < r) (hr : r < d) {x : ℕ} :
    x / r < w3Len d r (x % r) ↔ x < d - r := by
  have h := (w3_bound hp hr (Nat.mod_lt x hp) (x / r)).1
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem w3_glue_legal (hp : 0 < r) (hr : r < d) (F : w3Chains d r) :
    w3Legal r (w3Glue F) := by
  have shape : w3Shape r (w3Glue F) := by
    intro x hx
    rw [w3_at_glue F hx, w3_val_ten F (Nat.mod_lt x hp), ← not_lt, w3_S_pos hp hr]
    omega
  refine ⟨shape, fun x hx => ?_⟩
  by_cases hs : x < d - r
  · have e : (x + r) % d = x + r := Nat.mod_eq_of_lt (by omega)
    have e1 : (x + r) % r = x % r := by rw [Nat.add_mod_right]
    have e2 : (x + r) / r = x / r + 1 := by rw [Nat.add_div_right _ hp]
    rw [e, w3_at_glue F hx, w3_at_glue F (by omega), e1, e2]
    have := w3_val_chain F (Nat.mod_lt x hp) (x / r + 1)
      (by have := (w3_S_pos hp hr).2 hs; omega)
    simpa using this
  · have e : (x + r) % d = x + r - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hj : x + r - d < r := by omega
    have hB : w3At (w3Glue F) x = 10 := (shape x hx).2 (by omega)
    rw [hB, e, w3_at_glue F (by omega), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    simpa using w3_val_chain F hj 0 (Nat.zero_le _)

/-- 由合法词读出链 `j`：位置 `j + r*i`。 -/
theorem w3_read_pos (hp : 0 < r) (hr : r < d) {W : w3Word d} (hW : w3Shape r W)
    {j : ℕ} (hj : j < r) {i : ℕ} (hi : i ≤ w3Len d r j) :
    w3At W (j + r*i) = if h : i < w3Len d r j then (w3S (w3At W (j + r*i))).castSucc else 10 := by
  have hb := w3_bound hp hr hj i
  have hx : j + r*i < d := hb.2.2 hi
  split
  · next h =>
    exact (w3_S_cast _ fun h10 => by have := (hW _ hx).1 h10; have := hb.1.2 h; omega).symm
  · next h =>
    exact (hW _ hx).2 (by have := mt hb.1.1 h; omega)

theorem w3_read_chain (hp : 0 < r) (hr : r < d) {W : w3Word d} (hW : w3Legal r W)
    {j : ℕ} (hj : j < r) :
    w3Chain (w3Len d r j) (fun i => w3S (w3At W (j + r*i.val))) := by
  refine (w3_chain_iff _ (fun i => w3At W (j + r*i))
    fun i hi => w3_read_pos hp hr hW.1 hj hi).2 fun i hi => ?_
  have hb := w3_bound hp hr hj
  by_cases h0 : i = 0
  · subst h0
    have hx : j + (d - r) < d := by omega
    have hB : w3At W (j + (d - r)) = 10 := (hW.1 _ hx).2 (by omega)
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
theorem w3_glue_read (hp : 0 < r) (hr : r < d) {W : w3Word d} (hW : w3Legal r W) :
    w3Glue (d := d) (fun j : Fin r => (⟨fun i => w3S (w3At W (j.val + r*i.val)),
      w3_read_chain hp hr hW j.2⟩ :
        {f : Fin (w3Len d r j.val) → Fin 10 // w3Chain (w3Len d r j.val) f})) = W := by
  funext x
  have hm := Nat.mod_lt x.val hp
  have hx : w3At W x.val = W x := by rw [w3At, dif_pos x.2]
  simp only [w3Glue]
  rw [w3Val, dif_pos hm]
  split
  · next h =>
    dsimp only
    rw [Nat.mod_add_div, hx]
    exact w3_S_cast _ fun h10 => by
      have := (hW.1 _ x.2).1 (hx ▸ h10); have := (w3_S_pos hp hr).1 h; omega
  · next h =>
    rw [← hx]
    exact ((hW.1 _ x.2).2 (by have := mt (w3_S_pos hp hr).2 h; omega)).symm

/-- 合法词与各链合法 S 串一一对应。 -/
def w3_split (hp : 0 < r) (hr : r < d) :
    {W : w3Word d // w3Legal r W} ≃
      ((j : Fin r) → {f : Fin (w3Len d r j.val) → Fin 10 // w3Chain (w3Len d r j.val) f}) where
  toFun W := fun j => ⟨fun i => w3S (w3At W.1 (j.val + r*i.val)), w3_read_chain hp hr W.2 j.2⟩
  invFun F := ⟨w3Glue F, w3_glue_legal hp hr F⟩
  left_inv W := Subtype.ext (w3_glue_read hp hr W.2)
  right_inv F := by
    funext j
    refine Subtype.ext (funext fun i => ?_)
    have hx : j.val + r*i.val < d := ((w3_bound hp hr j.2 i.val).2.2 (Nat.le_of_lt i.2))
    change w3S (w3At (w3Glue F) (j.val + r*i.val)) = (F j).1 i
    have e1 : (j.val + r*i.val) % r = j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have e2 : (j.val + r*i.val) / r = i.val := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt j.2, Nat.zero_add]
    rw [w3_at_glue F hx, e1, e2, w3Val, dif_pos j.2, dif_pos i.2]
    exact w3_S_of _

theorem w3_count (hp : 0 < r) (hr : r < d) :
    Nat.card {W : w3Word d // w3Legal r W} =
      g3 ((d-r)/r+1)^((d-r)%r) * g3 ((d-r)/r)^(r-(d-r)%r) := by
  rw [Nat.card_congr (w3_split hp hr), Nat.card_pi]
  simp only [w3_chain_card]
  rw [Fin.prod_univ_eq_prod_range (fun j => g3 (w3Len d r j)) r]
  have ht : (d-r)%r < r := Nat.mod_lt _ hp
  rw [show range r = range ((d-r)%r + (r - (d-r)%r)) by congr 1; omega, prod_range_add]
  congr 1
  · rw [prod_congr rfl fun j hj => by
      rw [w3Len, if_pos (mem_range.1 hj)], prod_const, card_range]
  · rw [prod_congr rfl fun j _ => by
      rw [w3Len, if_neg (by omega), Nat.add_zero], prod_const, card_range]

#print axioms w3_split
#print axioms w3_count
end Leaper
