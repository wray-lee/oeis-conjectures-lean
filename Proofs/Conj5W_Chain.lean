import Proofs.Conj5W_Model
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace Leaper
open Equiv

/-! ## Bounds and the residue partition -/

theorem w5_add_mul_lt {a b c k : ℕ} (h : a < b) : a + c*k < b + c*(k+1) := by
  rw [Nat.mul_succ]; omega

theorem w5_bound {d r j : ℕ} (hp : 0 < r) (hr : r < d) (hj : j < r) (i : ℕ) :
    (j + r*i < d-r ↔ i < w5Len d r j) ∧ (j + r*i < d ↔ i ≤ w5Len d r j) := by
  have ht : (d-r) % r < r := Nat.mod_lt _ hp
  have hdiv : r*((d-r)/r) + (d-r) % r = d-r := Nat.div_add_mod (d-r) r
  have hd : r*((d-r)/r) + (d-r) % r + r = d := by omega
  set t := (d-r) % r
  set q := (d-r) / r
  have addL : ∀ k, j + r*k < r*q + t ↔ k < q ∨ k = q ∧ j < t := by
    intro k
    constructor
    · intro h
      rcases lt_trichotomy k q with hi | hi | hi
      · exact Or.inl hi
      · right; subst hi; exact ⟨rfl, by omega⟩
      · exfalso
        have he : q + 1 ≤ k := hi
        have a : r*(q+1) ≤ r*k := Nat.mul_le_mul_left r he
        have m : r*(q+1) = t + r*q + (r - t) := by rw [Nat.mul_succ]; omega
        omega
    · rintro (hi | ⟨rfl, hj'⟩)
      · have a : j + r*k < t + r*(k+1) := by rw [Nat.mul_succ]; omega
        have b : r*(k+1) ≤ r*q := Nat.mul_le_mul_left r hi
        omega
      · omega
  have addR : ∀ k, j + r*k < r*q + t + r ↔ k ≤ q ∨ k = q + 1 ∧ j < t := by
    intro k
    constructor
    · intro h
      rcases lt_trichotomy k (q+1) with hi | hi | hi
      · left; omega
      · right; subst hi
        refine ⟨rfl, ?_⟩
        rw [Nat.mul_succ r q] at h
        omega
      · exfalso
        have he : q + 2 ≤ k := by omega
        have a : r*(q+2) ≤ r*k := Nat.mul_le_mul_left r he
        have m1 : r*(q+2) = r*(q+1) + r := Nat.mul_succ r (q+1)
        have m2 : r*(q+1) = r*q + r := Nat.mul_succ r q
        omega
    · rintro (hi | ⟨rfl, hj'⟩)
      · have a : j + r*k < t + r*(k+1) := by rw [Nat.mul_succ]; omega
        have b : r*(k+1) ≤ r*(q+1) := Nat.mul_le_mul_left r (Nat.add_le_add_right hi 1)
        have m : r*(q+1) = r*q + r := Nat.mul_succ r q
        omega
      · rw [Nat.mul_succ r q]
        omega
  have key2 : i ≤ q ∨ i = q + 1 ∧ j < t ↔ i ≤ q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  unfold w5Len
  change (j + r*i < d-r ↔ i < q + (if j < t then 1 else 0)) ∧
    (j + r*i < d ↔ i ≤ q + (if j < t then 1 else 0))
  have ltQ : (i < q ∨ i = q ∧ j < t) ↔ i < q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  exact ⟨by rw [← hdiv, addL i]; exact ltQ, by rw [← hd, addR i]; exact key2⟩

theorem w5_partition {d r : ℕ} (hp : 0 < r) (hr : r < d) (x : ℕ) (hx : x < d) :
    ∃! p : ℕ × ℕ, p.1 < r ∧ p.2 ≤ w5Len d r p.1 ∧ x = p.1 + r*p.2 := by
  refine ⟨(x % r, x / r), ⟨Nat.mod_lt x hp, ?_, (Nat.mod_add_div x r).symm⟩, ?_⟩
  · have h : x % r + r * (x / r) < d := by rw [Nat.mod_add_div]; exact hx
    exact (w5_bound hp hr (Nat.mod_lt x hp) (x / r)).2.mp h
  · rintro ⟨j, i⟩ ⟨hj, hi, rfl⟩
    have e1 : (j + r*i) % r = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have e2 : (j + r*i) / r = i := by
      rw [Nat.add_mul_div_left j i hp, Nat.div_eq_of_lt hj, Nat.zero_add]
    exact Prod.ext (by rw [e1]) (by rw [e2])

/-! ## 字母表分区与转移向量 -/

/-- 所需左类型的下一步：`w5Right x + 2`。 -/
private def w5NextL (x : Fin 126) : Fin 4 := w5Right x.castSucc + 2

/-- 位置 `i` 的字母（越界为 B）。 -/
private def w5AtP {h : ℕ} (f : Fin h → Fin 126) (i : ℕ) : w5Letter :=
  if hi : i < h then (f ⟨i,hi⟩).castSucc else 126

/-- 从任意前字母 `a` 起的链条件（`w5Chain` 取 `a = 126`）。 -/
private def w5ChainFrom (a : w5Letter) (h : ℕ) (f : Fin h → Fin 126) : Prop :=
  ∀ i ≤ h, w5Compat (if i = 0 then a else w5AtP f (i-1)) (w5AtP f i)

/-- 所需左类型的递归链条件。 -/
private def w5Path : (h : ℕ) → Fin 4 → (Fin h → Fin 126) → Prop
  | 0, b, _ => b = 1
  | h+1, b, f => w5Left (f 0).castSucc = b ∧ w5Path h (w5NextL (f 0)) (Fin.tail f)

/-- 位置 `i` 处 `Fin.cons x f` 的字母。 -/
private theorem w5AtP_cons_zero (x : Fin 126) (f : Fin 0 → Fin 126) :
    w5AtP (Fin.cons x f) 0 = x.castSucc := by simp [w5AtP]
private theorem w5AtP_cons_succ {h : ℕ} (x : Fin 126) (f : Fin h → Fin 126) (i : ℕ) (hi : i < h) :
    w5AtP (Fin.cons x f) (i+1) = w5AtP f i := by
  have h1 : i + 1 < h + 1 := by omega
  unfold w5AtP
  rw [dif_pos h1, dif_pos hi]
  exact congrArg Fin.castSucc (Fin.cons_succ (α := fun _ => Fin 126) x f ⟨i, hi⟩)

private theorem w5_chainFrom_cons {h : ℕ} (a : w5Letter) (x : Fin 126) (f : Fin h → Fin 126) :
    w5ChainFrom a (h+1) (Fin.cons x f) ↔ w5Compat a x.castSucc ∧ w5ChainFrom x.castSucc h f := by
  have hAt : ∀ i ≤ h, w5AtP (Fin.cons x f) i =
      (if i = 0 then x.castSucc else w5AtP f (i-1)) := by
    intro i hi
    cases i with
    | zero => simp [w5AtP]
    | succ j =>
      have hj : j < h := by omega
      have hjj : j + 1 - 1 = j := by omega
      rw [if_neg (Nat.succ_ne_zero j), hjj]
      exact w5AtP_cons_succ x f j hj
  constructor
  · intro H
    refine ⟨?_, fun i hi => ?_⟩
    · have hH := H 0 (by omega)
      have hz : w5AtP (Fin.cons x f) 0 = x.castSucc := by simp [w5AtP]
      rw [hz] at hH
      exact hH
    · have hH := H (i+1) (by omega)
      have hsucc : w5AtP (Fin.cons x f) (i+1) = w5AtP f i := by
        by_cases hih : i < h
        · exact w5AtP_cons_succ x f i hih
        · have hie : i = h := by omega
          subst i
          have h1 : ¬ (h + 1 < h + 1) := by omega
          have h2 : ¬ (h < h) := by omega
          simp only [w5AtP, dif_neg h1, dif_neg h2]
      rw [hsucc] at hH
      rw [if_neg (by omega : i + 1 ≠ 0), show i + 1 - 1 = i by omega] at hH
      rwa [hAt i hi] at hH
  · rintro ⟨u, v⟩ i hi
    cases i with
    | zero =>
      have hz : w5AtP (Fin.cons x f) 0 = x.castSucc := by simp [w5AtP]
      simp only [↓reduceIte]
      rw [hz]
      exact u
    | succ j =>
      by_cases hj : j < h
      · have h1 : w5AtP (Fin.cons x f) (j + 1) = w5AtP f j := w5AtP_cons_succ x f j hj
        have hprev : w5AtP (Fin.cons x f) j = (if j = 0 then x.castSucc else w5AtP f (j-1)) := hAt j (by omega)
        rw [if_neg (Nat.succ_ne_zero j), show j + 1 - 1 = j by omega, h1, hprev]
        exact v j (by omega)
      · have hje : j = h := by omega
        subst h
        have h1 : ¬ (j + 1 < j + 1) := by omega
        have h2 : ¬ (j < j) := by omega
        have h3 : ¬ (j + 1 = 0) := by omega
        have h4 : j + 1 - 1 = j := by omega
        have hw : w5AtP (Fin.cons x f) (j + 1) = 126 := by simp only [w5AtP, dif_neg h1]
        have hwf : w5AtP f j = 126 := by simp only [w5AtP, dif_neg h2]
        have hv : w5Compat (if j = 0 then x.castSucc else w5AtP f (j - 1)) (w5AtP f j) := v j (by omega)
        rw [hwf] at hv
        rw [if_neg h3, h4, hw, hAt j (by omega)]
        exact hv

/-- `w5ChainFrom` 的递归式（对首字母 `x` 与尾 `f`）。 -/
private theorem w5_chainFrom_iff {h : ℕ} (a : w5Letter) (f : Fin (h+1) → Fin 126) :
    w5ChainFrom a (h+1) f ↔
      w5Compat a (f 0).castSucc ∧ w5ChainFrom (f 0).castSucc h (Fin.tail f) := by
  have he : Fin.cons (f 0) (Fin.tail f) = f := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]
  rw [← he]
  exact w5_chainFrom_cons a (f 0) (Fin.tail f)

/-- `w5Path` 的递归式。 -/
private theorem w5_path_iff {h : ℕ} (b : Fin 4) (f : Fin (h+1) → Fin 126) :
    w5Path (h+1) b f ↔ w5Left (f 0).castSucc = b ∧ w5Path h (w5NextL (f 0)) (Fin.tail f) := Iff.rfl

private theorem w5_chainFrom_path : ∀ (h : ℕ) (a : w5Letter) (f : Fin h → Fin 126),
    w5ChainFrom a h f ↔ w5Path h (w5Right a + 2) f
  | 0, a, f => by
    have h0 : w5AtP (f := f) 0 = 126 := by simp [w5AtP]
    simp only [w5ChainFrom, Nat.le_zero, forall_eq, ↓reduceIte, h0, w5Path, w5Compat]
    rw [w5_B.1]
  | h+1, a, f => by
    rw [w5_chainFrom_iff, w5_path_iff]
    have ih := w5_chainFrom_path h (f 0).castSucc (Fin.tail f)
    constructor
    · rintro ⟨u, v⟩
      exact ⟨by rw [w5Compat] at u; exact u.symm, ih.mp v⟩
    · rintro ⟨u, v⟩
      exact ⟨by rw [w5Compat]; exact u.symm, ih.mpr v⟩

private theorem w5_chain_iff_path {h : ℕ} (f : Fin h → Fin 126) :
    w5Chain h f ↔ w5Path h 1 f := by
  have h1 : w5Chain h f ↔ w5ChainFrom 126 h f := Iff.rfl
  rw [h1, w5_chainFrom_path, w5_B.2]
  have e : (3 : Fin 4) + 2 = 1 := by decide
  rw [e]

/-! ## 转移向量与计数 -/

/-- 转移矩阵 `w5N b t`：所需左类型 `b` 的字母中，使下一所需左类型为 `t` 的个数。 -/
private def w5N (b t : Fin 4) : ℕ :=
  if b = 3 then (if t = 3 then 1 else if t = 1 then 10 else 5)
  else if b = 1 then (if t = 1 then 5 else 10)
  else if t = 3 then 5 else 10

set_option maxRecDepth 4096 in
private theorem w5N_count (b t : Fin 4) :
    (Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b ∧ w5NextL x = t)).card = w5N b t := by
  revert b t
  decide +kernel

/-- 矩阵作用。 -/
private def w5M (v : Fin 4 → ℕ) (b : Fin 4) : ℕ :=
  w5N b 0 * v 0 + w5N b 1 * v 1 + w5N b 2 * v 2 + w5N b 3 * v 3

private def w5V : ℕ → Fin 4 → ℕ
  | 0, b => if b = 1 then 1 else 0
  | h+1, b => w5M (w5V h) b

private theorem w5V_zero_eq (b : Fin 4) : w5V 0 b = if b = 1 then 1 else 0 := rfl

/-- 计数函数：从所需左类型 `b` 出发的 `h` 步路径数。 -/
private noncomputable def w5Cnt (h : ℕ) (b : Fin 4) : ℕ := Nat.card {f : Fin h → Fin 126 // w5Path h b f}

private theorem w5Cnt_zero (b : Fin 4) : w5Cnt 0 b = if b = 1 then 1 else 0 := by
  unfold w5Cnt
  by_cases hb : b = 1
  · subst hb
    have e : {f : Fin 0 → Fin 126 // w5Path 0 1 f} ≃ Unit :=
      { toFun := fun _ => Unit.unit
        invFun := fun _ => ⟨Fin.elim0, by simp [w5Path]⟩
        left_inv := fun x => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
    rfl
  · haveI : IsEmpty {f : Fin 0 → Fin 126 // w5Path 0 b f} :=
      ⟨fun x => hb (x.2 : b = 1)⟩
    rw [Nat.card_of_isEmpty, if_neg hb]

/-- `∑ x` 按下一所需左类型分组。 -/
private theorem w5_sum_group (b : Fin 4) (f : Fin 4 → ℕ) :
    (∑ x : {x : Fin 126 // w5Left x.castSucc = b}, f (w5NextL x.val)) =
      ∑ t : Fin 4, w5N b t * f t := by
  have step1 : (∑ x : {x : Fin 126 // w5Left x.castSucc = b}, f (w5NextL x.val)) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b), f (w5NextL x) := by
    rw [Finset.sum_subtype (p := fun x : Fin 126 => w5Left x.castSucc = b)
      (Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b))
      (fun x => by simp) (fun x : Fin 126 => f (w5NextL x))]
  rw [step1]
  rw [← Finset.sum_fiberwise (s := Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b))
      (g := w5NextL) (f := fun x => f (w5NextL x))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hset : (Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b)).filter
      (fun x : Fin 126 => w5NextL x = t) =
      Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b ∧ w5NextL x = t) := by
    ext x; simp
  have hconst : ∀ x ∈ (Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b)).filter
      (fun x : Fin 126 => w5NextL x = t), f (w5NextL x) = f t := by
    intro x hx; simp only [Finset.mem_filter] at hx; rw [hx.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hset, w5N_count b t]
  rfl

/-- 一步拆分：`w5Path (h+1) b` 按首字母拆分。 -/
private theorem w5Cnt_succ (h : ℕ) (b : Fin 4) :
    w5Cnt (h+1) b = ∑ t : Fin 4, w5N b t * w5Cnt h t := by
  unfold w5Cnt
  let p := fun (x : Fin 126) (g : Fin h → Fin 126) =>
    w5Left x.castSucc = b ∧ w5Path h (w5NextL x) g
  have e : {y : Fin 126 × (Fin h → Fin 126) // p y.1 y.2} ≃
      {f : Fin (h+1) → Fin 126 // w5Path (h+1) b f} :=
    (Fin.consEquiv (fun _ : Fin (h+1) => Fin 126)).subtypeEquiv fun y => by
      rw [w5_path_iff]
      simp [p]
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Nat.card_sigma]
  have hterm : ∀ x : Fin 126,
      Nat.card {g : Fin h → Fin 126 // p x g} =
        if w5Left x.castSucc = b then w5Cnt h (w5NextL x) else 0 := by
    intro x
    by_cases hx : w5Left x.castSucc = b
    · rw [if_pos hx]
      have e2 : {g : Fin h → Fin 126 // p x g} ≃ {g : Fin h → Fin 126 // w5Path h (w5NextL x) g} :=
        { toFun := fun g => ⟨g.1, g.2.2⟩
          invFun := fun g => ⟨g.1, hx, g.2⟩
          left_inv := fun g => rfl
          right_inv := fun g => rfl }
      exact Nat.card_congr e2
    · rw [if_neg hx]
      haveI : IsEmpty {g : Fin h → Fin 126 // p x g} := ⟨fun y => hx y.2.1⟩
      exact Nat.card_of_isEmpty
  simp_rw [hterm]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun x : Fin 126 => w5Left x.castSucc = b)
      (f := fun x : Fin 126 => w5Cnt h (w5NextL x))]
  rw [Finset.sum_subtype (p := fun x : Fin 126 => w5Left x.castSucc = b)
      (Finset.univ.filter (fun x : Fin 126 => w5Left x.castSucc = b))
      (fun x => by simp) (fun x : Fin 126 => w5Cnt h (w5NextL x))]
  exact w5_sum_group b (fun t => w5Cnt h t)

/-- `w5Cnt h = w5V h`。 -/
private theorem w5Cnt_eq (h : ℕ) (b : Fin 4) : w5Cnt h b = w5V h b := by
  induction h generalizing b with
  | zero => rw [w5Cnt_zero, w5V_zero_eq]
  | succ h ih =>
    rw [w5Cnt_succ]
    rw [show w5V (h+1) b = w5M (w5V h) b from rfl]
    simp only [w5M]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero]
    simp only [Fin.succ]
    norm_num
    rw [ih 0, ih 1, ih 2, ih 3]
    ring


/-- 端口 0、2 合并为第一分量，3、1 分别对应第二、第三分量。 -/
private theorem w5V_eq_g5 (h : ℕ) : w5V h 1 = g5 h := by
  have key : ∀ n, w5V n 0 = (w5State n).1 ∧ w5V n 2 = (w5State n).1 ∧
      w5V n 3 = (w5State n).2.1 ∧ w5V n 1 = (w5State n).2.2 := by
    intro n
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      obtain ⟨a,b,c,d⟩ := ih
      simp only [w5V, w5M, a,b,c,d, w5State]
      generalize w5State n = v
      obtain ⟨x,y,z⟩ := v
      norm_num [w5N] <;> omega
  exact (key h).2.2.2.trans (w5_step h)

theorem w5_chain_card (h : ℕ) : Nat.card {f : Fin h → Fin 126 // w5Chain h f} = g5 h := by
  have e : {f : Fin h → Fin 126 // w5Chain h f} ≃ {f : Fin h → Fin 126 // w5Path h 1 f} :=
    Equiv.subtypeEquivRight (fun f => w5_chain_iff_path f)
  rw [Nat.card_congr e]
  have hc : Nat.card {f : Fin h → Fin 126 // w5Path h 1 f} = w5Cnt h 1 := rfl
  rw [hc, w5Cnt_eq, w5V_eq_g5]

#print axioms w5_bound
#print axioms w5_partition
#print axioms w5_chain_card
end Leaper
