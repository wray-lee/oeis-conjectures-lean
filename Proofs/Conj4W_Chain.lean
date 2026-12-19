import Proofs.Conj4W_Model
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

/-!
# r99 α=4 chain split

`w4_bound`, `w4_partition`, `w4_chain_card`（转移向量递归）。
`w4Chain` 只看接口兼容 `w4Compat (a+2) = b`：四类字母 A=03/12, B'=12/34, C=01/23, D'=14/23
的允许前驱由 `w4_right_table` 例举核实，得到转移矩阵 `w4Pr` 与初值 `(0,0,0,1)`（首个字母 C）。
-/

namespace Leaper
open Equiv

/-! ## Bounds and the residue partition -/

theorem w4_add_mul_lt {a b c k : ℕ} (h : a < b) : a + c*k < b + c*(k+1) := by
  rw [Nat.mul_succ]; omega

theorem w4_bound {d r j : ℕ} (hp : 0 < r) (hr : r < d) (hj : j < r) (i : ℕ) :
    (j + r*i < d-r ↔ i < w4Len d r j) ∧ (j + r*i < d ↔ i ≤ w4Len d r j) := by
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
  unfold w4Len
  change (j + r*i < d-r ↔ i < q + (if j < t then 1 else 0)) ∧
    (j + r*i < d ↔ i ≤ q + (if j < t then 1 else 0))
  have ltQ : (i < q ∨ i = q ∧ j < t) ↔ i < q + (if j < t then 1 else 0) := by
    by_cases h : j < t
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  exact ⟨by rw [← hdiv, addL i]; exact ltQ, by rw [← hd, addR i]; exact key2⟩

theorem w4_partition {d r : ℕ} (hp : 0 < r) (hr : r < d) (x : ℕ) (hx : x < d) :
    ∃! p : ℕ × ℕ, p.1 < r ∧ p.2 ≤ w4Len d r p.1 ∧ x = p.1 + r*p.2 := by
  refine ⟨(x % r, x / r), ⟨Nat.mod_lt x hp, ?_, (Nat.mod_add_div x r).symm⟩, ?_⟩
  · have h : x % r + r * (x / r) < d := by rw [Nat.mod_add_div]; exact hx
    exact (w4_bound hp hr (Nat.mod_lt x hp) (x / r)).2.mp h
  · rintro ⟨j, i⟩ ⟨hj, hi, rfl⟩
    have e1 : (j + r*i) % r = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have e2 : (j + r*i) / r = i := by
      rw [Nat.add_mul_div_left j i hp, Nat.div_eq_of_lt hj, Nat.zero_add]
    exact Prod.ext (by rw [e1]) (by rw [e2])

/-! ## 字母表分区与转移向量 -/

/-- 所需左类型的下一步：`w4Right x + 2`。 -/
private def w4NextL (x : Fin 35) : Fin 4 := w4Right x.castSucc + 2

/-- 位置 `i` 的字母（越界为 B）。 -/
private def w4AtP {h : ℕ} (f : Fin h → Fin 35) (i : ℕ) : w4Letter :=
  if hi : i < h then (f ⟨i,hi⟩).castSucc else 35

/-- 从任意前字母 `a` 起的链条件（`w4Chain` 取 `a = 35`）。 -/
private def w4ChainFrom (a : w4Letter) (h : ℕ) (f : Fin h → Fin 35) : Prop :=
  ∀ i ≤ h, w4Compat (if i = 0 then a else w4AtP f (i-1)) (w4AtP f i)

/-- 所需左类型的递归链条件。 -/
private def w4Path : (h : ℕ) → Fin 4 → (Fin h → Fin 35) → Prop
  | 0, b, _ => b = 1
  | h+1, b, f => w4Left (f 0).castSucc = b ∧ w4Path h (w4NextL (f 0)) (Fin.tail f)

/-- 位置 `i` 处 `Fin.cons x f` 的字母。 -/
private theorem w4AtP_cons_zero (x : Fin 35) (f : Fin 0 → Fin 35) :
    w4AtP (Fin.cons x f) 0 = x.castSucc := by simp [w4AtP]
private theorem w4AtP_cons_succ {h : ℕ} (x : Fin 35) (f : Fin h → Fin 35) (i : ℕ) (hi : i < h) :
    w4AtP (Fin.cons x f) (i+1) = w4AtP f i := by
  have h1 : i + 1 < h + 1 := by omega
  unfold w4AtP
  rw [dif_pos h1, dif_pos hi]
  exact congrArg Fin.castSucc (Fin.cons_succ (α := fun _ => Fin 35) x f ⟨i, hi⟩)

private theorem w4_chainFrom_cons {h : ℕ} (a : w4Letter) (x : Fin 35) (f : Fin h → Fin 35) :
    w4ChainFrom a (h+1) (Fin.cons x f) ↔ w4Compat a x.castSucc ∧ w4ChainFrom x.castSucc h f := by
  have hAt : ∀ i ≤ h, w4AtP (Fin.cons x f) i =
      (if i = 0 then x.castSucc else w4AtP f (i-1)) := by
    intro i hi
    cases i with
    | zero => simp [w4AtP]
    | succ j =>
      have hj : j < h := by omega
      have hjj : j + 1 - 1 = j := by omega
      rw [if_neg (Nat.succ_ne_zero j), hjj]
      exact w4AtP_cons_succ x f j hj
  constructor
  · intro H
    refine ⟨?_, fun i hi => ?_⟩
    · have hH := H 0 (by omega)
      have hz : w4AtP (Fin.cons x f) 0 = x.castSucc := by simp [w4AtP]
      rw [hz] at hH
      exact hH
    · have hH := H (i+1) (by omega)
      have hsucc : w4AtP (Fin.cons x f) (i+1) = w4AtP f i := by
        by_cases hih : i < h
        · exact w4AtP_cons_succ x f i hih
        · have hie : i = h := by omega
          subst i
          have h1 : ¬ (h + 1 < h + 1) := by omega
          have h2 : ¬ (h < h) := by omega
          simp only [w4AtP, dif_neg h1, dif_neg h2]
      rw [hsucc] at hH
      rw [if_neg (by omega : i + 1 ≠ 0), show i + 1 - 1 = i by omega] at hH
      rwa [hAt i hi] at hH
  · rintro ⟨u, v⟩ i hi
    cases i with
    | zero =>
      have hz : w4AtP (Fin.cons x f) 0 = x.castSucc := by simp [w4AtP]
      simp only [↓reduceIte]
      rw [hz]
      exact u
    | succ j =>
      by_cases hj : j < h
      · have h1 : w4AtP (Fin.cons x f) (j + 1) = w4AtP f j := w4AtP_cons_succ x f j hj
        have hprev : w4AtP (Fin.cons x f) j = (if j = 0 then x.castSucc else w4AtP f (j-1)) := hAt j (by omega)
        rw [if_neg (Nat.succ_ne_zero j), show j + 1 - 1 = j by omega, h1, hprev]
        exact v j (by omega)
      · have hje : j = h := by omega
        subst h
        have h1 : ¬ (j + 1 < j + 1) := by omega
        have h2 : ¬ (j < j) := by omega
        have h3 : ¬ (j + 1 = 0) := by omega
        have h4 : j + 1 - 1 = j := by omega
        have hw : w4AtP (Fin.cons x f) (j + 1) = 35 := by simp only [w4AtP, dif_neg h1]
        have hwf : w4AtP f j = 35 := by simp only [w4AtP, dif_neg h2]
        have hv : w4Compat (if j = 0 then x.castSucc else w4AtP f (j - 1)) (w4AtP f j) := v j (by omega)
        rw [hwf] at hv
        rw [if_neg h3, h4, hw, hAt j (by omega)]
        exact hv

/-- `w4ChainFrom` 的递归式（对首字母 `x` 与尾 `f`）。 -/
private theorem w4_chainFrom_iff {h : ℕ} (a : w4Letter) (f : Fin (h+1) → Fin 35) :
    w4ChainFrom a (h+1) f ↔
      w4Compat a (f 0).castSucc ∧ w4ChainFrom (f 0).castSucc h (Fin.tail f) := by
  have he : Fin.cons (f 0) (Fin.tail f) = f := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]
  rw [← he]
  exact w4_chainFrom_cons a (f 0) (Fin.tail f)

/-- `w4Path` 的递归式。 -/
private theorem w4_path_iff {h : ℕ} (b : Fin 4) (f : Fin (h+1) → Fin 35) :
    w4Path (h+1) b f ↔ w4Left (f 0).castSucc = b ∧ w4Path h (w4NextL (f 0)) (Fin.tail f) := Iff.rfl

private theorem w4_chainFrom_path : ∀ (h : ℕ) (a : w4Letter) (f : Fin h → Fin 35),
    w4ChainFrom a h f ↔ w4Path h (w4Right a + 2) f
  | 0, a, f => by
    have h0 : w4AtP (f := f) 0 = 35 := by simp [w4AtP]
    simp only [w4ChainFrom, Nat.le_zero, forall_eq, ↓reduceIte, h0, w4Path, w4Compat]
    rw [w4_B.1]
  | h+1, a, f => by
    rw [w4_chainFrom_iff, w4_path_iff]
    have ih := w4_chainFrom_path h (f 0).castSucc (Fin.tail f)
    constructor
    · rintro ⟨u, v⟩
      exact ⟨by rw [w4Compat] at u; exact u.symm, ih.mp v⟩
    · rintro ⟨u, v⟩
      exact ⟨by rw [w4Compat]; exact u.symm, ih.mpr v⟩

private theorem w4_chain_iff_path {h : ℕ} (f : Fin h → Fin 35) :
    w4Chain h f ↔ w4Path h 1 f := by
  have h1 : w4Chain h f ↔ w4ChainFrom 35 h f := Iff.rfl
  rw [h1, w4_chainFrom_path, w4_B.2]
  have e : (3 : Fin 4) + 2 = 1 := by decide
  rw [e]

/-! ## 转移向量与计数 -/

/-- 转移矩阵 `w4N b t`：所需左类型 `b` 的字母中，使下一所需左类型为 `t` 的个数。 -/
private def w4N (b t : Fin 4) : ℕ :=
  if b = 0 then (if t = 0 then 3 else if t = 1 then 3 else if t = 2 then 3 else if t = 3 then 1 else 0)
  else if b = 1 then (if t = 0 then 3 else if t = 1 then 1 else if t = 2 then 3 else if t = 3 then 3 else 0)
  else if b = 2 then (if t = 0 then 3 else if t = 1 then 3 else if t = 2 then 3 else if t = 3 then 1 else 0)
  else if b = 3 then (if t = 0 then 1 else if t = 1 then 3 else if t = 2 then 1 else if t = 3 then 0 else 0)
  else 0

/-- 从实际 `Fin 35` 字母表面重证转移重数。 -/
private theorem w4N_count (b t : Fin 4) :
    (Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b ∧ w4NextL x = t)).card = w4N b t := by
  revert b t
  decide +kernel

/-- 矩阵作用。 -/
private def w4M (v : Fin 4 → ℕ) (b : Fin 4) : ℕ :=
  w4N b 0 * v 0 + w4N b 1 * v 1 + w4N b 2 * v 2 + w4N b 3 * v 3

private def w4V : ℕ → Fin 4 → ℕ
  | 0, b => if b = 1 then 1 else 0
  | h+1, b => w4M (w4V h) b

private theorem w4M_add (v u : Fin 4 → ℕ) (b : Fin 4) :
    w4M (fun t => v t + u t) b = w4M v b + w4M u b := by
  simp only [w4M]; ring

private theorem w4M_smul (a : ℕ) (v : Fin 4 → ℕ) (b : Fin 4) :
    w4M (fun t => a * v t) b = a * w4M v b := by
  simp only [w4M]; ring

private theorem w4M_lin (a c : ℕ) (v u : Fin 4 → ℕ) (b : Fin 4) :
    w4M (fun t => a * v t + c * u t) b = a * w4M v b + c * w4M u b := by
  rw [← w4M_smul a v b, ← w4M_smul c u b]
  exact w4M_add _ _ _

private theorem w4V_vec (h : ℕ) (b : Fin 4) : w4V (h+1) b = w4M (w4V h) b := rfl

/-- `w4V` 满足三阶递推（向量形式）。 -/
private theorem w4V_rec0 :
    ∀ b : Fin 4, w4V 3 b + 20 * w4V 0 b = 7 * w4V 2 b + 23 * w4V 1 b := by
  decide +kernel

private theorem w4V_rec : ∀ h, ∀ b : Fin 4,
    w4V (h+3) b + 20 * w4V h b = 7 * w4V (h+2) b + 23 * w4V (h+1) b := by
  intro h
  induction h with
  | zero => exact w4V_rec0
  | succ h ih =>
    intro b
    have e1 : w4V (h+1+1) b = w4M (w4V (h+1)) b := rfl
    have e2 : w4V (h+1+2) b = w4M (w4V (h+2)) b := rfl
    have e3 : w4V (h+1+3) b = w4M (w4V (h+3)) b := rfl
    have e4 : w4V (h+1) b = w4M (w4V h) b := rfl
    rw [e3, e4, e2, e1]
    have hm1 : w4M (fun t => w4V (h+3) t + 20 * w4V h t) b =
        w4M (w4V (h+3)) b + 20 * w4M (w4V h) b := by
      have := w4M_add (w4V (h+3)) (fun t => 20 * w4V h t) b
      rw [w4M_smul] at this
      exact this
    have hm2 : w4M (fun t => 7 * w4V (h+2) t + 23 * w4V (h+1) t) b =
        7 * w4M (w4V (h+2)) b + 23 * w4M (w4V (h+1)) b := by
      have := w4M_add (fun t => 7 * w4V (h+2) t) (fun t => 23 * w4V (h+1) t) b
      rw [w4M_smul, w4M_smul] at this
      exact this
    rw [← hm1, ← hm2]
    congr 1
    funext t
    exact ih t

private theorem w4V_zero_eq (b : Fin 4) : w4V 0 b = if b = 1 then 1 else 0 := rfl

/-- 计数函数：从所需左类型 `b` 出发的 `h` 步路径数。 -/
private noncomputable def w4Cnt (h : ℕ) (b : Fin 4) : ℕ := Nat.card {f : Fin h → Fin 35 // w4Path h b f}

private theorem w4Cnt_zero (b : Fin 4) : w4Cnt 0 b = if b = 1 then 1 else 0 := by
  unfold w4Cnt
  by_cases hb : b = 1
  · subst hb
    have e : {f : Fin 0 → Fin 35 // w4Path 0 1 f} ≃ Unit :=
      { toFun := fun _ => Unit.unit
        invFun := fun _ => ⟨Fin.elim0, by simp [w4Path]⟩
        left_inv := fun x => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
    rfl
  · haveI : IsEmpty {f : Fin 0 → Fin 35 // w4Path 0 b f} :=
      ⟨fun x => hb (x.2 : b = 1)⟩
    rw [Nat.card_of_isEmpty, if_neg hb]

/-- `∑ x` 按下一所需左类型分组。 -/
private theorem w4_sum_group (b : Fin 4) (f : Fin 4 → ℕ) :
    (∑ x : {x : Fin 35 // w4Left x.castSucc = b}, f (w4NextL x.val)) =
      ∑ t : Fin 4, w4N b t * f t := by
  have step1 : (∑ x : {x : Fin 35 // w4Left x.castSucc = b}, f (w4NextL x.val)) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b), f (w4NextL x) := by
    rw [Finset.sum_subtype (p := fun x : Fin 35 => w4Left x.castSucc = b)
      (Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b))
      (fun x => by simp) (fun x : Fin 35 => f (w4NextL x))]
  rw [step1]
  rw [← Finset.sum_fiberwise (s := Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b))
      (g := w4NextL) (f := fun x => f (w4NextL x))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hset : (Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b)).filter
      (fun x : Fin 35 => w4NextL x = t) =
      Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b ∧ w4NextL x = t) := by
    ext x; simp
  have hconst : ∀ x ∈ (Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b)).filter
      (fun x : Fin 35 => w4NextL x = t), f (w4NextL x) = f t := by
    intro x hx; simp only [Finset.mem_filter] at hx; rw [hx.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hset, w4N_count b t]
  rfl

/-- 一步拆分：`w4Path (h+1) b` 按首字母拆分。 -/
private theorem w4Cnt_succ (h : ℕ) (b : Fin 4) :
    w4Cnt (h+1) b = ∑ t : Fin 4, w4N b t * w4Cnt h t := by
  unfold w4Cnt
  let p := fun (x : Fin 35) (g : Fin h → Fin 35) =>
    w4Left x.castSucc = b ∧ w4Path h (w4NextL x) g
  have e : {y : Fin 35 × (Fin h → Fin 35) // p y.1 y.2} ≃
      {f : Fin (h+1) → Fin 35 // w4Path (h+1) b f} :=
    (Fin.consEquiv (fun _ : Fin (h+1) => Fin 35)).subtypeEquiv fun y => by
      rw [w4_path_iff]
      simp [p]
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Nat.card_sigma]
  have hterm : ∀ x : Fin 35,
      Nat.card {g : Fin h → Fin 35 // p x g} =
        if w4Left x.castSucc = b then w4Cnt h (w4NextL x) else 0 := by
    intro x
    by_cases hx : w4Left x.castSucc = b
    · rw [if_pos hx]
      have e2 : {g : Fin h → Fin 35 // p x g} ≃ {g : Fin h → Fin 35 // w4Path h (w4NextL x) g} :=
        { toFun := fun g => ⟨g.1, g.2.2⟩
          invFun := fun g => ⟨g.1, hx, g.2⟩
          left_inv := fun g => rfl
          right_inv := fun g => rfl }
      exact Nat.card_congr e2
    · rw [if_neg hx]
      haveI : IsEmpty {g : Fin h → Fin 35 // p x g} := ⟨fun y => hx y.2.1⟩
      exact Nat.card_of_isEmpty
  simp_rw [hterm]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun x : Fin 35 => w4Left x.castSucc = b)
      (f := fun x : Fin 35 => w4Cnt h (w4NextL x))]
  rw [Finset.sum_subtype (p := fun x : Fin 35 => w4Left x.castSucc = b)
      (Finset.univ.filter (fun x : Fin 35 => w4Left x.castSucc = b))
      (fun x => by simp) (fun x : Fin 35 => w4Cnt h (w4NextL x))]
  exact w4_sum_group b (fun t => w4Cnt h t)

/-- `w4Cnt h = w4V h`。 -/
private theorem w4Cnt_eq (h : ℕ) (b : Fin 4) : w4Cnt h b = w4V h b := by
  induction h generalizing b with
  | zero => rw [w4Cnt_zero, w4V_zero_eq]
  | succ h ih =>
    rw [w4Cnt_succ]
    rw [show w4V (h+1) b = w4M (w4V h) b from rfl]
    simp only [w4M]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero]
    simp only [Fin.succ]
    norm_num
    rw [ih 0, ih 1, ih 2, ih 3]
    ring

/-- 状态转移 `w4State` 的线性性。 -/
private def w4L (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (6*v.1 + 2*v.2.1 + 6*v.2.2, v.1 + 3*v.2.2, 3*v.1 + 3*v.2.1 + v.2.2)

private theorem w4State_succ (h : ℕ) : w4State (h+1) = w4L (w4State h) := by
  rfl

/-- 若四元组满足线性关系 `x3+20x0 = 7x2+23x1`（逐坐标），则作用 `w4L` 后仍满足。 -/
private theorem w4L_preserve (u0 u1 u2 u3 : ℕ × ℕ × ℕ)
    (h : (u3.1 + 20*u0.1, u3.2.1 + 20*u0.2.1, u3.2.2 + 20*u0.2.2) =
         (7*u2.1 + 23*u1.1, 7*u2.2.1 + 23*u1.2.1, 7*u2.2.2 + 23*u1.2.2)) :
    ((w4L u3).1 + 20*(w4L u0).1, (w4L u3).2.1 + 20*(w4L u0).2.1, (w4L u3).2.2 + 20*(w4L u0).2.2) =
      (7*(w4L u2).1 + 23*(w4L u1).1, 7*(w4L u2).2.1 + 23*(w4L u1).2.1, 7*(w4L u2).2.2 + 23*(w4L u1).2.2) := by
  have h0 : u3.1 + 20*u0.1 = 7*u2.1 + 23*u1.1 := congrArg Prod.fst h
  have h1 : u3.2.1 + 20*u0.2.1 = 7*u2.2.1 + 23*u1.2.1 := congrArg (fun p => p.2.1) h
  have h2 : u3.2.2 + 20*u0.2.2 = 7*u2.2.2 + 23*u1.2.2 := congrArg (fun p => p.2.2) h
  simp only [w4L]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · calc 6*u3.1 + 2*u3.2.1 + 6*u3.2.2 + 20*(6*u0.1 + 2*u0.2.1 + 6*u0.2.2)
        = 6*(u3.1 + 20*u0.1) + 2*(u3.2.1 + 20*u0.2.1) + 6*(u3.2.2 + 20*u0.2.2) := by ring
      _ = 6*(7*u2.1 + 23*u1.1) + 2*(7*u2.2.1 + 23*u1.2.1) + 6*(7*u2.2.2 + 23*u1.2.2) := by rw [h0,h1,h2]
      _ = 7*(6*u2.1 + 2*u2.2.1 + 6*u2.2.2) + 23*(6*u1.1 + 2*u1.2.1 + 6*u1.2.2) := by ring
  · calc u3.1 + 3*u3.2.2 + 20*(u0.1 + 3*u0.2.2)
        = (u3.1 + 20*u0.1) + 3*(u3.2.2 + 20*u0.2.2) := by ring
      _ = (7*u2.1 + 23*u1.1) + 3*(7*u2.2.2 + 23*u1.2.2) := by rw [h0,h2]
      _ = 7*(u2.1 + 3*u2.2.2) + 23*(u1.1 + 3*u1.2.2) := by ring
  · calc 3*u3.1 + 3*u3.2.1 + u3.2.2 + 20*(3*u0.1 + 3*u0.2.1 + u0.2.2)
        = 3*(u3.1 + 20*u0.1) + 3*(u3.2.1 + 20*u0.2.1) + (u3.2.2 + 20*u0.2.2) := by ring
      _ = 3*(7*u2.1 + 23*u1.1) + 3*(7*u2.2.1 + 23*u1.2.1) + (7*u2.2.2 + 23*u1.2.2) := by rw [h0,h1,h2]
      _ = 7*(3*u2.1 + 3*u2.2.1 + u2.2.2) + 23*(3*u1.1 + 3*u1.2.1 + u1.2.2) := by ring


private theorem w4State_rec0 :
    ((w4State 3).1 + 20*(w4State 0).1, (w4State 3).2.1 + 20*(w4State 0).2.1,
      (w4State 3).2.2 + 20*(w4State 0).2.2) =
    (7*(w4State 2).1 + 23*(w4State 1).1, 7*(w4State 2).2.1 + 23*(w4State 1).2.1,
      7*(w4State 2).2.2 + 23*(w4State 1).2.2) := by
  decide +kernel

private theorem w4State_rec_all : ∀ h : ℕ,
    ((w4State (h+3)).1 + 20*(w4State h).1, (w4State (h+3)).2.1 + 20*(w4State h).2.1,
      (w4State (h+3)).2.2 + 20*(w4State h).2.2) =
    (7*(w4State (h+2)).1 + 23*(w4State (h+1)).1, 7*(w4State (h+2)).2.1 + 23*(w4State (h+1)).2.1,
      7*(w4State (h+2)).2.2 + 23*(w4State (h+1)).2.2) := by
  intro h
  induction h with
  | zero => exact w4State_rec0
  | succ h ih =>
    have p := w4L_preserve (w4State h) (w4State (h+1)) (w4State (h+2)) (w4State (h+3)) ih
    have e0 : w4State (h+1) = w4L (w4State h) := w4State_succ h
    have e1 : w4State ((h+1)+1) = w4L (w4State (h+1)) := w4State_succ (h+1)
    have e2 : w4State ((h+1)+2) = w4L (w4State (h+2)) := w4State_succ (h+2)
    have e3 : w4State ((h+1)+3) = w4L (w4State (h+3)) := w4State_succ (h+3)
    rw [e3, e2, e1, e0]
    exact p

private theorem w4State_rec : ∀ h, (w4State (h+3)).2.2 + 20 * (w4State h).2.2 =
    7 * (w4State (h+2)).2.2 + 23 * (w4State (h+1)).2.2 := by
  intro h
  have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) (w4State_rec_all h)
  exact this

/-- `w4V h 1 = g4 h`：两序列满足同一三阶加法递推且初值相同。 -/
private theorem w4V_eq_g4 : ∀ h : ℕ, w4V h 1 = g4 h := by
  have key : ∀ h : ℕ, w4V h 1 = g4 h ∧ w4V (h+1) 1 = g4 (h+1) ∧ w4V (h+2) 1 = g4 (h+2) := by
    intro h
    induction h with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
    | succ h ih =>
      obtain ⟨a, b, c⟩ := ih
      have s1 := w4V_rec h 1
      have s2 := w4State_rec h
      have t0 : (w4State h).2.2 = g4 h := w4_step h
      have t1 : (w4State (h+1)).2.2 = g4 (h+1) := w4_step (h+1)
      have t2 : (w4State (h+2)).2.2 = g4 (h+2) := w4_step (h+2)
      have t3 : (w4State (h+3)).2.2 = g4 (h+3) := w4_step (h+3)
      rw [t0, t1, t2, t3] at s2
      refine ⟨b, c, ?_⟩
      have e1 : w4V (h+3) 1 + 20 * g4 h = 7 * g4 (h+2) + 23 * g4 (h+1) := by
        rw [a, b, c] at s1
        exact s1
      have e2 : g4 (h+3) + 20 * g4 h = 7 * g4 (h+2) + 23 * g4 (h+1) := by
        simpa [t0, t1, t2, t3] using s2
      exact Nat.add_right_cancel (by rw [e1, e2] : w4V (h+3) 1 + 20 * g4 h = g4 (h+3) + 20 * g4 h)
  intro h; exact (key h).1

theorem w4_chain_card (h : ℕ) : Nat.card {f : Fin h → Fin 35 // w4Chain h f} = g4 h := by
  have e : {f : Fin h → Fin 35 // w4Chain h f} ≃ {f : Fin h → Fin 35 // w4Path h 1 f} :=
    Equiv.subtypeEquivRight (fun f => w4_chain_iff_path f)
  rw [Nat.card_congr e]
  have hc : Nat.card {f : Fin h → Fin 35 // w4Path h 1 f} = w4Cnt h 1 := rfl
  rw [hc, w4Cnt_eq, w4V_eq_g4]

#print axioms w4_bound
#print axioms w4_partition
#print axioms w4_chain_card
end Leaper
