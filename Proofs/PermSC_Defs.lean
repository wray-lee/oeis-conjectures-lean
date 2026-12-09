import Proofs.EJC_28_3_P12_Main

/-!
# PermSC M0：定义与接口（置换自动机，Conjecture 45 的 Lean 形式化）

对应方案 plan.md 模块表 M0：冻结稿 `PermSC-stmt-frozen.lean` 的 `DEFS`、`IFACE`
两段原样搬入（已在 sanity 文件中编译通过），再补 `Phi_zero`、`Pgrp`、
`run_add`、`mem_LP_inTP`、`mem_append_iff`、`mem_append_LP_one`、
`LP_one_range_finite`、`accP_pos_iff`（sanity 文件里已证，原样搬入）。

本模块不需要 `[Finite σ]`（有限性留在 `FiniteOne` 段，照 sanity 用局部
`variable [Finite σ]`）。主定理在后续模块 `PermSC_Iter` 里，`MAIN` 段的
陈述逐字保持。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

-- BEGIN DEFS
section Defs

variable {σ : Type*}

/-- `Φ(n) = δ d₀ * δ d₁ * ⋯`，`d₀, d₁, …` 是 `n` 的 `b` 进制数字（低位在前，不含前导零）。
`Equiv.Perm` 的乘法是复合，所以 `Φ(n)` 先作用高位数字。 -/
def Phi (b : ℕ) (δ : ℕ → Equiv.Perm σ) (n : ℕ) : Equiv.Perm σ :=
  ((Nat.digits b n).map δ).prod

/-- 自动机读 `rep_b(n)`（高位在前）后的状态。`Nat.digits` 低位在前，所以先 `reverse`。
`rep_b(0)` 是空词，故 `run b δ 0 c = c`。 -/
def run (b : ℕ) (δ : ℕ → Equiv.Perm σ) (n : ℕ) (c : σ) : σ :=
  ((Nat.digits b n).reverse).foldl (fun s d => δ d s) c

/-- `X = {n | run b δ n c0 ∈ F}`。 -/
def XP (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) : Set ℕ :=
  {n | run b δ n c0 ∈ F}

/-- 词集 `{w : val_b(w) ∈ m X + r}`，与 `EJC28P12.L`、`GroupSC.LG` 同形。 -/
def LP (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ) :
    Set (List (Fin b)) :=
  {w | ∃ n ∈ XP b δ c0 F, val b w = m * n + r}

end Defs

section Acc

/-- `L` 的左商中含空词者。`{v | w ++ v ∈ L}` 的写法与 `EJC28P12.sc` 里的完全相同。 -/
def accSet {b : ℕ} (L : Set (List (Fin b))) : Set (Set (List (Fin b))) :=
  {S | S ∈ Set.range (fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ L}) ∧ [] ∈ S}

/-- 含空词的左商个数 = 最小完全 DFA 的接受态个数。 -/
noncomputable def accSC {b : ℕ} (L : Set (List (Fin b))) : ℕ :=
  Nat.card (accSet L)

variable {σ : Type*}

/-- `acc(X)`：`val_b^{-1}(X) = LP … 1 0` 的左商中含空词的个数。 -/
noncomputable def accP (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) : ℕ :=
  accSC (LP b δ c0 F 1 0)

end Acc
-- END DEFS

/-! ### 接口引理（定义忠实性；冻结稿 IFACE 段） -/

-- BEGIN IFACE
section Interface

variable {σ : Type*}

/-- `run` 是置换乘积在 `c` 上的值：读 `rep_b(n)` 即依次作用 `δ(高位)`、…、`δ(低位)`。 -/
lemma run_eq_Phi (b : ℕ) (δ : ℕ → Equiv.Perm σ) (n : ℕ) (c : σ) :
    run b δ n c = Phi b δ n c := by
  unfold run Phi
  generalize Nat.digits b n = l
  induction l generalizing c with
  | nil => simp
  | cons d l ih => simp [List.reverse_cons, List.foldl_append, ih]

lemma run_zero (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c : σ) : run b δ 0 c = c := by
  simp [run]

/-- DFA 的一步：在 `rep_b(n)` 之后再读一个低位数字 `d`（`d = 0` 时用 `δ 0 = 1` 吸收前导零）。 -/
lemma run_digit {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (n d : ℕ) (hd : d < b) (c : σ) :
    run b δ (b * n + d) c = δ d (run b δ n c) := by
  by_cases h : d ≠ 0 ∨ n ≠ 0
  · have hdig : Nat.digits b (b * n + d) = d :: Nat.digits b n := by
      rw [Nat.add_comm]
      exact Nat.digits_add b (by omega) d n hd h
    simp [run, hdig, List.reverse_cons, List.foldl_append]
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    simp [run, hδ0]

/-- `δ` 在 `a ≥ b` 处的值不影响 `run`。所以任何 `Fin b → Perm σ` 的数据都可以延拓成 `ℕ → Perm σ`。 -/
lemma run_congr {b : ℕ} (hb : 2 ≤ b) {δ δ' : ℕ → Equiv.Perm σ} (h : ∀ a < b, δ a = δ' a)
    (n : ℕ) (c : σ) : run b δ n c = run b δ' n c := by
  unfold run
  apply List.foldl_ext
  intro s d hd
  rw [h d (Nat.digits_lt_base (by omega) (List.mem_reverse.1 hd))]

/-- 纸面证明的块拼接 (2.1)：`Φ(Y b^s + u) = Φ(u) ∘ Φ(Y)`（先读高块 `Y`，再读低块 `u`）。 -/
lemma Phi_add {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (a u s : ℕ) (hu : u < b ^ s) :
    Phi b δ (a * b ^ s + u) = Phi b δ u * Phi b δ a := by
  have hb1 : 1 < b := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Phi]
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · have hd : Nat.digits b (a * b ^ s) = List.replicate s 0 ++ Nat.digits b a := by
      rw [mul_comm a, Nat.digits_base_pow_mul hb1 ha]
    simp [Phi, hd, List.map_replicate, hδ0]
  · have hlen : (Nat.digits b u).length ≤ s := (Nat.digits_length_le_iff hb1 u).mpr hu
    have hd := Nat.digits_append_zeroes_append_digits (b := b)
      (k := s - (Nat.digits b u).length) (m := a) (n := u) hb1 ha
    rw [show (Nat.digits b u).length + (s - (Nat.digits b u).length) = s by omega] at hd
    rw [Nat.add_comm u, mul_comm (b ^ s) a] at hd
    simp [Phi, ← hd, List.map_append, List.map_replicate, hδ0]

/-- 成员关系的状态刻画：`w ∈ LP m r ↔ val w % m = r ∧ run (val w / m) c0 ∈ F`（`r < m`）。 -/
lemma mem_LP_state (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ)
    (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ LP b δ c0 F m r ↔ val b w % m = r ∧ run b δ (val b w / m) c0 ∈ F := by
  constructor
  · rintro ⟨n, hn, hval⟩
    constructor
    · rw [hval, Nat.add_mod, Nat.mul_mod_right, zero_add]
      rw [Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    · have hvdiv : val b w / m = n := by
        rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
      rw [hvdiv]
      exact hn
  · rintro ⟨hmod, hrun⟩
    refine ⟨val b w / m, hrun, ?_⟩
    rw [← hmod]
    conv_lhs => rw [← Nat.mod_add_div (val b w) m]
    omega

/-- 含空词的左商恰是 `L` 的成员的左商：`ε ∈ w⁻¹L ↔ w ∈ L`。 -/
lemma mem_accSet_iff {b : ℕ} (L : Set (List (Fin b))) (S : Set (List (Fin b))) :
    S ∈ accSet L ↔ ∃ w ∈ L, S = {v : List (Fin b) | w ++ v ∈ L} := by
  constructor
  · rintro ⟨⟨w, rfl⟩, hnil⟩
    exact ⟨w, by simpa using hnil, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, rfl⟩, by simpa using hw⟩

end Interface
-- END IFACE

/-! ### M0 新增：群闭包、块拼接的 run 版、`inTP` -/

section Groups

variable {σ : Type*}

/-- `Φ(0) = 1`：`rep_b(0)` 是空词，空乘积是恒等置换。 -/
lemma Phi_zero (b : ℕ) (δ : ℕ → Equiv.Perm σ) : Phi b δ 0 = 1 := by
  simp [Phi]

/-- 字母置换生成的子群 `P = ⟨δ(A_b)⟩`（`GroupSC.Hgen` 的非交换对应物）。 -/
def Pgrp (b : ℕ) (δ : ℕ → Equiv.Perm σ) : Subgroup (Equiv.Perm σ) :=
  Subgroup.closure (δ '' Set.Iio b)

/-- `Φ(n) ∈ Pgrp`：`n` 的每个数字都 `< b`，故每个因子都在闭包里。 -/
lemma Phi_mem_Pgrp (b : ℕ) (δ : ℕ → Equiv.Perm σ) (n : ℕ) (hb : 2 ≤ b) :
    Phi b δ n ∈ Pgrp b δ := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨d, Nat.digits_lt_base (by omega) hd, rfl⟩

/-- `run_add`：先读高块 `a`（`a` 是整数），再读低块 `u`（`< b^s`），等于先读
`u` 从任意状态出发、再被高块的置换作用 —— 由 `Phi_add` 与 `run_eq_Phi` 一步得到。
即 `run u (run a c) = run (a * b^s + u) c`。 -/
lemma run_add {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (a u s : ℕ) (hu : u < b ^ s) (c : σ) :
    run b δ u (run b δ a c) = run b δ (a * b ^ s + u) c := by
  rw [run_eq_Phi, run_eq_Phi, run_eq_Phi, Phi_add hb hδ0 a u s hu]
  rfl

/-- `N ∈ T = m X + r`（`r < m` 时）：`N % m = r` 且 `run (N/m) c0 ∈ F`。 -/
def inTP (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r N : ℕ) : Prop :=
  N % m = r ∧ run b δ (N / m) c0 ∈ F

/-- `w ∈ LP m r ↔ inTP m r (val w)`。 -/
lemma mem_LP_inTP (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ)
    (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ LP b δ c0 F m r ↔ inTP b δ c0 F m r (val b w) :=
  mem_LP_state b δ c0 F m r hm hr w

/-- 前缀 `w` 接后缀 `v` 后的成员关系化为对整数 `val w * b^|v| + val v` 的 `inTP`。 -/
lemma mem_append_iff (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ)
    (hm : 0 < m) (hr : r < m) (w v : List (Fin b)) :
    w ++ v ∈ LP b δ c0 F m r ↔
      inTP b δ c0 F m r (val b w * b ^ v.length + val b v) := by
  rw [mem_LP_inTP b δ c0 F m r hm hr, val_append]

end Groups

/-! ### `m = 1` 的左商有限、`acc > 0 ↔ X ≠ ∅`（sanity 文件原样搬入） -/

section FiniteOne

variable {σ : Type*} [Finite σ]

omit [Finite σ] in
/-- `m = 1` 时左商由 `Φ(val w)` 决定：`w ++ v` 被接受当且仅当
`(Φ(val v) * Φ(val w)) c0 ∈ F`。 -/
lemma mem_append_LP_one {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (w v : List (Fin b)) :
    w ++ v ∈ LP b δ c0 F 1 0 ↔ (Phi b δ (val b v) * Phi b δ (val b w)) c0 ∈ F := by
  rw [mem_LP_state b δ c0 F 1 0 Nat.one_pos Nat.zero_lt_one, val_append, Nat.div_one,
    run_eq_Phi, Phi_add hb hδ0 _ _ _ (val_lt_base_pow_length hb v), and_iff_right (Nat.mod_one _)]

lemma LP_one_range_finite {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) :
    (Set.range fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ LP b δ c0 F 1 0}).Finite := by
  refine (Set.finite_range
    (fun p : Equiv.Perm σ => {v : List (Fin b) | (Phi b δ (val b v) * p) c0 ∈ F})).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨Phi b δ (val b w), by ext v; exact (mem_append_LP_one hb hδ0 c0 F w v).symm⟩

/-- `acc > 0 ↔ X ≠ ∅`。左商族有限（`LP_one_range_finite`），所以 `Nat.card` 不是垃圾值。 -/
lemma accP_pos_iff {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) :
    0 < accP b δ c0 F ↔ (XP b δ c0 F).Nonempty := by
  have hfin : (accSet (LP b δ c0 F 1 0)).Finite :=
    (LP_one_range_finite hb hδ0 c0 F).subset fun S hS => hS.1
  unfold accP accSC
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨S, hS⟩, -⟩
    obtain ⟨w, ⟨n, hn, -⟩, -⟩ := (mem_accSet_iff _ S).1 hS
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨⟨⟨{v | wordOfNat hb n ++ v ∈ LP b δ c0 F 1 0}, ?_⟩⟩, hfin.to_subtype⟩
    refine (mem_accSet_iff _ _).2 ⟨wordOfNat hb n, ⟨n, hn, ?_⟩, rfl⟩
    rw [val_wordOfNat, Nat.one_mul, Nat.add_zero]

end FiniteOne

end PermSC
