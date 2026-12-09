import Proofs.PermSC_Block
import Proofs.PermSC_Quot

/-!
# PermSC M3：行为集 `beh`、最小状态集 `Cmin`、接受类 `Acc`

对应方案 plan.md 模块表 M3。不构造最小 DFA、不构造商类型：用 presenter 状态的
行为集 `beh s = {u | run u s ∈ F}` 代替。

* `beh_congr`（Nerode 同余）：`beh s = beh s' → beh (run a s) = beh (run a s')`，
  由 `run_add` 一步（取块长 `u`，`u < b^u`）；
* `reach_Pgrp`：`p ∈ Pgrp` 时存在 `E`，`run E c0 = p (run N c0)`（可达性）；
* `exists_rep_run`、`exists_class_rep`：长标签与分裂见证用的代表
  `Y = E b^n + τ`，`run Y c0 = run N c0`（状态相等，比 `beh` 相等更强）；
* `sc_one_eq_card_Cmin`、`accP_eq_card_Acc`：`m = 1` 的左商族、含空词左商族
  与 `Cmin`、`Acc` 的基数对接（`val` 的原像映射是单射，因为 `val` 是满射）；
* `beh_nonempty`：`acc > 0` 时每个 `β ∈ Cmin` 非空。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*}

/-! ### 行为集 -/

/-- 状态 `s` 的行为集：`{u | run u s ∈ F}`。 -/
def beh (b : ℕ) (δ : ℕ → Equiv.Perm σ) (F : Set σ) (s : σ) : Set ℕ :=
  {u | run b δ u s ∈ F}

lemma mem_beh {b : ℕ} {δ : ℕ → Equiv.Perm σ} {F : Set σ} {s : σ} {u : ℕ} :
    u ∈ beh b δ F s ↔ run b δ u s ∈ F := Iff.rfl

/-- 最小 DFA 的状态集：`c0` 可达状态的行为集全体。 -/
def Cmin (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) : Set (Set ℕ) :=
  Set.range fun N => beh b δ F (run b δ N c0)

/-- 最小 DFA 的接受态：含 `0`（空词）的行为集。 -/
def Acc (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) : Set (Set ℕ) :=
  {β | β ∈ Cmin b δ c0 F ∧ 0 ∈ β}

lemma mem_Acc_iff {b : ℕ} {δ : ℕ → Equiv.Perm σ} {c0 : σ} {F : Set σ} {β : Set ℕ} :
    β ∈ Acc b δ c0 F ↔ ∃ N, beh b δ F (run b δ N c0) = β ∧ run b δ N c0 ∈ F := by
  constructor
  · rintro ⟨⟨N, rfl⟩, h0⟩
    exact ⟨N, rfl, by simpa [mem_beh, run_zero] using h0⟩
  · rintro ⟨N, rfl, hN⟩
    exact ⟨⟨N, rfl⟩, by simpa [mem_beh, run_zero] using hN⟩

/-! ### Nerode 同余 -/

/-- 读 `a` 之后的行为集由读之前的行为集决定：`u ∈ beh (run a s) ↔ a b^u + u ∈ beh s`。 -/
lemma mem_beh_run {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1) (F : Set σ)
    (a : ℕ) (s : σ) (u : ℕ) :
    u ∈ beh b δ F (run b δ a s) ↔ a * b ^ u + u ∈ beh b δ F s := by
  have hu : u < b ^ u := Nat.lt_pow_self (by omega)
  change run b δ u (run b δ a s) ∈ F ↔ run b δ (a * b ^ u + u) s ∈ F
  rw [run_add hb hδ0 a u u hu]

/-- Nerode 同余：行为相同的两个状态读同一个整数 `a` 后行为仍相同。 -/
lemma beh_congr {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1) (F : Set σ)
    {s s' : σ} (h : beh b δ F s = beh b δ F s') (a : ℕ) :
    beh b δ F (run b δ a s) = beh b δ F (run b δ a s') := by
  ext u
  rw [mem_beh_run hb hδ0 F a s u, mem_beh_run hb hδ0 F a s' u, h]

/-- 引理 2 的行为形式：`N ≡ N' (mod m)` 且 `run (N/m) c0`、`run (N'/m) c0` 行为相同时
`qT N = qT N'`。 -/
lemma qT_eq_of_beh {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r N N' : ℕ) (hm : 0 < m) (h1 : N % m = N' % m)
    (h2 : beh b δ F (run b δ (N / m) c0) = beh b δ F (run b δ (N' / m) c0)) :
    qT b δ c0 F m r N = qT b δ c0 F m r N' :=
  qT_eq_of_state hb hδ0 c0 F m r N N' hm h1 fun u => by
    have := Set.ext_iff.1 h2 u
    exact this

/-! ### 可达性与代表 -/

section Reach

variable [Finite σ]

/-- `p ∈ Pgrp` 时，`p` 作用在可达状态上仍是可达状态：`p = Phi E'`，取 `E = N b^E' + E'`。 -/
lemma reach_Pgrp {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1) (c0 : σ)
    (p : Equiv.Perm σ) (hp : p ∈ Pgrp b δ) (N : ℕ) :
    ∃ E, run b δ E c0 = p (run b δ N c0) := by
  obtain ⟨E', hE'⟩ := exists_Phi_eq b δ hb hδ0 p hp
  have hu : E' < b ^ E' := Nat.lt_pow_self (by omega)
  refine ⟨N * b ^ E' + E', ?_⟩
  rw [← run_add hb hδ0 N E' E' hu c0, run_eq_Phi b δ E', hE']

/-- 长标签、分裂见证的代表：给定可达状态 `run N c0` 与整数 `τ < b^n`，存在 `E`
使 `Y = E b^n + τ` 读出的状态正是 `run N c0`。取 `Phi E = (Phi τ)⁻¹ (run N c0)`，
再由 `run_add` 得 `run Y c0 = Phi τ (Phi τ⁻¹ (run N c0))`。 -/
lemma exists_rep_run {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1) (c0 : σ)
    (N n τ : ℕ) (hτ : τ < b ^ n) :
    ∃ E, run b δ (E * b ^ n + τ) c0 = run b δ N c0 := by
  obtain ⟨E, hE⟩ := reach_Pgrp hb hδ0 c0 (Phi b δ τ)⁻¹
    ((Pgrp b δ).inv_mem (Phi_mem_Pgrp b δ τ hb)) N
  refine ⟨E, ?_⟩
  rw [← run_add hb hδ0 E τ n hτ c0, hE, run_eq_Phi b δ τ]
  simp

/-- `exists_rep_run` 的类形式：`β ∈ Cmin` 时存在 `E`，`Y = E b^n + τ` 读出的行为集是 `β`。 -/
lemma exists_class_rep {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) {β : Set ℕ} (hβ : β ∈ Cmin b δ c0 F) (n τ : ℕ) (hτ : τ < b ^ n) :
    ∃ E, beh b δ F (run b δ (E * b ^ n + τ) c0) = β := by
  obtain ⟨N, rfl⟩ := hβ
  obtain ⟨E, hE⟩ := exists_rep_run hb hδ0 c0 N n τ hτ
  exact ⟨E, by rw [hE]⟩

/-- `acc > 0` 时每个 `β ∈ Cmin` 非空：取 `n ∈ X`，`Phi u = Phi n * (Phi N)⁻¹`，
则 `run u (run N c0) = run n c0 ∈ F`。 -/
lemma beh_nonempty {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (hacc : 0 < accP b δ c0 F) {β : Set ℕ} (hβ : β ∈ Cmin b δ c0 F) :
    β.Nonempty := by
  obtain ⟨N, rfl⟩ := hβ
  obtain ⟨n, hn⟩ := (accP_pos_iff hb hδ0 c0 F).1 hacc
  have hp : Phi b δ n * (Phi b δ N)⁻¹ ∈ Pgrp b δ :=
    (Pgrp b δ).mul_mem (Phi_mem_Pgrp b δ n hb) ((Pgrp b δ).inv_mem (Phi_mem_Pgrp b δ N hb))
  obtain ⟨u, hu⟩ := exists_Phi_eq b δ hb hδ0 _ hp
  refine ⟨u, ?_⟩
  have hn' : Phi b δ n c0 ∈ F := by rw [← run_eq_Phi]; exact hn
  have hkey : run b δ u (run b δ N c0) = Phi b δ n c0 := by
    rw [run_eq_Phi b δ u, run_eq_Phi b δ N, hu]
    simp
  change run b δ u (run b δ N c0) ∈ F
  rw [hkey]
  exact hn'

end Reach

/-! ### 基数对接：`sc (LP … 1 0) = |Cmin|`、`accP = |Acc|` -/

section Card

/-- `m = 1`：词 `w` 的左商是 `val` 在状态 `run (val w) c0` 的行为集上的原像。 -/
lemma famOf_LP_one_eq {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (w : List (Fin b)) :
    famOf (LP b δ c0 F 1 0) w = val b ⁻¹' beh b δ F (run b δ (val b w) c0) := by
  ext v
  change w ++ v ∈ LP b δ c0 F 1 0 ↔ run b δ (val b v) (run b δ (val b w) c0) ∈ F
  rw [mem_append_LP_one hb hδ0 c0 F w v]
  simp only [run_eq_Phi, Equiv.Perm.mul_apply]

lemma val_surjective {b : ℕ} (hb : 2 ≤ b) : Function.Surjective (val b) :=
  fun n => ⟨wordOfNat hb n, val_wordOfNat hb n⟩

lemma range_famOf_LP_one {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) :
    Set.range (famOf (LP b δ c0 F 1 0)) =
      (fun β : Set ℕ => val b ⁻¹' β) '' Cmin b δ c0 F := by
  ext T
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨val b w, rfl⟩, (famOf_LP_one_eq hb hδ0 c0 F w).symm⟩
  · rintro ⟨β, ⟨N, rfl⟩, rfl⟩
    refine ⟨wordOfNat hb N, ?_⟩
    rw [famOf_LP_one_eq hb hδ0 c0 F, val_wordOfNat]

lemma sc_one_eq_card_Cmin {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) :
    sc (LP b δ c0 F 1 0) = Nat.card (Cmin b δ c0 F) := by
  rw [sc_eq_card_famOf, range_famOf_LP_one hb hδ0 c0 F]
  exact Nat.card_image_of_injective (Set.preimage_injective.2 (val_surjective hb)) _

lemma accSet_LP_one_eq {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) :
    accSet (LP b δ c0 F 1 0) = (fun β : Set ℕ => val b ⁻¹' β) '' Acc b δ c0 F := by
  ext T
  constructor
  · rintro ⟨hT, hnil⟩
    have hT' : T ∈ Set.range (famOf (LP b δ c0 F 1 0)) := hT
    rw [range_famOf_LP_one hb hδ0 c0 F] at hT'
    obtain ⟨β, hβ, rfl⟩ := hT'
    exact ⟨β, ⟨hβ, hnil⟩, rfl⟩
  · rintro ⟨β, ⟨hβ, h0⟩, rfl⟩
    refine ⟨?_, h0⟩
    have hT' : (fun β : Set ℕ => val b ⁻¹' β) β ∈ Set.range (famOf (LP b δ c0 F 1 0)) := by
      rw [range_famOf_LP_one hb hδ0 c0 F]
      exact ⟨β, hβ, rfl⟩
    exact hT'

lemma accP_eq_card_Acc {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) :
    accP b δ c0 F = Nat.card (Acc b δ c0 F) := by
  unfold accP accSC
  rw [accSet_LP_one_eq hb hδ0 c0 F]
  exact Nat.card_image_of_injective (Set.preimage_injective.2 (val_surjective hb)) _

end Card

end PermSC
