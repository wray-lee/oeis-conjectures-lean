import Proofs.PermSC_Defs

/-!
# PermSC M2：左商族 `qT`（纸面证明引理 1、2、6 的集合层，`GroupSC_MultQ` 的非交换版）

对应方案 plan.md 模块表 M2：`famOf`、`sc_eq_card_famOf`、`qT`、`qT_nil`、
`inTP_split`（引理 1）、`inTP_prefix`、`qT_eq_of_state`（引理 2，行为版）、
`qT_range_eq_fam`、`sc_eq_card_qT`、`qT_finite`、`LP_range_finite`。

与 `GroupSC_MultQ` 的区别：
* `Phi_add` 的方向是 `Phi (a b^s + u) = Phi u * Phi a`，在 `run` 上就是 `run_add`
  （`run u (run a c) = run (a b^s + u) c`，先读高块 `a`，再读低块 `u`），本模块只引用它；
* 引理 2 的前缀信息是状态 `run (N/m) c0`，而不是 `Φ(N/m) ∈ H / K`。结论只要求
  两个状态对任意后缀 `u` 的接受性一致（行为相同），比「状态相等」更弱；
* 有限性：键 `(N % m, Φ(N/m)) ∈ Fin m × Perm σ`，单射到有限类型。

本模块不需要 `Finite σ`，除 `qT_finite`、`LP_range_finite` 外。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*}

/-! ### 左商族 -/

/-- 任意语言 `L` 在前缀 `w` 处的左商。`sc L = Nat.card (Set.range (famOf L))` 是 `rfl`。 -/
def famOf {b : ℕ} (L : Set (List (Fin b))) (w : List (Fin b)) : Set (List (Fin b)) :=
  {v | w ++ v ∈ L}

lemma sc_eq_card_famOf {b : ℕ} (L : Set (List (Fin b))) :
    sc L = Nat.card (Set.range (famOf L)) := rfl

/-- `v` 属于 `LP` 在前缀 `w` 处的左商，当且仅当整数 `val w * b^|v| + val v` 满足 `inTP`。 -/
lemma mem_famOf_LP (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ)
    (hm : 0 < m) (hr : r < m) (w v : List (Fin b)) :
    v ∈ famOf (LP b δ c0 F m r) w ↔
      inTP b δ c0 F m r (val b w * b ^ v.length + val b v) :=
  PermSC.mem_append_iff b δ c0 F m r hm hr w v

/-! ### 引理 1：高位 `Y` 与低位 `D` 的拆分 -/

/-- 纸面证明引理 1 的应用：`N = m (Y b^s) + D`（`D < m b^s`）时，
`N ∈ T ↔ D % m = r ∧ run (D / m) (run Y c0) ∈ F`。方向由 `run_add` 固定：先读 `Y`，再读 `D / m`。 -/
lemma inTP_split {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r Y s D : ℕ) (hm : 0 < m) (hD : D < m * b ^ s) :
    inTP b δ c0 F m r (m * (Y * b ^ s) + D) ↔
      D % m = r ∧ run b δ (D / m) (run b δ Y c0) ∈ F := by
  have hDm : D / m < b ^ s := (Nat.div_lt_iff_lt_mul hm).2 (by rw [Nat.mul_comm]; exact hD)
  unfold inTP
  rw [Nat.mul_add_mod, Nat.mul_add_div hm, run_add hb hδ0 Y (D / m) s hDm]

/-- 前缀 `N` 之后接长度 `l`、值 `e < b^l` 的后缀：接受性只由 `N % m` 与状态
`run (N / m) c0` 决定（纸面证明引理 2 的 `D = c b^ℓ + e = m q + d` 一步）。 -/
lemma inTP_prefix {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r N l e : ℕ) (hm : 0 < m) (he : e < b ^ l) :
    inTP b δ c0 F m r (N * b ^ l + e) ↔
      ((N % m) * b ^ l + e) % m = r ∧
      run b δ (((N % m) * b ^ l + e) / m) (run b δ (N / m) c0) ∈ F := by
  have hc : N % m < m := Nat.mod_lt _ hm
  have hD : (N % m) * b ^ l + e < m * b ^ l := by
    have h1 : (N % m + 1) * b ^ l ≤ m * b ^ l := Nat.mul_le_mul_right _ hc
    have h2 : (N % m + 1) * b ^ l = N % m * b ^ l + b ^ l := by ring
    omega
  have hN : N * b ^ l + e = m * (N / m * b ^ l) + ((N % m) * b ^ l + e) := by
    have h0 : N * b ^ l = (m * (N / m) + N % m) * b ^ l := by rw [Nat.div_add_mod N m]
    rw [h0]; ring
  rw [hN, inTP_split hb hδ0 c0 F m r (N / m) l _ hm hD]

/-! ### `qT`：以前缀值 `N` 参数化的左商 -/

/-- 以前缀值 `N` 参数化的左商；空词对应 `N` 本身。 -/
def qT (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r N : ℕ) :
    Set (List (Fin b)) :=
  {w | inTP b δ c0 F m r (N * b ^ w.length + val b w)}

lemma qT_nil (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r N : ℕ) :
    ([] : List (Fin b)) ∈ qT b δ c0 F m r N ↔ inTP b δ c0 F m r N := by
  change inTP b δ c0 F m r (N * b ^ ([] : List (Fin b)).length + val b []) ↔ _
  simp [val]

/-- `qT` 的值域就是语言 `LP` 的左商族。 -/
lemma qT_range_eq_fam (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    Set.range (qT b δ c0 F m r) = Set.range (famOf (LP b δ c0 F m r)) := by
  ext T
  constructor
  · rintro ⟨N, rfl⟩
    refine ⟨wordOfNat hb N, ?_⟩
    ext w
    rw [mem_famOf_LP b δ c0 F m r hm hr, val_wordOfNat]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨val b w, ?_⟩
    ext v
    rw [mem_famOf_LP b δ c0 F m r hm hr]
    rfl

lemma sc_eq_card_qT (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    sc (LP b δ c0 F m r) = Nat.card (Set.range (qT b δ c0 F m r)) := by
  rw [sc_eq_card_famOf, qT_range_eq_fam b δ c0 F m r hb hm hr]

/-! ### 引理 2：商只依赖模 `m` 与状态的行为 -/

/-- 纸面证明引理 2（行为版）：`N ≡ N' (mod m)`，且状态 `run (N/m) c0`、`run (N'/m) c0`
对任意后缀整数 `u` 的接受性一致时，`qT N = qT N'`。比「状态相等」更弱，不需要最小性。 -/
lemma qT_eq_of_state {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r N N' : ℕ) (hm : 0 < m) (h1 : N % m = N' % m)
    (h2 : ∀ u, run b δ u (run b δ (N / m) c0) ∈ F ↔ run b δ u (run b δ (N' / m) c0) ∈ F) :
    qT b δ c0 F m r N = qT b δ c0 F m r N' := by
  ext w
  change inTP b δ c0 F m r (N * b ^ w.length + val b w) ↔
    inTP b δ c0 F m r (N' * b ^ w.length + val b w)
  have he := val_lt_base_pow_length hb w
  rw [inTP_prefix hb hδ0 c0 F m r N w.length (val b w) hm he,
    inTP_prefix hb hδ0 c0 F m r N' w.length (val b w) hm he, h1]
  exact and_congr_right fun _ => h2 _

/-- 引理 2 的状态相等形式。 -/
lemma qT_eq_of_run_eq {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r N N' : ℕ) (hm : 0 < m) (h1 : N % m = N' % m)
    (h2 : run b δ (N / m) c0 = run b δ (N' / m) c0) :
    qT b δ c0 F m r N = qT b δ c0 F m r N' :=
  qT_eq_of_state hb hδ0 c0 F m r N N' hm h1 fun u => by rw [h2]

/-- 引理 2 的 `Phi` 相等形式。 -/
lemma qT_eq_of_Phi_eq {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r N N' : ℕ) (hm : 0 < m) (h1 : N % m = N' % m)
    (h2 : Phi b δ (N / m) = Phi b δ (N' / m)) :
    qT b δ c0 F m r N = qT b δ c0 F m r N' :=
  qT_eq_of_run_eq hb hδ0 c0 F m r N N' hm h1 (by rw [run_eq_Phi, run_eq_Phi, h2])

/-! ### 有限性 -/

section Finite

variable [Finite σ]

/-- 左商族有限：单射到 `Fin m × Perm σ`，键为 `(N % m, Φ(N / m))`。 -/
lemma qT_finite {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (m r : ℕ) (hm : 0 < m) :
    Finite (Set.range (qT b δ c0 F m r)) := by
  classical
  let f : Set.range (qT b δ c0 F m r) → Fin m × Equiv.Perm σ :=
    fun T => (⟨Classical.choose T.2 % m, Nat.mod_lt _ hm⟩, Phi b δ (Classical.choose T.2 / m))
  have hf : Function.Injective f := by
    intro T T' hTT
    apply Subtype.ext
    have hS : qT b δ c0 F m r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
    have hS' : qT b δ c0 F m r (Classical.choose T'.2) = T'.1 := Classical.choose_spec T'.2
    rw [← hS, ← hS']
    exact qT_eq_of_Phi_eq hb hδ0 c0 F m r _ _ hm (congrArg (fun p => (p.1 : ℕ)) hTT)
      (congrArg Prod.snd hTT)
  exact Finite.of_injective f hf

/-- 左商族有限，所以 `sc`、`accP` 是真实个数，不是 `Nat.card` 的垃圾值 0。
陈述与冻结稿逐字相同。 -/
lemma LP_range_finite {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ}
    (hδ0 : δ 0 = 1) (c0 : σ) (F : Set σ) (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    (Set.range fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ LP b δ c0 F m r}).Finite := by
  have h := qT_finite hb hδ0 c0 F m r hm
  rw [qT_range_eq_fam b δ c0 F m r hb hm hr] at h
  exact Set.finite_coe_iff.1 h

end Finite

end PermSC
