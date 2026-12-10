import Proofs.PermSC_MultC
import Proofs.PermSC_Nerode
import Proofs.EJC_28_3_P12_Long_M5c

/-!
# r24 pp 阶段 B：坐标与商识别 C1–C5

冻结定义（`Reachable`、`MinimalPresenter`、`Coord`、`step`、`runCoord`、
`CoordLang`、`sigma`）与冻结引理（`sigma_digit`、`runCoord_sigma`、
`sigma_eq_runCoord`）逐字照搬 `PP-stmt-frozen.lean`。
新增：C2 前缀判据（`mem_coordLang_iff`，由 `runCoord_apply` 归纳得到）、
C3 商识别（`qT_eq_coordLang`）、C4 `sigma` 满射（`sigma_surjective`，
需 `Reachable`）、C5 同第一坐标的商判据（`coordLang_eq_iff_beh`，
由 C2 与 `PermSC.exists_suffix_sep` 得到）。
词/数值工具（`val`、`wordOfLen`、`val_wordOfLen` 等）与 `qT`/`beh`/`inTP`
全部复用已发布模块，不另起定义。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

/-- presenter 的最强可达条件：每个状态都由某个整数从初始态读到。 -/
def Reachable (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) : Prop :=
  ∀ t : σ, ∃ N : ℕ, run b δ N c0 = t

/-- 最小 DFA 前提的可操作形式：全可达，且不同状态有不同行为。
这比 Myhill–Nerode 的“任意不同状态有区分词”更直接，且精确对应最小 presenter。 -/
structure MinimalPresenter (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) : Prop where
  reachable : Reachable b δ c0
  beh_injective : Function.Injective (beh b δ F)

section Reduced

/-- 坐标状态：余数 `Fin m` 与 presenter 到达状态。主定理处实例化 `m := k * q^s`
（注意不是 `k * b^s`）。 -/
abbrev Coord (σ : Type*) (m : ℕ) := Fin m × σ

/-- 读取数字 `d` 的一步：第一坐标取模，第二坐标作用 `δ ⌊(c*b+d)/m⌋`（需 `0 < m` 守卫，无 `sorry`）。 -/
def step (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (hm : 0 < m)
    (z : Coord σ m) (d : Fin b) : Coord σ m :=
  (⟨(z.1.val * b + d.val) % m, Nat.mod_lt _ hm⟩,
    δ ((z.1.val * b + d.val) / m) z.2)

/-- 词读取，前导零由 `δ 0 = 1` 吸收。顶层显式定义，调用为 `runCoord b m δ hm v z`。 -/
def runCoord (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (hm : 0 < m) :
    List (Fin b) → Coord σ m → Coord σ m
  | [], z => z
  | d :: ds, z => runCoord b m δ hm ds (step b m δ hm z d)

/-- 坐标状态的语言；数值判据由既有 `qT` 引理对接。 -/
def CoordLang (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r : ℕ) (hm : 0 < m)
    (z : Coord σ m) : Set (List (Fin b)) :=
  {v | (runCoord b m δ hm v z).1.val = r ∧ (runCoord b m δ hm v z).2 ∈ F}

/-- 从整数值前缀 `N` 得到的坐标；在 `0 < m` 下这是满射（无 `sorry`）。 -/
def sigma (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (hm : 0 < m)
    (N : ℕ) : Coord σ m :=
  (⟨N % m, Nat.mod_lt _ hm⟩, run b δ (N / m) c0)

/-- 一步转移的纸面恒等式 (4.2)；数字可读性 `d < b` 由 `Fin b` 给出。 -/
lemma sigma_digit (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (N : ℕ) (d : Fin b) :
    sigma b m δ c0 hm (N * b + d.val) = step b m δ hm (sigma b m δ c0 hm N) d := by
  unfold sigma step
  refine Prod.ext (Fin.ext ?_) ?_
  · simp only
    conv_lhs => rw [← Nat.div_add_mod N m]
    have h1 : (m * (N / m) + N % m) * b + d.val =
        m * ((N / m) * b) + (N % m * b + d.val) := by ring
    rw [h1, Nat.mul_add_mod]
  · simp only
    have hlt : (N % m * b + d.val) / m < b := by
      rw [Nat.div_lt_iff_lt_mul hm, mul_comm b m]
      have hmod : N % m < m := Nat.mod_lt N hm
      have h1 : (N % m + 1) * b ≤ m * b := Nat.mul_le_mul_right b hmod
      have h2 : (N % m + 1) * b = N % m * b + b := by ring
      have hd : d.val < b := d.isLt
      omega
    conv_lhs => rw [← Nat.div_add_mod N m]
    have h1 : (m * (N / m) + N % m) * b + d.val =
        m * ((N / m) * b) + (N % m * b + d.val) := by ring
    rw [h1, Nat.mul_add_div hm, Nat.mul_comm (N / m) b,
      run_digit hb hδ0 (N / m) ((N % m * b + d.val) / m) hlt c0]

/-- 词读取与前缀数值读取的递推关系。 -/
lemma runCoord_sigma (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (v : List (Fin b)) (N : ℕ) :
    runCoord b m δ hm v (sigma b m δ c0 hm N) =
      sigma b m δ c0 hm (N * b ^ v.length + val b v) := by
  induction v generalizing N with
  | nil => simp [runCoord, val]
  | cons d ds ih =>
    simp only [runCoord, List.length_cons, val_cons]
    rw [← sigma_digit b m δ c0 hb hδ0 hm N d, ih]
    congr 1
    rw [pow_succ']
    ring

/-- 词读取与整数读取一致；这一步把 `CoordLang` 接回既有 `qT`。 -/
lemma sigma_eq_runCoord (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (N : ℕ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) :
    sigma b m δ c0 hm N =
      runCoord b m δ hm (EJC28P12.wordOfNat hb N) (sigma b m δ c0 hm 0) := by
  rw [runCoord_sigma b m δ c0 hb hδ0 hm, zero_mul, zero_add, EJC28P12.val_wordOfNat]

/-- `PermSC.run_digit_of_lt` 的本地版本：该引理继承 `[Finite σ]`，本模块不假设有限性。 -/
private lemma run_digit_lt_local {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (d : ℕ) (hd : d < b) (s : σ) : run b δ d s = δ d s := by
  have h := run_digit hb hδ0 0 d hd s
  rw [Nat.mul_zero, Nat.zero_add, run_zero] at h
  exact h

/-- C2 的归纳内核：从任意坐标 `z` 读词 `v` 后，两坐标恰由
`z.1.val * b^|v| + val v` 的商与余数给出（对任意 `z` 成立，不需可达性）。 -/
lemma runCoord_apply (b m : ℕ) (δ : ℕ → Equiv.Perm σ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (v : List (Fin b)) (z : Coord σ m) :
    runCoord b m δ hm v z =
      (⟨(z.1.val * b ^ v.length + val b v) % m, Nat.mod_lt _ hm⟩,
        run b δ ((z.1.val * b ^ v.length + val b v) / m) z.2) := by
  induction v generalizing z with
  | nil =>
    obtain ⟨c, t⟩ := z
    refine Prod.ext (Fin.ext ?_) ?_ <;>
      simp [runCoord, val, run_zero, Nat.mod_eq_of_lt c.isLt, Nat.div_eq_of_lt c.isLt]
  | cons d ds ih =>
    obtain ⟨c, t⟩ := z
    simp only [runCoord, List.length_cons, val_cons]
    rw [ih,
      show (step b m δ hm (c, t) d).1.val = (c.val * b + d.val) % m from rfl,
      show (step b m δ hm (c, t) d).2 = δ ((c.val * b + d.val) / m) t from rfl]
    have htarget : c.val * b ^ (ds.length + 1) + (d.val * b ^ ds.length + val b ds) =
        (c.val * b + d.val) * b ^ ds.length + val b ds := by
      rw [pow_succ']; ring
    have hdecomp : (c.val * b + d.val) * b ^ ds.length + val b ds =
        m * (((c.val * b + d.val) / m) * b ^ ds.length) +
          (((c.val * b + d.val) % m) * b ^ ds.length + val b ds) := by
      conv_lhs => rw [← Nat.div_add_mod (c.val * b + d.val) m]
      ring
    refine Prod.ext (Fin.ext ?_) ?_
    · show ((c.val * b + d.val) % m * b ^ ds.length + val b ds) % m =
        (c.val * b ^ (ds.length + 1) + (d.val * b ^ ds.length + val b ds)) % m
      rw [htarget, hdecomp, Nat.mul_add_mod]
    · have hlt1 : (c.val * b + d.val) / m < b := by
        rw [Nat.div_lt_iff_lt_mul hm, mul_comm b m]
        have hmod : c.val < m := c.isLt
        have h1 : (c.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b hmod
        have h2 : (c.val + 1) * b = c.val * b + b := by ring
        have hd : d.val < b := d.isLt
        omega
      have hlt2 : ((c.val * b + d.val) % m * b ^ ds.length + val b ds) / m <
          b ^ ds.length := by
        rw [Nat.div_lt_iff_lt_mul hm, mul_comm (b ^ ds.length) m]
        have hmod : (c.val * b + d.val) % m < m := Nat.mod_lt _ hm
        have h1 : ((c.val * b + d.val) % m + 1) * b ^ ds.length ≤
            m * b ^ ds.length := Nat.mul_le_mul_right _ hmod
        have h2 : ((c.val * b + d.val) % m + 1) * b ^ ds.length =
            (c.val * b + d.val) % m * b ^ ds.length + b ^ ds.length := by ring
        have he : val b ds < b ^ ds.length := val_lt_base_pow_length hb ds
        omega
      have hδeq : δ ((c.val * b + d.val) / m) t =
          run b δ ((c.val * b + d.val) / m) t :=
        (run_digit_lt_local hb hδ0 _ hlt1 t).symm
      have hnum : (c.val * b ^ (ds.length + 1) +
            (d.val * b ^ ds.length + val b ds)) / m =
          ((c.val * b + d.val) / m) * b ^ ds.length +
            (((c.val * b + d.val) % m) * b ^ ds.length + val b ds) / m := by
        rw [htarget, hdecomp, Nat.mul_add_div hm]
      show run b δ (((c.val * b + d.val) % m * b ^ ds.length + val b ds) / m)
          (δ ((c.val * b + d.val) / m) t) =
        run b δ ((c.val * b ^ (ds.length + 1) +
          (d.val * b ^ ds.length + val b ds)) / m) t
      rw [hδeq,
        run_add hb hδ0 ((c.val * b + d.val) / m)
          (((c.val * b + d.val) % m * b ^ ds.length + val b ds) / m)
          ds.length hlt2 t, hnum]

/-- C2 前缀判据：词 `v` 在坐标 `z` 处被 `CoordLang` 接受，
当且仅当拼接数值 `z.1.val * b^|v| + val v` 模 `m` 等于 `r`，
且该数值除以 `m` 读出的状态在 `F` 中。与 `PermSC.inTP_prefix` 同构。 -/
theorem mem_coordLang_iff (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r : ℕ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (v : List (Fin b)) (z : Coord σ m) :
    v ∈ CoordLang b m δ F r hm z ↔
      ((z.1.val * b ^ v.length + val b v) % m = r ∧
        run b δ ((z.1.val * b ^ v.length + val b v) / m) z.2 ∈ F) := by
  show (runCoord b m δ hm v z).1.val = r ∧ (runCoord b m δ hm v z).2 ∈ F ↔ _
  rw [runCoord_apply b m δ hb hδ0 hm v z]

/-- C3 商识别：整数前缀 `N` 的左商 `qT` 就是它在坐标 `sigma N` 处的
`CoordLang`。之后所有论证都回到 `qT`，不维护第二套读法理论。 -/
theorem qT_eq_coordLang (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (r : ℕ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (N : ℕ) :
    qT b δ c0 F m r N = CoordLang b m δ F r hm (sigma b m δ c0 hm N) := by
  ext v
  change inTP b δ c0 F m r (N * b ^ v.length + val b v) ↔
    (runCoord b m δ hm v (sigma b m δ c0 hm N)).1.val = r ∧
      (runCoord b m δ hm v (sigma b m δ c0 hm N)).2 ∈ F
  rw [runCoord_sigma b m δ c0 hb hδ0 hm v N]
  unfold inTP
  exact Iff.rfl

/-- C4 满射：全可达时，任一坐标 `(c, t)` 都由 `N = m * E + c.val` 读到，
其中 `E` 是从 `c0` 读到 `t` 的整数。对任意 `m`（`0 < m`）成立。 -/
theorem sigma_surjective (b m : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (hm : 0 < m)
    (hreach : Reachable b δ c0) :
    Function.Surjective (sigma b m δ c0 hm) := by
  rintro ⟨c, t⟩
  obtain ⟨E, hE⟩ := hreach t
  refine ⟨m * E + c.val, ?_⟩
  unfold sigma
  refine Prod.ext ?_ ?_
  · refine Fin.ext ?_
    show (m * E + c.val) % m = c.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  · show run b δ ((m * E + c.val) / m) c0 = t
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt c.isLt, add_zero]
    exact hE

/-- C5 同第一坐标的商判据：第一坐标相同（`z.1 = z'.1`）时，
`CoordLang` 相等当且仅当第二坐标行为相同。
正向用 `PermSC.exists_suffix_sep` 给出的区分后缀并经 C2 写成词；
反向由行为相等逐词给出。 -/
theorem coordLang_eq_iff_beh [Finite σ] (b m : ℕ) (δ : ℕ → Equiv.Perm σ)
    (F : Set σ) (r : ℕ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (hr : r < m)
    {z z' : Coord σ m} (h1 : z.1 = z'.1) :
    CoordLang b m δ F r hm z = CoordLang b m δ F r hm z' ↔
      beh b δ F z.2 = beh b δ F z'.2 := by
  have hzv : z.1.val = z'.1.val := congrArg Fin.val h1
  constructor
  · intro hlang
    by_contra hne
    obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_sep hb hδ0 F m r z.1.val hm hr hne
    obtain ⟨e, he, hmod, hsep⟩ := hℓ0 ℓ0 le_rfl
    have hlen : (wordOfLen hb ℓ0 e).length = ℓ0 := wordOfLen_length hb he
    have hval : val b (wordOfLen hb ℓ0 e) = e := val_wordOfLen hb ℓ0 e
    by_cases hA : run b δ ((z.1.val * b ^ ℓ0 + e) / m) z.2 ∈ F
    · have hvz : wordOfLen hb ℓ0 e ∈ CoordLang b m δ F r hm z := by
        rw [mem_coordLang_iff b m δ F r hb hδ0 hm, hlen, hval]
        exact ⟨hmod, hA⟩
      rw [hlang] at hvz
      have hacc := ((mem_coordLang_iff b m δ F r hb hδ0 hm _ z').1 hvz).2
      rw [hlen, hval, ← hzv] at hacc
      exact (hsep.mp hA) hacc
    · have hB : run b δ ((z.1.val * b ^ ℓ0 + e) / m) z'.2 ∈ F := by
        by_contra hB
        exact hA (hsep.mpr hB)
      have hvz' : wordOfLen hb ℓ0 e ∈ CoordLang b m δ F r hm z' := by
        rw [mem_coordLang_iff b m δ F r hb hδ0 hm, hlen, hval, ← hzv]
        exact ⟨hmod, hB⟩
      rw [← hlang] at hvz'
      have hacc := ((mem_coordLang_iff b m δ F r hb hδ0 hm _ z).1 hvz').2
      rw [hlen, hval] at hacc
      exact hA hacc
  · intro hbeh
    ext v
    rw [mem_coordLang_iff b m δ F r hb hδ0 hm v z,
      mem_coordLang_iff b m δ F r hb hδ0 hm v z', ← hzv]
    exact and_congr_right fun _ =>
      Set.ext_iff.1 hbeh ((z.1.val * b ^ v.length + val b v) / m)

end Reduced

end PPSpec
