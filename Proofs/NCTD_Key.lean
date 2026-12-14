import Proofs.TD_Coord
import Proofs.NCTD_Arith

/-!
# r41 NCTD：等价键与充分性（proof.md Lemma B）

键 `ncKey b M R k r β xs`：第一分量是 `s = β % K0`（不再是 β 本身），
`v` 按下列分支（与 proof.md:138-147 一致；`eff = (cnt + kmp*[β>t]) % M`，
`t = TD.thresh b k`，`μnext = eff` 当 `β>t` 否则 `cnt`）：

- `β < t`：`v = (0, μ)`，即 `(s, 0, μ, acc, nxt)` 展开为四元组 `(s, v1, acc, nxt)` 的扁平形见定义（类计数时按 `eNCTD` 子句逐层展开，骨架中用四元组 `(s, tag, val, acc)` 再加 `nxt` 编入 `val` 的高位约定由填充轮决定；此处键定义直接照 proof.md 的 `K=(s,v,acc,nxt)` 四元组实现，其中 `v<(0,M)` 与 `(2,ℓ,μ)`/`(3,μ)`/`(4,eff)` 用整数 tag 编码：tag 0=合并、2=t 全分裂（L1=1）、3=t 孤儿、4=s* 孤立层。编码约定写明在定义注释，填充轮可整体改键形但计数结论 `ncKey_card` 不变。）
- `β = t`：`L1=1` 时 `(2,ℓ,μ)`；否则 `ℓ=0` 时 `(0,μ)`、`ℓ=1` 时 `(3,μ)`。
- `β > t`（顶层）：`eff=μ+ℓ`；`L1>1 ∧ s=s*` 时 `(4,eff)`；`s>s*` 时 `(0,eff+1)`；否则 `(0,eff)`。

`nxt = [μnext = R]` 若 `s ∈ C_r`，否则 0（约定原 proof.md 的 `-1` 编码为 0，
`[·]` 为 1；`C_r = {s > s* : ∃ d<b, (b*s+d)%k = r}`）。

本模块 0 sorry：键定义、`ncKey_U_eq`、`digit_eq_c_iff_nc`、`ncKey_fst`。
充分性 `ncKey_suff` 在 `NCTD_Suff`。
-/

namespace NCTD

open EJC28P12

/-- 对齐层宽 `L1 = ⌈K0/Q1⌉`，以 `(K0 + Q1 - 1)/Q1` 写。仅定义，无假设。 -/
def L1nc (b k : ℕ) : ℕ :=
  let B := Bpart b k
  let K0 := k / B
  let Q1 := b / B
  (K0 + Q1 - 1) / Q1

/-- `L2 = ⌈L1/b⌉`。 -/
def L2nc (b k : ℕ) : ℕ :=
  (L1nc b k + b - 1) / b

/-- `s* = K0 − L2`（Nat 截断减法即 `max 0` 形；设定下 `L2 ≤ K0`）。 -/
def sStar (b k : ℕ) : ℕ :=
  k / Bpart b k - L2nc b k

/-- `s_t = K0 − L1`，t 层的 s 坐标（Lemma A(iii)）。 -/
def sT (b k : ℕ) : ℕ :=
  k / Bpart b k - L1nc b k

/-- 参数 `cnt/kmp` 的 U 约定：`xs.1=0`（U）时计 0（与 `TD.effCnt` 一致）。 -/
def cntOf (xs : ℕ × ℕ × ℕ) : ℕ := if xs.1 = 0 then 0 else xs.2.2

/-- `eff = (cnt + kmp*[β>t]) % M`，`μnext`：`β>t` 时 `eff`，否则 `cnt`。 -/
def effNC (b M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  let t := TD.thresh b k
  let δ : ℕ := if t < β then 1 else 0
  let cnt : ℕ := if xs.1 = 0 then 0 else xs.2.2
  let kmp : ℕ := if xs.1 = 0 then 0 else xs.2.1
  (cnt + kmp * δ) % M

/-- `μnext`：后继后 `β` 侧记录值，`β>t` 时 `eff`，否则 `cnt % M`。 -/
def muNext (b M k β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  if TD.thresh b k < β then effNC b M k β xs
  else cntOf xs % M

/-- `C_r` 判定：`s* < s < K0 ∧ ∃ d<b, (b*s+d)%k = r`（论证用 Prop 形）。
`s < K0` 上界必不可少：无上界时任一能命中的 s 都可平移命中（probe_round10：
24764 例为假），且与 proof.md 的 `C_r = {s>s*}`（s 为 β%K0 的值域）一致；
键内 `s=β%K0 < K0` 恒成立，故 `nxt` 与旧无上界形在键上一致。 -/
def inCr (b k r s : ℕ) : Prop :=
  sStar b k < s ∧ s < k / Bpart b k ∧ ∃ d, d < b ∧ (b * s + d) % k = r

/-- `C_r` 的可判定 Bool 形（`List.any`），键内 `nxt` 用它保证 `if` 可判定。 -/
def succHits (b k r s : ℕ) : Bool :=
  (List.range b).any fun d => decide ((b * s + d) % k = r)

/-- Bool 形与 Prop 形等价。S，`List.any` 展开即有界存在。
无上界 `s < K0` 时不可等价（`succHits` 本就无界，取 `s ≥ K0` 的错位命中即可见）；
调用处只有 `s = β % K0` 形，由 `Nat.mod_lt` 补上界。下方 `inCr_iff_bounded`
是键内实际用的形态。 -/
lemma inCr_iff (b k r s : ℕ) (hsK : s < k / Bpart b k) :
    (sStar b k < s ∧ succHits b k r s = true) ↔ inCr b k r s := by
  simp only [inCr, succHits]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, hsK, ?_⟩
    rw [List.any_eq_true] at h2
    obtain ⟨d, hd, hd2⟩ := h2
    rw [List.mem_range] at hd
    exact ⟨d, hd, of_decide_eq_true hd2⟩
  · rintro ⟨h1, -, d, hd, hd2⟩
    refine ⟨h1, ?_⟩
    rw [List.any_eq_true]
    exact ⟨d, List.mem_range.2 hd, by simp [hd2]⟩

/-- 键内形态：`s = β % K0` 时 `succHits` 判定即 `inCr`（由 `Nat.mod_lt` 补上界）。 -/
lemma inCr_iff_bounded (b k r β : ℕ) (hK0 : 0 < k / Bpart b k) :
    (sStar b k < β % (k / Bpart b k) ∧ succHits b k r (β % (k / Bpart b k)) = true) ↔
      inCr b k r (β % (k / Bpart b k)) :=
  inCr_iff b k r _ (Nat.mod_lt _ hK0)

/-- `acc`：`[β=r ∧ cnt=R]`。 -/
def accNC (R r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ :=
  if β = r ∧ cntOf xs = R then 1 else 0

/-- `v` 的扁平编码：四元组键 `(s, tag*???)` ——为避免嵌套元组计数困难，
键取五元组 `(s, tag, val, acc, nxt)`，其中 `val ∈ Z/M` 紧凑值：

- `β<t`：`tag=0, val=μ`；
- `β=t, L1=1`：`tag=2, val=ℓ*M+μ`（`μ<M`、`ℓ<2` 时可逆）；
- `β=t, L1>1, ℓ=0`：`tag=0, val=μ`；
- `β=t, L1>1, ℓ=1`：`tag=3, val=μ`；
- `β>t, L1>1 ∧ s=s*`：`tag=4, val=eff`；
- `β>t, s>s*`：`tag=0, val=(eff+1)%M`；
- `β>t` 其余：`tag=0, val=eff`。

`nxt = if s∈C_r then [μnext=R] else 0`。 -/
def ncKey (b M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let t := TD.thresh b k
  let K0 := k / Bpart b k
  let s := β % K0
  let cnt : ℕ := cntOf xs
  let kmp : ℕ := if xs.1 = 0 then 0 else xs.2.1
  let eff : ℕ := effNC b M k β xs
  let acc : ℕ := accNC R r β xs
  let nxt : ℕ := if sStar b k < s ∧ succHits b k r s = true then (if muNext b M k β xs = R then 1 else 0) else 0
  if β < t then (s, 0, cnt % M, acc, nxt)
  else if β = t then
    if L1nc b k = 1 then (s, 2, kmp * M + cnt % M, acc, nxt)
    else if kmp = 0 then (s, 0, cnt % M, acc, nxt)
    else (s, 3, cnt % M, acc, nxt)
  else if L1nc b k > 1 ∧ s = sStar b k then (s, 4, eff, acc, nxt)
  else if sStar b k < s then (s, 0, (eff + 1) % M, acc, nxt)
  else (s, 0, eff, acc, nxt)

/-- 【已证辅助】U 与 `(1,0,0)` 同键：两态 `cnt=kmp=μnext=0`，且 `ℓ=0`，故所有分支的 `(tag,val,acc,nxt)` 一致（s 只依赖 β）。S，纯 `simp [ncKey, cntOf, effNC, muNext, accNC]`。 -/
lemma ncKey_U_eq (b M R k r β : ℕ) :
    ncKey b M R k r β (0, 0, 0) = ncKey b M R k r β (1, 0, 0) := by
  simp only [ncKey, cntOf, effNC, muNext, accNC]
  by_cases h1 : β < TD.thresh b k
  · simp [h1]
  · by_cases h2 : β = TD.thresh b k
    · by_cases hL : L1nc b k = 1
      · simp [h1, h2, hL]
      · simp [h1, h2, hL]
    · by_cases h3 : L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k
      · have ht : ¬ β < TD.thresh b k := h1
        have ht2 : β ≠ TD.thresh b k := h2
        have hgt : TD.thresh b k < β := by omega
        simp [ht, ht2, h3, hgt]
      · have ht : ¬ β < TD.thresh b k := h1
        have ht2 : β ≠ TD.thresh b k := h2
        have hgt : TD.thresh b k < β := by omega
        by_cases h4 : sStar b k < β % (k / Bpart b k)
        · simp [ht, ht2, h3, h4, hgt]
        · simp [ht, ht2, h3, h4, hgt]

/-- TD `digit_eq_c_iff` 的无互素版（移植自 Round 4 Scratch19，整段验证后落盘）：
β≠t 时 quotient 首位为 c 当且仅当 t<β。只用 `thresh_bounds_nc`。 -/
lemma digit_eq_c_iff_nc (b k β s e : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k)
    (hβ : β < k) (hs : 0 < s) (he : e < b ^ s) (hne : β ≠ TD.thresh b k) :
    ((β * b ^ s + e) / k / b ^ (s - 1)) % b = b - 1 ↔ TD.thresh b k < β := by
  obtain ⟨ht1, ht2⟩ := thresh_bounds_nc b k hb hkpos
  set u := (β * b ^ s + e) / k with hudef
  have hpow : b ^ s = b ^ (s - 1) * b := by
    conv_lhs => rw [show s = (s - 1) + 1 from by omega]
    rw [pow_succ]
  have hult : u < b ^ s := by
    rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
    have h2 : (β + 1) * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hdiglt : u / b ^ (s - 1) < b := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < b ^ (s - 1)),
      Nat.mul_comm b (b ^ (s - 1)), ← hpow]
    exact hult
  have hdigmod : (u / b ^ (s - 1)) % b = u / b ^ (s - 1) := Nat.mod_eq_of_lt hdiglt
  constructor
  · intro hdig
    rw [hdigmod] at hdig
    by_contra hlt
    push_neg at hlt
    have hβt : β < TD.thresh b k := by omega
    have hge : (b - 1) * b ^ (s - 1) ≤ u := by
      have h := Nat.div_mul_le_self u (b ^ (s - 1))
      rw [hdig] at h
      exact h
    have hlt2 : u < (b - 1) * b ^ (s - 1) := by
      rw [hudef, Nat.div_lt_iff_lt_mul hkpos]
      have h1 : (β + 1) * b ^ s ≤ TD.thresh b k * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : b ^ s = b * b ^ (s - 1) := by rw [hpow, Nat.mul_comm]
      have h2 : TD.thresh b k * b ^ s ≤ k * (b - 1) * b ^ (s - 1) := by
        calc TD.thresh b k * b ^ s = (b * TD.thresh b k) * b ^ (s - 1) := by rw [h4]; ring
          _ ≤ (k * (b - 1)) * b ^ (s - 1) := Nat.mul_le_mul_right _ ht1
          _ = k * (b - 1) * b ^ (s - 1) := by ring
      have h5 : β * b ^ s + e < (β + 1) * b ^ s := by
        have h6 : (β + 1) * b ^ s = β * b ^ s + b ^ s := by ring
        omega
      have hswap : (b - 1) * b ^ (s - 1) * k = k * (b - 1) * b ^ (s - 1) := by ring
      rw [hswap]
      omega
    omega
  · intro hgt
    rw [hdigmod]
    have hge : (b - 1) * b ^ (s - 1) ≤ u := by
      rw [hudef, Nat.le_div_iff_mul_le hkpos]
      have h1 : (TD.thresh b k + 1) * b ^ s ≤ β * b ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (b - 1) * b ^ (s - 1) * k < (TD.thresh b k + 1) * b ^ s := by
        have hP : 0 < b ^ (s - 1) := by positivity
        have h4 : (b - 1) * b ^ (s - 1) * k = (k * (b - 1)) * b ^ (s - 1) := by ring
        have h5 : (TD.thresh b k + 1) * b ^ s = (b * (TD.thresh b k + 1)) * b ^ (s - 1) := by
          rw [hpow]; ring
        rw [h4, h5]
        exact Nat.mul_lt_mul_of_pos_right ht2 hP
      omega
    have hge2 : b - 1 ≤ u / b ^ (s - 1) := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < b ^ (s - 1))]
      exact hge
    omega

/-- 键首分量只依赖 s = β % K0（逐分支 `simp [ncKey, …]`；移植自 Round 4 Scratch19）。 -/
lemma ncKey_fst (b M R k r β : ℕ) (xs : ℕ × ℕ × ℕ) :
    (ncKey b M R k r β xs).1 = β % (k / Bpart b k) := by
  by_cases h1 : β < TD.thresh b k
  · simp [ncKey, h1]
  · by_cases h2 : β = TD.thresh b k
    · by_cases hL : L1nc b k = 1
      · simp [ncKey, h1, h2, hL]
      · by_cases hk : (if xs.1 = 0 then 0 else xs.2.1) = 0
        · simp [ncKey, h1, h2, hL, hk]
        · simp [ncKey, h1, h2, hL, hk]
    · by_cases h3 : L1nc b k > 1 ∧ β % (k / Bpart b k) = sStar b k
      · simp [ncKey, h1, h2, h3]
      · by_cases h4 : sStar b k < β % (k / Bpart b k)
        · simp [ncKey, h1, h2, h3, h4]
        · simp [ncKey, h1, h2, h3, h4]

end NCTD
