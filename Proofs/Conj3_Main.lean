import Proofs.Conj3_Tour
import Proofs.Leaper_ListCycle
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Conjecture 3 存在性：sweep 拼接与 `exists_tour_conj3`（Conj3_Main）

一次 sweep 依次走 2k 段：
`L(1)`、`R(2k)`、`L(2k-1)`、`R(2k+2)`、…、`L(3)`、`R(4k-2)`，
第 m 段（m<2k）的源位为 `(i0 + segOff m) % d`，偏移量是 `r`、`3r` 或 `d-r` 之一（闭式）。
第 s 次 sweep 的起点 `i0 = (s * netN) % d`，`netN ≡ (-1)^{k+1} r`，与 d 互素，
所以 d 次 sweep 让每段的源位恰好各取一遍（`image_affine`）。
tour 顶点表 = 全部 `2k·d` 块的拼接，其中每次 sweep 的 `R(2k)` 段丢首点（与 `L(1)` 末点重合）。
长度 `4kb-d = n` 由段长总和得到，满射由 `bkPath_cover_k` 得到，二者给出 nodup，
再经 `isTour_of_listCycle` 收口。
-/

namespace Leaper

variable {a b : ℕ}

/-! ## 1. R 段首点（对一切 `1 ≤ 4k-t ≤ 2k`） -/

theorem conj3RSeg_head' (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k) (hp : p < P.d) :
    (conj3RSeg P t p).head? = some (dStart P t + p) := by
  have hhead := (bkPath_head_last P P.hk1 (le_refl _) ht1 ht2k
    (show P.d - 1 - p < P.d by omega)).1
  have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
  have hb2k : b = 2 * P.k * P.d + P.r := P.hb2k
  have ha2k : a = (2 * P.k - 1) * P.d + P.r := P.ha2k
  have hkd : P.k * P.d < b := P.hb_gt (le_refl _) P.hk1
  have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by have := P.hk1; omega)
  have hd : 0 < P.d := P.hdpos
  have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
  have e2 : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := by
    have e3 : 2 * P.k = (2 * P.k - 1) + 1 := by have := P.hk1; omega
    conv_lhs => rw [e3]
    ring
  have key : P.n = (2 * P.k * a + (4 * P.k - t - 1) * P.d + (P.d - 1 - p)) +
      (2 * P.k * a + (t - 1) * P.d + p) + 1 := by
    have e3 : (4 * P.k - t - 1) * P.d + (t - 1) * P.d = (4 * P.k - 2) * P.d := by
      have h1 : (4 * P.k - t - 1) + (t - 1) = 4 * P.k - 2 := by omega
      calc (4 * P.k - t - 1) * P.d + (t - 1) * P.d
          = ((4 * P.k - t - 1) + (t - 1)) * P.d := by ring
        _ = (4 * P.k - 2) * P.d := by rw [h1]
    have e4 : (4 * P.k - 2) * P.d + 2 * P.d = 2 * (2 * P.k * P.d) := by
      have h1 : 4 * P.k - 2 + 2 = 2 * (2 * P.k) := by have := P.hk1; omega
      calc (4 * P.k - 2) * P.d + 2 * P.d = (4 * P.k - 2 + 2) * P.d := by ring
        _ = 2 * (2 * P.k) * P.d := by rw [h1]
        _ = 2 * (2 * P.k * P.d) := by ring
    have e5 : 2 * P.k * b = 2 * P.k * a + 2 * P.k * P.d := by
      have hbe : b = a + P.d := P.hb_eq
      calc 2 * P.k * b = 2 * P.k * (a + P.d) := by rw [← hbe]
        _ = 2 * P.k * a + 2 * P.k * P.d := by ring
    have ep : (P.d - 1 - p) + p + 1 = P.d := by omega
    omega
  unfold conj3RSeg
  rw [List.head?_map, hhead]
  simp only [Option.map_some]
  congr 1
  unfold dStart
  omega

/-! ## 2. sweep 的段清单（闭式位偏移） -/

/-- 组 s 的 R 段位偏移：k 奇且 `2s ≥ k+1` 时 `3r`，否则 `r`。 -/
def rOff (P : Conj3Params a b) (s : ℕ) : ℕ :=
  if P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * s then 3 * P.r else P.r

/-- 组 s 的 L 段位偏移：k 奇或 `2s < k` 时 `r`，否则 `d-r`。 -/
def lOff (P : Conj3Params a b) (s : ℕ) : ℕ :=
  if P.k % 2 = 1 ∨ 2 * s < P.k then P.r else P.d - P.r

/-- 每次 sweep 的净位移代表元：k 奇时 `r`，k 偶时 `d-r`。 -/
def netN (P : Conj3Params a b) : ℕ :=
  if P.k % 2 = 1 then P.r else P.d - P.r

/-- 第 s 次 sweep 的起点位。 -/
def i0Of (P : Conj3Params a b) (s : ℕ) : ℕ := (s * netN P) % P.d

/-- 第 m 段的段型（源位 p）：`m=0` 为 `L(1)`，m 奇为 `R(2k+m-1)`，m 偶正为 `L(2k+1-m)`。 -/
def segType (P : Conj3Params a b) (m p : ℕ) : List ℕ :=
  if m = 0 then conj3LSeg P 1 p
  else if m % 2 = 1 then conj3RSeg P (2 * P.k + (m - 1)) p
  else conj3LSeg P (2 * P.k + 1 - m) p

/-- 第 m 段相对 sweep 起点的位偏移。 -/
def segOff (P : Conj3Params a b) (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m % 2 = 1 then rOff P ((m - 1) / 2)
  else lOff P ((m - 2) / 2)

/-- 起点 i0 的 sweep 的第 m 段。 -/
def segOf (P : Conj3Params a b) (i0 m : ℕ) : List ℕ :=
  segType P m ((i0 + segOff P m) % P.d)

/-- 第 s 次 sweep 的第 m 块：第 1 块（`R(2k)`）丢首点。 -/
def blk (P : Conj3Params a b) (s m : ℕ) : List ℕ :=
  if m = 1 then (segOf P (i0Of P s) m).tail else segOf P (i0Of P s) m

/-- 全局第 g 块。 -/
def blockOf (P : Conj3Params a b) (g : ℕ) : List ℕ :=
  blk P (g / (2 * P.k)) (g % (2 * P.k))

/-- tour 顶点表。 -/
def tourList (P : Conj3Params a b) : List ℕ :=
  (List.range (2 * P.k * P.d)).flatMap (blockOf P)

theorem segOf_zero (P : Conj3Params a b) (i0 : ℕ) :
    segOf P i0 0 = conj3LSeg P 1 (i0 % P.d) := by
  unfold segOf segType segOff
  simp

theorem segOf_odd (P : Conj3Params a b) (i0 s : ℕ) :
    segOf P i0 (2 * s + 1) = conj3RSeg P (2 * P.k + 2 * s) ((i0 + rOff P s) % P.d) := by
  unfold segOf segType segOff
  have c1 : ¬ (2 * s + 1 = 0) := by omega
  have c2 : (2 * s + 1) % 2 = 1 := by omega
  have h1 : 2 * s + 1 - 1 = 2 * s := by omega
  have h2 : (2 * s + 1 - 1) / 2 = s := by omega
  rw [if_neg c1, if_pos c2, h2, h1]
  simp only [if_neg c1, if_pos c2]

theorem segOf_even (P : Conj3Params a b) (i0 s : ℕ) :
    segOf P i0 (2 * s + 2) = conj3LSeg P (2 * P.k - 1 - 2 * s) ((i0 + lOff P s) % P.d) := by
  unfold segOf segType segOff
  have c1 : ¬ (2 * s + 2 = 0) := by omega
  have c2 : ¬ ((2 * s + 2) % 2 = 1) := by omega
  have h1 : 2 * P.k + 1 - (2 * s + 2) = 2 * P.k - 1 - 2 * s := by omega
  have h2 : (2 * s + 2 - 2) / 2 = s := by omega
  rw [if_neg c1, if_neg c2, h1, h2]
  simp only [if_neg c1, if_neg c2]

/-- m<2k 的三分：0、奇、偶正。 -/
theorem m_cases {k m : ℕ} (hm : m < 2 * k) :
    m = 0 ∨ (∃ s, m = 2 * s + 1 ∧ s < k) ∨ (∃ s, m = 2 * s + 2 ∧ s + 2 ≤ k) := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  · by_cases hodd : m % 2 = 1
    · exact Or.inr (Or.inl ⟨m / 2, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨(m - 2) / 2, by omega, by omega⟩)

/-! ## 3. 模算术小工具 -/

theorem mod_eq_shift {d i0 c c' : ℕ} (h : c % d = c' % d) :
    (i0 + c) % d = (i0 + c') % d := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

theorem mod_eq_add_d {d x y : ℕ} (h : x = y + d) : x % d = y % d := by
  rw [h, Nat.add_mod_right]

theorem mod_eq_add_d' {d x y : ℕ} (h : y = x + d) : x % d = y % d :=
  (mod_eq_add_d h).symm

theorem mod_eq_of_eq' {d x y : ℕ} (h : x = y) : x % d = y % d := by rw [h]

theorem add_d_sub_r (P : Conj3Params a b) (p : ℕ) :
    p + P.d - P.r = p + (P.d - P.r) := by
  have := P.hr; omega

/-! ## 4. 段的基本性质（m<2k） -/

theorem twoKb_le_n (P : Conj3Params a b) : 2 * P.k * b ≤ P.n := by
  have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
  have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
  have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by have := P.hk1; omega)
  have hbe : b = a + P.d := P.hb_eq
  have ha : (2 * P.k - 1) * P.d ≤ a := P.ha_ge (le_refl _) P.hk1
  have hd1 : P.d ≤ (2 * P.k - 1) * P.d := by
    conv_lhs => rw [← Nat.one_mul P.d]
    exact Nat.mul_le_mul_right P.d (by have := P.hk1; omega)
  omega

theorem segOf_chain (P : Conj3Params a b) (i0 : ℕ) {m : ℕ} (hm : m < 2 * P.k) :
    (segOf P i0 m).IsChain (valRel2 a b) := by
  have hd := P.hdpos
  rcases m_cases hm with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  · rw [segOf_zero]
    exact conj3LSeg_chain P (le_refl _) (by have := P.hk1; omega) (Nat.mod_lt _ hd)
  · rw [segOf_odd]
    exact conj3RSeg_chain P (by omega) (by omega) (Nat.mod_lt _ hd)
  · rw [segOf_even]
    exact conj3LSeg_chain P (by omega) (by omega) (Nat.mod_lt _ hd)

theorem segOf_ne (P : Conj3Params a b) (i0 : ℕ) {m : ℕ} (hm : m < 2 * P.k) :
    segOf P i0 m ≠ [] := by
  rcases m_cases hm with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  · rw [segOf_zero]
    exact conj3LSeg_ne P (le_refl _) (by have := P.hk1; omega)
  · rw [segOf_odd]
    exact conj3RSeg_ne P (by omega) (by omega)
  · rw [segOf_even]
    exact conj3LSeg_ne P (by omega) (by omega)

theorem segOf_lt (P : Conj3Params a b) (i0 : ℕ) {m : ℕ} (hm : m < 2 * P.k) :
    ∀ x ∈ segOf P i0 m, x < P.n := by
  have hd := P.hdpos
  have h2 := twoKb_le_n P
  intro x hx
  rcases m_cases hm with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  · rw [segOf_zero] at hx
    have := conj3LSeg_mem_lt P (le_refl _) (by have := P.hk1; omega) (Nat.mod_lt _ hd) hx
    omega
  · rw [segOf_odd] at hx
    exact conj3RSeg_mem P (by omega) (by omega) (Nat.mod_lt _ hd) hx
  · rw [segOf_even] at hx
    have := conj3LSeg_mem_lt P (by omega) (by omega) (Nat.mod_lt _ hd) hx
    omega

/-- `R(2k)` 段（第 1 段）长度至少 2。 -/
theorem segOf_one_length (P : Conj3Params a b) (i0 : ℕ) :
    2 ≤ (segOf P i0 1).length := by
  have hd := P.hdpos
  have h := segOf_odd P i0 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
  have hk1 := P.hk1
  have c1 : ¬ (4 * P.k - 2 * P.k ≤ P.k) := by omega
  rw [h, conj3RSeg_length P (t := 2 * P.k) (p := (i0 + rOff P 0) % P.d) (by omega) (by omega)
    (Nat.mod_lt _ hd), if_neg c1]
  unfold descentLen
  omega

/-! ## 5. 列表小工具 -/

theorem getLast?_tail_of_two {l : List ℕ} (h : 2 ≤ l.length) :
    l.tail.getLast? = l.getLast? := by
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at h
  · simp at h
  · simp [List.getLast?_cons_cons]

theorem chain_head_tail {R : ℕ → ℕ → Prop} {l : List ℕ} (hc : l.IsChain R) {h : ℕ}
    (hh : l.head? = some h) : ∀ y ∈ l.tail.head?, R h y := by
  intro y hy
  rcases l with _ | ⟨x, _ | ⟨z, zs⟩⟩
  · simp at hh
  · simp at hy
  · simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hh; subst hy
    exact (List.isChain_cons_cons.mp hc).1

theorem mem_tail_of_ne_head {l : List ℕ} {v h : ℕ} (hv : v ∈ l) (hh : l.head? = some h)
    (hne : v ≠ h) : v ∈ l.tail := by
  rcases l with _ | ⟨x, xs⟩
  · simp at hv
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.mem_cons] at hv
    rcases hv with hv | hv
    · exact absurd hv hne
    · exact hv

theorem val_of_mem_getLast? {l : List ℕ} {v x : ℕ} (hl : l.getLast? = some v)
    (hx : x ∈ l.getLast?) : x = v := by
  rw [hl, Option.mem_def, Option.some.injEq] at hx
  exact hx.symm

theorem val_of_mem_head? {l : List ℕ} {v x : ℕ} (hl : l.head? = some v)
    (hx : x ∈ l.head?) : x = v := by
  rw [hl, Option.mem_def, Option.some.injEq] at hx
  exact hx.symm

/-! ## 6. 段间接缝（四类） -/

/-- (i) `L(1)` 末点 = `R(2k)` 首点；块级接缝是 `R(2k)` 的第一条边。 -/
theorem junction_zero (P : Conj3Params a b) (i0 : ℕ) :
    ∀ x ∈ (segOf P i0 0).getLast?, ∀ y ∈ (segOf P i0 1).tail.head?, valRel2 a b x y := by
  have hd := P.hdpos
  have hk1 := P.hk1
  intro x hx y hy
  have hR : segOf P i0 1 = conj3RSeg P (2 * P.k) ((i0 + P.r) % P.d) := by
    have h := segOf_odd P i0 0
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
    rw [h]
    have c1 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * 0) := by omega
    unfold rOff
    rw [if_neg c1]
  have hlast := lSeg_last P (j := 1) (p := i0 % P.d) (le_refl _) (by omega) (Nat.mod_lt _ hd)
  rw [if_pos hk1, Nat.mod_add_mod] at hlast
  rw [segOf_zero] at hx
  have hxv := val_of_mem_getLast? hlast hx
  have hhead := conj3RSeg_head' P (t := 2 * P.k) (p := (i0 + P.r) % P.d)
    (by omega) (by omega) (Nat.mod_lt _ hd)
  have hchain : (segOf P i0 1).IsChain (valRel2 a b) := segOf_chain P i0 (by omega)
  rw [hR] at hy hchain
  have key : x = dStart P (2 * P.k) + (i0 + P.r) % P.d := by
    rw [hxv]; unfold dStart; rfl
  rw [key]
  exact chain_head_tail hchain hhead y hy

/-- (ii) `R(2k+2s)` 末点经 pencil `P⁻¹` 到 `L(2k-1-2s)` 首点（`s+2 ≤ k`）。 -/
theorem junction_odd (P : Conj3Params a b) (i0 : ℕ) {s : ℕ} (hs : s + 2 ≤ P.k) :
    ∀ x ∈ (segOf P i0 (2 * s + 1)).getLast?, ∀ y ∈ (segOf P i0 (2 * s + 2)).head?,
      valRel2 a b x y := by
  have hd := P.hdpos
  have hr := P.hr
  intro x hx y hy
  rw [segOf_odd] at hx
  rw [segOf_even] at hy
  set p := (i0 + rOff P s) % P.d with hp
  set lp := (i0 + lOff P s) % P.d with hlp
  have hlast := rSeg_last P (t := 2 * P.k + 2 * s) (p := p) (by omega) (by omega)
    (Nat.mod_lt _ hd)
  have hhead := (conj3LSeg_head_last P (j := 2 * P.k - 1 - 2 * s) (p := lp) (by omega)
    (by omega) (Nat.mod_lt _ hd)).1
  have hxv := val_of_mem_getLast? hlast hx
  have hyv := val_of_mem_head? hhead hy
  have hpen := pencil_diff P (j := 2 * P.k - 1 - 2 * s) (i := lp) (by omega) (by omega)
    (Nat.mod_lt _ hd)
  -- 末点位 = (lp + r) % d
  have hpos : (if 4 * P.k - (2 * P.k + 2 * s) ≤ P.k then (p + P.d - P.r) % P.d
      else (p + P.r) % P.d) = (lp + P.r) % P.d := by
    rw [hp, hlp]
    unfold rOff lOff
    by_cases hks : P.k ≤ 2 * s
    · have c1 : 4 * P.k - (2 * P.k + 2 * s) ≤ P.k := by omega
      rw [if_pos c1, add_d_sub_r]
      by_cases hk : P.k % 2 = 1
      · have c2 : P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * s := ⟨hk, by omega⟩
        have c3 : P.k % 2 = 1 ∨ 2 * s < P.k := Or.inl hk
        rw [if_pos c2, if_pos c3]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
        exact mod_eq_shift (mod_eq_add_d (by omega))
      · have c2 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * s) := fun h => hk h.1
        have c3 : ¬ (P.k % 2 = 1 ∨ 2 * s < P.k) := by omega
        rw [if_neg c2, if_neg c3]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
        exact mod_eq_shift (mod_eq_of_eq' (by omega))
    · have c1 : ¬ (4 * P.k - (2 * P.k + 2 * s) ≤ P.k) := by omega
      have c2 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * s) := by omega
      have c3 : P.k % 2 = 1 ∨ 2 * s < P.k := Or.inr (by omega)
      rw [if_neg c1, if_neg c2, if_pos c3]
  have hblk : 6 * P.k - 2 - (2 * P.k + 2 * s) = 2 * P.k - 1 - 2 * s + 2 * P.k - 1 := by omega
  rw [hxv, hyv, hpos]
  have hxe : 2 * P.k * a + (6 * P.k - 2 - (2 * P.k + 2 * s)) * P.d + (lp + P.r) % P.d =
      dStart P (2 * P.k - 1 - 2 * s + 2 * P.k) + (lp + P.r) % P.d := by
    unfold dStart; rw [hblk]
  rw [hxe]
  exact valRel2_symm hpen

/-- (iii) `L(2k-1-2s)` 末点经 pencil `P` 到 `R(2k+2s+2)` 首点（`s+2 ≤ k`）。 -/
theorem junction_even (P : Conj3Params a b) (i0 : ℕ) {s : ℕ} (hs : s + 2 ≤ P.k) :
    ∀ x ∈ (segOf P i0 (2 * s + 2)).getLast?, ∀ y ∈ (segOf P i0 (2 * s + 2 + 1)).head?,
      valRel2 a b x y := by
  have hd := P.hdpos
  have hr := P.hr
  intro x hx y hy
  rw [segOf_even] at hx
  have h3 : 2 * s + 2 + 1 = 2 * (s + 1) + 1 := by ring
  rw [h3, segOf_odd] at hy
  set lp := (i0 + lOff P s) % P.d with hlp
  set rp := (i0 + rOff P (s + 1)) % P.d with hrp
  have hlast := lSeg_last P (j := 2 * P.k - 1 - 2 * s) (p := lp) (by omega) (by omega)
    (Nat.mod_lt _ hd)
  have hhead := conj3RSeg_head' P (t := 2 * P.k + 2 * (s + 1)) (p := rp) (by omega) (by omega)
    (Nat.mod_lt _ hd)
  have hxv := val_of_mem_getLast? hlast hx
  have hyv := val_of_mem_head? hhead hy
  set q := (if 2 * P.k - 1 - 2 * s ≤ P.k then (lp + P.r) % P.d else (lp + P.d - P.r) % P.d)
    with hq
  have hqlt : q < P.d := by
    rw [hq]; split
    · exact Nat.mod_lt _ hd
    · exact Nat.mod_lt _ hd
  have hpen := pencil_diff P (j := 2 * s + 2) (i := q) (by omega) (by omega) hqlt
  have hpos : rp = (q + P.r) % P.d := by
    rw [hrp, hq, hlp]
    unfold rOff lOff
    by_cases hj : 2 * P.k - 1 - 2 * s ≤ P.k
    · rw [if_pos hj]
      by_cases hk : P.k % 2 = 1
      · have c2 : P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * (s + 1) := ⟨hk, by omega⟩
        have c3 : P.k % 2 = 1 ∨ 2 * s < P.k := Or.inl hk
        rw [if_pos c2, if_pos c3]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
        exact mod_eq_shift (mod_eq_of_eq' (by omega))
      · have c2 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * (s + 1)) := fun h => hk h.1
        have c3 : ¬ (P.k % 2 = 1 ∨ 2 * s < P.k) := by omega
        rw [if_neg c2, if_neg c3]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
        exact mod_eq_shift (mod_eq_add_d' (by omega))
    · have c2 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * (s + 1)) := by omega
      have c3 : P.k % 2 = 1 ∨ 2 * s < P.k := Or.inr (by omega)
      rw [if_neg hj, add_d_sub_r, if_neg c2, if_pos c3]
      simp only [Nat.mod_add_mod, Nat.add_assoc]
      exact mod_eq_shift (mod_eq_add_d' (by omega))
  rw [hxv, hyv, hpos]
  have hxe : 2 * P.k * a + (2 * P.k - (2 * P.k - 1 - 2 * s)) * P.d + q =
      dStart P (2 * s + 2) + q := by
    unfold dStart
    have : 2 * P.k - (2 * P.k - 1 - 2 * s) = 2 * s + 2 - 1 := by omega
    rw [this]
  have hye : dStart P (2 * P.k + 2 * (s + 1)) = dStart P (2 * s + 2 + 2 * P.k) := by
    congr 1; ring
  rw [hxe, hye]
  exact hpen

/-- (iv) 末段 `R(4k-2)` 末点经 pencil `P⁻¹` 到下一次 sweep 的 `L(1)` 首点。 -/
theorem junction_wrap (P : Conj3Params a b) (i0 : ℕ) :
    ∀ x ∈ (segOf P i0 (2 * P.k - 1)).getLast?,
      ∀ y ∈ (segOf P ((i0 + netN P) % P.d) 0).head?, valRel2 a b x y := by
  have hd := P.hdpos
  have hr := P.hr
  have hk1 := P.hk1
  intro x hx y hy
  have hm : 2 * P.k - 1 = 2 * (P.k - 1) + 1 := by omega
  rw [hm, segOf_odd] at hx
  rw [segOf_zero, Nat.mod_mod] at hy
  set rp := (i0 + rOff P (P.k - 1)) % P.d with hrp
  set i1 := (i0 + netN P) % P.d with hi1
  have hlast := rSeg_last P (t := 2 * P.k + 2 * (P.k - 1)) (p := rp) (by omega) (by omega)
    (Nat.mod_lt _ hd)
  have hhead := (conj3LSeg_head_last P (j := 1) (p := i1) (le_refl _) (by omega)
    (Nat.mod_lt _ hd)).1
  have hxv := val_of_mem_getLast? hlast hx
  have hyv := val_of_mem_head? hhead hy
  have hpen := pencil_diff P (j := 1) (i := i1) (le_refl _) (by omega) (Nat.mod_lt _ hd)
  have hpos : (if 4 * P.k - (2 * P.k + 2 * (P.k - 1)) ≤ P.k then (rp + P.d - P.r) % P.d
      else (rp + P.r) % P.d) = (i1 + P.r) % P.d := by
    rw [hrp, hi1]
    unfold rOff netN
    by_cases hk2 : 2 ≤ P.k
    · have c1 : 4 * P.k - (2 * P.k + 2 * (P.k - 1)) ≤ P.k := by omega
      rw [if_pos c1, add_d_sub_r]
      by_cases hk : P.k % 2 = 1
      · have c2 : P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * (P.k - 1) := ⟨hk, by omega⟩
        rw [if_pos c2, if_pos hk]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
        exact mod_eq_shift (mod_eq_add_d (by omega))
      · have c2 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * (P.k - 1)) := fun h => hk h.1
        rw [if_neg c2, if_neg hk]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
        exact mod_eq_shift (mod_eq_of_eq' (by omega))
    · have c1 : ¬ (4 * P.k - (2 * P.k + 2 * (P.k - 1)) ≤ P.k) := by omega
      have c2 : ¬ (P.k % 2 = 1 ∧ P.k + 1 ≤ 2 * (P.k - 1)) := by omega
      have c3 : P.k % 2 = 1 := by omega
      rw [if_neg c1, if_neg c2, if_pos c3]
  rw [hxv, hyv, hpos]
  have hxe : 2 * P.k * a + (6 * P.k - 2 - (2 * P.k + 2 * (P.k - 1))) * P.d + (i1 + P.r) % P.d =
      dStart P (1 + 2 * P.k) + (i1 + P.r) % P.d := by
    unfold dStart
    have : 6 * P.k - 2 - (2 * P.k + 2 * (P.k - 1)) = 1 + 2 * P.k - 1 := by omega
    rw [this]
  rw [hxe]
  exact valRel2_symm hpen

/-! ## 7. 块级性质与 tour 的链性质 -/

theorem two_k_pos (P : Conj3Params a b) : 0 < 2 * P.k := by have := P.hk1; omega

theorem blockOf_eq (P : Conj3Params a b) {s m : ℕ} (hm : m < 2 * P.k) :
    blockOf P (m + 2 * P.k * s) = blk P s m := by
  unfold blockOf
  have hK := two_k_pos P
  rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hm, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

theorem blk_of_ne_one (P : Conj3Params a b) {s m : ℕ} (h : m ≠ 1) :
    blk P s m = segOf P (i0Of P s) m := by
  unfold blk; rw [if_neg h]

theorem blk_one (P : Conj3Params a b) (s : ℕ) :
    blk P s 1 = (segOf P (i0Of P s) 1).tail := by
  unfold blk; rw [if_pos rfl]

theorem blk_chain (P : Conj3Params a b) (s : ℕ) {m : ℕ} (hm : m < 2 * P.k) :
    (blk P s m).IsChain (valRel2 a b) := by
  by_cases h1 : m = 1
  · subst h1; rw [blk_one]; exact (segOf_chain P _ hm).tail
  · rw [blk_of_ne_one P h1]; exact segOf_chain P _ hm

theorem blk_ne (P : Conj3Params a b) (s : ℕ) {m : ℕ} (hm : m < 2 * P.k) :
    blk P s m ≠ [] := by
  by_cases h1 : m = 1
  · subst h1; rw [blk_one]
    intro h
    have hl := congrArg List.length h
    rw [List.length_tail, List.length_nil] at hl
    have := segOf_one_length P (i0Of P s)
    omega
  · rw [blk_of_ne_one P h1]; exact segOf_ne P _ hm

theorem blk_getLast (P : Conj3Params a b) (s : ℕ) (m : ℕ) :
    (blk P s m).getLast? = (segOf P (i0Of P s) m).getLast? := by
  by_cases h1 : m = 1
  · subst h1; rw [blk_one]; exact getLast?_tail_of_two (segOf_one_length P _)
  · rw [blk_of_ne_one P h1]

theorem blk_lt (P : Conj3Params a b) (s : ℕ) {m : ℕ} (hm : m < 2 * P.k) :
    ∀ x ∈ blk P s m, x < P.n := by
  intro x hx
  by_cases h1 : m = 1
  · subst h1; rw [blk_one] at hx; exact segOf_lt P _ hm x (List.mem_of_mem_tail hx)
  · rw [blk_of_ne_one P h1] at hx; exact segOf_lt P _ hm x hx

theorem i0Of_succ (P : Conj3Params a b) (s : ℕ) :
    i0Of P (s + 1) = (i0Of P s + netN P) % P.d := by
  unfold i0Of
  rw [Nat.mod_add_mod, Nat.succ_mul]

theorem i0Of_lt (P : Conj3Params a b) (s : ℕ) : i0Of P s < P.d :=
  Nat.mod_lt _ P.hdpos

/-- 同一次 sweep 内相邻两块的接缝。 -/
theorem junction_within (P : Conj3Params a b) (s : ℕ) {m : ℕ} (hm : m + 1 < 2 * P.k) :
    ∀ x ∈ (blk P s m).getLast?, ∀ y ∈ (blk P s (m + 1)).head?, valRel2 a b x y := by
  rw [blk_getLast]
  rcases m_cases (show m < 2 * P.k by omega) with rfl | ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · rw [Nat.zero_add, blk_one]
    exact junction_zero P _
  · rw [blk_of_ne_one P (by omega), show 2 * u + 1 + 1 = 2 * u + 2 by ring]
    exact junction_odd P _ (by omega)
  · rw [blk_of_ne_one P (by omega)]
    exact junction_even P _ (by omega)

/-- 第 s 次 sweep 末块到第 s+1 次 sweep 首块的接缝。 -/
theorem junction_next (P : Conj3Params a b) (s : ℕ) :
    ∀ x ∈ (blk P s (2 * P.k - 1)).getLast?, ∀ y ∈ (blk P (s + 1) 0).head?,
      valRel2 a b x y := by
  rw [blk_getLast, blk_of_ne_one P (by omega), i0Of_succ]
  exact junction_wrap P _

theorem tourList_chain (P : Conj3Params a b) : (tourList P).IsChain (valRel2 a b) := by
  have hK := two_k_pos P
  unfold tourList
  rw [List.flatMap_def, List.isChain_flatten]
  · refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_map] at hl
      obtain ⟨g, _, rfl⟩ := hl
      exact blk_chain P _ (Nat.mod_lt _ hK)
    · rw [List.isChain_map, List.isChain_range]
      intro g hg
      have hdec : g = g % (2 * P.k) + 2 * P.k * (g / (2 * P.k)) :=
        (Nat.mod_add_div g (2 * P.k)).symm
      have hmlt : g % (2 * P.k) < 2 * P.k := Nat.mod_lt _ hK
      show ∀ x ∈ (blk P (g / (2 * P.k)) (g % (2 * P.k))).getLast?,
        ∀ y ∈ (blockOf P (g + 1)).head?, valRel2 a b x y
      by_cases hlast : g % (2 * P.k) + 1 < 2 * P.k
      · have h1 : g + 1 = (g % (2 * P.k) + 1) + 2 * P.k * (g / (2 * P.k)) := by omega
        rw [h1, blockOf_eq P hlast]
        exact junction_within P _ hlast
      · have hm : g % (2 * P.k) = 2 * P.k - 1 := by omega
        have h1 : g + 1 = 0 + 2 * P.k * (g / (2 * P.k) + 1) := by
          rw [Nat.mul_succ]; omega
        rw [h1, blockOf_eq P hK, hm]
        exact junction_next P _
  · intro h
    rw [List.mem_map] at h
    obtain ⟨g, _, hg⟩ := h
    exact blk_ne P _ (Nat.mod_lt _ hK) hg

theorem tourList_lt (P : Conj3Params a b) : ∀ v ∈ tourList P, v < P.n := by
  intro v hv
  unfold tourList at hv
  rw [List.mem_flatMap] at hv
  obtain ⟨g, _, hg⟩ := hv
  exact blk_lt P _ (Nat.mod_lt _ (two_k_pos P)) v hg

/-! ## 8. 求和工具 -/

theorem list_sum_range (F : ℕ → ℕ) (N : ℕ) :
    ((List.range N).map F).sum = ∑ i ∈ Finset.range N, F i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_range_mul_split (F : ℕ → ℕ) (K D : ℕ) :
    ∑ g ∈ Finset.range (K * D), F g = ∑ s ∈ Finset.range D, ∑ m ∈ Finset.range K, F (m + K * s) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.add_comm]

theorem sum_range_two_mul (F : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ Finset.range (2 * K), F i = ∑ u ∈ Finset.range K, (F (2 * u) + F (2 * u + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- 与 d 互素的仿射映射 `s ↦ (s*u + c) % d` 在 `range d` 上单射。 -/
theorem affine_injOn {d u : ℕ} (hu : Nat.Coprime u d) (c : ℕ) :
    Set.InjOn (fun s => (s * u + c) % d) (Finset.range d : Set ℕ) := by
  intro s1 hs1 s2 hs2 h
  simp only [Finset.coe_range, Set.mem_Iio] at hs1 hs2
  have h1 : s1 * u + c ≡ s2 * u + c [MOD d] := h
  have h2 : s1 * u ≡ s2 * u [MOD d] := Nat.ModEq.add_right_cancel' c h1
  have h3 : s1 ≡ s2 [MOD d] := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hu) h2
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h3

theorem image_affine {d u : ℕ} (hd : 0 < d) (hu : Nat.Coprime u d) (c : ℕ) :
    (Finset.range d).image (fun s => (s * u + c) % d) = Finset.range d := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨s, _, rfl⟩ := hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  · rw [Finset.card_image_of_injOn (affine_injOn hu c)]

theorem sum_affine {d u : ℕ} (hd : 0 < d) (hu : Nat.Coprime u d) (c : ℕ) (F : ℕ → ℕ) :
    ∑ s ∈ Finset.range d, F ((s * u + c) % d) = ∑ p ∈ Finset.range d, F p := by
  conv_rhs => rw [← image_affine hd hu c]
  rw [Finset.sum_image (affine_injOn hu c)]

theorem netN_coprime (P : Conj3Params a b) : Nat.Coprime (netN P) P.d := by
  unfold netN
  split
  · exact P.hcop
  · exact (Nat.coprime_self_sub_left P.hr.le).mpr P.hcop

theorem exists_sweep (P : Conj3Params a b) (c : ℕ) {p : ℕ} (hp : p < P.d) :
    ∃ s, s < P.d ∧ (i0Of P s + c) % P.d = p := by
  have h := image_affine P.hdpos (netN_coprime P) c
  have hmem : p ∈ (Finset.range P.d).image (fun s => (s * netN P + c) % P.d) := by
    rw [h]; exact Finset.mem_range.mpr hp
  rw [Finset.mem_image] at hmem
  obtain ⟨s, hs, hsp⟩ := hmem
  refine ⟨s, Finset.mem_range.mp hs, ?_⟩
  unfold i0Of
  rw [Nat.mod_add_mod]
  exact hsp

/-! ## 9. 长度 `|tourList| = n` -/

theorem segType_zero' (P : Conj3Params a b) (p : ℕ) : segType P 0 p = conj3LSeg P 1 p := by
  unfold segType; rw [if_pos rfl]

theorem segType_odd' (P : Conj3Params a b) (u p : ℕ) :
    segType P (2 * u + 1) p = conj3RSeg P (2 * P.k + 2 * u) p := by
  unfold segType
  have c1 : ¬ (2 * u + 1 = 0) := by omega
  have c2 : (2 * u + 1) % 2 = 1 := by omega
  have h1 : 2 * u + 1 - 1 = 2 * u := by omega
  rw [if_neg c1, if_pos c2, h1]

theorem segType_even' (P : Conj3Params a b) (u p : ℕ) :
    segType P (2 * u + 2) p = conj3LSeg P (2 * P.k - 1 - 2 * u) p := by
  unfold segType
  have c1 : ¬ (2 * u + 2 = 0) := by omega
  have c2 : ¬ ((2 * u + 2) % 2 = 1) := by omega
  have h1 : 2 * P.k + 1 - (2 * u + 2) = 2 * P.k - 1 - 2 * u := by omega
  rw [if_neg c1, if_neg c2, h1]

theorem seg_sum_s (P : Conj3Params a b) (m : ℕ) :
    ∑ s ∈ Finset.range P.d, (segOf P (i0Of P s) m).length =
      ∑ p ∈ Finset.range P.d, (segType P m p).length := by
  rw [← sum_affine P.hdpos (netN_coprime P) (segOff P m) (fun p => (segType P m p).length)]
  apply Finset.sum_congr rfl
  intro s _
  unfold segOf i0Of
  rw [Nat.mod_add_mod]

theorem blk_sum (P : Conj3Params a b) (s : ℕ) :
    ∑ m ∈ Finset.range (2 * P.k), (blk P s m).length + 1 =
      ∑ m ∈ Finset.range (2 * P.k), (segOf P (i0Of P s) m).length := by
  have hpt : ∀ m ∈ Finset.range (2 * P.k),
      (blk P s m).length + (if m = 1 then 1 else 0) = (segOf P (i0Of P s) m).length := by
    intro m _
    by_cases h1 : m = 1
    · subst h1
      rw [blk_one, if_pos rfl, List.length_tail]
      have := segOf_one_length P (i0Of P s)
      omega
    · rw [blk_of_ne_one P h1, if_neg h1, Nat.add_zero]
  rw [← Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h1 : (1 : ℕ) ∈ Finset.range (2 * P.k) := by
    rw [Finset.mem_range]; have := P.hk1; omega
  rw [if_pos h1]

theorem typeSum_total (P : Conj3Params a b) :
    ∑ m ∈ Finset.range (2 * P.k), ∑ p ∈ Finset.range P.d, (segType P m p).length =
      4 * P.k * b := by
  have hk1 := P.hk1
  rw [sum_range_two_mul, Finset.sum_add_distrib]
  have hodd : ∑ u ∈ Finset.range P.k, ∑ p ∈ Finset.range P.d, (segType P (2 * u + 1) p).length =
      ∑ u ∈ Finset.range P.k, ∑ p ∈ Finset.range P.d, (conj3LSeg P (2 * u + 2) p).length := by
    have e1 : ∑ u ∈ Finset.range P.k, ∑ p ∈ Finset.range P.d, (segType P (2 * u + 1) p).length =
        ∑ u ∈ Finset.range P.k, ∑ p ∈ Finset.range P.d, (conj3RSeg P (2 * P.k + 2 * u) p).length := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro p _
      rw [segType_odd']
    rw [e1, rSeg_even_total P]
    rw [← Finset.sum_range_reflect (fun u => ∑ p ∈ Finset.range P.d,
      (conj3LSeg P (2 * u + 2) p).length) P.k]
    apply Finset.sum_congr rfl; intro u hu
    rw [Finset.mem_range] at hu
    have : 4 * P.k - (2 * P.k + 2 * u) = 2 * (P.k - 1 - u) + 2 := by omega
    rw [this]
  have heven : ∑ u ∈ Finset.range P.k, ∑ p ∈ Finset.range P.d, (segType P (2 * u) p).length =
      ∑ u ∈ Finset.range P.k, ∑ p ∈ Finset.range P.d, (conj3LSeg P (2 * u + 1) p).length := by
    have hk' : P.k = P.k - 1 + 1 := by omega
    rw [hk', Finset.sum_range_succ', Finset.sum_range_succ']
    congr 1
    · have e1 : ∑ u ∈ Finset.range (P.k - 1), ∑ p ∈ Finset.range P.d,
          (segType P (2 * (u + 1)) p).length =
          ∑ u ∈ Finset.range (P.k - 1), ∑ p ∈ Finset.range P.d,
            (conj3LSeg P (2 * P.k - 1 - 2 * u) p).length := by
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro p _
        rw [show 2 * (u + 1) = 2 * u + 2 by ring, segType_even']
      rw [e1, ← Finset.sum_range_reflect (fun u => ∑ p ∈ Finset.range P.d,
        (conj3LSeg P (2 * (u + 1) + 1) p).length) (P.k - 1)]
      apply Finset.sum_congr rfl; intro u hu
      rw [Finset.mem_range] at hu
      have : 2 * P.k - 1 - 2 * u = 2 * (P.k - 1 - 1 - u + 1) + 1 := by omega
      rw [this]
  rw [heven, hodd, ← Finset.sum_add_distrib, ← lSeg_total P, Finset.sum_Ico_eq_sum_range,
    show 2 * P.k + 1 - 1 = 2 * P.k by omega, sum_range_two_mul]
  apply Finset.sum_congr rfl; intro u _
  rw [show 1 + 2 * u = 2 * u + 1 by ring, show 1 + (2 * u + 1) = 2 * u + 2 by ring]

theorem tourList_length (P : Conj3Params a b) : (tourList P).length = P.n := by
  have hK := two_k_pos P
  have h1 : (tourList P).length = ∑ s ∈ Finset.range P.d, ∑ m ∈ Finset.range (2 * P.k),
      (blk P s m).length := by
    unfold tourList
    rw [List.length_flatMap, list_sum_range, sum_range_mul_split]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro m hm
    rw [blockOf_eq P (Finset.mem_range.mp hm)]
  have h2 : ∑ s ∈ Finset.range P.d, ∑ m ∈ Finset.range (2 * P.k), (blk P s m).length + P.d =
      4 * P.k * b := by
    have h3 : ∑ s ∈ Finset.range P.d, (∑ m ∈ Finset.range (2 * P.k), (blk P s m).length + 1) =
        ∑ s ∈ Finset.range P.d, ∑ m ∈ Finset.range (2 * P.k), (segOf P (i0Of P s) m).length :=
      Finset.sum_congr rfl (fun s _ => blk_sum P s)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
    rw [h3, Finset.sum_comm, Finset.sum_congr rfl (fun m _ => seg_sum_s P m)]
    exact typeSum_total P
  have := P.hn4
  omega

/-! ## 10. 满射：`[0,n)` 的每个点都在 tour 中 -/

theorem mem_tour_of_blk (P : Conj3Params a b) {s m v : ℕ} (hs : s < P.d) (hm : m < 2 * P.k)
    (hv : v ∈ blk P s m) : v ∈ tourList P := by
  unfold tourList
  rw [List.mem_flatMap]
  refine ⟨m + 2 * P.k * s, List.mem_range.mpr ?_, ?_⟩
  · have : 2 * P.k * s + 2 * P.k ≤ 2 * P.k * P.d := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
    omega
  · rw [blockOf_eq P hm]; exact hv

theorem mod_inv_shift (P : Conj3Params a b) {i : ℕ} (hi : i < P.d) :
    ((i + P.r) % P.d + P.d - P.r) % P.d = i := by
  have hr := P.hr
  rw [add_d_sub_r, Nat.mod_add_mod, Nat.add_assoc, show P.r + (P.d - P.r) = P.d by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem L_mem (P : Conj3Params a b) {j p v : ℕ} (hj : j % 2 = 1) (hj1 : 1 ≤ j)
    (hj2 : j ≤ 2 * P.k - 1) (hp : p < P.d) (hv : v ∈ conj3LSeg P j p) : v ∈ tourList P := by
  have hK := two_k_pos P
  by_cases h1 : j = 1
  · subst h1
    obtain ⟨s, hs, hsp⟩ := exists_sweep P (segOff P 0) hp
    apply mem_tour_of_blk P hs (m := 0) hK
    rw [blk_of_ne_one P (by omega)]
    unfold segOf
    rw [hsp, segType_zero']
    exact hv
  · obtain ⟨s, hs, hsp⟩ := exists_sweep P (segOff P (2 * P.k + 1 - j)) hp
    apply mem_tour_of_blk P hs (m := 2 * P.k + 1 - j) (by omega)
    rw [blk_of_ne_one P (by omega)]
    unfold segOf
    rw [hsp]
    have hu : 2 * P.k + 1 - j = 2 * ((2 * P.k - 1 - j) / 2) + 2 := by omega
    rw [hu, segType_even']
    have h2 : 2 * P.k - 1 - 2 * ((2 * P.k - 1 - j) / 2) = j := by omega
    rw [h2]
    exact hv

theorem R_mem (P : Conj3Params a b) {t p v : ℕ} (ht : t % 2 = 0) (ht1 : 2 * P.k ≤ t)
    (ht2 : t ≤ 4 * P.k - 2) (hp : p < P.d) (hv : v ∈ conj3RSeg P t p)
    (hbig : 2 * P.k * b ≤ v) : v ∈ tourList P := by
  have hk1 := P.hk1
  obtain ⟨s, hs, hsp⟩ := exists_sweep P (segOff P (2 * ((t - 2 * P.k) / 2) + 1)) hp
  have hseg : segOf P (i0Of P s) (2 * ((t - 2 * P.k) / 2) + 1) = conj3RSeg P t p := by
    unfold segOf
    rw [hsp, segType_odd']
    congr 1
    omega
  by_cases hu0 : (t - 2 * P.k) / 2 = 0
  · have hm1 : 2 * ((t - 2 * P.k) / 2) + 1 = 1 := by omega
    have ht2k : t = 2 * P.k := by omega
    apply mem_tour_of_blk P hs (m := 1) (by omega)
    rw [blk_one]
    rw [hm1] at hseg
    rw [hseg]
    have hhead := conj3RSeg_head' P (t := t) (p := p) (by omega) (by omega) hp
    apply mem_tail_of_ne_head hv hhead
    intro heq
    have hbe : b = a + P.d := P.hb_eq
    have e1 : (2 * P.k - 1) * P.d + P.d = 2 * P.k * P.d := by
      have : 2 * P.k = (2 * P.k - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    have e2 : 2 * P.k * b = 2 * P.k * a + 2 * P.k * P.d := by
      calc 2 * P.k * b = 2 * P.k * (a + P.d) := by rw [← hbe]
        _ = 2 * P.k * a + 2 * P.k * P.d := by ring
    unfold dStart at heq
    rw [ht2k] at heq
    omega
  · apply mem_tour_of_blk P hs (m := 2 * ((t - 2 * P.k) / 2) + 1) (by omega)
    rw [blk_of_ne_one P (by omega), hseg]
    exact hv

theorem tourList_surj (P : Conj3Params a b) : ∀ v, v < P.n → v ∈ tourList P := by
  intro v hv
  have hcov := (bkPath_cover_k P).1
  have hk1 := P.hk1
  have hd := P.hdpos
  have hr := P.hr
  by_cases hsmall : v < 2 * P.k * b
  · obtain ⟨j, i, hj1, hjk, hi, hvj⟩ := hcov v hsmall
    by_cases hj : j % 2 = 1
    · apply L_mem P (j := j) (p := i) hj hj1 (by omega) hi
      unfold conj3LSeg
      rw [bkPath_of_le hjk]
      exact hvj
    · apply L_mem P (j := 2 * P.k + 1 - j) (p := (i + P.r) % P.d) (by omega) (by omega)
        (by omega) (Nat.mod_lt _ hd)
      unfold conj3LSeg
      rw [bkPath_of_gt (show P.k < 2 * P.k + 1 - j by omega), List.mem_reverse,
        show 2 * P.k + 1 - (2 * P.k + 1 - j) = j by omega, mod_inv_shift P hi]
      exact hvj
  · have hn := P.hn4
    have h2 := twoKb_le_n P
    have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
    have hw2 : P.n - 1 - v < 2 * P.k * b := by omega
    obtain ⟨j, i, hj1, hjk, hi, hwj⟩ := hcov (P.n - 1 - v) hw2
    have hvw : P.n - 1 - (P.n - 1 - v) = v := by omega
    by_cases hj : j % 2 = 0
    · apply R_mem P (t := 4 * P.k - j) (p := P.d - 1 - i) (by omega) (by omega) (by omega)
        (by omega) ?_ (by omega)
      unfold conj3RSeg
      rw [show 4 * P.k - (4 * P.k - j) = j by omega, show P.d - 1 - (P.d - 1 - i) = i by omega,
        bkPath_of_le hjk, List.mem_map]
      exact ⟨P.n - 1 - v, hwj, hvw⟩
    · have hi' : (i + P.r) % P.d < P.d := Nat.mod_lt _ hd
      apply R_mem P (t := 2 * P.k - 1 + j) (p := P.d - 1 - (i + P.r) % P.d) (by omega)
        (by omega) (by omega) (by omega) ?_ (by omega)
      unfold conj3RSeg
      rw [show 4 * P.k - (2 * P.k - 1 + j) = 2 * P.k + 1 - j by omega,
        show P.d - 1 - (P.d - 1 - (i + P.r) % P.d) = (i + P.r) % P.d by omega,
        bkPath_of_gt (show P.k < 2 * P.k + 1 - j by omega), List.mem_map]
      refine ⟨P.n - 1 - v, ?_, hvw⟩
      rw [List.mem_reverse, show 2 * P.k + 1 - (2 * P.k + 1 - j) = j by omega,
        mod_inv_shift P hi]
      exact hwj

/-! ## 11. 首尾闭合与主定理 -/

theorem i0Of_zero (P : Conj3Params a b) : i0Of P 0 = 0 := by
  unfold i0Of; simp

theorem i0Of_d (P : Conj3Params a b) : i0Of P P.d = 0 := by
  unfold i0Of; exact Nat.mul_mod_right _ _

theorem tourList_N (P : Conj3Params a b) : 2 * P.k * P.d = (2 * P.k * P.d - 1) + 1 := by
  have := Nat.mul_pos (two_k_pos P) P.hdpos
  omega

theorem tourList_head (P : Conj3Params a b) :
    (tourList P).head? = (blk P (P.d - 1 + 1) 0).head? := by
  have hK := two_k_pos P
  unfold tourList
  rw [tourList_N P, List.range_succ_eq_map, List.flatMap_cons,
    List.head?_append_of_ne_nil _ (by
      have h0 := blockOf_eq P (s := 0) (m := 0) hK
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      rw [h0]; exact blk_ne P 0 hK)]
  have h0 := blockOf_eq P (s := 0) (m := 0) hK
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, blk_of_ne_one P (by omega), blk_of_ne_one P (by omega),
    show P.d - 1 + 1 = P.d by have := P.hdpos; omega, i0Of_zero, i0Of_d]

theorem tourList_getLast (P : Conj3Params a b) :
    (tourList P).getLast? = (blk P (P.d - 1) (2 * P.k - 1)).getLast? := by
  have hK := two_k_pos P
  have hd := P.hdpos
  have hidx : 2 * P.k * P.d - 1 = (2 * P.k - 1) + 2 * P.k * (P.d - 1) := by
    have e : 2 * P.k * P.d = 2 * P.k * (P.d - 1) + 2 * P.k := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hb : blockOf P (2 * P.k * P.d - 1) = blk P (P.d - 1) (2 * P.k - 1) := by
    rw [hidx, blockOf_eq P (by omega)]
  unfold tourList
  rw [tourList_N P, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.getLast?_append_of_ne_nil _ (by rw [hb]; exact blk_ne P _ (by omega)),
    hb]

theorem tourList_close (P : Conj3Params a b) :
    ∀ x ∈ (tourList P).getLast?, ∀ y ∈ (tourList P).head?, valRel2 a b x y := by
  rw [tourList_getLast, tourList_head]
  exact junction_next P (P.d - 1)

theorem exists_tour_conj3 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0) :
    ∃ E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E := by
  obtain ⟨P⟩ := conj3_facts hab hb2 hcop hev
  have hN : 2 * (b / (b - a)) * b - (b - a) = P.n := by
    rw [P.hn, P.hα, P.hd]
  rw [hN]
  have hk1 := P.hk1
  have hbound : ∀ v ∈ tourList P, v < P.n := tourList_lt P
  have hlen : (tourList P).length = P.n := tourList_length P
  have hn3 : 3 ≤ P.n := by
    have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
    have hbe : b = a + P.d := P.hb_eq
    have hkb : b ≤ P.k * b := Nat.le_mul_of_pos_left b (by omega)
    have e1 : 4 * P.k * b = 4 * (P.k * b) := by ring
    omega
  have hne : tourList P ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hnodup : (tourList P).Nodup := nodup_of_length_surj hlen (tourList_surj P)
  set L : List (Fin P.n) := (tourList P).pmap (fun v hv => (⟨v, hv⟩ : Fin P.n)) hbound
    with hL
  have hneL : L ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [hL, List.length_pmap, hlen, List.length_nil] at hl
    omega
  have hchainL : L.IsChain (piGraph a b P.n).Adj :=
    chain_pmap_fin_gen2 (by omega) hab (tourList_chain P) hbound
  have hv : valRel2 a b ((tourList P).getLast hne) ((tourList P).head hne) :=
    tourList_close P _ (List.getLast?_eq_some_getLast hne) _ (List.head?_eq_some_head hne)
  have hcloseL : (piGraph a b P.n).Adj (L.getLast hneL) (L.head hneL) := by
    have h1 := getLast_pmap_fin_val_gen (tourList P) hbound hne hneL
    have h2 := head_pmap_fin_val_gen (tourList P) hbound hne hneL
    refine adj_of_valRel2_gen ?_ ?_
    · rw [h1, h2]; exact hv
    · rw [h1, h2]
      intro heq
      rw [heq] at hv
      unfold valRel2 at hv
      omega
  have hnodupL : L.Nodup := nodup_pmap_fin_gen hnodup hbound
  have hlenL : L.length = P.n := by rw [hL, List.length_pmap]; exact hlen
  exact ⟨_, isTour_of_listCycle hneL hchainL hcloseL hnodupL hlenL hn3⟩

end Leaper
