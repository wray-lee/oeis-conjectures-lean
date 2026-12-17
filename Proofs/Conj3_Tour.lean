import Proofs.Conj3_Seg
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Conjecture 3 存在性：段末点公式与段长总和（Conj3_Tour）

L/R 段末点位公式（`lSeg_last`、`rSeg_last`，对一切 `1 ≤ 4k-t ≤ 2k` 成立）、
`range d` 上的平移置换求和，以及 L 拷贝全段长 `4kb`、偶 R 段与偶 L 段等长。
sweep 拼接与 tour 收口在 `Conj3_Main`。
-/

namespace Leaper

/-- 同余代表元等式：`x ≡ y [MOD d]` 即 `x%d = y%d`。 -/
theorem mod_eq_of_modeq {d x y : ℕ} (h : x ≡ y [MOD d]) : x % d = y % d := h

/-- `(d - r : ZMod d) = -(r : ZMod d)`（`d - r` 的 Nat 截断形先以加法形 `r + (d-r) = d` 搬运）。 -/
theorem natCast_d_sub_r (P : Conj3Params a b) :
    ((P.d - P.r : ℕ) : ZMod P.d) = (-(P.r : ZMod P.d)) := by
  have hle : P.r ≤ P.d := P.hr.le
  have hsum : P.r + (P.d - P.r) = P.d := Nat.add_sub_cancel' hle
  have hcast : ((P.r : ZMod P.d)) + ((P.d - P.r : ℕ) : ZMod P.d) = 0 := by
    have h1 : (((P.r + (P.d - P.r)) : ℕ) : ZMod P.d) = ((P.d : ℕ) : ZMod P.d) := by
      rw [hsum]
    rw [Nat.cast_add, ZMod.natCast_self] at h1
    exact h1
  have hcomm : ((P.d - P.r : ℕ) : ZMod P.d) + ((P.r : ZMod P.d)) = 0 := by
    rw [add_comm]
    exact hcast
  exact eq_neg_of_add_eq_zero_left hcomm

/-- L 段末点位公式（ℕ 形）：`conj3LSeg P j p` 的末点 = `2ka + (2k-j)d + 位`，位 = `(p+r)%d`（j≤k）或 `(p+d-r)%d`（j>k）。此为 Seg 的 `conj3LSeg_head_last` 的直接复述，Tour 内改叫短名。 -/
theorem lSeg_last {a b : ℕ} (P : Conj3Params a b) {j p : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) (hp : p < P.d) :
    (conj3LSeg P j p).getLast? =
      some (2 * P.k * a + (2 * P.k - j) * P.d +
        (if j ≤ P.k then (p + P.r) % P.d else (p + P.d - P.r) % P.d)) := by
  have h := (conj3LSeg_head_last P hj1 hj2k hp).2
  by_cases hjk : j ≤ P.k
  · rw [if_pos hjk]
    exact h.1 hjk
  · rw [if_neg hjk]
    exact h.2 (by omega)

/-- R 段末点位公式（ℕ 形）：反射 `conj3LSeg` 末点得到 `D_{6k-1-t}` 位
`(p+d-r)%d`（`4k-t ≤ k` 支）与 `(p+r)%d`（`4k-t > k` 支）（数值经 seq.py 核，
蓝图 §1.2 的反射变号句与此一致）。 -/
theorem rSeg_last {a b : ℕ} (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k)
    (hp : p < P.d) :
    (conj3RSeg P t p).getLast? =
      some (2 * P.k * a + (6 * P.k - 2 - t) * P.d +
        (if 4 * P.k - t ≤ P.k then (p + P.d - P.r) % P.d else (p + P.r) % P.d)) := by
  have hd : 0 < P.d := P.hdpos
  have hb : b = 2 * P.k * P.d + P.r := P.hb2k
  have ha : a = (2 * P.k - 1) * P.d + P.r := P.ha2k
  have hn : P.n = 4 * P.k * b - P.d := P.hn4
  have hjname : ∀ j, 1 ≤ j → j ≤ 2 * P.k → P.d - 1 - p < P.d →
      (conj3LSeg P j (P.d - 1 - p)).getLast? =
        some (2 * P.k * a + (2 * P.k - j) * P.d +
          (if j ≤ P.k then (P.d - 1 - p + P.r) % P.d else (P.d - 1 - p + P.d - P.r) % P.d)) := by
    intro j hj1 hj2k hp'
    have h := (conj3LSeg_head_last P hj1 hj2k hp').2
    by_cases hjk : j ≤ P.k
    · rw [if_pos hjk]
      exact h.1 hjk
    · rw [if_neg hjk]
      exact h.2 (by omega)
  have hbk := hjname (4 * P.k - t) ht1 ht2k (by omega)
  have hbk' : (bkPath a b P.d P.r P.k (4 * P.k - t) (P.d - 1 - p)).getLast? =
      some (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d +
        (if 4 * P.k - t ≤ P.k then (P.d - 1 - p + P.r) % P.d
         else (P.d - 1 - p + P.d - P.r) % P.d)) := hbk
  unfold conj3RSeg
  rw [List.getLast?_map]
  rw [hbk']
  simp only [Option.map_some]
  congr 1
  by_cases hcase : 4 * P.k - t ≤ P.k
  · rw [if_pos hcase, if_pos hcase]
    -- 位项不单独模等（差 d-1-2p 不被 d 整除）；反射末点的值由 e1 的加法式给出，
    -- 其中 (d-1-p+r)%d 与 (p+r)%d 的和式 ep 参与收口。
    have e1 : P.n - 1 - (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d +
        (P.d - 1 - p + P.r) % P.d) =
        2 * P.k * a + (6 * P.k - 2 - t) * P.d + (p + P.d - P.r) % P.d := by
      have hcoef : 2 * P.k - (4 * P.k - t) = t - 2 * P.k := by omega
      have hcoef2 : (t - 2 * P.k) * P.d + (6 * P.k - 2 - t) * P.d =
          (4 * P.k - 2) * P.d := by
        have e : (t - 2 * P.k) + (6 * P.k - 2 - t) = 4 * P.k - 2 := by omega
        calc (t - 2 * P.k) * P.d + (6 * P.k - 2 - t) * P.d
            = ((t - 2 * P.k) + (6 * P.k - 2 - t)) * P.d := by ring
          _ = (4 * P.k - 2) * P.d := by rw [e]
      have hpos : (P.d - 1 - p + P.r) % P.d < P.d := Nat.mod_lt _ hd
      have hpos2 : (p + P.d - P.r) % P.d < P.d := Nat.mod_lt _ hd
      have h2kd : (4 * P.k - 2) * P.d + 2 * P.k * P.d = 2 * P.k * P.d + (4 * P.k - 2) * P.d := by ring
      have h4k : (4 * P.k) * b = (4 * P.k) * (2 * P.k * P.d + P.r) := congrArg (fun x => 4 * P.k * x) hb
      have h4ka : (4 * P.k) * a = (4 * P.k) * ((2 * P.k - 1) * P.d + P.r) := congrArg (fun x => 4 * P.k * x) ha
      have e8 : (4 * P.k) * (2 * P.k * P.d) = (4 * P.k) * ((2 * P.k - 1) * P.d) + (4 * P.k) * P.d := by
        have e2 : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := by
          have e3 : 2 * P.k = (2 * P.k - 1) + 1 := by omega
          conv_lhs => rw [e3]
          ring
        have hmul := congrArg (fun x => (4 * P.k) * x) e2
        have hdist : (4 * P.k) * ((2 * P.k - 1) * P.d + P.d) =
            (4 * P.k) * ((2 * P.k - 1) * P.d) + (4 * P.k) * P.d := by ring
        omega
      have hrP : P.r < P.d := P.hr
      have hpP : p < P.d := hp
      -- e1 的加法等价形：(C+Ap)+(Cp+Bp)+1 = n，其中 C+Cp 系数项由 hcoef2/h4k/h4ka/e8
      -- 展开为 4kb-d-(d-1)，位项和由 (d-1-p+r)+(p+d-r)=2d-1（模后差至多一个 d）
      -- 在四情形展开下给 omega。先立 hn2 展开 P.n，避免 omega 把 P.n-(...) 原子化。
      have hn2 : P.n = 4 * P.k * b - P.d := hn
      have hsumNN : (P.d - 1 - p + P.r) + (p + P.d - P.r) = 2 * P.d - 1 := by
        have h1 : P.r ≤ P.d := P.hr.le
        have h2 : p ≤ P.d - 1 := by omega
        omega
      -- key（加法形，位项展开后由 omega 收口）：系数项和 + 位和 + 1 = n。
      have hkey : (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d) +
          (2 * P.k * a + (6 * P.k - 2 - t) * P.d) + P.d = P.n := by
        have hcoef3 : (2 * P.k - (4 * P.k - t)) * P.d + (6 * P.k - 2 - t) * P.d =
            (4 * P.k - 2) * P.d := by
          have e : (2 * P.k - (4 * P.k - t)) + (6 * P.k - 2 - t) = 4 * P.k - 2 := by omega
          calc (2 * P.k - (4 * P.k - t)) * P.d + (6 * P.k - 2 - t) * P.d
              = ((2 * P.k - (4 * P.k - t)) + (6 * P.k - 2 - t)) * P.d := by ring
            _ = (4 * P.k - 2) * P.d := by rw [e]
        have hbe : b = a + P.d := P.hb_eq
        have h4kb : (4 * P.k) * b = (4 * P.k) * a + (4 * P.k) * P.d := by
          have hmul := congrArg (fun x => (4 * P.k) * x) hbe
          have hdist : (4 * P.k) * (a + P.d) = (4 * P.k) * a + (4 * P.k) * P.d := by ring
          omega
        have h2ka : 2 * (2 * P.k * a) = (4 * P.k) * a := by ring
        have hcoef4 : (4 * P.k - 2) * P.d + P.d = (4 * P.k - 1) * P.d := by
          have e : (4 * P.k - 2) + 1 = 4 * P.k - 1 := by omega
          calc (4 * P.k - 2) * P.d + P.d = ((4 * P.k - 2) + 1) * P.d := by ring
            _ = (4 * P.k - 1) * P.d := by rw [e]
        have h4kd : (4 * P.k) * P.d = (4 * P.k - 1) * P.d + P.d := by
          have e : (4 * P.k) = (4 * P.k - 1) + 1 := by omega
          conv_lhs => rw [e]
          ring
        calc (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d) +
            (2 * P.k * a + (6 * P.k - 2 - t) * P.d) + P.d
            = 2 * (2 * P.k * a) + ((2 * P.k - (4 * P.k - t)) * P.d +
              (6 * P.k - 2 - t) * P.d) + P.d := by ring
          _ = (4 * P.k) * a + (4 * P.k - 2) * P.d + P.d := by rw [hcoef3, h2ka]
          _ = (4 * P.k) * a + (4 * P.k - 1) * P.d := by omega
          _ = (4 * P.k) * b - P.d := by
              have h1 : (4 * P.k) * a + (4 * P.k - 1) * P.d =
                  (4 * P.k) * a + (4 * P.k) * P.d - P.d := by omega
              rw [h1, ← h4kb]
          _ = P.n := by rw [hn]
      have hkey_use : (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d) +
          (2 * P.k * a + (6 * P.k - 2 - t) * P.d) + P.d = P.n := hkey
      by_cases h1 : P.d - 1 - p + P.r < P.d
      · have hm1 : (P.d - 1 - p + P.r) % P.d = P.d - 1 - p + P.r := Nat.mod_eq_of_lt h1
        by_cases h2 : p + P.d - P.r < P.d
        · have hm2 : (p + P.d - P.r) % P.d = p + P.d - P.r := Nat.mod_eq_of_lt h2
          rw [hm1, hm2]
          omega
        · have hge : P.d ≤ p + P.d - P.r := by omega
          have hm2 : (p + P.d - P.r) % P.d = p + P.d - P.r - P.d := by
            have hlt : p + P.d - P.r - P.d < P.d := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
          rw [hm1, hm2]
          have hk1 : P.d - (1 + p) = P.d - 1 - p := by omega
          have hm1' : p + P.d - (P.r + P.d) = p - P.r := by omega
          omega
      · have hge : P.d ≤ P.d - 1 - p + P.r := by omega
        have hm1 : (P.d - 1 - p + P.r) % P.d = P.d - 1 - p + P.r - P.d := by
          have hlt : P.d - 1 - p + P.r - P.d < P.d := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
        by_cases h2 : p + P.d - P.r < P.d
        · have hm2 : (p + P.d - P.r) % P.d = p + P.d - P.r := Nat.mod_eq_of_lt h2
          rw [hm1, hm2]
          have hk2 : P.d - (1 + p) = P.d - 1 - p := by omega
          have hm2' : p + P.d - (P.r + P.d) = p - P.r := by omega
          omega
        · have hge2 : P.d ≤ p + P.d - P.r := by omega
          have hm2 : (p + P.d - P.r) % P.d = p + P.d - P.r - P.d := by
            have hlt : p + P.d - P.r - P.d < P.d := by omega
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt]
          rw [hm1, hm2]
          omega
    exact e1
  · rw [if_neg hcase, if_neg hcase]
    have e1 : P.n - 1 - (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d +
        (P.d - 1 - p + P.d - P.r) % P.d) =
        2 * P.k * a + (6 * P.k - 2 - t) * P.d + (p + P.r) % P.d := by
      have hcoef : 2 * P.k - (4 * P.k - t) = t - 2 * P.k := by omega
      have hcoef2 : (t - 2 * P.k) * P.d + (6 * P.k - 2 - t) * P.d =
          (4 * P.k - 2) * P.d := by
        have e : (t - 2 * P.k) + (6 * P.k - 2 - t) = 4 * P.k - 2 := by omega
        calc (t - 2 * P.k) * P.d + (6 * P.k - 2 - t) * P.d
            = ((t - 2 * P.k) + (6 * P.k - 2 - t)) * P.d := by ring
          _ = (4 * P.k - 2) * P.d := by rw [e]
      have hpos : (P.d - 1 - p + P.d - P.r) % P.d < P.d := Nat.mod_lt _ hd
      have hpos2 : (p + P.r) % P.d < P.d := Nat.mod_lt _ hd
      have h4k : (4 * P.k) * b = (4 * P.k) * (2 * P.k * P.d + P.r) := congrArg (fun x => 4 * P.k * x) hb
      have h4ka : (4 * P.k) * a = (4 * P.k) * ((2 * P.k - 1) * P.d + P.r) := congrArg (fun x => 4 * P.k * x) ha
      have e8 : (4 * P.k) * (2 * P.k * P.d) = (4 * P.k) * ((2 * P.k - 1) * P.d) + (4 * P.k) * P.d := by
        have e2 : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := by
          have e3 : 2 * P.k = (2 * P.k - 1) + 1 := by omega
          conv_lhs => rw [e3]
          ring
        have hmul := congrArg (fun x => (4 * P.k) * x) e2
        have hdist : (4 * P.k) * ((2 * P.k - 1) * P.d + P.d) =
            (4 * P.k) * ((2 * P.k - 1) * P.d) + (4 * P.k) * P.d := by ring
        omega
      have hrP2 : P.r < P.d := P.hr
      have hpP2 : p < P.d := hp
      have hn3 : P.n = 4 * P.k * b - P.d := hn
      have hsumNN2 : (P.d - 1 - p + P.d - P.r) + (p + P.r) = 2 * P.d - 1 := by omega
      have hkey2 : (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d) +
          (2 * P.k * a + (6 * P.k - 2 - t) * P.d) + P.d = P.n := by
        have hcoef3 : (2 * P.k - (4 * P.k - t)) * P.d + (6 * P.k - 2 - t) * P.d =
            (4 * P.k - 2) * P.d := by
          have e : (2 * P.k - (4 * P.k - t)) + (6 * P.k - 2 - t) = 4 * P.k - 2 := by omega
          calc (2 * P.k - (4 * P.k - t)) * P.d + (6 * P.k - 2 - t) * P.d
              = ((2 * P.k - (4 * P.k - t)) + (6 * P.k - 2 - t)) * P.d := by ring
            _ = (4 * P.k - 2) * P.d := by rw [e]
        have hbe : b = a + P.d := P.hb_eq
        have h4kb : (4 * P.k) * b = (4 * P.k) * a + (4 * P.k) * P.d := by
          have hmul := congrArg (fun x => (4 * P.k) * x) hbe
          have hdist : (4 * P.k) * (a + P.d) = (4 * P.k) * a + (4 * P.k) * P.d := by ring
          omega
        have h2ka : 2 * (2 * P.k * a) = (4 * P.k) * a := by ring
        have hcoef4 : (4 * P.k - 2) * P.d + P.d = (4 * P.k - 1) * P.d := by
          have e : (4 * P.k - 2) + 1 = 4 * P.k - 1 := by omega
          calc (4 * P.k - 2) * P.d + P.d = ((4 * P.k - 2) + 1) * P.d := by ring
            _ = (4 * P.k - 1) * P.d := by rw [e]
        calc (2 * P.k * a + (2 * P.k - (4 * P.k - t)) * P.d) +
            (2 * P.k * a + (6 * P.k - 2 - t) * P.d) + P.d
            = 2 * (2 * P.k * a) + ((2 * P.k - (4 * P.k - t)) * P.d +
              (6 * P.k - 2 - t) * P.d) + P.d := by ring
          _ = (4 * P.k) * a + (4 * P.k - 2) * P.d + P.d := by rw [hcoef3, h2ka]
          _ = (4 * P.k) * a + (4 * P.k - 1) * P.d := by omega
          _ = (4 * P.k) * b - P.d := by
              have h4kd2 : (4 * P.k) * P.d = (4 * P.k - 1) * P.d + P.d := by
                have e : (4 * P.k) = (4 * P.k - 1) + 1 := by omega
                conv_lhs => rw [e]
                ring
              have h1 : (4 * P.k) * a + (4 * P.k - 1) * P.d =
                  (4 * P.k) * a + (4 * P.k) * P.d - P.d := by omega
              rw [h1, ← h4kb]
          _ = P.n := by rw [hn]
      by_cases h1 : P.d - 1 - p + P.d - P.r < P.d
      · have hm1 : (P.d - 1 - p + P.d - P.r) % P.d = P.d - 1 - p + P.d - P.r :=
          Nat.mod_eq_of_lt h1
        by_cases h2 : p + P.r < P.d
        · have hm2 : (p + P.r) % P.d = p + P.r := Nat.mod_eq_of_lt h2
          rw [hm1, hm2]
          omega
        · have hge : P.d ≤ p + P.r := by omega
          have hm2 : (p + P.r) % P.d = p + P.r - P.d := by
            have hlt : p + P.r - P.d < P.d := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
          rw [hm1, hm2]
          have hk3 : P.d - (1 + p) = P.d - 1 - p := by omega
          omega
      · have hge : P.d ≤ P.d - 1 - p + P.d - P.r := by omega
        have hm1 : (P.d - 1 - p + P.d - P.r) % P.d = P.d - 1 - p + P.d - P.r - P.d := by
          have hlt : P.d - 1 - p + P.d - P.r - P.d < P.d := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
        by_cases h2 : p + P.r < P.d
        · have hm2 : (p + P.r) % P.d = p + P.r := Nat.mod_eq_of_lt h2
          rw [hm1, hm2]
          have hk4 : P.d - (1 + p) = P.d - 1 - p := by omega
          omega
        · have hge2 : P.d ≤ p + P.r := by omega
          have hm2 : (p + P.r) % P.d = p + P.r - P.d := by
            have hlt : p + P.r - P.d < P.d := by omega
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt]
          rw [hm1, hm2]
          omega
    exact e1

/-! ## 段长求和：L 拷贝与 R 拷贝各 2kb

下半总和 `bkLower_length_sum = 2κb`（Seg）；上半为下半 reverse 的置换和，
与下半同为 2kb。故 L 拷贝全段和 = 4kb；R 拷贝为 L 拷贝的反射（等长），同 4kb。
sweep 段清单按位仿射遍历每个拷贝的每段恰一次（sweepSegs 清单 + 净位移遍历），
rawLen 对 i0 求和 = L 和 + R 和 = 8kb？蓝图账：每 sweep 段和 rawLen(i0) 对 i0 求和
= ∑ℓ^L + ∑ℓ^R = 2kb+2kb = 4kb（每拷贝每段在恰一个 i0 出现一次）。 -/

/-- 置换求和：`p ↦ (p+d-r)%d` 是 `range d` 的双射，`∑ f((p+d-r)%d) = ∑ f(p)`。
经 ZMod d：映射在像中是 `x ↦ x - r` 平移，单射由 cancel、满射由 `+r` 逆给出。 -/
theorem sum_range_neg_shift (P : Conj3Params a b) (f : ℕ → ℕ) :
    (Finset.range P.d).sum (fun p => f ((p + P.d - P.r) % P.d)) =
      (Finset.range P.d).sum f := by
  have hd : 0 < P.d := P.hdpos
  haveI : NeZero P.d := ⟨by omega⟩
  have hinj : ∀ x y : ℕ, x < P.d → y < P.d →
      (x + P.d - P.r) % P.d = (y + P.d - P.r) % P.d → x = y := by
    intro x y hx hy hxy
    have hrle : P.r ≤ P.d := P.hr.le
    have hxz : ((x + P.d - P.r : ℕ) : ZMod P.d) = ((y + P.d - P.r : ℕ) : ZMod P.d) := by
      have h1 : (((x + P.d - P.r) % P.d : ℕ) : ZMod P.d) =
          (((y + P.d - P.r) % P.d : ℕ) : ZMod P.d) := by rw [hxy]
      rwa [ZMod.natCast_mod, ZMod.natCast_mod] at h1
    have e1 : ((P.d - P.r : ℕ) : ZMod P.d) = (-(P.r : ZMod P.d)) := natCast_d_sub_r P
    have hcast : ((x : ZMod P.d)) = ((y : ZMod P.d)) := by
      have hsplit1 : x + P.d - P.r = x + (P.d - P.r) := by omega
      have hsplit2 : y + P.d - P.r = y + (P.d - P.r) := by omega
      rw [hsplit1, hsplit2] at hxz
      push_cast at hxz
      rw [e1] at hxz
      exact add_right_cancel hxz
    have hmodeq : x ≡ y [MOD P.d] := (ZMod.natCast_eq_natCast_iff x y P.d).mp hcast
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmodeq
  have hsurj : ∀ q, q < P.d → ∃ p, p < P.d ∧ (p + P.d - P.r) % P.d = q := by
    intro q hq
    refine ⟨(q + P.r) % P.d, Nat.mod_lt _ hd, ?_⟩
    have h1 : ((q + P.r) % P.d + P.d - P.r) % P.d = q := by
      have hcast : (((q + P.r) % P.d + P.d - P.r : ℕ) : ZMod P.d) = ((q : ℕ) : ZMod P.d) := by
        have e1 : ((P.d - P.r : ℕ) : ZMod P.d) = (-(P.r : ZMod P.d)) := natCast_d_sub_r P
        have hrle : P.r ≤ P.d := P.hr.le
        have hsplit : (q + P.r) % P.d + P.d - P.r = (q + P.r) % P.d + (P.d - P.r) := by omega
        rw [hsplit]
        push_cast
        rw [e1]
        have hval : (((q + P.r) % P.d : ℕ) : ZMod P.d) = ((q + P.r : ℕ) : ZMod P.d) := by
          rw [ZMod.natCast_mod]
        rw [hval]
        push_cast
        ring
      have hmodeq := (ZMod.natCast_eq_natCast_iff _ _ P.d).mp hcast
      rw [Nat.ModEq, Nat.mod_eq_of_lt hq] at hmodeq
      exact hmodeq
    exact h1
  apply Finset.sum_bij (fun p _ => (p + P.d - P.r) % P.d)
  · intro p hp
    rw [Finset.mem_range] at hp ⊢
    exact Nat.mod_lt _ hd
  · intro x hx y hy hxy
    rw [Finset.mem_range] at hx hy
    exact hinj x y hx hy hxy
  · intro q hq
    rw [Finset.mem_range] at hq
    obtain ⟨p, hp, rfl⟩ := hsurj q hq
    exact ⟨p, Finset.mem_range.mpr hp, rfl⟩
  · intro p _
    rfl

/-- L 拷贝下半总长（`bkPath` 的 j≤k 部分）：`∑_{j=1..k,p<d} |bkPath k j p| = 2kb`。
`bkPath_of_le` 把 `conj3LSeg`（j≤k 支）化为 `bkLower`，再用 `bkLower_length_sum`。 -/
theorem lSeg_lower_total (P : Conj3Params a b) :
    (Finset.Ico 1 (P.k + 1)).sum (fun j => (Finset.range P.d).sum
      (fun p => (conj3LSeg P j p).length)) = 2 * P.k * b := by
  have hterm : ∀ j ∈ Finset.Ico 1 (P.k + 1), ∀ p ∈ Finset.range P.d,
      (conj3LSeg P j p).length = (bkLower a b P.d P.k j p).length := by
    intro j hj p _
    rw [Finset.mem_Ico] at hj
    have hjk : j ≤ P.k := by omega
    unfold conj3LSeg
    rw [bkPath_of_le (κ := P.k) (j := j) (i := p) hjk]
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (hterm j hj))]
  exact bkLower_length_sum P P.hk1 (le_refl _)

/-- L 拷贝上半总长：`∑_{j=k+1..2k,p<d} |conj3LSeg P j p| = 2kb`。
上半 `j` 的段 = 下半 `2k+1-j` 在位 `(p+d-r)%d` 的 reverse，等长；
对 j 反射与 p 平移置换后归约到下半总和。 -/
theorem lSeg_upper_total (P : Conj3Params a b) :
    (Finset.Ico (P.k + 1) (2 * P.k + 1)).sum (fun j => (Finset.range P.d).sum
      (fun p => (conj3LSeg P j p).length)) = 2 * P.k * b := by
  have hterm : ∀ j ∈ Finset.Ico (P.k + 1) (2 * P.k + 1),
      (Finset.range P.d).sum (fun p => (conj3LSeg P j p).length) =
        (Finset.range P.d).sum (fun p =>
          (bkLower a b P.d P.k (2 * P.k + 1 - j) p).length) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjk : P.k < j := by omega
    have hj'1 : 1 ≤ 2 * P.k + 1 - j := by omega
    have hj'k : 2 * P.k + 1 - j ≤ P.k := by omega
    have hpt : ∀ p ∈ Finset.range P.d,
        (conj3LSeg P j p).length =
          (bkLower a b P.d P.k (2 * P.k + 1 - j) ((p + P.d - P.r) % P.d)).length := by
      intro p hp
      rw [Finset.mem_range] at hp
      unfold conj3LSeg
      rw [bkPath_of_gt hjk, List.length_reverse]
    rw [Finset.sum_congr rfl hpt]
    exact sum_range_neg_shift P (fun p => (bkLower a b P.d P.k (2 * P.k + 1 - j) p).length)
  rw [Finset.sum_congr rfl hterm]
  have hreflect : (Finset.Ico (P.k + 1) (2 * P.k + 1)).sum
        (fun j => (Finset.range P.d).sum
          (fun p => (bkLower a b P.d P.k (2 * P.k + 1 - j) p).length)) =
      (Finset.Ico 1 (P.k + 1)).sum (fun j => (Finset.range P.d).sum
        (fun p => (bkLower a b P.d P.k j p).length)) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hlim1 : 2 * P.k + 1 - (P.k + 1) = P.k := by omega
    have hlim2 : P.k + 1 - 1 = P.k := by omega
    rw [hlim1, hlim2]
    have hupper : (Finset.range P.k).sum (fun x => (Finset.range P.d).sum
          (fun p => (bkLower a b P.d P.k (2 * P.k + 1 - (P.k + 1 + x)) p).length)) =
        (Finset.range P.k).sum (fun x => (Finset.range P.d).sum
          (fun p => (bkLower a b P.d P.k (1 + (P.k - 1 - x)) p).length)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_range] at hx
      have e2 : 2 * P.k + 1 - (P.k + 1 + x) = 1 + (P.k - 1 - x) := by omega
      rw [e2]
    rw [hupper]
    set F : ℕ → ℕ := fun y => (Finset.range P.d).sum
      (fun p => (bkLower a b P.d P.k (1 + y) p).length) with hF
    have hrefl : (Finset.range P.k).sum (fun x => F (P.k - 1 - x)) =
        (Finset.range P.k).sum F := Finset.sum_range_reflect F P.k
    rw [hrefl]
  rw [hreflect]
  exact bkLower_length_sum P P.hk1 (le_refl _)

/-- L 拷贝全总长：`∑_{j=1..2k,p<d} |conj3LSeg P j p| = 4kb`（下半 2kb + 上半 2kb）。 -/
theorem lSeg_total (P : Conj3Params a b) :
    (Finset.Ico 1 (2 * P.k + 1)).sum (fun j => (Finset.range P.d).sum
      (fun p => (conj3LSeg P j p).length)) = 4 * P.k * b := by
  have hsplit : (Finset.Ico 1 (2 * P.k + 1)).sum
        (fun j => (Finset.range P.d).sum (fun p => (conj3LSeg P j p).length)) =
      (Finset.Ico 1 (P.k + 1)).sum (fun j => (Finset.range P.d).sum
        (fun p => (conj3LSeg P j p).length)) +
      (Finset.Ico (P.k + 1) (2 * P.k + 1)).sum (fun j => (Finset.range P.d).sum
        (fun p => (conj3LSeg P j p).length)) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ P.k + 1) (by omega : P.k + 1 ≤ 2 * P.k + 1)]
  rw [hsplit, lSeg_lower_total P, lSeg_upper_total P]
  ring

/-- R 拷贝偶源块总长：`∑_{u<k,p<d} |conj3RSeg P (2k+2u) p| = 2kb`（§1.3 清单：
R 源点偶块 2k,2k+2,…,4k-2）。反射等长 + (t,p)↦(j=4k-t,i=d-1-p) 置换到
奇 j（1,3,…,2k-1）的 L 段；奇 L 段总长由下半/上半各半拼得（经 lSeg_lower_total
与 lSeg_upper_total 的奇半部分，归约在 rawLen_sum 内一并处理，此处只给等长置换）。 -/
theorem rSeg_even_total (P : Conj3Params a b) :
    (Finset.range P.k).sum (fun u => (Finset.range P.d).sum
      (fun p => (conj3RSeg P (2 * P.k + 2 * u) p).length)) =
    (Finset.range P.k).sum (fun u => (Finset.range P.d).sum
      (fun p => (conj3LSeg P (4 * P.k - (2 * P.k + 2 * u)) p).length)) := by
  apply Finset.sum_congr rfl
  intro u _
  have hpt : ∀ p ∈ Finset.range P.d,
      (conj3RSeg P (2 * P.k + 2 * u) p).length =
        (conj3LSeg P (4 * P.k - (2 * P.k + 2 * u)) (P.d - 1 - p)).length := by
    intro p _
    unfold conj3RSeg conj3LSeg
    rw [List.length_map]
  rw [Finset.sum_congr rfl hpt]
  exact Finset.sum_range_reflect
    (fun p => (conj3LSeg P (4 * P.k - (2 * P.k + 2 * u)) p).length) P.d

end Leaper
