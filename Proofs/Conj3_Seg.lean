import Proofs.Conj3_Bk
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Conjecture 3 存在性：覆盖账与 L/R 段（Conj3_Seg）

蓝图 §1.2、§3.2：`bkPath_cover` 分区覆盖、`conj3LSeg`/`conj3RSeg` 定义与
端点公式、段长、反射段链条件、pencil 接缝边差公式。
-/

namespace Leaper

/-- D_j 块起点（1-indexed；j ≤ 2k 时亦为 E_j 起点）。 -/
def dStart (P : Conj3Params a b) (j : ℕ) : ℕ := 2 * P.k * a + (j - 1) * P.d

/-- 平移拷贝 (L) 段：`bkPath` 在 κ=k 的特例。 -/
def conj3LSeg {a b : ℕ} (P : Conj3Params a b) (j p : ℕ) : List ℕ :=
  bkPath a b P.d P.r P.k j p

/-- 反射拷贝 (R) 段：`bkPath` 的镜像（φ(x) = n-1-x）。 -/
def conj3RSeg {a b : ℕ} (P : Conj3Params a b) (t p : ℕ) : List ℕ :=
  (bkPath a b P.d P.r P.k (4 * P.k - t) (P.d - 1 - p)).map (fun x => P.n - 1 - x)

theorem conj3LSeg_ne {a b : ℕ} (P : Conj3Params a b) {j p : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) :
    conj3LSeg P j p ≠ [] :=
  bkPath_ne P.hk1 hj2k

theorem conj3RSeg_ne {a b : ℕ} (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k) :
    conj3RSeg P t p ≠ [] := by
  unfold conj3RSeg
  simp [bkPath_ne P.hk1 ht2k]

theorem conj3LSeg_length {a b : ℕ} (P : Conj3Params a b) {j p : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) (hp : p < P.d) :
    (conj3LSeg P j p).length =
      if j ≤ P.k then descentLen (P.k - j + 1) p a b P.d + 4 * (j - 1)
      else descentLen (j - P.k) ((p + P.d - P.r) % P.d) a b P.d + 4 * (2 * P.k - j) :=
  bkPath_length P P.hk1 (le_refl _) hj1 hj2k hp

theorem conj3RSeg_length {a b : ℕ} (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k)
    (hp : p < P.d) :
    (conj3RSeg P t p).length =
      if 4 * P.k - t ≤ P.k then
        descentLen (P.k - (4 * P.k - t) + 1) (P.d - 1 - p) a b P.d + 4 * (4 * P.k - t - 1)
      else descentLen ((4 * P.k - t) - P.k) ((P.d - 1 - p + P.d - P.r) % P.d) a b P.d
        + 4 * (2 * P.k - (4 * P.k - t)) := by
  unfold conj3RSeg
  rw [List.length_map]
  exact bkPath_length P P.hk1 (le_refl _) ht1 ht2k (by omega)

theorem conj3LSeg_chain {a b : ℕ} (P : Conj3Params a b) {j p : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) (hp : p < P.d) :
    (conj3LSeg P j p).IsChain (valRel2 a b) :=
  bkPath_chain P P.hk1 (le_refl _) hj1 hj2k hp

theorem conj3LSeg_nodup {a b : ℕ} (P : Conj3Params a b) {j p : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) (hp : p < P.d) :
    (conj3LSeg P j p).Nodup :=
  bkPath_nodup P P.hk1 (le_refl _) hj1 hj2k hp

theorem conj3LSeg_mem_lt {a b : ℕ} (P : Conj3Params a b) {j p x : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) (hp : p < P.d)
    (hx : x ∈ conj3LSeg P j p) : x < 2 * P.k * b :=
  bkPath_mem_lt P P.hk1 (le_refl _) hj1 hj2k hp hx

/-- 反射保差：`valRel2` 在 `x ↦ n-1-x` 下不变。 -/
theorem valRel2_reflect {n a b x y : ℕ} (hn : 0 < n) (hx : x ≤ n - 1) (hy : y ≤ n - 1)
    (h : valRel2 a b x y) : valRel2 a b (n - 1 - x) (n - 1 - y) := by
  have hx2 : x + 1 ≤ n := by omega
  have hy2 : y + 1 ≤ n := by omega
  unfold valRel2 at h ⊢
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))

theorem conj3RSeg_chain {a b : ℕ} (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k)
    (hp : p < P.d) :
    (conj3RSeg P t p).IsChain (valRel2 a b) := by
  have hchain := bkPath_chain P P.hk1 (le_refl _) ht1 ht2k (show P.d - 1 - p < P.d by omega)
  have hmem : ∀ x ∈ bkPath a b P.d P.r P.k (4 * P.k - t) (P.d - 1 - p),
      x ≤ P.n - 1 := by
    intro x hx
    have hlt := bkPath_mem_lt P P.hk1 (le_refl _) ht1 ht2k (show P.d - 1 - p < P.d by omega) hx
    have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
    have h1 : 2 * P.k * b ≤ P.n - 1 := by
      have hd : 0 < P.d := P.hdpos
      have hbpos : 0 < b := by
        have hbe : b = a + P.d := P.hb_eq
        omega
      have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
      have hkd : P.k * P.d < b := P.hb_gt (le_refl _) P.hk1
      have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by omega)
      have e2 : P.d ≤ P.k * P.d := by
        conv_lhs => rw [← Nat.one_mul P.d]
        exact Nat.mul_le_mul_right P.d P.hk1
      have hbd : P.d ≤ b := by
        have hbe : b = a + P.d := P.hb_eq
        omega
      omega
    omega
  unfold conj3RSeg
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro idx hidx
  rw [List.length_map] at hidx
  have h1 := hchain idx hidx
  have hnn : 0 < P.n := by
    have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
    have hkd : P.k * P.d < b := P.hb_gt (le_refl _) P.hk1
    have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by omega)
    have hd : 0 < P.d := P.hdpos
    have e1 : P.d ≤ P.k * P.d := by
      conv_lhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d P.hk1
    have e0 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
    have hbd : P.d ≤ b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    have hkb : P.d ≤ 2 * P.k * b := by omega
    omega
  have h2 := valRel2_reflect hnn (hmem _ (List.getElem_mem (show idx < (bkPath a b P.d P.r P.k (4 * P.k - t) (P.d - 1 - p)).length by omega)))
    (hmem _ (List.getElem_mem (show idx + 1 < (bkPath a b P.d P.r P.k (4 * P.k - t) (P.d - 1 - p)).length by omega)))
    h1
  simpa using h2

theorem conj3RSeg_nodup {a b : ℕ} (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k)
    (hp : p < P.d) :
    (conj3RSeg P t p).Nodup := by
  unfold conj3RSeg
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    have hlt1 := bkPath_mem_lt P P.hk1 (le_refl _) ht1 ht2k (show P.d - 1 - p < P.d by omega) hx
    have hlt2 := bkPath_mem_lt P P.hk1 (le_refl _) ht1 ht2k (show P.d - 1 - p < P.d by omega) hy
    have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
    have hnn : 2 * P.k * b ≤ P.n - 1 := by
      have hd : 0 < P.d := P.hdpos
      have hbpos : 0 < b := by
        have hbe : b = a + P.d := P.hb_eq
        omega
      have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
      have hkd : P.k * P.d < b := P.hb_gt (le_refl _) P.hk1
      have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by omega)
      have e2 : P.d ≤ P.k * P.d := by
        conv_lhs => rw [← Nat.one_mul P.d]
        exact Nat.mul_le_mul_right P.d P.hk1
      omega
    omega
  · exact bkPath_nodup P P.hk1 (le_refl _) ht1 ht2k (by omega)

theorem conj3LSeg_head_last {a b : ℕ} (P : Conj3Params a b) {j p : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k) (hp : p < P.d) :
    (conj3LSeg P j p).head? = some (dStart P j + p) ∧
    ((j ≤ P.k →
      (conj3LSeg P j p).getLast? =
        some (2 * P.k * a + (2 * P.k - j) * P.d + (p + P.r) % P.d)) ∧
     (P.k < j →
      (conj3LSeg P j p).getLast? =
        some (2 * P.k * a + (2 * P.k - j) * P.d + (p + P.d - P.r) % P.d))) := by
  have h := bkPath_head_last P P.hk1 (le_refl _) hj1 hj2k hp
  unfold conj3LSeg
  exact ⟨by rw [h.1]; rfl, h.2⟩

theorem conj3RSeg_head {a b : ℕ} (P : Conj3Params a b) {t p : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k)
    (htk : P.k ≤ 4 * P.k - t) (hp : p < P.d) :
    (conj3RSeg P t p).head? = some (dStart P t + p) := by
  have hhead := (bkPath_head_last P P.hk1 (le_refl _) ht1 ht2k
    (show P.d - 1 - p < P.d by omega)).1
  have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
  have hb2k : b = 2 * P.k * P.d + P.r := P.hb2k
  have ha2k : a = (2 * P.k - 1) * P.d + P.r := P.ha2k
  have hkd : P.k * P.d < b := P.hb_gt (le_refl _) P.hk1
  have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by omega)
  have hd : 0 < P.d := P.hdpos
  have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
  have e2 : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := by
    have e3 : 2 * P.k = (2 * P.k - 1) + 1 := by omega
    conv_lhs => rw [e3]
    ring
  have e3 : (4 * P.k - t - 1) * P.d + (t - 1) * P.d = (4 * P.k - 2) * P.d := by
    have h1 : (4 * P.k - t - 1) + (t - 1) = 4 * P.k - 2 := by omega
    calc (4 * P.k - t - 1) * P.d + (t - 1) * P.d
        = ((4 * P.k - t - 1) + (t - 1)) * P.d := by ring
      _ = (4 * P.k - 2) * P.d := by rw [h1]
  have e4 : (4 * P.k - 2) * P.d = 2 * (2 * P.k * P.d) - 2 * P.d := by
    have h1 : 4 * P.k - 2 = 2 * (2 * P.k - 1) := by omega
    rw [h1]
    have h2 : (2 * (2 * P.k - 1)) * P.d = 2 * ((2 * P.k - 1) * P.d) := by ring
    have h3 : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := e2
    have h4 : (2 * P.k - 1) * P.d ≥ P.d := by
      conv_rhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d (by omega)
    omega
  have key : P.n = (2 * P.k * a + (4 * P.k - t - 1) * P.d + (P.d - 1 - p)) +
      (2 * P.k * a + (t - 1) * P.d + p) + 1 := by
    have e8 : (4 * P.k) * b = (4 * P.k) * (2 * P.k * P.d + P.r) :=
      congrArg (fun x => 4 * P.k * x) hb2k
    have e9 : (4 * P.k) * a = (4 * P.k) * ((2 * P.k - 1) * P.d + P.r) :=
      congrArg (fun x => 4 * P.k * x) ha2k
    have e10 : (4 * P.k) * (2 * P.k * P.d + P.r) =
        (4 * P.k) * (2 * P.k * P.d) + (4 * P.k) * P.r := by ring
    have e11 : (4 * P.k) * ((2 * P.k - 1) * P.d + P.r) =
        (4 * P.k) * ((2 * P.k - 1) * P.d) + (4 * P.k) * P.r := by ring
    have e12 : (4 * P.k) * (2 * P.k * P.d) = (4 * P.k) * ((2 * P.k - 1) * P.d) +
        (4 * P.k) * P.d := by
      have h := congrArg (fun x => 4 * P.k * x) e2
      have h2 : (4 * P.k) * ((2 * P.k - 1) * P.d + P.d) =
          (4 * P.k) * ((2 * P.k - 1) * P.d) + (4 * P.k) * P.d := by ring
      omega
    have ep : (P.d - 1 - p) + p + 1 = P.d := by omega
    have e14 : 2 * (2 * P.k * a) = (4 * P.k) * a := by ring
    have e15 : (4 * P.k) * P.d = 2 * ((2 * P.k) * P.d) := by ring
    have e16 : (4 * P.k) * (2 * P.k * P.d) = 2 * ((2 * P.k) * (2 * P.k * P.d)) := by ring
    omega
  unfold conj3RSeg
  rw [List.head?_map, hhead]
  simp only [Option.map_some]
  congr 1
  unfold dStart
  omega

theorem conj3RSeg_mem {a b : ℕ} (P : Conj3Params a b) {t p x : ℕ}
    (ht1 : 1 ≤ 4 * P.k - t) (ht2k : 4 * P.k - t ≤ 2 * P.k)
    (hp : p < P.d) (hx : x ∈ conj3RSeg P t p) : x < P.n := by
  unfold conj3RSeg at hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hlt := bkPath_mem_lt P P.hk1 (le_refl _) ht1 ht2k (show P.d - 1 - p < P.d by omega) hy
  have hn4 : P.n = 4 * P.k * b - P.d := P.hn4
  have hnn : 2 * P.k * b ≤ P.n - 1 := by
    have e1 : 4 * P.k * b = 2 * (2 * P.k * b) := by ring
    have hkd : P.k * P.d < b := P.hb_gt (le_refl _) P.hk1
    have hkb2 : b ≤ 2 * P.k * b := Nat.le_mul_of_pos_left b (by omega)
    have e2 : P.d ≤ P.k * P.d := by
      conv_lhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d P.hk1
    have hd : 0 < P.d := P.hdpos
    have hbpos : 0 < b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    omega
  omega

/-- pencil 接缝边差：`D_j` 第 i 位到 `D_{j+2k}` 第 (i+r)%d 位的差为 b（i<d-r）或 a。 -/
theorem pencil_diff {a b : ℕ} (P : Conj3Params a b) {j i : ℕ}
    (hj1 : 1 ≤ j) (hj2k : j ≤ 2 * P.k - 1) (hi : i < P.d) :
    valRel2 a b (dStart P j + i) (dStart P (j + 2 * P.k) + (i + P.r) % P.d) := by
  have hdpos : 0 < P.d := P.hdpos
  have hr : P.r < P.d := P.hr
  have hb2k : b = 2 * P.k * P.d + P.r := P.hb2k
  have ha2k : a = (2 * P.k - 1) * P.d + P.r := P.ha2k
  have hcoef : (j + 2 * P.k - 1) * P.d = (j - 1) * P.d + 2 * P.k * P.d := by
    have e1 : j + 2 * P.k - 1 = (j - 1) + 2 * P.k := by omega
    rw [e1, Nat.add_mul]
  have hcoef2 : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := by
    have e1 : 2 * P.k = (2 * P.k - 1) + 1 := by omega
    conv_lhs => rw [e1]
    ring
  by_cases hcase : i < P.d - P.r
  · have hlt : i + P.r < P.d := by omega
    have hmod2 : (i + P.r) % P.d = i + P.r := Nat.mod_eq_of_lt hlt
    rw [hmod2]
    unfold valRel2 dStart
    have h2kPd : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := hcoef2
    refine Or.inr (Or.inr (Or.inl ?_))
    calc (2 * P.k * a + (j - 1) * P.d + i) + b
        = 2 * P.k * a + (j - 1) * P.d + i + (2 * P.k * P.d + P.r) := by simp only [hb2k]
      _ = 2 * P.k * a + (j + 2 * P.k - 1) * P.d + (i + P.r) := by rw [hcoef]; ring
  · have hge : P.d ≤ i + P.r := by omega
    have hlt2 : i + P.r < 2 * P.d := by omega
    have hmod2 : (i + P.r) % P.d = i + P.r - P.d := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2]
    unfold valRel2 dStart
    have h2kPd : (2 * P.k) * P.d = (2 * P.k - 1) * P.d + P.d := hcoef2
    refine Or.inl ?_
    calc (2 * P.k * a + (j - 1) * P.d + i) + a
        = 2 * P.k * a + (j - 1) * P.d + i + ((2 * P.k - 1) * P.d + P.r) := by simp only [ha2k]
      _ = 2 * P.k * a + (j + 2 * P.k - 1) * P.d + (i + P.r - P.d) := by
          rw [hcoef, h2kPd]; omega

/-- `∑_{i<d} ((C+i)/d)` 闭式：`C = q*d + r0` 时和为 `q*d + r0`。 -/
theorem sum_div_add_range {d C q r0 : ℕ} (hd : 0 < d) (hr0 : r0 < d)
    (hC : C = q * d + r0) :
    (Finset.range d).sum (fun i => (C + i) / d) = q * d + r0 := by
  have h1 : ∀ i, (C + i) / d = q + (r0 + i) / d := by
    intro i
    have h2 : (C + i) / d = (r0 + i) / d + q := by
      rw [hC]
      have e1 : q * d + r0 + i = (r0 + i) + d * q := by ring
      rw [e1]
      exact Nat.add_mul_div_left (r0 + i) q hd
    omega
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  have h2 : (Finset.range d).sum (fun _ => q) = q * d := by
    simp [Finset.sum_const, Finset.card_range, mul_comm]
  rw [h2]
  have h3 : (Finset.range d).sum (fun i => (r0 + i) / d) = r0 := by
    have hsplit : Finset.range d = Finset.range (d - r0) ∪ Finset.Ico (d - r0) d := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsplit, Finset.sum_union]
    · have h4 : (Finset.range (d - r0)).sum (fun i => (r0 + i) / d) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        apply Nat.div_eq_of_lt
        omega
      rw [h4, zero_add]
      have h5 : ∀ i ∈ Finset.Ico (d - r0) d, (r0 + i) / d = 1 := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have e1 : r0 + i = (i - (d - r0)) + d * 1 := by omega
        rw [e1, Nat.add_mul_div_left _ _ hd]
        simp [Nat.div_eq_of_lt (show i - (d - r0) < d by omega)]
      rw [Finset.sum_congr rfl h5, Finset.sum_const]
      simp
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
  rw [h3]

/-- 下降段长度对 i 求和：`∑_{i<d} descentLen κ i = 2*b - 4*(κ-1)*d`（κ≥1，2κ≤α）。 -/
theorem descentLen_sum {a b : ℕ} (P : Conj3Params a b) {κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκα : 2 * κ ≤ P.α) :
    (Finset.range P.d).sum (fun i => descentLen κ i a b P.d) =
      2 * b - 4 * (κ - 1) * P.d := by
  have hd : 0 < P.d := P.hdpos
  have hκk : κ ≤ P.k := by
    have h1 : P.α = 2 * P.k := P.hk
    omega
  have hle : (2 * κ - 1) * b ≤ 2 * κ * a := P.h2κa_ge hκk hκ1
  have hC : 2 * κ * a - (2 * κ - 1) * b = (P.α - 2 * κ) * P.d + P.r := by
    have hbe : b = a + P.d := P.hb_eq
    have ha : a = (P.α - 1) * P.d + P.r := P.ha
    have hmul := congrArg (fun x => (2 * κ - 1) * x) hbe
    have hdist : (2 * κ - 1) * (a + P.d) = (2 * κ - 1) * a + (2 * κ - 1) * P.d := by ring
    have h2 : 2 * κ * a = (2 * κ - 1) * a + a := by
      have e1 : 2 * κ * a = ((2 * κ - 1) + 1) * a :=
        congrArg (fun x => x * a) (by omega : 2 * κ = (2 * κ - 1) + 1)
      rw [e1, Nat.add_mul, Nat.one_mul]
    have hα1 : 2 ≤ P.α := P.hα2
    have hcoef : (P.α - 1) * P.d = (P.α - 2 * κ) * P.d + (2 * κ - 1) * P.d := by
      have e1 : P.α - 1 = (P.α - 2 * κ) + (2 * κ - 1) := by omega
      rw [e1, Nat.add_mul]
    have hcoef2 : (P.α - 2 * κ) * P.d + (2 * κ - 1) * P.d = (P.α - 1) * P.d := hcoef.symm
    omega
  have hsum : (Finset.range P.d).sum
      (fun i => (2 * κ * a + i - (2 * κ - 1) * b) / P.d) =
      (P.α - 2 * κ) * P.d + P.r := by
    have hC2 : ∀ i, 2 * κ * a + i - (2 * κ - 1) * b =
        ((P.α - 2 * κ) * P.d + P.r) + i := by
      intro i
      omega
    rw [Finset.sum_congr rfl (fun i _ => by rw [hC2 i])]
    exact sum_div_add_range hd P.hr rfl
  unfold descentLen
  rw [Finset.sum_congr rfl (g := fun i =>
    2 * (((2 * κ * a + i - (2 * κ - 1) * b) / P.d) + 1) + 2) (fun i _ => rfl),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hsum]
  simp [Finset.sum_const, Finset.card_range, mul_comm]
  have hb : b = P.α * P.d + P.r := P.hb
  have hcomm : P.d * (P.α - κ * 2) = (P.α - 2 * κ) * P.d := by ring
  have hcomm2 : P.d * ((κ - 1) * 4) = 4 * (κ - 1) * P.d := by ring
  have hαPd : (2 * κ) * P.d ≤ P.α * P.d := Nat.mul_le_mul_right _ hκα
  have hαsplit : P.α * P.d = (P.α - 2 * κ) * P.d + (2 * κ) * P.d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hcomm3 : (2 * κ) * P.d = 2 * (κ * P.d) := by ring
  have hk2 : P.d * ((κ - 1) * 4) ≤ 2 * b := by
    rw [hcomm2]
    calc 4 * (κ - 1) * P.d = 2 * ((2 * (κ - 1)) * P.d) := by ring
      _ ≤ 2 * (P.α * P.d) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ 2 * b := by
          have hb' : P.α * P.d ≤ b := by omega
          omega
  have hk3 : (4 * (κ - 1)) * P.d = 4 * (κ * P.d) - 4 * P.d := by
    have e1 : (κ - 1) * P.d = κ * P.d - P.d := by
      rw [Nat.sub_mul, Nat.one_mul]
    calc (4 * (κ - 1)) * P.d = 4 * ((κ - 1) * P.d) := by ring
      _ = 4 * (κ * P.d - P.d) := by rw [e1]
      _ = 4 * (κ * P.d) - 4 * P.d := Nat.mul_sub 4 _ _
  have hαPd2 : P.α * P.d = P.d * (P.α - κ * 2) + 2 * (κ * P.d) := by omega
  have e1 : (2 : ℕ) * b = 2 * (P.α * P.d) + 2 * P.r := by
    have h := congrArg (fun x => 2 * x) hb
    omega
  have hcomm4 : P.d * ((κ - 1) * 4) = (4 * (κ - 1)) * P.d := by ring
  have hgoal : 2 * ((P.α - 2 * κ) * P.d + P.r) + 4 * P.d + 4 * (κ - 1) * P.d =
      2 * b := by
    have step1 : 2 * ((P.α - 2 * κ) * P.d + P.r) + 4 * P.d + 4 * (κ - 1) * P.d =
        2 * ((P.α - 2 * κ) * P.d + P.r) + 4 * (κ * P.d) := by
      rw [hk3]
      have hκPd : P.d ≤ κ * P.d := by
        conv_lhs => rw [← Nat.one_mul P.d]
        exact Nat.mul_le_mul_right P.d hκ1
      omega
    have step2 : 2 * ((P.α - 2 * κ) * P.d + P.r) + 4 * (κ * P.d) = 2 * b := by
      have e1 : (2 * κ) * P.d = 2 * (κ * P.d) := hcomm3
      omega
    omega
  omega

/-- 下半路径长度总和：`∑_{1≤j≤κ, i<d} len(bkLower κ j i) = 2κb`。 -/
theorem bkLower_length_sum {a b : ℕ} (P : Conj3Params a b) {κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) :
    (Finset.Ico 1 (κ + 1)).sum (fun j => (Finset.range P.d).sum
      (fun i => (bkLower a b P.d κ j i).length)) = 2 * κ * b := by
  induction κ with
  | zero => omega
  | succ κ ih =>
    by_cases hκ0 : κ = 0
    · subst hκ0
      rw [Finset.sum_Ico_succ_top (by omega : (1 : ℕ) ≤ 1)]
      simp
      have h1 : ∀ i ∈ Finset.range P.d,
          (bkLower a b P.d 1 1 i).length = descentLen 1 i a b P.d := by
        intro i _
        simp only [bkLower, if_pos (by omega)]
        exact bkDescent_length
      rw [Finset.sum_congr rfl h1]
      have h := descentLen_sum P (show 1 ≤ 1 by omega) (P.hαge (by omega))
      simpa using h
    · have hκ1' : 1 ≤ κ := by omega
      have ih' := ih hκ1' (by omega)
      have hpeel : (Finset.Ico 1 (κ + 2)).sum (fun j => (Finset.range P.d).sum
          (fun i => (bkLower a b P.d (κ + 1) j i).length)) =
          (Finset.range P.d).sum (fun i => descentLen (κ + 1) i a b P.d) +
          (Finset.Ico 2 (κ + 2)).sum (fun j => (Finset.range P.d).sum
            (fun i => (bkLower a b P.d (κ + 1) j i).length)) := by
        rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ κ + 2)]
        rw [Finset.sum_Ico_succ_top (by omega : (1 : ℕ) ≤ 1)]
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        apply congrArg₂ (· + ·) _ rfl
        apply Finset.sum_congr rfl
        intro i _
        simp only [bkLower, if_pos (by omega : (1 : ℕ) ≤ 1)]
        exact bkDescent_length
      have hexpand : ∀ j ∈ Finset.Ico 2 (κ + 2),
          (Finset.range P.d).sum (fun i => (bkLower a b P.d (κ + 1) j i).length) =
          (Finset.range P.d).sum (fun i => (bkLower a b P.d κ (j - 1) i).length) + 4 * P.d := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hterm : ∀ i ∈ Finset.range P.d,
            (bkLower a b P.d (κ + 1) j i).length =
            (bkLower a b P.d κ (j - 1) i).length + 4 := by
          intro i _
          have hj2 : ¬j ≤ 1 := by omega
          simp only [bkLower, if_neg hj2, List.length_append, List.length_cons,
            List.length_singleton, List.length_nil]
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        simp [Finset.sum_const, Finset.card_range, mul_comm]
      have hregroup : (Finset.Ico 2 (κ + 2)).sum (fun j => (Finset.range P.d).sum
            (fun i => (bkLower a b P.d (κ + 1) j i).length)) =
          (Finset.Ico 1 (κ + 1)).sum (fun j => (Finset.range P.d).sum
            (fun i => (bkLower a b P.d κ j i).length)) + κ * (4 * P.d) := by
        rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
        have hshift : (Finset.Ico 2 (κ + 2)).sum
            (fun j => (Finset.range P.d).sum
              (fun i => (bkLower a b P.d κ (j - 1) i).length)) =
            (Finset.Ico 1 (κ + 1)).sum (fun j => (Finset.range P.d).sum
              (fun i => (bkLower a b P.d κ j i).length)) := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
          apply Finset.sum_congr rfl
          intro x _
          have e1 : 2 + x - 1 = 1 + x := by omega
          rw [e1]
        rw [hshift]
        simp [Finset.sum_const, Nat.card_Ico]
      have hD := descentLen_sum P (show 1 ≤ κ + 1 by omega)
        (show 2 * (κ + 1) ≤ P.α from P.hαge (by omega))
      rw [hpeel, hregroup, ih']
      have hD2 : (Finset.range P.d).sum (fun i => descentLen (κ + 1) i a b P.d) =
          2 * b - 4 * (κ + 1 - 1) * P.d := hD
      have hκd : (4 * (κ + 1 - 1)) * P.d = κ * (4 * P.d) := by
        have e1 : κ + 1 - 1 = κ := by omega
        rw [e1]; ring
      have hle2 : (4 * (κ + 1 - 1)) * P.d ≤ 2 * b := by
        have e1 : κ + 1 - 1 = κ := by omega
        rw [e1]
        have hα : 2 * (κ + 1) ≤ P.α := P.hαge hκ
        have h2 : (2 * (κ + 1)) * P.d ≤ P.α * P.d := Nat.mul_le_mul_right _ hα
        have h3 : P.α * P.d ≤ b := by
          have hb : b = P.α * P.d + P.r := P.hb
          omega
        have e2 : (4 * κ) * P.d = 2 * ((2 * κ) * P.d) := by ring
        have e3 : (2 * κ) * P.d ≤ (2 * (κ + 1)) * P.d := by
          apply Nat.mul_le_mul_right; omega
        omega
      have htrunc : 2 * b - (4 * (κ + 1 - 1)) * P.d =
          2 * b - κ * (4 * P.d) := by rw [hκd]
      have htrunc2 : (2 * b - κ * (4 * P.d)) + κ * (4 * P.d) = 2 * b :=
        Nat.sub_add_cancel (by
          rw [← hκd]
          exact hle2)
      have hgoal : (2 * (κ + 1)) * b = 2 * (κ * b) + 2 * b := by ring
      have hκb : (2 * κ) * b = 2 * (κ * b) := by ring
      have hsum_eq : ((Finset.Ico 2 (κ + 2)).sum (fun j => (Finset.range P.d).sum
            (fun i => (bkLower a b P.d (κ + 1) j i).length))) =
          2 * κ * b + κ * (4 * P.d) := by rw [hregroup, ih']
      omega

/-- 存在性：给定目标残数 `v % d` 与偏移 `c`，存在 `i < d` 使 `(c + i) % d = v % d`。 -/
theorem exists_add_mod_eq {d c v : ℕ} (hd : 0 < d) :
    ∃ i, i < d ∧ (c + i) % d = v % d := by
  haveI : NeZero d := ⟨by omega⟩
  let z : ZMod d := (v : ZMod d) - (c : ZMod d)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  have hcast : ((c + z.val : ℕ) : ZMod d) = (v : ZMod d) := by
    push_cast
    simp [z]
  have h := (ZMod.natCast_eq_natCast_iff (c + z.val) v d).mp hcast
  exact h

/-- 下降段成员（w 形）：`wL ≤ v ≤ u` 且同余类相同时 v 在下降段中。 -/
theorem mem_bkDescent_of_wform {a b : ℕ} (P : Conj3Params a b) {κ i v : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hi : i < P.d)
    (hmod : (2 * κ * a + i) % P.d = v % P.d)
    (hvle : v ≤ 2 * κ * a + i)
    (hvge : (2 * κ * a + i) - descentL κ i a b P.d * P.d ≤ v) :
    v ∈ bkDescent κ i a b P.d := by
  have hd : 0 < P.d := P.hdpos
  have hbpos : 0 < b := by
    have hbe : b = a + P.d := P.hb_eq
    omega
  have hC : (2 * κ - 1) * b ≤ 2 * κ * a + i := by
    have h := P.h2κa_ge hκ hκ1
    omega
  have hT : 1 ≤ (2 * κ - 1) * b := Nat.mul_pos (by omega) hbpos
  obtain ⟨⟨hw1, hw2⟩, -, -⟩ := descentL_bounds hd hT hC
  have hLd : descentL κ i a b P.d * P.d ≤ 2 * κ * a + i := by
    have h4 : (2 * κ - 1) * b ≥ b := Nat.le_mul_of_pos_left b (by omega)
    have h5 : P.d < b := by
      have hbe : b = a + P.d := P.hb_eq
      have ha : 0 < a := by
        have h := P.ha_ge hκ hκ1
        have h6 : (2 * κ - 1) * P.d ≥ 1 := Nat.mul_pos (by omega) hd
        omega
      omega
    omega
  have hdvd : P.d ∣ (2 * κ * a + i) - v := by
    have h := (Nat.modEq_iff_dvd' hvle).mp hmod.symm
    exact h
  obtain ⟨t, ht⟩ := hdvd
  have ht2 : (2 * κ * a + i) - v = t * P.d := by rw [ht, Nat.mul_comm]
  apply mem_descentStep
  refine Or.inl ⟨t, ?_, ?_⟩
  · have h1 : (2 * κ * a + i) - t * P.d = v := by omega
    have hwL : (2 * κ * a + i) - descentL κ i a b P.d * P.d ≤ v := hvge
    have hcan : (2 * κ * a + i) - descentL κ i a b P.d * P.d +
        descentL κ i a b P.d * P.d = 2 * κ * a + i :=
      Nat.sub_add_cancel hLd
    have hcan2 : (2 * κ * a + i) - t * P.d + t * P.d = 2 * κ * a + i :=
      Nat.sub_add_cancel (by omega)
    have h4 : t * P.d ≤ descentL κ i a b P.d * P.d := by omega
    have h5 : t ≤ descentL κ i a b P.d := by
      by_contra hcon
      push_neg at hcon
      have h6 : (descentL κ i a b P.d + 1) * P.d ≤ t * P.d :=
        Nat.mul_le_mul_right _ hcon
      have h7 : descentL κ i a b P.d * P.d + P.d ≤ t * P.d := by
        have e1 : (descentL κ i a b P.d + 1) * P.d =
            descentL κ i a b P.d * P.d + P.d := by ring
        omega
      omega
    exact h5
  · have h2 : (2 * κ * a + i) - v = t * P.d := by rw [ht, Nat.mul_comm]
    omega

/-- 下降段成员（-b 形）。 -/
theorem mem_bkDescent_of_mform {a b : ℕ} (P : Conj3Params a b) {κ i v : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hi : i < P.d)
    (hmod : (2 * κ * a + i) % P.d = (v + b) % P.d)
    (hvle : v + b ≤ 2 * κ * a + i)
    (hvgt : (2 * κ * a + i) - descentL κ i a b P.d * P.d < v + b) :
    v ∈ bkDescent κ i a b P.d := by
  have hd : 0 < P.d := P.hdpos
  have hdvd : P.d ∣ (2 * κ * a + i) - (v + b) := by
    have h := (Nat.modEq_iff_dvd' hvle).mp hmod.symm
    exact h
  obtain ⟨t, ht⟩ := hdvd
  apply mem_descentStep
  refine Or.inr (Or.inl ⟨t, ?_, ?_⟩)
  · have h2 : (2 * κ * a + i) - (v + b) = t * P.d := by rw [ht, Nat.mul_comm]
    have h3 : t * P.d < descentL κ i a b P.d * P.d := by omega
    by_contra hcon
    push_neg at hcon
    have h4 : descentL κ i a b P.d * P.d ≤ t * P.d := Nat.mul_le_mul_right _ hcon
    omega
  · have h2 : (2 * κ * a + i) - (v + b) = t * P.d := by rw [ht, Nat.mul_comm]
    have hble : v + b ≤ 2 * κ * a + i := hvle
    have e1 : (2 * κ * a + i) - t * P.d - b = v := by omega
    exact e1.symm ▸ rfl

/-- 末端减 b 仍在路径中（第二末元素）。 -/
theorem getLast_sub_mem_bkLower {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ κ) (hi : i < P.d) :
    (bkLower a b P.d κ j i).getLast?.getD 0 - b ∈ bkLower a b P.d κ j i := by
  induction κ with
  | zero => omega
  | succ κ ih =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp only [bkLower, if_pos hj]
      have hlast := bkDescent_getLast_step (κ := κ + 1) (i := i) (a := a) (b := b) (d := P.d)
      rw [bkDescent, descentStep_getLast] at hlast ⊢
      rw [hlast]
      simp only [Option.getD_some]
      apply mem_descentStep
      exact Or.inl ⟨descentL (κ + 1) i a b P.d, le_refl _, by omega⟩
    · have hj2 : ¬j ≤ 1 := hj
      have hlast : (bkLower a b P.d (κ + 1) j i).getLast? =
          some ((bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b) := by
        simp only [bkLower, if_neg hj2]
        rw [List.getLast?_append_of_ne_nil]
        · simp
        · simp
      rw [hlast]
      simp only [Option.getD_some]
      have hsub : (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b - b =
          (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a := by omega
      rw [hsub]
      simp [bkLower, if_neg hj2]

/-- 覆盖（surj）：`[0, 2κb)` 中每点在某条下半路径中。 -/
theorem bkPath_cover_surj {a b : ℕ} (P : Conj3Params a b) {κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) :
    ∀ v, v < 2 * κ * b → ∃ j i, 1 ≤ j ∧ j ≤ κ ∧ i < P.d ∧
      v ∈ bkLower a b P.d κ j i := by
  induction κ with
  | zero =>
    intro v hv
    exfalso
    omega
  | succ κ ih =>
    intro v hv
    have hd : 0 < P.d := P.hdpos
    have hbpos : 0 < b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    by_cases hlt : v < 2 * κ * b
    · -- IH 嵌入到 j+1 层
      by_cases hκ0 : κ = 0
      · subst hκ0
        exfalso
        simp at hlt
      · obtain ⟨j0, i0, hj01, hj0κ, hi0, hvmem⟩ :=
          ih (by omega) (by omega) v hlt
        refine ⟨j0 + 1, i0, by omega, by omega, hi0, ?_⟩
        have hj2 : ¬j0 + 1 ≤ 1 := by omega
        simp only [bkLower, if_neg hj2, List.mem_append, List.mem_cons,
          List.mem_singleton, List.mem_nil_iff, or_false]
        exact Or.inl (Or.inr hvmem)
    · -- 顶层区间 [2κb, 2(κ+1)b)
      have hvge : 2 * κ * b ≤ v := by omega
      have hCK : ∀ i : ℕ, (2 * (κ + 1) - 1) * b ≤ 2 * (κ + 1) * a + i := by
        intro i
        have h := P.h2κa_ge hκ (by omega)
        omega
      have hTK : 1 ≤ (2 * (κ + 1) - 1) * b := Nat.mul_pos (by omega) hbpos
      by_cases hvE : 2 * (κ + 1) * a ≤ v
      · -- E 块：头/尾（mate）论证
        set j0 := (v - 2 * (κ + 1) * a) / P.d + 1 with hj0_def
        set p := (v - 2 * (κ + 1) * a) % P.d with hp_def
        have hdecomp : v = 2 * (κ + 1) * a + (j0 - 1) * P.d + p := by
          have h := Nat.div_add_mod (v - 2 * (κ + 1) * a) P.d
          have hj0m1 : j0 - 1 = (v - 2 * (κ + 1) * a) / P.d := by rw [hj0_def, Nat.add_sub_cancel]
          have e2 : (j0 - 1) * P.d = P.d * ((v - 2 * (κ + 1) * a) / P.d) := by
            rw [hj0m1, Nat.mul_comm]
          omega
        have hj0le : j0 ≤ 2 * (κ + 1) := by
          have h1 : v - 2 * (κ + 1) * a < 2 * (κ + 1) * P.d := by
            have e1 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
              have hmul := congrArg (fun x => 2 * (κ + 1) * x) P.hb_eq
              have hdist : 2 * (κ + 1) * (a + P.d) =
                  2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
              omega
            omega
          have h2 : (v - 2 * (κ + 1) * a) / P.d < 2 * (κ + 1) := by
            rw [Nat.div_lt_iff_lt_mul hd]
            omega
          omega
        have hp_lt : p < P.d := Nat.mod_lt _ hd
        have hj01 : 1 ≤ j0 := by
          rw [hj0_def]
          exact Nat.le_add_left 1 _
        by_cases hj0K : j0 ≤ κ + 1
        · refine ⟨j0, p, hj01, hj0K, hp_lt, ?_⟩
          have hhead : (bkLower a b P.d (κ + 1) j0 p).head? =
              some (2 * (κ + 1) * a + (j0 - 1) * P.d + p) :=
            bkLower_head (show 1 ≤ κ + 1 by omega) hj01 hj0K
          have hhead2 : (bkLower a b P.d (κ + 1) j0 p).head? = some v := by
            rw [hhead, hdecomp]
          have hne := bkLower_ne (a := a) (b := b) (d := P.d) (κ := κ + 1)
            (j := j0) (i := p) (by omega)
          obtain ⟨y, ys, hly⟩ := List.exists_cons_of_ne_nil hne
          rw [hly] at hhead2
          simp at hhead2
          rw [hly, ← hhead2]
          exact List.mem_cons_self
        · have hjgt : κ + 1 < j0 := by omega
          set j' := 2 * (κ + 1) + 1 - j0 with hj'_def
          set p' := (p + P.d - P.r) % P.d with hp'_def
          have hj'1 : 1 ≤ j' := by omega
          have hj'K : j' ≤ κ + 1 := by omega
          have hp'_lt : p' < P.d := Nat.mod_lt _ hd
          refine ⟨j', p', hj'1, hj'K, hp'_lt, ?_⟩
          have hlast := bkLower_getLast P (show 1 ≤ κ + 1 by omega) hκ hj'1 hj'K hp'_lt
          have hcoef : 2 * (κ + 1) - j' = j0 - 1 := by omega
          have hmod2 : (p' + P.r) % P.d = p := mod_shift_inv hp_lt P.hr
          rw [hcoef, hmod2] at hlast
          have hne := bkLower_ne (a := a) (b := b) (d := P.d) (κ := κ + 1)
            (j := j') (i := p') (by omega)
          have hmem : (bkLower a b P.d (κ + 1) j' p').getLast hne ∈
              bkLower a b P.d (κ + 1) j' p' := List.getLast_mem hne
          have hget : (bkLower a b P.d (κ + 1) j' p').getLast hne = v := by
            have h1 : (bkLower a b P.d (κ + 1) j' p').getLast? =
                some ((bkLower a b P.d (κ + 1) j' p').getLast hne) :=
              List.getLast?_eq_some_getLast hne
            rw [hlast, ← hdecomp] at h1
            exact Option.some.inj h1.symm
          rwa [hget] at hmem
      · -- v < 2(κ+1)a：下降段三种形态
        have hvlt : v < 2 * (κ + 1) * a := by omega
        obtain ⟨iw, hiw, hmodw⟩ :=
          exists_add_mod_eq (c := 2 * (κ + 1) * a) (v := v) hd
        have hw2w := (descentL_bounds (κ := κ + 1) (i := iw) hd hTK (hCK iw)).1.2
        by_cases hA : (2 * (κ + 1) * a + iw) -
            descentL (κ + 1) iw a b P.d * P.d ≤ v
        · refine ⟨1, iw, by omega, by omega, hiw, ?_⟩
          have hmem := mem_bkDescent_of_wform P (show 1 ≤ κ + 1 by omega) hκ hiw
            hmodw (by omega) hA
          simpa only [bkLower, if_pos (by omega : (1:ℕ) ≤ 1)] using hmem
        · obtain ⟨ib, hib, hmodb⟩ :=
            exists_add_mod_eq (c := 2 * (κ + 1) * a) (v := v + b) hd
          have hw2b := (descentL_bounds (κ := κ + 1) (i := ib) hd hTK (hCK ib)).1.2
          by_cases hvble : v + b ≤ 2 * (κ + 1) * a + ib
          · refine ⟨1, ib, by omega, by omega, hib, ?_⟩
            have hvgt : (2 * (κ + 1) * a + ib) -
                descentL (κ + 1) ib a b P.d * P.d < v + b := by
              have e1 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
                have hmul := congrArg (fun x => 2 * (κ + 1) * x) P.hb_eq
                have hdist : 2 * (κ + 1) * (a + P.d) =
                    2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
                omega
              have hcoef1 : (2 * (κ + 1) - 1) * b = (2 * κ + 1) * b := by
                congr 1
              have e2 : (2 * κ + 1) * b = 2 * κ * b + b := by ring
              omega
            have hmem := mem_bkDescent_of_mform P (show 1 ≤ κ + 1 by omega) hκ hib
              hmodb hvble hvgt
            simpa only [bkLower, if_pos (by omega : (1:ℕ) ≤ 1)] using hmem
          · -- 子情形 C：U = v+b 的 E 块论证
            have hUge : 2 * (κ + 1) * a ≤ v + b := by omega
            have hUlt : v + b < 2 * (κ + 1) * b := by
              by_contra hcon
              push_neg at hcon
              have e1 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
                have hmul := congrArg (fun x => 2 * (κ + 1) * x) P.hb_eq
                have hdist : 2 * (κ + 1) * (a + P.d) =
                    2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
                omega
              have hcoef1 : (2 * (κ + 1) - 1) * b = (2 * κ + 1) * b := by
                congr 1
              have hBL : v < (2 * (κ + 1) - 1) * b := by
                have := hw2w
                omega
              have e2 : (2 * (κ + 1)) * b = (2 * κ + 1) * b + b := by ring
              omega
            set jU := (v + b - 2 * (κ + 1) * a) / P.d + 1 with hjU_def
            set pU := (v + b - 2 * (κ + 1) * a) % P.d with hpU_def
            have hUdecomp : v + b = 2 * (κ + 1) * a + (jU - 1) * P.d + pU := by
              have h := Nat.div_add_mod (v + b - 2 * (κ + 1) * a) P.d
              have hjUm1 : jU - 1 = (v + b - 2 * (κ + 1) * a) / P.d := by rw [hjU_def, Nat.add_sub_cancel]
              have e2 : (jU - 1) * P.d = P.d * ((v + b - 2 * (κ + 1) * a) / P.d) := by
                rw [hjUm1, Nat.mul_comm]
              omega
            have hpU_lt : pU < P.d := Nat.mod_lt _ hd
            have hjUle : jU ≤ 2 * (κ + 1) := by
              have h1 : v + b - 2 * (κ + 1) * a < 2 * (κ + 1) * P.d := by
                have e1 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
                  have hmul := congrArg (fun x => 2 * (κ + 1) * x) P.hb_eq
                  have hdist : 2 * (κ + 1) * (a + P.d) =
                      2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
                  omega
                omega
              have h2 : (v + b - 2 * (κ + 1) * a) / P.d < 2 * (κ + 1) := by
                rw [Nat.div_lt_iff_lt_mul hd]
                omega
              omega
            have hjU2 : 2 ≤ jU := by
              have hdvd : P.d ∣ (v + b) - (2 * (κ + 1) * a + ib) := by
                have h := (Nat.modEq_iff_dvd' (show 2 * (κ + 1) * a + ib ≤ v + b by omega)).mp
                  hmodb
                exact h
              obtain ⟨m, hm⟩ := hdvd
              have hm1 : 1 ≤ m := by
                by_contra hcon
                push_neg at hcon
                have hm0 : m = 0 := by omega
                subst hm0
                simp at hm
                omega
              have hge : (v + b - 2 * (κ + 1) * a) ≥ P.d := by
                have e1 : (v + b) - (2 * (κ + 1) * a + ib) = m * P.d := by
                  rw [hm, Nat.mul_comm]
                have hibd : ib < P.d := hib
                have hle1 : P.d ≤ m * P.d := Nat.le_mul_of_pos_left _ hm1
                omega
              have h2 : (v + b - 2 * (κ + 1) * a) / P.d ≥ 1 :=
                (Nat.one_le_div_iff hd).mpr hge
              omega
            by_cases hjUK : jU ≤ κ + 1
            · -- 配对第二元素
              refine ⟨jU, pU, by omega, hjUK, hpU_lt, ?_⟩
              have hjU2' : ¬jU ≤ 1 := by omega
              have hpair : (2 * (κ + 1) * a + (jU - 1) * P.d + pU) - b = v := by
                omega
              simp only [bkLower, if_neg hjU2', List.mem_append, List.mem_cons,
                List.mem_singleton, List.mem_nil_iff, or_false]
              exact Or.inl (Or.inl (Or.inr hpair.symm))
            · -- mate 第二末元素
              have hjUgt : κ + 1 < jU := by omega
              set j' := 2 * (κ + 1) + 1 - jU with hj'_def
              set p' := (pU + P.d - P.r) % P.d with hp'_def
              have hj'1 : 1 ≤ j' := by omega
              have hj'K : j' ≤ κ + 1 := by omega
              have hp'_lt : p' < P.d := Nat.mod_lt _ hd
              refine ⟨j', p', hj'1, hj'K, hp'_lt, ?_⟩
              have hlast := bkLower_getLast P (show 1 ≤ κ + 1 by omega) hκ
                hj'1 hj'K hp'_lt
              have hcoef : 2 * (κ + 1) - j' = jU - 1 := by omega
              have hmod2 : (p' + P.r) % P.d = pU := mod_shift_inv hpU_lt P.hr
              rw [hcoef, hmod2] at hlast
              have hget : (bkLower a b P.d (κ + 1) j' p').getLast?.getD 0 = v + b := by
                rw [hlast]
                simp [hUdecomp]
              have hmem := getLast_sub_mem_bkLower P (show 1 ≤ κ + 1 by omega) hκ
                hj'1 hj'K hp'_lt
              rw [hget] at hmem
              have hsub : v + b - b = v := by omega
              rwa [hsub] at hmem

/-- 分区覆盖：下半路径族两两不交且并为 `[0, 2κb)`。 -/
theorem bkPath_cover {a b : ℕ} (P : Conj3Params a b) {κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) :
    (∀ v, v < 2 * κ * b → ∃ j i, 1 ≤ j ∧ j ≤ κ ∧ i < P.d ∧
      v ∈ bkLower a b P.d κ j i) ∧
    (∀ j₁ i₁ j₂ i₂, 1 ≤ j₁ → j₁ ≤ κ → 1 ≤ j₂ → j₂ ≤ κ → i₁ < P.d → i₂ < P.d →
      (∃ x, x ∈ bkLower a b P.d κ j₁ i₁ ∧ x ∈ bkLower a b P.d κ j₂ i₂) →
      j₁ = j₂ ∧ i₁ = i₂) := by
  have hsurj := bkPath_cover_surj P hκ1 hκ
  refine ⟨hsurj, ?_⟩
  -- 拼接列表计数得不交
  set L := (Finset.Ico 1 (κ + 1)).toList.flatMap
    (fun j => (List.range P.d).flatMap (fun i => bkLower a b P.d κ j i)) with hL_def
  have hlen : L.length = 2 * κ * b := by
    rw [hL_def, List.length_flatMap]
    have h1 : ((Finset.Ico 1 (κ + 1)).toList.map
        (fun j => ((List.range P.d).flatMap (fun i => bkLower a b P.d κ j i)).length)).sum =
        (Finset.Ico 1 (κ + 1)).sum (fun j => (Finset.range P.d).sum
          (fun i => (bkLower a b P.d κ j i).length)) := by
      have hbridge : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
          (s.toList.map f).sum = s.sum f := by
        intro s f
        have hperm : List.Perm (s.toList.map f) (s.val.map f).toList := by
          rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Finset.coe_toList]
        rw [Finset.sum, ← Multiset.sum_toList]
        exact hperm.sum_eq
      rw [hbridge]
      apply Finset.sum_congr rfl
      intro j _
      rw [List.length_flatMap]
      have hbridge2 : ((List.range P.d).map (fun i => (bkLower a b P.d κ j i).length)).sum =
          (Finset.range P.d).sum (fun i => (bkLower a b P.d κ j i).length) := by
        have hperm : List.Perm ((List.range P.d).map (fun i => (bkLower a b P.d κ j i).length))
            ((Finset.range P.d).val.map (fun i => (bkLower a b P.d κ j i).length)).toList := by
          rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe]
          congr 1
        rw [Finset.sum, ← Multiset.sum_toList]
        exact hperm.sum_eq
      exact hbridge2
    rw [h1]
    exact bkLower_length_sum P hκ1 hκ
  have hsurjL : ∀ v, v < 2 * κ * b → v ∈ L := by
    intro v hv
    obtain ⟨j, i, hj1, hjκ, hi, hvmem⟩ := hsurj v hv
    rw [hL_def, List.mem_flatMap]
    refine ⟨j, ?_, ?_⟩
    · rw [Finset.mem_toList, Finset.mem_Ico]
      omega
    · rw [List.mem_flatMap]
      exact ⟨i, List.mem_range.mpr hi, hvmem⟩
  have hnodup : L.Nodup := nodup_of_length_surj hlen hsurjL
  rw [hL_def, List.nodup_flatMap] at hnodup
  obtain ⟨houter_nodup, houter_pair⟩ := hnodup
  intro j₁ i₁ j₂ i₂ hj11 hj1κ hj21 hj2κ hi1 hi2 hne
  obtain ⟨x, hx1, hx2⟩ := hne
  by_cases hjeq : j₁ = j₂
  · subst hjeq
    -- 内层不交
    have hmem1 : x ∈ (List.range P.d).flatMap (fun i => bkLower a b P.d κ j₁ i) := by
      rw [List.mem_flatMap]
      exact ⟨i₁, List.mem_range.mpr hi1, hx1⟩
    have hmem2 : x ∈ (List.range P.d).flatMap (fun i => bkLower a b P.d κ j₁ i) := by
      rw [List.mem_flatMap]
      exact ⟨i₂, List.mem_range.mpr hi2, hx2⟩
    have hdisj := houter_nodup j₁ (by
      rw [Finset.mem_toList, Finset.mem_Ico]
      omega)
    rw [List.nodup_flatMap] at hdisj
    obtain ⟨-, hpair⟩ := hdisj
    by_cases hieq : i₁ = i₂
    · exact ⟨rfl, hieq⟩
    · exfalso
      have hmemj : j₁ ∈ (Finset.Ico 1 (κ + 1)).toList := by
        rw [Finset.mem_toList, Finset.mem_Ico]
        omega
      have hd : Function.onFun List.Disjoint
          (fun i => bkLower a b P.d κ j₁ i) i₁ i₂ :=
        List.Pairwise.forall hpair (List.mem_range.mpr hi1) (List.mem_range.mpr hi2) hieq
      exact hd hx1 hx2
  · exfalso
    have hmemj1 : j₁ ∈ (Finset.Ico 1 (κ + 1)).toList := by
      rw [Finset.mem_toList, Finset.mem_Ico]
      omega
    have hmemj2 : j₂ ∈ (Finset.Ico 1 (κ + 1)).toList := by
      rw [Finset.mem_toList, Finset.mem_Ico]
      omega
    have hd : Function.onFun List.Disjoint
        (fun j => (List.range P.d).flatMap (fun i => bkLower a b P.d κ j i)) j₁ j₂ :=
      List.Pairwise.forall houter_pair hmemj1 hmemj2 hjeq
    have hx1' : x ∈ (List.range P.d).flatMap (fun i => bkLower a b P.d κ j₁ i) := by
      rw [List.mem_flatMap]
      exact ⟨i₁, List.mem_range.mpr hi1, hx1⟩
    have hx2' : x ∈ (List.range P.d).flatMap (fun i => bkLower a b P.d κ j₂ i) := by
      rw [List.mem_flatMap]
      exact ⟨i₂, List.mem_range.mpr hi2, hx2⟩
    exact hd hx1' hx2'

theorem bkPath_cover_k {a b : ℕ} (P : Conj3Params a b) :
    (∀ v, v < 2 * P.k * b → ∃ j i, 1 ≤ j ∧ j ≤ P.k ∧ i < P.d ∧
      v ∈ bkLower a b P.d P.k j i) ∧
    (∀ j₁ i₁ j₂ i₂, 1 ≤ j₁ → j₁ ≤ P.k → 1 ≤ j₂ → j₂ ≤ P.k → i₁ < P.d → i₂ < P.d →
      (∃ x, x ∈ bkLower a b P.d P.k j₁ i₁ ∧ x ∈ bkLower a b P.d P.k j₂ i₂) →
      j₁ = j₂ ∧ i₁ = i₂) :=
  bkPath_cover P P.hk1 (le_refl _)

theorem bkPath_disjoint_cover {a b : ℕ} (P : Conj3Params a b) {κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) :
    (∀ v, v < 2 * κ * b → ∃ j i, 1 ≤ j ∧ j ≤ κ ∧ i < P.d ∧
      v ∈ bkLower a b P.d κ j i) ∧
    (∀ j₁ i₁ j₂ i₂, 1 ≤ j₁ → j₁ ≤ κ → 1 ≤ j₂ → j₂ ≤ κ → i₁ < P.d → i₂ < P.d →
      (∃ x, x ∈ bkLower a b P.d κ j₁ i₁ ∧ x ∈ bkLower a b P.d κ j₂ i₂) →
      j₁ = j₂ ∧ i₁ = i₂) :=
  bkPath_cover P hκ1 hκ

end Leaper
