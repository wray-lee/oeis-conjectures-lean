import Proofs.EJC_28_3_P12_General
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Pointwise.Stabilizer

/-! GroupSC 第一阶段的基础定义与接口。 -/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

/-! ### 定义 -/

section Defs

variable {G : Type*} [AddCommGroup G]

/-- 纸面稿 `Φ(n)`：`n` 的 `b` 进制数字（不含前导零）上取 `φ` 之和。
`φ : ℕ → G` 只在 `a < b` 处有意义，其余取值不影响任何定义（见 `Phi_congr`）。 -/
def Phi (b : ℕ) (φ : ℕ → G) (n : ℕ) : G := ((Nat.digits b n).map φ).sum

/-- `H = ⟨φ(A_b)⟩`，`A_b = {0, …, b-1}`。 -/
def Hgen (b : ℕ) (φ : ℕ → G) : AddSubgroup G :=
  AddSubgroup.closure (φ '' Set.Iio b)

/-- `U = S ∩ H`。 -/
def Utar (b : ℕ) (φ : ℕ → G) (S : Set G) : Set G := S ∩ (Hgen b φ : Set G)

/-- `K = {h ∈ H : U + h = U}`（作为 `G` 的子群）。 -/
def Kstab (b : ℕ) (φ : ℕ → G) (S : Set G) : AddSubgroup G :=
  AddAction.stabilizer G (Utar b φ S) ⊓ Hgen b φ

/-- `c = [H : K]`。 -/
noncomputable def cIdx (b : ℕ) (φ : ℕ → G) (S : Set G) : ℕ :=
  (Kstab b φ S).relIndex (Hgen b φ)

/-- `t = |U| / |K|`（自然数除法；`U ≠ ∅` 时 `U` 是 `K` 的若干陪集之并，故整除）。 -/
noncomputable def tCnt (b : ℕ) (φ : ℕ → G) (S : Set G) : ℕ :=
  Nat.card (Utar b φ S) / Nat.card (Kstab b φ S)

/-- `X = {n : Φ(n) ∈ S}`。 -/
def XG (b : ℕ) (φ : ℕ → G) (S : Set G) : Set ℕ := {n | Phi b φ n ∈ S}

/-- 词集 `{w : val_b(w) ∈ m X + r}`，与 `EJC28P12.L` 同形。 -/
def LG (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) : Set (List (Fin b)) :=
  {w | ∃ n ∈ XG b φ S, val b w = m * n + r}

/-- 接口：`K` 的成员刻画，与纸面稿 `K = {h ∈ H : U + h = U}` 一致。 -/
lemma mem_Kstab_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (h : G) :
    h ∈ Kstab b φ S ↔
      h ∈ Hgen b φ ∧ ∀ g, h + g ∈ Utar b φ S ↔ g ∈ Utar b φ S := by
  rw [Kstab, AddSubgroup.mem_inf, AddAction.mem_stabilizer_set, and_comm]
  simp only [vadd_eq_add]

/-- 接口：`K ≤ H`。 -/
lemma Kstab_le_Hgen (b : ℕ) (φ : ℕ → G) (S : Set G) : Kstab b φ S ≤ Hgen b φ := by
  exact inf_le_right

/-- 接口：`c · |K| = |H|`，即 `c = [H : K]`。 -/
lemma cIdx_mul_card (b : ℕ) (φ : ℕ → G) (S : Set G) :
    cIdx b φ S * Nat.card (Kstab b φ S) = Nat.card (Hgen b φ) := by
  have h := AddSubgroup.relIndex_mul_card (Kstab b φ S) (Hgen b φ)
  rwa [inf_eq_left.2 (Kstab_le_Hgen b φ S)] at h

/-- 接口：`φ` 在 `A_b` 之外的取值不影响 `Φ`。 -/
lemma Phi_congr {b : ℕ} (hb : 2 ≤ b) {φ ψ : ℕ → G} (h : ∀ a < b, φ a = ψ a) (n : ℕ) :
    Phi b φ n = Phi b ψ n := by
  unfold Phi
  congr 1
  exact List.map_congr_left fun d hd => h d (Nat.digits_lt_base (by omega) hd)

variable [Finite G]

/-- 接口：`t = 1` 当且仅当 `U` 是 `K` 的单个陪集。 -/
lemma tCnt_eq_one_iff (b : ℕ) (φ : ℕ → G) (S : Set G) :
    tCnt b φ S = 1 ↔ ∃ a : G, Utar b φ S = a +ᵥ (Kstab b φ S : Set G) := by
  classical
  constructor
  · intro ht
    let K := Kstab b φ S
    let U := Utar b φ S
    have htranslate (a : G) : Nat.card (a +ᵥ (K : Set G)) = Nat.card K := by
      have he : a +ᵥ (K : Set G) = (fun x => x + a) '' (K : Set G) := by
        ext x
        simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, add_comm]
      rw [he, Nat.card_image_of_injective (fun x y h => add_right_cancel h)]
      change Nat.card (K : Set G) = Nat.card K
      exact Nat.card_coe_set_eq _
    have htranslate' (a : G) : (a +ᵥ (K : Set G)).ncard = Nat.card K := htranslate a
    have hsub (a : G) (ha : a ∈ U) : a +ᵥ (K : Set G) ⊆ U := by
      rintro x ⟨k, hk, rfl⟩
      change a + k ∈ U
      rw [add_comm]
      exact ((mem_Kstab_iff b φ S k).1 hk).2 a |>.mpr
        (by simpa only [add_zero] using ha)
    have hKpos : 0 < Nat.card K :=
      Nat.card_pos_iff.2 ⟨Set.nonempty_coe_sort.mpr ⟨0, K.zero_mem⟩, inferInstance⟩
    have hdiv : Nat.card U / Nat.card K = 1 := ht
    have hUne : U.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hdiv
      simp at hdiv
    obtain ⟨a0, ha0⟩ := hUne
    have hUfin : U.Finite := Set.toFinite U
    have hle : Nat.card K ≤ Nat.card U := by
      rw [← htranslate a0]
      exact Nat.card_mono hUfin (hsub a0 ha0)
    have hlt : Nat.card U < 2 * Nat.card K := by
      have hdecomp := Nat.div_add_mod (Nat.card U) (Nat.card K)
      rw [hdiv, mul_one] at hdecomp
      have hmod : Nat.card U % Nat.card K < Nat.card K := Nat.mod_lt _ hKpos
      have heq : Nat.card U = Nat.card K + Nat.card U % Nat.card K := hdecomp.symm
      rw [heq]
      have hlt' : Nat.card K + Nat.card U % Nat.card K < Nat.card K + Nat.card K :=
        Nat.add_lt_add_left hmod _
      simpa [two_mul] using hlt'
    have hUtar : U = a0 +ᵥ (K : Set G) := by
      apply Set.Subset.antisymm _ (hsub a0 ha0)
      intro x hxU
      by_contra hnot
      have hdiff : x - a0 ∉ K := by
        intro hd
        apply hnot
        refine Set.mem_vadd_set.mpr ⟨x - a0, hd, ?_⟩
        change a0 + (x - a0) = x
        abel
      have hdisj : Disjoint (a0 +ᵥ (K : Set G)) (x +ᵥ (K : Set G)) := by
        rw [Set.disjoint_left]
        intro y hy0 hy1
        obtain ⟨k, hk, rfl⟩ := hy0
        obtain ⟨k', hk', hkk⟩ := hy1
        simp only [vadd_eq_add] at hkk
        have he : x - a0 = k - k' := by
          apply add_left_cancel (a := a0)
          calc
            a0 + (x - a0) = x := by abel
            _ = (a0 + k) - k' := by
              have hh : x = a0 + k - k' := by rw [← hkk]; abel
              exact hh
            _ = a0 + (k - k') := by abel
        exact hdiff (by rw [he]; exact K.sub_mem hk hk')
      have hunion : (a0 +ᵥ (K : Set G)) ∪ (x +ᵥ (K : Set G)) ⊆ U :=
        Set.union_subset (hsub a0 ha0) (hsub x hxU)
      have hc : ((a0 +ᵥ (K : Set G)) ∪ (x +ᵥ (K : Set G))).ncard ≤ U.ncard :=
        Set.ncard_le_ncard hunion hUfin
      rw [Set.ncard_union_eq hdisj, htranslate', htranslate'] at hc
      have hc' : Nat.card K + Nat.card K ≤ Nat.card U := hc
      have htwo : 2 * Nat.card K ≤ Nat.card U := by omega
      exact absurd htwo (not_le_of_gt hlt)
    exact ⟨a0, hUtar⟩
  · rintro ⟨a, ha⟩
    unfold tCnt
    rw [ha]
    have hKpos : 0 < Nat.card (Kstab b φ S) :=
      Nat.card_pos_iff.2 ⟨Set.nonempty_coe_sort.mpr ⟨0, (Kstab b φ S).zero_mem⟩, inferInstance⟩
    have hcard : Nat.card (a +ᵥ (Kstab b φ S : Set G)) = Nat.card (Kstab b φ S) := by
      have he : a +ᵥ (Kstab b φ S : Set G) =
          (fun x => x + a) '' (Kstab b φ S : Set G) := by
        ext x
        simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, add_comm]
      rw [he, Nat.card_image_of_injective (fun x y h => add_right_cancel h)]
      change Nat.card (Kstab b φ S : Set G) = Nat.card (Kstab b φ S)
      exact Nat.card_coe_set_eq _
    rw [hcard]
    exact Nat.div_self hKpos

end Defs

/-! ### 第一阶段：定理 A（t = 1）与 U = ∅ -/

section Empty

variable {G : Type*} [AddCommGroup G]

/-- `U = ∅`：`X = ∅`，唯一的左商是空集。结论与 `m r` 无关，也不需要 `Finite G`、`φ 0 = 0`，
故比纸面稿 (0.1) 的 `U = ∅` 分支略强。 -/
theorem sc_LG_empty (b : ℕ) (φ : ℕ → G) (S : Set G) (hb : 2 ≤ b)
    (hU : Utar b φ S = ∅) (m r : ℕ) :
    sc (LG b φ S m r) = 1 := by
  have hLG : LG b φ S m r = ∅ := by
    ext w
    simp only [LG, XG, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, hn, -⟩
    have hmem : Phi b φ n ∈ Hgen b φ := AddSubgroup.list_sum_mem _ fun x hx => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact AddSubgroup.subset_closure ⟨d, Nat.digits_lt_base (by omega) hd, rfl⟩
    have : Phi b φ n ∈ Utar b φ S := ⟨hn, hmem⟩
    rw [hU] at this
    exact this
  rw [hLG]
  have hr : (Set.range fun w : List (Fin b) =>
      {v : List (Fin b) | w ++ v ∈ (∅ : Set (List (Fin b)))}) = {∅} := by
    ext s
    simp only [Set.mem_range, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.ofPred_false]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨[], h.symm⟩⟩
  unfold sc
  rw [hr]
  exact Nat.card_unique

end Empty

section Helpers

variable {G : Type*} [AddCommGroup G]

/-- Phi 总落在 H 中。 -/
lemma Phi_mem_Hgen (b : ℕ) (φ : ℕ → G) (n : ℕ) (hb : 2 ≤ b) :
    Phi b φ n ∈ Hgen b φ := by
  apply AddSubgroup.list_sum_mem
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact AddSubgroup.subset_closure ⟨d, Nat.digits_lt_base (by omega) hd, rfl⟩

/-- Utar 是 H 的子集。 -/
lemma Utar_subset_Hgen (b : ℕ) (φ : ℕ → G) (S : Set G) :
    Utar b φ S ⊆ Hgen b φ := Set.inter_subset_right

/-- 有限群中 Utar 有限。 -/
lemma finite_Utar [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) :
    (Utar b φ S).Finite := Set.toFinite _

/-- u - u' 属于 K 时，平移保持 U 的成员关系。 -/
lemma mem_U_congr (b : ℕ) (φ : ℕ → G) (S : Set G) {u u' x : G}
    (h : u - u' ∈ Kstab b φ S) :
    u + x ∈ Utar b φ S ↔ u' + x ∈ Utar b φ S := by
  have hK := (mem_Kstab_iff b φ S (u - u')).1 h
  have hneg : u' - u ∈ Kstab b φ S := by
    have he : u' - u = -(u - u') := by abel
    rw [he]
    exact (Kstab b φ S).neg_mem h
  have hnegK := (mem_Kstab_iff b φ S (u' - u)).1 hneg
  constructor
  · intro hux
    have hh := hK.2 (u' + x)
    rw [← add_assoc, sub_add_cancel] at hh
    exact hh.mp hux
  · intro hux
    have hh := hnegK.2 (u + x)
    rw [← add_assoc, sub_add_cancel] at hh
    exact hh.mp hux

/-- 语言成员关系由前缀值对 m 的余数及 Phi 状态决定。 -/
lemma mem_LG_state (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ)
    (hm : 0 < m) (hr : r < m) (w : List (Fin b)) :
    w ∈ LG b φ S m r ↔
      val b w % m = r ∧ Phi b φ (val b w / m) ∈ S := by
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
  · rintro ⟨hmod, hPhi⟩
    refine ⟨val b w / m, hPhi, ?_⟩
    rw [← hmod]
    conv_lhs => rw [← Nat.mod_add_div (val b w) m]
    omega

end Helpers

end GroupSC
