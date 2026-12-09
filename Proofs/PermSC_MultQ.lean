import Proofs.PermSC_Quot
import Proofs.EJC_28_3_P12_Long_M2

/-!
# PermSC M6：精确商恒等式（乘底律的算术与集合层部分）

`GroupSC_MultQ` 的机械改写：把 `inTG` 换成 `inTP`，沿用已发表的
`shift_mod`、`shift_div`、`exists_append_singleton`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*}

/-- 接尾数字与乘底、余数同步提升等价。 -/
lemma inTP_shift (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r d0 u : ℕ)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    inTP b δ c0 F (m * b) (b * r + d0) (b * u + d0) ↔ inTP b δ c0 F m r u := by
  unfold inTP
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  constructor
  · rintro ⟨hres, hrun⟩
    have hval : b * u + d0 = b * (m * (u / m) + u % m) + d0 :=
      congrArg (fun z : ℕ => b * z + d0) hu
    rw [hval, shift_mod b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hres
    rw [hval, shift_div b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hrun
    have hs : u % m = r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_right_cancel hres)
    exact ⟨hs, hrun⟩
  · rintro ⟨hres, hrun⟩
    have hurew : u = m * (u / m) + r := by omega
    constructor
    · rw [hurew, shift_mod b m (u / m) r d0 hm hr hd0]
    · rw [hurew, shift_div b m (u / m) r d0 hm hr hd0]
      exact hrun

lemma mem_qT_snoc (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r d0 N : ℕ)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (v : List (Fin b)) :
    v ++ [⟨d0, hd0⟩] ∈ qT b δ c0 F (m * b) (b * r + d0) N ↔
      v ∈ qT b δ c0 F m r N := by
  change inTP b δ c0 F (m * b) (b * r + d0)
      (N * b ^ (v ++ [(⟨d0, hd0⟩ : Fin b)]).length +
        val b (v ++ [(⟨d0, hd0⟩ : Fin b)])) ↔
    inTP b δ c0 F m r (N * b ^ v.length + val b v)
  rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ]
  rw [show N * (b ^ v.length * b) + (val b v * b + (⟨d0, hd0⟩ : Fin b).val) =
      b * (N * b ^ v.length + val b v) + d0 by simp; ring]
  exact inTP_shift b δ c0 F m r d0 (N * b ^ v.length + val b v) hm hr hd0

/-- `Q'_N` 是空词（若 `N ∈ T'`）与 `{v[d₀] : v ∈ Q_N}` 的不交并。 -/
lemma qT_mem_cases (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r d0 N : ℕ)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (w : List (Fin b)) :
    w ∈ qT b δ c0 F (m * b) (b * r + d0) N ↔
      (w = [] ∧ inTP b δ c0 F (m * b) (b * r + d0) N) ∨
        ∃ v, w = v ++ [⟨d0, hd0⟩] ∧ v ∈ qT b δ c0 F m r N := by
  constructor
  · intro hw
    by_cases hnil : w = []
    · subst w
      exact Or.inl ⟨rfl, (qT_nil b δ c0 F (m * b) (b * r + d0) N).1 hw⟩
    · obtain ⟨v, d, rfl⟩ := EJC28P12.exists_append_singleton w hnil
      have hmod : (N * b ^ (v ++ [d]).length + val b (v ++ [d])) % (m * b) =
          b * r + d0 := hw.1
      have hlast : d.val = d0 := by
        have hdvd : b ∣ m * b := ⟨m, by ring⟩
        have h := Nat.mod_mod_of_dvd (N * b ^ (v ++ [d]).length + val b (v ++ [d])) hdvd
        rw [hmod] at h
        have hshape : (N * b ^ (v ++ [d]).length + val b (v ++ [d])) % b = d.val := by
          rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ,
            show N * (b ^ v.length * b) + (val b v * b + d.val) =
              b * (N * b ^ v.length + val b v) + d.val by ring]
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
        rw [hshape] at h
        simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hd0, eq_comm] using h
      have hdEq : d = ⟨d0, hd0⟩ := Fin.ext hlast
      subst d
      exact Or.inr ⟨v, rfl, (mem_qT_snoc b δ c0 F m r d0 N hm hr hd0 v).1 hw⟩
  · rintro (⟨rfl, hN⟩ | ⟨v, rfl, hv⟩)
    · exact (qT_nil b δ c0 F (m * b) (b * r + d0) N).2 hN
    · exact (mem_qT_snoc b δ c0 F m r d0 N hm hr hd0 v).2 hv

/-- 精确商恒等式：乘底后的两个左商相等，当且仅当原左商相等且两者成员性相同。 -/
lemma qT_lift_iff (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m r d0 N N' : ℕ)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    qT b δ c0 F (m * b) (b * r + d0) N = qT b δ c0 F (m * b) (b * r + d0) N' ↔
      qT b δ c0 F m r N = qT b δ c0 F m r N' ∧
        (inTP b δ c0 F (m * b) (b * r + d0) N ↔
          inTP b δ c0 F (m * b) (b * r + d0) N') := by
  constructor
  · intro h
    have hempty := eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => [] ∈ S) h)
    have ht : inTP b δ c0 F (m * b) (b * r + d0) N ↔
        inTP b δ c0 F (m * b) (b * r + d0) N' := by
      rw [← qT_nil b δ c0 F (m * b) (b * r + d0) N,
        ← qT_nil b δ c0 F (m * b) (b * r + d0) N']
      exact hempty
    refine ⟨?_, ht⟩
    ext v
    have hsnoc := eq_iff_iff.mp (congrArg
      (fun S : Set (List (Fin b)) => v ++ [⟨d0, hd0⟩] ∈ S) h)
    rw [mem_qT_snoc b δ c0 F m r d0 N hm hr hd0,
      mem_qT_snoc b δ c0 F m r d0 N' hm hr hd0] at hsnoc
    exact hsnoc
  · rintro ⟨hq, ht⟩
    ext w
    rw [qT_mem_cases b δ c0 F m r d0 N hm hr hd0,
      qT_mem_cases b δ c0 F m r d0 N' hm hr hd0, ht]
    have hqv : ∀ v, v ∈ qT b δ c0 F m r N ↔ v ∈ qT b δ c0 F m r N' :=
      fun v => eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => v ∈ S) hq)
    constructor
    · rintro (h | ⟨v, rfl, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, (hqv v).1 hv⟩
    · rintro (h | ⟨v, rfl, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, (hqv v).2 hv⟩

end PermSC
