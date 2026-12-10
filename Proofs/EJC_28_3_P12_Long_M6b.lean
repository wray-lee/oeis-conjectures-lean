import Proofs.EJC_28_3_P12_Long_M6a

/-!
# r27 M6b: c = 0 的 clsZ 有限性/计数与成员类

包含 `clsZ` 的 `Finite`、基数判据（`2 ≤ Nat.card clsZ ↔ ∃ 两个不同三元组`）、
成员同商（C）、以及分裂判据的计数骨架，供 M6 主定理使用。
-/

namespace EJC28P12

open Set

/-- `piZ` 的值域有限：`piZ b M k` 的像包含在 `Finset.range k ×ˢ {true,false} ×ˢ Finset.range M` 中（`k,M > 0`）。 -/
lemma piZ_range_finite (b M k : ℕ) (hk : 0 < k) (hM : 0 < M) :
    (Set.range (piZ b M k)).Finite := by
  have hfin : ((Finset.range k : Set ℕ) ×ˢ (Set.univ : Set Bool) ×ˢ
      (Finset.range M : Set ℕ)).Finite :=
    Set.Finite.prod (Finset.finite_toSet _)
      (Set.finite_univ.prod (Finset.finite_toSet _))
  apply hfin.subset
  rintro _ ⟨N, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hk
  · trivial
  · simp only [Finset.coe_range, Set.mem_Iio]
    exact chi_lt b 0 M hM _

/-- `clsZ` 有限：作为 `piZ` 值域的子集。 -/
lemma clsZ_finite (b M R m r N : ℕ) (hm : 0 < m) (hM : 0 < M) :
    (clsZ b M R m r N).Finite := by
  apply Set.Finite.subset (piZ_range_finite b M m hm hM)
  rintro τ ⟨N', hN', -⟩
  exact ⟨N', hN'⟩

/-- `clsZ` 的 `Finite` 供 `Nat.card` 使用（非 instance，条件不足以推断）。 -/
lemma clsZ_finite_type (b M R m r N : ℕ) (hm : 0 < m) (hM : 0 < M) :
    Finite (clsZ b M R m r N) :=
  clsZ_finite b M R m r N hm hM

/-- 同商 ⇒ 同 `clsZ`（平凡向）。 -/
lemma clsZ_eq_of_qT_eq (b M R m r N N' : ℕ) (h : qT b 0 M R m r N = qT b 0 M R m r N') :
    clsZ b M R m r N = clsZ b M R m r N' := by
  ext τ
  constructor
  · rintro ⟨X, hX, hq⟩
    exact ⟨X, hX, hq.trans h⟩
  · rintro ⟨X, hX, hq⟩
    exact ⟨X, hX, hq.trans h.symm⟩

/-- 同 `piZ` ⇒ 同 `clsZ`（用 A 判据 `qT_eq_of_piZ_eq`，纸面 L2050 的良定义）。 -/
lemma clsZ_eq_of_piZ_eq (b M R m r N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (h : piZ b M m N = piZ b M m N') :
    clsZ b M R m r N = clsZ b M R m r N' :=
  clsZ_eq_of_qT_eq b M R m r N N' (qT_eq_of_piZ_eq b M R m r N N' hb hm hr h)

/-- `clsZ` 相等 ⇒ 同商（需 A 判据：`piZ N ∈ clsZ N` 且 `piZ N ∈ clsZ N'` 给出同商代表）。 -/
lemma qT_eq_of_clsZ_eq (b M R m r N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (h : clsZ b M R m r N = clsZ b M R m r N') :
    qT b 0 M R m r N = qT b 0 M R m r N' := by
  have hmem : piZ b M m N ∈ clsZ b M R m r N := ⟨N, rfl, rfl⟩
  rw [h] at hmem
  obtain ⟨X, hXpi, hXq⟩ := hmem
  exact (qT_eq_of_piZ_eq b M R m r X N hb hm hr hXpi).symm.trans hXq

/-- `2 ≤ Nat.card (clsZ ...)` ⟺ 存在两个不同三元组（在 `Finite` 下）。 -/
lemma two_le_card_clsZ_iff (b M R m r N : ℕ) (hm : 0 < m) (hM : 0 < M) :
    2 ≤ Nat.card (clsZ b M R m r N) ↔
      ∃ τ₁ τ₂ : ℕ × Bool × ℕ, τ₁ ∈ clsZ b M R m r N ∧ τ₂ ∈ clsZ b M R m r N ∧ τ₁ ≠ τ₂ := by
  haveI : Finite (clsZ b M R m r N) := clsZ_finite_type b M R m r N hm hM
  constructor
  · intro hcard
    by_contra hcon
    push_neg at hcon
    have hsub : Subsingleton (clsZ b M R m r N) := by
      constructor
      intro x y
      exact Subtype.ext (hcon x y x.2 y.2)
    have hle : Nat.card (clsZ b M R m r N) ≤ 1 := by
      have hne : Nonempty (clsZ b M R m r N) :=
        ⟨⟨piZ b M m N, ⟨N, rfl, rfl⟩⟩⟩
      have h1 : Nat.card (clsZ b M R m r N) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
      omega
    omega
  · rintro ⟨τ₁, τ₂, h₁, h₂, hne⟩
    have hfin : (clsZ b M R m r N).Finite := clsZ_finite b M R m r N hm hM
    have hsub : ({τ₁, τ₂} : Set (ℕ × Bool × ℕ)) ⊆ clsZ b M R m r N := by
      intro τ hτ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ
      rcases hτ with rfl | rfl
      · exact h₁
      · exact h₂
    calc 2 = Nat.card (({τ₁, τ₂} : Set (ℕ × Bool × ℕ))) := by
          rw [Nat.card_coe_set_eq, Set.ncard_pair hne]
      _ ≤ Nat.card (clsZ b M R m r N) := Nat.card_mono hfin hsub

end EJC28P12
