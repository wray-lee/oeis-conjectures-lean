import Proofs.NCTD_Suff
import Proofs.NCTD_Necc
import Proofs.NCTD_Card

/-!
# r41 NCTD：z=0 组装（`sc (TD.LTD b M R k r) = M*(K0+2) + eNCTD b k r`）

结构与 `TD_Coprime.sc_coprime`（TD_Coprime.lean:1912）逐行对应：
`sc_eq_card_qTD`（TD_Coord.lean:196，无互素）+ `ncKey_card` +
`range qTD ↔ range ncKeyOf` 双射（`ncKey_suff`/`ncKey_necc`）。
`eNCTD` 子句由 Lemma D 的 dip/s4/普遍 `acc`+1 计数给出。
-/

namespace NCTD

open EJC28P12

/-- z=0 主结论（proof.md:676 给 `sc(T(k,r0))=M(K0+2)+e(r0)`）：
`sc (TD.LTD b M R k r) = M*(K0+2) + eNCTD b k r`。
路线：`TD.sc_eq_card_qTD` + `← ncKey_card` + 双射（`ncKey_suff` 单射、`ncKey_necc` 满射），
仿 `TD_Coprime.sc_coprime`（:1912-1954）逐行改键名与假设。M（组装；工作量在上游）。 -/
theorem sc_zero (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) :
    EJC28P12.sc (TD.LTD b M R k r) = M * (k / Bpart b k + 2) + eNCTD b k r := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  rw [TD.sc_eq_card_qTD b M R k r (by omega) hkpos hr]
  rw [← ncKey_card b M R k r hb hM hR hk1 hk2 hk3 hr]
  -- card(range qTD) = card(range ncKeyOf)：两 range 间双射
  have hbij : Function.Bijective (fun S : Set.range (TD.qTD b M R k r) =>
      (⟨ncKeyOf b M R k r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ :
        Set.range (ncKeyOf b M R k r))) := by
    constructor
    · -- 单射：同键 ⟹ suff ⟹ 同商
      intro S₁ S₂ hEq
      have hEq1 : ncKeyOf b M R k r (Classical.choose S₁.2) =
          ncKeyOf b M R k r (Classical.choose S₂.2) := by
        have := congrArg Subtype.val hEq
        exact this
      have hsuff := ncKey_suff b M R k r hb hM hR hk1 hk2 hk3 hr (Classical.choose S₁.2)
        (Classical.choose S₂.2) hEq1
      have hspec₁ := Classical.choose_spec S₁.2
      have hspec₂ := Classical.choose_spec S₂.2
      apply Subtype.ext
      rw [← hspec₁, ← hspec₂]
      exact hsuff
    · -- 满射：任一键 y 由 suff/necc 对应 qTD
      intro T
      obtain ⟨y, hy⟩ := T
      obtain ⟨N, hN⟩ := hy
      have hmemN : TD.qTD b M R k r N ∈ Set.range (TD.qTD b M R k r) := ⟨N, rfl⟩
      refine ⟨⟨TD.qTD b M R k r N, hmemN⟩, ?_⟩
      apply Subtype.ext
      have hspec := Classical.choose_spec hmemN
      have hEq : TD.qTD b M R k r N = TD.qTD b M R k r (Classical.choose hmemN) := hspec.symm
      have hnecc := ncKey_necc b M R k r hb hM hR hk1 hk2 hk3 hr N (Classical.choose hmemN) hEq
      have hgoal : ncKeyOf b M R k r (Classical.choose hmemN) = y := by
        rw [← hN]
        exact hnecc.symm
      exact hgoal
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

/-- `scNCTD` 的 z=0 展开（与冻结定义逐字，S，已证：`z=0` 时 `b^0=1`、第二项 `if` 取 0）。 -/
lemma scNCTD_zero (b M k r : ℕ) :
    scNCTD b M k 0 r = M * (k / Bpart b k + 2) + eNCTD b k r := by
  unfold scNCTD
  simp only [pow_zero, Nat.div_one, ↓reduceIte]
  omega

end NCTD
