import Proofs.EJC_28_3_P12_Long_M6b

/-!
# r27 M6c: c = 0 的成员类归属、分裂计数、M6 主定理

计数骨架改造自 `sc_mul_base`（`EJC_28_3_P12_Long_M2`）：以成员类集合
`memCls`（至多两个：`clsZ (r')` 与 `clsZ (r'+m*b*y1)`）代替单成员类。
-/

namespace EJC28P12

open Set

/-! ### C：成员同类 -/

/-- `T'` 的成员至多落在两个 `clsZ` 类中：与 `Ns = r'+m*b*y1` 同类，
或（`R = 0 ∧ r' < m ∧ N = r'`）。 -/
lemma mem_cls_cases (b M R m r d0 y1 N : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hy1 : 0 < y1) (hy1chi : chi b 0 M y1 = R)
    (hN : inT b 0 M R (m * b) (b * r + d0) N) :
    clsZ b M R m r N = clsZ b M R m r (b * r + d0 + m * b * y1) ∨
      (R = 0 ∧ b * r + d0 < m ∧ N = b * r + d0) := by
  obtain ⟨hNsMem, hNsPi⟩ := mem_rp_add_mul b M R m r d0 y1 hb hM hR hm hr hd0 hy1 hy1chi
  rcases piZ_inT_mem b M R m r d0 N hb hM hR hm hr hd0 hN with hB | hA
  · refine Or.inl ?_
    exact clsZ_eq_of_piZ_eq b M R m r N (b * r + d0 + m * b * y1) hb hm hr
      (hB.1.trans hNsPi.symm)
  · obtain ⟨hR0, hNeq, hNpi⟩ := hA
    by_cases hlt : b * r + d0 < m
    · exact Or.inr ⟨hR0, hlt, hNeq⟩
    · refine Or.inl ?_
      have hdecf : decide (b * r + d0 < m) = false := by simp [hlt]
      have hq0ne : (b * r + d0) / m ≠ 0 := by
        have hpos : 0 < (b * r + d0) / m :=
          Nat.div_pos (by omega) hm
        omega
      have hpiN : piZ b M m N = ((b * r + d0) % m, false, 0) := by
        rw [hNpi, hdecf]
      have hthird : (R + (if (b * r + d0) / m = 0 then 1 else 0)) % M = 0 := by
        rw [if_neg hq0ne, hR0]
        simp
      exact clsZ_eq_of_piZ_eq b M R m r N (b * r + d0 + m * b * y1) hb hm hr
        (hpiN.trans (by rw [hNsPi, hthird]))

/-- 计数骨架:以成员类 `Ns`(必分裂, witness `Nb`)与分裂的额外类 `Na`(witness `NcA`)得 `δ=2`。
`honly`: 任一 `T'` 成员与 `Ns` 同 `qT`, 或与 `Na` 同 `qT`。 -/
lemma sc_eq_add_of_split (b M R m r d0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (Ns Nb Na : ℕ)
    (hNs : inT b 0 M R (m * b) (b * r + d0) Ns)
    (hNb : ¬ inT b 0 M R (m * b) (b * r + d0) Nb)
    (hNbq : qT b 0 M R m r Nb = qT b 0 M R m r Ns)
    (hNa : inT b 0 M R (m * b) (b * r + d0) Na)
    (NcA : ℕ) (hNcAq : qT b 0 M R m r NcA = qT b 0 M R m r Na)
    (hNaNe : qT b 0 M R m r Na ≠ qT b 0 M R m r Ns)
    (hNcAnot : ¬ inT b 0 M R (m * b) (b * r + d0) NcA)
    (honly : ∀ N : ℕ, inT b 0 M R (m * b) (b * r + d0) N →
      qT b 0 M R m r N = qT b 0 M R m r Ns ∨ qT b 0 M R m r N = qT b 0 M R m r Na) :
    sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2 := by
  have hrp : b * r + d0 < m * b := rp_lt b m r d0 hr hd0
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  classical
  let B := Set.range (qT b 0 M R (m * b) (b * r + d0))
  let B0 := Set.range (qT b 0 M R m r)
  have hfinB0 : Finite B0 := by
    let φ : B0 → (Fin m × Bool × Fin M) := fun S =>
      (⟨(Classical.choose S.2) % m, Nat.mod_lt _ hm⟩,
        decide (Classical.choose S.2 < m),
        ⟨chi b 0 M (Classical.choose S.2 / m), chi_lt b 0 M (by omega) _⟩)
    have hφ : Function.Injective φ := by
      intro S T hST
      apply Subtype.ext
      have hS : qT b 0 M R m r (Classical.choose S.2) = S.1 := Classical.choose_spec S.2
      have hT : qT b 0 M R m r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
      have hpi : piZ b M m (Classical.choose S.2) = piZ b M m (Classical.choose T.2) := by
        have h1 : (Classical.choose S.2) % m = (Classical.choose T.2) % m :=
          congrArg (fun p => (p.1 : ℕ)) hST
        have h2 : decide (Classical.choose S.2 < m) = decide (Classical.choose T.2 < m) :=
          congrArg (fun p => p.2.1) hST
        have h3 : chi b 0 M (Classical.choose S.2 / m) =
            chi b 0 M (Classical.choose T.2 / m) :=
          congrArg (fun p => (p.2.2 : ℕ)) hST
        exact Prod.ext h1 (Prod.ext h2 h3)
      rw [← hS, ← hT]
      exact qT_eq_of_piZ_eq b M R m r _ _ hb hm hr hpi
    exact Finite.of_injective φ hφ
  haveI : Finite B0 := hfinB0
  -- 成员类谓词 P: S 中有 T' 成员
  let P : B → Prop := fun S =>
    ∃ N, qT b 0 M R (m * b) (b * r + d0) N = S.1 ∧
      inT b 0 M R (m * b) (b * r + d0) N
  let memrep : B → ℕ := fun S =>
    if h : P S then Classical.choose h else Classical.choose S.2
  have memrep_spec : ∀ S : B, P S →
      qT b 0 M R (m * b) (b * r + d0) (memrep S) = S.1 ∧
        inT b 0 M R (m * b) (b * r + d0) (memrep S) := by
    intro S hS
    have h1 : memrep S = Classical.choose hS := by
      dsimp only [memrep]
      rw [dif_pos hS]
    have h2 := Classical.choose_spec hS
    rw [h1]
    exact h2
  let g : B → (Unit ⊕ Unit) ⊕ B0 := fun S =>
    if h : P S then
      if qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns then
        Sum.inl (Sum.inl ())
      else Sum.inl (Sum.inr ())
    else Sum.inr ⟨qT b 0 M R m r (Classical.choose S.2),
      ⟨Classical.choose S.2, rfl⟩⟩
  have hmemclass : ∀ (S : B), P S →
      qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns ∨
        qT b 0 M R m r (memrep S) = qT b 0 M R m r Na := by
    intro S hS
    exact honly (memrep S) (memrep_spec S hS).2
  have hg : Function.Injective g := by
    intro S T hST
    by_cases hS : P S <;> by_cases hT : P T
    · obtain ⟨hSm, hSmem⟩ := memrep_spec S hS
      obtain ⟨hTm, hTmem⟩ := memrep_spec T hT
      have hSg : g S = Sum.inl (if qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns then Sum.inl () else Sum.inr ()) := by
        by_cases hc : qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns
        · dsimp only [g]
          rw [dif_pos hS, if_pos hc, if_pos hc]
        · dsimp only [g]
          rw [dif_pos hS, if_neg hc, if_neg hc]
      have hTg : g T = Sum.inl (if qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns then Sum.inl () else Sum.inr ()) := by
        by_cases hc : qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns
        · dsimp only [g]
          rw [dif_pos hT, if_pos hc, if_pos hc]
        · dsimp only [g]
          rw [dif_pos hT, if_neg hc, if_neg hc]
      rw [hSg, hTg] at hST
      have hST' : (if qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns then Sum.inl () else Sum.inr ()) =
          (if qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns then Sum.inl () else Sum.inr ()) :=
        Sum.inl.inj hST
      have hcase : (qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns) ↔
          (qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns) := by
        by_cases hcS : qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns <;>
          by_cases hcT : qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns
        · exact ⟨fun _ => hcT, fun _ => hcS⟩
        · rw [if_pos hcS, if_neg hcT] at hST'
          exact absurd hST' (by simp)
        · rw [if_neg hcS, if_pos hcT] at hST'
          exact absurd hST' (by simp)
        · exact ⟨fun h => absurd h hcS, fun h => absurd h hcT⟩
      have hbase : qT b 0 M R m r (memrep S) = qT b 0 M R m r (memrep T) := by
        rcases hmemclass S hS with hcS | hcS <;> rcases hmemclass T hT with hcT | hcT
        · exact hcS.trans hcT.symm
        · have h1 : qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns := hcase.mp hcS
          have h2 : qT b 0 M R m r Ns = qT b 0 M R m r (memrep T) := h1.symm
          have h3 : qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns := hcS
          exact h3.trans h2
        · exact (hcase.mpr hcT).trans hcT.symm
        · exact hcS.trans hcT.symm
      apply Subtype.ext
      calc S.1 = qT b 0 M R (m * b) (b * r + d0) (memrep S) := hSm.symm
        _ = qT b 0 M R (m * b) (b * r + d0) (memrep T) :=
            (qT_lift_iff b 0 M R m r d0 (memrep S) (memrep T) hm hr hd0).2
              ⟨hbase, ⟨fun _ => hTmem, fun _ => hSmem⟩⟩
        _ = T.1 := hTm
    · exfalso
      have hSg : g S = Sum.inl (if qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns then Sum.inl () else Sum.inr ()) := by
        by_cases hc : qT b 0 M R m r (memrep S) = qT b 0 M R m r Ns
        · dsimp only [g]
          rw [dif_pos hS, if_pos hc, if_pos hc]
        · dsimp only [g]
          rw [dif_pos hS, if_neg hc, if_neg hc]
      have hTg : g T = Sum.inr ⟨qT b 0 M R m r (Classical.choose T.2), ⟨Classical.choose T.2, rfl⟩⟩ := by
        dsimp only [g]
        rw [dif_neg hT]
      rw [hSg, hTg] at hST
      cases hST
    · exfalso
      have hSg : g S = Sum.inr ⟨qT b 0 M R m r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ := by
        dsimp only [g]
        rw [dif_neg hS]
      have hTg : g T = Sum.inl (if qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns then Sum.inl () else Sum.inr ()) := by
        by_cases hc : qT b 0 M R m r (memrep T) = qT b 0 M R m r Ns
        · dsimp only [g]
          rw [dif_pos hT, if_pos hc, if_pos hc]
        · dsimp only [g]
          rw [dif_pos hT, if_neg hc, if_neg hc]
      rw [hSg, hTg] at hST
      cases hST
    · have hnotS : ¬ inT b 0 M R (m * b) (b * r + d0) (Classical.choose S.2) := by
        intro hh
        exact hS ⟨Classical.choose S.2, Classical.choose_spec S.2, hh⟩
      have hnotT : ¬ inT b 0 M R (m * b) (b * r + d0) (Classical.choose T.2) := by
        intro hh
        exact hT ⟨Classical.choose T.2, Classical.choose_spec T.2, hh⟩
      have hSg : g S = Sum.inr ⟨qT b 0 M R m r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩ := by
        dsimp only [g]
        rw [dif_neg hS]
      have hTg : g T = Sum.inr ⟨qT b 0 M R m r (Classical.choose T.2), ⟨Classical.choose T.2, rfl⟩⟩ := by
        dsimp only [g]
        rw [dif_neg hT]
      rw [hSg, hTg] at hST
      have hbase : qT b 0 M R m r (Classical.choose S.2) =
          qT b 0 M R m r (Classical.choose T.2) :=
        congrArg Subtype.val (Sum.inr.inj hST)
      apply Subtype.ext
      calc S.1 = qT b 0 M R (m * b) (b * r + d0) (Classical.choose S.2) :=
            (Classical.choose_spec S.2).symm
        _ = qT b 0 M R (m * b) (b * r + d0) (Classical.choose T.2) :=
            (qT_lift_iff b 0 M R m r d0 (Classical.choose S.2) (Classical.choose T.2)
              hm hr hd0).2
              ⟨hbase, ⟨fun hh => absurd hh hnotS, fun hh => absurd hh hnotT⟩⟩
        _ = T.1 := Classical.choose_spec T.2
  have hfinB : Finite B := Finite.of_injective g hg
  haveI : Finite B := hfinB
  -- 反向 f 与基数比较 (改造 sc_mul_base)
  let nc : B0 → ℕ := fun Q =>
    if h : Q.1 = qT b 0 M R m r Ns then Nb
    else if h2 : Q.1 = qT b 0 M R m r Na then NcA else Classical.choose Q.2
  have nc_base : ∀ Q : B0, qT b 0 M R m r (nc Q) = Q.1 := by
    intro Q
    by_cases h : Q.1 = qT b 0 M R m r Ns
    · dsimp only [nc]
      rw [dif_pos h]
      exact hNbq.trans h.symm
    · by_cases h2 : Q.1 = qT b 0 M R m r Na
      · dsimp only [nc]
        rw [dif_neg h, dif_pos h2]
        exact hNcAq.trans h2.symm
      · dsimp only [nc]
        rw [dif_neg h, dif_neg h2]
        exact Classical.choose_spec Q.2
  have nc_not : ∀ Q : B0, ¬ inT b 0 M R (m * b) (b * r + d0) (nc Q) := by
    intro Q
    by_cases h : Q.1 = qT b 0 M R m r Ns
    · dsimp only [nc]
      rw [dif_pos h]
      exact hNb
    · by_cases h2 : Q.1 = qT b 0 M R m r Na
      · dsimp only [nc]
        rw [dif_neg h, dif_pos h2]
        exact hNcAnot
      · dsimp only [nc]
        rw [dif_neg h, dif_neg h2]
        intro hh
        apply h
        have h1 : qT b 0 M R m r (Classical.choose Q.2) = Q.1 :=
          Classical.choose_spec Q.2
        rcases honly _ hh with h3 | h3
        · rw [← h1]; exact h3
        · exact absurd (h1.symm.trans h3) h2
  let f : (Unit ⊕ Unit) ⊕ B0 → B := fun i =>
    match i with
    | Sum.inl (Sum.inl _) => ⟨qT b 0 M R (m * b) (b * r + d0) Ns, ⟨Ns, rfl⟩⟩
    | Sum.inl (Sum.inr _) => ⟨qT b 0 M R (m * b) (b * r + d0) Na, ⟨Na, rfl⟩⟩
    | Sum.inr Q => ⟨qT b 0 M R (m * b) (b * r + d0) (nc Q), ⟨nc Q, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    -- 记 S(u)=f 的对应 B 元; 用 qT_lift_iff 提取 (base 同, t 同)
    have lift : ∀ (X Y : ℕ),
        qT b 0 M R (m * b) (b * r + d0) X = qT b 0 M R (m * b) (b * r + d0) Y →
        qT b 0 M R m r X = qT b 0 M R m r Y ∧
          (inT b 0 M R (m * b) (b * r + d0) X ↔ inT b 0 M R (m * b) (b * r + d0) Y) :=
      fun X Y h => (qT_lift_iff b 0 M R m r d0 X Y hm hr hd0).1 h
    rcases i with (u | u) | Q <;> rcases j with (v | v) | Q'
    · rfl
    · -- f Ns = f Na: base 同且 t(Ns),t(Na) 真 -> qT Ns=qT Na (base); Nb 与 NcA 矛盾于 t 分裂
      exfalso
      have heq : qT b 0 M R (m * b) (b * r + d0) Ns =
          qT b 0 M R (m * b) (b * r + d0) Na := by
        simpa only [f] using congrArg Subtype.val hij
      have hbase : qT b 0 M R m r Ns = qT b 0 M R m r Na := (lift Ns Na heq).1
      exact absurd hbase.symm hNaNe
    · exfalso
      have heq : qT b 0 M R (m * b) (b * r + d0) Ns =
          qT b 0 M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := (lift Ns (nc Q') heq).2
      exact absurd (ht.mp hNs) (nc_not Q')
    · exfalso
      have heq : qT b 0 M R (m * b) (b * r + d0) Na =
          qT b 0 M R (m * b) (b * r + d0) Ns := by
        simpa only [f] using congrArg Subtype.val hij
      have hbase : qT b 0 M R m r Ns = qT b 0 M R m r Na := (lift Na Ns heq).1.symm
      exact absurd hbase.symm hNaNe
    · rfl
    · exfalso
      have heq : qT b 0 M R (m * b) (b * r + d0) Na =
          qT b 0 M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := (lift Na (nc Q') heq).2
      exact absurd (ht.mp hNa) (nc_not Q')
    · exfalso
      have heq : qT b 0 M R (m * b) (b * r + d0) (nc Q) =
          qT b 0 M R (m * b) (b * r + d0) Ns := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := (lift (nc Q) Ns heq).2
      exact absurd (ht.mpr hNs) (nc_not Q)
    · exfalso
      have heq : qT b 0 M R (m * b) (b * r + d0) (nc Q) =
          qT b 0 M R (m * b) (b * r + d0) Na := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := (lift (nc Q) Na heq).2
      exact absurd (ht.mpr hNa) (nc_not Q)
    · have heq : qT b 0 M R (m * b) (b * r + d0) (nc Q) =
          qT b 0 M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have hbase := (lift (nc Q) (nc Q') heq).1
      have hQ : Q.1 = Q'.1 := by
        rw [← nc_base Q, ← nc_base Q']
        exact hbase
      exact congrArg Sum.inr (Subtype.ext hQ)
  have hu : Nat.card B ≤ Nat.card ((Unit ⊕ Unit) ⊕ B0) :=
    Nat.card_le_card_of_injective g hg
  have hl : Nat.card ((Unit ⊕ Unit) ⊕ B0) ≤ Nat.card B :=
    Nat.card_le_card_of_injective f hf
  have hsum : Nat.card ((Unit ⊕ Unit) ⊕ B0) = Nat.card B0 + 2 := by
    rw [Nat.card_sum, Nat.card_sum]
    simp
    omega
  rw [hsum] at hu hl
  rw [sc_eq_card_qT b 0 M R (m * b) (b * r + d0) hb hmul hrp,
    sc_eq_card_qT b 0 M R m r hb hm hr]
  change Nat.card B = Nat.card B0 + 2
  omega

/-! ### M6 主定理 -/

/-- 单成员类计数: 任一 T' 成员与 Ns 同 qT (base), Nb 为分裂见证, 则 sc(T')=sc(T)+1。 -/
lemma sc_eq_add_one_of_single (b M R m r d0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (Ns Nb : ℕ)
    (hNs : inT b 0 M R (m * b) (b * r + d0) Ns)
    (hNb : ¬ inT b 0 M R (m * b) (b * r + d0) Nb)
    (hNbq : qT b 0 M R m r Nb = qT b 0 M R m r Ns)
    (honly : ∀ N : ℕ, inT b 0 M R (m * b) (b * r + d0) N →
      qT b 0 M R m r N = qT b 0 M R m r Ns) :
    sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 := by
  have hrp : b * r + d0 < m * b := rp_lt b m r d0 hr hd0
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  classical
  let B := Set.range (qT b 0 M R (m * b) (b * r + d0))
  let B0 := Set.range (qT b 0 M R m r)
  have hfinB0 : Finite B0 := by
    let φ : B0 → (Fin m × Bool × Fin M) := fun S =>
      (⟨(Classical.choose S.2) % m, Nat.mod_lt _ hm⟩,
        decide (Classical.choose S.2 < m),
        ⟨chi b 0 M (Classical.choose S.2 / m), chi_lt b 0 M (by omega) _⟩)
    have hφ : Function.Injective φ := by
      intro S T hST
      apply Subtype.ext
      have hS : qT b 0 M R m r (Classical.choose S.2) = S.1 := Classical.choose_spec S.2
      have hT : qT b 0 M R m r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
      have hpi : piZ b M m (Classical.choose S.2) = piZ b M m (Classical.choose T.2) := by
        have h1 : (Classical.choose S.2) % m = (Classical.choose T.2) % m :=
          congrArg (fun p => (p.1 : ℕ)) hST
        have h2 : decide (Classical.choose S.2 < m) = decide (Classical.choose T.2 < m) :=
          congrArg (fun p => p.2.1) hST
        have h3 : chi b 0 M (Classical.choose S.2 / m) =
            chi b 0 M (Classical.choose T.2 / m) :=
          congrArg (fun p => (p.2.2 : ℕ)) hST
        exact Prod.ext h1 (Prod.ext h2 h3)
      rw [← hS, ← hT]
      exact qT_eq_of_piZ_eq b M R m r _ _ hb hm hr hpi
    exact Finite.of_injective φ hφ
  haveI : Finite B0 := hfinB0
  let P : B → Prop := fun S =>
    ∃ N, qT b 0 M R (m * b) (b * r + d0) N = S.1 ∧
      inT b 0 M R (m * b) (b * r + d0) N
  let g : B → Unit ⊕ B0 := fun S =>
    if h : P S then Sum.inl ()
    else Sum.inr ⟨qT b 0 M R m r (Classical.choose S.2),
      ⟨Classical.choose S.2, rfl⟩⟩
  have hg : Function.Injective g := by
    intro S T hST
    by_cases hS : P S <;> by_cases hT : P T
    · obtain ⟨N, hN, hNT⟩ := hS
      obtain ⟨N', hN', hN'T⟩ := hT
      have hb1 : qT b 0 M R m r N = qT b 0 M R m r Ns := honly N hNT
      have hb2 : qT b 0 M R m r N' = qT b 0 M R m r Ns := honly N' hN'T
      apply Subtype.ext
      have h1 : S.1 = qT b 0 M R (m * b) (b * r + d0) N := hN.symm
      have h2 : T.1 = qT b 0 M R (m * b) (b * r + d0) N' := hN'.symm
      rw [h1, h2]
      exact (qT_lift_iff b 0 M R m r d0 N N' hm hr hd0).2
        ⟨hb1.trans hb2.symm, ⟨fun _ => hN'T, fun _ => hNT⟩⟩
    · exfalso
      have hSg : g S = Sum.inl () := by
        dsimp only [g]
        rw [dif_pos hS]
      have hTg : g T = Sum.inr (⟨qT b 0 M R m r (Classical.choose T.2),
          ⟨Classical.choose T.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hT]
      rw [hSg, hTg] at hST
      cases hST
    · exfalso
      have hSg : g S = Sum.inr (⟨qT b 0 M R m r (Classical.choose S.2),
          ⟨Classical.choose S.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hS]
      have hTg : g T = Sum.inl () := by
        dsimp only [g]
        rw [dif_pos hT]
      rw [hSg, hTg] at hST
      cases hST
    · have hnotS : ¬ inT b 0 M R (m * b) (b * r + d0) (Classical.choose S.2) := by
        intro hh
        exact hS ⟨Classical.choose S.2, Classical.choose_spec S.2, hh⟩
      have hnotT : ¬ inT b 0 M R (m * b) (b * r + d0) (Classical.choose T.2) := by
        intro hh
        exact hT ⟨Classical.choose T.2, Classical.choose_spec T.2, hh⟩
      have hSg : g S = Sum.inr (⟨qT b 0 M R m r (Classical.choose S.2),
          ⟨Classical.choose S.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hS]
      have hTg : g T = Sum.inr (⟨qT b 0 M R m r (Classical.choose T.2),
          ⟨Classical.choose T.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hT]
      rw [hSg, hTg] at hST
      have hbase : qT b 0 M R m r (Classical.choose S.2) =
          qT b 0 M R m r (Classical.choose T.2) :=
        congrArg Subtype.val (Sum.inr.inj hST)
      apply Subtype.ext
      calc S.1 = qT b 0 M R (m * b) (b * r + d0) (Classical.choose S.2) :=
            (Classical.choose_spec S.2).symm
        _ = qT b 0 M R (m * b) (b * r + d0) (Classical.choose T.2) :=
            (qT_lift_iff b 0 M R m r d0 (Classical.choose S.2) (Classical.choose T.2)
              hm hr hd0).2
              ⟨hbase, ⟨fun hh => absurd hh hnotS, fun hh => absurd hh hnotT⟩⟩
        _ = T.1 := Classical.choose_spec T.2
  have hfinB : Finite B := Finite.of_injective g hg
  haveI : Finite B := hfinB
  let nc : B0 → ℕ := fun Q =>
    if h : Q.1 = qT b 0 M R m r Ns then Nb else Classical.choose Q.2
  have nc_base : ∀ Q : B0, qT b 0 M R m r (nc Q) = Q.1 := by
    intro Q
    by_cases h : Q.1 = qT b 0 M R m r Ns
    · dsimp only [nc]
      rw [dif_pos h]
      exact hNbq.trans h.symm
    · dsimp only [nc]
      rw [dif_neg h]
      exact Classical.choose_spec Q.2
  have nc_not : ∀ Q : B0, ¬ inT b 0 M R (m * b) (b * r + d0) (nc Q) := by
    intro Q
    by_cases h : Q.1 = qT b 0 M R m r Ns
    · dsimp only [nc]
      rw [dif_pos h]
      exact hNb
    · dsimp only [nc]
      rw [dif_neg h]
      intro hh
      apply h
      have h1 : qT b 0 M R m r (Classical.choose Q.2) = Q.1 :=
        Classical.choose_spec Q.2
      rw [← h1]
      exact honly _ hh
  let f : Unit ⊕ B0 → B := fun i =>
    match i with
    | Sum.inl _ => ⟨qT b 0 M R (m * b) (b * r + d0) Ns, ⟨Ns, rfl⟩⟩
    | Sum.inr Q => ⟨qT b 0 M R (m * b) (b * r + d0) (nc Q), ⟨nc Q, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    rcases i with u | Q <;> rcases j with v | Q'
    · rfl
    · have heq : qT b 0 M R (m * b) (b * r + d0) Ns =
          qT b 0 M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := ((qT_lift_iff b 0 M R m r d0 Ns (nc Q') hm hr hd0).1 heq).2
      exact absurd (ht.mp hNs) (nc_not Q')
    · have heq : qT b 0 M R (m * b) (b * r + d0) (nc Q) =
          qT b 0 M R (m * b) (b * r + d0) Ns := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := ((qT_lift_iff b 0 M R m r d0 (nc Q) Ns hm hr hd0).1 heq).2
      exact absurd (ht.mpr hNs) (nc_not Q)
    · have heq : qT b 0 M R (m * b) (b * r + d0) (nc Q) =
          qT b 0 M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have hbase := ((qT_lift_iff b 0 M R m r d0 (nc Q) (nc Q') hm hr hd0).1 heq).1
      have hQ : Q.1 = Q'.1 := by
        rw [← nc_base Q, ← nc_base Q']
        exact hbase
      exact congrArg Sum.inr (Subtype.ext hQ)
  have hu : Nat.card B ≤ Nat.card (Unit ⊕ B0) := Nat.card_le_card_of_injective g hg
  have hl : Nat.card (Unit ⊕ B0) ≤ Nat.card B := Nat.card_le_card_of_injective f hf
  have hsum : Nat.card (Unit ⊕ B0) = Nat.card B0 + 1 := by
    rw [Nat.card_sum]
    simp
    omega
  rw [hsum] at hu hl
  rw [sc_eq_card_qT b 0 M R (m * b) (b * r + d0) hb hmul hrp,
    sc_eq_card_qT b 0 M R m r hb hm hr]
  change Nat.card B = Nat.card B0 + 1
  omega

/-- 成员落在两类、但 `Na` 类全是成员（不分裂）时 `δ = 1`。 -/
lemma sc_eq_add_one_of_closed (b M R m r d0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (Ns Nb Na : ℕ)
    (hNs : inT b 0 M R (m * b) (b * r + d0) Ns)
    (hNb : ¬ inT b 0 M R (m * b) (b * r + d0) Nb)
    (hNbq : qT b 0 M R m r Nb = qT b 0 M R m r Ns)
    (honly : ∀ N : ℕ, inT b 0 M R (m * b) (b * r + d0) N →
      qT b 0 M R m r N = qT b 0 M R m r Ns ∨ qT b 0 M R m r N = qT b 0 M R m r Na)
    (hclosed : ∀ N : ℕ, qT b 0 M R m r N = qT b 0 M R m r Na →
      inT b 0 M R (m * b) (b * r + d0) N) :
    sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 := by
  have hrp : b * r + d0 < m * b := rp_lt b m r d0 hr hd0
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  classical
  let B := Set.range (qT b 0 M R (m * b) (b * r + d0))
  let B0 := Set.range (qT b 0 M R m r)
  have hfinB0 : Finite B0 := by
    let φ : B0 → (Fin m × Bool × Fin M) := fun S =>
      (⟨(Classical.choose S.2) % m, Nat.mod_lt _ hm⟩,
        decide (Classical.choose S.2 < m),
        ⟨chi b 0 M (Classical.choose S.2 / m), chi_lt b 0 M (by omega) _⟩)
    have hφ : Function.Injective φ := by
      intro S T hST
      apply Subtype.ext
      have hS : qT b 0 M R m r (Classical.choose S.2) = S.1 := Classical.choose_spec S.2
      have hT : qT b 0 M R m r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
      have hpi : piZ b M m (Classical.choose S.2) = piZ b M m (Classical.choose T.2) := by
        have h1 : (Classical.choose S.2) % m = (Classical.choose T.2) % m :=
          congrArg (fun p => (p.1 : ℕ)) hST
        have h2 : decide (Classical.choose S.2 < m) = decide (Classical.choose T.2 < m) :=
          congrArg (fun p => p.2.1) hST
        have h3 : chi b 0 M (Classical.choose S.2 / m) =
            chi b 0 M (Classical.choose T.2 / m) :=
          congrArg (fun p => (p.2.2 : ℕ)) hST
        exact Prod.ext h1 (Prod.ext h2 h3)
      rw [← hS, ← hT]
      exact qT_eq_of_piZ_eq b M R m r _ _ hb hm hr hpi
    exact Finite.of_injective φ hφ
  haveI : Finite B0 := hfinB0
  have lift : ∀ (X Y : ℕ),
      qT b 0 M R (m * b) (b * r + d0) X = qT b 0 M R (m * b) (b * r + d0) Y ↔
      qT b 0 M R m r X = qT b 0 M R m r Y ∧
        (inT b 0 M R (m * b) (b * r + d0) X ↔ inT b 0 M R (m * b) (b * r + d0) Y) :=
    fun X Y => qT_lift_iff b 0 M R m r d0 X Y hm hr hd0
  -- 代表元 x S；`inl` 收 Ns 成员类，其余按底层 `qT` 落入 `B0`
  let x : B → ℕ := fun S => Classical.choose S.2
  have hx : ∀ S : B, qT b 0 M R (m * b) (b * r + d0) (x S) = S.1 :=
    fun S => Classical.choose_spec S.2
  let g : B → Unit ⊕ B0 := fun S =>
    if inT b 0 M R (m * b) (b * r + d0) (x S) ∧
        qT b 0 M R m r (x S) = qT b 0 M R m r Ns then Sum.inl ()
    else Sum.inr ⟨qT b 0 M R m r (x S), ⟨x S, rfl⟩⟩
  have hg : Function.Injective g := by
    intro S T hST
    apply Subtype.ext
    rw [← hx S, ← hx T]
    by_cases hS : inT b 0 M R (m * b) (b * r + d0) (x S) ∧
        qT b 0 M R m r (x S) = qT b 0 M R m r Ns <;>
      by_cases hT : inT b 0 M R (m * b) (b * r + d0) (x T) ∧
        qT b 0 M R m r (x T) = qT b 0 M R m r Ns
    · exact (lift _ _).2 ⟨hS.2.trans hT.2.symm, ⟨fun _ => hT.1, fun _ => hS.1⟩⟩
    · simp only [g, if_pos hS, if_neg hT] at hST
      cases hST
    · simp only [g, if_neg hS, if_pos hT] at hST
      cases hST
    · simp only [g, if_neg hS, if_neg hT] at hST
      have hbase : qT b 0 M R m r (x S) = qT b 0 M R m r (x T) :=
        congrArg Subtype.val (Sum.inr.inj hST)
      -- 非 Ns 类的成员必在 Na 类，而 Na 类全为成员
      have side : ∀ (X Y : ℕ), qT b 0 M R m r X = qT b 0 M R m r Y →
          ¬ (inT b 0 M R (m * b) (b * r + d0) X ∧
            qT b 0 M R m r X = qT b 0 M R m r Ns) →
          inT b 0 M R (m * b) (b * r + d0) X → inT b 0 M R (m * b) (b * r + d0) Y := by
        intro X Y hXY hnX hX
        rcases honly X hX with h | h
        · exact absurd ⟨hX, h⟩ hnX
        · exact hclosed Y (hXY.symm.trans h)
      exact (lift _ _).2 ⟨hbase, ⟨side _ _ hbase hS, side _ _ hbase.symm hT⟩⟩
  haveI : Finite B := Finite.of_injective g hg
  let nc : B0 → ℕ := fun Q =>
    if Q.1 = qT b 0 M R m r Ns then Nb else Classical.choose Q.2
  have nc_base : ∀ Q : B0, qT b 0 M R m r (nc Q) = Q.1 := by
    intro Q
    by_cases h : Q.1 = qT b 0 M R m r Ns
    · simp only [nc, if_pos h]
      exact hNbq.trans h.symm
    · simp only [nc, if_neg h]
      exact Classical.choose_spec Q.2
  let f : Unit ⊕ B0 → B := fun i =>
    match i with
    | Sum.inl _ => ⟨qT b 0 M R (m * b) (b * r + d0) Ns, ⟨Ns, rfl⟩⟩
    | Sum.inr Q => ⟨qT b 0 M R (m * b) (b * r + d0) (nc Q), ⟨nc Q, rfl⟩⟩
  have hNsQ : ∀ Q : B0, qT b 0 M R (m * b) (b * r + d0) Ns ≠
      qT b 0 M R (m * b) (b * r + d0) (nc Q) := by
    intro Q heq
    obtain ⟨hbase, ht⟩ := (lift _ _).1 heq
    by_cases h : Q.1 = qT b 0 M R m r Ns
    · have hnc : nc Q = Nb := by simp only [nc, if_pos h]
      rw [hnc] at ht
      exact hNb (ht.mp hNs)
    · exact h ((nc_base Q).symm.trans hbase.symm)
  have hf : Function.Injective f := by
    intro i j hij
    have hv := congrArg Subtype.val hij
    rcases i with u | Q <;> rcases j with v | Q'
    · rfl
    · exact absurd hv (hNsQ Q')
    · exact absurd hv.symm (hNsQ Q)
    · have hbase := ((lift (nc Q) (nc Q')).1 hv).1
      have hQ : Q.1 = Q'.1 := by
        rw [← nc_base Q, ← nc_base Q']
        exact hbase
      exact congrArg Sum.inr (Subtype.ext hQ)
  have hu : Nat.card B ≤ Nat.card (Unit ⊕ B0) := Nat.card_le_card_of_injective g hg
  have hl : Nat.card (Unit ⊕ B0) ≤ Nat.card B := Nat.card_le_card_of_injective f hf
  have hsum : Nat.card (Unit ⊕ B0) = Nat.card B0 + 1 := by
    rw [Nat.card_sum]
    simp
    omega
  rw [hsum] at hu hl
  rw [sc_eq_card_qT b 0 M R (m * b) (b * r + d0) hb hmul hrp,
    sc_eq_card_qT b 0 M R m r hb hm hr]
  change Nat.card B = Nat.card B0 + 1
  omega

/-- `|C_T(r')| = 1`（且 `r' < m`）时，与 `r'` 同 `qT` 的前缀值只有 `r'` 本身。 -/
lemma eq_of_card_clsZ_one (b M R m r rp : ℕ) (hm : 0 < m) (hM : 0 < M) (hrp : rp < m)
    (hcard : Nat.card (clsZ b M R m r rp) = 1) (N : ℕ)
    (hN : qT b 0 M R m r N = qT b 0 M R m r rp) : N = rp := by
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp hcard
  have hpi : piZ b M m N = piZ b M m rp := by
    have h := @Subsingleton.elim _ hsub ⟨piZ b M m N, ⟨N, rfl, hN⟩⟩
      ⟨piZ b M m rp, ⟨rp, rfl, rfl⟩⟩
    exact congrArg Subtype.val h
  have h1 : N % m = rp % m := congrArg Prod.fst hpi
  have h2 : decide (N < m) = decide (rp < m) := congrArg (fun p => p.2.1) hpi
  have hNm : N < m := by simpa [hrp] using h2
  rw [Nat.mod_eq_of_lt hNm, Nat.mod_eq_of_lt hrp] at h1
  exact h1

/-- 纸面 Theorem `thm:zero`：`δ = sc(T') - sc(T) ∈ {1, 2}`，且对任意 `y1 ≥ 1`、`χ(y1) = R`，
`δ = 2 ⟺ R = 0 ∧ r' < m ∧ C_T(r') ≠ C_T(r' + m b y1) ∧ |C_T(r')| ≥ 2`。 -/
theorem M6 (b M R m r d0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    (sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 ∨
      sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2) ∧
    ∀ y1 : ℕ, 0 < y1 → chi b 0 M y1 = R →
      (sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2 ↔
        R = 0 ∧ b * r + d0 < m ∧
        clsZ b M R m r (b * r + d0) ≠ clsZ b M R m r (b * r + d0 + m * b * y1) ∧
        2 ≤ Nat.card (clsZ b M R m r (b * r + d0))) := by
  classical
  -- 固定见证 y0=b^R 与 Nb (witness)
  obtain ⟨hy0pos, hy0chi⟩ := M6_y1 b M R hb hR
  obtain ⟨Nb, hNbge, hNbpi, hNbnot⟩ := exists_witness b M R m r d0 hb hM hR hm hr hd0
  obtain ⟨hNsMem, hNsPi⟩ := mem_rp_add_mul b M R m r d0 (b ^ R) hb hM hR hm hr hd0 hy0pos hy0chi
  have hNbq : qT b 0 M R m r Nb = qT b 0 M R m r (b * r + d0 + m * b * b ^ R) :=
    qT_eq_of_piZ_eq b M R m r Nb (b * r + d0 + m * b * b ^ R) hb hm hr (hNbpi.trans hNsPi.symm)
  -- 成员单类 (r' 不另成一类) 时 δ=1
  have hsingle : (R = 0 ∧ b * r + d0 < m →
      clsZ b M R m r (b * r + d0) = clsZ b M R m r (b * r + d0 + m * b * b ^ R)) →
      sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 := by
    intro hcls
    refine sc_eq_add_one_of_single b M R m r d0 hb hM hR hm hr hd0
      (b * r + d0 + m * b * b ^ R) Nb hNsMem hNbnot hNbq ?_
    intro N hmem
    rcases mem_cls_cases b M R m r d0 (b ^ R) N hb hM hR hm hr hd0
      hy0pos hy0chi hmem with hcl | ⟨hR0, hrplt, hNeq⟩
    · exact qT_eq_of_clsZ_eq b M R m r N (b * r + d0 + m * b * b ^ R) hb hm hr hcl
    · rw [hNeq]
      exact qT_eq_of_clsZ_eq b M R m r (b * r + d0)
        (b * r + d0 + m * b * b ^ R) hb hm hr (hcls ⟨hR0, hrplt⟩)
  -- r' 另成一类时: |C|=1 ⇒ δ=1, |C|≥2 ⇒ δ=2
  have key : R = 0 → b * r + d0 < m →
      clsZ b M R m r (b * r + d0) ≠ clsZ b M R m r (b * r + d0 + m * b * b ^ R) →
      (Nat.card (clsZ b M R m r (b * r + d0)) = 1 →
        sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1) ∧
      (2 ≤ Nat.card (clsZ b M R m r (b * r + d0)) →
        sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2) := by
    intro hR0 hrplt hcls
    have hrpmem : inT b 0 M R (m * b) (b * r + d0) (b * r + d0) :=
      (inT_rp_iff b M R m r d0 hb hM hR hm hr hd0).2 hR0
    have hNaNe : qT b 0 M R m r (b * r + d0) ≠
        qT b 0 M R m r (b * r + d0 + m * b * b ^ R) := by
      intro hq
      exact hcls (clsZ_eq_of_qT_eq b M R m r (b * r + d0)
        (b * r + d0 + m * b * b ^ R) hq)
    have honly : ∀ N : ℕ, inT b 0 M R (m * b) (b * r + d0) N →
        qT b 0 M R m r N = qT b 0 M R m r (b * r + d0 + m * b * b ^ R) ∨
          qT b 0 M R m r N = qT b 0 M R m r (b * r + d0) := by
      intro N hmem
      rcases mem_cls_cases b M R m r d0 (b ^ R) N hb hM hR hm hr hd0
        hy0pos hy0chi hmem with hcl | ⟨-, -, hNeq⟩
      · exact Or.inl (qT_eq_of_clsZ_eq b M R m r N (b * r + d0 + m * b * b ^ R)
          hb hm hr hcl)
      · exact Or.inr (by rw [hNeq])
    constructor
    · intro hcard1
      refine sc_eq_add_one_of_closed b M R m r d0 hb hM hR hm hr hd0
        (b * r + d0 + m * b * b ^ R) Nb (b * r + d0) hNsMem hNbnot hNbq honly ?_
      intro N hN
      rw [eq_of_card_clsZ_one b M R m r (b * r + d0) hm (by omega) hrplt hcard1 N hN]
      exact hrpmem
    · intro hcard2
      obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hτne⟩ :=
        (two_le_card_clsZ_iff b M R m r (b * r + d0) hm (by omega)).mp hcard2
      -- 在 τ₁,τ₂ 中取异于 piZ r' 者 (至多一个等于 piZ r')
      obtain ⟨NcA, hNcAq, hNcAne⟩ :
          ∃ Nc : ℕ, qT b 0 M R m r Nc = qT b 0 M R m r (b * r + d0) ∧
            piZ b M m Nc ≠ piZ b M m (b * r + d0) := by
        by_cases h2eq : τ₂ = piZ b M m (b * r + d0)
        · have h1ne : τ₁ ≠ piZ b M m (b * r + d0) := by
            intro hh; exact hτne (hh.trans h2eq.symm)
          obtain ⟨N₁, hN₁pi, hN₁q⟩ := hτ₁
          refine ⟨N₁, hN₁q, ?_⟩
          rw [← hN₁pi] at h1ne
          exact h1ne
        · obtain ⟨N₂, hN₂pi, hN₂q⟩ := hτ₂
          refine ⟨N₂, hN₂q, ?_⟩
          rw [← hN₂pi] at h2eq
          exact h2eq
      have hNcAnot : ¬ inT b 0 M R (m * b) (b * r + d0) NcA := by
        intro hmem
        rcases mem_cls_cases b M R m r d0 (b ^ R) NcA hb hM hR hm hr hd0
          hy0pos hy0chi hmem with hcl | ⟨-, -, hNeq⟩
        · have h1 : clsZ b M R m r NcA = clsZ b M R m r (b * r + d0) :=
            clsZ_eq_of_qT_eq b M R m r NcA (b * r + d0) hNcAq
          rw [hcl] at h1
          exact hcls h1.symm
        · subst hNeq
          exact hNcAne rfl
      exact sc_eq_add_of_split b M R m r d0 hb hM hR hm hr hd0
        (b * r + d0 + m * b * b ^ R) Nb (b * r + d0) hNsMem hNbnot hNbq
        hrpmem NcA hNcAq hNaNe hNcAnot honly
  have hpos : 0 < Nat.card (clsZ b M R m r (b * r + d0)) := by
    haveI : Finite (clsZ b M R m r (b * r + d0)) :=
      clsZ_finite_type b M R m r (b * r + d0) hm (by omega)
    have hne : Nonempty (clsZ b M R m r (b * r + d0)) :=
      ⟨⟨piZ b M m (b * r + d0), ⟨b * r + d0, rfl, rfl⟩⟩⟩
    exact Nat.card_pos
  have hdelta : sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 1 ∨
      sc (L b 0 M R (m * b) (b * r + d0)) = sc (L b 0 M R m r) + 2 := by
    by_cases hcase : R = 0 ∧ b * r + d0 < m ∧
        clsZ b M R m r (b * r + d0) ≠ clsZ b M R m r (b * r + d0 + m * b * b ^ R)
    · obtain ⟨hR0, hrplt, hcls⟩ := hcase
      rcases Nat.lt_or_ge (Nat.card (clsZ b M R m r (b * r + d0))) 2 with h1 | h2
      · exact Or.inl ((key hR0 hrplt hcls).1 (by omega))
      · exact Or.inr ((key hR0 hrplt hcls).2 h2)
    · refine Or.inl (hsingle ?_)
      intro hh
      by_contra hne
      exact hcase ⟨hh.1, hh.2, hne⟩
  refine ⟨hdelta, ?_⟩
  intro y1 hy1pos hy1chi
  obtain ⟨hNs1Mem, hNs1Pi⟩ := mem_rp_add_mul b M R m r d0 y1 hb hM hR hm hr hd0 hy1pos hy1chi
  have hNsEq : qT b 0 M R m r (b * r + d0 + m * b * y1) =
      qT b 0 M R m r (b * r + d0 + m * b * b ^ R) :=
    qT_eq_of_piZ_eq b M R m r _ _ hb hm hr (hNs1Pi.trans hNsPi.symm)
  have hclsEq : clsZ b M R m r (b * r + d0 + m * b * y1) =
      clsZ b M R m r (b * r + d0 + m * b * b ^ R) :=
    clsZ_eq_of_qT_eq b M R m r _ _ hNsEq
  constructor
  · intro hδ2
    by_contra hcon
    have hcon' : ¬ (R = 0 ∧ b * r + d0 < m ∧
        clsZ b M R m r (b * r + d0) ≠ clsZ b M R m r (b * r + d0 + m * b * b ^ R) ∧
        2 ≤ Nat.card (clsZ b M R m r (b * r + d0))) := by
      rintro ⟨h1, h2, h3, h4⟩
      exact hcon ⟨h1, h2, fun h => h3 (h.trans hclsEq), h4⟩
    by_cases hcase : R = 0 ∧ b * r + d0 < m ∧
        clsZ b M R m r (b * r + d0) ≠ clsZ b M R m r (b * r + d0 + m * b * b ^ R)
    · obtain ⟨hR0, hrplt, hcls⟩ := hcase
      have h1 : Nat.card (clsZ b M R m r (b * r + d0)) = 1 := by
        by_contra h1
        exact hcon' ⟨hR0, hrplt, hcls, by omega⟩
      have := (key hR0 hrplt hcls).1 h1
      omega
    · have := hsingle (fun hh => by
        by_contra hne
        exact hcase ⟨hh.1, hh.2, hne⟩)
      omega
  · rintro ⟨hR0, hrplt, hne, hcard⟩
    exact (key hR0 hrplt (fun h => hne (h.trans hclsEq.symm))).2 hcard

end EJC28P12
